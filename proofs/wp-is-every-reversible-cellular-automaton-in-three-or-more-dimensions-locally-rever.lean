import OMAStatements.S_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever
import Mathlib

/-
Adapted from the Lean formalization in
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment
(commit 2273d1cd1ffff8ccd9230c350328d8c99f511945, directory reversible-cellular-automata/lean:
RevCA/*.lean and Solution.lean), accompanying the paper `revca.pdf` in the same directory: an
explicit reversible cellular automaton on ℤ³ that is not a finite composition of block
permutations and partial shifts, for any grouping of cells into rectangular blocks.

Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).

Changes: the modules are concatenated into one file in dependency order; the `module` /
`public import` / `public section` headers are removed and the imports replaced by
`import Mathlib`; a few declarations are adjusted for the pinned toolchain (`noncomputable`
markers, `dif_pos`, one destructured hypothesis, explicit extensionality lemmas in place of
the `ext` attribute); the final section `RevCABridge` and the
theorem `OMA.disproof` are new and transfer the result (trivial grouping, alphabet `Fin q`)
to the statement of this problem.
-/

-- ===== RevCA.Shifts2D =====
namespace RevCA

/-! ## General 2D symbolic dynamics: shifts, sliding-block maps, conjugacies, and blocking -/

abbrev Config2 (A : Type*) := (ℤ × ℤ) → A

def shift2 {A : Type*} (v : ℤ × ℤ) (c : Config2 A) : Config2 A :=
  fun p => c (p.1 + v.1, p.2 + v.2)

@[simp] lemma shift2_apply {A : Type*} (v p : ℤ × ℤ) (c : Config2 A) :
    shift2 v c p = c (p.1 + v.1, p.2 + v.2) := rfl

lemma shift2_zero {A : Type*} (c : Config2 A) : shift2 (0, 0) c = c := by
  ext ⟨x, y⟩; simp [shift2]

lemma shift2_add {A : Type*} (v w : ℤ × ℤ) (c : Config2 A) :
    shift2 v (shift2 w c) = shift2 (v.1 + w.1, v.2 + w.2) c := by
  ext ⟨x, y⟩; simp [shift2, add_assoc]

def ShiftInv2 {A : Type*} (S : Set (Config2 A)) : Prop :=
  ∀ v c, c ∈ S → shift2 v c ∈ S

def FullShift2 (A : Type*) : Set (Config2 A) := Set.univ

lemma shiftInv2_full (A : Type*) : ShiftInv2 (FullShift2 A) := fun _ _ _ => trivial

def ProdShift2 {A B : Type*} (S₁ : Set (Config2 A)) (S₂ : Set (Config2 B)) :
    Set (Config2 (A × B)) :=
  { c | (fun p => (c p).1) ∈ S₁ ∧ (fun p => (c p).2) ∈ S₂ }

lemma shiftInv2_prod {A B : Type*} {S₁ : Set (Config2 A)} {S₂ : Set (Config2 B)}
    (h₁ : ShiftInv2 S₁) (h₂ : ShiftInv2 S₂) : ShiftInv2 (ProdShift2 S₁ S₂) := by
  intro v c ⟨hc₁, hc₂⟩
  exact ⟨h₁ v _ hc₁, h₂ v _ hc₂⟩

def AgreeOnBox2 {A : Type*} (r : ℕ) (p : ℤ × ℤ) (c₁ c₂ : Config2 A) : Prop :=
  ∀ dx dy : ℤ, |dx| ≤ r → |dy| ≤ r → c₁ (p.1 + dx, p.2 + dy) = c₂ (p.1 + dx, p.2 + dy)

lemma agreeOnBox2_mono {A : Type*} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {p : ℤ × ℤ} {c₁ c₂ : Config2 A}
    (ha : AgreeOnBox2 r₂ p c₁ c₂) : AgreeOnBox2 r₁ p c₁ c₂ :=
  fun dx dy hdx hdy => ha dx dy (le_trans hdx (by exact_mod_cast h)) (le_trans hdy (by exact_mod_cast h))

/-- A 2D sliding-block map (local and shift-equivariant) from `S₁` to `S₂`. -/
structure SlidingMap2 {A B : Type*} (S₁ : Set (Config2 A)) (S₂ : Set (Config2 B)) where
  toFun : Config2 A → Config2 B
  mapsTo : ∀ c ∈ S₁, toFun c ∈ S₂
  shift_eq : ∀ v c, c ∈ S₁ → toFun (shift2 v c) = shift2 v (toFun c)
  radius : ℕ
  local_eq : ∀ c₁ ∈ S₁, ∀ c₂ ∈ S₁, ∀ p, AgreeOnBox2 radius p c₁ c₂ → toFun c₁ p = toFun c₂ p

/-- A 2D topological conjugacy (invertible sliding-block map with sliding-block inverse). -/
structure Conj2 {A B : Type*} (S₁ : Set (Config2 A)) (S₂ : Set (Config2 B)) where
  toMap : SlidingMap2 S₁ S₂
  invMap : SlidingMap2 S₂ S₁
  left_inv : ∀ c ∈ S₁, invMap.toFun (toMap.toFun c) = c
  right_inv : ∀ c ∈ S₂, toMap.toFun (invMap.toFun c) = c

namespace SlidingMap2

def id (S : Set (Config2 A)) : SlidingMap2 S S where
  toFun c := c
  mapsTo _ hc := hc
  shift_eq _ _ _ := rfl
  radius := 0
  local_eq c₁ _ c₂ _ p h := by
    have := h 0 0 (by simp) (by simp)
    simpa using this

def comp {A B C : Type*} {S₁ : Set (Config2 A)} {S₂ : Set (Config2 B)} {S₃ : Set (Config2 C)}
    (g : SlidingMap2 S₂ S₃) (f : SlidingMap2 S₁ S₂) : SlidingMap2 S₁ S₃ where
  toFun c := g.toFun (f.toFun c)
  mapsTo c hc := g.mapsTo _ (f.mapsTo c hc)
  shift_eq v c hc := by rw [f.shift_eq v c hc, g.shift_eq v _ (f.mapsTo c hc)]
  radius := f.radius + g.radius
  local_eq c₁ hc₁ c₂ hc₂ p h := by
    apply g.local_eq _ (f.mapsTo c₁ hc₁) _ (f.mapsTo c₂ hc₂) p
    intro dx dy hdx hdy
    apply f.local_eq c₁ hc₁ c₂ hc₂ (p.1 + dx, p.2 + dy)
    intro ex ey hex hey
    have h1 := h (dx + ex) (dy + ey)
      (by have := abs_add_le dx ex; push_cast; linarith)
      (by have := abs_add_le dy ey; push_cast; linarith)
    simpa [add_assoc] using h1

def prod {A₁ A₂ B₁ B₂ : Type*}
    {S₁ : Set (Config2 A₁)} {S₂ : Set (Config2 A₂)}
    {T₁ : Set (Config2 B₁)} {T₂ : Set (Config2 B₂)}
    (f : SlidingMap2 S₁ S₂) (g : SlidingMap2 T₁ T₂) :
    SlidingMap2 (ProdShift2 S₁ T₁) (ProdShift2 S₂ T₂) where
  toFun := fun c p => (f.toFun (fun q => (c q).1) p, g.toFun (fun q => (c q).2) p)
  mapsTo := fun c ⟨h₁, h₂⟩ => ⟨f.mapsTo _ h₁, g.mapsTo _ h₂⟩
  shift_eq := fun v c ⟨h₁, h₂⟩ => by
    ext p
    · exact congr_fun (f.shift_eq v _ h₁) p
    · exact congr_fun (g.shift_eq v _ h₂) p
  radius := max f.radius g.radius
  local_eq := fun c₁ ⟨h₁, k₁⟩ c₂ ⟨h₂, k₂⟩ p h => by
    apply Prod.ext
    · apply f.local_eq _ h₁ _ h₂ p
      intro dx dy hdx hdy
      exact congr_arg Prod.fst (h dx dy
        (le_trans hdx (by exact_mod_cast le_max_left f.radius g.radius))
        (le_trans hdy (by exact_mod_cast le_max_left f.radius g.radius)))
    · apply g.local_eq _ k₁ _ k₂ p
      intro dx dy hdx hdy
      exact congr_arg Prod.snd (h dx dy
        (le_trans hdx (by exact_mod_cast le_max_right f.radius g.radius))
        (le_trans hdy (by exact_mod_cast le_max_right f.radius g.radius)))

end SlidingMap2

namespace Conj2

def refl {A : Type*} (S : Set (Config2 A)) : Conj2 S S where
  toMap := SlidingMap2.id S
  invMap := SlidingMap2.id S
  left_inv _ _ := rfl
  right_inv _ _ := rfl

def symm {A B : Type*} {S₁ : Set (Config2 A)} {S₂ : Set (Config2 B)}
    (e : Conj2 S₁ S₂) : Conj2 S₂ S₁ where
  toMap := e.invMap
  invMap := e.toMap
  left_inv := e.right_inv
  right_inv := e.left_inv

def trans {A B C : Type*} {S₁ : Set (Config2 A)} {S₂ : Set (Config2 B)} {S₃ : Set (Config2 C)}
    (e₁ : Conj2 S₁ S₂) (e₂ : Conj2 S₂ S₃) : Conj2 S₁ S₃ where
  toMap := e₂.toMap.comp e₁.toMap
  invMap := e₁.invMap.comp e₂.invMap
  left_inv c hc := by
    simp only [SlidingMap2.comp]
    rw [e₂.left_inv _ (e₁.toMap.mapsTo c hc), e₁.left_inv c hc]
  right_inv c hc := by
    simp only [SlidingMap2.comp]
    rw [e₁.right_inv _ (e₂.invMap.mapsTo c hc), e₂.right_inv c hc]

def prod {A₁ A₂ B₁ B₂ : Type*}
    {S₁ : Set (Config2 A₁)} {S₂ : Set (Config2 A₂)}
    {T₁ : Set (Config2 B₁)} {T₂ : Set (Config2 B₂)}
    (e₁ : Conj2 S₁ S₂) (e₂ : Conj2 T₁ T₂) :
    Conj2 (ProdShift2 S₁ T₁) (ProdShift2 S₂ T₂) where
  toMap := e₁.toMap.prod e₂.toMap
  invMap := e₁.invMap.prod e₂.invMap
  left_inv := fun c ⟨h₁, h₂⟩ => by
    ext p
    · exact congr_fun (e₁.left_inv _ h₁) p
    · exact congr_fun (e₂.left_inv _ h₂) p
  right_inv := fun c ⟨h₁, h₂⟩ => by
    ext p
    · exact congr_fun (e₁.right_inv _ h₁) p
    · exact congr_fun (e₂.right_inv _ h₂) p

def ofEquiv {A B : Type*} (e : A ≃ B) : Conj2 (FullShift2 A) (FullShift2 B) where
  toMap :=
    { toFun := fun c p => e (c p)
      mapsTo := fun _ _ => trivial
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun c₁ _ c₂ _ p h => by
        have := h 0 0 (by simp) (by simp)
        simp at this; rw [this] }
  invMap :=
    { toFun := fun c p => e.symm (c p)
      mapsTo := fun _ _ => trivial
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun c₁ _ c₂ _ p h => by
        have := h 0 0 (by simp) (by simp)
        simp at this; rw [this] }
  left_inv c _ := by ext p; simp
  right_inv c _ := by ext p; simp

def prodFull (A B : Type*) :
    Conj2 (ProdShift2 (FullShift2 A) (FullShift2 B)) (FullShift2 (A × B)) where
  toMap :=
    { toFun := fun c => c
      mapsTo := fun _ _ => trivial
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun _ _ _ _ p h => by simpa using h 0 0 (by simp) (by simp) }
  invMap :=
    { toFun := fun c => c
      mapsTo := fun _ _ => ⟨trivial, trivial⟩
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun _ _ _ _ p h => by simpa using h 0 0 (by simp) (by simp) }
  left_inv _ _ := rfl
  right_inv _ _ := rfl

end Conj2

/-! ### 2D spatial blocking `X^{[a, b]}` -/

lemma ediv_mul_add_fin {a : ℕ} (ha : 0 < a) (x : ℤ) (i : Fin a) :
    ((a : ℤ) * x + (i : ℤ)) / (a : ℤ) = x := by
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
  have hi0 : (0 : ℤ) ≤ i := by exact_mod_cast Nat.zero_le i.val
  have hi1 : (i : ℤ) < a := by exact_mod_cast i.isLt
  rw [Int.mul_add_ediv_left x (i : ℤ) (ne_of_gt ha0), Int.ediv_eq_zero_of_lt hi0 hi1, add_zero]

lemma emod_mul_add_fin {a : ℕ} (ha : 0 < a) (x : ℤ) (i : Fin a) :
    ((a : ℤ) * x + (i : ℤ)) % (a : ℤ) = (i : ℤ) := by
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
  have hi0 : (0 : ℤ) ≤ i := by exact_mod_cast Nat.zero_le i.val
  have hi1 : (i : ℤ) < a := by exact_mod_cast i.isLt
  rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hi0 hi1]

def block2 {A : Type*} (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Config2 A ≃ Config2 (Fin a × Fin b → A) where
  toFun c p ij := c ((a : ℤ) * p.1 + (ij.1 : ℤ), (b : ℤ) * p.2 + (ij.2 : ℤ))
  invFun C q :=
    C (q.1 / (a : ℤ), q.2 / (b : ℤ))
      (⟨(q.1 % (a : ℤ)).toNat, by
          have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
          have h1 := Int.emod_nonneg q.1 (ne_of_gt ha0)
          have h2 := Int.emod_lt_of_pos q.1 ha0
          omega⟩,
       ⟨(q.2 % (b : ℤ)).toNat, by
          have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
          have h1 := Int.emod_nonneg q.2 (ne_of_gt hb0)
          have h2 := Int.emod_lt_of_pos q.2 hb0
          omega⟩)
  left_inv c := by
    ext ⟨u, v⟩
    have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
    have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
    have hu1 := Int.emod_nonneg u (ne_of_gt ha0)
    have hv1 := Int.emod_nonneg v (ne_of_gt hb0)
    have hdu : (a : ℤ) * (u / (a : ℤ)) + ↑(u % (a : ℤ)).toNat = u := by
      rw [Int.toNat_of_nonneg hu1]; exact Int.mul_ediv_add_emod u a
    have hdv : (b : ℤ) * (v / (b : ℤ)) + ↑(v % (b : ℤ)).toNat = v := by
      rw [Int.toNat_of_nonneg hv1]; exact Int.mul_ediv_add_emod v b
    dsimp only
    rw [hdu, hdv]
  right_inv C := by
    ext ⟨x, y⟩ ⟨i, j⟩
    dsimp only
    rw [ediv_mul_add_fin ha x i, ediv_mul_add_fin hb y j]
    congr 1
    apply Prod.ext
    · apply Fin.ext; simp [emod_mul_add_fin ha x i]
    · apply Fin.ext; simp [emod_mul_add_fin hb y j]

lemma block2_shift {A : Type*} (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (v : ℤ × ℤ) (c : Config2 A) :
    block2 a b ha hb (shift2 ((a : ℤ) * v.1, (b : ℤ) * v.2) c) = shift2 v (block2 a b ha hb c) := by
  ext ⟨x, y⟩ ⟨i, j⟩
  simp only [block2, Equiv.coe_fn_mk, shift2_apply]
  congr 1; apply Prod.ext <;> ring

lemma block2_symm_shift {A : Type*} (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (v : ℤ × ℤ)
    (C : Config2 (Fin a × Fin b → A)) :
    (block2 a b ha hb).symm (shift2 v C) =
      shift2 ((a : ℤ) * v.1, (b : ℤ) * v.2) ((block2 a b ha hb).symm C) := by
  apply (block2 a b ha hb).injective
  rw [Equiv.apply_symm_apply, block2_shift, Equiv.apply_symm_apply]

def BlockShift2 {A : Type*} (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (S : Set (Config2 A)) :
    Set (Config2 (Fin a × Fin b → A)) :=
  { C | (block2 a b ha hb).symm C ∈ S }

lemma blockShift2_full {A : Type*} (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    BlockShift2 a b ha hb (FullShift2 A) = FullShift2 (Fin a × Fin b → A) := rfl

lemma ediv_diff_bound {a r : ℕ} (ha : 0 < a) (x dx : ℤ) (i : Fin a) (hdx : |dx| ≤ r) :
    |((a : ℤ) * x + (i : ℤ) + dx) / (a : ℤ) - x| ≤ (r + 1 : ℕ) := by
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
  have hi0 : (0 : ℤ) ≤ i := by exact_mod_cast Nat.zero_le i.val
  have hi1 : (i : ℤ) < a := by exact_mod_cast i.isLt
  have hrew : ((a : ℤ) * x + (i : ℤ) + dx) / (a : ℤ) - x = ((i : ℤ) + dx) / (a : ℤ) := by
    have : (a : ℤ) * x + (i : ℤ) + dx = (a : ℤ) * x + ((i : ℤ) + dx) := by ring
    rw [this, Int.mul_add_ediv_left x ((i : ℤ) + dx) (ne_of_gt ha0)]
    ring
  rw [hrew, abs_le]
  have hdx1 : -(r : ℤ) ≤ dx := (abs_le.mp hdx).1
  have hdx2 : dx ≤ (r : ℤ) := (abs_le.mp hdx).2
  constructor
  · have hlo : -((r + 1 : ℕ) : ℤ) * (a : ℤ) ≤ (i : ℤ) + dx := by
      push_cast
      nlinarith
    have := Int.ediv_le_ediv ha0 hlo
    rwa [Int.mul_ediv_cancel _ (ne_of_gt ha0)] at this
  · have hhi : (i : ℤ) + dx < ((r + 1 : ℕ) : ℤ) * (a : ℤ) + (a : ℤ) := by
      push_cast
      nlinarith
    have : ((i : ℤ) + dx) / (a : ℤ) < ((r + 1 : ℕ) : ℤ) + 1 := by
      rw [Int.ediv_lt_iff_lt_mul ha0]
      linarith
    omega

def SlidingMap2.block {A B : Type*} (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    {S₁ : Set (Config2 A)} {S₂ : Set (Config2 B)} (f : SlidingMap2 S₁ S₂) :
    SlidingMap2 (BlockShift2 a b ha hb S₁) (BlockShift2 a b ha hb S₂) where
  toFun C := block2 a b ha hb (f.toFun ((block2 a b ha hb).symm C))
  mapsTo C hC := by
    change (block2 a b ha hb).symm (block2 a b ha hb (f.toFun ((block2 a b ha hb).symm C))) ∈ S₂
    rw [Equiv.symm_apply_apply]
    exact f.mapsTo _ hC
  shift_eq v C hC := by
    rw [block2_symm_shift, f.shift_eq _ _ hC, block2_shift]
  radius := f.radius + 1
  local_eq C₁ hC₁ C₂ hC₂ p h := by
    ext ⟨i, j⟩
    simp only [block2, Equiv.coe_fn_mk]
    apply f.local_eq _ hC₁ _ hC₂ ((a : ℤ) * p.1 + i, (b : ℤ) * p.2 + j)
    intro dx dy hdx hdy
    have hqx := ediv_diff_bound ha p.1 dx i hdx
    have hqy := ediv_diff_bound hb p.2 dy j hdy
    have hC := h (((a : ℤ) * p.1 + i + dx) / a - p.1) (((b : ℤ) * p.2 + j + dy) / b - p.2) hqx hqy
    have hp1 : p.1 + (((a : ℤ) * p.1 + i + dx) / a - p.1) = ((a : ℤ) * p.1 + i + dx) / a := by ring
    have hp2 : p.2 + (((b : ℤ) * p.2 + j + dy) / b - p.2) = ((b : ℤ) * p.2 + j + dy) / b := by ring
    rw [hp1, hp2] at hC
    exact congr_fun hC _

def Conj2.block {A B : Type*} (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    {S₁ : Set (Config2 A)} {S₂ : Set (Config2 B)} (e : Conj2 S₁ S₂) :
    Conj2 (BlockShift2 a b ha hb S₁) (BlockShift2 a b ha hb S₂) where
  toMap := e.toMap.block a b ha hb
  invMap := e.invMap.block a b ha hb
  left_inv C hC := by
    simp only [SlidingMap2.block]
    rw [Equiv.symm_apply_apply, e.left_inv _ hC, Equiv.apply_symm_apply]
  right_inv C hC := by
    simp only [SlidingMap2.block]
    rw [Equiv.symm_apply_apply, e.right_inv _ hC, Equiv.apply_symm_apply]

def Conj2.blockProd {A B : Type*} (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (S₁ : Set (Config2 A)) (S₂ : Set (Config2 B)) :
    Conj2 (BlockShift2 a b ha hb (ProdShift2 S₁ S₂))
          (ProdShift2 (BlockShift2 a b ha hb S₁) (BlockShift2 a b ha hb S₂)) where
  toMap :=
    { toFun := fun C p => (fun ij => (C p ij).1, fun ij => (C p ij).2)
      mapsTo := fun C ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun C₁ _ C₂ _ p h => by
        have h0 := h 0 0 (by simp) (by simp)
        simp at h0; simp [h0] }
  invMap :=
    { toFun := fun C p ij => ((C p).1 ij, (C p).2 ij)
      mapsTo := fun C ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun C₁ _ C₂ _ p h => by
        have h0 := h 0 0 (by simp) (by simp)
        simp at h0; simp [h0] }
  left_inv := fun C _ => by ext p ij <;> rfl
  right_inv := fun C _ => by ext p <;> rfl

end RevCA

-- ===== RevCA.Quat =====
namespace RevCA

/-! ## Section 1: Parameters and the quaternion division ring `D` -/

def hVal : ℚ := 1 / (2 ^ 25 : ℚ)
def deltaVal : ℚ := hVal ^ 2
def dVal : ℚ := 1 - deltaVal
def etaVal : ℚ := 1 / 128

lemma hVal_pos : (0 : ℚ) < hVal := by unfold hVal; positivity
lemma deltaVal_pos : (0 : ℚ) < deltaVal := by unfold deltaVal hVal; positivity
lemma dVal_pos : (0 : ℚ) < dVal := by unfold dVal deltaVal hVal; norm_num
lemma dVal_lt_one : dVal < 1 := by unfold dVal deltaVal hVal; norm_num
lemma dVal_ne_zero : dVal ≠ 0 := ne_of_gt dVal_pos
lemma etaVal_pos : (0 : ℚ) < etaVal := by unfold etaVal; norm_num
lemma hVal_ne_zero : hVal ≠ 0 := ne_of_gt hVal_pos
lemma etaVal_ne_zero : etaVal ≠ 0 := ne_of_gt etaVal_pos

/-- Elements of the quaternion algebra `D = ℚ⟨i, j⟩ / (i² - d, j² + 1, ij + ji)`
in the basis `1, i, j, k = ij`. -/
structure Quat where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  deriving DecidableEq

theorem Quat.ext {x y : Quat} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2)
    (h3 : x.c3 = y.c3) : x = y := by
  cases x
  cases y
  simp_all

namespace Quat

def zero : Quat := ⟨0, 0, 0, 0⟩
def one : Quat := ⟨1, 0, 0, 0⟩
def qi : Quat := ⟨0, 1, 0, 0⟩
def qj : Quat := ⟨0, 0, 1, 0⟩
def qk : Quat := ⟨0, 0, 0, 1⟩
def qe : Quat := ⟨1, 1, 0, 0⟩

def add (x y : Quat) : Quat :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def neg (x : Quat) : Quat :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

def sub (x y : Quat) : Quat :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

def smul (q : ℚ) (x : Quat) : Quat :=
  ⟨q * x.c0, q * x.c1, q * x.c2, q * x.c3⟩

def mul (x y : Quat) : Quat :=
  ⟨x.c0 * y.c0 + dVal * x.c1 * y.c1 - x.c2 * y.c2 + dVal * x.c3 * y.c3,
   x.c0 * y.c1 + x.c1 * y.c0 + x.c2 * y.c3 - x.c3 * y.c2,
   x.c0 * y.c2 + x.c2 * y.c0 + dVal * (x.c1 * y.c3 - x.c3 * y.c1),
   x.c0 * y.c3 + x.c3 * y.c0 + x.c1 * y.c2 - x.c2 * y.c1⟩

def conj (x : Quat) : Quat := ⟨x.c0, -x.c1, -x.c2, -x.c3⟩
def trd (x : Quat) : ℚ := 2 * x.c0
def qnorm (x : Quat) : ℚ := x.c0 ^ 2 + x.c2 ^ 2 - dVal * (x.c1 ^ 2 + x.c3 ^ 2)

instance : Zero Quat := ⟨zero⟩
instance : One Quat := ⟨one⟩
instance : Add Quat := ⟨add⟩
instance : Neg Quat := ⟨neg⟩
instance : Sub Quat := ⟨sub⟩
instance : Mul Quat := ⟨mul⟩
instance : SMul ℚ Quat := ⟨smul⟩

@[simp] lemma zero_c0 : (0 : Quat).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : Quat).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : Quat).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : Quat).c3 = 0 := rfl
@[simp] lemma one_c0 : (1 : Quat).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : Quat).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : Quat).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : Quat).c3 = 0 := rfl
@[simp] lemma add_c0 (x y : Quat) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : Quat) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : Quat) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma add_c3 (x y : Quat) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] lemma neg_c0 (x : Quat) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : Quat) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : Quat) : (-x).c2 = -x.c2 := rfl
@[simp] lemma neg_c3 (x : Quat) : (-x).c3 = -x.c3 := rfl
@[simp] lemma sub_c0 (x y : Quat) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 (x y : Quat) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_c2 (x y : Quat) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma sub_c3 (x y : Quat) : (x - y).c3 = x.c3 - y.c3 := rfl
@[simp] lemma smul_c0 (q : ℚ) (x : Quat) : (q • x).c0 = q * x.c0 := rfl
@[simp] lemma smul_c1 (q : ℚ) (x : Quat) : (q • x).c1 = q * x.c1 := rfl
@[simp] lemma smul_c2 (q : ℚ) (x : Quat) : (q • x).c2 = q * x.c2 := rfl
@[simp] lemma smul_c3 (q : ℚ) (x : Quat) : (q • x).c3 = q * x.c3 := rfl
@[simp] lemma mul_c0 (x y : Quat) :
    (x * y).c0 = x.c0 * y.c0 + dVal * x.c1 * y.c1 - x.c2 * y.c2 + dVal * x.c3 * y.c3 := rfl
@[simp] lemma mul_c1 (x y : Quat) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + x.c2 * y.c3 - x.c3 * y.c2 := rfl
@[simp] lemma mul_c2 (x y : Quat) :
    (x * y).c2 = x.c0 * y.c2 + x.c2 * y.c0 + dVal * (x.c1 * y.c3 - x.c3 * y.c1) := rfl
@[simp] lemma mul_c3 (x y : Quat) :
    (x * y).c3 = x.c0 * y.c3 + x.c3 * y.c0 + x.c1 * y.c2 - x.c2 * y.c1 := rfl

instance : Ring Quat where
  add_assoc a b c := by apply Quat.ext <;> simp <;> ring
  zero_add a := by apply Quat.ext <;> simp
  add_zero a := by apply Quat.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply Quat.ext <;> simp
  add_comm a b := by apply Quat.ext <;> simp <;> ring
  sub_eq_add_neg a b := by apply Quat.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply Quat.ext <;> simp <;> ring
  zero_mul a := by apply Quat.ext <;> simp
  mul_zero a := by apply Quat.ext <;> simp
  one_mul a := by apply Quat.ext <;> simp
  mul_one a := by apply Quat.ext <;> simp
  left_distrib a b c := by apply Quat.ext <;> simp <;> ring
  right_distrib a b c := by apply Quat.ext <;> simp <;> ring

instance : Module ℚ Quat where
  one_smul a := by apply Quat.ext <;> simp
  mul_smul q r a := by apply Quat.ext <;> simp <;> ring
  smul_zero q := by apply Quat.ext <;> simp
  smul_add q a b := by apply Quat.ext <;> simp <;> ring
  add_smul q r a := by apply Quat.ext <;> simp <;> ring
  zero_smul a := by apply Quat.ext <;> simp

instance : Algebra ℚ Quat :=
  Algebra.ofModule
    (fun r x y => by apply Quat.ext <;> simp <;> ring)
    (fun r x y => by apply Quat.ext <;> simp <;> ring)

@[simp] lemma algebraMap_c0 (q : ℚ) : (algebraMap ℚ Quat q).c0 = q := by
  simp [Algebra.algebraMap_eq_smul_one]
@[simp] lemma algebraMap_c1 (q : ℚ) : (algebraMap ℚ Quat q).c1 = 0 := by
  simp [Algebra.algebraMap_eq_smul_one]
@[simp] lemma algebraMap_c2 (q : ℚ) : (algebraMap ℚ Quat q).c2 = 0 := by
  simp [Algebra.algebraMap_eq_smul_one]
@[simp] lemma algebraMap_c3 (q : ℚ) : (algebraMap ℚ Quat q).c3 = 0 := by
  simp [Algebra.algebraMap_eq_smul_one]

lemma mul_conj (x : Quat) : x * conj x = algebraMap ℚ Quat (qnorm x) := by
  apply Quat.ext <;> simp only [conj, qnorm, mul_c0, mul_c1, mul_c2, mul_c3,
    algebraMap_c0, algebraMap_c1, algebraMap_c2, algebraMap_c3] <;> ring

lemma conj_mul (x : Quat) : conj x * x = algebraMap ℚ Quat (qnorm x) := by
  apply Quat.ext <;> simp only [conj, qnorm, mul_c0, mul_c1, mul_c2, mul_c3,
    algebraMap_c0, algebraMap_c1, algebraMap_c2, algebraMap_c3] <;> ring

/-! ### Division ring proof via mod-3 infinite descent -/

private lemma dvd_three_of_sum_sq {a b : ℤ} (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) :
    (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have hmod : (a ^ 2 + b ^ 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hsq : ∀ t : ℤ, t ^ 2 % 3 = (t % 3) ^ 2 % 3 := fun t => by
    rw [sq, sq, Int.mul_emod]
  have hcomb : ((a % 3) ^ 2 % 3 + (b % 3) ^ 2 % 3) % 3 = 0 := by
    rw [← hsq a, ← hsq b, ← Int.add_emod, hmod]
  constructor <;> apply Int.dvd_of_emod_eq_zero <;>
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    simp [ha, hb] at hcomb <;> omega

private lemma int_norm_eq_zero_imp (K : ℤ) (hK_mod : K % 3 = 1) :
    ∀ n : ℕ, ∀ A B C F : ℤ,
      A.natAbs + B.natAbs + C.natAbs + F.natAbs ≤ n →
      A ^ 2 + C ^ 2 = (3 * K) * (B ^ 2 + F ^ 2) →
      A = 0 ∧ B = 0 ∧ C = 0 ∧ F = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B C F hle heq
    have h3_AC : (3 : ℤ) ∣ A ^ 2 + C ^ 2 := by
      rw [heq]; exact ⟨K * (B ^ 2 + F ^ 2), by ring⟩
    obtain ⟨⟨A', rfl⟩, ⟨C', rfl⟩⟩ := dvd_three_of_sum_sq h3_AC
    have heq1 : 3 * (A' ^ 2 + C' ^ 2) = K * (B ^ 2 + F ^ 2) := by
      have : 3 * (3 * (A' ^ 2 + C' ^ 2)) = 3 * (K * (B ^ 2 + F ^ 2)) := by
        calc 3 * (3 * (A' ^ 2 + C' ^ 2)) = (3 * A') ^ 2 + (3 * C') ^ 2 := by ring
          _ = 3 * K * (B ^ 2 + F ^ 2) := heq
          _ = 3 * (K * (B ^ 2 + F ^ 2)) := by ring
      omega
    have h3_BF : (3 : ℤ) ∣ B ^ 2 + F ^ 2 := by
      have h1 : (K * (B ^ 2 + F ^ 2)) % 3 = 0 := by
        rw [← heq1]; omega
      rw [Int.mul_emod, hK_mod] at h1
      apply Int.dvd_of_emod_eq_zero
      omega
    obtain ⟨⟨B', rfl⟩, ⟨F', rfl⟩⟩ := dvd_three_of_sum_sq h3_BF
    have heq2 : A' ^ 2 + C' ^ 2 = (3 * K) * (B' ^ 2 + F' ^ 2) := by
      have : 3 * (A' ^ 2 + C' ^ 2) = 3 * (3 * K * (B' ^ 2 + F' ^ 2)) := by
        calc 3 * (A' ^ 2 + C' ^ 2) = K * ((3 * B') ^ 2 + (3 * F') ^ 2) := heq1
          _ = 3 * (3 * K * (B' ^ 2 + F' ^ 2)) := by ring
      omega
    by_cases h0 : A' = 0 ∧ B' = 0 ∧ C' = 0 ∧ F' = 0
    · rcases h0 with ⟨rfl, rfl, rfl, rfl⟩; simp
    · have hsum_pos : 0 < A'.natAbs + B'.natAbs + C'.natAbs + F'.natAbs := by
        by_contra hc
        push Not at hc
        have : A'.natAbs = 0 ∧ B'.natAbs = 0 ∧ C'.natAbs = 0 ∧ F'.natAbs = 0 := by omega
        exact h0 ⟨Int.natAbs_eq_zero.mp this.1, Int.natAbs_eq_zero.mp this.2.1,
                  Int.natAbs_eq_zero.mp this.2.2.1, Int.natAbs_eq_zero.mp this.2.2.2⟩
      have hlt : A'.natAbs + B'.natAbs + C'.natAbs + F'.natAbs < n := by
        have h3a : (3 * A').natAbs = 3 * A'.natAbs := by rw [Int.natAbs_mul]; rfl
        have h3b : (3 * B').natAbs = 3 * B'.natAbs := by rw [Int.natAbs_mul]; rfl
        have h3c : (3 * C').natAbs = 3 * C'.natAbs := by rw [Int.natAbs_mul]; rfl
        have h3f : (3 * F').natAbs = 3 * F'.natAbs := by rw [Int.natAbs_mul]; rfl
        omega
      have hres := ih _ hlt A' B' C' F' le_rfl heq2
      exact absurd hres h0

lemma qnorm_ne_zero_of_ne_zero {x : Quat} (hx : x ≠ 0) : qnorm x ≠ 0 := by
  intro hnorm
  let m : ℕ := x.c0.den * x.c1.den * x.c2.den * x.c3.den
  have hm_pos : 0 < m := by
    dsimp [m]; positivity
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
  let A0 : ℤ := x.c0.num * (x.c1.den * x.c2.den * x.c3.den : ℕ)
  let B0 : ℤ := x.c1.num * (x.c0.den * x.c2.den * x.c3.den : ℕ)
  let C0 : ℤ := x.c2.num * (x.c0.den * x.c1.den * x.c3.den : ℕ)
  let F0 : ℤ := x.c3.num * (x.c0.den * x.c1.den * x.c2.den : ℕ)
  have hA0 : (A0 : ℚ) = (m : ℚ) * x.c0 := by
    dsimp [A0, m]; push_cast
    have := x.c0.mul_den_eq_num
    have hd : (x.c0.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.c0.den_nz
    field_simp [hd]; linarith
  have hB0 : (B0 : ℚ) = (m : ℚ) * x.c1 := by
    dsimp [B0, m]; push_cast
    have := x.c1.mul_den_eq_num
    have hd : (x.c1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.c1.den_nz
    field_simp [hd]; linarith
  have hC0 : (C0 : ℚ) = (m : ℚ) * x.c2 := by
    dsimp [C0, m]; push_cast
    have := x.c2.mul_den_eq_num
    have hd : (x.c2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.c2.den_nz
    field_simp [hd]; linarith
  have hF0 : (F0 : ℚ) = (m : ℚ) * x.c3 := by
    dsimp [F0, m]; push_cast
    have := x.c3.mul_den_eq_num
    have hd : (x.c3.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.c3.den_nz
    field_simp [hd]; linarith
  let A : ℤ := (2 ^ 25 : ℤ) * A0
  let C : ℤ := (2 ^ 25 : ℤ) * C0
  have hq : ((A ^ 2 + C ^ 2 : ℤ) : ℚ) = (((2 ^ 50 - 1 : ℤ) * (B0 ^ 2 + F0 ^ 2) : ℤ) : ℚ) := by
    dsimp [A, C]; push_cast
    rw [hA0, hB0, hC0, hF0]
    have hnorm' : x.c0 ^ 2 + x.c2 ^ 2 - (1 - (1 / (2 ^ 25 : ℚ)) ^ 2) * (x.c1 ^ 2 + x.c3 ^ 2) = 0 := by
      simpa [qnorm, dVal, deltaVal, hVal] using hnorm
    have hnorm'' : x.c0 ^ 2 + x.c2 ^ 2 = (1 - (1 / (2 ^ 25 : ℚ)) ^ 2) * (x.c1 ^ 2 + x.c3 ^ 2) := by
      linarith [hnorm']
    calc ((2 : ℚ) ^ 25 * ((m : ℚ) * x.c0)) ^ 2 + ((2 : ℚ) ^ 25 * ((m : ℚ) * x.c2)) ^ 2
        = (2 : ℚ) ^ 50 * (m : ℚ) ^ 2 * (x.c0 ^ 2 + x.c2 ^ 2) := by ring
      _ = (2 : ℚ) ^ 50 * (m : ℚ) ^ 2 * ((1 - (1 / (2 ^ 25 : ℚ)) ^ 2) * (x.c1 ^ 2 + x.c3 ^ 2)) := by
          rw [hnorm'']
      _ = ((2 : ℚ) ^ 50 - 1) * (((m : ℚ) * x.c1) ^ 2 + ((m : ℚ) * x.c3) ^ 2) := by ring
      _ = 1125899906842623 * (((m : ℚ) * x.c1) ^ 2 + ((m : ℚ) * x.c3) ^ 2) := by norm_num
  have hint : A ^ 2 + C ^ 2 = (3 * ((2 ^ 50 - 1 : ℤ) / 3)) * (B0 ^ 2 + F0 ^ 2) := by
    have hK : (2 ^ 50 - 1 : ℤ) = 3 * ((2 ^ 50 - 1 : ℤ) / 3) := by norm_num
    rw [← hK]; exact_mod_cast hq
  have hK_mod : ((2 ^ 50 - 1 : ℤ) / 3) % 3 = 1 := by norm_num
  have hzero := int_norm_eq_zero_imp _ hK_mod _ A B0 C F0 le_rfl hint
  rcases hzero with ⟨hA, hB, hC, hF⟩
  have hA0' : A0 = 0 := by dsimp [A] at hA; omega
  have hC0' : C0 = 0 := by dsimp [C] at hC; omega
  apply hx
  apply Quat.ext
  · have : (m : ℚ) * x.c0 = 0 := by rw [← hA0, hA0']; simp
    exact (mul_eq_zero.mp this).resolve_left hm_ne
  · have : (m : ℚ) * x.c1 = 0 := by rw [← hB0, hB]; simp
    exact (mul_eq_zero.mp this).resolve_left hm_ne
  · have : (m : ℚ) * x.c2 = 0 := by rw [← hC0, hC0']; simp
    exact (mul_eq_zero.mp this).resolve_left hm_ne
  · have : (m : ℚ) * x.c3 = 0 := by rw [← hF0, hF]; simp
    exact (mul_eq_zero.mp this).resolve_left hm_ne

noncomputable instance : Inv Quat := ⟨fun x => (qnorm x)⁻¹ • conj x⟩

noncomputable instance : DivisionRing Quat where
  inv_zero := by
    change (qnorm 0)⁻¹ • conj 0 = 0
    apply Quat.ext <;> simp [qnorm, conj]
  mul_inv_cancel x hx := by
    change x * ((qnorm x)⁻¹ • conj x) = 1
    rw [Algebra.mul_smul_comm, mul_conj, Algebra.algebraMap_eq_smul_one, smul_smul,
        inv_mul_cancel₀ (qnorm_ne_zero_of_ne_zero hx), one_smul]
  exists_pair_ne := ⟨0, 1, by intro h; have := congrArg Quat.c0 h; simp at this⟩
  nnqsmul := _
  qsmul := _

/-! ### Vector space structure and reduced trace -/

def toVec : Quat ≃ₗ[ℚ] (Fin 4 → ℚ) where
  toFun x := ![x.c0, x.c1, x.c2, x.c3]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv x := by apply Quat.ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' q x := by ext i; fin_cases i <;> rfl

@[simp] lemma toVec_0 (x : Quat) : toVec x 0 = x.c0 := rfl
@[simp] lemma toVec_1 (x : Quat) : toVec x 1 = x.c1 := rfl
@[simp] lemma toVec_2 (x : Quat) : toVec x 2 = x.c2 := rfl
@[simp] lemma toVec_3 (x : Quat) : toVec x 3 = x.c3 := rfl

lemma finrank_quat : Module.finrank ℚ Quat = 4 := by
  rw [toVec.finrank_eq, Module.finrank_fin_fun]

def trdLin : Quat →ₗ[ℚ] ℚ where
  toFun := trd
  map_add' x y := by simp [trd]; ring
  map_smul' q x := by simp [trd]; ring

@[simp] lemma trd_one : trd 1 = 2 := by simp [trd]
lemma trd_mul_comm (x y : Quat) : trd (x * y) = trd (y * x) := by
  simp [trd]; ring

def stdBasisElem : Fin 4 → Quat := ![1, qi, qj, qk]

@[simp] lemma stdBasisElem_0 : stdBasisElem 0 = 1 := rfl
@[simp] lemma stdBasisElem_1 : stdBasisElem 1 = qi := rfl
@[simp] lemma stdBasisElem_2 : stdBasisElem 2 = qj := rfl
@[simp] lemma stdBasisElem_3 : stdBasisElem 3 = qk := rfl

lemma eq_sum_stdBasis (x : Quat) :
    x = x.c0 • (1 : Quat) + x.c1 • qi + x.c2 • qj + x.c3 • qk := by
  apply Quat.ext <;> simp [qi, qj, qk]

lemma qk_eq : qk = qi * qj := by apply Quat.ext <;> simp [qi, qj, qk]

/-! ### Left-right operators `[a, b]` and trace formula (2) -/

noncomputable def lrMat (a b : Quat) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun r c => toVec (a * stdBasisElem c * b) r

lemma toVec_mul_eq (a b x : Quat) :
    toVec (a * x * b) = (lrMat a b).mulVec (toVec x) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, lrMat, Fin.sum_univ_four,
    toVec_0, toVec_1, toVec_2, toVec_3,
    stdBasisElem_0, stdBasisElem_1, stdBasisElem_2, stdBasisElem_3]
  fin_cases r <;> simp [qi, qj, qk] <;> ring

lemma lrMat_mul (a₁ b₁ a₂ b₂ : Quat) :
    lrMat a₁ b₁ * lrMat a₂ b₂ = lrMat (a₁ * a₂) (b₂ * b₁) := by
  ext r c
  have h1 : ((lrMat a₁ b₁ * lrMat a₂ b₂).mulVec (toVec (stdBasisElem c))) r =
      (lrMat (a₁ * a₂) (b₂ * b₁)).mulVec (toVec (stdBasisElem c)) r := by
    rw [← Matrix.mulVec_mulVec, ← toVec_mul_eq, ← toVec_mul_eq, ← toVec_mul_eq]
    congr 1; simp [mul_assoc]
  have hvec : ∀ (M : Matrix (Fin 4) (Fin 4) ℚ),
      M.mulVec (toVec (stdBasisElem c)) r = M r c := fun M => by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      toVec_0, toVec_1, toVec_2, toVec_3]
    fin_cases c <;> simp [qi, qj, qk]
  rwa [hvec, hvec] at h1

lemma lrMat_one : lrMat 1 1 = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [lrMat, qi, qj, qk]

/-- Equation (2): `Tr [a, b] = τ(a) τ(b)`. -/
lemma trace_lrMat (a b : Quat) : Matrix.trace (lrMat a b) = trd a * trd b := by
  simp only [Matrix.trace, Matrix.diag, lrMat, Fin.sum_univ_four,
    toVec_0, toVec_1, toVec_2, toVec_3,
    stdBasisElem_0, stdBasisElem_1, stdBasisElem_2, stdBasisElem_3,
    qi, qj, qk, trd, mul_c0, mul_c1, mul_c2, mul_c3, one_c0, one_c1, one_c2, one_c3]
  ring

/-! ### Basis families `z_s(t)`, `a_s`, `b_s`, change-of-basis `J_t`, and identity (5) -/

def signEps : Fin 4 → ℚ := ![-1, -1, 1, 1]
def signNu : Fin 4 → ℚ := ![-1, 1, -1, 1]

@[simp] lemma signEps_0 : signEps 0 = -1 := rfl
@[simp] lemma signEps_1 : signEps 1 = -1 := rfl
@[simp] lemma signEps_2 : signEps 2 = 1 := rfl
@[simp] lemma signEps_3 : signEps 3 = 1 := rfl
@[simp] lemma signNu_0 : signNu 0 = -1 := rfl
@[simp] lemma signNu_1 : signNu 1 = 1 := rfl
@[simp] lemma signNu_2 : signNu 2 = -1 := rfl
@[simp] lemma signNu_3 : signNu 3 = 1 := rfl

def zVec (t : ℚ) (s : Fin 4) : Quat :=
  ⟨1, 1 + t * signEps s, t * signNu s, t * signEps s * signNu s⟩

def aElem (s : Fin 4) : Quat := zVec hVal s

def bElem (s : Fin 4) : Quat :=
  ⟨1 - deltaVal / 2 + hVal * signEps s / 2,
   1 + hVal * signEps s / (2 * dVal),
   -hVal * signNu s / 2,
   hVal * signEps s * signNu s / (2 * dVal)⟩

def coords (t : ℚ) (x : Quat) (s : Fin 4) : ℚ :=
  (x.c0 + (signEps s * (x.c1 - x.c0) + signNu s * x.c2 + signEps s * signNu s * x.c3) / t) / 4

def coordsLin (t : ℚ) (s : Fin 4) : Quat →ₗ[ℚ] ℚ where
  toFun x := coords t x s
  map_add' x y := by simp [coords]; ring
  map_smul' q x := by simp [coords]; ring

noncomputable def JMat (t : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun r s => toVec (zVec t s) r

def JInvMat (t : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun s r => coords t (stdBasisElem r) s

lemma coords_eq_mulVec (t : ℚ) (x : Quat) :
    coords t x = (JInvMat t).mulVec (toVec x) := by
  ext s
  simp only [Matrix.mulVec, dotProduct, JInvMat, coords, Fin.sum_univ_four,
    toVec_0, toVec_1, toVec_2, toVec_3,
    stdBasisElem_0, stdBasisElem_1, stdBasisElem_2, stdBasisElem_3]
  fin_cases s <;> simp [qi, qj, qk] <;> ring

lemma JInvMat_mul_JMat {t : ℚ} (ht : t ≠ 0) : JInvMat t * JMat t = 1 := by
  ext r c
  simp only [Matrix.mul_apply, JInvMat, JMat, Fin.sum_univ_four, coords,
    toVec_0, toVec_1, toVec_2, toVec_3,
    stdBasisElem_0, stdBasisElem_1, stdBasisElem_2, stdBasisElem_3, zVec]
  fin_cases r <;> fin_cases c <;>
    simp [qi, qj, qk, Matrix.one_apply] <;>
    field_simp [ht] <;> ring

lemma JMat_mul_JInvMat {t : ℚ} (ht : t ≠ 0) : JMat t * JInvMat t = 1 := by
  ext r c
  simp only [Matrix.mul_apply, JInvMat, JMat, Fin.sum_univ_four, coords,
    toVec_0, toVec_1, toVec_2, toVec_3,
    stdBasisElem_0, stdBasisElem_1, stdBasisElem_2, stdBasisElem_3, zVec]
  fin_cases r <;> fin_cases c <;>
    simp [qi, qj, qk, Matrix.one_apply] <;>
    field_simp [ht] <;> ring

lemma sum_coords_smul_zVec {t : ℚ} (ht : t ≠ 0) (x : Quat) :
    ∑ s : Fin 4, coords t x s • zVec t s = x := by
  apply toVec.injective
  ext r
  have h1 : toVec (∑ s : Fin 4, coords t x s • zVec t s) r =
      ((JMat t * JInvMat t).mulVec (toVec x)) r := by
    rw [map_sum, ← Matrix.mulVec_mulVec, ← coords_eq_mulVec]
    simp [Matrix.mulVec, dotProduct, JMat]
    congr 1; ext s; ring
  rw [h1, JMat_mul_JInvMat ht, Matrix.one_mulVec]

lemma coords_zVec {t : ℚ} (ht : t ≠ 0) (s s' : Fin 4) :
    coords t (zVec t s) s' = if s' = s then 1 else 0 := by
  have := congr_fun (congr_fun (JInvMat_mul_JMat ht) s') s
  simpa [Matrix.mul_apply, JMat, Matrix.one_apply, coords_eq_mulVec, Matrix.mulVec, dotProduct] using this

/-- Equation (5): `∑ s, a_s * x * b_s = 4 e τ(e x)`. -/
lemma sum_aElem_mul_bElem (x : Quat) :
    ∑ s : Fin 4, aElem s * x * bElem s = (4 * trd (qe * x)) • qe := by
  have hd : dVal = 1 - hVal ^ 2 := rfl
  have hne : dVal ≠ 0 := dVal_ne_zero
  apply Quat.ext <;>
  · simp only [Fin.sum_univ_four, add_c0, add_c1, add_c2, add_c3,
      aElem, bElem, zVec, signEps_0, signEps_1, signEps_2, signEps_3,
      signNu_0, signNu_1, signNu_2, signNu_3, qe, trd, smul_c0, smul_c1, smul_c2, smul_c3,
      mul_c0, mul_c1, mul_c2, mul_c3, deltaVal]
    field_simp [hne]
    rw [hd]
    ring

lemma aElem_ne_zero (s : Fin 4) : aElem s ≠ 0 := by
  intro h
  have := congrArg Quat.c0 h
  simp [aElem, zVec] at this

lemma bElem_ne_zero (s : Fin 4) : bElem s ≠ 0 := by
  intro h
  have := congrArg Quat.c0 h
  fin_cases s <;>
    simp [bElem, deltaVal, hVal] at this <;> norm_num at this

/-- Explicit rational coordinates showing `{aElem s}` spans `Quat` (it's a basis). -/
lemma eq_sum_aElem (x : Quat) :
    x = ∑ s : Fin 4, coords hVal x s • aElem s :=
  (sum_coords_smul_zVec hVal_ne_zero x).symm

/-- Explicit rational coordinates showing `{bElem s}` spans `Quat` (it's a basis). -/
def bCoords (x : Quat) (s : Fin 4) : ℚ :=
  let v0 := (x.c0 - dVal * x.c1) / (deltaVal / 2)
  let v1 := (x.c1 - v0) * (2 * dVal / hVal)
  let v2 := -x.c2 * (2 / hVal)
  let v3 := x.c3 * (2 * dVal / hVal)
  (v0 + signEps s * v1 + signNu s * v2 + signEps s * signNu s * v3) / 4

lemma eq_sum_bElem (x : Quat) :
    x = ∑ s : Fin 4, bCoords x s • bElem s := by
  have hd : dVal = 1 - hVal ^ 2 := rfl
  have hdel : deltaVal = hVal ^ 2 := rfl
  have hne_d : dVal ≠ 0 := dVal_ne_zero
  have hne_h : hVal ≠ 0 := hVal_ne_zero
  have hne_del : deltaVal ≠ 0 := ne_of_gt deltaVal_pos
  apply Quat.ext <;>
  · simp only [Fin.sum_univ_four, add_c0, add_c1, add_c2, add_c3,
      smul_c0, smul_c1, smul_c2, smul_c3, bCoords, bElem,
      signEps_0, signEps_1, signEps_2, signEps_3,
      signNu_0, signNu_1, signNu_2, signNu_3]
    field_simp [hne_d, hne_h, hne_del]
    rw [hd, hdel]
    ring

/-! ### Operator matrices `opMat`, `KMat`, `N0Mat`, Kronecker products, and Swap `RMat` -/

def opMat (t : ℚ) (a b : Quat) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun r c => coords t (a * zVec t c * b) r

lemma opMat_eq_conj (t : ℚ) (a b : Quat) :
    opMat t a b = JInvMat t * lrMat a b * JMat t := by
  ext r c
  calc opMat t a b r c
      = coords t (a * zVec t c * b) r := rfl
    _ = ((JInvMat t).mulVec (toVec (a * zVec t c * b))) r := by
        rw [← coords_eq_mulVec]
    _ = ((JInvMat t).mulVec ((lrMat a b).mulVec (toVec (zVec t c)))) r := by
        rw [toVec_mul_eq]
    _ = ((JInvMat t * lrMat a b).mulVec (toVec (zVec t c))) r := by
        rw [Matrix.mulVec_mulVec]
    _ = (JInvMat t * lrMat a b * JMat t) r c := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, JMat]

lemma opMat_mul {t : ℚ} (ht : t ≠ 0) (a₁ b₁ a₂ b₂ : Quat) :
    opMat t a₁ b₁ * opMat t a₂ b₂ = opMat t (a₁ * a₂) (b₂ * b₁) := by
  rw [opMat_eq_conj, opMat_eq_conj, opMat_eq_conj]
  calc JInvMat t * lrMat a₁ b₁ * JMat t * (JInvMat t * lrMat a₂ b₂ * JMat t)
      = JInvMat t * lrMat a₁ b₁ * (JMat t * JInvMat t) * lrMat a₂ b₂ * JMat t := by
          simp [Matrix.mul_assoc]
    _ = JInvMat t * (lrMat a₁ b₁ * lrMat a₂ b₂) * JMat t := by
          rw [JMat_mul_JInvMat ht]; simp [Matrix.mul_assoc]
    _ = JInvMat t * lrMat (a₁ * a₂) (b₂ * b₁) * JMat t := by
          rw [lrMat_mul]

lemma trace_opMat {t : ℚ} (ht : t ≠ 0) (a b : Quat) :
    Matrix.trace (opMat t a b) = trd a * trd b := by
  rw [opMat_eq_conj, Matrix.trace_mul_cycle, JMat_mul_JInvMat ht, Matrix.one_mul, trace_lrMat]

def KMat (s t : Fin 4) : Matrix (Fin 4) (Fin 4) ℚ := opMat etaVal (aElem s) (bElem t)
def N0Mat (s t : Fin 4) : Matrix (Fin 4) (Fin 4) ℚ := opMat 1 (aElem s) (bElem t)

/-- Kronecker product of `4 × 4` matrices indexed by `Fin 4 × Fin 4`. -/
def kron {α : Type*} [Mul α] (A B : Matrix (Fin 4) (Fin 4) α) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) α :=
  fun p q => A p.1 q.1 * B p.2 q.2

lemma kron_mul {R : Type*} [CommSemiring R] (A₁ B₁ A₂ B₂ : Matrix (Fin 4) (Fin 4) R) :
    kron A₁ B₁ * kron A₂ B₂ = kron (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [Matrix.mul_apply, kron, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun r1 _ => ?_
  ring

lemma kron_one {R : Type*} [CommSemiring R] : kron (1 : Matrix (Fin 4) (Fin 4) R) 1 = 1 := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;> simp [kron, Matrix.one_apply, h1, h2]

lemma kron_add_left {R : Type*} [CommSemiring R] (A₁ A₂ B : Matrix (Fin 4) (Fin 4) R) :
    kron (A₁ + A₂) B = kron A₁ B + kron A₂ B := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩; simp [kron, add_mul]

lemma kron_add_right {R : Type*} [CommSemiring R] (A B₁ B₂ : Matrix (Fin 4) (Fin 4) R) :
    kron A (B₁ + B₂) = kron A B₁ + kron A B₂ := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩; simp [kron, mul_add]

lemma kron_smul_left {R : Type*} [CommSemiring R] (c : R) (A B : Matrix (Fin 4) (Fin 4) R) :
    kron (c • A) B = c • kron A B := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩; simp [kron, mul_assoc]

lemma kron_smul_right {R : Type*} [CommSemiring R] (c : R) (A B : Matrix (Fin 4) (Fin 4) R) :
    kron A (c • B) = c • kron A B := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩; simp [kron]; ring

def omegaCoeff : Fin 4 → ℚ := ![1 / 2, 1 / (2 * dVal), -(1 / 2), 1 / (2 * dVal)]

@[simp] lemma omegaCoeff_0 : omegaCoeff 0 = 1 / 2 := rfl
@[simp] lemma omegaCoeff_1 : omegaCoeff 1 = 1 / (2 * dVal) := rfl
@[simp] lemma omegaCoeff_2 : omegaCoeff 2 = -(1 / 2) := rfl
@[simp] lemma omegaCoeff_3 : omegaCoeff 3 = 1 / (2 * dVal) := rfl

/-- Swap operator `S` (right multiplication by `Ω` in `D ⊗ D`), in the standard basis. -/
noncomputable def SMat : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ :=
  ∑ m : Fin 4, omegaCoeff m • kron (lrMat 1 (stdBasisElem m)) (lrMat 1 (stdBasisElem m))

lemma SMat_transpose_swap (p q : Fin 4 × Fin 4) :
    SMat (p.2, p.1) (q.2, q.1) = SMat p q := by
  simp only [SMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kron]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

private lemma lrMat_left_comm_right (a u : Quat) :
    lrMat a 1 * lrMat 1 u = lrMat 1 u * lrMat a 1 := by
  rw [lrMat_mul, lrMat_mul, one_mul, mul_one, mul_one, one_mul]

lemma SMat_comm_left (a c : Quat) :
    SMat * kron (lrMat a 1) (lrMat c 1) = kron (lrMat a 1) (lrMat c 1) * SMat := by
  simp only [SMat, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, kron_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [lrMat_left_comm_right, lrMat_left_comm_right]

private lemma lrMat_right_add (b₁ b₂ : Quat) :
    lrMat 1 (b₁ + b₂) = lrMat 1 b₁ + lrMat 1 b₂ := by
  ext r c; simp [lrMat, mul_add]

private lemma lrMat_right_smul (q : ℚ) (b : Quat) :
    lrMat 1 (q • b) = q • lrMat 1 b := by
  ext r c; simp [lrMat, Algebra.mul_smul_comm]

private lemma lrMat_right_neg (b : Quat) :
    lrMat 1 (-b) = -(lrMat 1 b) := by
  have := lrMat_right_smul (-1) b
  simpa using this

private lemma qi_mul_qi : qi * qi = dVal • (1 : Quat) := by apply Quat.ext <;> simp [qi]
private lemma qj_mul_qj : qj * qj = (-1 : ℚ) • (1 : Quat) := by apply Quat.ext <;> simp [qj]
private lemma qk_mul_qk : qk * qk = dVal • (1 : Quat) := by apply Quat.ext <;> simp [qk]
private lemma qi_mul_qj : qi * qj = qk := by apply Quat.ext <;> simp [qi, qj, qk]
private lemma qj_mul_qi : qj * qi = -qk := by apply Quat.ext <;> simp [qi, qj, qk]
private lemma qi_mul_qk : qi * qk = dVal • qj := by apply Quat.ext <;> simp [qi, qj, qk]
private lemma qk_mul_qi : qk * qi = (-dVal) • qj := by apply Quat.ext <;> simp [qi, qj, qk]
private lemma qj_mul_qk : qj * qk = qi := by apply Quat.ext <;> simp [qi, qj, qk]
private lemma qk_mul_qj : qk * qj = -qi := by apply Quat.ext <;> simp [qi, qj, qk]

private lemma SMat_swap_qi_left :
    SMat * kron (lrMat 1 qi) 1 = kron 1 (lrMat 1 qi) * SMat := by
  have hne : dVal ≠ 0 := dVal_ne_zero
  have hnegR : ∀ A B : Matrix (Fin 4) (Fin 4) ℚ, kron A (-B) = -kron A B := by
    intro A B; ext p q; simp [kron]
  have h1 : (1 / (2 * dVal) * dVal : ℚ) = 1 / 2 := by field_simp [hne]
  have h2 : (1 / (2 * dVal) * -dVal : ℚ) = -(1 / 2) := by field_simp [hne]
  simp only [SMat, Fin.sum_univ_four,
    omegaCoeff_0, omegaCoeff_1, omegaCoeff_2, omegaCoeff_3,
    stdBasisElem_0, stdBasisElem_1, stdBasisElem_2, stdBasisElem_3,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    ← lrMat_one, kron_mul, lrMat_mul, one_mul, mul_one,
    qi_mul_qi, qi_mul_qj, qj_mul_qi, qi_mul_qk, qk_mul_qi,
    lrMat_right_smul, lrMat_right_neg, kron_smul_left, kron_smul_right,
    hnegR, smul_smul, smul_neg, h1, h2, neg_smul, neg_neg, Matrix.neg_mul, Matrix.mul_neg]
  abel

private lemma SMat_swap_qj_left :
    SMat * kron (lrMat 1 qj) 1 = kron 1 (lrMat 1 qj) * SMat := by
  have hnegL : ∀ A B : Matrix (Fin 4) (Fin 4) ℚ, kron (-A) B = -kron A B := by
    intro A B; ext p q; simp [kron]
  have hnegR : ∀ A B : Matrix (Fin 4) (Fin 4) ℚ, kron A (-B) = -kron A B := by
    intro A B; ext p q; simp [kron]
  simp only [SMat, Fin.sum_univ_four,
    omegaCoeff_0, omegaCoeff_1, omegaCoeff_2, omegaCoeff_3,
    stdBasisElem_0, stdBasisElem_1, stdBasisElem_2, stdBasisElem_3,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    ← lrMat_one, kron_mul, lrMat_mul, one_mul, mul_one,
    qj_mul_qj, qj_mul_qi, qi_mul_qj, qj_mul_qk, qk_mul_qj,
    lrMat_right_smul, lrMat_right_neg, kron_smul_left, kron_smul_right,
    hnegL, hnegR, smul_smul, smul_neg, neg_smul, neg_neg, mul_neg, mul_one, neg_mul]
  abel

private lemma SMat_swap_qk_left :
    SMat * kron (lrMat 1 qk) 1 = kron 1 (lrMat 1 qk) * SMat := by
  have h1 : lrMat 1 qk = lrMat 1 qj * lrMat 1 qi := by
    rw [lrMat_mul, one_mul, qk_eq]
  rw [h1]
  have h2 : kron (lrMat 1 qj * lrMat 1 qi) (1 : Matrix (Fin 4) (Fin 4) ℚ) =
      kron (lrMat 1 qj) 1 * kron (lrMat 1 qi) 1 := by rw [kron_mul, one_mul]
  have h3 : kron (1 : Matrix (Fin 4) (Fin 4) ℚ) (lrMat 1 qj * lrMat 1 qi) =
      kron 1 (lrMat 1 qj) * kron 1 (lrMat 1 qi) := by rw [kron_mul, one_mul]
  rw [h2, h3, ← Matrix.mul_assoc, SMat_swap_qj_left, Matrix.mul_assoc, SMat_swap_qi_left,
      ← Matrix.mul_assoc]

lemma SMat_swap_left (b : Quat) :
    SMat * kron (lrMat 1 b) 1 = kron 1 (lrMat 1 b) * SMat := by
  rw [eq_sum_stdBasis b]
  simp only [lrMat_right_add, lrMat_right_smul, kron_add_left, kron_add_right,
    kron_smul_left, kron_smul_right, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  rw [lrMat_one, kron_one, Matrix.mul_one, Matrix.one_mul,
      SMat_swap_qi_left, SMat_swap_qj_left, SMat_swap_qk_left]

lemma SMat_swap_right (c : Quat) :
    SMat * kron 1 (lrMat 1 c) = kron (lrMat 1 c) 1 * SMat := by
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  have h := congr_fun (congr_fun (SMat_swap_left c) (r2, r1)) (c2, c1)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type] at h ⊢
  calc ∑ k1 : Fin 4, ∑ k2 : Fin 4, SMat (r1, r2) (k1, k2) * kron (1 : Matrix (Fin 4) (Fin 4) ℚ) (lrMat 1 c) (k1, k2) (c1, c2)
      = ∑ k2 : Fin 4, ∑ k1 : Fin 4, SMat (r2, r1) (k2, k1) * kron (lrMat 1 c) 1 (k2, k1) (c2, c1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k2 _ => Finset.sum_congr rfl fun k1 _ => ?_
          rw [SMat_transpose_swap (r1, r2) (k1, k2)]; simp only [kron]; ring
    _ = ∑ k2 : Fin 4, ∑ k1 : Fin 4, kron 1 (lrMat 1 c) (r2, r1) (k2, k1) * SMat (k2, k1) (c2, c1) := h
    _ = ∑ k1 : Fin 4, ∑ k2 : Fin 4, kron (lrMat 1 c) 1 (r1, r2) (k1, k2) * SMat (k1, k2) (c1, c2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
          rw [SMat_transpose_swap (k1, k2) (c1, c2)]; simp only [kron]; ring

lemma SMat_swap_right_both (b c : Quat) :
    SMat * kron (lrMat 1 b) (lrMat 1 c) = kron (lrMat 1 c) (lrMat 1 b) * SMat := by
  have h1 : kron (lrMat 1 b) (lrMat 1 c) = kron (lrMat 1 b) 1 * kron 1 (lrMat 1 c) := by
    rw [kron_mul, mul_one, one_mul]
  have h2 : kron (lrMat 1 c) (lrMat 1 b) = kron 1 (lrMat 1 b) * kron (lrMat 1 c) 1 := by
    rw [kron_mul, one_mul, mul_one]
  rw [h1, h2, ← Matrix.mul_assoc, SMat_swap_left, Matrix.mul_assoc, SMat_swap_right,
      ← Matrix.mul_assoc]

/-- Main intertwining identity for `S` and `[a, b] ⊗ [c, d']`. -/
lemma SMat_intertwine (a b c d' : Quat) :
    SMat * kron (lrMat a b) (lrMat c d') = kron (lrMat a d') (lrMat c b) * SMat := by
  have hL : kron (lrMat a b) (lrMat c d') =
      kron (lrMat a 1) (lrMat c 1) * kron (lrMat 1 b) (lrMat 1 d') := by
    rw [kron_mul, lrMat_mul, lrMat_mul, mul_one, mul_one, mul_one, mul_one]
  have hR : kron (lrMat a d') (lrMat c b) =
      kron (lrMat a 1) (lrMat c 1) * kron (lrMat 1 d') (lrMat 1 b) := by
    rw [kron_mul, lrMat_mul, lrMat_mul, mul_one, mul_one, mul_one, mul_one]
  rw [hL, hR, ← Matrix.mul_assoc, SMat_comm_left, Matrix.mul_assoc, SMat_swap_right_both,
      ← Matrix.mul_assoc]

/-- Equation (3a): `Ω² = 1`, i.e., `S² = I`. -/
lemma SMat_sq : SMat * SMat = 1 := by
  have hne : dVal ≠ 0 := dVal_ne_zero
  have hneg2 : ∀ A : Matrix (Fin 4) (Fin 4) ℚ, kron (-A) (-A) = kron A A := by
    intro A; ext p q; simp [kron]
  simp only [SMat, Fin.sum_univ_four,
    omegaCoeff_0, omegaCoeff_1, omegaCoeff_2, omegaCoeff_3,
    stdBasisElem_0, stdBasisElem_1, stdBasisElem_2, stdBasisElem_3,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    kron_mul, lrMat_mul, one_mul, mul_one,
    qi_mul_qi, qj_mul_qj, qk_mul_qk, qi_mul_qj, qj_mul_qi,
    qi_mul_qk, qk_mul_qi, qj_mul_qk, qk_mul_qj,
    lrMat_right_smul, lrMat_right_neg, kron_smul_left, kron_smul_right,
    hneg2, smul_smul]
  rw [lrMat_one, kron_one]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  field_simp [hne]
  ring

/-! ### `RMat`, `RInvMat`, and Equation (6) -/

noncomputable def RMat : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ :=
  kron (JInvMat 1) (JInvMat 1) * SMat * kron (JMat etaVal) (JMat etaVal)

noncomputable def RInvMat : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ :=
  kron (JInvMat etaVal) (JInvMat etaVal) * SMat * kron (JMat 1) (JMat 1)

lemma RMat_mul_RInvMat : RMat * RInvMat = 1 := by
  unfold RMat RInvMat
  calc kron (JInvMat 1) (JInvMat 1) * SMat * kron (JMat etaVal) (JMat etaVal) *
        (kron (JInvMat etaVal) (JInvMat etaVal) * SMat * kron (JMat 1) (JMat 1))
      = kron (JInvMat 1) (JInvMat 1) * SMat *
        (kron (JMat etaVal) (JMat etaVal) * kron (JInvMat etaVal) (JInvMat etaVal)) *
        SMat * kron (JMat 1) (JMat 1) := by simp [Matrix.mul_assoc]
    _ = kron (JInvMat 1) (JInvMat 1) * (SMat * SMat) * kron (JMat 1) (JMat 1) := by
        rw [kron_mul, JMat_mul_JInvMat etaVal_ne_zero, kron_one, Matrix.mul_one]
        simp [Matrix.mul_assoc]
    _ = kron (JInvMat 1) (JInvMat 1) * kron (JMat 1) (JMat 1) := by
        rw [SMat_sq, Matrix.mul_one]
    _ = 1 := by
        rw [kron_mul, JInvMat_mul_JMat one_ne_zero, kron_one]

lemma RInvMat_mul_RMat : RInvMat * RMat = 1 := by
  unfold RMat RInvMat
  calc kron (JInvMat etaVal) (JInvMat etaVal) * SMat * kron (JMat 1) (JMat 1) *
        (kron (JInvMat 1) (JInvMat 1) * SMat * kron (JMat etaVal) (JMat etaVal))
      = kron (JInvMat etaVal) (JInvMat etaVal) * SMat *
        (kron (JMat 1) (JMat 1) * kron (JInvMat 1) (JInvMat 1)) *
        SMat * kron (JMat etaVal) (JMat etaVal) := by simp [Matrix.mul_assoc]
    _ = kron (JInvMat etaVal) (JInvMat etaVal) * (SMat * SMat) * kron (JMat etaVal) (JMat etaVal) := by
        rw [kron_mul, JMat_mul_JInvMat one_ne_zero, kron_one, Matrix.mul_one]
        simp [Matrix.mul_assoc]
    _ = kron (JInvMat etaVal) (JInvMat etaVal) * kron (JMat etaVal) (JMat etaVal) := by
        rw [SMat_sq, Matrix.mul_one]
    _ = 1 := by
        rw [kron_mul, JInvMat_mul_JMat etaVal_ne_zero, kron_one]

/-- Equation (6): `R (K_{st} ⊗ K_{vu}) R⁻¹ = N⁰_{su} ⊗ N⁰_{vt}`. -/
lemma RMat_conj_KMat (s t u v : Fin 4) :
    RMat * kron (KMat s t) (KMat v u) * RInvMat = kron (N0Mat s u) (N0Mat v t) := by
  unfold RMat RInvMat KMat N0Mat
  rw [opMat_eq_conj, opMat_eq_conj, opMat_eq_conj, opMat_eq_conj]
  have hK : kron (JInvMat etaVal * lrMat (aElem s) (bElem t) * JMat etaVal)
                 (JInvMat etaVal * lrMat (aElem v) (bElem u) * JMat etaVal) =
      kron (JInvMat etaVal) (JInvMat etaVal) *
      kron (lrMat (aElem s) (bElem t)) (lrMat (aElem v) (bElem u)) *
      kron (JMat etaVal) (JMat etaVal) := by
    rw [kron_mul, kron_mul]
  have hN : kron (JInvMat 1 * lrMat (aElem s) (bElem u) * JMat 1)
                 (JInvMat 1 * lrMat (aElem v) (bElem t) * JMat 1) =
      kron (JInvMat 1) (JInvMat 1) *
      kron (lrMat (aElem s) (bElem u)) (lrMat (aElem v) (bElem t)) *
      kron (JMat 1) (JMat 1) := by
    rw [kron_mul, kron_mul]
  rw [hK, hN]
  calc kron (JInvMat 1) (JInvMat 1) * SMat * kron (JMat etaVal) (JMat etaVal) *
        (kron (JInvMat etaVal) (JInvMat etaVal) *
         kron (lrMat (aElem s) (bElem t)) (lrMat (aElem v) (bElem u)) *
         kron (JMat etaVal) (JMat etaVal)) *
        (kron (JInvMat etaVal) (JInvMat etaVal) * SMat * kron (JMat 1) (JMat 1))
      = kron (JInvMat 1) (JInvMat 1) * SMat *
        (kron (JMat etaVal) (JMat etaVal) * kron (JInvMat etaVal) (JInvMat etaVal)) *
        kron (lrMat (aElem s) (bElem t)) (lrMat (aElem v) (bElem u)) *
        (kron (JMat etaVal) (JMat etaVal) * kron (JInvMat etaVal) (JInvMat etaVal)) *
        SMat * kron (JMat 1) (JMat 1) := by simp [Matrix.mul_assoc]
    _ = kron (JInvMat 1) (JInvMat 1) *
        (SMat * kron (lrMat (aElem s) (bElem t)) (lrMat (aElem v) (bElem u))) *
        SMat * kron (JMat 1) (JMat 1) := by
        rw [kron_mul, JMat_mul_JInvMat etaVal_ne_zero, kron_one]
        simp [Matrix.mul_assoc]
    _ = kron (JInvMat 1) (JInvMat 1) *
        kron (lrMat (aElem s) (bElem u)) (lrMat (aElem v) (bElem t)) *
        (SMat * SMat) * kron (JMat 1) (JMat 1) := by
        rw [SMat_intertwine]
        simp [Matrix.mul_assoc]
    _ = kron (JInvMat 1) (JInvMat 1) *
        kron (lrMat (aElem s) (bElem u)) (lrMat (aElem v) (bElem t)) *
        kron (JMat 1) (JMat 1) := by
        rw [SMat_sq, Matrix.mul_one]

/-- Key formula for `(K_{st} ⊗ K_{vu}) R⁻¹` used in Section 2 positivity. -/
lemma KMat_kron_mul_RInvMat (s t u v : Fin 4) :
    kron (KMat s t) (KMat v u) * RInvMat =
      kron (JInvMat etaVal) (JInvMat etaVal) * SMat *
      kron (lrMat (aElem s) (bElem u) * JMat 1) (lrMat (aElem v) (bElem t) * JMat 1) := by
  have h1 := congr_arg (RInvMat * ·) (RMat_conj_KMat s t u v)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, RInvMat_mul_RMat, Matrix.one_mul] at h1
  rw [h1]
  unfold RInvMat N0Mat
  rw [opMat_eq_conj, opMat_eq_conj]
  have hN : kron (JInvMat 1 * lrMat (aElem s) (bElem u) * JMat 1)
                 (JInvMat 1 * lrMat (aElem v) (bElem t) * JMat 1) =
      kron (JInvMat 1) (JInvMat 1) *
      kron (lrMat (aElem s) (bElem u) * JMat 1) (lrMat (aElem v) (bElem t) * JMat 1) := by
    rw [kron_mul]
    simp [Matrix.mul_assoc]
  rw [hN]
  calc kron (JInvMat etaVal) (JInvMat etaVal) * SMat * kron (JMat 1) (JMat 1) *
        (kron (JInvMat 1) (JInvMat 1) *
         kron (lrMat (aElem s) (bElem u) * JMat 1) (lrMat (aElem v) (bElem t) * JMat 1))
      = kron (JInvMat etaVal) (JInvMat etaVal) * SMat *
        (kron (JMat 1) (JMat 1) * kron (JInvMat 1) (JInvMat 1)) *
        kron (lrMat (aElem s) (bElem u) * JMat 1) (lrMat (aElem v) (bElem t) * JMat 1) := by
          simp [Matrix.mul_assoc]
    _ = kron (JInvMat etaVal) (JInvMat etaVal) * SMat *
        kron (lrMat (aElem s) (bElem u) * JMat 1) (lrMat (aElem v) (bElem t) * JMat 1) := by
        rw [kron_mul, JMat_mul_JInvMat one_ne_zero, kron_one, Matrix.mul_one]

/-! ### Rank-1 diagonal sums `H0` and `H0'` -/

def H0Mat : Matrix (Fin 4) (Fin 4) ℚ := ∑ s : Fin 4, KMat s s
def H0'Mat : Matrix (Fin 4) (Fin 4) ℚ := ∑ s : Fin 4, N0Mat s s

lemma H0Mat_entry (r c : Fin 4) :
    H0Mat r c = trd (qe * zVec etaVal c) := by
  simp only [H0Mat, KMat, Matrix.sum_apply, opMat]
  change ∑ s : Fin 4, coordsLin etaVal r (aElem s * zVec etaVal c * bElem s) = _
  rw [← map_sum, sum_aElem_mul_bElem]
  simp [coordsLin, coords, qe]
  ring

lemma H0Mat_sq : H0Mat * H0Mat = (8 * (1 + dVal)) • H0Mat := by
  ext r c
  simp only [Matrix.mul_apply, H0Mat_entry, Matrix.smul_apply, smul_eq_mul]
  have hsum : ∑ k : Fin 4, trd (qe * zVec etaVal k) = 8 * (1 + dVal) := by
    simp [Fin.sum_univ_four, trd, qe, zVec]
    ring
  rw [← Finset.sum_mul, hsum]

lemma trace_H0Mat : Matrix.trace H0Mat = 8 * (1 + dVal) := by
  simp only [Matrix.trace, Matrix.diag, H0Mat_entry]
  simp [Fin.sum_univ_four, trd, qe, zVec]
  ring

lemma H0Mat_rank_one (r₁ c₁ r₂ c₂ : Fin 4) :
    H0Mat r₁ c₁ * H0Mat r₂ c₂ = H0Mat r₁ c₂ * H0Mat r₂ c₁ := by
  simp [H0Mat_entry]; ring

/-- Column matrix `W0 = ∑_{s,u} N0_{su} ⊗ N0_{us} = R (H0 ⊗ H0) R⁻¹`. -/
def W0Mat : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ :=
  ∑ s : Fin 4, ∑ u : Fin 4, kron (N0Mat s u) (N0Mat u s)

lemma W0Mat_eq_conj : W0Mat = RMat * kron H0Mat H0Mat * RInvMat := by
  have hk : kron H0Mat H0Mat = ∑ s : Fin 4, ∑ u : Fin 4, kron (KMat s s) (KMat u u) := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [kron, H0Mat, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hk, Matrix.mul_sum, Matrix.sum_mul]
  unfold W0Mat
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (RMat_conj_KMat s s u u).symm

lemma W0Mat_rank_one (p₁ q₁ p₂ q₂ : Fin 4 × Fin 4) :
    W0Mat p₁ q₁ * W0Mat p₂ q₂ = W0Mat p₁ q₂ * W0Mat p₂ q₁ := by
  rw [W0Mat_eq_conj]
  have hfactor : ∀ p q : Fin 4 × Fin 4,
      (RMat * kron H0Mat H0Mat * RInvMat) p q =
        (∑ a : Fin 4 × Fin 4, RMat p a) *
        (∑ b : Fin 4 × Fin 4, trd (qe * zVec etaVal b.1) * trd (qe * zVec etaVal b.2) * RInvMat b q) := by
    intro p q
    simp only [Matrix.mul_apply, kron, H0Mat_entry, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hfactor p₁ q₁, hfactor p₂ q₂, hfactor p₁ q₂, hfactor p₂ q₁]
  ring

end Quat
end RevCA

-- ===== RevCA.Positivity =====
namespace RevCA
open Quat

/-! ## Section 2: `L¹`-norm positivity bounds and positive integer matrices `M, N, U, V, W` -/

def qNorm1 (x : Quat) : ℚ := |x.c0| + |x.c1| + |x.c2| + |x.c3|

lemma qNorm1_nonneg (x : Quat) : 0 ≤ qNorm1 x := by
  unfold qNorm1; positivity

lemma qNorm1_add_le (x y : Quat) : qNorm1 (x + y) ≤ qNorm1 x + qNorm1 y := by
  unfold qNorm1
  simp only [add_c0, add_c1, add_c2, add_c3]
  have h0 := abs_add_le x.c0 y.c0
  have h1 := abs_add_le x.c1 y.c1
  have h2 := abs_add_le x.c2 y.c2
  have h3 := abs_add_le x.c3 y.c3
  linarith

lemma qNorm1_sub_le (x y : Quat) : qNorm1 (x - y) ≤ qNorm1 x + qNorm1 y := by
  unfold qNorm1
  simp only [sub_c0, sub_c1, sub_c2, sub_c3]
  have h0 := abs_sub x.c0 y.c0
  have h1 := abs_sub x.c1 y.c1
  have h2 := abs_sub x.c2 y.c2
  have h3 := abs_sub x.c3 y.c3
  linarith

lemma qNorm1_smul (q : ℚ) (x : Quat) : qNorm1 (q • x) = |q| * qNorm1 x := by
  unfold qNorm1
  simp only [smul_c0, smul_c1, smul_c2, smul_c3, abs_mul]
  ring

lemma qNorm1_qe : qNorm1 qe = 2 := by
  unfold qNorm1 qe; norm_num

lemma qNorm1_stdBasis (m : Fin 4) : qNorm1 (stdBasisElem m) = 1 := by
  fin_cases m <;> simp [qNorm1, qi, qj, qk]

lemma qNorm1_mul_le (x y : Quat) : qNorm1 (x * y) ≤ qNorm1 x * qNorm1 y := by
  have hd_abs : |dVal| ≤ 1 := by
    rw [abs_of_pos dVal_pos]; exact le_of_lt dVal_lt_one
  have hd_nonneg : 0 ≤ |dVal| := abs_nonneg _
  have hmul_d : ∀ a b : ℚ, |dVal| * |a| * |b| ≤ |a| * |b| := fun a b => by
    have hab : 0 ≤ |a| * |b| := by positivity
    nlinarith
  have h0 : |(x * y).c0| ≤ |x.c0| * |y.c0| + |x.c1| * |y.c1| + |x.c2| * |y.c2| + |x.c3| * |y.c3| := by
    simp only [mul_c0]
    have t1 := abs_add_le (x.c0 * y.c0 + dVal * x.c1 * y.c1 - x.c2 * y.c2) (dVal * x.c3 * y.c3)
    have t2 := abs_sub (x.c0 * y.c0 + dVal * x.c1 * y.c1) (x.c2 * y.c2)
    have t3 := abs_add_le (x.c0 * y.c0) (dVal * x.c1 * y.c1)
    have s1 := hmul_d x.c1 y.c1
    have s3 := hmul_d x.c3 y.c3
    simp only [abs_mul] at t1 t2 t3
    linarith
  have h1 : |(x * y).c1| ≤ |x.c0| * |y.c1| + |x.c1| * |y.c0| + |x.c2| * |y.c3| + |x.c3| * |y.c2| := by
    simp only [mul_c1]
    have t1 := abs_sub (x.c0 * y.c1 + x.c1 * y.c0 + x.c2 * y.c3) (x.c3 * y.c2)
    have t2 := abs_add_le (x.c0 * y.c1 + x.c1 * y.c0) (x.c2 * y.c3)
    have t3 := abs_add_le (x.c0 * y.c1) (x.c1 * y.c0)
    simp only [abs_mul] at t1 t2 t3
    linarith
  have h2 : |(x * y).c2| ≤ |x.c0| * |y.c2| + |x.c2| * |y.c0| + |x.c1| * |y.c3| + |x.c3| * |y.c1| := by
    simp only [mul_c2]
    have t1 := abs_add_le (x.c0 * y.c2 + x.c2 * y.c0) (dVal * (x.c1 * y.c3 - x.c3 * y.c1))
    have t2 := abs_add_le (x.c0 * y.c2) (x.c2 * y.c0)
    have t3 : |dVal| * |x.c1 * y.c3 - x.c3 * y.c1| ≤ |x.c1| * |y.c3| + |x.c3| * |y.c1| := by
      have s := abs_sub (x.c1 * y.c3) (x.c3 * y.c1)
      simp only [abs_mul] at s
      have hnn : 0 ≤ |x.c1 * y.c3 - x.c3 * y.c1| := abs_nonneg _
      nlinarith
    simp only [abs_mul] at t1 t2
    linarith
  have h3 : |(x * y).c3| ≤ |x.c0| * |y.c3| + |x.c3| * |y.c0| + |x.c1| * |y.c2| + |x.c2| * |y.c1| := by
    simp only [mul_c3]
    have t1 := abs_sub (x.c0 * y.c3 + x.c3 * y.c0 + x.c1 * y.c2) (x.c2 * y.c1)
    have t2 := abs_add_le (x.c0 * y.c3 + x.c3 * y.c0) (x.c1 * y.c2)
    have t3 := abs_add_le (x.c0 * y.c3) (x.c3 * y.c0)
    simp only [abs_mul] at t1 t2 t3
    linarith
  unfold qNorm1
  linarith

/-! ### `L¹` norm on `D ⊗ D` (`Fin 4 × Fin 4 → ℚ`) and operator norm of `S` -/

def tNorm1 (v : Fin 4 × Fin 4 → ℚ) : ℚ := ∑ p : Fin 4 × Fin 4, |v p|

noncomputable def pureTensor (x y : Quat) : Fin 4 × Fin 4 → ℚ := fun p => toVec x p.1 * toVec y p.2

lemma tNorm1_nonneg (v : Fin 4 × Fin 4 → ℚ) : 0 ≤ tNorm1 v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma tNorm1_add_le (u v : Fin 4 × Fin 4 → ℚ) : tNorm1 (u + v) ≤ tNorm1 u + tNorm1 v := by
  unfold tNorm1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => abs_add_le (u p) (v p)

lemma tNorm1_pureTensor (x y : Quat) : tNorm1 (pureTensor x y) = qNorm1 x * qNorm1 y := by
  unfold tNorm1 pureTensor qNorm1
  rw [Fintype.sum_prod_type]
  simp only [abs_mul, ← Finset.mul_sum, ← Finset.sum_mul, Fin.sum_univ_four,
    toVec_0, toVec_1, toVec_2, toVec_3]

lemma qNorm1_eq_sum_toVec (x : Quat) : qNorm1 x = ∑ i : Fin 4, |toVec x i| := by
  simp [qNorm1, Fin.sum_univ_four]

lemma SMat_mulVec_pureTensor (x y : Quat) :
    SMat.mulVec (pureTensor x y) =
      ∑ m : Fin 4, omegaCoeff m • pureTensor (x * stdBasisElem m) (y * stdBasisElem m) := by
  ext ⟨r1, r2⟩
  simp only [Matrix.mulVec, dotProduct, SMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    kron, pureTensor, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type]
  have h1 : toVec (x * stdBasisElem m) r1 = (lrMat 1 (stdBasisElem m)).mulVec (toVec x) r1 := by
    have := toVec_mul_eq 1 (stdBasisElem m) x
    simpa using congr_fun this r1
  have h2 : toVec (y * stdBasisElem m) r2 = (lrMat 1 (stdBasisElem m)).mulVec (toVec y) r2 := by
    have := toVec_mul_eq 1 (stdBasisElem m) y
    simpa using congr_fun this r2
  rw [h1, h2]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c2 _ => Finset.sum_congr rfl fun c1 _ => ?_
  ring

lemma tNorm1_SMat_mulVec_le (v : Fin 4 × Fin 4 → ℚ) :
    tNorm1 (SMat.mulVec v) ≤ (201 / 100 : ℚ) * tNorm1 v := by
  have hcol : ∀ q : Fin 4 × Fin 4, ∑ p : Fin 4 × Fin 4, |SMat p q| ≤ 1 + 1 / dVal := by
    intro ⟨q1, q2⟩
    have hEq : (fun p => SMat p (q1, q2)) = SMat.mulVec (pureTensor (stdBasisElem q1) (stdBasisElem q2)) := by
      ext p
      simp only [Matrix.mulVec, dotProduct, pureTensor, Fintype.sum_prod_type]
      have hstd : ∀ (i j : Fin 4), toVec (stdBasisElem i) j = if i = j then 1 else 0 := by
        intro i j; fin_cases i <;> fin_cases j <;> simp [qi, qj, qk]
      simp [hstd]
    calc ∑ p : Fin 4 × Fin 4, |SMat p (q1, q2)|
        = tNorm1 (SMat.mulVec (pureTensor (stdBasisElem q1) (stdBasisElem q2))) := by
            unfold tNorm1
            exact Finset.sum_congr rfl fun p _ => by rw [congr_fun hEq p]
      _ = tNorm1 (∑ m : Fin 4, omegaCoeff m •
            pureTensor (stdBasisElem q1 * stdBasisElem m) (stdBasisElem q2 * stdBasisElem m)) := by
            rw [SMat_mulVec_pureTensor]
      _ ≤ ∑ m : Fin 4, |omegaCoeff m| *
            tNorm1 (pureTensor (stdBasisElem q1 * stdBasisElem m) (stdBasisElem q2 * stdBasisElem m)) := by
            unfold tNorm1
            calc ∑ p : Fin 4 × Fin 4, |∑ m : Fin 4, omegaCoeff m *
                    pureTensor (stdBasisElem q1 * stdBasisElem m) (stdBasisElem q2 * stdBasisElem m) p|
                ≤ ∑ p : Fin 4 × Fin 4, ∑ m : Fin 4, |omegaCoeff m| *
                    |pureTensor (stdBasisElem q1 * stdBasisElem m) (stdBasisElem q2 * stdBasisElem m) p| := by
                  refine Finset.sum_le_sum fun p _ => ?_
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                  refine Finset.sum_le_sum fun m _ => by rw [abs_mul]
              _ = ∑ m : Fin 4, |omegaCoeff m| * ∑ p : Fin 4 × Fin 4,
                    |pureTensor (stdBasisElem q1 * stdBasisElem m) (stdBasisElem q2 * stdBasisElem m) p| := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ m : Fin 4, |omegaCoeff m| * 1 := by
            refine Finset.sum_le_sum fun m _ => ?_
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            rw [tNorm1_pureTensor]
            have h1 : qNorm1 (stdBasisElem q1 * stdBasisElem m) ≤ 1 := by
              have := qNorm1_mul_le (stdBasisElem q1) (stdBasisElem m)
              rw [qNorm1_stdBasis, qNorm1_stdBasis] at this; linarith
            have h2 : qNorm1 (stdBasisElem q2 * stdBasisElem m) ≤ 1 := by
              have := qNorm1_mul_le (stdBasisElem q2) (stdBasisElem m)
              rw [qNorm1_stdBasis, qNorm1_stdBasis] at this; linarith
            have hn1 := qNorm1_nonneg (stdBasisElem q1 * stdBasisElem m)
            have hn2 := qNorm1_nonneg (stdBasisElem q2 * stdBasisElem m)
            nlinarith
      _ = 1 + 1 / dVal := by
            simp only [Fin.sum_univ_four, omegaCoeff_0, omegaCoeff_1, omegaCoeff_2, omegaCoeff_3,
              mul_one]
            have hd : 0 < 2 * dVal := by linarith [dVal_pos]
            rw [abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2),
                abs_of_neg (by norm_num : -(1 / 2 : ℚ) < 0),
                abs_of_pos (div_pos one_pos hd)]
            ring
  have h201 : 1 + 1 / dVal ≤ 201 / 100 := by
    unfold dVal deltaVal hVal; norm_num
  calc tNorm1 (SMat.mulVec v)
      = ∑ p : Fin 4 × Fin 4, |∑ q : Fin 4 × Fin 4, SMat p q * v q| := rfl
    _ ≤ ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4, |SMat p q| * |v q| := by
        refine Finset.sum_le_sum fun p _ => ?_
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        refine Finset.sum_le_sum fun q _ => by rw [abs_mul]
    _ = ∑ q : Fin 4 × Fin 4, (∑ p : Fin 4 × Fin 4, |SMat p q|) * |v q| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ q : Fin 4 × Fin 4, (201 / 100 : ℚ) * |v q| := by
        refine Finset.sum_le_sum fun q _ => ?_
        exact mul_le_mul_of_nonneg_right (le_trans (hcol q) h201) (abs_nonneg _)
    _ = (201 / 100 : ℚ) * tNorm1 v := (Finset.mul_sum _ _ _).symm

/-- `‖S(e ⊗ e) - e ⊗ e‖₁ ≤ 12 δ` (in fact `= δ + δ/d < 3 δ`). -/
lemma tNorm1_SMat_qe_sub :
    tNorm1 (SMat.mulVec (pureTensor qe qe) - pureTensor qe qe) ≤ 12 * deltaVal := by
  rw [SMat_mulVec_pureTensor]
  have h0 : qe * stdBasisElem 0 = ⟨1, 1, 0, 0⟩ := by apply Quat.ext <;> simp [qe]
  have h1 : qe * stdBasisElem 1 = ⟨dVal, 1, 0, 0⟩ := by apply Quat.ext <;> simp [qe, qi]
  have h2 : qe * stdBasisElem 2 = ⟨0, 0, 1, 1⟩ := by apply Quat.ext <;> simp [qe, qj]
  have h3 : qe * stdBasisElem 3 = ⟨0, 0, dVal, 1⟩ := by apply Quat.ext <;> simp [qe, qk]
  have hne : dVal ≠ 0 := dVal_ne_zero
  have hd : 0 < dVal := dVal_pos
  have hdel : 0 < deltaVal := deltaVal_pos
  have h1d : dVal = 1 - deltaVal := rfl
  unfold tNorm1
  rw [Fintype.sum_prod_type]
  simp only [Pi.sub_apply, Finset.sum_apply, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, omegaCoeff_0, omegaCoeff_1, omegaCoeff_2, omegaCoeff_3,
    h0, h1, h2, h3, pureTensor, toVec_0, toVec_1, toVec_2, toVec_3]
  simp only [qe, mul_zero, zero_mul, add_zero, zero_add, sub_zero, abs_zero]
  have e00 : 1 / 2 * (1 * 1) + 1 / (2 * dVal) * (dVal * dVal) - 1 * 1 = -(deltaVal / 2) := by
    field_simp [hne]; rw [h1d]; ring
  have e01 : 1 / 2 * (1 * 1) + 1 / (2 * dVal) * (dVal * 1) - 1 * 1 = 0 := by
    field_simp [hne]; ring
  have e10 : 1 / 2 * (1 * 1) + 1 / (2 * dVal) * (1 * dVal) - 1 * 1 = 0 := by
    field_simp [hne]; ring
  have e11 : 1 / 2 * (1 * 1) + 1 / (2 * dVal) * (1 * 1) - 1 * 1 = deltaVal / (2 * dVal) := by
    field_simp [hne]; rw [h1d]; ring
  have e22 : -(1 / 2) * (1 * 1) + 1 / (2 * dVal) * (dVal * dVal) = -(deltaVal / 2) := by
    field_simp [hne]; rw [h1d]; ring
  have e23 : -(1 / 2) * (1 * 1) + 1 / (2 * dVal) * (dVal * 1) = 0 := by
    field_simp [hne]; ring
  have e32 : -(1 / 2) * (1 * 1) + 1 / (2 * dVal) * (1 * dVal) = 0 := by
    field_simp [hne]; ring
  have e33 : -(1 / 2) * (1 * 1) + 1 / (2 * dVal) * (1 * 1) = deltaVal / (2 * dVal) := by
    field_simp [hne]; rw [h1d]; ring
  simp only [e00, e01, e10, e11, e22, e23, e32, e33, add_zero, zero_add, abs_zero, abs_neg]
  rw [abs_of_pos (by positivity : 0 < deltaVal / 2),
      abs_of_pos (by positivity : 0 < deltaVal / (2 * dVal))]
  have hhalf : (1 / 2 : ℚ) ≤ dVal := by unfold dVal deltaVal hVal; norm_num
  have hdiv : deltaVal / (2 * dVal) ≤ deltaVal := by
    rw [div_le_iff₀ (by linarith : 0 < 2 * dVal)]
    nlinarith
  linarith

/-! ### Bounds on `J_t⁻¹` and Inequality (8) -/

def cConst (t : ℚ) : ℚ := (1 + 1 / t) / 4

lemma abs_JInvMat_le {t : ℚ} (ht : 0 < t) (s r : Fin 4) :
    |JInvMat t s r| ≤ cConst t := by
  have hinv : 0 < t⁻¹ := by positivity
  unfold JInvMat cConst coords
  fin_cases s <;> fin_cases r <;>
    simp [qi, qj, qk, div_eq_mul_inv, abs_of_pos ht] <;>
    (try (rw [abs_le]; constructor)) <;> linarith

lemma coords_qe (t : ℚ) (s : Fin 4) : coords t qe s = 1 / 4 := by
  simp [coords, qe]

lemma abs_coords_le {t : ℚ} (ht : 0 < t) (x : Quat) (s : Fin 4) :
    |coords t x s| ≤ cConst t * qNorm1 x := by
  rw [coords_eq_mulVec, qNorm1_eq_sum_toVec]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun r _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_JInvMat_le ht s r) (abs_nonneg _)

lemma abs_kron_JInvMat_mulVec_le {t : ℚ} (ht : 0 < t) (v : Fin 4 × Fin 4 → ℚ) (p : Fin 4 × Fin 4) :
    |((kron (JInvMat t) (JInvMat t)).mulVec v) p| ≤ (cConst t) ^ 2 * tNorm1 v := by
  simp only [Matrix.mulVec, dotProduct, kron, tNorm1, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun q _ => ?_
  rw [abs_mul, abs_mul]
  have h1 := abs_JInvMat_le ht p.1 q.1
  have h2 := abs_JInvMat_le ht p.2 q.2
  have hc : 0 ≤ cConst t := by unfold cConst; positivity
  have hprod : |JInvMat t p.1 q.1| * |JInvMat t p.2 q.2| ≤ (cConst t) ^ 2 := by
    rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) hc
  exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _)

lemma kron_JInvMat_pureTensor_qe (t : ℚ) (p : Fin 4 × Fin 4) :
    ((kron (JInvMat t) (JInvMat t)).mulVec (pureTensor qe qe)) p = 1 / 16 := by
  simp only [Matrix.mulVec, dotProduct, kron, pureTensor, Fintype.sum_prod_type]
  have h1 : ∑ q1 : Fin 4, JInvMat t p.1 q1 * toVec qe q1 = 1 / 4 := by
    have := congr_fun (coords_eq_mulVec t qe) p.1
    rw [coords_qe] at this
    simpa [Matrix.mulVec, dotProduct] using this.symm
  have h2 : ∑ q2 : Fin 4, JInvMat t p.2 q2 * toVec qe q2 = 1 / 4 := by
    have := congr_fun (coords_eq_mulVec t qe) p.2
    rw [coords_qe] at this
    simpa [Matrix.mulVec, dotProduct] using this.symm
  calc ∑ q1 : Fin 4, ∑ q2 : Fin 4, JInvMat t p.1 q1 * JInvMat t p.2 q2 * (toVec qe q1 * toVec qe q2)
      = (∑ q1 : Fin 4, JInvMat t p.1 q1 * toVec qe q1) *
        (∑ q2 : Fin 4, JInvMat t p.2 q2 * toVec qe q2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q2 _ => by ring
    _ = 1 / 16 := by rw [h1, h2]; norm_num

/-- Equation (8): if `‖x - e‖₁, ‖y - e‖₁ ≤ w`, every entry of `(J_t⁻¹ ⊗ J_t⁻¹) S (x ⊗ y)`
is within `c_t² (2.01 (4w + w²) + 12 δ)` of `1/16`. -/
lemma ineq8 {t w : ℚ} (ht : 0 < t) (hw : 0 ≤ w) {x y : Quat}
    (hx : qNorm1 (x - qe) ≤ w) (hy : qNorm1 (y - qe) ≤ w) (p : Fin 4 × Fin 4) :
    |((kron (JInvMat t) (JInvMat t) * SMat).mulVec (pureTensor x y)) p - 1 / 16| ≤
      (cConst t) ^ 2 * (201 / 100 * (4 * w + w ^ 2) + 12 * deltaVal) := by
  have hdiff : pureTensor x y - pureTensor qe qe =
      pureTensor qe (y - qe) + pureTensor (x - qe) qe + pureTensor (x - qe) (y - qe) := by
    ext ⟨r1, r2⟩
    simp only [Pi.sub_apply, Pi.add_apply, pureTensor, map_sub]
    ring
  have hndiff : tNorm1 (pureTensor x y - pureTensor qe qe) ≤ 4 * w + w ^ 2 := by
    rw [hdiff]
    have h1 := tNorm1_add_le (pureTensor qe (y - qe) + pureTensor (x - qe) qe)
                             (pureTensor (x - qe) (y - qe))
    have h2 := tNorm1_add_le (pureTensor qe (y - qe)) (pureTensor (x - qe) qe)
    rw [tNorm1_pureTensor] at h1
    rw [tNorm1_pureTensor, tNorm1_pureTensor, qNorm1_qe] at h2
    have hnx := qNorm1_nonneg (x - qe)
    have hny := qNorm1_nonneg (y - qe)
    nlinarith
  have hSdiff : tNorm1 (SMat.mulVec (pureTensor x y) - pureTensor qe qe) ≤
      201 / 100 * (4 * w + w ^ 2) + 12 * deltaVal := by
    have hsplit : SMat.mulVec (pureTensor x y) - pureTensor qe qe =
        SMat.mulVec (pureTensor x y - pureTensor qe qe) +
        (SMat.mulVec (pureTensor qe qe) - pureTensor qe qe) := by
      ext q; simp [Matrix.mulVec_sub]
    rw [hsplit]
    have h1 := tNorm1_add_le (SMat.mulVec (pureTensor x y - pureTensor qe qe))
                             (SMat.mulVec (pureTensor qe qe) - pureTensor qe qe)
    have h2 := tNorm1_SMat_mulVec_le (pureTensor x y - pureTensor qe qe)
    have h3 := tNorm1_SMat_qe_sub
    linarith
  rw [← Matrix.mulVec_mulVec, ← kron_JInvMat_pureTensor_qe t p]
  have hsub : ((kron (JInvMat t) (JInvMat t)).mulVec (SMat.mulVec (pureTensor x y))) p -
      ((kron (JInvMat t) (JInvMat t)).mulVec (pureTensor qe qe)) p =
      ((kron (JInvMat t) (JInvMat t)).mulVec (SMat.mulVec (pureTensor x y) - pureTensor qe qe)) p := by
    simp [Matrix.mulVec_sub]
  rw [hsub]
  refine le_trans (abs_kron_JInvMat_mulVec_le ht _ p) ?_
  exact mul_le_mul_of_nonneg_left hSdiff (sq_nonneg _)

/-- Strict positivity of `RMat`. -/
lemma RMat_pos (p q : Fin 4 × Fin 4) : 0 < RMat p q := by
  have hcol : RMat p q =
      ((kron (JInvMat 1) (JInvMat 1) * SMat).mulVec (pureTensor (zVec etaVal q.1) (zVec etaVal q.2))) p := by
    unfold RMat
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, kron, JMat, pureTensor]
  rw [hcol]
  have hz : ∀ c : Fin 4, qNorm1 (zVec etaVal c - qe) ≤ 3 * etaVal := by
    intro c; fin_cases c <;> simp [qNorm1, zVec, qe, etaVal] <;> norm_num
  have hb := ineq8 one_pos (by unfold etaVal; norm_num : (0 : ℚ) ≤ 3 * etaVal)
    (hz q.1) (hz q.2) p
  have hnum : (cConst 1) ^ 2 * (201 / 100 * (4 * (3 * etaVal) + (3 * etaVal) ^ 2) + 12 * deltaVal) < 1 / 16 := by
    unfold cConst etaVal deltaVal hVal; norm_num
  have hlt := lt_of_le_of_lt hb hnum
  linarith [(abs_lt.mp hlt).1]

/-! ### Inequality (9) and strict positivity of `KMat`, `N0Mat`, and `(K ⊗ K) R⁻¹` -/

lemma qNorm1_aElem_sub_qe (s : Fin 4) : qNorm1 (aElem s - qe) ≤ 3 * hVal := by
  fin_cases s <;> simp [qNorm1, aElem, zVec, qe, hVal] <;> norm_num

lemma qNorm1_bElem_sub_qe (t : Fin 4) : qNorm1 (bElem t - qe) ≤ 3 * hVal := by
  fin_cases t <;> simp [qNorm1, bElem, qe, dVal, deltaVal, hVal] <;> norm_num

lemma qNorm1_zVec_le {ρ : ℚ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (c : Fin 4) :
    qNorm1 (zVec ρ c) ≤ 5 := by
  fin_cases c <;> simp [qNorm1, zVec] <;>
    (have h1 : |ρ| = ρ := abs_of_nonneg hρ0
     have h2 : |1 + ρ| = 1 + ρ := abs_of_nonneg (by linarith)
     have h3 : |1 + -ρ| = 1 - ρ := by rw [abs_of_nonneg (by linarith)]; ring
     simp [h1, h2, h3]; linarith)

lemma qNorm1_eze_sub {ρ : ℚ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (c : Fin 4) :
    qNorm1 (qe * zVec ρ c * qe - (4 + 2 * ρ * signEps c) • qe) ≤ 9 * deltaVal := by
  have hd : dVal = 1 - deltaVal := rfl
  have hdel : 0 ≤ deltaVal := le_of_lt deltaVal_pos
  have hc0 : (qe * zVec ρ c * qe - (4 + 2 * ρ * signEps c) • qe).c0 =
      -(3 + 2 * ρ * signEps c) * deltaVal := by
    simp [qe, zVec, hd]; ring
  have hc1 : (qe * zVec ρ c * qe - (4 + 2 * ρ * signEps c) • qe).c1 =
      -(1 + ρ * signEps c) * deltaVal := by
    simp [qe, zVec, hd]; ring
  have hc2 : (qe * zVec ρ c * qe - (4 + 2 * ρ * signEps c) • qe).c2 =
      ρ * signNu c * deltaVal := by
    simp [qe, zVec, hd]; ring
  have hc3 : (qe * zVec ρ c * qe - (4 + 2 * ρ * signEps c) • qe).c3 =
      ρ * signEps c * signNu c * deltaVal := by
    simp [qe, zVec, hd]; ring
  unfold qNorm1
  rw [hc0, hc1, hc2, hc3]
  have ha1 : |2 * ρ + -3| = 3 - 2 * ρ := by rw [abs_of_nonpos (by linarith)]; ring
  have ha2 : |-(2 * ρ) + -3| = 3 + 2 * ρ := by rw [abs_of_nonpos (by linarith)]; ring
  have hb1 : |ρ + -1| = 1 - ρ := by rw [abs_of_nonpos (by linarith)]; ring
  have hb2 : |-ρ + -1| = 1 + ρ := by rw [abs_of_nonpos (by linarith)]; ring
  have hr : |ρ| = ρ := abs_of_nonneg hρ0
  fin_cases c <;>
    simp [abs_of_nonneg hdel, ha1, ha2, hb1, hb2, hr] <;>
    nlinarith

/-- Equation (9): `‖a_s z_c(ρ) b_t / m - e‖₁ ≤ 10⁻⁶` for `0 ≤ ρ ≤ 1`, `m = 4 + 2 ρ ε_c ≥ 2`. -/
lemma ineq9 {ρ : ℚ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (s t c : Fin 4) :
    let m := 4 + 2 * ρ * signEps c
    2 ≤ m ∧ qNorm1 ((1 / m) • (aElem s * zVec ρ c * bElem t) - qe) ≤ 1 / 1000000 := by
  intro m
  have hm : 2 ≤ m := by
    dsimp [m]; fin_cases c <;> simp <;> linarith
  refine ⟨hm, ?_⟩
  have hm_pos : 0 < m := by linarith
  have hrew : (1 / m) • (aElem s * zVec ρ c * bElem t) - qe =
      (1 / m) • ((qe * zVec ρ c * qe - m • qe) +
                 (aElem s - qe) * zVec ρ c * bElem t +
                 qe * zVec ρ c * (bElem t - qe)) := by
    apply Quat.ext <;> simp [smul_c0, smul_c1, smul_c2, smul_c3, add_c0, add_c1, add_c2, add_c3,
      sub_c0, sub_c1, sub_c2, sub_c3, mul_c0, mul_c1, mul_c2, mul_c3] <;>
      field_simp [ne_of_gt hm_pos] <;> ring
  rw [hrew, qNorm1_smul, abs_of_pos (by positivity : 0 < 1 / m)]
  have hb_norm : qNorm1 (bElem t) ≤ 2 + 3 * hVal := by
    have : bElem t = qe + (bElem t - qe) := by abel
    rw [this]
    have := qNorm1_add_le qe (bElem t - qe)
    linarith [qNorm1_qe, qNorm1_bElem_sub_qe t]
  have hz : qNorm1 (zVec ρ c) ≤ 5 := qNorm1_zVec_le hρ0 hρ1 c
  have ha : qNorm1 (aElem s - qe) ≤ 3 * hVal := qNorm1_aElem_sub_qe s
  have hb : qNorm1 (bElem t - qe) ≤ 3 * hVal := qNorm1_bElem_sub_qe t
  have hterm1 : qNorm1 (qe * zVec ρ c * qe - m • qe) ≤ 9 * deltaVal :=
    qNorm1_eze_sub hρ0 hρ1 c
  have hterm2 : qNorm1 ((aElem s - qe) * zVec ρ c * bElem t) ≤ (3 * hVal) * 5 * (2 + 3 * hVal) := by
    have t1 := qNorm1_mul_le ((aElem s - qe) * zVec ρ c) (bElem t)
    have t2 := qNorm1_mul_le (aElem s - qe) (zVec ρ c)
    have hn1 := qNorm1_nonneg (aElem s - qe)
    have hn2 := qNorm1_nonneg (zVec ρ c)
    have hn3 := qNorm1_nonneg (bElem t)
    have hn12 := qNorm1_nonneg ((aElem s - qe) * zVec ρ c)
    have hhh : 0 ≤ 3 * hVal := by positivity [hVal_pos]
    have t3 : qNorm1 ((aElem s - qe) * zVec ρ c) ≤ (3 * hVal) * 5 := by nlinarith
    nlinarith
  have hterm3 : qNorm1 (qe * zVec ρ c * (bElem t - qe)) ≤ 2 * 5 * (3 * hVal) := by
    have t1 := qNorm1_mul_le (qe * zVec ρ c) (bElem t - qe)
    have t2 := qNorm1_mul_le qe (zVec ρ c)
    rw [qNorm1_qe] at t2
    have hn2 := qNorm1_nonneg (zVec ρ c)
    have hn3 := qNorm1_nonneg (bElem t - qe)
    nlinarith
  have hsum : qNorm1 ((qe * zVec ρ c * qe - m • qe) +
      (aElem s - qe) * zVec ρ c * bElem t + qe * zVec ρ c * (bElem t - qe)) ≤
      9 * deltaVal + (3 * hVal) * 5 * (2 + 3 * hVal) + 2 * 5 * (3 * hVal) := by
    have s1 := qNorm1_add_le ((qe * zVec ρ c * qe - m • qe) + (aElem s - qe) * zVec ρ c * bElem t)
                             (qe * zVec ρ c * (bElem t - qe))
    have s2 := qNorm1_add_le (qe * zVec ρ c * qe - m • qe) ((aElem s - qe) * zVec ρ c * bElem t)
    linarith
  have hinv_le : 1 / m ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm
  have hsum_nn := qNorm1_nonneg ((qe * zVec ρ c * qe - m • qe) +
      (aElem s - qe) * zVec ρ c * bElem t + qe * zVec ρ c * (bElem t - qe))
  have hnum : (1 / 2 : ℚ) * (9 * deltaVal + 3 * hVal * 5 * (2 + 3 * hVal) + 2 * 5 * (3 * hVal)) ≤
      1 / 1000000 := by
    unfold deltaVal hVal; norm_num
  nlinarith

lemma opMat_pos_of_rho {ρ : ℚ} (hρ_lo : etaVal ≤ ρ) (hρ_hi : ρ ≤ 1) (s t r c : Fin 4) :
    0 < opMat ρ (aElem s) (bElem t) r c := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le etaVal_pos hρ_lo
  obtain ⟨hm, h9⟩ := ineq9 (le_of_lt hρ0) hρ_hi s t c
  have hm_pos : 0 < 4 + 2 * ρ * signEps c := by linarith
  set m := 4 + 2 * ρ * signEps c
  set x := (1 / m) • (aElem s * zVec ρ c * bElem t)
  have hdiff : coords ρ x r - 1 / 4 = coords ρ (x - qe) r := by
    rw [← coords_qe ρ r]
    change coordsLin ρ r x - coordsLin ρ r qe = coordsLin ρ r (x - qe)
    rw [map_sub]
  have hc_le : cConst ρ ≤ 33 := by
    unfold cConst
    have h1 : 1 / ρ ≤ 1 / etaVal := one_div_le_one_div_of_le etaVal_pos hρ_lo
    unfold etaVal at h1
    linarith
  have habs : |coords ρ x r - 1 / 4| ≤ 33 / 1000000 := by
    rw [hdiff]
    have h1 := abs_coords_le hρ0 (x - qe) r
    have hnn := qNorm1_nonneg (x - qe)
    nlinarith
  have hxpos : 0 < coords ρ x r := by
    have := (abs_le.mp habs).1; linarith
  have hscale : opMat ρ (aElem s) (bElem t) r c = m * coords ρ x r := by
    change coordsLin ρ r (aElem s * zVec ρ c * bElem t) =
      m * coordsLin ρ r ((1 / m) • (aElem s * zVec ρ c * bElem t))
    rw [map_smul, smul_eq_mul]
    field_simp [ne_of_gt hm_pos]
  rw [hscale]
  exact mul_pos hm_pos hxpos

lemma KMat_pos (s t r c : Fin 4) : 0 < KMat s t r c :=
  opMat_pos_of_rho le_rfl (by unfold etaVal; norm_num) s t r c

lemma N0Mat_pos (s t r c : Fin 4) : 0 < N0Mat s t r c :=
  opMat_pos_of_rho (by unfold etaVal; norm_num) le_rfl s t r c

lemma KMat_kron_RInvMat_pos (s t u v : Fin 4) (p q : Fin 4 × Fin 4) :
    0 < (kron (KMat s t) (KMat v u) * RInvMat) p q := by
  rw [KMat_kron_mul_RInvMat]
  obtain ⟨hm1, h9_1⟩ := ineq9 (by norm_num : (0 : ℚ) ≤ 1) le_rfl s u q.1
  obtain ⟨hm2, h9_2⟩ := ineq9 (by norm_num : (0 : ℚ) ≤ 1) le_rfl v t q.2
  set m1 := 4 + 2 * (1 : ℚ) * signEps q.1
  set m2 := 4 + 2 * (1 : ℚ) * signEps q.2
  have hm1_pos : 0 < m1 := by linarith
  have hm2_pos : 0 < m2 := by linarith
  set x1 := (1 / m1) • (aElem s * zVec 1 q.1 * bElem u)
  set x2 := (1 / m2) • (aElem v * zVec 1 q.2 * bElem t)
  have hcol : (kron (JInvMat etaVal) (JInvMat etaVal) * SMat *
      kron (lrMat (aElem s) (bElem u) * JMat 1) (lrMat (aElem v) (bElem t) * JMat 1)) p q =
      (m1 * m2) * ((kron (JInvMat etaVal) (JInvMat etaVal) * SMat).mulVec (pureTensor x1 x2)) p := by
    have hvec1 : ∀ r1, (lrMat (aElem s) (bElem u) * JMat 1) r1 q.1 = m1 * toVec x1 r1 := by
      intro r1
      have htv : toVec (aElem s * zVec 1 q.1 * bElem u) r1 =
          ((lrMat (aElem s) (bElem u)).mulVec (toVec (zVec 1 q.1))) r1 :=
        congr_fun (toVec_mul_eq (aElem s) (bElem u) (zVec 1 q.1)) r1
      have hjm : (lrMat (aElem s) (bElem u) * JMat 1) r1 q.1 =
          ((lrMat (aElem s) (bElem u)).mulVec (toVec (zVec 1 q.1))) r1 := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, JMat]
      rw [hjm, ← htv]
      dsimp [x1]; rw [map_smul]; simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hm1_pos]
    have hvec2 : ∀ r2, (lrMat (aElem v) (bElem t) * JMat 1) r2 q.2 = m2 * toVec x2 r2 := by
      intro r2
      have htv : toVec (aElem v * zVec 1 q.2 * bElem t) r2 =
          ((lrMat (aElem v) (bElem t)).mulVec (toVec (zVec 1 q.2))) r2 :=
        congr_fun (toVec_mul_eq (aElem v) (bElem t) (zVec 1 q.2)) r2
      have hjm : (lrMat (aElem v) (bElem t) * JMat 1) r2 q.2 =
          ((lrMat (aElem v) (bElem t)).mulVec (toVec (zVec 1 q.2))) r2 := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, JMat]
      rw [hjm, ← htv]
      dsimp [x2]; rw [map_smul]; simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hm2_pos]
    change ∑ k : Fin 4 × Fin 4,
      (kron (JInvMat etaVal) (JInvMat etaVal) * SMat) p k *
        ((lrMat (aElem s) (bElem u) * JMat 1) k.1 q.1 * (lrMat (aElem v) (bElem t) * JMat 1) k.2 q.2) =
      (m1 * m2) * ∑ k : Fin 4 × Fin 4,
        (kron (JInvMat etaVal) (JInvMat etaVal) * SMat) p k * (toVec x1 k.1 * toVec x2 k.2)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hvec1 k.1, hvec2 k.2]; ring
  rw [hcol]
  have hb := ineq8 etaVal_pos (by norm_num : (0 : ℚ) ≤ 1 / 1000000) h9_1 h9_2 p
  have hnum : (cConst etaVal) ^ 2 *
      (201 / 100 * (4 * (1 / 1000000) + (1 / 1000000) ^ 2) + 12 * deltaVal) < 1 / 16 := by
    unfold cConst etaVal deltaVal hVal; norm_num
  have hlt := lt_of_le_of_lt hb hnum
  have hpos : 0 < ((kron (JInvMat etaVal) (JInvMat etaVal) * SMat).mulVec (pureTensor x1 x2)) p := by
    linarith [(abs_lt.mp hlt).1]
  exact mul_pos (mul_pos hm1_pos hm2_pos) hpos

/-! ### Clearing denominators to positive integer matrices `M, N, U, V, W` -/

lemma exists_nat_of_den_dvd {L : ℕ} {q : ℚ} (hL : 0 < L) (hdvd : q.den ∣ L) (hq : 0 < q) :
    ∃ n : ℕ, 0 < n ∧ (n : ℚ) = (L : ℚ) * q := by
  obtain ⟨k, hk⟩ := hdvd
  have hmul : (L : ℚ) * q = ((k * q.num : ℤ) : ℚ) := by
    rw [hk]; push_cast
    have hqden : (q.den : ℚ) * q = (q.num : ℚ) := by
      have := q.mul_den_eq_num; linarith
    calc (q.den : ℚ) * (k : ℚ) * q = (k : ℚ) * ((q.den : ℚ) * q) := by ring
      _ = (k : ℚ) * (q.num : ℚ) := by rw [hqden]
  have hpos_q : (0 : ℚ) < ((k * q.num : ℤ) : ℚ) := by
    rw [← hmul]; exact mul_pos (by exact_mod_cast hL) hq
  have hpos_z : (0 : ℤ) < k * q.num := by exact_mod_cast hpos_q
  refine ⟨(k * q.num).toNat, by omega, ?_⟩
  rw [hmul]
  have : ((k * q.num).toNat : ℤ) = k * q.num := Int.toNat_of_nonneg (le_of_lt hpos_z)
  exact_mod_cast this

lemma exists_int_of_den_dvd {L : ℕ} {q : ℚ} (hdvd : q.den ∣ L) :
    ∃ z : ℤ, (z : ℚ) = (L : ℚ) * q := by
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k * q.num, ?_⟩
  rw [hk]; push_cast
  have hqden : (q.den : ℚ) * q = (q.num : ℚ) := by
    have := q.mul_den_eq_num; linarith
  calc (k : ℚ) * (q.num : ℚ) = (k : ℚ) * ((q.den : ℚ) * q) := by rw [hqden]
    _ = (q.den : ℚ) * (k : ℚ) * q := by ring

lemma exists_common_den {α : Type*} [Fintype α] (f : α → ℚ) :
    ∃ L : ℕ, 0 < L ∧ ∀ a : α, (f a).den ∣ L := by
  refine ⟨∏ a : α, (f a).den, ?_, ?_⟩
  · exact Finset.prod_pos fun a _ => (f a).pos
  · exact fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a)

lemma exists_LVal :
    ∃ L : ℕ, 0 < L ∧
      (∀ s t r c : Fin 4, (KMat s t r c).den ∣ L) ∧
      (∀ s t r c : Fin 4, (N0Mat s t r c).den ∣ L) ∧
      (∀ p q : Fin 4 × Fin 4, (RMat p q).den ∣ L) ∧
      (∀ p q : Fin 4 × Fin 4, (RInvMat p q).den ∣ L) := by
  obtain ⟨L1, hL1, hd1⟩ := exists_common_den (fun x : Fin 4 × Fin 4 × Fin 4 × Fin 4 => KMat x.1 x.2.1 x.2.2.1 x.2.2.2)
  obtain ⟨L2, hL2, hd2⟩ := exists_common_den (fun x : Fin 4 × Fin 4 × Fin 4 × Fin 4 => N0Mat x.1 x.2.1 x.2.2.1 x.2.2.2)
  obtain ⟨L3, hL3, hd3⟩ := exists_common_den (fun x : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) => RMat x.1 x.2)
  obtain ⟨L4, hL4, hd4⟩ := exists_common_den (fun x : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) => RInvMat x.1 x.2)
  refine ⟨L1 * L2 * L3 * L4, by positivity, ?_, ?_, ?_, ?_⟩
  · intro s t r c
    exact dvd_trans (hd1 (s, t, r, c)) ⟨L2 * L3 * L4, by ring⟩
  · intro s t r c
    exact dvd_trans (hd2 (s, t, r, c)) ⟨L1 * L3 * L4, by ring⟩
  · intro p q
    exact dvd_trans (hd3 (p, q)) ⟨L1 * L2 * L4, by ring⟩
  · intro p q
    exact dvd_trans (hd4 (p, q)) ⟨L1 * L2 * L3, by ring⟩

/-- Common positive integer denominator `L` clearing all denominators of `K`, `N⁰`, `R`, `R⁻¹`. -/
noncomputable def LVal : ℕ := exists_LVal.choose

lemma LVal_pos : 0 < LVal := exists_LVal.choose_spec.1

lemma KMat_den_dvd_LVal (s t r c : Fin 4) : (KMat s t r c).den ∣ LVal :=
  exists_LVal.choose_spec.2.1 s t r c

lemma N0Mat_den_dvd_LVal (s t r c : Fin 4) : (N0Mat s t r c).den ∣ LVal :=
  exists_LVal.choose_spec.2.2.1 s t r c

lemma RMat_den_dvd_LVal (p q : Fin 4 × Fin 4) : (RMat p q).den ∣ LVal :=
  exists_LVal.choose_spec.2.2.2.1 p q

lemma RInvMat_den_dvd_LVal (p q : Fin 4 × Fin 4) : (RInvMat p q).den ∣ LVal :=
  exists_LVal.choose_spec.2.2.2.2 p q

noncomputable def K1Mat (s t : Fin 4) : Matrix (Fin 4) (Fin 4) ℕ :=
  fun r c => (exists_nat_of_den_dvd LVal_pos (KMat_den_dvd_LVal s t r c) (KMat_pos s t r c)).choose

lemma K1Mat_pos (s t r c : Fin 4) : 0 < K1Mat s t r c :=
  (exists_nat_of_den_dvd LVal_pos (KMat_den_dvd_LVal s t r c) (KMat_pos s t r c)).choose_spec.1

lemma K1Mat_cast (s t r c : Fin 4) : ((K1Mat s t r c : ℕ) : ℚ) = (LVal : ℚ) * KMat s t r c :=
  (exists_nat_of_den_dvd LVal_pos (KMat_den_dvd_LVal s t r c) (KMat_pos s t r c)).choose_spec.2

noncomputable def MMat (s t : Fin 4) : Matrix (Fin 4) (Fin 4) ℕ :=
  fun r c => LVal * K1Mat s t r c

lemma MMat_pos (s t r c : Fin 4) : 0 < MMat s t r c :=
  Nat.mul_pos LVal_pos (K1Mat_pos s t r c)

lemma MMat_cast (s t r c : Fin 4) : ((MMat s t r c : ℕ) : ℚ) = (LVal : ℚ) ^ 2 * KMat s t r c := by
  simp only [MMat, Nat.cast_mul, K1Mat_cast]; ring

noncomputable def N1Mat (s t : Fin 4) : Matrix (Fin 4) (Fin 4) ℕ :=
  fun r c => (exists_nat_of_den_dvd LVal_pos (N0Mat_den_dvd_LVal s t r c) (N0Mat_pos s t r c)).choose

lemma N1Mat_pos (s t r c : Fin 4) : 0 < N1Mat s t r c :=
  (exists_nat_of_den_dvd LVal_pos (N0Mat_den_dvd_LVal s t r c) (N0Mat_pos s t r c)).choose_spec.1

lemma N1Mat_cast (s t r c : Fin 4) : ((N1Mat s t r c : ℕ) : ℚ) = (LVal : ℚ) * N0Mat s t r c :=
  (exists_nat_of_den_dvd LVal_pos (N0Mat_den_dvd_LVal s t r c) (N0Mat_pos s t r c)).choose_spec.2

noncomputable def NMat (s t : Fin 4) : Matrix (Fin 4) (Fin 4) ℕ :=
  fun r c => LVal * N1Mat s t r c

lemma NMat_pos (s t r c : Fin 4) : 0 < NMat s t r c :=
  Nat.mul_pos LVal_pos (N1Mat_pos s t r c)

lemma NMat_cast (s t r c : Fin 4) : ((NMat s t r c : ℕ) : ℚ) = (LVal : ℚ) ^ 2 * N0Mat s t r c := by
  simp only [NMat, Nat.cast_mul, N1Mat_cast]; ring

noncomputable def UMat : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℕ :=
  fun p q => (exists_nat_of_den_dvd LVal_pos (RMat_den_dvd_LVal p q) (RMat_pos p q)).choose

lemma UMat_pos (p q : Fin 4 × Fin 4) : 0 < UMat p q :=
  (exists_nat_of_den_dvd LVal_pos (RMat_den_dvd_LVal p q) (RMat_pos p q)).choose_spec.1

lemma UMat_cast (p q : Fin 4 × Fin 4) : ((UMat p q : ℕ) : ℚ) = (LVal : ℚ) * RMat p q :=
  (exists_nat_of_den_dvd LVal_pos (RMat_den_dvd_LVal p q) (RMat_pos p q)).choose_spec.2

noncomputable def UInvInt : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℤ :=
  fun p q => (exists_int_of_den_dvd (RInvMat_den_dvd_LVal p q)).choose

lemma UInvInt_cast (p q : Fin 4 × Fin 4) : ((UInvInt p q : ℤ) : ℚ) = (LVal : ℚ) * RInvMat p q :=
  (exists_int_of_den_dvd (RInvMat_den_dvd_LVal p q)).choose_spec

lemma VMat_entry_exists (s t u v : Fin 4) (p q : Fin 4 × Fin 4) :
    ∃ n : ℕ, 0 < n ∧ (n : ℚ) = (LVal : ℚ) ^ 3 * (kron (KMat s t) (KMat v u) * RInvMat) p q := by
  let z : ℤ := ∑ k : Fin 4 × Fin 4, ((K1Mat s t p.1 k.1 : ℤ) * (K1Mat v u p.2 k.2 : ℤ)) * UInvInt k q
  have hz : (z : ℚ) = (LVal : ℚ) ^ 3 * (kron (KMat s t) (KMat v u) * RInvMat) p q := by
    dsimp [z]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, K1Mat_cast, UInvInt_cast,
      Matrix.mul_apply, kron, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hpos_q : (0 : ℚ) < (z : ℚ) := by
    rw [hz]
    exact mul_pos (pow_pos (by exact_mod_cast LVal_pos) 3) (KMat_kron_RInvMat_pos s t u v p q)
  have hpos_z : (0 : ℤ) < z := by exact_mod_cast hpos_q
  refine ⟨z.toNat, by omega, ?_⟩
  rw [← hz]
  have : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (le_of_lt hpos_z)
  exact_mod_cast this

noncomputable def VMat (s t u v : Fin 4) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℕ :=
  fun p q => (VMat_entry_exists s t u v p q).choose

lemma VMat_pos (s t u v : Fin 4) (p q : Fin 4 × Fin 4) : 0 < VMat s t u v p q :=
  (VMat_entry_exists s t u v p q).choose_spec.1

lemma VMat_cast (s t u v : Fin 4) (p q : Fin 4 × Fin 4) :
    ((VMat s t u v p q : ℕ) : ℚ) = (LVal : ℚ) ^ 3 * (kron (KMat s t) (KMat v u) * RInvMat) p q :=
  (VMat_entry_exists s t u v p q).choose_spec.2

/-- Equation (7a): `V_{stuv} U = M_{st} ⊗ M_{vu}` in `ℕ`. -/
lemma VMat_mul_UMat (s t u v : Fin 4) :
    VMat s t u v * UMat = kron (MMat s t) (MMat v u) := by
  ext p q
  suffices h : (((VMat s t u v * UMat) p q : ℕ) : ℚ) = ((kron (MMat s t) (MMat v u) p q : ℕ) : ℚ) by
    exact_mod_cast h
  rw [Matrix.mul_apply, kron]
  simp only [Nat.cast_sum, Nat.cast_mul, VMat_cast, UMat_cast, MMat_cast]
  have h1 : (∑ k : Fin 4 × Fin 4,
      (LVal : ℚ) ^ 3 * (kron (KMat s t) (KMat v u) * RInvMat) p k * ((LVal : ℚ) * RMat k q)) =
      (LVal : ℚ) ^ 4 * ((kron (KMat s t) (KMat v u) * RInvMat * RMat) p q) := by
    conv_rhs => rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, Matrix.mul_assoc, RInvMat_mul_RMat, Matrix.mul_one]
  simp only [kron]; ring

/-- Equation (7b): `U V_{stuv} = N_{su} ⊗ N_{vt}` in `ℕ`. -/
lemma UMat_mul_VMat (s t u v : Fin 4) :
    UMat * VMat s t u v = kron (NMat s u) (NMat v t) := by
  ext p q
  suffices h : (((UMat * VMat s t u v) p q : ℕ) : ℚ) = ((kron (NMat s u) (NMat v t) p q : ℕ) : ℚ) by
    exact_mod_cast h
  rw [Matrix.mul_apply, kron]
  simp only [Nat.cast_sum, Nat.cast_mul, VMat_cast, UMat_cast, NMat_cast]
  have h1 : (∑ k : Fin 4 × Fin 4,
      (LVal : ℚ) * RMat p k * ((LVal : ℚ) ^ 3 * (kron (KMat s t) (KMat v u) * RInvMat) k q)) =
      (LVal : ℚ) ^ 4 * ((RMat * (kron (KMat s t) (KMat v u) * RInvMat)) p q) := by
    conv_rhs => rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, ← Matrix.mul_assoc, RMat_conj_KMat]
  simp only [kron]; ring

/-! ### Diagonal sum `H`, trace `λ`, and column matrix `W = o ⊗ r` -/

noncomputable def HMat : Matrix (Fin 4) (Fin 4) ℕ := ∑ s : Fin 4, MMat s s
noncomputable def lambdaVal : ℕ := Matrix.trace HMat

lemma HMat_cast (r c : Fin 4) : ((HMat r c : ℕ) : ℚ) = (LVal : ℚ) ^ 2 * H0Mat r c := by
  simp only [HMat, H0Mat, Matrix.sum_apply, Nat.cast_sum, MMat_cast, Finset.mul_sum]

lemma lambdaVal_cast : (lambdaVal : ℚ) = (LVal : ℚ) ^ 2 * (8 * (1 + dVal)) := by
  unfold lambdaVal
  simp only [Matrix.trace, Matrix.diag, Nat.cast_sum, HMat_cast, ← Finset.mul_sum]
  have htr : ∑ i : Fin 4, H0Mat i i = 8 * (1 + dVal) := trace_H0Mat
  rw [htr]

lemma lambdaVal_pos : 0 < lambdaVal := by
  have hq : (0 : ℚ) < (lambdaVal : ℚ) := by
    rw [lambdaVal_cast]
    have hL : (0 : ℚ) < LVal := by exact_mod_cast LVal_pos
    have hd : (0 : ℚ) < dVal := dVal_pos
    positivity
  exact_mod_cast hq

lemma HMat_sq : HMat * HMat = lambdaVal • HMat := by
  ext r c
  suffices h : (((HMat * HMat) r c : ℕ) : ℚ) = (((lambdaVal • HMat) r c : ℕ) : ℚ) by
    exact_mod_cast h
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    HMat_cast, lambdaVal_cast]
  have h1 : (∑ k : Fin 4, (LVal : ℚ) ^ 2 * H0Mat r k * ((LVal : ℚ) ^ 2 * H0Mat k c)) =
      (LVal : ℚ) ^ 4 * ((H0Mat * H0Mat) r c) := by
    simp only [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, H0Mat_sq]
  simp only [Matrix.smul_apply, smul_eq_mul]; ring

lemma HMat_pow (l : ℕ) (hl : 1 ≤ l) : HMat ^ l = (lambdaVal ^ (l - 1)) • HMat := by
  induction l with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [pow_succ, ih (by omega), Matrix.smul_mul, HMat_sq, smul_smul]
      simp [pow_succ]

lemma trace_HMat_pow (l : ℕ) (hl : 1 ≤ l) : Matrix.trace (HMat ^ l) = lambdaVal ^ l := by
  rw [HMat_pow l hl, Matrix.trace_smul, smul_eq_mul]
  change lambdaVal ^ (l - 1) * lambdaVal = lambdaVal ^ l
  cases l with
  | zero => omega
  | succ k => simp [pow_succ]

noncomputable def WMat : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℕ :=
  ∑ s : Fin 4, ∑ u : Fin 4, kron (NMat s u) (NMat u s)

lemma WMat_cast (p q : Fin 4 × Fin 4) :
    ((WMat p q : ℕ) : ℚ) = (LVal : ℚ) ^ 4 * W0Mat p q := by
  simp only [WMat, W0Mat, Matrix.sum_apply, kron, Nat.cast_sum, Nat.cast_mul, NMat_cast,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => by ring

lemma WMat_pos (p q : Fin 4 × Fin 4) : 0 < WMat p q := by
  unfold WMat
  simp only [Matrix.sum_apply]
  have h0 : 0 < kron (NMat 0 0) (NMat 0 0) p q :=
    Nat.mul_pos (NMat_pos 0 0 p.1 q.1) (NMat_pos 0 0 p.2 q.2)
  have hle : kron (NMat 0 0) (NMat 0 0) p q ≤
      ∑ u : Fin 4, kron (NMat 0 u) (NMat u 0) p q :=
    Finset.single_le_sum (f := fun u => kron (NMat 0 u) (NMat u 0) p q)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
  have hle2 : ∑ u : Fin 4, kron (NMat 0 u) (NMat u 0) p q ≤
      ∑ s : Fin 4, ∑ u : Fin 4, kron (NMat s u) (NMat u s) p q :=
    Finset.single_le_sum (f := fun s => ∑ u : Fin 4, kron (NMat s u) (NMat u s) p q)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
  omega

lemma WMat_rank_one (p₁ q₁ p₂ q₂ : Fin 4 × Fin 4) :
    WMat p₁ q₁ * WMat p₂ q₂ = WMat p₁ q₂ * WMat p₂ q₁ := by
  suffices h : ((WMat p₁ q₁ * WMat p₂ q₂ : ℕ) : ℚ) = ((WMat p₁ q₂ * WMat p₂ q₁ : ℕ) : ℚ) by
    exact_mod_cast h
  simp only [Nat.cast_mul, WMat_cast]
  have := W0Mat_rank_one p₁ q₁ p₂ q₂
  linear_combination (LVal : ℚ) ^ 8 * this

/-! ### Rank-1 positive integer factorization `W[p, q] = o_p * r_q` -/

noncomputable def wRowGcd0 : ℕ := Finset.univ.gcd (fun q : Fin 4 × Fin 4 => WMat (0, 0) q)

lemma wRowGcd0_pos : 0 < wRowGcd0 := by
  unfold wRowGcd0
  by_contra h0
  have hz : Finset.univ.gcd (fun q : Fin 4 × Fin 4 => WMat (0, 0) q) = 0 := by omega
  have hmem := (Finset.gcd_eq_zero_iff.mp hz) (0, 0) (Finset.mem_univ _)
  exact Nat.ne_of_gt (WMat_pos (0, 0) (0, 0)) hmem

noncomputable def inDeg (q : Fin 4 × Fin 4) : ℕ := WMat (0, 0) q / wRowGcd0

lemma wRowGcd0_mul_inDeg (q : Fin 4 × Fin 4) : wRowGcd0 * inDeg q = WMat (0, 0) q :=
  Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ q))

lemma inDeg_pos (q : Fin 4 × Fin 4) : 0 < inDeg q := by
  have h := wRowGcd0_mul_inDeg q
  have hw := WMat_pos (0, 0) q
  by_contra h0
  have hz : inDeg q = 0 := by omega
  rw [hz, mul_zero] at h
  omega

lemma gcd_inDeg_eq_one : Finset.univ.gcd inDeg = 1 := by
  have hmul : wRowGcd0 * Finset.univ.gcd inDeg = wRowGcd0 := by
    calc wRowGcd0 * Finset.univ.gcd inDeg
        = normalize wRowGcd0 * Finset.univ.gcd inDeg := by rw [normalize_eq]
      _ = Finset.univ.gcd (fun q => wRowGcd0 * inDeg q) := Finset.gcd_mul_left.symm
      _ = Finset.univ.gcd (fun q => WMat (0, 0) q) := by
            refine Finset.gcd_congr rfl fun q _ => wRowGcd0_mul_inDeg q
      _ = wRowGcd0 := rfl
  exact Nat.eq_of_mul_eq_mul_left wRowGcd0_pos (by rw [hmul, mul_one])

lemma inDeg0_dvd_WMat (p : Fin 4 × Fin 4) : inDeg (0, 0) ∣ WMat p (0, 0) := by
  have hdiv : ∀ q : Fin 4 × Fin 4, inDeg (0, 0) ∣ WMat p (0, 0) * inDeg q := by
    intro q
    have h1 : WMat p q * WMat (0, 0) (0, 0) = WMat p (0, 0) * WMat (0, 0) q :=
      WMat_rank_one p q (0, 0) (0, 0)
    rw [← wRowGcd0_mul_inDeg (0, 0), ← wRowGcd0_mul_inDeg q] at h1
    have h2 : wRowGcd0 * (WMat p q * inDeg (0, 0)) = wRowGcd0 * (WMat p (0, 0) * inDeg q) := by
      linarith
    have h3 : WMat p q * inDeg (0, 0) = WMat p (0, 0) * inDeg q :=
      Nat.eq_of_mul_eq_mul_left wRowGcd0_pos h2
    exact ⟨WMat p q, by linarith⟩
  have hgcd : inDeg (0, 0) ∣ Finset.univ.gcd (fun q => WMat p (0, 0) * inDeg q) :=
    Finset.dvd_gcd (fun q _ => hdiv q)
  have hrew : Finset.univ.gcd (fun q => WMat p (0, 0) * inDeg q) = WMat p (0, 0) := by
    rw [Finset.gcd_mul_left, gcd_inDeg_eq_one, mul_one, normalize_eq]
  rwa [hrew] at hgcd

noncomputable def outDeg (p : Fin 4 × Fin 4) : ℕ := WMat p (0, 0) / inDeg (0, 0)

lemma outDeg_pos (p : Fin 4 × Fin 4) : 0 < outDeg p := by
  have h := Nat.mul_div_cancel' (inDeg0_dvd_WMat p)
  have hw := WMat_pos p (0, 0)
  by_contra h0
  have hz : outDeg p = 0 := by omega
  change WMat p (0, 0) / inDeg (0, 0) = 0 at hz
  rw [hz, mul_zero] at h
  omega

/-- Equation (11) matrix factorization: `W[p, q] = o_p * r_q`. -/
lemma WMat_eq_outDeg_mul_inDeg (p q : Fin 4 × Fin 4) :
    WMat p q = outDeg p * inDeg q := by
  have h1 : WMat p q * WMat (0, 0) (0, 0) = WMat p (0, 0) * WMat (0, 0) q :=
    WMat_rank_one p q (0, 0) (0, 0)
  rw [← wRowGcd0_mul_inDeg (0, 0), ← wRowGcd0_mul_inDeg q] at h1
  have h2 : WMat p q * inDeg (0, 0) = WMat p (0, 0) * inDeg q :=
    Nat.eq_of_mul_eq_mul_left wRowGcd0_pos (by linarith)
  have h3 : inDeg (0, 0) * outDeg p = WMat p (0, 0) :=
    Nat.mul_div_cancel' (inDeg0_dvd_WMat p)
  have h4 : inDeg (0, 0) * WMat p q = inDeg (0, 0) * (outDeg p * inDeg q) := by
    calc inDeg (0, 0) * WMat p q = WMat p q * inDeg (0, 0) := by ring
      _ = WMat p (0, 0) * inDeg q := h2
      _ = (inDeg (0, 0) * outDeg p) * inDeg q := by rw [← h3]
      _ = inDeg (0, 0) * (outDeg p * inDeg q) := by ring
  exact Nat.eq_of_mul_eq_mul_left (inDeg_pos (0, 0)) h4

end RevCA

-- ===== RevCA.Factors2D =====
namespace RevCA
open Quat

/-! ## Section 3: The 2D subshifts `X`, `Y` and explicit conjugacy `Φ : X × Y ≃ ℱ_T` -/

lemma exists_MMax :
    ∃ M : ℕ, 0 < M ∧ ∀ s t p q : Fin 4, MMat s t p q ≤ M := by
  let S : Finset ℕ := Finset.univ.image (fun x : Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
    MMat x.1 x.2.1 x.2.2.1 x.2.2.2)
  refine ⟨S.sup id + 1, Nat.succ_pos _, fun s t p q => ?_⟩
  have hmem : MMat s t p q ∈ S :=
    Finset.mem_image.mpr ⟨(s, t, p, q), Finset.mem_univ _, rfl⟩
  have hle : MMat s t p q ≤ S.sup id := Finset.le_sup (f := id) hmem
  omega

noncomputable def MMax : ℕ := exists_MMax.choose

lemma MMax_pos : 0 < MMax := exists_MMax.choose_spec.1

lemma MMat_le_MMax (s t p q : Fin 4) : MMat s t p q ≤ MMax :=
  exists_MMax.choose_spec.2 s t p q

/-- Safe projection `ℕ → Fin n` using a fallback `0` when out of bounds. -/
def mkFin (k n : ℕ) (hn : 0 < n) : Fin n :=
  if h : k < n then ⟨k, h⟩ else ⟨0, hn⟩

lemma mkFin_of_lt {k n : ℕ} {hn : 0 < n} (h : k < n) : mkFin k n hn = ⟨k, h⟩ := by
  simp [mkFin, h]

lemma mkFin_val_self {n : ℕ} (x : Fin n) (hn : 0 < n) : mkFin x.val n hn = x := by
  rw [mkFin_of_lt x.isLt]

/-- Symbol alphabet of `X` and `Y`: `(label, state, parallel edge index)`. -/
abbrev SymX := Fin 4 × Fin 4 × Fin MMax

/-- Default symbol `(0, 0, 0)` used in exterior boundary conditions. -/
noncomputable def defaultSymX : SymX := (0, 0, ⟨0, MMax_pos⟩)

/-- The 2D subshift of finite type `X`. -/
def ShiftX : Set (Config2 SymX) :=
  { c | ∀ x y : ℤ,
      (c (x, y)).2.2.val < MMat (c (x, y)).1 (c (x + 1, y)).1 (c (x, y)).2.1 (c (x, y + 1)).2.1 }

/-- The 2D subshift of finite type `Y` (horizontal reflection of `X`). -/
def ShiftY : Set (Config2 SymX) :=
  { c | ∀ x y : ℤ,
      (c (x, y)).2.2.val < MMat (c (x + 1, y)).1 (c (x, y)).1 (c (x, y)).2.1 (c (x, y + 1)).2.1 }

lemma shiftInv2_X : ShiftInv2 ShiftX := by
  intro v c hc x y
  have := hc (x + v.1) (y + v.2)
  have hx : x + 1 + v.1 = x + v.1 + 1 := by ring
  have hy : y + 1 + v.2 = y + v.2 + 1 := by ring
  simpa [shift2, hx, hy] using this

lemma shiftInv2_Y : ShiftInv2 ShiftY := by
  intro v c hc x y
  have := hc (x + v.1) (y + v.2)
  have hx : x + 1 + v.1 = x + v.1 + 1 := by ring
  have hy : y + 1 + v.2 = y + v.2 + 1 := by ring
  simpa [shift2, hx, hy] using this

lemma const_defaultSymX_mem_X : (fun _ : ℤ × ℤ => defaultSymX) ∈ ShiftX := by
  intro x y; simpa [defaultSymX] using MMat_pos 0 0 0 0

lemma const_defaultSymX_mem_Y : (fun _ : ℤ × ℤ => defaultSymX) ∈ ShiftY := by
  intro x y; simpa [defaultSymX] using MMat_pos 0 0 0 0

/-- Full-shift alphabet `T = {(p, l, t) : p ∈ Fin 4 × Fin 4, l < o_p, t < r_p}`. -/
abbrev AlphaT := Σ p : Fin 4 × Fin 4, Fin (outDeg p) × Fin (inDeg p)

noncomputable instance : Nonempty AlphaT :=
  ⟨⟨(0, 0), ⟨0, outDeg_pos (0, 0)⟩, ⟨0, inDeg_pos (0, 0)⟩⟩⟩

/-! ### Abstract four-stage conjugacy builder (prevents unfolding concrete matrices) -/

section AbstractConjugacy

variable
  (M N : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ)
  (U : (Fin 4 × Fin 4) → (Fin 4 × Fin 4) → ℕ)
  (V : Fin 4 → Fin 4 → Fin 4 → Fin 4 → (Fin 4 × Fin 4) → (Fin 4 × Fin 4) → ℕ)
  (o rDeg : Fin 4 × Fin 4 → ℕ)
  (BMax : ℕ)
  (hMpos : ∀ s t p q, 0 < M s t p q)
  (hMle : ∀ s t p q, M s t p q ≤ BMax)
  (hNpos : ∀ s t p q, 0 < N s t p q)
  (hUpos : ∀ p q, 0 < U p q)
  (hVpos : ∀ s t u v p q, 0 < V s t u v p q)
  (hoPos : ∀ p, 0 < o p)
  (hrPos : ∀ p, 0 < rDeg p)
  (e1 : ∀ s t u v (p p' : Fin 4 × Fin 4),
    Fin (M s t p.1 p'.1) × Fin (M v u p.2 p'.2) ≃
      Σ q : Fin 4 × Fin 4, Fin (V s t u v p q) × Fin (U q p'))
  (e2 : ∀ s t u v (q q' : Fin 4 × Fin 4),
    (Σ p : Fin 4 × Fin 4, Fin (U q p) × Fin (V s t u v p q')) ≃
      Fin (N s u q.1 q'.1) × Fin (N v t q.2 q'.2))
  (e3 : ∀ (p q : Fin 4 × Fin 4),
    (Σ su : Fin 4 × Fin 4, Fin (N su.1 su.2 p.1 q.1) × Fin (N su.2 su.1 p.2 q.2)) ≃
      Fin (o p) × Fin (rDeg q))

structure ACell1 where
  s : Fin 4
  u : Fin 4
  p : Fin 4 × Fin 4
  q : Fin 4 × Fin 4
  l : ℕ
  r : ℕ

theorem ACell1.ext {x y : ACell1} (hs : x.s = y.s) (hu : x.u = y.u) (hp : x.p = y.p)
    (hq : x.q = y.q) (hl : x.l = y.l) (hr : x.r = y.r) : x = y := by
  cases x
  cases y
  simp_all

structure ACell2 where
  s : Fin 4
  u : Fin 4
  q : Fin 4 × Fin 4
  a : ℕ
  b : ℕ

structure ACell3 where
  P : Fin 4 × Fin 4
  outE : ℕ
  inE : ℕ

def aShiftX : Set (Config2 (Fin 4 × Fin 4 × Fin BMax)) :=
  { c | ∀ x y : ℤ,
      (c (x, y)).2.2.val < M (c (x, y)).1 (c (x + 1, y)).1 (c (x, y)).2.1 (c (x, y + 1)).2.1 }

def aShiftY : Set (Config2 (Fin 4 × Fin 4 × Fin BMax)) :=
  { c | ∀ x y : ℤ,
      (c (x, y)).2.2.val < M (c (x + 1, y)).1 (c (x, y)).1 (c (x, y)).2.1 (c (x, y + 1)).2.1 }

def aSpace1 : Set (Config2 ACell1) :=
  { c | ∀ x y : ℤ,
      (c (x, y)).l < V (c (x, y)).s (c (x + 1, y)).s (c (x, y)).u (c (x + 1, y)).u
        (c (x, y)).p (c (x, y)).q ∧
      (c (x, y)).r < U (c (x, y)).q (c (x, y + 1)).p }

def aSpace2 : Set (Config2 ACell2) :=
  { c | ∀ x y : ℤ,
      (c (x, y)).a < N (c (x, y)).s (c (x, y)).u (c (x, y - 1)).q.1 (c (x, y)).q.1 ∧
      (c (x, y)).b < N (c (x + 1, y)).u (c (x + 1, y)).s (c (x, y - 1)).q.2 (c (x, y)).q.2 }

def aSpace3 : Set (Config2 ACell3) :=
  { c | ∀ x y : ℤ,
      (c (x, y)).outE < o (c (x, y - 1)).P ∧
      (c (x, y)).inE < rDeg (c (x, y)).P }

def aStage1FwdLocal
    (c00 c10 c01 : (Fin 4 × Fin 4 × Fin BMax) × (Fin 4 × Fin 4 × Fin BMax)) : ACell1 :=
  let s := c00.1.1; let t := c10.1.1
  let u := c00.2.1; let v := c10.2.1
  let p := (c00.1.2.1, c00.2.2.1)
  let p' := (c01.1.2.1, c01.2.2.1)
  let n := mkFin c00.1.2.2.val (M s t p.1 p'.1) (hMpos s t p.1 p'.1)
  let m := mkFin c00.2.2.2.val (M v u p.2 p'.2) (hMpos v u p.2 p'.2)
  let res := e1 s t u v p p' (n, m)
  ⟨s, u, p, res.1, res.2.1.val, res.2.2.val⟩

def aStage1InvLocal (c00 c10 c01 : ACell1) :
    (Fin 4 × Fin 4 × Fin BMax) × (Fin 4 × Fin 4 × Fin BMax) :=
  let s := c00.s; let t := c10.s
  let u := c00.u; let v := c10.u
  let p := c00.p; let p' := c01.p
  let q := c00.q
  let l := mkFin c00.l (V s t u v p q) (hVpos s t u v p q)
  let r := mkFin c00.r (U q p') (hUpos q p')
  let res := (e1 s t u v p p').symm ⟨q, l, r⟩
  ((s, p.1, Fin.castLE (hMle s t p.1 p'.1) res.1),
   (u, p.2, Fin.castLE (hMle v u p.2 p'.2) res.2))

def aConj1 : Conj2 (ProdShift2 (aShiftX M BMax) (aShiftY M BMax)) (aSpace1 U V) where
  toMap :=
    { toFun := fun c pos => aStage1FwdLocal M U V BMax hMpos e1 (c (pos.1, pos.2)) (c (pos.1 + 1, pos.2)) (c (pos.1, pos.2 + 1))
      mapsTo := fun c _ x y => by
        dsimp only [aStage1FwdLocal]
        exact ⟨Fin.isLt _, Fin.isLt _⟩
      shift_eq := fun v c _ => by
        funext ⟨x, y⟩
        dsimp only [shift2]
        have hx : x + 1 + v.1 = x + v.1 + 1 := by ring
        have hy : y + 1 + v.2 = y + v.2 + 1 := by ring
        rw [hx, hy]
      radius := 1
      local_eq := fun c₁ _ c₂ _ ⟨x, y⟩ h => by
        have h00 := h 0 0 (by simp) (by simp)
        have h10 := h 1 0 (by norm_num) (by simp)
        have h01 := h 0 1 (by simp) (by norm_num)
        simp only [add_zero] at h00 h10 h01
        dsimp only
        rw [h00, h10, h01] }
  invMap :=
    { toFun := fun c pos => aStage1InvLocal M U V BMax hMle hUpos hVpos e1 (c (pos.1, pos.2)) (c (pos.1 + 1, pos.2)) (c (pos.1, pos.2 + 1))
      mapsTo := fun c _ => by
        constructor <;> intro x y <;> dsimp only [aStage1InvLocal] <;>
          simp only [Fin.val_castLE] <;> exact Fin.isLt _
      shift_eq := fun v c _ => by
        funext ⟨x, y⟩
        dsimp only [shift2]
        have hx : x + 1 + v.1 = x + v.1 + 1 := by ring
        have hy : y + 1 + v.2 = y + v.2 + 1 := by ring
        rw [hx, hy]
      radius := 1
      local_eq := fun c₁ _ c₂ _ ⟨x, y⟩ h => by
        have h00 := h 0 0 (by simp) (by simp)
        have h10 := h 1 0 (by norm_num) (by simp)
        have h01 := h 0 1 (by simp) (by norm_num)
        simp only [add_zero] at h00 h10 h01
        dsimp only
        rw [h00, h10, h01] }
  left_inv := fun c ⟨hcX, hcY⟩ => by
    funext ⟨x, y⟩
    dsimp only
    have hn : (c (x, y)).1.2.2.val < M (c (x, y)).1.1 (c (x + 1, y)).1.1 (c (x, y)).1.2.1 (c (x, y + 1)).1.2.1 :=
      hcX x y
    have hm : (c (x, y)).2.2.2.val < M (c (x + 1, y)).2.1 (c (x, y)).2.1 (c (x, y)).2.2.1 (c (x, y + 1)).2.2.1 :=
      hcY x y
    dsimp only [aStage1InvLocal, aStage1FwdLocal]
    simp only [mkFin_of_lt hn, mkFin_of_lt hm, mkFin_val_self, Prod.mk.eta, Sigma.eta,
      Equiv.symm_apply_apply]
    ext <;> simp
  right_inv := fun c hc => by
    funext ⟨x, y⟩
    dsimp only
    have hl : (c (x, y)).l < V (c (x, y)).s (c (x + 1, y)).s (c (x, y)).u (c (x + 1, y)).u
        (c (x, y)).p (c (x, y)).q := (hc x y).1
    have hr : (c (x, y)).r < U (c (x, y)).q (c (x, y + 1)).p := (hc x y).2
    dsimp only [aStage1FwdLocal, aStage1InvLocal]
    have haux :
        ∀ (s t u v : Fin 4) (p p' q : Fin 4 × Fin 4) (l r : ℕ)
          (hl' : l < V s t u v p q) (hr' : r < U q p'),
          let d := (e1 s t u v p p').symm
            ⟨q, mkFin l (V s t u v p q) (hVpos s t u v p q), mkFin r (U q p') (hUpos q p')⟩
          let w := e1 s t u v (p.1, p.2) (p'.1, p'.2)
            (mkFin (Fin.castLE (hMle s t p.1 p'.1) d.1).val (M s t p.1 p'.1) (hMpos s t p.1 p'.1),
             mkFin (Fin.castLE (hMle v u p.2 p'.2) d.2).val (M v u p.2 p'.2) (hMpos v u p.2 p'.2))
          ({ s := s, u := u, p := (p.1, p.2), q := w.1, l := w.2.1.val, r := w.2.2.val } : ACell1) =
            { s := s, u := u, p := p, q := q, l := l, r := r } := by
      intro s t u v ⟨p1, p2⟩ ⟨p1', p2'⟩ q l r hl' hr'
      dsimp only
      set w := e1 s t u v (p1, p2) (p1', p2')
        (mkFin (Fin.castLE (hMle s t p1 p1')
            ((e1 s t u v (p1, p2) (p1', p2')).symm
              ⟨q, mkFin l (V s t u v (p1, p2) q) (hVpos s t u v (p1, p2) q),
                  mkFin r (U q (p1', p2')) (hUpos q (p1', p2'))⟩).1).val
            (M s t p1 p1') (hMpos s t p1 p1'),
         mkFin (Fin.castLE (hMle v u p2 p2')
            ((e1 s t u v (p1, p2) (p1', p2')).symm
              ⟨q, mkFin l (V s t u v (p1, p2) q) (hVpos s t u v (p1, p2) q),
                  mkFin r (U q (p1', p2')) (hUpos q (p1', p2'))⟩).2).val
            (M v u p2 p2') (hMpos v u p2 p2'))
      have hw : w = ⟨q, ⟨l, hl'⟩, ⟨r, hr'⟩⟩ := by
        dsimp only [w]
        simp only [Fin.val_castLE, mkFin_val_self, Prod.mk.eta, mkFin_of_lt hl', mkFin_of_lt hr',
          Equiv.apply_symm_apply]
      rw [hw]
    exact haux (c (x, y)).s (c (x + 1, y)).s (c (x, y)).u (c (x + 1, y)).u
      (c (x, y)).p (c (x, y + 1)).p (c (x, y)).q (c (x, y)).l (c (x, y)).r hl hr

def aStage2FwdLocal (c00 c10 c0m : ACell1) : ACell2 :=
  let s := c00.s; let t := c10.s
  let u := c00.u; let v := c10.u
  let qPrev := c0m.q; let p := c00.p; let q := c00.q
  let rPrev := mkFin c0m.r (U qPrev p) (hUpos qPrev p)
  let lHere := mkFin c00.l (V s t u v p q) (hVpos s t u v p q)
  let res := e2 s t u v qPrev q ⟨p, rPrev, lHere⟩
  ⟨s, u, q, res.1.val, res.2.val⟩

def aStage2DecodeLocal (c00 c10 c0m : ACell2) :=
  let s := c00.s; let t := c10.s
  let u := c00.u; let v := c10.u
  let qPrev := c0m.q; let q := c00.q
  let a := mkFin c00.a (N s u qPrev.1 q.1) (hNpos s u qPrev.1 q.1)
  let b := mkFin c00.b (N v t qPrev.2 q.2) (hNpos v t qPrev.2 q.2)
  (e2 s t u v qPrev q).symm (a, b)

def aStage2InvLocal (c00 c10 c0m c01 c11 : ACell2) : ACell1 :=
  let d0 := aStage2DecodeLocal N U V hNpos e2 c00 c10 c0m
  let d1 := aStage2DecodeLocal N U V hNpos e2 c01 c11 c00
  ⟨c00.s, c00.u, d0.1, c00.q, d0.2.2.val, d1.2.1.val⟩

def aConj2 : Conj2 (aSpace1 U V) (aSpace2 N) where
  toMap :=
    { toFun := fun c pos => aStage2FwdLocal N U V hUpos hVpos e2 (c (pos.1, pos.2)) (c (pos.1 + 1, pos.2)) (c (pos.1, pos.2 - 1))
      mapsTo := fun c _ x y => by
        dsimp only [aStage2FwdLocal]
        exact ⟨Fin.isLt _, Fin.isLt _⟩
      shift_eq := fun v c _ => by
        funext ⟨x, y⟩
        dsimp only [shift2]
        have hx : x + 1 + v.1 = x + v.1 + 1 := by ring
        have hym : y - 1 + v.2 = y + v.2 - 1 := by ring
        rw [hx, hym]
      radius := 1
      local_eq := fun c₁ _ c₂ _ ⟨x, y⟩ h => by
        have h00 := h 0 0 (by simp) (by simp)
        have h10 := h 1 0 (by norm_num) (by simp)
        have h0m := h 0 (-1) (by simp) (by norm_num)
        simp only [add_zero, ← sub_eq_add_neg] at h00 h10 h0m
        dsimp only
        rw [h00, h10, h0m] }
  invMap :=
    { toFun := fun c pos => aStage2InvLocal N U V hNpos e2 (c (pos.1, pos.2)) (c (pos.1 + 1, pos.2))
        (c (pos.1, pos.2 - 1)) (c (pos.1, pos.2 + 1)) (c (pos.1 + 1, pos.2 + 1))
      mapsTo := fun c _ x y => by
        have hsub : y + 1 - 1 = y := by ring
        dsimp only [aStage2InvLocal]
        rw [hsub]
        exact ⟨Fin.isLt _, Fin.isLt _⟩
      shift_eq := fun v c _ => by
        funext ⟨x, y⟩
        dsimp only [shift2]
        have hx : x + 1 + v.1 = x + v.1 + 1 := by ring
        have hym : y - 1 + v.2 = y + v.2 - 1 := by ring
        have hy1 : y + 1 + v.2 = y + v.2 + 1 := by ring
        rw [hx, hym, hy1]
      radius := 1
      local_eq := fun c₁ _ c₂ _ ⟨x, y⟩ h => by
        have h00 := h 0 0 (by simp) (by simp)
        have h10 := h 1 0 (by norm_num) (by simp)
        have h0m := h 0 (-1) (by simp) (by norm_num)
        have h01 := h 0 1 (by simp) (by norm_num)
        have h11 := h 1 1 (by norm_num) (by norm_num)
        simp only [add_zero, ← sub_eq_add_neg] at h00 h10 h0m h01 h11
        dsimp only
        rw [h00, h10, h0m, h01, h11] }
  left_inv := fun c hc => by
    have hdec : ∀ x y : ℤ,
        let d := aStage2DecodeLocal N U V hNpos e2
          (aStage2FwdLocal N U V hUpos hVpos e2 (c (x, y)) (c (x + 1, y)) (c (x, y - 1)))
          (aStage2FwdLocal N U V hUpos hVpos e2 (c (x + 1, y)) (c (x + 1 + 1, y)) (c (x + 1, y - 1)))
          (aStage2FwdLocal N U V hUpos hVpos e2 (c (x, y - 1)) (c (x + 1, y - 1)) (c (x, y - 1 - 1)))
        d.1 = (c (x, y)).p ∧ d.2.1.val = (c (x, y - 1)).r ∧ d.2.2.val = (c (x, y)).l := by
      intro x y
      have hl : (c (x, y)).l < V (c (x, y)).s (c (x + 1, y)).s (c (x, y)).u (c (x + 1, y)).u
          (c (x, y)).p (c (x, y)).q := (hc x y).1
      have hr : (c (x, y - 1)).r < U (c (x, y - 1)).q (c (x, y)).p := by
        simpa [sub_add_cancel] using (hc x (y - 1)).2
      dsimp only [aStage2DecodeLocal, aStage2FwdLocal]
      set d := (e2 (c (x, y)).s (c (x + 1, y)).s (c (x, y)).u (c (x + 1, y)).u
          (c (x, y - 1)).q (c (x, y)).q).symm
          (mkFin (e2 (c (x, y)).s (c (x + 1, y)).s (c (x, y)).u (c (x + 1, y)).u
              (c (x, y - 1)).q (c (x, y)).q
              ⟨(c (x, y)).p,
                mkFin (c (x, y - 1)).r (U (c (x, y - 1)).q (c (x, y)).p) (hUpos _ _),
                mkFin (c (x, y)).l (V _ _ _ _ _ _) (hVpos _ _ _ _ _ _)⟩).1.val
              (N _ _ _ _) (hNpos _ _ _ _),
           mkFin (e2 (c (x, y)).s (c (x + 1, y)).s (c (x, y)).u (c (x + 1, y)).u
              (c (x, y - 1)).q (c (x, y)).q
              ⟨(c (x, y)).p,
                mkFin (c (x, y - 1)).r (U (c (x, y - 1)).q (c (x, y)).p) (hUpos _ _),
                mkFin (c (x, y)).l (V _ _ _ _ _ _) (hVpos _ _ _ _ _ _)⟩).2.val
              (N _ _ _ _) (hNpos _ _ _ _))
      have hd : d = ⟨(c (x, y)).p, ⟨(c (x, y - 1)).r, hr⟩, ⟨(c (x, y)).l, hl⟩⟩ := by
        dsimp only [d]
        simp only [mkFin_of_lt hr, mkFin_of_lt hl, mkFin_val_self, Prod.mk.eta,
          Equiv.symm_apply_apply]
      rw [hd]
      exact ⟨rfl, rfl, rfl⟩
    funext ⟨x, y⟩
    dsimp only
    have h0 := hdec x y
    have h1 := hdec x (y + 1)
    have hsub : y + 1 - 1 = y := by ring
    dsimp only at h0 h1
    rw [hsub] at h1 ⊢
    dsimp only [aStage2InvLocal]
    apply ACell1.ext
    · rfl
    · rfl
    · exact h0.1
    · rfl
    · exact h0.2.2
    · exact h1.2.1
  right_inv := fun c hc => by
    funext ⟨x, y⟩
    dsimp only
    simp only [sub_add_cancel]
    have ha : (c (x, y)).a < N (c (x, y)).s (c (x, y)).u (c (x, y - 1)).q.1 (c (x, y)).q.1 := (hc x y).1
    have hb : (c (x, y)).b < N (c (x + 1, y)).u (c (x + 1, y)).s (c (x, y - 1)).q.2 (c (x, y)).q.2 := (hc x y).2
    dsimp only [aStage2FwdLocal, aStage2InvLocal]
    generalize hd : aStage2DecodeLocal N U V hNpos e2 (c (x, y)) (c (x + 1, y)) (c (x, y - 1)) = d
    rcases d with ⟨p0, r0, l0⟩
    have harg : (⟨p0,
        mkFin r0.val (U (c (x, y - 1)).q p0) (hUpos (c (x, y - 1)).q p0),
        mkFin l0.val (V (c (x, y)).s (c (x + 1, y)).s (c (x, y)).u (c (x + 1, y)).u p0 (c (x, y)).q)
          (hVpos _ _ _ _ _ _)⟩ :
        Σ p, Fin (U (c (x, y - 1)).q p) ×
          Fin (V (c (x, y)).s (c (x + 1, y)).s (c (x, y)).u (c (x + 1, y)).u p (c (x, y)).q)) =
        ⟨p0, r0, l0⟩ := by
      simp only [mkFin_val_self]
    rw [harg, ← hd]
    dsimp only [aStage2DecodeLocal]
    simp only [mkFin_of_lt ha, mkFin_of_lt hb, Equiv.apply_symm_apply]

def aStage3FwdLocal (c00 cm0 c0m cmm : ACell2) : ACell3 :=
  let P := (c00.q.1, cm0.q.2)
  let PPrev := (c0m.q.1, cmm.q.2)
  let s := c00.s; let u := c00.u
  let a := mkFin c00.a (N s u PPrev.1 P.1) (hNpos s u PPrev.1 P.1)
  let b := mkFin cm0.b (N u s PPrev.2 P.2) (hNpos u s PPrev.2 P.2)
  let res := e3 PPrev P ⟨(s, u), a, b⟩
  ⟨P, res.1.val, res.2.val⟩

def aStage3DecodeLocal (c00 c0m : ACell3) :=
  let PPrev := c0m.P; let P := c00.P
  let oE := mkFin c00.outE (o PPrev) (hoPos PPrev)
  let iE := mkFin c00.inE (rDeg P) (hrPos P)
  (e3 PPrev P).symm (oE, iE)

def aStage3InvLocal (c00 c0m c10 c1m : ACell3) : ACell2 :=
  let d0 := aStage3DecodeLocal N o rDeg hoPos hrPos e3 c00 c0m
  let d1 := aStage3DecodeLocal N o rDeg hoPos hrPos e3 c10 c1m
  ⟨d0.1.1, d0.1.2, (c00.P.1, c10.P.2), d0.2.1.val, d1.2.2.val⟩

def aConj3 : Conj2 (aSpace2 N) (aSpace3 o rDeg) where
  toMap :=
    { toFun := fun c pos => aStage3FwdLocal N o rDeg hNpos e3
        (c (pos.1, pos.2)) (c (pos.1 - 1, pos.2)) (c (pos.1, pos.2 - 1)) (c (pos.1 - 1, pos.2 - 1))
      mapsTo := fun c _ x y => by
        dsimp only [aStage3FwdLocal]
        exact ⟨Fin.isLt _, Fin.isLt _⟩
      shift_eq := fun v c _ => by
        funext ⟨x, y⟩
        dsimp only [shift2]
        have hxm : x - 1 + v.1 = x + v.1 - 1 := by ring
        have hym : y - 1 + v.2 = y + v.2 - 1 := by ring
        rw [hxm, hym]
      radius := 1
      local_eq := fun c₁ _ c₂ _ ⟨x, y⟩ h => by
        have h00 := h 0 0 (by simp) (by simp)
        have hm0 := h (-1) 0 (by norm_num) (by simp)
        have h0m := h 0 (-1) (by simp) (by norm_num)
        have hmm := h (-1) (-1) (by norm_num) (by norm_num)
        simp only [add_zero, ← sub_eq_add_neg] at h00 hm0 h0m hmm
        dsimp only
        rw [h00, hm0, h0m, hmm] }
  invMap :=
    { toFun := fun c pos => aStage3InvLocal N o rDeg hoPos hrPos e3
        (c (pos.1, pos.2)) (c (pos.1, pos.2 - 1)) (c (pos.1 + 1, pos.2)) (c (pos.1 + 1, pos.2 - 1))
      mapsTo := fun c _ x y => by
        dsimp only [aStage3InvLocal]
        exact ⟨Fin.isLt _, Fin.isLt _⟩
      shift_eq := fun v c _ => by
        funext ⟨x, y⟩
        dsimp only [shift2]
        have hx1 : x + 1 + v.1 = x + v.1 + 1 := by ring
        have hym : y - 1 + v.2 = y + v.2 - 1 := by ring
        rw [hx1, hym]
      radius := 1
      local_eq := fun c₁ _ c₂ _ ⟨x, y⟩ h => by
        have h00 := h 0 0 (by simp) (by simp)
        have h10 := h 1 0 (by norm_num) (by simp)
        have h0m := h 0 (-1) (by simp) (by norm_num)
        have h1m := h 1 (-1) (by norm_num) (by norm_num)
        simp only [add_zero, ← sub_eq_add_neg] at h00 h10 h0m h1m
        dsimp only
        rw [h00, h10, h0m, h1m] }
  left_inv := fun c hc => by
    have hdec : ∀ x y : ℤ,
        aStage3DecodeLocal N o rDeg hoPos hrPos e3
          (aStage3FwdLocal N o rDeg hNpos e3 (c (x, y)) (c (x - 1, y)) (c (x, y - 1)) (c (x - 1, y - 1)))
          (aStage3FwdLocal N o rDeg hNpos e3 (c (x, y - 1)) (c (x - 1, y - 1)) (c (x, y - 1 - 1)) (c (x - 1, y - 1 - 1))) =
          ⟨((c (x, y)).s, (c (x, y)).u),
           ⟨(c (x, y)).a, (hc x y).1⟩,
           ⟨(c (x - 1, y)).b, by
             dsimp only [aStage3FwdLocal]
             simpa [sub_add_cancel] using (hc (x - 1) y).2⟩⟩ := by
      intro x y
      have ha := (hc x y).1
      have hb : (c (x - 1, y)).b <
          N (c (x, y)).u (c (x, y)).s (c (x - 1, y - 1)).q.2 (c (x - 1, y)).q.2 := by
        simpa [sub_add_cancel] using (hc (x - 1) y).2
      dsimp only [aStage3DecodeLocal, aStage3FwdLocal]
      simp only [mkFin_of_lt ha, mkFin_of_lt hb, mkFin_val_self, Prod.mk.eta,
        Equiv.symm_apply_apply]
    funext ⟨x, y⟩
    dsimp only [aStage3InvLocal]
    have h0 := hdec x y
    have h1 := hdec (x + 1) y
    simp only [add_sub_cancel_right] at h1 ⊢
    rw [h0, h1]
    dsimp only [aStage3FwdLocal]
  right_inv := fun c hc => by
    funext ⟨x, y⟩
    dsimp only
    simp only [sub_add_cancel]
    have ho : (c (x, y)).outE < o (c (x, y - 1)).P := (hc x y).1
    have hi : (c (x, y)).inE < rDeg (c (x, y)).P := (hc x y).2
    dsimp only [aStage3FwdLocal, aStage3InvLocal]
    generalize hd : aStage3DecodeLocal N o rDeg hoPos hrPos e3 (c (x, y)) (c (x, y - 1)) = d
    rcases d with ⟨⟨s0, u0⟩, a0, b0⟩
    have haux :
        ∀ (PPrev P : Fin 4 × Fin 4) (s0 u0 : Fin 4)
          (a0 : Fin (N s0 u0 PPrev.1 P.1)) (b0 : Fin (N u0 s0 PPrev.2 P.2))
          (outE inE : ℕ),
          (e3 PPrev P).symm (mkFin outE (o PPrev) (hoPos PPrev), mkFin inE (rDeg P) (hrPos P)) =
            ⟨(s0, u0), a0, b0⟩ →
          outE < o PPrev → inE < rDeg P →
          let w := e3 (PPrev.1, PPrev.2) (P.1, P.2)
            ⟨(s0, u0),
             mkFin a0.val (N s0 u0 PPrev.1 P.1) (hNpos s0 u0 PPrev.1 P.1),
             mkFin b0.val (N u0 s0 PPrev.2 P.2) (hNpos u0 s0 PPrev.2 P.2)⟩
          ({ P := (P.1, P.2), outE := w.1.val, inE := w.2.val } : ACell3) =
            { P := P, outE := outE, inE := inE } := by
      intro ⟨pp1, pp2⟩ ⟨p1, p2⟩ s0 u0 a0 b0 outE inE hEq ho' hi'
      dsimp only
      simp only [mkFin_val_self]
      rw [← hEq, mkFin_of_lt ho', mkFin_of_lt hi', Equiv.apply_symm_apply]
    exact haux (c (x, y - 1)).P (c (x, y)).P s0 u0 a0 b0 (c (x, y)).outE (c (x, y)).inE hd ho hi

def aStage4FwdLocal (c00 c01 : ACell3) :
    Σ p : Fin 4 × Fin 4, Fin (o p) × Fin (rDeg p) :=
  ⟨c00.P, mkFin c01.outE (o c00.P) (hoPos c00.P), mkFin c00.inE (rDeg c00.P) (hrPos c00.P)⟩

def aStage4InvLocal (w00 w0m : Σ p : Fin 4 × Fin 4, Fin (o p) × Fin (rDeg p)) : ACell3 :=
  ⟨w00.1, w0m.2.1.val, w00.2.2.val⟩

def aConj4 :
    Conj2 (aSpace3 o rDeg) (FullShift2 (Σ p : Fin 4 × Fin 4, Fin (o p) × Fin (rDeg p))) where
  toMap :=
    { toFun := fun c pos => aStage4FwdLocal o rDeg hoPos hrPos (c (pos.1, pos.2)) (c (pos.1, pos.2 + 1))
      mapsTo := fun _ _ => trivial
      shift_eq := fun v c _ => by
        funext ⟨x, y⟩
        dsimp only [shift2]
        have hy : y + 1 + v.2 = y + v.2 + 1 := by ring
        rw [hy]
      radius := 1
      local_eq := fun c₁ _ c₂ _ ⟨x, y⟩ h => by
        have h00 := h 0 0 (by simp) (by simp)
        have h01 := h 0 1 (by simp) (by norm_num)
        simp only [add_zero] at h00 h01
        dsimp only
        rw [h00, h01] }
  invMap :=
    { toFun := fun w pos => aStage4InvLocal o rDeg (w (pos.1, pos.2)) (w (pos.1, pos.2 - 1))
      mapsTo := fun w _ x y => by
        dsimp only [aStage4InvLocal]
        exact ⟨Fin.isLt _, Fin.isLt _⟩
      shift_eq := fun v w _ => by
        funext ⟨x, y⟩
        dsimp only [shift2]
        have hym : y - 1 + v.2 = y + v.2 - 1 := by ring
        rw [hym]
      radius := 1
      local_eq := fun w₁ _ w₂ _ ⟨x, y⟩ h => by
        have h00 := h 0 0 (by simp) (by simp)
        have h0m := h 0 (-1) (by simp) (by norm_num)
        simp only [add_zero, ← sub_eq_add_neg] at h00 h0m
        dsimp only
        rw [h00, h0m] }
  left_inv := fun c hc => by
    funext ⟨x, y⟩
    have ho : (c (x, y)).outE < o (c (x, y - 1)).P := (hc x y).1
    have hi : (c (x, y)).inE < rDeg (c (x, y)).P := (hc x y).2
    have hsub : y - 1 + 1 = y := by ring
    dsimp only [aStage4InvLocal, aStage4FwdLocal]
    rw [hsub, mkFin_of_lt ho, mkFin_of_lt hi]
  right_inv := fun w _ => by
    funext ⟨x, y⟩
    have hsub : y + 1 - 1 = y := by ring
    dsimp only [aStage4FwdLocal, aStage4InvLocal]
    rw [hsub, mkFin_val_self, mkFin_val_self]

def buildPhiConj :
    Conj2 (ProdShift2 (aShiftX M BMax) (aShiftY M BMax))
          (FullShift2 (Σ p : Fin 4 × Fin 4, Fin (o p) × Fin (rDeg p))) :=
  ((aConj1 M U V BMax hMpos hMle hUpos hVpos e1).trans
    (aConj2 N U V hNpos hUpos hVpos e2)).trans
      ((aConj3 N o rDeg hNpos hoPos hrPos e3).trans (aConj4 o rDeg hoPos hrPos))

end AbstractConjugacy

/-! ### Instantiation on the concrete positive integer matrices of Section 2 -/

noncomputable def step1Equiv (s t u v : Fin 4) (p p' : Fin 4 × Fin 4) :
    Fin (MMat s t p.1 p'.1) × Fin (MMat v u p.2 p'.2) ≃
      Σ q : Fin 4 × Fin 4, Fin (VMat s t u v p q) × Fin (UMat q p') :=
  Fintype.equivOfCardEq <| by
    simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    have h := congr_fun (congr_fun (VMat_mul_UMat s t u v) p) p'
    simpa [Matrix.mul_apply, kron] using h.symm

noncomputable def step2Equiv (s t u v : Fin 4) (q q' : Fin 4 × Fin 4) :
    (Σ p : Fin 4 × Fin 4, Fin (UMat q p) × Fin (VMat s t u v p q')) ≃
      Fin (NMat s u q.1 q'.1) × Fin (NMat v t q.2 q'.2) :=
  Fintype.equivOfCardEq <| by
    simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    have h := congr_fun (congr_fun (UMat_mul_VMat s t u v) q) q'
    simpa [Matrix.mul_apply, kron] using h

noncomputable def colEquiv (p q : Fin 4 × Fin 4) :
    (Σ su : Fin 4 × Fin 4, Fin (NMat su.1 su.2 p.1 q.1) × Fin (NMat su.2 su.1 p.2 q.2)) ≃
      Fin (outDeg p) × Fin (inDeg q) :=
  Fintype.equivOfCardEq <| by
    simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    have h := WMat_eq_outDeg_mul_inDeg p q
    rw [← h]
    unfold WMat
    simp only [Matrix.sum_apply, kron, Fintype.sum_prod_type]

/-- The full 2D topological conjugacy `Φ : X × Y ≃ ℱ_T` of Equation (11). -/
noncomputable def PhiConj : Conj2 (ProdShift2 ShiftX ShiftY) (FullShift2 AlphaT) :=
  buildPhiConj MMat NMat UMat VMat outDeg inDeg MMax
    MMat_pos MMat_le_MMax NMat_pos UMat_pos VMat_pos outDeg_pos inDeg_pos
    step1Equiv step2Equiv colEquiv

end RevCA

-- ===== RevCA.LinearObstruction =====
namespace RevCA
open Quat Polynomial

/-! ## Section 4.3: Upper triangularization, Vandermonde eigenvalue lemma, and division-ring obstruction -/

/-! ### Part A: Upper triangularization over `ℂ` and consequences -/

private lemma isUpperTriangular_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (A * B).IsUpperTriangular := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : k < i
  · rw [hA hik, zero_mul]
  · have hjk : j < k := lt_of_lt_of_le hij (not_lt.mp hik)
    rw [hB hjk, mul_zero]

private lemma isUpperTriangular_mul_diag {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hA hlt, zero_mul]
    · rw [hB hgt, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma isUpperTriangular_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular := by
  intro i j hij
  simp [Matrix.one_apply, ne_of_gt (show j < i from hij)]

private lemma isUpperTriangular_pow {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.IsUpperTriangular) (k : ℕ) :
    (B ^ k).IsUpperTriangular ∧ ∀ i, (B ^ k) i i = (B i i) ^ k := by
  induction k with
  | zero =>
    exact ⟨isUpperTriangular_one, fun i => by simp⟩
  | succ k ih =>
    rw [pow_succ]
    refine ⟨isUpperTriangular_mul ih.1 hB, fun i => ?_⟩
    rw [isUpperTriangular_mul_diag ih.1 hB i, ih.2 i, pow_succ]

private lemma isUpperTriangular_aeval {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.IsUpperTriangular) (p : ℂ[X]) :
    (Polynomial.aeval B p).IsUpperTriangular ∧ ∀ i, (Polynomial.aeval B p) i i = p.eval (B i i) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add]
    refine ⟨fun i j hij => by simp [ihp.1 hij, ihq.1 hij], fun i => by simp [eval_add, ihp.2 i, ihq.2 i]⟩
  | monomial k a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one]
    have hpow := isUpperTriangular_pow hB k
    refine ⟨?_, ?_⟩
    · intro i j hij
      simp [Matrix.smul_mul, Matrix.one_mul, hpow.1 hij]
    · intro i
      simp [eval_monomial, Matrix.smul_mul, Matrix.one_mul, hpow.2 i]

/-- Every complex square matrix is similar to an upper-triangular matrix. -/
theorem exists_upperTriangular_conj :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ),
      ∃ (U B : Matrix (Fin n) (Fin n) ℂ),
        IsUnit U.det ∧ B.IsUpperTriangular ∧ M = U * B * U⁻¹ := by
  intro n
  induction n with
  | zero =>
    intro M
    refine ⟨1, 0, by simp, fun i => Fin.elim0 i, ?_⟩
    ext i; exact Fin.elim0 i
  | succ n ih =>
    intro M
    haveI : Nontrivial (Fin (n + 1) → ℂ) := Function.nontrivial
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue M.mulVecLin
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hμ.exists_hasEigenvector
    have hv₀_eq : M.mulVec v₀ = μ • v₀ := by
      simpa [Module.End.mem_eigenspace_iff] using hv₀_mem
    let L : Submodule ℂ (Fin (n + 1) → ℂ) := Submodule.span ℂ {v₀}
    obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl L
    have hfinL : Module.finrank ℂ L = 1 := finrank_span_singleton hv₀_ne
    have hfinSum : Module.finrank ℂ L + Module.finrank ℂ W = n + 1 := by
      rw [Submodule.finrank_add_eq_of_isCompl hcompl, Module.finrank_fin_fun]
    have hfinW : Module.finrank ℂ W = n := by omega
    let bW : Module.Basis (Fin n) ℂ W := Module.finBasisOfFinrankEq ℂ W hfinW
    let v₀L : L := ⟨v₀, Submodule.subset_span (Set.mem_singleton v₀)⟩
    have hv₀L_ne : v₀L ≠ 0 := fun h => hv₀_ne (congr_arg Subtype.val h)
    let bL : Module.Basis Unit ℂ L :=
      Module.Basis.mk
        (v := fun _ : Unit => v₀L)
        (by
          rw [Fintype.linearIndependent_iff]
          intro g hg i
          cases i
          simp only [Fintype.sum_unique] at hg
          exact (smul_eq_zero.mp hg).resolve_right hv₀L_ne)
        (by
          intro ⟨x, hx⟩ _
          rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
          rw [Submodule.mem_span_range_iff_exists_fun]
          exact ⟨fun _ => c, by simp [v₀L]⟩)
    let eLW : (L × W) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) := Submodule.prodEquivOfIsCompl L W hcompl
    let eIdx : Unit ⊕ Fin n ≃ Fin (n + 1) :=
      { toFun := Sum.elim (fun _ => 0) Fin.succ
        invFun := Fin.cases (Sum.inl ()) Sum.inr
        left_inv := fun x => by cases x with | inl u => cases u; rfl | inr i => simp
        right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
    let b : Module.Basis (Fin (n + 1)) ℂ (Fin (n + 1) → ℂ) :=
      ((bL.prod bW).map eLW).reindex eIdx
    have hb0 : b 0 = v₀ := by
      have h1 : b 0 = eLW (v₀L, 0) := by simp [b, eIdx, bL]
      rw [h1]
      change (v₀L : Fin (n + 1) → ℂ) + (0 : Fin (n + 1) → ℂ) = v₀
      simp [v₀L]
    let stdB : Module.Basis (Fin (n + 1)) ℂ (Fin (n + 1) → ℂ) := Pi.basisFun ℂ (Fin (n + 1))
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := stdB.toMatrix b
    let Pinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := b.toMatrix stdB
    have hPPinv : P * Pinv = 1 := by
      simp [P, Pinv, Module.Basis.toMatrix_mul_toMatrix_flip]
    have hPinvP : Pinv * P = 1 := by
      simp [P, Pinv, Module.Basis.toMatrix_mul_toMatrix_flip]
    have hPunit : IsUnit P.det :=
      isUnit_iff_exists_inv.mpr ⟨Pinv.det, by rw [← Matrix.det_mul, hPPinv, Matrix.det_one]⟩
    have hPinv_eq : P⁻¹ = Pinv := by
      rw [← Matrix.mul_one P⁻¹, ← hPPinv, ← Matrix.mul_assoc,
          Matrix.nonsing_inv_mul P hPunit, Matrix.one_mul]
    have hPcol0 : P.mulVec (Pi.single 0 1) = v₀ := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, P, stdB, Module.Basis.toMatrix_apply,
        Pi.basisFun_repr, hb0]
    let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Pinv * M * P
    have hM₁_col0 : ∀ i : Fin (n + 1), M₁ i 0 = if i = 0 then μ else 0 := by
      intro i
      have hvec : M₁.mulVec (Pi.single 0 1) = μ • Pi.single 0 1 := by
        calc M₁.mulVec (Pi.single 0 1)
            = (Pinv * M).mulVec (P.mulVec (Pi.single 0 1)) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = Pinv.mulVec (M.mulVec (P.mulVec (Pi.single 0 1))) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = Pinv.mulVec (M.mulVec v₀) := by rw [hPcol0]
          _ = Pinv.mulVec (μ • v₀) := by rw [hv₀_eq]
          _ = μ • (Pinv.mulVec (P.mulVec (Pi.single 0 1))) := by
                rw [Matrix.mulVec_smul, hPcol0]
          _ = μ • Pi.single 0 1 := by
                rw [Matrix.mulVec_mulVec, hPinvP, Matrix.one_mulVec]
      have hi := congr_fun hvec i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
    let M' : Matrix (Fin n) (Fin n) ℂ := fun i j => M₁ i.succ j.succ
    obtain ⟨U', B', hU'unit, hB'tri, hM'eq⟩ := ih M'
    let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of (Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (fun j => U' i j)))
    let Qinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of (Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (fun j => U'⁻¹ i j)))
    have hQ00 : Q 0 0 = 1 := rfl
    have hQ0s : ∀ j : Fin n, Q 0 j.succ = 0 := fun _ => rfl
    have hQs0 : ∀ i : Fin n, Q i.succ 0 = 0 := fun _ => rfl
    have hQss : ∀ i j : Fin n, Q i.succ j.succ = U' i j := fun _ _ => rfl
    have hQi00 : Qinv 0 0 = 1 := rfl
    have hQi0s : ∀ j : Fin n, Qinv 0 j.succ = 0 := fun _ => rfl
    have hQis0 : ∀ i : Fin n, Qinv i.succ 0 = 0 := fun _ => rfl
    have hQiss : ∀ i j : Fin n, Qinv i.succ j.succ = U'⁻¹ i j := fun _ _ => rfl
    have hQQinv : Q * Qinv = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [hQ00, hQi00, hQ0s, hQis0]
      · simp [hQ00, hQi0s, hQ0s, hQiss, Matrix.one_apply, (Fin.succ_ne_zero j').symm]
      · simp [hQs0, hQi00, hQss, hQis0, Matrix.one_apply, Fin.succ_ne_zero i']
      · simp only [hQs0, hQi0s, hQss, hQiss, mul_zero, zero_add]
        have h := congr_fun (congr_fun (Matrix.mul_nonsing_inv U' hU'unit) i') j'
        simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using h
    have hQinvQ : Qinv * Q = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [hQ00, hQi00, hQi0s, hQs0]
      · simp [hQi00, hQ0s, hQi0s, hQss, Matrix.one_apply, (Fin.succ_ne_zero j').symm]
      · simp [hQis0, hQ00, hQiss, hQs0, Matrix.one_apply, Fin.succ_ne_zero i']
      · simp only [hQis0, hQ0s, hQiss, hQss, mul_zero, zero_add]
        have h := congr_fun (congr_fun (Matrix.nonsing_inv_mul U' hU'unit) i') j'
        simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using h
    have hQunit : IsUnit Q.det :=
      isUnit_iff_exists_inv.mpr ⟨Qinv.det, by rw [← Matrix.det_mul, hQQinv, Matrix.det_one]⟩
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Qinv * M₁ * Q
    have hBtri : B.IsUpperTriangular := by
      intro i j hij
      have hij' : j < i := hij
      revert hij'
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro hij'; exact absurd hij' (Fin.not_lt_zero j)
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro _
          change (Qinv * M₁ * Q) i'.succ 0 = 0
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [hQ00, hQs0, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [hQis0, zero_mul, zero_add]
          apply Finset.sum_eq_zero
          intro k _
          rw [hM₁_col0 k.succ]; simp
        · intro hij'
          have hij'' : j' < i' := Fin.succ_lt_succ_iff.mp hij'
          have hsub : B i'.succ j'.succ = B' i' j' := by
            have h1 : B i'.succ j'.succ = (U'⁻¹ * M' * U') i' j' := by
              change (Qinv * M₁ * Q) i'.succ j'.succ = (U'⁻¹ * M' * U') i' j'
              rw [Matrix.mul_apply, Fin.sum_univ_succ]
              simp only [hQ0s, hQss, mul_zero, zero_add]
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun k _ => ?_
              congr 1
              rw [Matrix.mul_apply, Fin.sum_univ_succ]
              simp only [hQis0, hQiss, zero_mul, zero_add]
              rfl
            rw [h1, hM'eq]
            have h2 : U'⁻¹ * (U' * B' * U'⁻¹) * U' = B' := by
              calc U'⁻¹ * (U' * B' * U'⁻¹) * U'
                  = (U'⁻¹ * U') * B' * (U'⁻¹ * U') := by simp [Matrix.mul_assoc]
                _ = B' := by rw [Matrix.nonsing_inv_mul U' hU'unit, Matrix.one_mul, Matrix.mul_one]
            rw [h2]
          rw [hsub, hB'tri hij'']
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := P * Q
    have hUunit : IsUnit U.det := by
      rw [Matrix.det_mul]; exact hPunit.mul hQunit
    have hUinv : U⁻¹ = Qinv * Pinv := by
      have hmul : (Qinv * Pinv) * U = 1 := by
        calc Qinv * Pinv * (P * Q) = Qinv * (Pinv * P) * Q := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hPinvP, Matrix.mul_one, hQinvQ]
      rw [← Matrix.one_mul U⁻¹, ← hmul, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv U hUunit, Matrix.mul_one]
    refine ⟨U, B, hUunit, hBtri, ?_⟩
    rw [hUinv]
    calc M = (P * Pinv) * M * (P * Pinv) := by rw [hPPinv, Matrix.one_mul, Matrix.mul_one]
      _ = P * M₁ * Pinv := by simp [M₁, Matrix.mul_assoc]
      _ = P * ((Q * Qinv) * M₁ * (Q * Qinv)) * Pinv := by rw [hQQinv, Matrix.one_mul, Matrix.mul_one]
      _ = U * B * (Qinv * Pinv) := by simp [U, B, Matrix.mul_assoc]

/-! ### Part B: Vandermonde eigenvalue lemma -/

lemma trace_pow_of_upperTriangular_conj {n : ℕ} {M U B : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnit U.det) (hB : B.IsUpperTriangular) (hM : M = U * B * U⁻¹) (k : ℕ) :
    Matrix.trace (M ^ k) = ∑ i : Fin n, (B i i) ^ k := by
  have hpow : M ^ k = U * B ^ k * U⁻¹ := by
    induction k with
    | zero => simp [Matrix.mul_nonsing_inv U hU]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, hM]
      calc U * B ^ k * U⁻¹ * (U * B * U⁻¹)
          = U * B ^ k * (U⁻¹ * U) * B * U⁻¹ := by simp [Matrix.mul_assoc]
        _ = U * (B ^ k * B) * U⁻¹ := by
            rw [Matrix.nonsing_inv_mul U hU]; simp [Matrix.mul_assoc]
  rw [hpow, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul U hU, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.sum_congr rfl fun i _ => (isUpperTriangular_pow hB k).2 i

lemma trace_aeval_of_upperTriangular_conj {n : ℕ} {M U B : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnit U.det) (hB : B.IsUpperTriangular) (hM : M = U * B * U⁻¹) (p : ℂ[X]) :
    Matrix.trace (Polynomial.aeval M p) = ∑ i : Fin n, p.eval (B i i) := by
  have haeval : Polynomial.aeval M p = U * Polynomial.aeval B p * U⁻¹ := by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [map_add, ihp, ihq, Matrix.mul_add, Matrix.add_mul]
    | monomial k a =>
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul]
      have hpow : M ^ k = U * B ^ k * U⁻¹ := by
        induction k with
        | zero => simp [Matrix.mul_nonsing_inv U hU]
        | succ k ih =>
          rw [pow_succ, pow_succ, ih, hM]
          calc U * B ^ k * U⁻¹ * (U * B * U⁻¹)
              = U * B ^ k * (U⁻¹ * U) * B * U⁻¹ := by simp [Matrix.mul_assoc]
            _ = U * (B ^ k * B) * U⁻¹ := by
                rw [Matrix.nonsing_inv_mul U hU]; simp [Matrix.mul_assoc]
      rw [hpow]
  rw [haeval, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul U hU, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.sum_congr rfl fun i _ => (isUpperTriangular_aeval hB p).2 i

lemma charpoly_of_upperTriangular_conj {n : ℕ} {M U B : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnit U.det) (hB : B.IsUpperTriangular) (hM : M = U * B * U⁻¹) :
    M.charpoly = ∏ i : Fin n, (X - C (B i i)) := by
  have h1 : M.charpoly = B.charpoly := by
    rw [hM, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul U hU, Matrix.mul_one]
  rw [h1, Matrix.charpoly_of_isUpperTriangular B hB]

lemma det_of_upperTriangular_conj {n : ℕ} {M U B : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnit U.det) (hB : B.IsUpperTriangular) (hM : M = U * B * U⁻¹) :
    M.det = ∏ i : Fin n, B i i := by
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv]
  have hcancel : U.det * B.det * (Ring.inverse U.det) = B.det := by
    obtain ⟨u, hu⟩ := hU
    rw [← hu, Ring.inverse_unit]
    calc (u : ℂ) * B.det * (u⁻¹ : ℂˣ) = B.det * ((u : ℂ) * (u⁻¹ : ℂˣ)) := by ring
      _ = B.det := by simp
  rw [hcancel, Matrix.det_of_isUpperTriangular hB]

/-- Vandermonde lemma: if a multiset `S` of nonzero complex numbers satisfies
`∑_{λ ∈ S} λ^k = q` for all `k ≥ 1`, then `S = Multiset.replicate q 1`. -/
theorem multiset_eq_replicate_one_of_sum_pow_eq (S : Multiset ℂ) (h0 : (0 : ℂ) ∉ S) (q : ℕ)
    (hsum : ∀ k : ℕ, 1 ≤ k → (S.map (· ^ k)).sum = (q : ℂ)) :
    S = Multiset.replicate q 1 := by
  classical
  let F : Finset ℂ := insert 1 S.toFinset
  have hF0 : ∀ x ∈ F, x ≠ 0 := by
    intro x hx
    simp only [F, Finset.mem_insert, Multiset.mem_toFinset] at hx
    rcases hx with rfl | hx
    · exact one_ne_zero
    · intro h; subst h; exact h0 hx
  let e : Fin F.card ≃ { x // x ∈ F } := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let f : Fin F.card → ℂ := fun j => (e j).1
  have hf_inj : Function.Injective f := fun i j hij => e.injective (Subtype.ext hij)
  let w : Fin F.card → ℂ := fun j =>
    ((S.count (f j) : ℂ) - if f j = 1 then (q : ℂ) else 0) * f j
  have hw0 : ∀ i : Fin F.card, ∑ j : Fin F.card, w j * f j ^ (i : ℕ) = 0 := by
    intro i
    have hpow_eq : ∑ j : Fin F.card, ((S.count (f j) : ℂ) * f j ^ ((i : ℕ) + 1)) = (q : ℂ) := by
      have h1 : ∑ x ∈ F, (S.count x : ℂ) * x ^ ((i : ℕ) + 1) = (S.map (· ^ ((i : ℕ) + 1))).sum := by
        have hms : ∀ (M : Multiset ℂ) (g : ℂ → ℂ),
            (M.map g).sum = ∑ x ∈ M.toFinset, (M.count x : ℂ) * g x := by
          intro M g
          induction M using Multiset.induction with
          | empty => simp
          | cons a s ih =>
            rw [Multiset.map_cons, Multiset.sum_cons, ih]
            by_cases ha : a ∈ s
            · have htf : (a ::ₘ s).toFinset = s.toFinset := by
                ext x; simp only [Multiset.mem_toFinset, Multiset.mem_cons]
                exact ⟨fun h => h.elim (fun he => he ▸ ha) id, Or.inr⟩
              rw [htf]
              have hmem : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
              rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
              have hrest : ∑ x ∈ s.toFinset.erase a, ((a ::ₘ s).count x : ℂ) * g x =
                  ∑ x ∈ s.toFinset.erase a, (s.count x : ℂ) * g x := by
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
              rw [hrest, Multiset.count_cons_self]
              push_cast; ring
            · have htf : (a ::ₘ s).toFinset = insert a s.toFinset := by
                ext x; simp [Multiset.mem_toFinset, Multiset.mem_cons]
              rw [htf, Finset.sum_insert (by simpa [Multiset.mem_toFinset] using ha)]
              have hrest : ∑ x ∈ s.toFinset, ((a ::ₘ s).count x : ℂ) * g x =
                  ∑ x ∈ s.toFinset, (s.count x : ℂ) * g x := by
                refine Finset.sum_congr rfl fun x hx => ?_
                have hne : x ≠ a := fun he => ha (he ▸ Multiset.mem_toFinset.mp hx)
                rw [Multiset.count_cons_of_ne hne]
              rw [hrest, Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha]
              simp
        rw [hms S (· ^ ((i : ℕ) + 1))]
        have hsub : S.toFinset ⊆ F := Finset.subset_insert 1 S.toFinset
        symm
        rw [Finset.sum_subset hsub]
        intro x _ hx
        have : S.count x = 0 := Multiset.count_eq_zero.mpr (by simpa using hx)
        simp [this]
      have h2 : ∑ j : Fin F.card, (S.count (f j) : ℂ) * f j ^ ((i : ℕ) + 1) =
          ∑ x ∈ F, (S.count x : ℂ) * x ^ ((i : ℕ) + 1) := by
        rw [← Finset.sum_coe_sort F]
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [h2, h1, hsum ((i : ℕ) + 1) (Nat.succ_pos _)]
    have hone_eq : ∑ j : Fin F.card, (if f j = 1 then (q : ℂ) else 0) * f j ^ ((i : ℕ) + 1) = (q : ℂ) := by
      have h2 : ∑ j : Fin F.card, (if f j = 1 then (q : ℂ) else 0) * f j ^ ((i : ℕ) + 1) =
          ∑ x ∈ F, (if x = 1 then (q : ℂ) else 0) * x ^ ((i : ℕ) + 1) := by
        rw [← Finset.sum_coe_sort F]
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [h2, Finset.sum_eq_single (1 : ℂ)]
      · simp
      · intro x _ hx; simp [hx]
      · intro h1; exact absurd (Finset.mem_insert_self 1 S.toFinset) h1
    calc ∑ j : Fin F.card, w j * f j ^ (i : ℕ)
        = ∑ j : Fin F.card, ((S.count (f j) : ℂ) * f j ^ ((i : ℕ) + 1) -
            (if f j = 1 then (q : ℂ) else 0) * f j ^ ((i : ℕ) + 1)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [w]; rw [pow_succ]; ring
      _ = (q : ℂ) - (q : ℂ) := by rw [Finset.sum_sub_distrib, hpow_eq, hone_eq]
      _ = 0 := sub_self _
  have hw_eq : w = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hw0
  ext x
  by_cases hxF : x ∈ F
  · let j : Fin F.card := e.symm ⟨x, hxF⟩
    have hfj : f j = x := by simp [f, j]
    have hj := congr_fun hw_eq j
    dsimp [w] at hj
    rw [hfj] at hj
    have hdiff : (S.count x : ℂ) - (if x = 1 then (q : ℂ) else 0) = 0 :=
      (mul_eq_zero.mp hj).resolve_right (hF0 x hxF)
    have hce : (S.count x : ℂ) = if x = 1 then (q : ℂ) else 0 := sub_eq_zero.mp hdiff
    by_cases hx1 : x = 1
    · subst hx1
      simp only [↓reduceIte] at hce
      have hnat : S.count 1 = q := by exact_mod_cast hce
      simp [hnat]
    · simp only [hx1, ↓reduceIte] at hce
      have hnat : S.count x = 0 := by exact_mod_cast hce
      simp [hnat, Multiset.count_replicate, Ne.symm hx1]
  · have hxS : x ∉ S := fun h => hxF (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr h))
    have hx1 : x ≠ 1 := fun h => hxF (h ▸ Finset.mem_insert_self 1 S.toFinset)
    simp [Multiset.count_eq_zero.mpr hxS, Multiset.count_replicate, Ne.symm hx1]

/-! ### Part C: Polynomial spectral projection and `r ≥ 4` for division-ring trace representations -/

/-- Matrix `M` mapped from `ℚ` to `ℂ`. -/
noncomputable abbrev matQtoC {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℂ :=
  M.map (algebraMap ℚ ℂ)

lemma matQtoC_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    matQtoC (A * B) = matQtoC A * matQtoC B :=
  Matrix.map_mul

lemma matQtoC_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    matQtoC (A ^ k) = (matQtoC A) ^ k := by
  induction k with
  | zero => simp [matQtoC]
  | succ k ih => rw [pow_succ, pow_succ, matQtoC_mul, ih]

lemma matQtoC_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    Matrix.trace (matQtoC A) = algebraMap ℚ ℂ (Matrix.trace A) := by
  simp [matQtoC, Matrix.trace, Matrix.diag]

lemma matQtoC_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    (matQtoC A).det = algebraMap ℚ ℂ A.det :=
  (RingHom.map_det (algebraMap ℚ ℂ) A).symm

lemma matQtoC_aeval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (p : ℚ[X]) :
    matQtoC (Polynomial.aeval A p) = Polynomial.aeval (matQtoC A) (p.map (algebraMap ℚ ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Polynomial.map_add, map_add, ← ihp, ← ihq]
    ext i j; simp [matQtoC]
  | monomial k a =>
    ext i j
    rw [aeval_monomial, Polynomial.map_monomial, aeval_monomial]
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, matQtoC,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    congr 1
    simpa [matQtoC] using congr_fun (congr_fun (matQtoC_pow A k) i) j

/-- Core division-ring dimension bound: if `D` is a 4-dimensional division algebra over `ℚ`,
`P : D →ₗ[ℚ] M_d(ℚ)` has `P 1` with nonzero complex eigenvalues equal to `r` copies of `1` (`r ≥ 1`),
and `Tr (P x₁ ⋯ P x_m) = r` whenever `x₁ ⋯ x_m = 1` (`m ≥ 1`), then `4 ≤ r`. -/
theorem four_le_of_divRing_trace_rep {D : Type*} [DivisionRing D] [Algebra ℚ D]
    (hfinD : Module.finrank ℚ D = 4) {d r : ℕ} (hr : 1 ≤ r)
    (P : D →ₗ[ℚ] Matrix (Fin d) (Fin d) ℚ)
    (hP1_eigs : ∀ k : ℕ, 1 ≤ k → Matrix.trace ((P 1) ^ k) = (r : ℚ))
    (hP_prod : ∀ xs : List D, xs ≠ [] → xs.prod = 1 → Matrix.trace (xs.map P).prod = (r : ℚ)) :
    4 ≤ r := by
  classical
  -- Step 1: Upper-triangularize P 1 over ℂ and apply Vandermonde
  obtain ⟨U, B, hU, hB, hP1_eq⟩ := exists_upperTriangular_conj (matQtoC (P 1))
  let diagM : Multiset ℂ := (Finset.univ : Finset (Fin d)).val.map (fun i => B i i)
  let nzM : Multiset ℂ := diagM.filter (· ≠ 0)
  have hnz_sum : ∀ k : ℕ, 1 ≤ k → (nzM.map (· ^ k)).sum = (r : ℂ) := by
    intro k hk
    have htr : Matrix.trace ((matQtoC (P 1)) ^ k) = (r : ℂ) := by
      rw [← matQtoC_pow, matQtoC_trace, hP1_eigs k hk]; simp
    rw [trace_pow_of_upperTriangular_conj hU hB hP1_eq k] at htr
    rw [← htr]
    have hdiag : ∑ i : Fin d, (B i i) ^ k = (diagM.map (· ^ k)).sum := by
      dsimp only [diagM]; rw [Multiset.map_map]; rfl
    rw [hdiag]
    have hsplit : diagM = nzM + diagM.filter (· = 0) := by
      simpa [nzM] using (Multiset.filter_add_not (fun x : ℂ => x ≠ 0) diagM).symm
    conv_rhs => rw [hsplit]
    rw [Multiset.map_add, Multiset.sum_add]
    have hzero : ((diagM.filter (· = 0)).map (· ^ k)).sum = 0 := by
      apply Multiset.sum_eq_zero
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
      have hy0 : y = 0 := (Multiset.mem_filter.mp hy).2
      rw [hy0, zero_pow (by omega)]
    rw [hzero, add_zero]
  have hnz_eq : nzM = Multiset.replicate r 1 :=
    multiset_eq_replicate_one_of_sum_pow_eq nzM (by simp [nzM]) r hnz_sum
  have hdiag_vals : ∀ i : Fin d, B i i = 0 ∨ B i i = 1 := by
    intro i
    by_cases h0 : B i i = 0
    · exact Or.inl h0
    · right
      have hmem : B i i ∈ nzM :=
        Multiset.mem_filter.mpr ⟨Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩, h0⟩
      rw [hnz_eq] at hmem
      exact Multiset.eq_of_mem_replicate hmem
  have hr_le_d : r ≤ d := by
    have h1 : nzM.card ≤ diagM.card := Multiset.card_le_card (Multiset.filter_le _ _)
    simpa [hnz_eq, diagM] using h1
  have hd_pos : 1 ≤ d := le_trans hr hr_le_d
  -- Step 2: Characteristic polynomial of P 1 over ℚ divides X^d * (X - 1)^d, so (P 1)^d * (P 1 - 1)^d = 0
  have hchar_dvd : (P 1).charpoly ∣ X ^ d * (X - 1) ^ d := by
    -- Show equality over ℂ first, then pull back via injective map
    let n0 : ℕ := (Finset.univ.filter (fun i : Fin d => B i i = 0)).card
    let n1 : ℕ := (Finset.univ.filter (fun i : Fin d => B i i = 1)).card
    have hn0_le : n0 ≤ d := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin d)) (fun i => B i i = 0)
      simpa using this
    have hn1_le : n1 ≤ d := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin d)) (fun i => B i i = 1)
      simpa using this
    have hcharC : (matQtoC (P 1)).charpoly = X ^ n0 * (X - 1) ^ n1 := by
      rw [charpoly_of_upperTriangular_conj hU hB hP1_eq]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d => B i i = 0)]
      have hleft : ∏ i ∈ Finset.univ.filter (fun i : Fin d => B i i = 0), (X - C (B i i)) = X ^ n0 := by
        calc ∏ i ∈ Finset.univ.filter (fun i : Fin d => B i i = 0), (X - C (B i i))
            = ∏ _i ∈ Finset.univ.filter (fun i : Fin d => B i i = 0), X := by
                refine Finset.prod_congr rfl fun i hi => ?_
                rw [(Finset.mem_filter.mp hi).2]; simp
          _ = X ^ n0 := by simp [n0]
      have hright : ∏ i ∈ Finset.univ.filter (fun i : Fin d => ¬ B i i = 0), (X - C (B i i)) = (X - 1) ^ n1 := by
        have hflt : Finset.univ.filter (fun i : Fin d => ¬ B i i = 0) =
            Finset.univ.filter (fun i : Fin d => B i i = 1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hdiag_vals i with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [hflt]
        calc ∏ i ∈ Finset.univ.filter (fun i : Fin d => B i i = 1), (X - C (B i i))
            = ∏ _i ∈ Finset.univ.filter (fun i : Fin d => B i i = 1), (X - 1) := by
                refine Finset.prod_congr rfl fun i hi => ?_
                rw [(Finset.mem_filter.mp hi).2]; simp
          _ = (X - 1) ^ n1 := by simp [n1]
      rw [hleft, hright]
    have hcharQ : (P 1).charpoly = X ^ n0 * (X - 1) ^ n1 := by
      apply Polynomial.map_injective (algebraMap ℚ ℂ) (RingHom.injective _)
      rw [← Matrix.charpoly_map, hcharC]
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
    rw [hcharQ]
    exact mul_dvd_mul (pow_dvd_pow X hn0_le) (pow_dvd_pow (X - 1) hn1_le)
  have hnil : Polynomial.aeval (P 1) (X ^ d * (X - 1) ^ d : ℚ[X]) = 0 := by
    obtain ⟨q, hq⟩ := hchar_dvd
    rw [hq, map_mul, Matrix.aeval_self_charpoly, zero_mul]
  -- Step 3: Polynomial spectral projection E = aeval (P 1) f
  have hcop : IsCoprime (X ^ d : ℚ[X]) ((X - 1) ^ d) := by
    have h1 : IsCoprime (X : ℚ[X]) (X - 1) := ⟨1, -1, by ring⟩
    exact h1.pow
  obtain ⟨u, v, huv⟩ := hcop
  let f : ℚ[X] := u * X ^ d
  have hf0 : f.eval 0 = 0 := by
    simp [f, zero_pow (by omega : d ≠ 0)]
  have hf1 : f.eval 1 = 1 := by
    have h := congr_arg (Polynomial.eval 1) huv
    simp [zero_pow (by omega : d ≠ 0)] at h
    simpa [f] using h
  have h1subf : (1 : ℚ[X]) - f = v * (X - 1) ^ d := by
    dsimp [f]; linear_combination -huv
  let E : Matrix (Fin d) (Fin d) ℚ := Polynomial.aeval (P 1) f
  have hE_idem : E * E = E := by
    have h0 : E * (1 - E) = 0 := by
      calc E * (1 - E)
          = Polynomial.aeval (P 1) (f * ((1 : ℚ[X]) - f)) := by simp [E]
        _ = Polynomial.aeval (P 1) ((u * v) * (X ^ d * (X - 1) ^ d : ℚ[X])) := by
              rw [h1subf]; dsimp [f]; congr 1; ring
        _ = Polynomial.aeval (P 1) (u * v) * Polynomial.aeval (P 1) (X ^ d * (X - 1) ^ d : ℚ[X]) := by
              rw [map_mul]
        _ = 0 := by rw [hnil, mul_zero]
    rw [mul_sub, mul_one] at h0
    exact (sub_eq_zero.mp h0).symm
  have hE_trace : Matrix.trace E = (r : ℚ) := by
    apply (algebraMap ℚ ℂ).injective
    rw [← matQtoC_trace]
    dsimp [E]
    rw [matQtoC_aeval, trace_aeval_of_upperTriangular_conj hU hB hP1_eq]
    have hev : ∀ i : Fin d, (f.map (algebraMap ℚ ℂ)).eval (B i i) = if B i i = 1 then 1 else 0 := by
      intro i
      rcases hdiag_vals i with h0 | h1
      · rw [h0]; simp only [zero_ne_one, ↓reduceIte]
        have h := Polynomial.eval_map_apply (f := algebraMap ℚ ℂ) (p := f) (x := (0 : ℚ))
        simpa [hf0] using h
      · rw [h1]; simp only [↓reduceIte]
        have h := Polynomial.eval_map_apply (f := algebraMap ℚ ℂ) (p := f) (x := (1 : ℚ))
        simpa [hf1] using h
    simp_rw [hev]
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun i : Fin d => B i i = 1)).card = r := by
      have h1 : (Finset.univ.filter (fun i : Fin d => B i i = 1)).card = nzM.card := by
        have hflt : Finset.univ.filter (fun i : Fin d => B i i = 1) =
            Finset.univ.filter (fun i : Fin d => B i i ≠ 0) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hdiag_vals i with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [hflt]
        have hnz_eq' : nzM = (Finset.univ.val.filter (fun i : Fin d => B i i ≠ 0)).map (fun i => B i i) := by
          dsimp only [nzM, diagM]
          rw [Multiset.filter_map]
          rfl
        rw [hnz_eq', Multiset.card_map]
        rfl
      rw [h1, hnz_eq, Multiset.card_replicate]
    rw [hcard]; simp
  -- Step 4: Inserting E into trace products does not change trace
  have hinsert : ∀ n : ℕ, ∀ l : List (Option D),
      l.count none = n →
      (l.filterMap id) ≠ [] →
      (l.filterMap id).prod = 1 →
      Matrix.trace (l.map (Option.elim' E P)).prod = (r : ℚ) := by
    intro n
    induction n with
    | zero =>
      intro l hcnt hne hprod
      have hmap : ∀ l : List (Option D), l.count none = 0 →
          l.map (Option.elim' E P) = (l.filterMap id).map P := by
        intro l hcnt
        induction l with
        | nil => rfl
        | cons a tl ih =>
          cases a with
          | none => simp at hcnt
          | some x =>
            simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, add_zero] at hcnt
            simp [ih hcnt]
      rw [hmap l hcnt]
      exact hP_prod _ hne hprod
    | succ n ih =>
      intro l hcnt hne hprod
      have hmem : none ∈ l := List.count_pos_iff.mp (by omega)
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
      have hcnt12 : (l₁ ++ l₂).count none = n := by
        simp only [List.count_append, List.count_cons_self] at hcnt ⊢
        omega
      -- Expand E = ∑ k ∈ f.support, (f.coeff k) • (P 1)^k
      have hE_sum : E = ∑ k ∈ f.support, f.coeff k • (P 1) ^ k := by
        dsimp [E]
        conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow f]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]
      have hprod_split :
          ((l₁ ++ none :: l₂).map (Option.elim' E P)).prod =
            ∑ k ∈ f.support, f.coeff k •
              ((l₁ ++ List.replicate k (some (1 : D)) ++ l₂).map (Option.elim' E P)).prod := by
        simp only [List.map_append, List.map_cons, Option.elim'_none, List.prod_append,
          List.prod_cons, hE_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        simp only [List.map_replicate, Option.elim'_some, List.prod_replicate, Matrix.mul_assoc]
      rw [hprod_split, Matrix.trace_sum]
      have hterm : ∀ k ∈ f.support,
          Matrix.trace (f.coeff k • ((l₁ ++ List.replicate k (some (1 : D)) ++ l₂).map (Option.elim' E P)).prod) =
            f.coeff k * (r : ℚ) := by
        intro k _
        rw [Matrix.trace_smul, smul_eq_mul]
        congr 1
        apply ih
        · simp only [List.count_append, List.count_replicate, beq_iff_eq, reduceCtorEq, ↓reduceIte,
            add_zero]
          simpa [List.count_append] using hcnt12
        · intro hemp
          apply hne
          simp only [List.filterMap_append, List.filterMap_cons_none, List.append_eq_nil_iff] at hemp ⊢
          exact ⟨hemp.1.1, hemp.2⟩
        · simp only [List.filterMap_append, List.filterMap_cons_none, List.prod_append] at hprod ⊢
          have hrep : (List.replicate k (some (1 : D))).filterMap id = List.replicate k (1 : D) := by
            induction k with
            | zero => rfl
            | succ m ihm => simp [List.replicate_succ, ihm]
          rw [hrep, List.prod_replicate, one_pow, mul_one]
          exact hprod
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hsum_f : ∑ k ∈ f.support, f.coeff k = 1 := by
        rw [← hf1, Polynomial.eval_eq_sum, Polynomial.sum_def]
        simp
      rw [hsum_f, one_mul]
  -- Step 5: Restrict E * P x * E to W = range E.mulVecLin
  let W : Submodule ℚ (Fin d → ℚ) := LinearMap.range E.mulVecLin
  let K : Submodule ℚ (Fin d → ℚ) := LinearMap.ker E.mulVecLin
  have hcompl : IsCompl W K := by
    constructor
    · rw [disjoint_iff]
      ext v
      simp only [Submodule.mem_inf, Submodule.mem_bot, W, K, LinearMap.mem_range,
        LinearMap.mem_ker, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨⟨u, rfl⟩, hEv⟩
        rw [Matrix.mulVec_mulVec, hE_idem] at hEv
        exact hEv
      · rintro rfl; exact ⟨⟨0, by simp⟩, by simp⟩
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      rw [Submodule.mem_sup]
      refine ⟨E.mulVec v, ⟨v, rfl⟩, v - E.mulVec v, ?_, by abel⟩
      simp only [K, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec, hE_idem, sub_self]
  let r' : ℕ := Module.finrank ℚ W
  let s' : ℕ := Module.finrank ℚ K
  let bW : Module.Basis (Fin r') ℚ W := Module.finBasisOfFinrankEq ℚ W rfl
  let bK : Module.Basis (Fin s') ℚ K := Module.finBasisOfFinrankEq ℚ K rfl
  let eWK : (W × K) ≃ₗ[ℚ] (Fin d → ℚ) := Submodule.prodEquivOfIsCompl W K hcompl
  let b : Module.Basis (Fin r' ⊕ Fin s') ℚ (Fin d → ℚ) := (bW.prod bK).map eWK
  have hb_inl : ∀ i : Fin r', E.mulVec (b (Sum.inl i)) = b (Sum.inl i) := by
    intro i
    have hmem : b (Sum.inl i) ∈ W := by
      have h1 : b (Sum.inl i) = eWK (bW i, 0) := by simp [b]
      rw [h1]
      change (bW i : Fin d → ℚ) + (0 : Fin d → ℚ) ∈ W
      rw [add_zero]; exact (bW i).2
    rcases hmem with ⟨u, hu⟩
    rw [← hu]
    change E.mulVec (E.mulVec u) = E.mulVec u
    rw [Matrix.mulVec_mulVec, hE_idem]
  have hb_inr : ∀ j : Fin s', E.mulVec (b (Sum.inr j)) = 0 := by
    intro j
    have hmem : b (Sum.inr j) ∈ K := by
      have h1 : b (Sum.inr j) = eWK (0, bK j) := by simp [b]
      rw [h1]
      change (0 : Fin d → ℚ) + (bK j : Fin d → ℚ) ∈ K
      rw [zero_add]; exact (bK j).2
    simpa [K] using hmem
  have hrep_inW : ∀ v ∈ W, ∀ j : Fin s', b.repr v (Sum.inr j) = 0 := by
    intro v hv j
    have hv' : v = eWK (⟨v, hv⟩, 0) := by
      change v = v + 0; simp
    rw [hv']
    have hmap : b.repr (eWK (⟨v, hv⟩, 0)) = (bW.prod bK).repr (⟨v, hv⟩, 0) := by
      simp [b]
    rw [hmap]; simp
  let blockTL : Matrix (Fin d) (Fin d) ℚ →ₗ[ℚ] Matrix (Fin r') (Fin r') ℚ :=
    { toFun := fun T i j => LinearMap.toMatrix b b T.mulVecLin (Sum.inl i) (Sum.inl j)
      map_add' := fun T₁ T₂ => by
        ext i j
        change LinearMap.toMatrix b b (T₁ + T₂).mulVecLin (Sum.inl i) (Sum.inl j) =
          LinearMap.toMatrix b b T₁.mulVecLin (Sum.inl i) (Sum.inl j) +
          LinearMap.toMatrix b b T₂.mulVecLin (Sum.inl i) (Sum.inl j)
        simp [LinearMap.toMatrix_apply, Matrix.add_mulVec]
      map_smul' := fun q T => by
        ext i j
        change LinearMap.toMatrix b b (q • T).mulVecLin (Sum.inl i) (Sum.inl j) =
          q * LinearMap.toMatrix b b T.mulVecLin (Sum.inl i) (Sum.inl j)
        simp [LinearMap.toMatrix_apply, Matrix.smul_mulVec] }
  have hblock_zero_col : ∀ T : Matrix (Fin d) (Fin d) ℚ, T * E = T →
      ∀ k : Fin r' ⊕ Fin s', ∀ j : Fin s',
        LinearMap.toMatrix b b T.mulVecLin k (Sum.inr j) = 0 := by
    intro T hTE k j
    rw [LinearMap.toMatrix_apply]
    have hv : T.mulVec (b (Sum.inr j)) = 0 := by
      rw [← hTE, ← Matrix.mulVec_mulVec, hb_inr j, Matrix.mulVec_zero]
    simp [hv]
  have hblock_zero_row : ∀ T : Matrix (Fin d) (Fin d) ℚ, E * T = T →
      ∀ j : Fin s', ∀ k : Fin r' ⊕ Fin s',
        LinearMap.toMatrix b b T.mulVecLin (Sum.inr j) k = 0 := by
    intro T hET j k
    rw [LinearMap.toMatrix_apply]
    apply hrep_inW _ _ j
    refine ⟨T.mulVec (b k), ?_⟩
    simp [Matrix.mulVec_mulVec, hET]
  have hblock_mul : ∀ T₁ T₂ : Matrix (Fin d) (Fin d) ℚ,
      E * T₁ = T₁ → T₁ * E = T₁ → E * T₂ = T₂ → T₂ * E = T₂ →
      blockTL (T₁ * T₂) = blockTL T₁ * blockTL T₂ := by
    intro T₁ T₂ hET₁ hT₁E hET₂ hT₂E
    ext i j
    have hcomp : LinearMap.toMatrix b b (T₁ * T₂).mulVecLin =
        LinearMap.toMatrix b b T₁.mulVecLin * LinearMap.toMatrix b b T₂.mulVecLin := by
      rw [Matrix.mulVecLin_mul, LinearMap.toMatrix_comp b b b]
    change LinearMap.toMatrix b b (T₁ * T₂).mulVecLin (Sum.inl i) (Sum.inl j) = _
    rw [hcomp, Matrix.mul_apply, Fintype.sum_sum_type]
    have hright : ∑ k : Fin s',
        LinearMap.toMatrix b b T₁.mulVecLin (Sum.inl i) (Sum.inr k) *
        LinearMap.toMatrix b b T₂.mulVecLin (Sum.inr k) (Sum.inl j) = 0 := by
      apply Finset.sum_eq_zero
      intro k _; rw [hblock_zero_col T₁ hT₁E, zero_mul]
    rw [hright, add_zero]
    rfl
  have hblock_trace : ∀ T : Matrix (Fin d) (Fin d) ℚ, E * T = T →
      Matrix.trace (blockTL T) = Matrix.trace T := by
    intro T hET
    have htr : Matrix.trace (LinearMap.toMatrix b b T.mulVecLin) = Matrix.trace T := by
      let stdQ := Pi.basisFun ℚ (Fin d)
      have hstd : LinearMap.toMatrix stdQ stdQ T.mulVecLin = T := by
        ext i j; simp [stdQ, LinearMap.toMatrix_apply, Matrix.mulVec_single]
      rw [← LinearMap.trace_eq_matrix_trace ℚ b, LinearMap.trace_eq_matrix_trace ℚ stdQ, hstd]
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
    have hright : ∑ j : Fin s', LinearMap.toMatrix b b T.mulVecLin (Sum.inr j) (Sum.inr j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _; exact hblock_zero_row T hET j (Sum.inr j)
    rw [hright, add_zero]
    rfl
  have hblock_E : blockTL E = 1 := by
    ext i j
    change LinearMap.toMatrix b b E.mulVecLin (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin r') (Fin r') ℚ) i j
    rw [LinearMap.toMatrix_apply]
    simp only [Matrix.mulVecLin_apply, hb_inl j, Module.Basis.repr_self, Finsupp.single_apply,
      Sum.inl.injEq, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hr'_eq : r' = r := by
    have h1 : Matrix.trace (blockTL E) = Matrix.trace E := hblock_trace E hE_idem
    rw [hblock_E, Matrix.trace_one, Fintype.card_fin, hE_trace] at h1
    exact_mod_cast h1
  -- Step 6: Define P_E(x) = blockTL (E * P x * E) and prove P_E(x) is invertible for x ≠ 0
  let PE : D →ₗ[ℚ] Matrix (Fin r') (Fin r') ℚ :=
    { toFun := fun x => blockTL (E * P x * E)
      map_add' := fun x y => by
        rw [map_add, Matrix.mul_add, Matrix.add_mul, map_add]
      map_smul' := fun q x => by
        simp [map_smul, Matrix.mul_smul, Matrix.smul_mul] }
  have hE_sand_L : ∀ x : D, E * (E * P x * E) = E * P x * E := fun x => by
    simp [← Matrix.mul_assoc, hE_idem]
  have hE_sand_R : ∀ x : D, (E * P x * E) * E = E * P x * E := fun x => by
    simp [Matrix.mul_assoc, hE_idem]
  have hPE_inv : ∀ x : D, x ≠ 0 → (PE x).det ≠ 0 := by
    intro x hx
    let A : Matrix (Fin d) (Fin d) ℚ := (E * P x * E) * (E * P x⁻¹ * E)
    have hEA : E * A = A := by simp [A, ← Matrix.mul_assoc, hE_idem]
    have hAE : A * E = A := by simp [A, Matrix.mul_assoc, hE_idem]
    have hblockA : blockTL A = PE x * PE x⁻¹ :=
      hblock_mul _ _ (hE_sand_L x) (hE_sand_R x) (hE_sand_L x⁻¹) (hE_sand_R x⁻¹)
    have htr_pow : ∀ k : ℕ, 1 ≤ k → Matrix.trace ((PE x * PE x⁻¹) ^ k) = (r' : ℚ) := by
      intro k hk
      have hpow_block : ∀ m : ℕ, 1 ≤ m → blockTL (A ^ m) = (PE x * PE x⁻¹) ^ m ∧ E * A ^ m = A ^ m ∧ A ^ m * E = A ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          cases m with
          | zero => simpa using ⟨hblockA, hEA, hAE⟩
          | succ m' =>
            obtain ⟨hb, hL, hR⟩ := ihm (Nat.succ_pos _)
            refine ⟨?_, ?_, ?_⟩
            · rw [pow_succ A (m' + 1), pow_succ (PE x * PE x⁻¹) (m' + 1),
                  hblock_mul _ _ hL hR hEA hAE, hb, hblockA]
            · rw [pow_succ A (m' + 1), ← Matrix.mul_assoc, hL]
            · rw [pow_succ A (m' + 1), Matrix.mul_assoc, hAE]
      obtain ⟨hb, hL, _⟩ := hpow_block k hk
      rw [← hb, hblock_trace _ hL, hr'_eq]
      -- Express A^k as list product with none's and some's
      let pairL : List (Option D) := [none, some x, none, some x⁻¹, none]
      let fullL : List (Option D) := (List.replicate k pairL).flatten
      have hfull_prod : (fullL.map (Option.elim' E P)).prod = A ^ k := by
        have hpair : (pairL.map (Option.elim' E P)).prod = A := by
          simp only [pairL, A, List.map_cons, List.map_nil, Option.elim'_none, Option.elim'_some,
            List.prod_cons, List.prod_nil, mul_one, Matrix.mul_assoc]
          have hEE : E * (E * (P x⁻¹ * E)) = E * (P x⁻¹ * E) := by
            rw [← Matrix.mul_assoc, hE_idem]
          rw [hEE]
        dsimp only [fullL]
        rw [List.map_flatten, List.prod_flatten, List.map_map]
        have hrep : (List.replicate k pairL).map (List.prod ∘ List.map (Option.elim' E P)) =
            List.replicate k A := by
          rw [List.map_replicate]; simp [hpair]
        rw [hrep, List.prod_replicate]
      rw [← hfull_prod]
      apply hinsert (fullL.count none) fullL rfl
      · intro hemp
        cases k with
        | zero => omega
        | succ k' =>
          simp [fullL, pairL, List.replicate_succ] at hemp
      · dsimp [fullL]
        have hflt : (List.replicate k pairL).flatten.filterMap id =
            (List.replicate k [x, x⁻¹]).flatten := by
          induction k with
          | zero => rfl
          | succ m ihm =>
            simp [List.replicate_succ, pairL, ihm]
        rw [hflt, List.prod_flatten, List.map_replicate, List.prod_replicate]
        simp [mul_inv_cancel₀ hx]
    -- Apply Vandermonde to (PE x * PE x⁻¹) over ℂ: all r' eigenvalues are 1, so det = 1
    obtain ⟨U2, B2, hU2, hB2, hM2⟩ := exists_upperTriangular_conj (matQtoC (PE x * PE x⁻¹))
    let d2 : Multiset ℂ := (Finset.univ : Finset (Fin r')).val.map (fun i => B2 i i)
    let nz2 : Multiset ℂ := d2.filter (· ≠ 0)
    have hnz2_sum : ∀ k : ℕ, 1 ≤ k → (nz2.map (· ^ k)).sum = (r' : ℂ) := by
      intro k hk
      have htr : Matrix.trace ((matQtoC (PE x * PE x⁻¹)) ^ k) = (r' : ℂ) := by
        rw [← matQtoC_pow, matQtoC_trace, htr_pow k hk]; simp
      rw [trace_pow_of_upperTriangular_conj hU2 hB2 hM2 k] at htr
      rw [← htr]
      have hdiag : ∑ i : Fin r', (B2 i i) ^ k = (d2.map (· ^ k)).sum := by
        dsimp only [d2]; rw [Multiset.map_map]; rfl
      rw [hdiag]
      have hsplit : d2 = nz2 + d2.filter (· = 0) := by
        simpa [nz2] using (Multiset.filter_add_not (fun z : ℂ => z ≠ 0) d2).symm
      conv_rhs => rw [hsplit]
      rw [Multiset.map_add, Multiset.sum_add]
      have hzero : ((d2.filter (· = 0)).map (· ^ k)).sum = 0 := by
        apply Multiset.sum_eq_zero
        intro z hz
        rcases Multiset.mem_map.mp hz with ⟨y, hy, rfl⟩
        rw [(Multiset.mem_filter.mp hy).2, zero_pow (by omega)]
      rw [hzero, add_zero]
    have hnz2_eq : nz2 = Multiset.replicate r' 1 :=
      multiset_eq_replicate_one_of_sum_pow_eq nz2 (by simp [nz2]) r' hnz2_sum
    have hall_one : ∀ i : Fin r', B2 i i = 1 := by
      have hcard : nz2.card = d2.card := by simp [hnz2_eq, d2]
      have hsub : nz2 ≤ d2 := Multiset.filter_le _ _
      have heq_all : nz2 = d2 := Multiset.eq_of_le_of_card_le hsub (le_of_eq hcard.symm)
      intro i
      have hmem : B2 i i ∈ Multiset.replicate r' 1 := by
        rw [← hnz2_eq, heq_all]
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      exact Multiset.eq_of_mem_replicate hmem
    have hdetC : (matQtoC (PE x * PE x⁻¹)).det = 1 := by
      rw [det_of_upperTriangular_conj hU2 hB2 hM2]
      simp [hall_one]
    have hdetQ : (PE x * PE x⁻¹).det = 1 := by
      apply (algebraMap ℚ ℂ).injective
      rw [← matQtoC_det, hdetC, map_one]
    rw [Matrix.det_mul] at hdetQ
    intro h0
    rw [h0, zero_mul] at hdetQ
    exact zero_ne_one hdetQ
  -- Step 7: Linear injection D →ₗ[ℚ] (Fin r' → ℚ) via w₀ ≠ 0
  have hr'_pos : 0 < r' := by omega
  let w₀ : Fin r' → ℚ := Pi.single ⟨0, hr'_pos⟩ 1
  have hw₀_ne : w₀ ≠ 0 := by
    intro h; have := congr_fun h ⟨0, hr'_pos⟩; simp [w₀] at this
  let φ : D →ₗ[ℚ] (Fin r' → ℚ) :=
    { toFun := fun x => (PE x).mulVec w₀
      map_add' := fun x y => by simp [map_add, Matrix.add_mulVec]
      map_smul' := fun q x => by simp [map_smul, Matrix.smul_mulVec] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have hdet := hPE_inv x hne
    have hunit : IsUnit (PE x).det := isUnit_iff_ne_zero.mpr hdet
    have h0 : w₀ = 0 := by
      calc w₀ = ((PE x)⁻¹ * PE x).mulVec w₀ := by
              rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
        _ = (PE x)⁻¹.mulVec ((PE x).mulVec w₀) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (PE x)⁻¹.mulVec 0 := by rw [show (PE x).mulVec w₀ = 0 from hx]
        _ = 0 := Matrix.mulVec_zero _
    exact hw₀_ne h0
  have hle : Module.finrank ℚ D ≤ Module.finrank ℚ (Fin r' → ℚ) :=
    LinearMap.finrank_le_finrank_of_injective hφ_inj
  rw [hfinD, Module.finrank_fin_fun, hr'_eq] at hle
  exact hle

/-! ### Part D: Main contradiction from Equation (15) -/

/-- Section 4.3 contradiction: there do NOT exist rational linear maps `P, Q` from `Quat`
satisfying Equation (15) for all `n ≥ 1`. -/
theorem no_trace_splitting {d₁ d₂ : ℕ}
    (P : Quat →ₗ[ℚ] Matrix (Fin d₁) (Fin d₁) ℚ)
    (Q : Quat →ₗ[ℚ] Matrix (Fin d₂) (Fin d₂) ℚ)
    (hsplit : ∀ (xs ys : List Quat), xs ≠ [] → xs.length = ys.length →
      Matrix.trace (xs.map P).prod * Matrix.trace (ys.map Q).prod =
        trd xs.prod * trd ys.reverse.prod) :
    False := by
  classical
  -- Step 1: Upper-triangularize P 1 and Q 1 over ℂ
  obtain ⟨U₁, B₁, hU₁, hB₁, hP1⟩ := exists_upperTriangular_conj (matQtoC (P 1))
  obtain ⟨U₂, B₂, hU₂, hB₂, hQ1⟩ := exists_upperTriangular_conj (matQtoC (Q 1))
  let D₁ : Multiset ℂ := (Finset.univ : Finset (Fin d₁)).val.map (fun i => B₁ i i)
  let D₂ : Multiset ℂ := (Finset.univ : Finset (Fin d₂)).val.map (fun i => B₂ i i)
  let S₁ : Multiset ℂ := D₁.filter (· ≠ 0)
  let S₂ : Multiset ℂ := D₂.filter (· ≠ 0)
  let S₁₂ : Multiset ℂ := (S₁.product S₂).map (fun ab => ab.1 * ab.2)
  have hS₁₂_0 : (0 : ℂ) ∉ S₁₂ := by
    intro h
    rcases Multiset.mem_map.mp h with ⟨⟨a, b⟩, hab, hmul⟩
    rcases Multiset.mem_product.mp hab with ⟨ha, hb⟩
    have ha0 : a ≠ 0 := (Multiset.mem_filter.mp ha).2
    have hb0 : b ≠ 0 := (Multiset.mem_filter.mp hb).2
    exact mul_ne_zero ha0 hb0 hmul
  have htr_S₁ : ∀ k : ℕ, 1 ≤ k → (S₁.map (· ^ k)).sum = algebraMap ℚ ℂ (Matrix.trace ((P 1) ^ k)) := by
    intro k hk
    rw [← matQtoC_trace, matQtoC_pow, trace_pow_of_upperTriangular_conj hU₁ hB₁ hP1 k]
    have hdiag : ∑ i : Fin d₁, (B₁ i i) ^ k = (D₁.map (· ^ k)).sum := by
      dsimp only [D₁]; rw [Multiset.map_map]; rfl
    rw [hdiag]
    have hsplitD : D₁ = S₁ + D₁.filter (· = 0) := by
      simpa [S₁] using (Multiset.filter_add_not (fun x : ℂ => x ≠ 0) D₁).symm
    conv_rhs => rw [hsplitD]
    rw [Multiset.map_add, Multiset.sum_add]
    have hz : ((D₁.filter (· = 0)).map (· ^ k)).sum = 0 := by
      apply Multiset.sum_eq_zero; intro x hx
      rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
      rw [(Multiset.mem_filter.mp hy).2, zero_pow (by omega)]
    rw [hz, add_zero]
  have htr_S₂ : ∀ k : ℕ, 1 ≤ k → (S₂.map (· ^ k)).sum = algebraMap ℚ ℂ (Matrix.trace ((Q 1) ^ k)) := by
    intro k hk
    rw [← matQtoC_trace, matQtoC_pow, trace_pow_of_upperTriangular_conj hU₂ hB₂ hQ1 k]
    have hdiag : ∑ i : Fin d₂, (B₂ i i) ^ k = (D₂.map (· ^ k)).sum := by
      dsimp only [D₂]; rw [Multiset.map_map]; rfl
    rw [hdiag]
    have hsplitD : D₂ = S₂ + D₂.filter (· = 0) := by
      simpa [S₂] using (Multiset.filter_add_not (fun x : ℂ => x ≠ 0) D₂).symm
    conv_rhs => rw [hsplitD]
    rw [Multiset.map_add, Multiset.sum_add]
    have hz : ((D₂.filter (· = 0)).map (· ^ k)).sum = 0 := by
      apply Multiset.sum_eq_zero; intro x hx
      rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
      rw [(Multiset.mem_filter.mp hy).2, zero_pow (by omega)]
    rw [hz, add_zero]
  have hS₁₂_sum : ∀ k : ℕ, 1 ≤ k → (S₁₂.map (· ^ k)).sum = (4 : ℂ) := by
    intro k hk
    have hprod_sum : (S₁₂.map (· ^ k)).sum = (S₁.map (· ^ k)).sum * (S₂.map (· ^ k)).sum := by
      dsimp [S₁₂]
      rw [Multiset.map_map]
      have hcomp : ((fun x : ℂ => x ^ k) ∘ fun ab : ℂ × ℂ => ab.1 * ab.2) =
          (fun ab : ℂ × ℂ => ab.1 ^ k * ab.2 ^ k) := by ext ⟨a, b⟩; simp [mul_pow]
      rw [hcomp]
      induction S₁ using Multiset.induction with
      | empty => simp [Multiset.product]
      | cons a s ih =>
        have hprod_cons : (a ::ₘ s).product S₂ = S₂.map (fun b => (a, b)) + s.product S₂ := by
          simp [Multiset.product]
        rw [hprod_cons, Multiset.map_add, Multiset.sum_add, ih,
            Multiset.map_cons, Multiset.sum_cons, add_mul]
        congr 1
        rw [Multiset.map_map]
        induction S₂ using Multiset.induction with
        | empty => simp
        | cons b t iht =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Function.comp_apply, mul_add]
          exact congr_arg (a ^ k * b ^ k + ·) iht
    rw [hprod_sum, htr_S₁ k hk, htr_S₂ k hk, ← map_mul]
    have h4 := hsplit (List.replicate k 1) (List.replicate k 1)
      (by simp [Nat.ne_of_gt hk]) (by simp)
    simp only [List.map_replicate, List.prod_replicate, List.reverse_replicate, one_pow, trd_one] at h4
    rw [h4]; norm_num
  have hS₁₂_eq : S₁₂ = Multiset.replicate 4 1 :=
    multiset_eq_replicate_one_of_sum_pow_eq S₁₂ hS₁₂_0 4 hS₁₂_sum
  -- Step 2: Deduce S₁ = replicate r₁ α, S₂ = replicate r₂ α⁻¹, r₁ * r₂ = 4, α ∈ ℚ
  let r₁ : ℕ := S₁.card
  let r₂ : ℕ := S₂.card
  have hr₁₂ : r₁ * r₂ = 4 := by
    have h := congr_arg Multiset.card hS₁₂_eq
    dsimp only [S₁₂] at h
    rw [Multiset.card_map, Multiset.card_replicate] at h
    change (S₁ ×ˢ S₂).card = 4 at h
    rw [Multiset.card_product] at h
    exact h
  have hr₁_pos : 1 ≤ r₁ := by nlinarith
  have hr₂_pos : 1 ≤ r₂ := by nlinarith
  obtain ⟨α, hα⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < S₁.card)
  obtain ⟨β, hβ⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < S₂.card)
  have hαβ : α * β = 1 := by
    have hmem : α * β ∈ S₁₂ :=
      Multiset.mem_map.mpr ⟨(α, β), Multiset.mem_product.mpr ⟨hα, hβ⟩, rfl⟩
    rw [hS₁₂_eq] at hmem
    exact Multiset.eq_of_mem_replicate hmem
  have hα_ne : α ≠ 0 := left_ne_zero_of_mul_eq_one hαβ
  have hβ_eq : β = α⁻¹ := eq_inv_of_mul_eq_one_right hαβ
  have hS₁_eq : S₁ = Multiset.replicate r₁ α := by
    apply Multiset.eq_replicate.mpr
    refine ⟨rfl, fun x hx => ?_⟩
    have hmem : x * β ∈ S₁₂ :=
      Multiset.mem_map.mpr ⟨(x, β), Multiset.mem_product.mpr ⟨hx, hβ⟩, rfl⟩
    rw [hS₁₂_eq] at hmem
    have h1 : x * β = 1 := Multiset.eq_of_mem_replicate hmem
    rw [hβ_eq] at h1
    exact eq_of_mul_inv_eq_one h1
  have hS₂_eq : S₂ = Multiset.replicate r₂ α⁻¹ := by
    apply Multiset.eq_replicate.mpr
    refine ⟨rfl, fun y hy => ?_⟩
    have hmem : α * y ∈ S₁₂ :=
      Multiset.mem_map.mpr ⟨(α, y), Multiset.mem_product.mpr ⟨hα, hy⟩, rfl⟩
    rw [hS₁₂_eq] at hmem
    have h1 : α * y = 1 := Multiset.eq_of_mem_replicate hmem
    exact eq_inv_of_mul_eq_one_right h1
  -- α is rational: α = Tr(P 1) / r₁
  let αQ : ℚ := Matrix.trace (P 1) / (r₁ : ℚ)
  have hαQ_cast : (algebraMap ℚ ℂ) αQ = α := by
    have h1 := htr_S₁ 1 le_rfl
    rw [hS₁_eq] at h1
    simp only [pow_one, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul] at h1
    have hr₁_ne : (r₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [αQ]
    rw [map_div₀, map_natCast, ← h1, mul_div_cancel_left₀ _ hr₁_ne]
  have hαQ_ne : αQ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hαQ_cast; exact hα_ne hαQ_cast.symm
  -- Step 3: Normalize P' = αQ⁻¹ • P and Q' = αQ • Q
  let P' : Quat →ₗ[ℚ] Matrix (Fin d₁) (Fin d₁) ℚ := αQ⁻¹ • P
  let Q' : Quat →ₗ[ℚ] Matrix (Fin d₂) (Fin d₂) ℚ := αQ • Q
  have hP'_pow : ∀ k : ℕ, 1 ≤ k → Matrix.trace ((P' 1) ^ k) = (r₁ : ℚ) := by
    intro k hk
    apply (algebraMap ℚ ℂ).injective
    have h1 : ∀ m : ℕ, (P' 1) ^ m = (αQ⁻¹) ^ m • (P 1) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, pow_succ, pow_succ, ihm, Matrix.smul_mul]
        simp [P', smul_smul]
    rw [h1 k, Matrix.trace_smul, smul_eq_mul, map_mul, ← htr_S₁ k hk, hS₁_eq]
    simp only [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, map_pow, map_inv₀,
      hαQ_cast, map_natCast]
    rw [mul_left_comm, ← mul_pow, inv_mul_cancel₀ hα_ne, one_pow, mul_one]
  have hQ'_pow : ∀ k : ℕ, 1 ≤ k → Matrix.trace ((Q' 1) ^ k) = (r₂ : ℚ) := by
    intro k hk
    apply (algebraMap ℚ ℂ).injective
    have h1 : ∀ m : ℕ, (Q' 1) ^ m = αQ ^ m • (Q 1) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, pow_succ, pow_succ, ihm, Matrix.smul_mul]
        simp [Q', smul_smul]
    rw [h1 k, Matrix.trace_smul, smul_eq_mul, map_mul, ← htr_S₂ k hk, hS₂_eq]
    simp only [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, map_pow,
      hαQ_cast, map_natCast]
    rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hα_ne, one_pow, mul_one]
  have hsplit' : ∀ (xs ys : List Quat), xs ≠ [] → xs.length = ys.length →
      Matrix.trace (xs.map P').prod * Matrix.trace (ys.map Q').prod =
        trd xs.prod * trd ys.reverse.prod := by
    intro xs ys hne hlen
    have hmapP : ∀ l : List Quat, (l.map P').prod = (αQ⁻¹) ^ l.length • (l.map P).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', P',
          LinearMap.smul_apply, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [mul_comm]
    have hmapQ : ∀ l : List Quat, (l.map Q').prod = αQ ^ l.length • (l.map Q).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', Q',
          LinearMap.smul_apply, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [mul_comm]
    rw [hmapP xs, hmapQ ys, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hlen]
    have hcancel : (αQ⁻¹) ^ ys.length * αQ ^ ys.length = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hαQ_ne, one_pow]
    calc (αQ⁻¹) ^ ys.length * Matrix.trace (xs.map P).prod * (αQ ^ ys.length * Matrix.trace (ys.map Q).prod)
        = ((αQ⁻¹) ^ ys.length * αQ ^ ys.length) * (Matrix.trace (xs.map P).prod * Matrix.trace (ys.map Q).prod) := by ring
      _ = trd xs.prod * trd ys.reverse.prod := by rw [hcancel, one_mul, hsplit xs ys hne hlen]
  -- Step 4: Apply four_le_of_divRing_trace_rep to P' on Quat -> 4 ≤ r₁
  have h4_le_r1 : 4 ≤ r₁ := by
    apply four_le_of_divRing_trace_rep finrank_quat hr₁_pos P' hP'_pow
    intro xs hne hprod
    have hk : 1 ≤ xs.length := List.length_pos_of_ne_nil hne
    have h := hsplit' xs (List.replicate xs.length 1) hne (by simp)
    simp only [List.map_replicate, List.prod_replicate, List.reverse_replicate, one_pow,
      hprod, trd_one] at h
    rw [hQ'_pow xs.length hk] at h
    have hr₂_ne : (r₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr₁₂_q : (r₁ : ℚ) * (r₂ : ℚ) = 4 := by exact_mod_cast hr₁₂
    have h2 : Matrix.trace (xs.map P').prod * (r₂ : ℚ) = (r₁ : ℚ) * (r₂ : ℚ) := by
      linarith [h, hr₁₂_q]
    exact mul_right_cancel₀ hr₂_ne h2
  -- Step 5: Apply four_le_of_divRing_trace_rep to Q' on Quatᵐᵒᵖ -> 4 ≤ r₂
  let Qop : Quatᵐᵒᵖ →ₗ[ℚ] Matrix (Fin d₂) (Fin d₂) ℚ :=
    { toFun := fun y => Q' (MulOpposite.unop y)
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun q x => by simp [map_smul] }
  have hfin_op : Module.finrank ℚ Quatᵐᵒᵖ = 4 := by
    rw [(MulOpposite.opLinearEquiv ℚ (M := Quat)).symm.finrank_eq, finrank_quat]
  have h4_le_r2 : 4 ≤ r₂ := by
    apply four_le_of_divRing_trace_rep hfin_op hr₂_pos Qop
    · intro k hk; exact hQ'_pow k hk
    · intro ys hne hprod
      let ys' : List Quat := ys.map MulOpposite.unop
      have hne' : ys' ≠ [] := by simp [ys', hne]
      have hk : 1 ≤ ys'.length := List.length_pos_of_ne_nil hne'
      have hrev_prod : ys'.reverse.prod = 1 := by
        have h1 : ∀ l : List Quatᵐᵒᵖ, (l.map MulOpposite.unop).reverse.prod = MulOpposite.unop l.prod := by
          intro l
          induction l with
          | nil => simp
          | cons a tl ih => simp [ih]
        rw [h1 ys, hprod]; rfl
      have h := hsplit' (List.replicate ys'.length 1) ys' (by simp [Nat.ne_of_gt hk]) (by simp)
      simp only [List.map_replicate, List.prod_replicate, one_pow, hrev_prod, trd_one] at h
      rw [hP'_pow ys'.length hk] at h
      have hr₁_ne : (r₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hr₁₂_q : (r₁ : ℚ) * (r₂ : ℚ) = 4 := by exact_mod_cast hr₁₂
      have h2 : (r₁ : ℚ) * Matrix.trace (ys'.map Q').prod = (r₁ : ℚ) * (r₂ : ℚ) := by
        linarith [h, hr₁₂_q]
      have hmap : ys.map Qop = ys'.map Q' := by simp [ys', Qop, List.map_map]
      rw [hmap]
      exact mul_left_cancel₀ hr₁_ne h2
  -- Contradiction: 4 ≤ r₁, 4 ≤ r₂, yet r₁ * r₂ = 4!
  nlinarith

end RevCA

-- ===== RevCA.StripCount =====
namespace RevCA
open Quat

/-! ## Section 4.1 & 4.2: Strip counting, vertical transfer matrices, and obstruction to full-shift conjugacy -/

/-! ### Part 1: Matrix product trace as closed walks -/

/-- Matrix product of a `Fin n`-indexed family of matrices. -/
def matProdFin {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [Semiring R] :
    ∀ {n : ℕ}, (Fin n → Matrix V V R) → Matrix V V R
  | 0, _ => 1
  | _ + 1, Ms => matProdFin (fun i => Ms i.castSucc) * Ms (Fin.last _)

lemma matProdFin_eq_listProd {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [Semiring R] :
    ∀ {n : ℕ} (Ms : Fin n → Matrix V V R), matProdFin Ms = (List.ofFn Ms).prod
  | 0, _ => by simp [matProdFin]
  | n + 1, Ms => by
    rw [matProdFin, matProdFin_eq_listProd, List.ofFn_succ', List.concat_eq_append,
      List.prod_append, List.prod_singleton]

lemma matProdFin_cast {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (Ms : Fin n → Matrix V V ℕ) (u w : V) :
    ((matProdFin Ms u w : ℕ) : ℚ) =
      matProdFin (fun j => (Ms j).map (Nat.cast : ℕ → ℚ)) u w := by
  induction n generalizing u w with
  | zero =>
    simp [matProdFin, Matrix.one_apply]
  | succ n ih =>
    simp only [matProdFin, Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih (fun i => Ms i.castSucc) u k]
    rfl

lemma matProdFin_open_walks {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ {n : ℕ} (hn : 0 < n) (Ms : Fin n → Matrix V V ℕ) (u w : V),
      matProdFin Ms u w =
        ∑ p : Fin (n - 1) → V, ∏ j : Fin n,
          Ms j (if h0 : j.val = 0 then u else p ⟨j.val - 1, by omega⟩)
               (if h1 : j.val + 1 = n then w else p ⟨j.val, by omega⟩) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro _ Ms u w
    cases n with
    | zero =>
      simp [matProdFin, Fin.prod_univ_one]
    | succ k =>
      have hk : 0 < k + 1 := Nat.succ_pos k
      rw [matProdFin, Matrix.mul_apply]
      simp_rw [ih hk (fun i => Ms i.castSucc) u]
      simp_rw [Finset.sum_mul]
      let e : (V × (Fin k → V)) ≃ (Fin (k + 1) → V) :=
        { toFun := fun vp => Fin.snoc vp.2 vp.1
          invFun := fun p => (p (Fin.last k), fun i => p i.castSucc)
          left_inv := fun ⟨v, p⟩ => by
            ext
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc]
          right_inv := fun p => by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [Fin.snoc_last]
            · intro j; simp [Fin.snoc_castSucc] }
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ ?_
      intro ⟨v, p⟩
      conv_rhs => rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hjl : ¬ (j.castSucc.val + 1 = k + 1 + 1) := by
          have := j.isLt; simp only [Fin.val_castSucc]; omega
        simp only [hjl, ↓reduceDIte]
        by_cases hj0 : j.val = 0
        · have hj0' : j.castSucc.val = 0 := hj0
          by_cases hjk : j.val + 1 = k + 1
          · have hjk0 : 0 + 1 = k + 1 := by omega
            simp only [hj0, hj0', hjk0, ↓reduceDIte, e, Equiv.coe_fn_mk]
            have hlast : (⟨0, by omega⟩ : Fin (k + 1)) = Fin.last k := by
              ext; simp [Fin.last]; omega
            rw [hlast, Fin.snoc_last]
          · have hjk0 : ¬ (0 + 1 = k + 1) := by omega
            simp only [hj0, hj0', hjk0, ↓reduceDIte, e, Equiv.coe_fn_mk]
            have hcs : (⟨0, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨0, by omega⟩ := rfl
            rw [hcs, Fin.snoc_castSucc]
        · have hj0' : j.castSucc.val ≠ 0 := hj0
          simp only [hj0, hj0', ↓reduceDIte]
          have hprev : (⟨j.castSucc.val - 1, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨j.val - 1, by omega⟩ := rfl
          simp only [e, Equiv.coe_fn_mk, hprev, Fin.snoc_castSucc]
          by_cases hjk : j.val + 1 = k + 1
          · simp only [hjk, ↓reduceDIte]
            have hlast : (⟨j.castSucc.val, by omega⟩ : Fin (k + 1)) = Fin.last k := by
              ext; simp [Fin.last]; omega
            simp only [hlast, Fin.snoc_last]
          · simp only [hjk, ↓reduceDIte]
            have hcs : (⟨j.castSucc.val, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨j.val, by omega⟩ := rfl
            simp only [hcs, Fin.snoc_castSucc]
      · have hne0 : (Fin.last (k + 1)).val ≠ 0 := by simp [Fin.last]
        have heq : (Fin.last (k + 1)).val + 1 = k + 2 := by simp [Fin.last]
        simp only [hne0, heq, ↓reduceDIte]
        have hlast : (⟨(Fin.last (k + 1)).val - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := by
          ext; simp [Fin.last]
        simp only [e, Equiv.coe_fn_mk, hlast, Fin.snoc_last]

lemma trace_matProdFin_eq_closed_walks {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (hn : 0 < n) (Ms : Fin n → Matrix V V ℕ) :
    Matrix.trace (matProdFin Ms) =
      ∑ v : Fin n → V, ∏ j : Fin n,
        Ms j (v j) (v ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩) := by
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [matProdFin_open_walks hn Ms]
  cases n with
  | zero => omega
  | succ k =>
    let e : (V × (Fin k → V)) ≃ (Fin (k + 1) → V) :=
      { toFun := fun vp => Fin.cons vp.1 vp.2
        invFun := fun v => (v 0, fun i => v i.succ)
        left_inv := fun ⟨u, p⟩ => by
          ext
          · simp [Fin.cons_zero]
          · simp [Fin.cons_succ]
        right_inv := fun v => by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [Fin.cons_zero]
          · intro j; simp [Fin.cons_succ] }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ ?_
    intro ⟨u, p⟩
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    · by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceDIte]
        have : j = 0 := Fin.ext hj0
        simp only [e, Equiv.coe_fn_mk, this, Fin.cons_zero]
      · simp only [hj0, ↓reduceDIte]
        have : j = Fin.succ ⟨j.val - 1, by omega⟩ := by ext; simp; omega
        conv_rhs => rw [this]
        simp only [e, Equiv.coe_fn_mk, Fin.cons_succ]
    · by_cases hjl : j.val + 1 = k + 1
      · have hmod : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ hn⟩ : Fin (k + 1)) = 0 := by
          ext; simp [hjl]
        rw [hmod]
        simp only [hjl, ↓reduceDIte, e, Equiv.coe_fn_mk, Fin.cons_zero]
      · simp only [hjl, ↓reduceDIte]
        have hlt : j.val + 1 < k + 1 := by omega
        have hmod : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ hn⟩ : Fin (k + 1)) =
            Fin.succ ⟨j.val, by omega⟩ := by
          ext; simp [Nat.mod_eq_of_lt hlt]
        rw [hmod]; simp only [e, Equiv.coe_fn_mk, Fin.cons_succ]

/-! ### Part 2: General periodic vertical-strip transfer matrix theorem -/

/-- Canonical reduction `ℤ → Fin n` modulo `n > 0`. -/
def modFin (n : ℕ) (hn : 0 < n) (z : ℤ) : Fin n :=
  ⟨(z % (n : ℤ)).toNat, by
    have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
    have h1 := Int.emod_nonneg z (ne_of_gt hn0)
    have h2 := Int.emod_lt_of_pos z hn0
    omega⟩

lemma modFin_nat (n : ℕ) (hn : 0 < n) (k : ℕ) :
    modFin n hn (k : ℤ) = ⟨k % n, Nat.mod_lt k hn⟩ := by
  ext
  simp only [modFin]
  have h : ((k : ℤ) % (n : ℤ)) = ((k % n : ℕ) : ℤ) := by exact_mod_cast rfl
  rw [h, Int.toNat_natCast]

lemma modFin_add_mul (n : ℕ) (hn : 0 < n) (z q : ℤ) :
    modFin n hn (z + (n : ℤ) * q) = modFin n hn z := by
  ext; simp [modFin, Int.add_mul_emod_self_left]

lemma modFin_add_modFin (n : ℕ) (hn : 0 < n) (a b : ℤ) :
    modFin n hn (((modFin n hn a).val : ℤ) + b) = modFin n hn (a + b) := by
  ext
  simp only [modFin]
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 := Int.emod_nonneg a (ne_of_gt hn0)
  rw [Int.toNat_of_nonneg h1]
  have h2 : (a % (n : ℤ) + b) % (n : ℤ) = (a + b) % (n : ℤ) := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  rw [h2]

open Classical in
/-- Transfer matrix for a vertical strip of radius `r` (window length `2r + 1`). -/
noncomputable def stripTransferMat {Row Λ : Type*} [Fintype Row] (r : ℕ)
    (Good : (Fin (2 * r + 1) → Row) → Λ → Prop) (α : Λ) :
    Matrix (Fin (2 * r) → Row) (Fin (2 * r) → Row) ℕ :=
  fun u v => Fintype.card
    { w : Fin (2 * r + 1) → Row //
        (∀ i : Fin (2 * r), w i.castSucc = u i) ∧
        (∀ i : Fin (2 * r), w i.succ = v i) ∧
        Good w α }

open Classical in
/-- Exact trace identity for a periodic vertical strip of ANY period `n ≥ 1` (even `n < 2r`). -/
theorem trace_stripTransferMat_eq_card {Row Λ : Type*} [Fintype Row] (r : ℕ)
    (Good : (Fin (2 * r + 1) → Row) → Λ → Prop)
    {n : ℕ} (hn : 0 < n) (α : Fin n → Λ) :
    Matrix.trace (matProdFin (fun j : Fin n => stripTransferMat r Good (α j))) =
      Fintype.card
        { σ : Fin n → Row // ∀ j : Fin n,
            Good (fun k : Fin (2 * r + 1) => σ (modFin n hn ((j.val : ℤ) + (k.val : ℤ) - (r : ℤ)))) (α j) } := by
  -- Step A: Shift σ by r to replace centered window (j + k - r) with unshifted window (j + k)
  let eShift :
      { σ : Fin n → Row // ∀ j : Fin n,
          Good (fun k : Fin (2 * r + 1) => σ (modFin n hn ((j.val : ℤ) + (k.val : ℤ) - (r : ℤ)))) (α j) } ≃
      { σ : Fin n → Row // ∀ j : Fin n,
          Good (fun k : Fin (2 * r + 1) => σ ⟨(j.val + k.val) % n, Nat.mod_lt _ hn⟩) (α j) } :=
    { toFun := fun ⟨σ, hσ⟩ =>
        ⟨fun i => σ (modFin n hn ((i.val : ℤ) - (r : ℤ))), fun j => by
          have hj := hσ j
          convert hj using 1
          ext k
          dsimp only
          congr 1
          have hmod : (((j.val + k.val) % n : ℕ) : ℤ) =
              ((modFin n hn ((j.val + k.val : ℕ) : ℤ)).val : ℤ) := by
            rw [modFin_nat]
          rw [hmod, sub_eq_add_neg, modFin_add_modFin, ← sub_eq_add_neg]
          push_cast; rfl⟩
      invFun := fun ⟨τ, hτ⟩ =>
        ⟨fun i => τ (modFin n hn ((i.val : ℤ) + (r : ℤ))), fun j => by
          have hj := hτ j
          convert hj using 1
          ext k
          dsimp only
          congr 1
          rw [modFin_add_modFin, show ((j.val : ℤ) + (k.val : ℤ) - (r : ℤ) + (r : ℤ)) = ((j.val + k.val : ℕ) : ℤ) by push_cast; ring]
          exact modFin_nat n hn (j.val + k.val)⟩
      left_inv := fun ⟨σ, _⟩ => by
        ext i; dsimp only
        rw [sub_eq_add_neg, modFin_add_modFin, ← sub_eq_add_neg,
            show ((i.val : ℤ) + (r : ℤ) - (r : ℤ)) = (i.val : ℤ) by ring,
            modFin_nat n hn i.val]
        congr 1; ext; exact Nat.mod_eq_of_lt i.isLt
      right_inv := fun ⟨τ, _⟩ => by
        ext i; dsimp only
        rw [modFin_add_modFin, show ((i.val : ℤ) - (r : ℤ) + (r : ℤ)) = (i.val : ℤ) by ring,
            modFin_nat n hn i.val]
        congr 1; ext; exact Nat.mod_eq_of_lt i.isLt }
  rw [Fintype.card_congr eShift]
  -- Step B: Express trace as closed-walk sigma type and biject with unshifted periodic σ
  rw [trace_matProdFin_eq_closed_walks hn]
  let WalkType :=
    Σ u : Fin n → (Fin (2 * r) → Row),
      ∀ j : Fin n,
        { w : Fin (2 * r + 1) → Row //
            (∀ i : Fin (2 * r), w i.castSucc = u j i) ∧
            (∀ i : Fin (2 * r), w i.succ = u ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ i) ∧
            Good w (α j) }
  have hcardW : (∑ v : Fin n → (Fin (2 * r) → Row), ∏ j : Fin n,
      stripTransferMat r Good (α j) (v j) (v ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩)) =
      Fintype.card WalkType := by
    simp only [WalkType, Fintype.card_sigma, Fintype.card_pi, stripTransferMat]
  rw [hcardW]
  let eWalk : WalkType ≃
      { σ : Fin n → Row // ∀ j : Fin n,
          Good (fun k : Fin (2 * r + 1) => σ ⟨(j.val + k.val) % n, Nat.mod_lt _ hn⟩) (α j) } :=
    { toFun := fun ⟨u, ws⟩ =>
        have hstep : ∀ (m : ℕ) (hm : m < 2 * r + 1) (j : Fin n),
            (ws j).1 ⟨m, hm⟩ = (ws ⟨(j.val + m) % n, Nat.mod_lt _ hn⟩).1 0 := by
          intro m
          induction m with
          | zero =>
            intro _ j
            have h0 : (⟨(j.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := by
              ext; simp [Nat.mod_eq_of_lt j.isLt]
            rw [h0]; rfl
          | succ m ihm =>
            intro hm j
            have hm' : m < 2 * r := by omega
            have h1 : (ws j).1 ⟨m + 1, hm⟩ = (ws j).1 (Fin.succ ⟨m, hm'⟩) := rfl
            rw [h1, (ws j).2.2.1 ⟨m, hm'⟩, ← (ws ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩).2.1 ⟨m, hm'⟩]
            have hjEq : (⟨((j.val + 1) % n + m) % n, Nat.mod_lt _ hn⟩ : Fin n) =
                ⟨(j.val + (m + 1)) % n, Nat.mod_lt _ hn⟩ := by
              ext; dsimp only; rw [Nat.mod_add_mod]; congr 1; omega
            rw [← hjEq]
            exact ihm (by omega) ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩
        ⟨fun j => (ws j).1 0, fun j => by
          have hEq : (fun k : Fin (2 * r + 1) => (ws ⟨(j.val + k.val) % n, Nat.mod_lt _ hn⟩).1 0) = (ws j).1 := by
            ext k; exact (hstep k.val k.isLt j).symm
          rw [hEq]
          exact (ws j).2.2.2⟩
      invFun := fun ⟨σ, hσ⟩ =>
        ⟨fun j i => σ ⟨(j.val + i.val) % n, Nat.mod_lt _ hn⟩,
         fun j =>
          ⟨fun k => σ ⟨(j.val + k.val) % n, Nat.mod_lt _ hn⟩,
           fun i => rfl,
           fun i => by
             simp only [Fin.val_succ]
             congr 1; ext
             dsimp only
             rw [Nat.mod_add_mod]
             congr 1; omega,
           hσ j⟩⟩
      left_inv := fun ⟨u, ws⟩ => by
        have hstep : ∀ (m : ℕ) (hm : m < 2 * r + 1) (j : Fin n),
            (ws j).1 ⟨m, hm⟩ = (ws ⟨(j.val + m) % n, Nat.mod_lt _ hn⟩).1 0 := by
          intro m
          induction m with
          | zero =>
            intro _ j
            have h0 : (⟨(j.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := by
              ext; simp [Nat.mod_eq_of_lt j.isLt]
            rw [h0]; rfl
          | succ m ihm =>
            intro hm j
            have hm' : m < 2 * r := by omega
            have h1 : (ws j).1 ⟨m + 1, hm⟩ = (ws j).1 (Fin.succ ⟨m, hm'⟩) := rfl
            rw [h1, (ws j).2.2.1 ⟨m, hm'⟩, ← (ws ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩).2.1 ⟨m, hm'⟩]
            have hjEq : (⟨((j.val + 1) % n + m) % n, Nat.mod_lt _ hn⟩ : Fin n) =
                ⟨(j.val + (m + 1)) % n, Nat.mod_lt _ hn⟩ := by
              ext; dsimp only; rw [Nat.mod_add_mod]; congr 1; omega
            rw [← hjEq]
            exact ihm (by omega) ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩
        have hu_eq : (fun j (i : Fin (2 * r)) => (ws ⟨(j.val + i.val) % n, Nat.mod_lt _ hn⟩).1 0) = u := by
          funext j i
          rw [← hstep i.val (by omega) j]
          exact (ws j).2.1 i
        have hheq : ∀ {f₁ f₂ : Fin n → (Fin (2 * r) → Row)} (hf : f₁ = f₂)
            (g₁ : ∀ j : Fin n, { w : Fin (2 * r + 1) → Row //
              (∀ i : Fin (2 * r), w i.castSucc = f₁ j i) ∧
              (∀ i : Fin (2 * r), w i.succ = f₁ ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ i) ∧
              Good w (α j) })
            (g₂ : ∀ j : Fin n, { w : Fin (2 * r + 1) → Row //
              (∀ i : Fin (2 * r), w i.castSucc = f₂ j i) ∧
              (∀ i : Fin (2 * r), w i.succ = f₂ ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ i) ∧
              Good w (α j) }),
            (∀ j, (g₁ j).1 = (g₂ j).1) → HEq g₁ g₂ := by
          intro f₁ f₂ hf g₁ g₂ h; subst hf; exact heq_of_eq (funext fun j => Subtype.ext (h j))
        refine Sigma.ext hu_eq (hheq hu_eq _ _ fun j => ?_)
        funext k
        exact (hstep k.val k.isLt j).symm
      right_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext
        funext j
        dsimp only
        have h0 : (⟨(j.val + (0 : Fin (2 * r + 1)).val) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := by
          ext; simp [Nat.mod_eq_of_lt j.isLt]
        exact congr_arg σ h0 }
  exact Fintype.card_congr eWalk

/-! ### Part 3: Fine-grid strip counting `Z_l` and Equations (12)–(13) -/

/-- Number of vertical `l`-periodic paths between two adjacent columns with label words `u, v`. -/
noncomputable def ZCount (l : ℕ) (u v : Fin l → Fin 4) : ℕ :=
  Matrix.trace (matProdFin (fun j : Fin l => MMat (u j) (v j)))

/-- Equation (12): `Z_l(u, v) = L^{2l} τ(a_{u_0} ⋯ a_{u_{l-1}}) τ(b_{v_{l-1}} ⋯ b_{v_0})`. -/
lemma ZCount_cast {l : ℕ} (hl : 0 < l) (u v : Fin l → Fin 4) :
    (ZCount l u v : ℚ) =
      (LVal : ℚ) ^ (2 * l) *
      trd (List.ofFn (fun j : Fin l => aElem (u j))).prod *
      trd (List.ofFn (fun j : Fin l => bElem (v j))).reverse.prod := by
  have hprod : ∀ {k : ℕ} (hk : 0 < k) (u' v' : Fin k → Fin 4),
      matProdFin (fun j : Fin k => (MMat (u' j) (v' j)).map (Nat.cast : ℕ → ℚ)) =
        (LVal : ℚ) ^ (2 * k) •
          opMat etaVal (List.ofFn (fun j => aElem (u' j))).prod
                       (List.ofFn (fun j => bElem (v' j))).reverse.prod := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ u' v'
      cases k with
      | zero =>
        ext r c
        simp only [matProdFin, Matrix.one_mul, Matrix.map_apply, MMat_cast, KMat,
          Matrix.smul_apply, smul_eq_mul, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
          List.prod_nil, List.reverse_cons, List.reverse_nil, List.nil_append, mul_one]
        rfl
      | succ m =>
        rw [matProdFin, ih (Nat.succ_pos m) (fun i => u' i.castSucc) (fun i => v' i.castSucc)]
        have hlast : (MMat (u' (Fin.last (m + 1))) (v' (Fin.last (m + 1)))).map (Nat.cast : ℕ → ℚ) =
            (LVal : ℚ) ^ 2 • opMat etaVal (aElem (u' (Fin.last (m + 1)))) (bElem (v' (Fin.last (m + 1)))) := by
          ext r c; simp [MMat_cast, KMat]
        rw [hlast, Matrix.smul_mul, Matrix.mul_smul, smul_smul, opMat_mul etaVal_ne_zero]
        have hpow : (LVal : ℚ) ^ (2 * (m + 1)) * (LVal : ℚ) ^ 2 = (LVal : ℚ) ^ (2 * (m + 2)) := by
          ring
        rw [hpow]
        congr 2
        · conv_rhs => rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
        · conv_rhs => rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
              List.prod_append, List.prod_singleton]
  unfold ZCount
  simp only [Matrix.trace, Matrix.diag, Nat.cast_sum]
  simp_rw [matProdFin_cast]
  change Matrix.trace (matProdFin (fun j : Fin l => (MMat (u j) (v j)).map (Nat.cast : ℕ → ℚ))) = _
  rw [hprod hl u v, Matrix.trace_smul, smul_eq_mul, trace_opMat etaVal_ne_zero]
  ring

lemma ZCount_rank_one {l : ℕ} (hl : 0 < l) (s w t : Fin l → Fin 4) :
    ZCount l s w * ZCount l w t = ZCount l s t * ZCount l w w := by
  suffices h : ((ZCount l s w * ZCount l w t : ℕ) : ℚ) = ((ZCount l s t * ZCount l w w : ℕ) : ℚ) by
    exact_mod_cast h
  simp only [Nat.cast_mul, ZCount_cast hl]
  ring

lemma sum_ZCount_diag {l : ℕ} (hl : 0 < l) :
    ∑ w : Fin l → Fin 4, ZCount l w w = lambdaVal ^ l := by
  rw [← trace_HMat_pow l hl]
  have hHpow : ∀ k : ℕ, HMat ^ k = matProdFin (fun _ : Fin k => HMat) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, matProdFin, ih]
  rw [hHpow l, trace_matProdFin_eq_closed_walks hl]
  unfold ZCount
  simp_rw [trace_matProdFin_eq_closed_walks hl]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hprod : ∏ j : Fin l, HMat (p j) (p ⟨(j.val + 1) % l, Nat.mod_lt _ hl⟩) =
      ∏ j : Fin l, ∑ s : Fin 4, MMat s s (p j) (p ⟨(j.val + 1) % l, Nat.mod_lt _ hl⟩) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [HMat, Matrix.sum_apply]
  rw [hprod, Fintype.prod_sum]

lemma sum_ZCount_chain {l : ℕ} (hl : 0 < l) :
    ∀ {m : ℕ} (hm : 0 < m) (s t : Fin l → Fin 4),
      ∑ mid : Fin (m - 1) → (Fin l → Fin 4),
        ∏ c : Fin m,
          ZCount l (if h0 : c.val = 0 then s else mid ⟨c.val - 1, by omega⟩)
                   (if h1 : c.val + 1 = m then t else mid ⟨c.val, by omega⟩) =
      lambdaVal ^ (l * (m - 1)) * ZCount l s t := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ s t
    cases m with
    | zero =>
      simp [Fin.prod_univ_one]
    | succ k =>
      have hk : 0 < k + 1 := Nat.succ_pos k
      let e : ((Fin l → Fin 4) × (Fin k → (Fin l → Fin 4))) ≃ (Fin (k + 1) → (Fin l → Fin 4)) :=
        { toFun := fun wp => Fin.snoc wp.2 wp.1
          invFun := fun mid => (mid (Fin.last k), fun i => mid i.castSucc)
          left_inv := fun ⟨w, p⟩ => by
            ext
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc]
          right_inv := fun mid => by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [Fin.snoc_last]
            · intro j; simp [Fin.snoc_castSucc] }
      have hrew : (∑ mid : Fin (k + 1) → (Fin l → Fin 4),
            ∏ c : Fin (k + 2),
              ZCount l (if h0 : c.val = 0 then s else mid ⟨c.val - 1, by omega⟩)
                       (if h1 : c.val + 1 = k + 2 then t else mid ⟨c.val, by omega⟩)) =
          ∑ wp : (Fin l → Fin 4) × (Fin k → (Fin l → Fin 4)),
            ∏ c : Fin (k + 2),
              ZCount l (if h0 : c.val = 0 then s else e wp ⟨c.val - 1, by omega⟩)
                       (if h1 : c.val + 1 = k + 2 then t else e wp ⟨c.val, by omega⟩) :=
        (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      change (∑ mid : Fin (k + 1) → (Fin l → Fin 4), _) = lambdaVal ^ (l * (k + 1)) * ZCount l s t
      rw [hrew, Fintype.sum_prod_type]
      have hinner : ∀ w : Fin l → Fin 4,
          (∑ p : Fin k → (Fin l → Fin 4),
            ∏ c : Fin (k + 2),
              ZCount l (if h0 : c.val = 0 then s else e (w, p) ⟨c.val - 1, by omega⟩)
                       (if h1 : c.val + 1 = k + 2 then t else e (w, p) ⟨c.val, by omega⟩)) =
          (lambdaVal ^ (l * k) * ZCount l s w) * ZCount l w t := by
        intro w
        have hsplit : ∀ p : Fin k → (Fin l → Fin 4),
            (∏ c : Fin (k + 2),
              ZCount l (if h0 : c.val = 0 then s else e (w, p) ⟨c.val - 1, by omega⟩)
                       (if h1 : c.val + 1 = k + 2 then t else e (w, p) ⟨c.val, by omega⟩)) =
            (∏ c : Fin (k + 1),
              ZCount l (if h0 : c.val = 0 then s else p ⟨c.val - 1, by omega⟩)
                       (if h1 : c.val + 1 = k + 1 then w else p ⟨c.val, by omega⟩)) * ZCount l w t := by
          intro p
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun c _ => ?_
            have hcl : ¬ (c.castSucc.val + 1 = k + 2) := by
              have := c.isLt; simp only [Fin.val_castSucc]; omega
            rw [dif_neg hcl]
            congr 1
            · by_cases hc0 : c.val = 0
              · have hc0' : c.castSucc.val = 0 := hc0
                simp only [hc0, hc0', ↓reduceDIte]
              · have hc0' : c.castSucc.val ≠ 0 := hc0
                simp only [hc0, hc0', ↓reduceDIte]
                have hcs : (⟨c.castSucc.val - 1, by omega⟩ : Fin (k + 1)) =
                    Fin.castSucc ⟨c.val - 1, by omega⟩ := rfl
                simp only [e, Equiv.coe_fn_mk, hcs, Fin.snoc_castSucc]
            · by_cases hck : c.val + 1 = k + 1
              · simp only [hck, ↓reduceDIte]
                have hlast : (⟨c.castSucc.val, by omega⟩ : Fin (k + 1)) = Fin.last k := by
                  ext; simp [Fin.last]; omega
                simp only [e, Equiv.coe_fn_mk, hlast, Fin.snoc_last]
              · simp only [hck, ↓reduceDIte]
                have hcs : (⟨c.castSucc.val, by omega⟩ : Fin (k + 1)) =
                    Fin.castSucc ⟨c.val, by omega⟩ := rfl
                simp only [e, Equiv.coe_fn_mk, hcs, Fin.snoc_castSucc]
          · have hne0 : (Fin.last (k + 1)).val ≠ 0 := by simp [Fin.last]
            have heq : (Fin.last (k + 1)).val + 1 = k + 2 := by simp [Fin.last]
            simp only [hne0, heq, ↓reduceDIte]
            have hlast : (⟨(Fin.last (k + 1)).val - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := by
              ext; simp [Fin.last]
            simp only [e, Equiv.coe_fn_mk, hlast, Fin.snoc_last]
        simp_rw [hsplit, ← Finset.sum_mul]
        have hih : (∑ p : Fin k → (Fin l → Fin 4),
            ∏ c : Fin (k + 1),
              ZCount l (if h0 : c.val = 0 then s else p ⟨c.val - 1, by omega⟩)
                       (if h1 : c.val + 1 = k + 1 then w else p ⟨c.val, by omega⟩)) =
            lambdaVal ^ (l * k) * ZCount l s w := ih hk s w
        rw [hih]
      simp_rw [hinner]
      calc ∑ w : Fin l → Fin 4, lambdaVal ^ (l * k) * ZCount l s w * ZCount l w t
          = ∑ w : Fin l → Fin 4, lambdaVal ^ (l * k) * ZCount l s t * ZCount l w w := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [mul_assoc, ZCount_rank_one hl s w t, ← mul_assoc]
        _ = lambdaVal ^ (l * k) * ZCount l s t * ∑ w : Fin l → Fin 4, ZCount l w w :=
              (Finset.mul_sum _ _ _).symm
        _ = lambdaVal ^ (l * k) * ZCount l s t * lambdaVal ^ l := by rw [sum_ZCount_diag hl]
        _ = lambdaVal ^ (l * (k + 1)) * ZCount l s t := by
              rw [mul_add, mul_one, pow_add]; ring

/-! ### Part 4: Fixed-exterior strip configurations and proof of `no_conj_fullShift` -/

/-- Flatten a coarse label sequence `α : Fin n → (Fin b → Fin 4)` to a fine word `Fin (b * n) → Fin 4`. -/
def flatWord {b n : ℕ} (hb : 0 < b) (α : Fin n → (Fin b → Fin 4)) (j : Fin (b * n)) : Fin 4 :=
  α ⟨j.val / b, by
      have := j.isLt
      exact Nat.div_lt_of_lt_mul (by linarith [mul_comm b n])⟩
    ⟨j.val % b, Nat.mod_lt _ hb⟩

lemma flatWord_block {b n : ℕ} (hb : 0 < b) (hn : 0 < n) (α : Fin n → (Fin b → Fin 4))
    (Y : ℤ) (k : Fin b) :
    flatWord hb α (modFin (b * n) (Nat.mul_pos hb hn) ((b : ℤ) * Y + (k : ℤ))) =
      α (modFin n hn Y) k := by
  have hbn : (0 : ℤ) < (b * n : ℕ) := by exact_mod_cast Nat.mul_pos hb hn
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
  let q : ℤ := Y / (n : ℤ)
  let r : ℤ := Y % (n : ℤ)
  have hY : Y = (n : ℤ) * q + r := (Int.mul_ediv_add_emod Y n).symm
  have hr0 : 0 ≤ r := Int.emod_nonneg Y (ne_of_gt hn0)
  have hr1 : r < n := Int.emod_lt_of_pos Y hn0
  have hrew : (b : ℤ) * Y + (k : ℤ) = ((b * n : ℕ) : ℤ) * q + ((b : ℤ) * r + (k : ℤ)) := by
    rw [hY]; push_cast; ring
  have hlo : 0 ≤ (b : ℤ) * r + (k : ℤ) := by nlinarith [k.isLt]
  have hhi : (b : ℤ) * r + (k : ℤ) < ((b * n : ℕ) : ℤ) := by
    have hk1 : (k : ℤ) < b := by exact_mod_cast k.isLt
    push_cast; nlinarith
  have hmod : ((b : ℤ) * Y + (k : ℤ)) % ((b * n : ℕ) : ℤ) = (b : ℤ) * r + (k : ℤ) := by
    rw [hrew, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hlo hhi]
  have hval : (modFin (b * n) (Nat.mul_pos hb hn) ((b : ℤ) * Y + (k : ℤ))).val = b * r.toNat + k.val := by
    simp only [modFin, hmod]
    have hrn : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    have hnat : (b : ℤ) * r + (k : ℤ) = ((b * r.toNat + k.val : ℕ) : ℤ) := by
      conv_lhs => rw [← hrn]
      push_cast; ring
    rw [hnat, Int.toNat_natCast]
  unfold flatWord
  congr 1
  · ext
    dsimp only
    rw [hval, Nat.mul_add_div hb, Nat.div_eq_of_lt k.isLt, add_zero]
    rfl
  · ext
    dsimp only
    rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]

/-- The list product of `aElem` over `flatWord α` equals the product of block words. -/
lemma listProd_aElem_flatWord {b n : ℕ} (hb : 0 < b) (α : Fin n → (Fin b → Fin 4)) :
    (List.ofFn (fun j : Fin (b * n) => aElem (flatWord hb α j))).prod =
      (List.ofFn (fun i : Fin n => (List.ofFn (fun k : Fin b => aElem (α i k))).prod)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (List.ofFn (fun j : Fin (b * (n + 1)) => aElem (flatWord hb α j))) =
        List.ofFn (fun j : Fin (b * n) => aElem (flatWord hb (fun i => α i.castSucc) j)) ++
        List.ofFn (fun k : Fin b => aElem (α (Fin.last n) k)) := by
      apply List.ext_getElem
      · simp [mul_add, mul_one]
      · intro idx h1 h2
        simp only [List.length_ofFn] at h1
        by_cases hlt : idx < b * n
        · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
          congr 1
        · rw [List.getElem_ofFn, List.getElem_append_right (by simp; omega), List.getElem_ofFn]
          simp only [List.length_ofFn]
          congr 1
          unfold flatWord
          have hbn_succ : b * (n + 1) = b * n + b := by ring
          have hsub : idx = b * n + (idx - b * n) := by omega
          have hrem : idx - b * n < b := by omega
          have hdiv : idx / b = n := by
            conv_lhs => rw [hsub]
            rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hrem, add_zero]
          have hmod : idx % b = idx - b * n := by
            conv_lhs => rw [hsub]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
          congr 1
          · ext; exact hdiv
          · ext; exact hmod
    rw [hsplit, List.prod_append, ih, List.ofFn_succ', List.concat_eq_append,
        List.prod_append, List.prod_singleton]

lemma listProd_bElem_flatWord_rev {b n : ℕ} (hb : 0 < b) (β : Fin n → (Fin b → Fin 4)) :
    (List.ofFn (fun j : Fin (b * n) => bElem (flatWord hb β j))).reverse.prod =
      (List.ofFn (fun i : Fin n => (List.ofFn (fun k : Fin b => bElem (β i k))).reverse.prod)).reverse.prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (List.ofFn (fun j : Fin (b * (n + 1)) => bElem (flatWord hb β j))) =
        List.ofFn (fun j : Fin (b * n) => bElem (flatWord hb (fun i => β i.castSucc) j)) ++
        List.ofFn (fun k : Fin b => bElem (β (Fin.last n) k)) := by
      apply List.ext_getElem
      · simp [mul_add, mul_one]
      · intro idx h1 h2
        simp only [List.length_ofFn] at h1
        by_cases hlt : idx < b * n
        · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
          congr 1
        · rw [List.getElem_ofFn, List.getElem_append_right (by simp; omega), List.getElem_ofFn]
          simp only [List.length_ofFn]
          congr 1; unfold flatWord
          have hbn_succ : b * (n + 1) = b * n + b := by ring
          have hsub : idx = b * n + (idx - b * n) := by omega
          have hrem : idx - b * n < b := by omega
          have hdiv : idx / b = n := by
            conv_lhs => rw [hsub]
            rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hrem, add_zero]
          have hmod : idx % b = idx - b * n := by
            conv_lhs => rw [hsub]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
          congr 1
          · ext; exact hdiv
          · ext; exact hmod
    rw [hsplit, List.reverse_append, List.prod_append, ih,
        List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.prod_append, List.prod_singleton]


private lemma periodic_int_mul {α : Type*} (f : ℤ → α) (p : ℕ)
    (hstep : ∀ y : ℤ, f (y + (p : ℤ)) = f y) (y d : ℤ) :
    f (y + (p : ℤ) * d) = f y := by
  induction d using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h2 : y + (p : ℤ) * ((k : ℤ) + 1) = (y + (p : ℤ) * (k : ℤ)) + (p : ℤ) := by ring
    rw [h2, hstep, ih]
  | pred k ih =>
    have h2 : y + (p : ℤ) * (-(k : ℤ) - 1) + (p : ℤ) = y + (p : ℤ) * (-(k : ℤ)) := by ring
    rw [← hstep, h2, ih]

private lemma periodic_int_modFin {α : Type*} (f : ℤ → α) (p : ℕ) (hp : 0 < p)
    (hstep : ∀ y : ℤ, f (y + (p : ℤ)) = f y) (y : ℤ) :
    f ((modFin p hp y).val : ℤ) = f y := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  have hmod : ((modFin p hp y).val : ℤ) = y % (p : ℤ) := by
    simp [modFin, Int.toNat_of_nonneg (Int.emod_nonneg y (ne_of_gt hp0))]
  have hq : y = ((modFin p hp y).val : ℤ) + (p : ℤ) * (y / (p : ℤ)) := by
    rw [hmod]; linarith [Int.mul_ediv_add_emod y p]
  conv_rhs => rw [hq]
  exact (periodic_int_mul f p hstep _ _).symm

private lemma block2_symm_apply {A : Type*} (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (C : Config2 (Fin a × Fin b → A)) (q : ℤ × ℤ) :
    (block2 a b ha hb).symm C q =
      C (q.1 / (a : ℤ), q.2 / (b : ℤ))
        (⟨(q.1 % (a : ℤ)).toNat, by
            have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
            have h1 := Int.emod_nonneg q.1 (ne_of_gt ha0)
            have h2 := Int.emod_lt_of_pos q.1 ha0
            omega⟩,
         ⟨(q.2 % (b : ℤ)).toNat, by
            have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
            have h1 := Int.emod_nonneg q.2 (ne_of_gt hb0)
            have h2 := Int.emod_lt_of_pos q.2 hb0
            omega⟩) := rfl

private def StripType {a b Nstar n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    {C : Type*} (c₀ : C) (α β : Fin n → (Fin b → Fin 4)) : Type _ :=
  { z : Config2 ((Fin a × Fin b → SymX) × C) //
      z ∈ ProdShift2 (BlockShift2 a b ha hb ShiftX) (FullShift2 C) ∧
      shift2 (0, (n : ℤ)) z = z ∧
      (∀ I < 0, ∀ J, (z (I, J)).2 = c₀) ∧
      (∀ I ≥ (Nstar : ℤ), ∀ J, (z (I, J)).2 = c₀) ∧
      (∀ i < 0, ∀ j, (block2 a b ha hb).symm (fun p => (z p).1) (i, j) = defaultSymX) ∧
      (∀ i > ((a * Nstar : ℕ) : ℤ), ∀ j,
        (block2 a b ha hb).symm (fun p => (z p).1) (i, j) = defaultSymX) ∧
      (∀ j, (block2 a b ha hb).symm (fun p => (z p).1) (((a * Nstar : ℕ) : ℤ), j) =
        (flatWord hb β (modFin (b * n) (Nat.mul_pos hb hn) j), 0, ⟨0, MMax_pos⟩)) ∧
      (∀ j, ((block2 a b ha hb).symm (fun p => (z p).1) (0, j)).1 =
        flatWord hb α (modFin (b * n) (Nat.mul_pos hb hn) j)) }

private abbrev FineDataTy {m l : ℕ} (hl : 0 < l) (Nstar n : ℕ) (C : Type*)
    (sW tW : Fin l → Fin 4) : Type _ :=
  (Fin Nstar × Fin n → C) ×
  (Σ mid : Fin (m - 1) → (Fin l → Fin 4),
    ∀ c : Fin m,
      Σ p : Fin l → Fin 4,
        ∀ j : Fin l,
          Fin (MMat (if h0 : c.val = 0 then sW j else mid ⟨c.val - 1, by omega⟩ j)
                    (if h1 : c.val + 1 = m then tW j else mid ⟨c.val, by omega⟩ j)
                    (p j) (p ⟨(j.val + 1) % l, Nat.mod_lt _ hl⟩)))

private noncomputable def fineToX {m l : ℕ} (hl : 0 < l) {sW tW : Fin l → Fin 4}
    (mid : Fin (m - 1) → (Fin l → Fin 4))
    (colData : ∀ c : Fin m, Σ p : Fin l → Fin 4, ∀ j : Fin l,
      Fin (MMat (if h0 : c.val = 0 then sW j else mid ⟨c.val - 1, by omega⟩ j)
                (if h1 : c.val + 1 = m then tW j else mid ⟨c.val, by omega⟩ j)
                (p j) (p ⟨(j.val + 1) % l, Nat.mod_lt _ hl⟩))) : Config2 SymX :=
  fun ⟨i, j⟩ =>
    let jf := modFin l hl j
    if h0 : 0 ≤ i ∧ i < (m : ℤ) then
      let cf : Fin m := ⟨i.toNat, by omega⟩
      let lbl : Fin 4 := if hc0 : cf.val = 0 then sW jf else mid ⟨cf.val - 1, by omega⟩ jf
      (lbl, (colData cf).1 jf, Fin.castLE (MMat_le_MMax _ _ _ _) ((colData cf).2 jf))
    else if i = (m : ℤ) then
      (tW jf, 0, ⟨0, MMax_pos⟩)
    else
      defaultSymX

private lemma fineToX_of_mem {m l : ℕ} (hl : 0 < l) {sW tW : Fin l → Fin 4}
    (mid : Fin (m - 1) → (Fin l → Fin 4)) (colData) {i j : ℤ} (h0 : 0 ≤ i ∧ i < (m : ℤ)) :
    fineToX hl (sW := sW) (tW := tW) mid colData (i, j) =
      let cf : Fin m := ⟨i.toNat, by omega⟩
      let jf := modFin l hl j
      (if hc0 : cf.val = 0 then sW jf else mid ⟨cf.val - 1, by omega⟩ jf,
       (colData cf).1 jf, Fin.castLE (MMat_le_MMax _ _ _ _) ((colData cf).2 jf)) := by
  unfold fineToX; simp only [h0, and_self, ↓reduceDIte]

private lemma fineToX_of_eq_m {m l : ℕ} (hl : 0 < l) {sW tW : Fin l → Fin 4}
    (mid : Fin (m - 1) → (Fin l → Fin 4)) (colData) (j : ℤ) :
    fineToX hl (sW := sW) (tW := tW) mid colData ((m : ℤ), j) =
      (tW (modFin l hl j), 0, ⟨0, MMax_pos⟩) := by
  unfold fineToX
  have h0 : ¬ (0 ≤ (m : ℤ) ∧ (m : ℤ) < (m : ℤ)) := by omega
  simp only [h0, ↓reduceDIte, ↓reduceIte]

private lemma fineToX_of_lt_zero {m l : ℕ} (hl : 0 < l) {sW tW : Fin l → Fin 4}
    (mid : Fin (m - 1) → (Fin l → Fin 4)) (colData) {i j : ℤ} (hi : i < 0) :
    fineToX hl (sW := sW) (tW := tW) mid colData (i, j) = defaultSymX := by
  unfold fineToX
  have h0 : ¬ (0 ≤ i ∧ i < (m : ℤ)) := by omega
  have h1 : i ≠ (m : ℤ) := by omega
  simp only [h0, h1, ↓reduceDIte, ↓reduceIte]

private lemma fineToX_of_gt_m {m l : ℕ} (hl : 0 < l) {sW tW : Fin l → Fin 4}
    (mid : Fin (m - 1) → (Fin l → Fin 4)) (colData) {i j : ℤ} (hi : i > (m : ℤ)) :
    fineToX hl (sW := sW) (tW := tW) mid colData (i, j) = defaultSymX := by
  unfold fineToX
  have h0 : ¬ (0 ≤ i ∧ i < (m : ℤ)) := by omega
  have h1 : i ≠ (m : ℤ) := by omega
  simp only [h0, h1, ↓reduceDIte, ↓reduceIte]

private lemma fineToX_periodic {m l : ℕ} (hl : 0 < l) {sW tW : Fin l → Fin 4}
    (mid : Fin (m - 1) → (Fin l → Fin 4)) (colData) (i j : ℤ) :
    fineToX hl (sW := sW) (tW := tW) mid colData (i, j + (l : ℤ)) =
      fineToX hl (sW := sW) (tW := tW) mid colData (i, j) := by
  have hmf : modFin l hl (j + (l : ℤ)) = modFin l hl j := by simpa using modFin_add_mul l hl j 1
  by_cases h0 : 0 ≤ i ∧ i < (m : ℤ)
  · rw [fineToX_of_mem hl mid colData h0, fineToX_of_mem hl mid colData h0]
    dsimp only; rw [hmf]
  · by_cases him : i = (m : ℤ)
    · rw [him, fineToX_of_eq_m hl mid colData, fineToX_of_eq_m hl mid colData, hmf]
    · have hout : i < 0 ∨ i > (m : ℤ) := by omega
      rcases hout with hlt | hgt
      · rw [fineToX_of_lt_zero hl mid colData hlt, fineToX_of_lt_zero hl mid colData hlt]
      · rw [fineToX_of_gt_m hl mid colData hgt, fineToX_of_gt_m hl mid colData hgt]

private def fineToC {Nstar n : ℕ} (hn : 0 < n) {C : Type*} (c₀ : C)
    (cData : Fin Nstar × Fin n → C) : Config2 C :=
  fun ⟨I, J⟩ =>
    if hI : 0 ≤ I ∧ I < (Nstar : ℤ) then
      cData (⟨I.toNat, by omega⟩, modFin n hn J)
    else c₀

private lemma card_stripType_eq_fine
    {a b Nstar n : ℕ} (ha : 0 < a) (hb : 0 < b) (hNstar : 0 < Nstar) (hn : 0 < n)
    {C : Type*} [Fintype C] (c₀ : C) (α β : Fin n → (Fin b → Fin 4)) :
    ∃ e : StripType (Nstar := Nstar) ha hb hn c₀ α β ≃
      FineDataTy (m := a * Nstar) (Nat.mul_pos hb hn) Nstar n C (flatWord hb α) (flatWord hb β),
      Fintype.card (FineDataTy (m := a * Nstar) (Nat.mul_pos hb hn) Nstar n C (flatWord hb α) (flatWord hb β)) =
        Fintype.card C ^ (Nstar * n) * lambdaVal ^ (b * n * (a * Nstar - 1)) *
          ZCount (b * n) (flatWord hb α) (flatWord hb β) := by
  classical
  let m : ℕ := a * Nstar
  have hm : 0 < m := Nat.mul_pos ha hNstar
  let l : ℕ := b * n
  have hl : 0 < l := Nat.mul_pos hb hn
  let sW : Fin l → Fin 4 := flatWord hb α
  let tW : Fin l → Fin 4 := flatWord hb β
  have hcardFine : Fintype.card (FineDataTy (m := m) hl Nstar n C sW tW) =
      Fintype.card C ^ (Nstar * n) * lambdaVal ^ (l * (m - 1)) * ZCount l sW tW := by
    simp only [FineDataTy, Fintype.card_prod, Fintype.card_fun, Fintype.card_sigma,
      Fintype.card_pi, Fintype.card_fin]
    rw [mul_assoc, ← sum_ZCount_chain hl hm sW tW]
    congr 1
    refine Finset.sum_congr rfl fun mid _ => ?_
    refine Finset.prod_congr rfl fun c _ => ?_
    unfold ZCount
    rw [trace_matProdFin_eq_closed_walks hl]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  let toFine : StripType (Nstar := Nstar) ha hb hn c₀ α β → FineDataTy (m := m) hl Nstar n C sW tW :=
    fun ⟨z, hzMem, hzPer, _, _, _, _, hxm, hx0⟩ =>
      let xF := (block2 a b ha hb).symm (fun p => (z p).1)
      have hxPer : ∀ i j : ℤ, xF (i, j + (l : ℤ)) = xF (i, j) := by
        intro i j
        have h1 : shift2 (0, (n : ℤ)) (fun p => (z p).1) = (fun p => (z p).1) := by
          funext p; exact congr_arg Prod.fst (congr_fun hzPer p)
        have h2 := congr_arg (block2 a b ha hb).symm h1
        rw [block2_symm_shift] at h2
        simpa [xF, shift2, l] using congr_fun h2 (i, j)
      have hxInX : xF ∈ ShiftX := hzMem.1
      (fun ⟨I, J⟩ => (z ((I.val : ℤ), (J.val : ℤ))).2,
       ⟨fun c j => (xF ((c.val + 1 : ℤ), (j.val : ℤ))).1,
        fun c =>
          ⟨fun j => (xF ((c.val : ℤ), (j.val : ℤ))).2.1,
           fun j =>
            ⟨(xF ((c.val : ℤ), (j.val : ℤ))).2.2.val, by
              have hlt := hxInX (c.val : ℤ) (j.val : ℤ)
              have hjmod : modFin l hl (j.val : ℤ) = j := by
                rw [modFin_nat]; ext; exact Nat.mod_eq_of_lt j.isLt
              have hstU : (xF ((c.val : ℤ), (j.val : ℤ) + 1)).2.1 =
                  (xF ((c.val : ℤ), (((j.val + 1) % l : ℕ) : ℤ))).2.1 := by
                by_cases hjl : j.val + 1 = l
                · have h1 : (j.val : ℤ) + 1 = 0 + (l : ℤ) := by omega
                  rw [h1, hxPer, hjl, Nat.mod_self]; rfl
                · have hlt_j : j.val + 1 < l := by omega
                  rw [Nat.mod_eq_of_lt hlt_j]; push_cast; rfl
              have hL : (xF ((c.val : ℤ), (j.val : ℤ))).1 =
                  if h0 : c.val = 0 then sW j else (xF (((c.val - 1 : ℕ) : ℤ) + 1, (j.val : ℤ))).1 := by
                split_ifs with h0
                · rw [h0]; change (xF (0, (j.val : ℤ))).1 = sW j
                  have h := hx0 (j.val : ℤ)
                  dsimp only [xF, sW] at h ⊢
                  rw [h, hjmod]
                · have hsub : ((c.val - 1 : ℕ) : ℤ) + 1 = (c.val : ℤ) := by omega
                  rw [hsub]
              have hR : (xF ((c.val : ℤ) + 1, (j.val : ℤ))).1 =
                  if h1 : c.val + 1 = m then tW j else (xF ((c.val : ℤ) + 1, (j.val : ℤ))).1 := by
                split_ifs with h1
                · have hm_eq : (c.val : ℤ) + 1 = (m : ℤ) := by exact_mod_cast h1
                  rw [hm_eq]
                  have h := congr_arg Prod.fst (hxm (j.val : ℤ))
                  dsimp only [xF, m, tW] at h ⊢
                  rw [h, hjmod]
                · rfl
              dsimp only
              rw [← hL, ← hR, ← hstU]
              exact hlt⟩⟩⟩)
  let ofFine : FineDataTy (m := m) hl Nstar n C sW tW → StripType (Nstar := Nstar) ha hb hn c₀ α β :=
    fun ⟨cData, ⟨mid, colData⟩⟩ =>
      let xF := fineToX hl (sW := sW) (tW := tW) mid colData
      let cCfg := fineToC hn c₀ cData
      let z : Config2 ((Fin a × Fin b → SymX) × C) := fun p => (block2 a b ha hb xF p, cCfg p)
      ⟨z, by
        have hxF_eq : (block2 a b ha hb).symm (fun p => (z p).1) = xF :=
          Equiv.symm_apply_apply (block2 a b ha hb) xF
        have hxF_inX : xF ∈ ShiftX := by
          intro i j
          by_cases h0 : 0 ≤ i ∧ i < (m : ℤ)
          · let cf : Fin m := ⟨i.toNat, by omega⟩
            let jf := modFin l hl j
            have hnext_j : modFin l hl (j + 1) = ⟨(jf.val + 1) % l, Nat.mod_lt _ hl⟩ := by
              rw [← modFin_nat l hl (jf.val + 1)]; push_cast
              exact (modFin_add_modFin l hl j 1).symm
            have hval_here : xF (i, j) =
                (if hc0 : cf.val = 0 then sW jf else mid ⟨cf.val - 1, by omega⟩ jf,
                 (colData cf).1 jf, Fin.castLE (MMat_le_MMax _ _ _ _) ((colData cf).2 jf)) :=
              fineToX_of_mem hl mid colData h0
            have hlblR : (xF (i + 1, j)).1 =
                if h1 : cf.val + 1 = m then tW jf else mid ⟨cf.val, by omega⟩ jf := by
              dsimp only [xF]
              by_cases h1 : cf.val + 1 = m
              · have him : i + 1 = (m : ℤ) := by dsimp [cf] at h1; omega
                rw [him, fineToX_of_eq_m hl mid colData j]
                simp only [h1, ↓reduceDIte, jf]
              · have h0' : 0 ≤ i + 1 ∧ i + 1 < (m : ℤ) := by dsimp [cf] at h1; omega
                rw [fineToX_of_mem hl mid colData h0']
                have hne : (i + 1).toNat ≠ 0 := by omega
                have hidx : (⟨(i + 1).toNat - 1, by omega⟩ : Fin (m - 1)) = ⟨cf.val, by omega⟩ := by
                  ext; dsimp [cf]; omega
                simp only [h1, hne, ↓reduceDIte, hidx, jf]
            have hstU : (xF (i, j + 1)).2.1 = (colData cf).1 ⟨(jf.val + 1) % l, Nat.mod_lt _ hl⟩ := by
              dsimp only [xF]
              rw [fineToX_of_mem hl mid colData h0]
              dsimp only; rw [hnext_j]
            rw [hval_here, hlblR, hstU]
            simpa [Fin.val_castLE] using ((colData cf).2 jf).isLt
          · dsimp only [xF]
            by_cases him : i = (m : ℤ)
            · rw [him, fineToX_of_eq_m hl mid colData j]; exact MMat_pos _ _ _ _
            · have hout : i < 0 ∨ i > (m : ℤ) := by omega
              rcases hout with hlt | hgt
              · rw [fineToX_of_lt_zero hl mid colData hlt]; exact MMat_pos _ _ _ _
              · rw [fineToX_of_gt_m hl mid colData hgt]; exact MMat_pos _ _ _ _
        have hzMem : z ∈ ProdShift2 (BlockShift2 a b ha hb ShiftX) (FullShift2 C) := by
          refine ⟨?_, trivial⟩
          change (block2 a b ha hb).symm (fun p => (z p).1) ∈ ShiftX
          rw [hxF_eq]; exact hxF_inX
        refine ⟨hzMem, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · funext ⟨I, J⟩
          apply Prod.ext
          · funext ⟨ik, jk⟩
            simp only [z, shift2, block2, Equiv.coe_fn_mk]
            have hadd : (b : ℤ) * (J + (n : ℤ)) + (jk : ℤ) =
                ((b : ℤ) * J + (jk : ℤ)) + (l : ℤ) := by dsimp [l]; push_cast; ring
            rw [add_zero, hadd]
            exact fineToX_periodic hl mid colData _ _
          · dsimp only [z, shift2, cCfg, fineToC]
            have hmf : modFin n hn (J + (n : ℤ)) = modFin n hn J := by
              simpa using modFin_add_mul n hn J 1
            rw [add_zero, hmf]
        · intro I hI J
          dsimp only [z, cCfg, fineToC]
          have h : ¬ (0 ≤ I ∧ I < (Nstar : ℤ)) := by omega
          simp only [h, ↓reduceDIte]
        · intro I hI J
          dsimp only [z, cCfg, fineToC]
          have h : ¬ (0 ≤ I ∧ I < (Nstar : ℤ)) := by omega
          simp only [h, ↓reduceDIte]
        · intro i hi j; rw [hxF_eq]; exact fineToX_of_lt_zero hl mid colData hi
        · intro i hi j; rw [hxF_eq]; exact fineToX_of_gt_m hl mid colData hi
        · intro j; rw [hxF_eq]; exact fineToX_of_eq_m hl mid colData j
        · intro j; rw [hxF_eq]; dsimp only [xF]
          have h0m : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < (m : ℤ) := ⟨le_rfl, by exact_mod_cast hm⟩
          rw [fineToX_of_mem hl mid colData h0m]
          simp [sW]; rfl⟩
  let eStripFine : StripType (Nstar := Nstar) ha hb hn c₀ α β ≃ FineDataTy (m := m) hl Nstar n C sW tW :=
    { toFun := toFine
      invFun := ofFine
      left_inv := fun ⟨z, hzMem, hzPer, hzClo, hzChi, hxlo, hxhi, hxm, hx0⟩ => by
        apply Subtype.ext
        funext ⟨I, J⟩
        have hzPer_mod : z (I, ((modFin n hn J).val : ℤ)) = z (I, J) :=
          periodic_int_modFin (fun y => z (I, y)) n hn (fun y => by simpa [shift2] using congr_fun hzPer (I, y)) J
        apply Prod.ext
        · let xF := (block2 a b ha hb).symm (fun p => (z p).1)
          have hxPer_mod : ∀ i j : ℤ, xF (i, ((modFin l hl j).val : ℤ)) = xF (i, j) := by
            intro i j
            refine periodic_int_modFin (fun y => xF (i, y)) l hl (fun y => ?_) j
            have h1 : shift2 (0, (n : ℤ)) (fun p => (z p).1) = (fun p => (z p).1) := by
              funext p; exact congr_arg Prod.fst (congr_fun hzPer p)
            have h2 := congr_arg (block2 a b ha hb).symm h1
            rw [block2_symm_shift] at h2
            simpa [xF, shift2, l] using congr_fun h2 (i, y)
          funext ⟨ik, jk⟩
          have hbl : (z (I, J)).1 (ik, jk) = xF ((a : ℤ) * I + (ik : ℤ), (b : ℤ) * J + (jk : ℤ)) :=
            (congr_fun (congr_fun (Equiv.apply_symm_apply (block2 a b ha hb) (fun p => (z p).1)) (I, J)) (ik, jk)).symm
          rw [hbl]
          dsimp only [ofFine, block2, Equiv.coe_fn_mk]
          set i := (a : ℤ) * I + (ik : ℤ)
          set j := (b : ℤ) * J + (jk : ℤ)
          by_cases h0 : 0 ≤ i ∧ i < (m : ℤ)
          · rw [fineToX_of_mem hl _ _ h0]
            have hi_nat : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg h0.1
            rw [← hxPer_mod i j]
            apply Prod.ext
            · dsimp only [toFine]
              split_ifs with hi0
              · have hi_eq : i = 0 := by omega
                rw [hi_eq, hxPer_mod 0 j]
                exact (hx0 j).symm
              · have hsub : ((i.toNat - 1 : ℕ) : ℤ) + 1 = i := by omega
                rw [hsub]
            · apply Prod.ext
              · dsimp only [toFine]; rw [hi_nat]
              · apply Fin.ext; dsimp only [toFine, Fin.val_castLE]; rw [hi_nat]
          · by_cases him : i = (m : ℤ)
            · rw [him, fineToX_of_eq_m hl _ _ j]; exact (hxm j).symm
            · have hout : i < 0 ∨ i > (m : ℤ) := by omega
              rcases hout with hlt | hgt
              · rw [fineToX_of_lt_zero hl _ _ hlt]; exact (hxlo i hlt j).symm
              · rw [fineToX_of_gt_m hl _ _ hgt]; exact (hxhi i hgt j).symm
        · dsimp only [ofFine]
          unfold fineToC
          by_cases hI : 0 ≤ I ∧ I < (Nstar : ℤ)
          · simp only [hI, and_self, ↓reduceDIte]
            have hI_nat : ((I.toNat : ℕ) : ℤ) = I := Int.toNat_of_nonneg hI.1
            dsimp only [toFine]
            rw [hI_nat]
            exact congr_arg Prod.snd hzPer_mod
          · simp only [hI, ↓reduceDIte]
            have hout : I < 0 ∨ I ≥ (Nstar : ℤ) := by omega
            rcases hout with hlt | hge
            · exact (hzClo I hlt J).symm
            · exact (hzChi I hge J).symm
      right_inv := fun ⟨cData, ⟨mid, colData⟩⟩ => by
        apply Prod.ext
        · funext ⟨I, J⟩
          change fineToC hn c₀ cData ((I.val : ℤ), (J.val : ℤ)) = cData (I, J)
          unfold fineToC
          have hI : 0 ≤ (I.val : ℤ) ∧ (I.val : ℤ) < (Nstar : ℤ) := ⟨by positivity, by exact_mod_cast I.isLt⟩
          simp only [hI, and_self, ↓reduceDIte]
          congr 1; apply Prod.ext
          · ext; simp
          · rw [modFin_nat]; ext; exact Nat.mod_eq_of_lt J.isLt
        · have hsymm : (block2 a b ha hb).symm (block2 a b ha hb (fineToX hl (sW := sW) (tW := tW) mid colData)) =
              fineToX hl (sW := sW) (tW := tW) mid colData :=
            Equiv.symm_apply_apply (block2 a b ha hb) _
          have hmid : (fun (c : Fin (m - 1)) (j : Fin l) =>
              ((block2 a b ha hb).symm (block2 a b ha hb (fineToX hl (sW := sW) (tW := tW) mid colData))
                ((c.val : ℤ) + 1, (j.val : ℤ))).1) = mid := by
            rw [hsymm]
            funext c j
            have hc : 0 ≤ (c.val : ℤ) + 1 ∧ (c.val : ℤ) + 1 < (m : ℤ) := by
              have := c.isLt; constructor <;> omega
            rw [fineToX_of_mem hl mid colData hc]
            have hne0 : ((c.val : ℤ) + 1).toNat ≠ 0 := by omega
            have hj : modFin l hl (j.val : ℤ) = j := by rw [modFin_nat]; ext; exact Nat.mod_eq_of_lt j.isLt
            have hc' : (⟨((c.val : ℤ) + 1).toNat - 1, by omega⟩ : Fin (m - 1)) = c := by ext; dsimp only; omega
            simp only [hne0, ↓reduceDIte, hj, hc']
          dsimp only [toFine, ofFine]
          have hheq : ∀ {f₁ f₂ : Fin (m - 1) → Fin l → Fin 4} (hf : f₁ = f₂)
              (g₁ : ∀ c : Fin m, Σ p : Fin l → Fin 4, ∀ j : Fin l,
                Fin (MMat (if h0 : c.val = 0 then sW j else f₁ ⟨c.val - 1, by omega⟩ j)
                          (if h1 : c.val + 1 = m then tW j else f₁ ⟨c.val, by omega⟩ j)
                          (p j) (p ⟨(j.val + 1) % l, Nat.mod_lt _ hl⟩)))
              (g₂ : ∀ c : Fin m, Σ p : Fin l → Fin 4, ∀ j : Fin l,
                Fin (MMat (if h0 : c.val = 0 then sW j else f₂ ⟨c.val - 1, by omega⟩ j)
                          (if h1 : c.val + 1 = m then tW j else f₂ ⟨c.val, by omega⟩ j)
                          (p j) (p ⟨(j.val + 1) % l, Nat.mod_lt _ hl⟩))),
              (∀ c, (g₁ c).1 = (g₂ c).1 ∧ ∀ j, ((g₁ c).2 j).val = ((g₂ c).2 j).val) →
              HEq g₁ g₂ := by
            intro f₁ f₂ hf g₁ g₂ h; subst hf
            refine heq_of_eq (funext fun c => ?_)
            rcases hg1 : g₁ c with ⟨p₁, e₁⟩; rcases hg2 : g₂ c with ⟨p₂, e₂⟩
            have ⟨hp, he⟩ := h c
            rw [hg1, hg2] at hp he
            dsimp only at hp he
            subst hp
            exact congr_arg (Sigma.mk p₁) (funext fun j => Fin.ext (he j))
          refine Sigma.ext hmid (hheq hmid _ _ fun c => ?_)
          have hc : 0 ≤ (c.val : ℤ) ∧ (c.val : ℤ) < (m : ℤ) := ⟨by positivity, by exact_mod_cast c.isLt⟩
          constructor
          · funext j
            dsimp only
            rw [hsymm, fineToX_of_mem hl mid colData hc]
            have hj : modFin l hl (j.val : ℤ) = j := by rw [modFin_nat]; ext; exact Nat.mod_eq_of_lt j.isLt
            have hc' : (⟨(c.val : ℤ).toNat, by omega⟩ : Fin m) = c := by ext; simp
            dsimp only; rw [hj]
            exact congr_arg (fun c' : Fin m => (colData c').1 j) hc'
          · intro j
            dsimp only
            rw [hsymm, fineToX_of_mem hl mid colData hc]
            have hj : modFin l hl (j.val : ℤ) = j := by rw [modFin_nat]; ext; exact Nat.mod_eq_of_lt j.isLt
            have hc' : (⟨(c.val : ℤ).toNat, by omega⟩ : Fin m) = c := by ext; simp
            dsimp only; rw [Fin.val_castLE, hj]
            exact congr_arg (fun c' : Fin m => ((colData c').2 j).val) hc' }
  exact ⟨eStripFine, hcardFine⟩

private def padL {B : Type*} (r : ℕ) (b₀ : B) (wL : Fin (2 * r + 1) → (Fin (2 * r + 1) → B)) : Config2 B :=
  fun ⟨X, Y⟩ =>
    if hX : -(r : ℤ) ≤ X ∧ X ≤ (r : ℤ) then
      if hY : -(r : ℤ) ≤ Y ∧ Y ≤ (r : ℤ) then
        wL ⟨(Y + r).toNat, by omega⟩ ⟨(X + r).toNat, by omega⟩
      else b₀
    else b₀

private def padR {B : Type*} (r : ℕ) (b₀ : B) (wR : Fin (2 * r + 1) → (Fin (2 * r + 1) → B)) : Config2 B :=
  fun ⟨X, Y⟩ =>
    if hX : (r : ℤ) + 1 ≤ X ∧ X ≤ 3 * (r : ℤ) + 1 then
      if hY : -(r : ℤ) ≤ Y ∧ Y ≤ (r : ℤ) then
        wR ⟨(Y + r).toNat, by omega⟩ ⟨(X - (r + 1)).toNat, by omega⟩
      else b₀
    else b₀

private def GoodL {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {C B : Type*}
    (Ψ : Conj2 (ProdShift2 (BlockShift2 a b ha hb ShiftX) (FullShift2 C)) (FullShift2 B))
    (r : ℕ) (c₀ : C) (b₀ : B)
    (wL : Fin (2 * r + 1) → (Fin (2 * r + 1) → B)) (α₀ : Fin b → Fin 4) : Prop :=
  (∀ X : ℤ, -2 * (r : ℤ) ≤ X → X < 0 →
    Ψ.invMap.toFun (padL r b₀ wL) (X, 0) = (fun _ => defaultSymX, c₀)) ∧
  (∀ k : Fin b,
    ((Ψ.invMap.toFun (padL r b₀ wL) (0, 0)).1 (⟨0, ha⟩, k)).1 = α₀ k)

private def GoodR {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {C B : Type*}
    (Ψ : Conj2 (ProdShift2 (BlockShift2 a b ha hb ShiftX) (FullShift2 C)) (FullShift2 B))
    (r : ℕ) (c₀ : C) (b₀ : B)
    (wR : Fin (2 * r + 1) → (Fin (2 * r + 1) → B)) (β₀ : Fin b → Fin 4) : Prop :=
  ((Ψ.invMap.toFun (padR r b₀ wR) (((2 * r + 1 : ℕ) : ℤ), 0)).2 = c₀) ∧
  (∀ (i : Fin a) (k : Fin b),
    (Ψ.invMap.toFun (padR r b₀ wR) (((2 * r + 1 : ℕ) : ℤ), 0)).1 (i, k) =
      if i.val = 0 then (β₀ k, 0, ⟨0, MMax_pos⟩) else defaultSymX) ∧
  (∀ X : ℤ, ((2 * r + 1 : ℕ) : ℤ) < X → X ≤ ((2 * r + 1 : ℕ) : ℤ) + 2 * (r : ℤ) →
    Ψ.invMap.toFun (padR r b₀ wR) (X, 0) = (fun _ => defaultSymX, c₀))

private noncomputable def strip_equiv_bands
    {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    {C B : Type*} (c₀ : C)
    (Ψ : Conj2 (ProdShift2 (BlockShift2 a b ha hb ShiftX) (FullShift2 C)) (FullShift2 B))
    (α β : Fin n → (Fin b → Fin 4)) :
    let r := max Ψ.toMap.radius Ψ.invMap.radius
    let b₀ := Ψ.toMap.toFun (fun _ => (fun _ => defaultSymX, c₀)) (0, 0)
    StripType (Nstar := 2 * r + 1) ha hb hn c₀ α β ≃
      ({ u : Fin n → (Fin (2 * r + 1) → B) // ∀ j : Fin n,
          GoodL ha hb Ψ r c₀ b₀
            (fun k : Fin (2 * r + 1) => u (modFin n hn ((j.val : ℤ) + (k.val : ℤ) - (r : ℤ)))) (α j) } ×
       { v : Fin n → (Fin (2 * r + 1) → B) // ∀ j : Fin n,
          GoodR ha hb Ψ r c₀ b₀
            (fun k : Fin (2 * r + 1) => v (modFin n hn ((j.val : ℤ) + (k.val : ℤ) - (r : ℤ)))) (β j) }) := by
  intro r b₀
  have hr_fwd : Ψ.toMap.radius ≤ r := le_max_left _ _
  have hr_inv : Ψ.invMap.radius ≤ r := le_max_right _ _
  let Nstar : ℕ := 2 * r + 1
  let m : ℕ := a * Nstar
  let l : ℕ := b * n
  have hl : 0 < l := Nat.mul_pos hb hn
  let sW : Fin l → Fin 4 := flatWord hb α
  let tW : Fin l → Fin 4 := flatWord hb β
  let zLeft : Config2 ((Fin a × Fin b → SymX) × C) := fun _ => (fun _ => defaultSymX, c₀)
  have hzLeft_mem : zLeft ∈ ProdShift2 (BlockShift2 a b ha hb ShiftX) (FullShift2 C) := by
    refine ⟨?_, trivial⟩
    change (block2 a b ha hb).symm (fun _ _ => defaultSymX) ∈ ShiftX
    intro x y
    simpa [block2_symm_apply, defaultSymX] using MMat_pos 0 0 0 0
  have hPsi_zLeft : Ψ.toMap.toFun zLeft = fun _ => b₀ := by
    funext ⟨X, Y⟩
    have hsh : shift2 (X, Y) zLeft = zLeft := rfl
    have h1 := congr_fun (Ψ.toMap.shift_eq (X, Y) zLeft hzLeft_mem) (0, 0)
    rw [hsh] at h1
    simpa [b₀, shift2] using h1.symm
  have hPsiInv_b0 : Ψ.invMap.toFun (fun _ => b₀) = zLeft := by
    rw [← hPsi_zLeft]; exact Ψ.left_inv zLeft hzLeft_mem
  let assembleB (u v : Fin n → (Fin (2 * r + 1) → B)) : Config2 B :=
    fun ⟨X, Y⟩ =>
      let jf := modFin n hn Y
      if hL : -(r : ℤ) ≤ X ∧ X ≤ (r : ℤ) then
        u jf ⟨(X + r).toNat, by omega⟩
      else if hR : (r : ℤ) + 1 ≤ X ∧ X ≤ 3 * (r : ℤ) + 1 then
        v jf ⟨(X - (r + 1)).toNat, by omega⟩
      else b₀
  have hassemble_per : ∀ u v, shift2 (0, (n : ℤ)) (assembleB u v) = assembleB u v := by
    intro u v; funext ⟨X, Y⟩
    dsimp only [shift2, assembleB]
    have hmf : modFin n hn (Y + (n : ℤ)) = modFin n hn Y := by
      simpa using modFin_add_mul n hn Y 1
    rw [add_zero, hmf]
  have hassemble_left_agree : ∀ u v (Y : ℤ) (X : ℤ),
      -2 * (r : ℤ) ≤ X → X ≤ 0 →
      AgreeOnBox2 Ψ.invMap.radius (X, 0) (shift2 (0, Y) (assembleB u v))
        (padL r b₀ (fun k : Fin (2 * r + 1) => u (modFin n hn (((modFin n hn Y).val : ℤ) + (k.val : ℤ) - (r : ℤ))))) := by
    intro u v Y X hXlo hXhi dx dy hdx hdy
    have hdx' : |dx| ≤ (r : ℤ) := le_trans hdx (by exact_mod_cast hr_inv)
    have hdy' : |dy| ≤ (r : ℤ) := le_trans hdy (by exact_mod_cast hr_inv)
    have hdy_lo : -(r : ℤ) ≤ dy := (abs_le.mp hdy').1
    have hdy_hi : dy ≤ (r : ℤ) := (abs_le.mp hdy').2
    have hXdx_hi : X + dx ≤ (r : ℤ) := by linarith [(abs_le.mp hdx').2]
    dsimp only [shift2, assembleB, padL]
    rw [zero_add, add_zero]
    split_ifs <;> try omega
    · congr 1
      rw [add_sub_assoc, modFin_add_modFin]
      have hnat : ((dy + (r : ℤ)).toNat : ℤ) = dy + (r : ℤ) := Int.toNat_of_nonneg (by omega)
      rw [hnat]; congr 1; ring
    · rfl
  have hassemble_right_agree : ∀ u v (Y : ℤ) (X : ℤ),
      (Nstar : ℤ) ≤ X → X ≤ (Nstar : ℤ) + 2 * (r : ℤ) →
      AgreeOnBox2 Ψ.invMap.radius (X, 0) (shift2 (0, Y) (assembleB u v))
        (padR r b₀ (fun k : Fin (2 * r + 1) => v (modFin n hn (((modFin n hn Y).val : ℤ) + (k.val : ℤ) - (r : ℤ))))) := by
    intro u v Y X hXlo hXhi dx dy hdx hdy
    have hdx' : |dx| ≤ (r : ℤ) := le_trans hdx (by exact_mod_cast hr_inv)
    have hdy' : |dy| ≤ (r : ℤ) := le_trans hdy (by exact_mod_cast hr_inv)
    have hdy_lo : -(r : ℤ) ≤ dy := (abs_le.mp hdy').1
    have hdy_hi : dy ≤ (r : ℤ) := (abs_le.mp hdy').2
    have hXdx_lo : (r : ℤ) + 1 ≤ X + dx := by dsimp [Nstar] at hXlo; linarith [(abs_le.mp hdx').1]
    dsimp only [shift2, assembleB, padR]
    rw [zero_add, add_zero]
    split_ifs <;> try omega
    · congr 1
      rw [add_sub_assoc, modFin_add_modFin]
      have hnat : ((dy + (r : ℤ)).toNat : ℤ) = dy + (r : ℤ) := Int.toNat_of_nonneg (by omega)
      rw [hnat]; congr 1; ring
    · rfl
  have hw_assemble_of_strip :
      ∀ (z : StripType (Nstar := Nstar) ha hb hn c₀ α β),
        let w := Ψ.toMap.toFun z.1
        assembleB (fun j c => w ((c.val : ℤ) - (r : ℤ), (j.val : ℤ)))
                  (fun j c => w ((c.val : ℤ) + (r : ℤ) + 1, (j.val : ℤ))) = w := by
    intro ⟨z, hzMem, hzPer, hzClo, hzChi, hxlo, hxhi, _, _⟩
    dsimp only
    let w := Ψ.toMap.toFun z
    have hwPer : shift2 (0, (n : ℤ)) w = w := by
      dsimp [w]; rw [← Ψ.toMap.shift_eq (0, (n : ℤ)) z hzMem, hzPer]
    have hwPer_mod : ∀ X Y : ℤ, w (X, ((modFin n hn Y).val : ℤ)) = w (X, Y) :=
      fun X Y => periodic_int_modFin (fun y => w (X, y)) n hn (fun y => by simpa [shift2] using congr_fun hwPer (X, y)) Y
    funext ⟨X, Y⟩
    dsimp only [assembleB]
    split_ifs with hL hR
    · have hX : ((X + (r : ℤ)).toNat : ℤ) - (r : ℤ) = X := by omega
      rw [hX]; exact hwPer_mod X Y
    · have hX : ((X - ((r : ℤ) + 1)).toNat : ℤ) + (r : ℤ) + 1 = X := by omega
      rw [hX]; exact hwPer_mod X Y
    · have hout : X < -(r : ℤ) ∨ X > 3 * (r : ℤ) + 1 := by omega
      rcases hout with hlt | hgt
      · have hbox : AgreeOnBox2 Ψ.toMap.radius (X, Y) z zLeft := by
          intro dx dy hdx hdy
          have hdx' : |dx| ≤ (r : ℤ) := le_trans hdx (by exact_mod_cast hr_fwd)
          have hXdx : X + dx < 0 := by linarith [(abs_le.mp hdx').2]
          apply Prod.ext
          · funext ⟨ik, jk⟩
            have hbl := congr_fun (congr_fun (Equiv.apply_symm_apply (block2 a b ha hb) (fun p => (z p).1)) (X + dx, Y + dy)) (ik, jk)
            rw [← hbl]; dsimp only [block2, Equiv.coe_fn_mk, zLeft]
            have hfine : (a : ℤ) * (X + dx) + (ik : ℤ) < 0 := by
              have hik : (ik : ℤ) < a := by exact_mod_cast ik.isLt
              nlinarith
            exact hxlo _ hfine _
          · exact hzClo (X + dx) hXdx (Y + dy)
        have := Ψ.toMap.local_eq z hzMem zLeft hzLeft_mem (X, Y) hbox
        rw [hPsi_zLeft] at this; exact this.symm
      · have hbox : AgreeOnBox2 Ψ.toMap.radius (X, Y) z zLeft := by
          intro dx dy hdx hdy
          have hdx' : |dx| ≤ (r : ℤ) := le_trans hdx (by exact_mod_cast hr_fwd)
          have hXdx : (Nstar : ℤ) < X + dx := by dsimp [Nstar]; linarith [(abs_le.mp hdx').1]
          apply Prod.ext
          · funext ⟨ik, jk⟩
            have hbl := congr_fun (congr_fun (Equiv.apply_symm_apply (block2 a b ha hb) (fun p => (z p).1)) (X + dx, Y + dy)) (ik, jk)
            rw [← hbl]; dsimp only [block2, Equiv.coe_fn_mk, zLeft]
            have hfine : (a : ℤ) * (X + dx) + (ik : ℤ) > ((a * Nstar : ℕ) : ℤ) := by
              have hik : (0 : ℤ) ≤ ik := by positivity
              push_cast; nlinarith
            exact hxhi _ hfine _
          · exact hzChi (X + dx) (le_of_lt hXdx) (Y + dy)
        have := Ψ.toMap.local_eq z hzMem zLeft hzLeft_mem (X, Y) hbox
        rw [hPsi_zLeft] at this; exact this.symm
  refine
    { toFun := fun ⟨z, hzMem, hzPer, hzClo, hzChi, hxlo, hxhi, hxm, hx0⟩ =>
        let w := Ψ.toMap.toFun z
        let u : Fin n → (Fin (2 * r + 1) → B) := fun j c => w ((c.val : ℤ) - (r : ℤ), (j.val : ℤ))
        let v : Fin n → (Fin (2 * r + 1) → B) := fun j c => w ((c.val : ℤ) + (r : ℤ) + 1, (j.val : ℤ))
        have hw_eq : assembleB u v = w :=
          hw_assemble_of_strip ⟨z, hzMem, hzPer, hzClo, hzChi, hxlo, hxhi, hxm, hx0⟩
        have hinv_eq : ∀ X Y : ℤ, Ψ.invMap.toFun (shift2 (0, Y) (assembleB u v)) (X, 0) = z (X, Y) := by
          intro X Y
          rw [hw_eq, Ψ.invMap.shift_eq (0, Y) w trivial]
          have h1 := congr_fun (Ψ.left_inv z hzMem) (X, Y)
          simpa [w, shift2] using h1
        (⟨u, fun j => by
            have hjmod : modFin n hn (j.val : ℤ) = j := by
              rw [modFin_nat]; ext; exact Nat.mod_eq_of_lt j.isLt
            constructor
            · intro X hXlo hXhi
              have hloc := Ψ.invMap.local_eq _ trivial _ trivial (X, 0)
                (hassemble_left_agree u v (j.val : ℤ) X hXlo (le_of_lt hXhi))
              rw [hjmod] at hloc
              rw [← hloc, hinv_eq X (j.val : ℤ)]
              apply Prod.ext
              · funext ⟨ik, jk⟩
                have hbl := congr_fun (congr_fun (Equiv.apply_symm_apply (block2 a b ha hb) (fun p => (z p).1)) (X, (j.val : ℤ))) (ik, jk)
                rw [← hbl]; dsimp only [block2, Equiv.coe_fn_mk]
                have hfine : (a : ℤ) * X + (ik : ℤ) < 0 := by
                  have hik : (ik : ℤ) < a := by exact_mod_cast ik.isLt
                  nlinarith
                exact hxlo _ hfine _
              · exact hzClo X hXhi (j.val : ℤ)
            · intro k
              have hloc := Ψ.invMap.local_eq _ trivial _ trivial (0, 0)
                (hassemble_left_agree u v (j.val : ℤ) 0 (by omega) le_rfl)
              rw [hjmod] at hloc
              rw [← hloc, hinv_eq 0 (j.val : ℤ)]
              have hbl : (z (0, (j.val : ℤ))).1 (⟨0, ha⟩, k) =
                  (block2 a b ha hb).symm (fun p => (z p).1) ((a : ℤ) * 0 + (0 : ℕ), (b : ℤ) * (j.val : ℤ) + (k : ℤ)) :=
                (congr_fun (congr_fun (Equiv.apply_symm_apply (block2 a b ha hb) (fun p => (z p).1)) (0, (j.val : ℤ))) (⟨0, ha⟩, k)).symm
              rw [hbl]
              have h0 : (a : ℤ) * 0 + (0 : ℕ) = 0 := by simp
              rw [h0, hx0, flatWord_block hb hn α (j.val : ℤ) k, hjmod]⟩,
         ⟨v, fun j => by
            have hjmod : modFin n hn (j.val : ℤ) = j := by
              rw [modFin_nat]; ext; exact Nat.mod_eq_of_lt j.isLt
            refine ⟨?_, ?_, ?_⟩
            · have hloc := Ψ.invMap.local_eq _ trivial _ trivial ((Nstar : ℤ), 0)
                (hassemble_right_agree u v (j.val : ℤ) (Nstar : ℤ) le_rfl (by omega))
              rw [hjmod] at hloc
              rw [← hloc, hinv_eq (Nstar : ℤ) (j.val : ℤ)]
              exact hzChi (Nstar : ℤ) le_rfl (j.val : ℤ)
            · intro i k
              have hloc := Ψ.invMap.local_eq _ trivial _ trivial ((Nstar : ℤ), 0)
                (hassemble_right_agree u v (j.val : ℤ) (Nstar : ℤ) le_rfl (by omega))
              rw [hjmod] at hloc
              rw [← hloc, hinv_eq (Nstar : ℤ) (j.val : ℤ)]
              have hbl : (z ((Nstar : ℤ), (j.val : ℤ))).1 (i, k) =
                  (block2 a b ha hb).symm (fun p => (z p).1) ((a : ℤ) * (Nstar : ℤ) + (i : ℤ), (b : ℤ) * (j.val : ℤ) + (k : ℤ)) :=
                (congr_fun (congr_fun (Equiv.apply_symm_apply (block2 a b ha hb) (fun p => (z p).1)) ((Nstar : ℤ), (j.val : ℤ))) (i, k)).symm
              rw [hbl]
              by_cases hi0 : i.val = 0
              · rw [if_pos hi0, hi0]
                have hm_eq : (a : ℤ) * (Nstar : ℤ) + (0 : ℕ) = ((a * Nstar : ℕ) : ℤ) := by push_cast; ring
                rw [hm_eq, hxm, flatWord_block hb hn β (j.val : ℤ) k, hjmod]
              · rw [if_neg hi0]
                have hgt : (a : ℤ) * (Nstar : ℤ) + (i.val : ℤ) > ((a * Nstar : ℕ) : ℤ) := by push_cast; omega
                exact hxhi _ hgt _
            · intro X hXlo hXhi
              have hloc := Ψ.invMap.local_eq _ trivial _ trivial (X, 0)
                (hassemble_right_agree u v (j.val : ℤ) X (le_of_lt hXlo) hXhi)
              rw [hjmod] at hloc
              rw [← hloc, hinv_eq X (j.val : ℤ)]
              apply Prod.ext
              · funext ⟨ik, jk⟩
                have hbl := congr_fun (congr_fun (Equiv.apply_symm_apply (block2 a b ha hb) (fun p => (z p).1)) (X, (j.val : ℤ))) (ik, jk)
                rw [← hbl]; dsimp only [block2, Equiv.coe_fn_mk]
                have hgt : (a : ℤ) * X + (ik : ℤ) > ((a * Nstar : ℕ) : ℤ) := by
                  have hik : (0 : ℤ) ≤ ik := by positivity
                  push_cast; nlinarith
                exact hxhi _ hgt _
              · exact hzChi X (le_of_lt hXlo) (j.val : ℤ)⟩)
      invFun := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ =>
        let w := assembleB u v
        let z := Ψ.invMap.toFun w
        have hzMem : z ∈ ProdShift2 (BlockShift2 a b ha hb ShiftX) (FullShift2 C) :=
          Ψ.invMap.mapsTo w trivial
        have hzPer : shift2 (0, (n : ℤ)) z = z := by
          dsimp [z]; rw [← Ψ.invMap.shift_eq (0, (n : ℤ)) w trivial, hassemble_per]
        have hfarL : ∀ X < -2 * (r : ℤ), ∀ Y, z (X, Y) = (fun _ => defaultSymX, c₀) := by
          intro X hX Y
          have hbox : AgreeOnBox2 Ψ.invMap.radius (X, Y) w (fun _ => b₀) := by
            intro dx dy hdx hdy
            have hdx' : |dx| ≤ (r : ℤ) := le_trans hdx (by exact_mod_cast hr_inv)
            have hlt : X + dx < -(r : ℤ) := by linarith [(abs_le.mp hdx').2]
            have h1 : ¬ (-(r : ℤ) ≤ X + dx ∧ X + dx ≤ (r : ℤ)) := by omega
            have h2 : ¬ ((r : ℤ) + 1 ≤ X + dx ∧ X + dx ≤ 3 * (r : ℤ) + 1) := by omega
            dsimp only [w, assembleB]
            rw [dite_eq_right_iff.mpr (fun h => absurd h h1),
                dite_eq_right_iff.mpr (fun h => absurd h h2)]
          have := Ψ.invMap.local_eq w trivial (fun _ => b₀) trivial (X, Y) hbox
          rw [hPsiInv_b0] at this; exact this
        have hfarR : ∀ X > (Nstar : ℤ) + 2 * (r : ℤ), ∀ Y, z (X, Y) = (fun _ => defaultSymX, c₀) := by
          intro X hX Y
          have hbox : AgreeOnBox2 Ψ.invMap.radius (X, Y) w (fun _ => b₀) := by
            intro dx dy hdx hdy
            have hdx' : |dx| ≤ (r : ℤ) := le_trans hdx (by exact_mod_cast hr_inv)
            have hgt : 3 * (r : ℤ) + 1 < X + dx := by dsimp [Nstar] at hX; linarith [(abs_le.mp hdx').1]
            have h1 : ¬ (-(r : ℤ) ≤ X + dx ∧ X + dx ≤ (r : ℤ)) := by omega
            have h2 : ¬ ((r : ℤ) + 1 ≤ X + dx ∧ X + dx ≤ 3 * (r : ℤ) + 1) := by omega
            dsimp only [w, assembleB]
            rw [dite_eq_right_iff.mpr (fun h => absurd h h1),
                dite_eq_right_iff.mpr (fun h => absurd h h2)]
          have := Ψ.invMap.local_eq w trivial (fun _ => b₀) trivial (X, Y) hbox
          rw [hPsiInv_b0] at this; exact this
        have hnearL : ∀ X Y : ℤ, -2 * (r : ℤ) ≤ X → X < 0 → z (X, Y) = (fun _ => defaultSymX, c₀) := by
          intro X Y hXlo hXhi
          have hsh := congr_fun (Ψ.invMap.shift_eq (0, Y) w trivial) (X, 0)
          have hloc := Ψ.invMap.local_eq _ trivial _ trivial (X, 0)
            (hassemble_left_agree u v Y X hXlo (le_of_lt hXhi))
          have hgood := (hu (modFin n hn Y)).1 X hXlo hXhi
          simpa [z, w, shift2] using hsh.symm.trans (hloc.trans hgood)
        have hnearR : ∀ X Y : ℤ, (Nstar : ℤ) < X → X ≤ (Nstar : ℤ) + 2 * (r : ℤ) → z (X, Y) = (fun _ => defaultSymX, c₀) := by
          intro X Y hXlo hXhi
          have hsh := congr_fun (Ψ.invMap.shift_eq (0, Y) w trivial) (X, 0)
          have hloc := Ψ.invMap.local_eq _ trivial _ trivial (X, 0)
            (hassemble_right_agree u v Y X (le_of_lt hXlo) hXhi)
          have hgood := (hv (modFin n hn Y)).2.2 X hXlo hXhi
          simpa [z, w, shift2] using hsh.symm.trans (hloc.trans hgood)
        have hcolL : ∀ Y : ℤ, ∀ k : Fin b, ((z (0, Y)).1 (⟨0, ha⟩, k)).1 = α (modFin n hn Y) k := by
          intro Y k
          have hsh := congr_fun (Ψ.invMap.shift_eq (0, Y) w trivial) (0, 0)
          have hloc := Ψ.invMap.local_eq _ trivial _ trivial (0, 0)
            (hassemble_left_agree u v Y 0 (by omega) le_rfl)
          have hgood := (hu (modFin n hn Y)).2 k
          have hz0 : z (0, Y) = Ψ.invMap.toFun (padL r b₀ (fun k' : Fin (2 * r + 1) =>
              u (modFin n hn (((modFin n hn Y).val : ℤ) + (k'.val : ℤ) - (r : ℤ))))) (0, 0) := by
            simpa [z, w, shift2] using hsh.symm.trans hloc
          rw [hz0]; exact hgood
        have hcolR_C : ∀ Y : ℤ, (z ((Nstar : ℤ), Y)).2 = c₀ := by
          intro Y
          have hsh := congr_fun (Ψ.invMap.shift_eq (0, Y) w trivial) ((Nstar : ℤ), 0)
          have hloc := Ψ.invMap.local_eq _ trivial _ trivial ((Nstar : ℤ), 0)
            (hassemble_right_agree u v Y (Nstar : ℤ) le_rfl (by omega))
          have hgood := (hv (modFin n hn Y)).1
          have hzN : z ((Nstar : ℤ), Y) = Ψ.invMap.toFun (padR r b₀ (fun k' : Fin (2 * r + 1) =>
              v (modFin n hn (((modFin n hn Y).val : ℤ) + (k'.val : ℤ) - (r : ℤ))))) ((Nstar : ℤ), 0) := by
            simpa [z, w, shift2] using hsh.symm.trans hloc
          rw [hzN]; exact hgood
        have hcolR_X : ∀ Y : ℤ, ∀ (i : Fin a) (k : Fin b),
            (z ((Nstar : ℤ), Y)).1 (i, k) = if i.val = 0 then (β (modFin n hn Y) k, 0, ⟨0, MMax_pos⟩) else defaultSymX := by
          intro Y i k
          have hsh := congr_fun (Ψ.invMap.shift_eq (0, Y) w trivial) ((Nstar : ℤ), 0)
          have hloc := Ψ.invMap.local_eq _ trivial _ trivial ((Nstar : ℤ), 0)
            (hassemble_right_agree u v Y (Nstar : ℤ) le_rfl (by omega))
          have hgood := (hv (modFin n hn Y)).2.1 i k
          have hzN : z ((Nstar : ℤ), Y) = Ψ.invMap.toFun (padR r b₀ (fun k' : Fin (2 * r + 1) =>
              v (modFin n hn (((modFin n hn Y).val : ℤ) + (k'.val : ℤ) - (r : ℤ))))) ((Nstar : ℤ), 0) := by
            simpa [z, w, shift2] using hsh.symm.trans hloc
          rw [hzN]; exact hgood
        have hallL : ∀ X < 0, ∀ Y, z (X, Y) = (fun _ => defaultSymX, c₀) := by
          intro X hX Y
          by_cases h : X < -2 * (r : ℤ)
          · exact hfarL X h Y
          · exact hnearL X Y (by omega) hX
        have hallR : ∀ X > (Nstar : ℤ), ∀ Y, z (X, Y) = (fun _ => defaultSymX, c₀) := by
          intro X hX Y
          by_cases h : X > (Nstar : ℤ) + 2 * (r : ℤ)
          · exact hfarR X h Y
          · exact hnearR X Y hX (by omega)
        ⟨z, hzMem, hzPer,
         fun I hI J => congr_arg Prod.snd (hallL I hI J),
         fun I hI J => by
           by_cases hEq : I = (Nstar : ℤ)
           · subst hEq; exact hcolR_C J
           · exact congr_arg Prod.snd (hallR I (by omega) J),
         fun i hi j => by
           rw [block2_symm_apply]
           have hdiv : i / (a : ℤ) < 0 := Int.ediv_lt_of_lt_mul (by exact_mod_cast ha) (by omega)
           exact congr_fun (congr_arg Prod.fst (hallL _ hdiv _)) _,
         fun i hi j => by
           rw [block2_symm_apply]
           have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
           have hm_eq : ((a * Nstar : ℕ) : ℤ) = (a : ℤ) * (Nstar : ℤ) := by push_cast; rfl
           have hdiv_ge : (Nstar : ℤ) ≤ i / (a : ℤ) := by
             have : (Nstar : ℤ) * (a : ℤ) ≤ i := by rw [hm_eq] at hi; linarith
             have := Int.ediv_le_ediv ha0 this
             rwa [Int.mul_ediv_cancel _ (ne_of_gt ha0)] at this
           by_cases hEq : i / (a : ℤ) = (Nstar : ℤ)
           · rw [hEq]
             have hrem_pos : (i % (a : ℤ)).toNat ≠ 0 := by
               have hdivmod := Int.mul_ediv_add_emod i a
               rw [hEq] at hdivmod
               have h0 := Int.emod_nonneg i (ne_of_gt ha0)
               rw [hm_eq] at hi
               have hrem_gt : 0 < i % (a : ℤ) := by linarith
               omega
             rw [hcolR_X _ _ _, if_neg hrem_pos]
           · exact congr_fun (congr_arg Prod.fst (hallR _ (lt_of_le_of_ne hdiv_ge (Ne.symm hEq)) _)) _,
         fun j => by
           rw [block2_symm_apply]
           have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
           have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
           have hdiv : ((a * Nstar : ℕ) : ℤ) / (a : ℤ) = (Nstar : ℤ) := by
             push_cast; rw [mul_comm, Int.mul_ediv_cancel _ (ne_of_gt ha0)]
           have hmod : ((a * Nstar : ℕ) : ℤ) % (a : ℤ) = 0 := by
             push_cast; rw [Int.mul_emod_right]
           rw [hdiv]
           have h0 : (((a * Nstar : ℕ) : ℤ) % (a : ℤ)).toNat = 0 := by rw [hmod]; rfl
           rw [hcolR_X _ _ _, if_pos h0]
           have hj_eq : j = (b : ℤ) * (j / (b : ℤ)) + ((j % (b : ℤ)).toNat : ℤ) := by
             rw [Int.toNat_of_nonneg (Int.emod_nonneg j (ne_of_gt hb0))]
             exact (Int.mul_ediv_add_emod j b).symm
           have hfw : β (modFin n hn (j / (b : ℤ)))
               ⟨(j % (b : ℤ)).toNat, by
                 have h1 := Int.emod_nonneg j (ne_of_gt hb0)
                 have h2 := Int.emod_lt_of_pos j hb0; omega⟩ =
               flatWord hb β (modFin (b * n) (Nat.mul_pos hb hn) j) := by
             conv_rhs => rw [hj_eq]
             exact (flatWord_block hb hn β (j / (b : ℤ)) _).symm
           dsimp only
           rw [hfw],
         fun j => by
           rw [block2_symm_apply]
           have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
           have h0 : (0 : ℤ) / (a : ℤ) = 0 := Int.zero_ediv _
           rw [h0]
           have hfin0 : (⟨((0 : ℤ) % (a : ℤ)).toNat, by
               have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
               have h1 := Int.emod_nonneg 0 (ne_of_gt ha0)
               have h2 := Int.emod_lt_of_pos 0 ha0
               omega⟩ : Fin a) = ⟨0, ha⟩ := by ext; simp
           rw [hfin0, hcolL]
           have hj_eq : j = (b : ℤ) * (j / (b : ℤ)) + ((j % (b : ℤ)).toNat : ℤ) := by
             rw [Int.toNat_of_nonneg (Int.emod_nonneg j (ne_of_gt hb0))]
             exact (Int.mul_ediv_add_emod j b).symm
           conv_rhs => rw [hj_eq]
           exact (flatWord_block hb hn α (j / (b : ℤ)) _).symm⟩
      left_inv := fun ⟨z, hz⟩ => by
        obtain ⟨hzMem, hzPer, hzClo, hzChi, hxlo, hxhi, hxm, hx0⟩ := hz
        apply Subtype.ext
        dsimp only
        rw [hw_assemble_of_strip ⟨z, hzMem, hzPer, hzClo, hzChi, hxlo, hxhi, hxm, hx0⟩]
        exact Ψ.left_inv z hzMem
      right_inv := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ => by
        have hr_inv_eq := Ψ.right_inv (assembleB u v) trivial
        apply Prod.ext <;> apply Subtype.ext <;> funext j c
        · dsimp only
          rw [hr_inv_eq]
          have hL : -(r : ℤ) ≤ (c.val : ℤ) - (r : ℤ) ∧ (c.val : ℤ) - (r : ℤ) ≤ (r : ℤ) := by
            have := c.isLt; constructor <;> omega
          dsimp only [assembleB]
          split_ifs
          have hj : modFin n hn (j.val : ℤ) = j := by rw [modFin_nat]; ext; exact Nat.mod_eq_of_lt j.isLt
          have hc : (⟨((c.val : ℤ) - (r : ℤ) + (r : ℤ)).toNat, by omega⟩ : Fin (2 * r + 1)) = c := by
            ext; simp only [sub_add_cancel, Int.toNat_natCast]
          rw [hj, hc]
        · dsimp only
          rw [hr_inv_eq]
          have hL : ¬ (-(r : ℤ) ≤ (c.val : ℤ) + (r : ℤ) + 1 ∧ (c.val : ℤ) + (r : ℤ) + 1 ≤ (r : ℤ)) := by omega
          have hR : (r : ℤ) + 1 ≤ (c.val : ℤ) + (r : ℤ) + 1 ∧ (c.val : ℤ) + (r : ℤ) + 1 ≤ 3 * (r : ℤ) + 1 := by
            have := c.isLt; constructor <;> omega
          dsimp only [assembleB]
          split_ifs
          have hj : modFin n hn (j.val : ℤ) = j := by rw [modFin_nat]; ext; exact Nat.mod_eq_of_lt j.isLt
          have hc : (⟨((c.val : ℤ) + (r : ℤ) + 1 - ((r : ℤ) + 1)).toNat, by omega⟩ : Fin (2 * r + 1)) = c := by
            apply Fin.ext
            dsimp only
            have : (c.val : ℤ) + (r : ℤ) + 1 - ((r : ℤ) + 1) = (c.val : ℤ) := by ring
            rw [this, Int.toNat_natCast]
          rw [hj, hc] }

private lemma no_trace_splitting_from_block_count
    {b : ℕ} (hb : 0 < b) {V : Type*} [Fintype V] [DecidableEq V]
    (PL QR : (Fin b → Fin 4) → Matrix V V ℕ)
    (cBase : ℚ) (hcBase_pos : 0 < cBase)
    (hcountQ : ∀ {n : ℕ} (hn : 0 < n) (α β : Fin n → (Fin b → Fin 4)),
      cBase ^ n * (ZCount (b * n) (flatWord hb α) (flatWord hb β) : ℚ) =
        ((Matrix.trace (matProdFin (fun j : Fin n => PL (α j))) : ℕ) : ℚ) *
        ((Matrix.trace (matProdFin (fun j : Fin n => QR (β j))) : ℕ) : ℚ)) :
    False := by
  let eIdx := Fintype.equivFin V
  let d := Fintype.card V
  let cScale : ℚ := cBase * (LVal : ℚ) ^ (2 * b)
  have hcScale_pos : 0 < cScale := by
    have hL : (0 : ℚ) < LVal := by exact_mod_cast LVal_pos
    dsimp [cScale]; positivity
  let PLQ (w : Fin b → Fin 4) : Matrix (Fin d) (Fin d) ℚ :=
    (1 / cScale) • Matrix.reindex eIdx eIdx ((PL w).map (Nat.cast : ℕ → ℚ))
  let QRQ (w : Fin b → Fin 4) : Matrix (Fin d) (Fin d) ℚ :=
    Matrix.reindex eIdx eIdx ((QR w).map (Nat.cast : ℕ → ℚ))
  let wordA (s : Fin 4) : Fin b → Fin 4 := fun k => if k.val = 0 then s else 0
  let wordB (s : Fin 4) : Fin b → Fin 4 := fun k => if k.val = 0 then s else 0
  let uA : Quat := (aElem 0) ^ (b - 1)
  let uB : Quat := (bElem 0) ^ (b - 1)
  have huA_ne : uA ≠ 0 := pow_ne_zero _ (aElem_ne_zero 0)
  have huB_ne : uB ≠ 0 := pow_ne_zero _ (bElem_ne_zero 0)
  have hwordA_prod : ∀ s : Fin 4,
      (List.ofFn (fun k : Fin b => aElem (wordA s k))).prod = aElem s * uA := by
    intro s
    cases b with
    | zero => omega
    | succ b' =>
      rw [List.ofFn_succ, List.prod_cons]
      have h0 : wordA s 0 = s := by simp [wordA]
      rw [h0]; congr 1
      have htail : (fun i : Fin b' => aElem (wordA s i.succ)) = fun _ => aElem 0 := by
        funext i; simp [wordA]
      rw [htail, List.ofFn_const, List.prod_replicate]; rfl
  have hwordB_prod : ∀ s : Fin 4,
      (List.ofFn (fun k : Fin b => bElem (wordB s k))).reverse.prod = uB * bElem s := by
    intro s
    cases b with
    | zero => omega
    | succ b' =>
      rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
      have h0 : wordB s 0 = s := by simp [wordB]
      rw [h0]; congr 1
      have htail : (fun i : Fin b' => bElem (wordB s i.succ)) = fun _ => bElem 0 := by
        funext i; simp [wordB]
      rw [htail, List.ofFn_const, List.reverse_replicate, List.prod_replicate]; rfl
  have hbase_eq : ∀ {n : ℕ} (hn : 0 < n) (ss ts : Fin n → Fin 4),
      Matrix.trace ((List.ofFn (fun j => PLQ (wordA (ss j)))).prod) *
      Matrix.trace ((List.ofFn (fun j => QRQ (wordB (ts j)))).prod) =
      trd (List.ofFn (fun j => aElem (ss j) * uA)).prod *
      trd (List.ofFn (fun j => uB * bElem (ts j))).reverse.prod := by
    intro n hn ss ts
    let α : Fin n → (Fin b → Fin 4) := fun j => wordA (ss j)
    let β : Fin n → (Fin b → Fin 4) := fun j => wordB (ts j)
    have hcnt := hcountQ hn α β
    rw [ZCount_cast (Nat.mul_pos hb hn), listProd_aElem_flatWord hb α, listProd_bElem_flatWord_rev hb β] at hcnt
    have hA : (List.ofFn (fun i : Fin n => (List.ofFn (fun k : Fin b => aElem (α i k))).prod)) =
        List.ofFn (fun i : Fin n => aElem (ss i) * uA) := by
      congr 1; funext i; exact hwordA_prod (ss i)
    have hB : (List.ofFn (fun i : Fin n => (List.ofFn (fun k : Fin b => bElem (β i k))).reverse.prod)) =
        List.ofFn (fun i : Fin n => uB * bElem (ts i)) := by
      congr 1; funext i; exact hwordB_prod (ts i)
    rw [hA, hB] at hcnt
    have hreind : ∀ {k : ℕ} (f : Fin k → Matrix V V ℕ),
        matProdFin (fun j : Fin k => Matrix.reindex eIdx eIdx ((f j).map (Nat.cast : ℕ → ℚ))) =
          Matrix.reindex eIdx eIdx ((matProdFin f).map (Nat.cast : ℕ → ℚ)) := by
      intro k
      induction k with
      | zero => intro f; ext i j; simp [matProdFin, Matrix.one_apply]
      | succ k ih =>
        intro f
        rw [matProdFin, ih, matProdFin]
        ext i j
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
          Nat.cast_sum, Nat.cast_mul]
        exact Fintype.sum_equiv eIdx.symm _ _ (fun _ => rfl)
    have hreindS : ∀ {k : ℕ} (f : Fin k → Matrix V V ℕ),
        matProdFin (fun j : Fin k => (1 / cScale) • Matrix.reindex eIdx eIdx ((f j).map (Nat.cast : ℕ → ℚ))) =
          (1 / cScale) ^ k • Matrix.reindex eIdx eIdx ((matProdFin f).map (Nat.cast : ℕ → ℚ)) := by
      intro k
      induction k with
      | zero => intro f; ext i j; simp [matProdFin, Matrix.one_apply]
      | succ k ih =>
        intro f
        rw [matProdFin, ih, matProdFin, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ]
        congr 1
        ext i j
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
          Nat.cast_sum, Nat.cast_mul]
        exact Fintype.sum_equiv eIdx.symm _ _ (fun _ => rfl)
    have htrP : Matrix.trace (List.ofFn (fun j : Fin n => PLQ (α j))).prod =
        (1 / cScale) ^ n * ((Matrix.trace (matProdFin (fun j : Fin n => PL (α j))) : ℕ) : ℚ) := by
      rw [← matProdFin_eq_listProd]
      change Matrix.trace (matProdFin (fun j : Fin n => (1 / cScale) • Matrix.reindex eIdx eIdx ((PL (α j)).map (Nat.cast : ℕ → ℚ)))) = _
      rw [hreindS, Matrix.trace_smul, smul_eq_mul]
      congr 1
      simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.map_apply, Nat.cast_sum]
      exact Fintype.sum_equiv eIdx.symm _ _ (fun _ => rfl)
    have htrQ : Matrix.trace (List.ofFn (fun j : Fin n => QRQ (β j))).prod =
        ((Matrix.trace (matProdFin (fun j : Fin n => QR (β j))) : ℕ) : ℚ) := by
      rw [← matProdFin_eq_listProd]
      change Matrix.trace (matProdFin (fun j : Fin n => Matrix.reindex eIdx eIdx ((QR (β j)).map (Nat.cast : ℕ → ℚ)))) = _
      rw [hreind]
      simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.map_apply, Nat.cast_sum]
      exact Fintype.sum_equiv eIdx.symm _ _ (fun _ => rfl)
    rw [htrP, htrQ, mul_assoc, ← hcnt]
    have hcPow : cScale ^ n = cBase ^ n * (LVal : ℚ) ^ (2 * (b * n)) := by
      dsimp [cScale]
      rw [mul_pow, ← pow_mul]
      have e2 : 2 * b * n = 2 * (b * n) := by ring
      rw [e2]
    have hcancel : (1 / cScale) ^ n * cScale ^ n = 1 := by
      rw [← mul_pow, one_div_mul_cancel (ne_of_gt hcScale_pos), one_pow]
    set t1 := trd (List.ofFn fun i => aElem (ss i) * uA).prod
    set t2 := trd (List.ofFn fun i => uB * bElem (ts i)).reverse.prod
    calc (1 / cScale) ^ n * (cBase ^ n * ((LVal : ℚ) ^ (2 * (b * n)) * t1 * t2))
        = ((1 / cScale) ^ n * (cBase ^ n * (LVal : ℚ) ^ (2 * (b * n)))) * (t1 * t2) := by ring
      _ = ((1 / cScale) ^ n * cScale ^ n) * (t1 * t2) := by rw [← hcPow]
      _ = t1 * t2 := by rw [hcancel, one_mul]
  let bCoordsLin (s : Fin 4) : Quat →ₗ[ℚ] ℚ :=
    { toFun := fun x => bCoords x s
      map_add' := fun x y => by simp [bCoords]; ring
      map_smul' := fun q x => by simp [bCoords]; ring }
  let P_lin : Quat →ₗ[ℚ] Matrix (Fin d) (Fin d) ℚ :=
    { toFun := fun x => ∑ s : Fin 4, coords hVal (x * uA⁻¹) s • PLQ (wordA s)
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [add_mul, show coords hVal (x * uA⁻¹ + y * uA⁻¹) s =
            coordsLin hVal s (x * uA⁻¹ + y * uA⁻¹) from rfl, map_add, add_smul]
        rfl
      map_smul' := fun q x => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Algebra.smul_mul_assoc, show coords hVal (q • (x * uA⁻¹)) s =
            q * coords hVal (x * uA⁻¹) s from map_smul (coordsLin hVal s) q (x * uA⁻¹), mul_smul]
        rfl }
  let Q_lin : Quat →ₗ[ℚ] Matrix (Fin d) (Fin d) ℚ :=
    { toFun := fun y => ∑ s : Fin 4, bCoords (uB⁻¹ * y) s • QRQ (wordB s)
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_add, show bCoords (uB⁻¹ * x + uB⁻¹ * y) s =
            bCoordsLin s (uB⁻¹ * x + uB⁻¹ * y) from rfl, map_add, add_smul]
        rfl
      map_smul' := fun q x => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Algebra.mul_smul_comm, show bCoords (q • (uB⁻¹ * x)) s =
            q * bCoords (uB⁻¹ * x) s from map_smul (bCoordsLin s) q (uB⁻¹ * x), mul_smul]
        rfl }
  have hdecomP : ∀ x : Quat, x = ∑ s : Fin 4, coords hVal (x * uA⁻¹) s • (aElem s * uA) := by
    intro x
    have h1 := eq_sum_aElem (x * uA⁻¹)
    calc x = (x * uA⁻¹) * uA := by rw [mul_assoc, inv_mul_cancel₀ huA_ne, mul_one]
      _ = (∑ s : Fin 4, coords hVal (x * uA⁻¹) s • aElem s) * uA := by rw [← h1]
      _ = ∑ s : Fin 4, coords hVal (x * uA⁻¹) s • (aElem s * uA) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => Algebra.smul_mul_assoc _ _ _
  have hdecomQ : ∀ y : Quat, y = ∑ s : Fin 4, bCoords (uB⁻¹ * y) s • (uB * bElem s) := by
    intro y
    have h1 := eq_sum_bElem (uB⁻¹ * y)
    calc y = uB * (uB⁻¹ * y) := by rw [← mul_assoc, mul_inv_cancel₀ huB_ne, one_mul]
      _ = uB * (∑ s : Fin 4, bCoords (uB⁻¹ * y) s • bElem s) := by rw [← h1]
      _ = ∑ s : Fin 4, bCoords (uB⁻¹ * y) s • (uB * bElem s) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => Algebra.mul_smul_comm _ _ _
  have hmultilin : ∀ (xs ys : List Quat), xs ≠ [] → xs.length = ys.length →
      Matrix.trace (xs.map P_lin).prod * Matrix.trace (ys.map Q_lin).prod =
        trd xs.prod * trd ys.reverse.prod := by
    intro xs ys hne hlen
    let n := xs.length
    have hn : 0 < n := List.length_pos_of_ne_nil hne
    let xf : Fin n → Quat := fun j => xs[j.val]
    let yf : Fin n → Quat := fun j => ys[j.val]'(by omega)
    have hxs_eq : xs = List.ofFn xf := (List.ofFn_getElem (xs := xs)).symm
    have hys_eq : ys = List.ofFn yf := by
      apply List.ext_getElem
      · simp [n, hlen]
      · intro i hi _; simp [yf]
    have hexpP : ∀ {k : ℕ} (f : Fin k → Quat),
        (List.ofFn (fun j => P_lin (f j))).prod =
          ∑ ss : Fin k → Fin 4,
            (∏ j : Fin k, coords hVal (f j * uA⁻¹) (ss j)) •
              (List.ofFn (fun j => PLQ (wordA (ss j)))).prod := by
      intro k
      induction k with
      | zero => intro f; simp
      | succ k ih =>
        intro f
        rw [List.ofFn_succ, List.prod_cons, ih]
        change (∑ s : Fin 4, coords hVal (f 0 * uA⁻¹) s • PLQ (wordA s)) * _ = _
        rw [Matrix.sum_mul]
        simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        let e : (Fin 4 × (Fin k → Fin 4)) ≃ (Fin (k + 1) → Fin 4) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun g => (g 0, fun i => g i.succ)
            left_inv := fun ⟨s, g⟩ => by ext <;> simp
            right_inv := fun g => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv e _ _ ?_
        intro ⟨s, g⟩
        rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
        simp [e]
    have hexpQ : ∀ {k : ℕ} (f : Fin k → Quat),
        (List.ofFn (fun j => Q_lin (f j))).prod =
          ∑ ts : Fin k → Fin 4,
            (∏ j : Fin k, bCoords (uB⁻¹ * f j) (ts j)) •
              (List.ofFn (fun j => QRQ (wordB (ts j)))).prod := by
      intro k
      induction k with
      | zero => intro f; simp
      | succ k ih =>
        intro f
        rw [List.ofFn_succ, List.prod_cons, ih]
        change (∑ t : Fin 4, bCoords (uB⁻¹ * f 0) t • QRQ (wordB t)) * _ = _
        rw [Matrix.sum_mul]
        simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        let e : (Fin 4 × (Fin k → Fin 4)) ≃ (Fin (k + 1) → Fin 4) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun g => (g 0, fun i => g i.succ)
            left_inv := fun ⟨s, g⟩ => by ext <;> simp
            right_inv := fun g => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv e _ _ ?_
        intro ⟨t, g⟩
        rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
        simp [e]
    have hexpA : ∀ {k : ℕ} (f : Fin k → Quat),
        (List.ofFn f).prod =
          ∑ ss : Fin k → Fin 4,
            (∏ j : Fin k, coords hVal (f j * uA⁻¹) (ss j)) •
              (List.ofFn (fun j => aElem (ss j) * uA)).prod := by
      intro k
      induction k with
      | zero => intro f; simp
      | succ k ih =>
        intro f
        rw [List.ofFn_succ, List.prod_cons, ih]
        conv_lhs => rw [hdecomP (f 0)]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        let e : (Fin 4 × (Fin k → Fin 4)) ≃ (Fin (k + 1) → Fin 4) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun g => (g 0, fun i => g i.succ)
            left_inv := fun ⟨s, g⟩ => by ext <;> simp
            right_inv := fun g => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv e _ _ ?_
        intro ⟨s, g⟩
        rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
        simp [e]
    have hexpB : ∀ {k : ℕ} (f : Fin k → Quat),
        (List.ofFn f).reverse.prod =
          ∑ ts : Fin k → Fin 4,
            (∏ j : Fin k, bCoords (uB⁻¹ * f j) (ts j)) •
              (List.ofFn (fun j => uB * bElem (ts j))).reverse.prod := by
      intro k
      induction k with
      | zero => intro f; simp
      | succ k ih =>
        intro f
        rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton, ih]
        conv_lhs => rw [hdecomQ (f 0)]
        rw [Finset.mul_sum]
        simp_rw [Finset.sum_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        let e : (Fin 4 × (Fin k → Fin 4)) ≃ (Fin (k + 1) → Fin 4) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun g => (g 0, fun i => g i.succ)
            left_inv := fun ⟨t, g⟩ => by ext <;> simp
            right_inv := fun g => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv e _ _ ?_
        intro ⟨t, g⟩
        rw [Fin.prod_univ_succ, List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
        simp [e, mul_comm]
    rw [hxs_eq, hys_eq]
    have hmp : (List.ofFn xf).map P_lin = List.ofFn (fun j => P_lin (xf j)) := by
      rw [List.map_ofFn]; rfl
    have hmq : (List.ofFn yf).map Q_lin = List.ofFn (fun j => Q_lin (yf j)) := by
      rw [List.map_ofFn]; rfl
    rw [hmp, hmq, hexpP xf, hexpQ yf, hexpA xf, hexpB yf]
    rw [Matrix.trace_sum, Matrix.trace_sum]
    have htrd_sum : ∀ {ι : Type} [Fintype ι] (g : ι → Quat), trd (∑ i, g i) = ∑ i, trd (g i) :=
      fun g => map_sum trdLin g Finset.univ
    have htrd_smul : ∀ (q : ℚ) (x : Quat), trd (q • x) = q * trd x :=
      fun q x => map_smul trdLin q x
    rw [htrd_sum, htrd_sum]
    simp_rw [Matrix.trace_smul, smul_eq_mul, htrd_smul]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ss _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ts _ => ?_
    have hb_eq := hbase_eq hn ss ts
    calc (∏ j, coords hVal (xf j * uA⁻¹) (ss j)) *
            Matrix.trace (List.ofFn fun j => PLQ (wordA (ss j))).prod *
          ((∏ j, bCoords (uB⁻¹ * yf j) (ts j)) *
            Matrix.trace (List.ofFn fun j => QRQ (wordB (ts j))).prod)
        = (∏ j, coords hVal (xf j * uA⁻¹) (ss j)) * (∏ j, bCoords (uB⁻¹ * yf j) (ts j)) *
          (Matrix.trace (List.ofFn fun j => PLQ (wordA (ss j))).prod *
           Matrix.trace (List.ofFn fun j => QRQ (wordB (ts j))).prod) := by ring
      _ = (∏ j, coords hVal (xf j * uA⁻¹) (ss j)) * (∏ j, bCoords (uB⁻¹ * yf j) (ts j)) *
          (trd (List.ofFn fun j => aElem (ss j) * uA).prod *
           trd (List.ofFn fun j => uB * bElem (ts j)).reverse.prod) := by rw [hb_eq]
      _ = (∏ j, coords hVal (xf j * uA⁻¹) (ss j)) * trd (List.ofFn fun j => aElem (ss j) * uA).prod *
          ((∏ j, bCoords (uB⁻¹ * yf j) (ts j)) * trd (List.ofFn fun j => uB * bElem (ts j)).reverse.prod) := by ring
  exact no_trace_splitting P_lin Q_lin hmultilin

/-- Main theorem of Section 4: `X^{[a,b]} × ℱ_C` is not conjugate to any full shift `ℱ_B`. -/
theorem no_conj_fullShift
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (C B : Type*) [Fintype C] [Nonempty C] [Fintype B] [Nonempty B]
    (Ψ : Conj2 (ProdShift2 (BlockShift2 a b ha hb ShiftX) (FullShift2 C)) (FullShift2 B)) :
    False := by
  classical
  obtain ⟨c₀⟩ := ‹Nonempty C›
  let r : ℕ := max Ψ.toMap.radius Ψ.invMap.radius
  let Nstar : ℕ := 2 * r + 1
  have hNstar : 0 < Nstar := Nat.succ_pos _
  let b₀ : B := Ψ.toMap.toFun (fun _ => (fun _ => defaultSymX, c₀)) (0, 0)
  let PL := stripTransferMat r (GoodL ha hb Ψ r c₀ b₀)
  let QR := stripTransferMat r (GoodR ha hb Ψ r c₀ b₀)
  let cBase : ℚ := (Fintype.card C : ℚ) ^ Nstar * (lambdaVal : ℚ) ^ (b * (a * Nstar - 1))
  have hcBase_pos : 0 < cBase := by
    have hC : (0 : ℚ) < Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
    have hlam : (0 : ℚ) < lambdaVal := by exact_mod_cast lambdaVal_pos
    dsimp [cBase]; positivity
  refine no_trace_splitting_from_block_count hb PL QR cBase hcBase_pos ?_
  intro n hn α β
  obtain ⟨eFine, hcardFine⟩ := card_stripType_eq_fine ha hb hNstar hn c₀ α β
  let eBands := strip_equiv_bands ha hb hn c₀ Ψ α β
  have hnat : Fintype.card C ^ (Nstar * n) * lambdaVal ^ (b * n * (a * Nstar - 1)) *
        ZCount (b * n) (flatWord hb α) (flatWord hb β) =
      Matrix.trace (matProdFin (fun j : Fin n => PL (α j))) *
      Matrix.trace (matProdFin (fun j : Fin n => QR (β j))) := by
    rw [← hcardFine, Fintype.card_congr (eFine.symm.trans eBands), Fintype.card_prod]
    have hL := trace_stripTransferMat_eq_card r (GoodL ha hb Ψ r c₀ b₀) hn α
    have hR := trace_stripTransferMat_eq_card r (GoodR ha hb Ψ r c₀ b₀) hn β
    convert congr_arg₂ (· * ·) hL.symm hR.symm
  have hq := congr_arg (Nat.cast : ℕ → ℚ) hnat
  push_cast at hq
  rw [← hq]
  dsimp only [cBase]
  rw [mul_pow, ← pow_mul, ← pow_mul]
  have e1 : b * (a * Nstar - 1) * n = b * n * (a * Nstar - 1) := by ring
  rw [e1]

end RevCA

-- ===== RevCA.CA3D =====
namespace RevCA

/-! ## Section 5: The 3D reversible cellular automaton and non-local-reversibility -/

/-! ### Part 1: 3D configurations, shifts, reversible CAs, and 3D blocking -/

abbrev Config3 (A : Type*) := (ℤ × ℤ × ℤ) → A

def shift3 {A : Type*} (v : ℤ × ℤ × ℤ) (c : Config3 A) : Config3 A :=
  fun p => c (p.1 + v.1, p.2.1 + v.2.1, p.2.2 + v.2.2)

@[simp] lemma shift3_apply {A : Type*} (v p : ℤ × ℤ × ℤ) (c : Config3 A) :
    shift3 v c p = c (p.1 + v.1, p.2.1 + v.2.1, p.2.2 + v.2.2) := rfl

lemma shift3_add {A : Type*} (v w : ℤ × ℤ × ℤ) (c : Config3 A) :
    shift3 v (shift3 w c) = shift3 (v.1 + w.1, v.2.1 + w.2.1, v.2.2 + w.2.2) c := by
  ext ⟨x, y, z⟩; simp [shift3, add_assoc]

def AgreeOnBox3 {A : Type*} (rxy rz : ℕ) (p : ℤ × ℤ × ℤ) (c₁ c₂ : Config3 A) : Prop :=
  ∀ dx dy dz : ℤ, |dx| ≤ rxy → |dy| ≤ rxy → |dz| ≤ rz →
    c₁ (p.1 + dx, p.2.1 + dy, p.2.2 + dz) = c₂ (p.1 + dx, p.2.1 + dy, p.2.2 + dz)

lemma agreeOnBox3_mono {A : Type*} {rxy₁ rxy₂ rz₁ rz₂ : ℕ}
    (hxy : rxy₁ ≤ rxy₂) (hz : rz₁ ≤ rz₂) {p : ℤ × ℤ × ℤ} {c₁ c₂ : Config3 A}
    (ha : AgreeOnBox3 rxy₂ rz₂ p c₁ c₂) : AgreeOnBox3 rxy₁ rz₁ p c₁ c₂ :=
  fun dx dy dz hdx hdy hdz =>
    ha dx dy dz (le_trans hdx (by exact_mod_cast hxy))
      (le_trans hdy (by exact_mod_cast hxy))
      (le_trans hdz (by exact_mod_cast hz))

/-- A 3D cellular automaton (shift-equivariant local map on `A^{ℤ³}`). -/
structure CA3 (A : Type*) where
  toFun : Config3 A → Config3 A
  shift_eq : ∀ v c, toFun (shift3 v c) = shift3 v (toFun c)
  xyRadius : ℕ
  zRadius : ℕ
  local_eq : ∀ c₁ c₂ p, AgreeOnBox3 xyRadius zRadius p c₁ c₂ → toFun c₁ p = toFun c₂ p

/-- A 3D reversible cellular automaton (bijective 3D CA whose inverse is also a 3D CA). -/
structure RevCA3 (A : Type*) where
  toCA : CA3 A
  invCA : CA3 A
  left_inv : ∀ c, invCA.toFun (toCA.toFun c) = c
  right_inv : ∀ c, toCA.toFun (invCA.toFun c) = c

namespace CA3

def id (A : Type*) : CA3 A where
  toFun c := c
  shift_eq _ _ := rfl
  xyRadius := 0
  zRadius := 0
  local_eq _ _ _ h := by simpa using h 0 0 0 (by simp) (by simp) (by simp)

def comp {A : Type*} (g f : CA3 A) : CA3 A where
  toFun c := g.toFun (f.toFun c)
  shift_eq v c := by rw [f.shift_eq v c, g.shift_eq v (f.toFun c)]
  xyRadius := f.xyRadius + g.xyRadius
  zRadius := f.zRadius + g.zRadius
  local_eq c₁ c₂ p h := by
    apply g.local_eq _ _ p
    intro dx dy dz hdx hdy hdz
    apply f.local_eq c₁ c₂ (p.1 + dx, p.2.1 + dy, p.2.2 + dz)
    intro ex ey ez hex hey hez
    have h1 := h (dx + ex) (dy + ey) (dz + ez)
      (by have := abs_add_le dx ex; push_cast; linarith)
      (by have := abs_add_le dy ey; push_cast; linarith)
      (by have := abs_add_le dz ez; push_cast; linarith)
    simpa [add_assoc] using h1

end CA3

namespace RevCA3

def zBound {A : Type*} (G : RevCA3 A) (r : ℕ) : Prop :=
  G.toCA.zRadius ≤ r ∧ G.invCA.zRadius ≤ r

def id (A : Type*) : RevCA3 A where
  toCA := CA3.id A
  invCA := CA3.id A
  left_inv _ := rfl
  right_inv _ := rfl

def comp {A : Type*} (G₂ G₁ : RevCA3 A) : RevCA3 A where
  toCA := G₂.toCA.comp G₁.toCA
  invCA := G₁.invCA.comp G₂.invCA
  left_inv c := by simp only [CA3.comp]; rw [G₂.left_inv, G₁.left_inv]
  right_inv c := by simp only [CA3.comp]; rw [G₁.right_inv, G₂.right_inv]

lemma zBound_comp {A : Type*} {G₁ G₂ : RevCA3 A} {r s : ℕ}
    (h₁ : G₁.zBound r) (h₂ : G₂.zBound s) : (G₂.comp G₁).zBound (r + s) :=
  ⟨by dsimp [zBound, comp, CA3.comp] at h₁ h₂ ⊢; omega,
   by dsimp [zBound, comp, CA3.comp] at h₁ h₂ ⊢; omega⟩

def listComp {A : Type*} : List (RevCA3 A) → RevCA3 A
  | [] => RevCA3.id A
  | G :: Gs => G.comp (listComp Gs)

end RevCA3

/-! ### 3D spatial blocking `block3` -/

lemma ediv_diff_bound3 {a r : ℕ} (ha : 0 < a) (x dx : ℤ) (i : Fin a) (hdx : |dx| ≤ r) :
    |((a : ℤ) * x + (i : ℤ) + dx) / (a : ℤ) - x| ≤ (r + 1 : ℕ) := by
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
  have hi0 : (0 : ℤ) ≤ i := by exact_mod_cast Nat.zero_le i.val
  have hi1 : (i : ℤ) < a := by exact_mod_cast i.isLt
  have hrew : ((a : ℤ) * x + (i : ℤ) + dx) / (a : ℤ) - x = ((i : ℤ) + dx) / (a : ℤ) := by
    have : (a : ℤ) * x + (i : ℤ) + dx = (a : ℤ) * x + ((i : ℤ) + dx) := by ring
    rw [this, Int.mul_add_ediv_left x ((i : ℤ) + dx) (ne_of_gt ha0)]
    ring
  rw [hrew, abs_le]
  have hdx1 : -(r : ℤ) ≤ dx := (abs_le.mp hdx).1
  have hdx2 : dx ≤ (r : ℤ) := (abs_le.mp hdx).2
  constructor
  · have hlo : -((r + 1 : ℕ) : ℤ) * (a : ℤ) ≤ (i : ℤ) + dx := by push_cast; nlinarith
    have := Int.ediv_le_ediv ha0 hlo
    rwa [Int.mul_ediv_cancel _ (ne_of_gt ha0)] at this
  · have hhi : (i : ℤ) + dx < ((r + 1 : ℕ) : ℤ) * (a : ℤ) + (a : ℤ) := by push_cast; nlinarith
    have : ((i : ℤ) + dx) / (a : ℤ) < ((r + 1 : ℕ) : ℤ) + 1 := by
      rw [Int.ediv_lt_iff_lt_mul ha0]; linarith
    omega

def block3 {A : Type*} (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀) :
    Config3 A ≃ Config3 (Fin a × Fin b × Fin c₀ → A) where
  toFun c p ijk :=
    c ((a : ℤ) * p.1 + (ijk.1 : ℤ), (b : ℤ) * p.2.1 + (ijk.2.1 : ℤ), (c₀ : ℤ) * p.2.2 + (ijk.2.2 : ℤ))
  invFun C q :=
    C (q.1 / (a : ℤ), q.2.1 / (b : ℤ), q.2.2 / (c₀ : ℤ))
      (⟨(q.1 % (a : ℤ)).toNat, by
          have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
          have h1 := Int.emod_nonneg q.1 (ne_of_gt ha0)
          have h2 := Int.emod_lt_of_pos q.1 ha0; omega⟩,
       ⟨(q.2.1 % (b : ℤ)).toNat, by
          have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
          have h1 := Int.emod_nonneg q.2.1 (ne_of_gt hb0)
          have h2 := Int.emod_lt_of_pos q.2.1 hb0; omega⟩,
       ⟨(q.2.2 % (c₀ : ℤ)).toNat, by
          have hc0 : (0 : ℤ) < c₀ := by exact_mod_cast hc
          have h1 := Int.emod_nonneg q.2.2 (ne_of_gt hc0)
          have h2 := Int.emod_lt_of_pos q.2.2 hc0; omega⟩)
  left_inv c := by
    ext ⟨u, v, w⟩
    have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
    have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
    have hc0 : (0 : ℤ) < c₀ := by exact_mod_cast hc
    have hdu : (a : ℤ) * (u / (a : ℤ)) + ↑(u % (a : ℤ)).toNat = u := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg u (ne_of_gt ha0))]; exact Int.mul_ediv_add_emod u a
    have hdv : (b : ℤ) * (v / (b : ℤ)) + ↑(v % (b : ℤ)).toNat = v := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg v (ne_of_gt hb0))]; exact Int.mul_ediv_add_emod v b
    have hdw : (c₀ : ℤ) * (w / (c₀ : ℤ)) + ↑(w % (c₀ : ℤ)).toNat = w := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg w (ne_of_gt hc0))]; exact Int.mul_ediv_add_emod w c₀
    dsimp only; rw [hdu, hdv, hdw]
  right_inv C := by
    ext ⟨x, y, z⟩ ⟨i, j, k⟩
    dsimp only
    rw [ediv_mul_add_fin ha x i, ediv_mul_add_fin hb y j, ediv_mul_add_fin hc z k]
    congr 1
    apply Prod.ext
    · apply Fin.ext; simp [emod_mul_add_fin ha x i]
    · apply Prod.ext
      · apply Fin.ext; simp [emod_mul_add_fin hb y j]
      · apply Fin.ext; simp [emod_mul_add_fin hc z k]

lemma block3_shift {A : Type*} (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀)
    (v : ℤ × ℤ × ℤ) (c : Config3 A) :
    block3 a b c₀ ha hb hc (shift3 ((a : ℤ) * v.1, (b : ℤ) * v.2.1, (c₀ : ℤ) * v.2.2) c) =
      shift3 v (block3 a b c₀ ha hb hc c) := by
  ext ⟨x, y, z⟩ ⟨i, j, k⟩
  simp only [block3, Equiv.coe_fn_mk, shift3_apply]
  congr 1; apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

lemma block3_symm_shift {A : Type*} (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀)
    (v : ℤ × ℤ × ℤ) (C : Config3 (Fin a × Fin b × Fin c₀ → A)) :
    (block3 a b c₀ ha hb hc).symm (shift3 v C) =
      shift3 ((a : ℤ) * v.1, (b : ℤ) * v.2.1, (c₀ : ℤ) * v.2.2) ((block3 a b c₀ ha hb hc).symm C) := by
  apply (block3 a b c₀ ha hb hc).injective
  rw [Equiv.apply_symm_apply, block3_shift, Equiv.apply_symm_apply]

def CA3.block {A : Type*} (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀) (f : CA3 A) :
    CA3 (Fin a × Fin b × Fin c₀ → A) where
  toFun C := block3 a b c₀ ha hb hc (f.toFun ((block3 a b c₀ ha hb hc).symm C))
  shift_eq v C := by
    rw [block3_symm_shift, f.shift_eq, block3_shift]
  xyRadius := f.xyRadius + 1
  zRadius := f.zRadius + 1
  local_eq C₁ C₂ p h := by
    rcases p with ⟨x, y, z⟩
    funext ⟨i, j, k⟩
    dsimp only [block3, Equiv.coe_fn_mk]
    apply f.local_eq
    intro dx dy dz hdx hdy hdz
    dsimp only [block3, Equiv.coe_fn_symm_mk]
    have hX := ediv_diff_bound3 ha x dx i hdx
    have hY := ediv_diff_bound3 hb y dy j hdy
    have hZ := ediv_diff_bound3 hc z dz k hdz
    have hEq := h
      (((a : ℤ) * x + (i : ℤ) + dx) / (a : ℤ) - x)
      (((b : ℤ) * y + (j : ℤ) + dy) / (b : ℤ) - y)
      (((c₀ : ℤ) * z + (k : ℤ) + dz) / (c₀ : ℤ) - z) hX hY hZ
    have hx' : x + (((a : ℤ) * x + (i : ℤ) + dx) / (a : ℤ) - x) =
        ((a : ℤ) * x + (i : ℤ) + dx) / (a : ℤ) := by ring
    have hy' : y + (((b : ℤ) * y + (j : ℤ) + dy) / (b : ℤ) - y) =
        ((b : ℤ) * y + (j : ℤ) + dy) / (b : ℤ) := by ring
    have hz' : z + (((c₀ : ℤ) * z + (k : ℤ) + dz) / (c₀ : ℤ) - z) =
        ((c₀ : ℤ) * z + (k : ℤ) + dz) / (c₀ : ℤ) := by ring
    rw [hx', hy', hz'] at hEq
    exact congr_fun hEq _

def RevCA3.block {A : Type*} (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀) (G : RevCA3 A) :
    RevCA3 (Fin a × Fin b × Fin c₀ → A) where
  toCA := G.toCA.block a b c₀ ha hb hc
  invCA := G.invCA.block a b c₀ ha hb hc
  left_inv C := by
    simp only [CA3.block, Equiv.symm_apply_apply, G.left_inv, Equiv.apply_symm_apply]
  right_inv C := by
    simp only [CA3.block, Equiv.symm_apply_apply, G.right_inv, Equiv.apply_symm_apply]

/-! ### Part 2: Elementary reversible layers (cell permutations and partial shifts) -/

/-- A cell permutation CA applying a bijection `π : A ≃ A` independently at every cell. -/
def cellPermCA {A : Type*} (π : A ≃ A) : RevCA3 A where
  toCA :=
    { toFun := fun c p => π (c p)
      shift_eq := fun _ _ => rfl
      xyRadius := 0
      zRadius := 0
      local_eq := fun _ _ _ h => by
        have := h 0 0 0 (by simp) (by simp) (by simp)
        simp at this; rw [this] }
  invCA :=
    { toFun := fun c p => π.symm (c p)
      shift_eq := fun _ _ => rfl
      xyRadius := 0
      zRadius := 0
      local_eq := fun _ _ _ h => by
        have := h 0 0 0 (by simp) (by simp) (by simp)
        simp at this; rw [this] }
  left_inv c := by ext p; simp
  right_inv c := by ext p; simp

def maxXYRad {ι : Type} [Fintype ι] (v : ι → ℤ × ℤ × ℤ) : ℕ :=
  Finset.univ.sup (fun i => max (v i).1.natAbs (v i).2.1.natAbs)

def maxZRad {ι : Type} [Fintype ι] (v : ι → ℤ × ℤ × ℤ) : ℕ :=
  Finset.univ.sup (fun i => (v i).2.2.natAbs)

lemma abs_fst_le_maxXYRad {ι : Type} [Fintype ι] (v : ι → ℤ × ℤ × ℤ) (i : ι) :
    |(v i).1| ≤ (maxXYRad v : ℤ) := by
  have h1 : (v i).1.natAbs ≤ max (v i).1.natAbs (v i).2.1.natAbs := le_max_left _ _
  have h2 : max (v i).1.natAbs (v i).2.1.natAbs ≤ maxXYRad v :=
    Finset.le_sup (f := fun j => max (v j).1.natAbs (v j).2.1.natAbs) (Finset.mem_univ i)
  have h3 : ((v i).1.natAbs : ℤ) ≤ (maxXYRad v : ℤ) := by exact_mod_cast le_trans h1 h2
  rwa [Int.natCast_natAbs] at h3

lemma abs_snd1_le_maxXYRad {ι : Type} [Fintype ι] (v : ι → ℤ × ℤ × ℤ) (i : ι) :
    |(v i).2.1| ≤ (maxXYRad v : ℤ) := by
  have h1 : (v i).2.1.natAbs ≤ max (v i).1.natAbs (v i).2.1.natAbs := le_max_right _ _
  have h2 : max (v i).1.natAbs (v i).2.1.natAbs ≤ maxXYRad v :=
    Finset.le_sup (f := fun j => max (v j).1.natAbs (v j).2.1.natAbs) (Finset.mem_univ i)
  have h3 : ((v i).2.1.natAbs : ℤ) ≤ (maxXYRad v : ℤ) := by exact_mod_cast le_trans h1 h2
  rwa [Int.natCast_natAbs] at h3

lemma abs_snd2_le_maxZRad {ι : Type} [Fintype ι] (v : ι → ℤ × ℤ × ℤ) (i : ι) :
    |(v i).2.2| ≤ (maxZRad v : ℤ) := by
  have h2 : (v i).2.2.natAbs ≤ maxZRad v :=
    Finset.le_sup (f := fun j => (v j).2.2.natAbs) (Finset.mem_univ i)
  have h3 : ((v i).2.2.natAbs : ℤ) ≤ (maxZRad v : ℤ) := by exact_mod_cast h2
  rwa [Int.natCast_natAbs] at h3

/-- A generalized partial shift CA shifting each track `i ∈ ι` of a product decomposition `A ≃ ∀ i, B i`
    by an arbitrary displacement `v i ∈ ℤ³`. -/
def partialShiftCA {A : Type*} {ι : Type} [Fintype ι] {B : ι → Type}
    (e : A ≃ ∀ i, B i) (v : ι → ℤ × ℤ × ℤ) : RevCA3 A where
  toCA :=
    { toFun := fun c p => e.symm (fun i => e (c (p.1 + (v i).1, p.2.1 + (v i).2.1, p.2.2 + (v i).2.2)) i)
      shift_eq := fun w c => by
        funext ⟨x, y, z⟩
        dsimp only [shift3]
        congr 1; funext i; congr 1
        have h1 : x + (v i).1 + w.1 = x + w.1 + (v i).1 := by ring
        have h2 : y + (v i).2.1 + w.2.1 = y + w.2.1 + (v i).2.1 := by ring
        have h3 : z + (v i).2.2 + w.2.2 = z + w.2.2 + (v i).2.2 := by ring
        rw [h1, h2, h3]
      xyRadius := maxXYRad v
      zRadius := maxZRad v
      local_eq := fun c₁ c₂ p h => by
        congr 1; funext i
        exact congr_fun (congr_arg e (h (v i).1 (v i).2.1 (v i).2.2
          (abs_fst_le_maxXYRad v i) (abs_snd1_le_maxXYRad v i) (abs_snd2_le_maxZRad v i))) i }
  invCA :=
    { toFun := fun c p => e.symm (fun i => e (c (p.1 - (v i).1, p.2.1 - (v i).2.1, p.2.2 - (v i).2.2)) i)
      shift_eq := fun w c => by
        funext ⟨x, y, z⟩
        dsimp only [shift3]
        congr 1; funext i; congr 1
        have h1 : x - (v i).1 + w.1 = x + w.1 - (v i).1 := by ring
        have h2 : y - (v i).2.1 + w.2.1 = y + w.2.1 - (v i).2.1 := by ring
        have h3 : z - (v i).2.2 + w.2.2 = z + w.2.2 - (v i).2.2 := by ring
        rw [h1, h2, h3]
      xyRadius := maxXYRad v
      zRadius := maxZRad v
      local_eq := fun c₁ c₂ p h => by
        congr 1; funext i
        have h1 : |-(v i).1| ≤ (maxXYRad v : ℤ) := by rw [abs_neg]; exact abs_fst_le_maxXYRad v i
        have h2 : |-(v i).2.1| ≤ (maxXYRad v : ℤ) := by rw [abs_neg]; exact abs_snd1_le_maxXYRad v i
        have h3 : |-(v i).2.2| ≤ (maxZRad v : ℤ) := by rw [abs_neg]; exact abs_snd2_le_maxZRad v i
        have heq := h (-(v i).1) (-(v i).2.1) (-(v i).2.2) h1 h2 h3
        simp only [← sub_eq_add_neg] at heq
        exact congr_fun (congr_arg e heq) i }
  left_inv c := by
    funext ⟨x, y, z⟩
    dsimp only
    simp only [Equiv.apply_symm_apply]
    have : (fun i => e (c (x - (v i).1 + (v i).1, y - (v i).2.1 + (v i).2.1, z - (v i).2.2 + (v i).2.2)) i) =
        e (c (x, y, z)) := by
      funext i; simp only [sub_add_cancel]
    rw [this, Equiv.symm_apply_apply]
  right_inv c := by
    funext ⟨x, y, z⟩
    dsimp only
    simp only [Equiv.apply_symm_apply]
    have : (fun i => e (c (x + (v i).1 - (v i).1, y + (v i).2.1 - (v i).2.1, z + (v i).2.2 - (v i).2.2)) i) =
        e (c (x, y, z)) := by
      funext i; simp only [add_sub_cancel_right]
    rw [this, Equiv.symm_apply_apply]

/-- Predicate: a map on `Config3 A` is a cell permutation. -/
def IsCellPerm {A : Type*} (f : Config3 A → Config3 A) : Prop :=
  ∃ π : A ≃ A, f = (cellPermCA π).toCA.toFun

/-- Predicate: a map on `Config3 A` is a generalized partial shift (arbitrary track decomposition). -/
def IsPartialShift {A : Type*} (f : Config3 A → Config3 A) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (B : ι → Type) (_ : ∀ i, Fintype (B i))
    (e : A ≃ ∀ i, B i) (v : ι → ℤ × ℤ × ℤ),
    f = (partialShiftCA e v).toCA.toFun

/-- Predicate: a map on `Config3 A` is an elementary reversible layer (cell permutation or partial shift). -/
def IsElemLayer {A : Type*} (f : Config3 A → Config3 A) : Prop :=
  IsCellPerm f ∨ IsPartialShift f

/-- Predicate: a map on `Config3 A` is a finite composition of cell permutations and partial shifts. -/
def IsCompOfElemLayers {A : Type*} (F : Config3 A → Config3 A) : Prop :=
  ∃ fs : List (Config3 A → Config3 A),
    (∀ f ∈ fs, IsElemLayer f) ∧
    fs.foldr (fun f acc => f ∘ acc) id = F

/-! ### Part 3: Slice space `ℛ_r(G)`, elementary layers, and composition theorem (17) -/

/-- The 2D horizontal slice space `ℛ_r(G) = {(w_{[0, 2r)}, (Gw)_{[-r, r)}) : w ∈ A^{ℤ³}}`. -/
def SliceSpace {A : Type*} (r : ℕ) (G : RevCA3 A) :
    Set (Config2 ((Fin (2 * r) → A) × (Fin (2 * r) → A))) :=
  { c | ∃ w : Config3 A, ∀ x y : ℤ,
      (∀ i : Fin (2 * r), (c (x, y)).1 i = w (x, y, (i.val : ℤ))) ∧
      (∀ j : Fin (2 * r), (c (x, y)).2 j = G.toCA.toFun w (x, y, (j.val : ℤ) - (r : ℤ))) }

lemma sliceSpace_congr {A : Type*} (r : ℕ) {G₁ G₂ : RevCA3 A}
    (h : G₁.toCA.toFun = G₂.toCA.toFun) : SliceSpace r G₁ = SliceSpace r G₂ := by
  ext c; simp only [SliceSpace, Set.mem_setOf_eq, h]

/-- For a cell permutation `π`, `ℛ_r(π)` is conjugate to the full 2D shift on `Fin (3r) → A`. -/
def sliceSpace_cellPerm {A : Type*} [Nonempty A] (r : ℕ) (π : A ≃ A) :
    Conj2 (SliceSpace r (cellPermCA π)) (FullShift2 (Fin (3 * r) → A)) where
  toMap :=
    { toFun := fun c p k =>
        if hk : k.val < r then
          π.symm ((c p).2 ⟨k.val, by omega⟩)
        else
          (c p).1 ⟨k.val - r, by omega⟩
      mapsTo := fun _ _ => trivial
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun c₁ _ c₂ _ p h => by
        have hp : c₁ p = c₂ p := by simpa using h 0 0 (by simp) (by simp)
        funext k; rw [hp] }
  invMap :=
    { toFun := fun f p =>
        (fun i => f p ⟨i.val + r, by omega⟩,
         fun j => π (f p ⟨j.val, by omega⟩))
      mapsTo := fun f _ => by
        obtain ⟨a₀⟩ := ‹Nonempty A›
        refine ⟨fun ⟨x, y, z⟩ =>
          if hz : -(r : ℤ) ≤ z ∧ z < 2 * (r : ℤ) then
            f (x, y) ⟨(z + (r : ℤ)).toNat, by omega⟩
          else a₀, fun x y => ⟨fun i => ?_, fun j => ?_⟩⟩
        · have hi : -(r : ℤ) ≤ (i.val : ℤ) ∧ (i.val : ℤ) < 2 * (r : ℤ) := by
            have := i.isLt; constructor <;> omega
          dsimp only
          rw [dif_pos hi]
          exact congr_arg (f (x, y)) (Fin.ext (by dsimp only; omega))
        · have hj : -(r : ℤ) ≤ (j.val : ℤ) - (r : ℤ) ∧ (j.val : ℤ) - (r : ℤ) < 2 * (r : ℤ) := by
            have := j.isLt; constructor <;> omega
          dsimp only [cellPermCA]
          rw [dif_pos hj]
          exact congr_arg π (congr_arg (f (x, y)) (Fin.ext (by dsimp only; simp only [sub_add_cancel, Int.toNat_natCast])))
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun f₁ _ f₂ _ p h => by
        have hp : f₁ p = f₂ p := by simpa using h 0 0 (by simp) (by simp)
        rw [hp] }
  left_inv := fun c ⟨w, hw⟩ => by
    funext ⟨x, y⟩
    dsimp only
    apply Prod.ext <;> funext k <;> dsimp only
    · have h1 : ¬ (k.val + r < r) := by omega
      rw [dif_neg h1]
      exact congr_arg (c (x, y)).1 (Fin.ext (by dsimp only; omega))
    · by_cases hk : k.val < r
      · rw [dif_pos hk, Equiv.apply_symm_apply]
      · rw [dif_neg hk]
        have h1 := (hw x y).1 ⟨k.val - r, by omega⟩
        have h2 := (hw x y).2 k
        dsimp only [cellPermCA] at h2
        have hz : ((k.val - r : ℕ) : ℤ) = (k.val : ℤ) - (r : ℤ) := by omega
        rw [h1, h2, hz]
  right_inv := fun f _ => by
    funext ⟨x, y⟩ k
    dsimp only
    split_ifs with hk
    · rw [Equiv.symm_apply_apply]
    · exact congr_arg (f (x, y)) (Fin.ext (by dsimp only; omega))

/-- Index set of z-layers visible on track `i` in `ℛ_r(partialShiftCA e v)`. -/
abbrev TrackDom (r : ℕ) (dz : ℤ) : Type :=
  { z : ℤ // (0 ≤ z ∧ z < 2 * (r : ℤ)) ∨ (-(r : ℤ) + dz ≤ z ∧ z < (r : ℤ) + dz) }

lemma finite_trackDom (r : ℕ) (dz : ℤ) : Finite (TrackDom r dz) := by
  let S : Finset ℤ := Finset.Ico (min 0 (-(r : ℤ) + dz)) (max (2 * (r : ℤ)) ((r : ℤ) + dz))
  refine Finite.of_injective (fun x : TrackDom r dz => (⟨x.1, ?_⟩ : { z : ℤ // z ∈ S })) ?_
  · simp only [S, Finset.mem_Ico]
    rcases x.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans (min_le_left _ _) h1, lt_of_lt_of_le h2 (le_max_left _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) h1, lt_of_lt_of_le h2 (le_max_right _ _)⟩
  · intro x y h; dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)

/-- For a generalized partial shift `partialShiftCA e v`, `ℛ_r` is conjugate to a full 2D shift. -/
noncomputable def sliceSpace_partialShift {A : Type*} [Nonempty A]
    {ι : Type} [Fintype ι] {B : ι → Type} (e : A ≃ ∀ i, B i) (v : ι → ℤ × ℤ × ℤ) (r : ℕ) :
    Conj2 (SliceSpace r (partialShiftCA e v))
          (FullShift2 (∀ i : ι, TrackDom r (v i).2.2 → B i)) where
  toMap :=
    { toFun := fun c ⟨x, y⟩ i ⟨z, hz⟩ =>
        if h0 : 0 ≤ z ∧ z < 2 * (r : ℤ) then
          e ((c (x, y)).1 ⟨z.toNat, by omega⟩) i
        else
          have h1 : -(r : ℤ) + (v i).2.2 ≤ z ∧ z < (r : ℤ) + (v i).2.2 := hz.resolve_left h0
          e ((c (x - (v i).1, y - (v i).2.1)).2 ⟨(z - (v i).2.2 + (r : ℤ)).toNat, by omega⟩) i
      mapsTo := fun _ _ => trivial
      shift_eq := fun ⟨vx, vy⟩ c _ => by
        funext ⟨x, y⟩ i ⟨z, hz⟩
        dsimp only [shift2]
        split_ifs
        · rfl
        · have hx : x - (v i).1 + vx = x + vx - (v i).1 := by ring
          have hy : y - (v i).2.1 + vy = y + vy - (v i).2.1 := by ring
          rw [hx, hy]
      radius := maxXYRad v
      local_eq := fun c₁ _ c₂ _ ⟨x, y⟩ h => by
        funext i ⟨z, hz⟩
        dsimp only
        split_ifs
        · have h0 := h 0 0 (by simp) (by simp)
          simp only [add_zero] at h0; rw [h0]
        · have h1 : |-(v i).1| ≤ (maxXYRad v : ℤ) := by rw [abs_neg]; exact abs_fst_le_maxXYRad v i
          have h2 : |-(v i).2.1| ≤ (maxXYRad v : ℤ) := by rw [abs_neg]; exact abs_snd1_le_maxXYRad v i
          have hp := h (-(v i).1) (-(v i).2.1) h1 h2
          simp only [← sub_eq_add_neg] at hp
          rw [hp] }
  invMap :=
    { toFun := fun f ⟨x, y⟩ =>
        (fun k => e.symm (fun i =>
            f (x, y) i ⟨(k.val : ℤ), Or.inl ⟨by positivity, by have := k.isLt; omega⟩⟩),
         fun k => e.symm (fun i =>
            f (x + (v i).1, y + (v i).2.1) i
              ⟨(k.val : ℤ) - (r : ℤ) + (v i).2.2, Or.inr ⟨by have := k.isLt; omega, by have := k.isLt; omega⟩⟩))
      mapsTo := fun f _ => by
        classical
        obtain ⟨a₀⟩ := ‹Nonempty A›
        let w : Config3 A := fun ⟨x, y, z⟩ =>
          e.symm (fun i =>
            if hz : (0 ≤ z ∧ z < 2 * (r : ℤ)) ∨ (-(r : ℤ) + (v i).2.2 ≤ z ∧ z < (r : ℤ) + (v i).2.2) then
              f (x, y) i ⟨z, hz⟩
            else e a₀ i)
        refine ⟨w, fun x y => ⟨fun k => ?_, fun k => ?_⟩⟩
        · dsimp only [w]
          congr 1; funext i
          have hz : (0 ≤ (k.val : ℤ) ∧ (k.val : ℤ) < 2 * (r : ℤ)) ∨
              (-(r : ℤ) + (v i).2.2 ≤ (k.val : ℤ) ∧ (k.val : ℤ) < (r : ℤ) + (v i).2.2) :=
            Or.inl ⟨by positivity, by have := k.isLt; omega⟩
          rw [dif_pos hz]
        · dsimp only [partialShiftCA, w]
          congr 1; funext i
          simp only [Equiv.apply_symm_apply]
          have hz : (0 ≤ (k.val : ℤ) - (r : ℤ) + (v i).2.2 ∧ (k.val : ℤ) - (r : ℤ) + (v i).2.2 < 2 * (r : ℤ)) ∨
              (-(r : ℤ) + (v i).2.2 ≤ (k.val : ℤ) - (r : ℤ) + (v i).2.2 ∧ (k.val : ℤ) - (r : ℤ) + (v i).2.2 < (r : ℤ) + (v i).2.2) :=
            Or.inr ⟨by have := k.isLt; omega, by have := k.isLt; omega⟩
          rw [dif_pos hz]
      shift_eq := fun ⟨vx, vy⟩ f _ => by
        funext ⟨x, y⟩
        dsimp only [shift2]
        apply Prod.ext
        · rfl
        · funext k; dsimp only; congr 1; funext i
          have hx : x + (v i).1 + vx = x + vx + (v i).1 := by ring
          have hy : y + (v i).2.1 + vy = y + vy + (v i).2.1 := by ring
          rw [hx, hy]
      radius := maxXYRad v
      local_eq := fun f₁ _ f₂ _ ⟨x, y⟩ h => by
        apply Prod.ext <;> (funext k; dsimp only; congr 1; funext i)
        · have h0 := h 0 0 (by simp) (by simp)
          simp only [add_zero] at h0; rw [h0]
        · have hp := h (v i).1 (v i).2.1 (abs_fst_le_maxXYRad v i) (abs_snd1_le_maxXYRad v i)
          rw [hp] }
  left_inv := fun c ⟨w, hw⟩ => by
    funext ⟨x, y⟩
    dsimp only
    apply Prod.ext <;> funext k <;> dsimp only
    · trans e.symm (e ((c (x, y)).1 k))
      · congr 1; funext i
        have h0 : 0 ≤ (k.val : ℤ) ∧ (k.val : ℤ) < 2 * (r : ℤ) := ⟨by positivity, by have := k.isLt; omega⟩
        rw [dif_pos h0]
        have hk : (⟨(k.val : ℤ).toNat, by omega⟩ : Fin (2 * r)) = k := by apply Fin.ext; dsimp only; simp
        rw [hk]
      · exact Equiv.symm_apply_apply _ _
    · trans e.symm (e ((c (x, y)).2 k))
      · congr 1; funext i
        split_ifs with h0
        · rw [(hw (x + (v i).1) (y + (v i).2.1)).1, (hw x y).2]
          dsimp only [partialShiftCA]
          rw [Equiv.apply_symm_apply]
          have hnat : ((((k.val : ℤ) - (r : ℤ) + (v i).2.2).toNat : ℕ) : ℤ) =
              (k.val : ℤ) - (r : ℤ) + (v i).2.2 := Int.toNat_of_nonneg h0.1
          rw [hnat]
        · have hx : x + (v i).1 - (v i).1 = x := add_sub_cancel_right _ _
          have hy : y + (v i).2.1 - (v i).2.1 = y := add_sub_cancel_right _ _
          have hk : (⟨((k.val : ℤ) - (r : ℤ) + (v i).2.2 - (v i).2.2 + (r : ℤ)).toNat, by omega⟩ : Fin (2 * r)) = k := by
            apply Fin.ext; dsimp only
            have hz : (k.val : ℤ) - (r : ℤ) + (v i).2.2 - (v i).2.2 + (r : ℤ) = (k.val : ℤ) := by ring
            rw [hz, Int.toNat_natCast]
          rw [hx, hy, hk]
      · exact Equiv.symm_apply_apply _ _
  right_inv := fun f _ => by
    funext ⟨x, y⟩ i ⟨z, hz⟩
    dsimp only
    split_ifs with h0
    · simp only [Equiv.apply_symm_apply]
      congr 1; apply Subtype.ext; dsimp only; exact Int.toNat_of_nonneg h0.1
    · simp only [Equiv.apply_symm_apply, sub_add_cancel]
      congr 1; apply Subtype.ext; dsimp only
      have h1 : -(r : ℤ) + (v i).2.2 ≤ z ∧ z < (r : ℤ) + (v i).2.2 := hz.resolve_left h0
      have hnat : ((z - (v i).2.2 + (r : ℤ)).toNat : ℤ) = z - (v i).2.2 + (r : ℤ) :=
        Int.toNat_of_nonneg (by omega)
      rw [hnat]; ring

/-- Composition theorem (Equation 17): if `G₁, G₂` have forward/inverse z-radius ≤ `r, s`, then
    `ℛ_{r+s}(G₂ ∘ G₁) ≃ ℛ_r(G₁) × ℛ_s(G₂)`. -/
noncomputable def sliceSpace_comp {A : Type*} [Nonempty A]
    (G₁ G₂ : RevCA3 A) (r s : ℕ) (h₁ : G₁.zBound r) (h₂ : G₂.zBound s) :
    Conj2 (SliceSpace (r + s) (G₂.comp G₁))
          (ProdShift2 (SliceSpace r G₁) (SliceSpace s G₂)) := by
  let a₀ : A := Classical.choice ‹Nonempty A›
  let wPad (c : Config2 ((Fin (2 * (r + s)) → A) × (Fin (2 * (r + s)) → A))) : Config3 A :=
    fun ⟨x, y, z⟩ =>
      if h : 0 ≤ z ∧ z < 2 * ((r + s : ℕ) : ℤ) then
        (c (x, y)).1 ⟨z.toNat, by omega⟩
      else a₀
  let vPad (c : Config2 ((Fin (2 * (r + s)) → A) × (Fin (2 * (r + s)) → A))) : Config3 A :=
    fun ⟨x, y, z⟩ =>
      if h : -((r + s : ℕ) : ℤ) ≤ z ∧ z < ((r + s : ℕ) : ℤ) then
        (c (x, y)).2 ⟨(z + ((r + s : ℕ) : ℤ)).toNat, by omega⟩
      else a₀
  let uFull (c : Config2 ((Fin (2 * (r + s)) → A) × (Fin (2 * (r + s)) → A))) : Config3 A :=
    fun ⟨x, y, z⟩ =>
      if z < (r : ℤ) then G₂.invCA.toFun (vPad c) (x, y, z)
      else G₁.toCA.toFun (wPad c) (x, y, z)
  have huFull_shift : ∀ (v : ℤ × ℤ) c,
      uFull (shift2 v c) = shift3 (v.1, v.2, 0) (uFull c) := by
    intro ⟨vx, vy⟩ c
    funext ⟨x, y, z⟩
    have hwS : wPad (shift2 (vx, vy) c) = shift3 (vx, vy, 0) (wPad c) := by
      funext ⟨x', y', z'⟩; dsimp only [wPad, shift2, shift3]; rw [add_zero]
    have hvS : vPad (shift2 (vx, vy) c) = shift3 (vx, vy, 0) (vPad c) := by
      funext ⟨x', y', z'⟩; dsimp only [vPad, shift2, shift3]; rw [add_zero]
    dsimp only [uFull, shift3]
    rw [add_zero, hwS, hvS, G₂.invCA.shift_eq, G₁.toCA.shift_eq]
    dsimp only [shift3]; rw [add_zero]
  have huFull_local : ∀ c₁ c₂ (x y z : ℤ),
      AgreeOnBox2 (max G₁.toCA.xyRadius G₂.invCA.xyRadius) (x, y) c₁ c₂ →
      uFull c₁ (x, y, z) = uFull c₂ (x, y, z) := by
    intro c₁ c₂ x y z h
    dsimp only [uFull]
    split_ifs
    · apply G₂.invCA.local_eq
      intro dx dy dz hdx hdy _
      have hbox := h dx dy (le_trans hdx (by exact_mod_cast le_max_right _ _))
                           (le_trans hdy (by exact_mod_cast le_max_right _ _))
      dsimp only [vPad]; rw [hbox]
    · apply G₁.toCA.local_eq
      intro dx dy dz hdx hdy _
      have hbox := h dx dy (le_trans hdx (by exact_mod_cast le_max_left _ _))
                           (le_trans hdy (by exact_mod_cast le_max_left _ _))
      dsimp only [wPad]; rw [hbox]
  have huFull_eq : ∀ c (w : Config3 A),
      (∀ x y : ℤ,
        (∀ i : Fin (2 * (r + s)), (c (x, y)).1 i = w (x, y, (i.val : ℤ))) ∧
        (∀ j : Fin (2 * (r + s)), (c (x, y)).2 j = (G₂.comp G₁).toCA.toFun w (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ)))) →
      ∀ x y z : ℤ, -(r : ℤ) ≤ z → z < (r : ℤ) + 2 * (s : ℤ) →
        uFull c (x, y, z) = G₁.toCA.toFun w (x, y, z) := by
    intro c w hw x y z hzlo hzhi
    dsimp only [uFull]
    split_ifs with hzr
    · have hinv : G₂.invCA.toFun ((G₂.comp G₁).toCA.toFun w) = G₁.toCA.toFun w := by
        dsimp only [RevCA3.comp, CA3.comp]; exact G₂.left_inv (G₁.toCA.toFun w)
      rw [← hinv]
      apply G₂.invCA.local_eq
      intro dx dy dz _ _ hdz
      have hdz' : |dz| ≤ (s : ℤ) := le_trans hdz (by exact_mod_cast h₂.2)
      have hz_in : -((r + s : ℕ) : ℤ) ≤ z + dz ∧ z + dz < ((r + s : ℕ) : ℤ) := by
        have := abs_le.mp hdz'; push_cast; constructor <;> omega
      dsimp only [vPad]
      rw [dif_pos hz_in, (hw (x + dx) (y + dy)).2]
      have hz : ((z + dz + ((r + s : ℕ) : ℤ)).toNat : ℤ) - ((r + s : ℕ) : ℤ) = z + dz := by
        rw [Int.toNat_of_nonneg (by omega)]; ring
      rw [hz]
    · apply G₁.toCA.local_eq
      intro dx dy dz _ _ hdz
      have hdz' : |dz| ≤ (r : ℤ) := le_trans hdz (by exact_mod_cast h₁.1)
      have hz_in : 0 ≤ z + dz ∧ z + dz < 2 * ((r + s : ℕ) : ℤ) := by
        have := abs_le.mp hdz'; push_cast; constructor <;> omega
      dsimp only [wPad]
      rw [dif_pos hz_in, (hw (x + dx) (y + dy)).1]
      have hz : ((z + dz).toNat : ℤ) = z + dz := Int.toNat_of_nonneg hz_in.1
      rw [hz]
  let uGlue (d : Config2 (((Fin (2 * r) → A) × (Fin (2 * r) → A)) × ((Fin (2 * s) → A) × (Fin (2 * s) → A)))) : Config3 A :=
    fun ⟨x, y, z⟩ =>
      if h1 : -(r : ℤ) ≤ z ∧ z < 2 * (s : ℤ) - (r : ℤ) then
        (d (x, y)).2.1 ⟨(z + (r : ℤ)).toNat, by omega⟩
      else if h2 : 2 * (s : ℤ) - (r : ℤ) ≤ z ∧ z < 2 * (s : ℤ) + (r : ℤ) then
        (d (x, y)).1.2 ⟨(z - (2 * (s : ℤ) - (r : ℤ))).toNat, by omega⟩
      else a₀
  have huGlue_shift : ∀ (v : ℤ × ℤ) d,
      uGlue (shift2 v d) = shift3 (v.1, v.2, 0) (uGlue d) := by
    intro ⟨vx, vy⟩ d
    funext ⟨x, y, z⟩
    dsimp only [uGlue, shift2, shift3]; rw [add_zero]
  have huGlue_eq : ∀ d (uStar : Config3 A),
      (∀ x y : ℤ,
        (∀ i : Fin (2 * s), (d (x, y)).2.1 i = uStar (x, y, (i.val : ℤ) - (r : ℤ))) ∧
        (∀ j : Fin (2 * r), (d (x, y)).1.2 j = uStar (x, y, (j.val : ℤ) + 2 * (s : ℤ) - (r : ℤ)))) →
      ∀ x y z : ℤ, -(r : ℤ) ≤ z → z < 2 * (s : ℤ) + (r : ℤ) →
        uGlue d (x, y, z) = uStar (x, y, z) := by
    intro d uStar hu x y z hzlo hzhi
    dsimp only [uGlue]
    split_ifs with h1 h2
    · rw [(hu x y).1]
      have hz : ((z + (r : ℤ)).toNat : ℤ) - (r : ℤ) = z := by
        rw [Int.toNat_of_nonneg (by omega)]; ring
      rw [hz]
    · rw [(hu x y).2]
      have hz : ((z - (2 * (s : ℤ) - (r : ℤ))).toNat : ℤ) + 2 * (s : ℤ) - (r : ℤ) = z := by
        rw [Int.toNat_of_nonneg (by omega)]; ring
      rw [hz]
    · omega
  refine
    { toMap :=
        { toFun := fun c ⟨x, y⟩ =>
            ((fun i : Fin (2 * r) => (c (x, y)).1 ⟨2 * s + i.val, by omega⟩,
              fun j : Fin (2 * r) => uFull c (x, y, 2 * (s : ℤ) - (r : ℤ) + (j.val : ℤ))),
             (fun i : Fin (2 * s) => uFull c (x, y, -(r : ℤ) + (i.val : ℤ)),
              fun j : Fin (2 * s) => (c (x, y)).2 ⟨j.val, by omega⟩))
          mapsTo := fun c ⟨w, hw⟩ => by
            constructor
            · refine ⟨shift3 (0, 0, 2 * (s : ℤ)) w, fun x y => ⟨fun i => ?_, fun j => ?_⟩⟩
              · dsimp only [shift3]; rw [add_zero, add_zero, (hw x y).1]
                have hz : ((2 * s + i.val : ℕ) : ℤ) = (i.val : ℤ) + 2 * (s : ℤ) := by push_cast; ring
                rw [hz]
              · dsimp only
                rw [huFull_eq c w hw x y _ (by omega) (by have := j.isLt; omega)]
                rw [G₁.toCA.shift_eq]; dsimp only [shift3]; rw [add_zero, add_zero]
                have hz : 2 * (s : ℤ) - (r : ℤ) + (j.val : ℤ) = (j.val : ℤ) - (r : ℤ) + 2 * (s : ℤ) := by ring
                rw [hz]
            · refine ⟨shift3 (0, 0, -(r : ℤ)) (G₁.toCA.toFun w), fun x y => ⟨fun i => ?_, fun j => ?_⟩⟩
              · dsimp only
                rw [huFull_eq c w hw x y _ (by omega) (by have := i.isLt; omega)]
                dsimp only [shift3]; rw [add_zero, add_zero]
                have hz : -(r : ℤ) + (i.val : ℤ) = (i.val : ℤ) + -(r : ℤ) := by ring
                rw [hz]
              · dsimp only
                rw [(hw x y).2, G₂.toCA.shift_eq]
                dsimp only [RevCA3.comp, CA3.comp, shift3]; rw [add_zero, add_zero]
                have hz : (j.val : ℤ) - ((r + s : ℕ) : ℤ) = (j.val : ℤ) - (s : ℤ) + -(r : ℤ) := by push_cast; ring
                rw [hz]
          shift_eq := fun ⟨vx, vy⟩ c _ => by
            funext ⟨x, y⟩
            dsimp only [shift2]
            rw [huFull_shift]
            dsimp only [shift3]
            simp only [add_zero]
          radius := max G₁.toCA.xyRadius G₂.invCA.xyRadius
          local_eq := fun c₁ _ c₂ _ ⟨x, y⟩ h => by
            have h0 : c₁ (x, y) = c₂ (x, y) := by
              have := h 0 0 (by simp) (by simp); simpa using this
            dsimp only
            apply Prod.ext <;> apply Prod.ext <;> funext k
            · rw [h0]
            · exact huFull_local c₁ c₂ x y _ h
            · exact huFull_local c₁ c₂ x y _ h
            · rw [h0] }
      invMap :=
        { toFun := fun d ⟨x, y⟩ =>
            (fun i : Fin (2 * (r + s)) =>
              if hi : i.val < 2 * s then
                G₁.invCA.toFun (uGlue d) (x, y, (i.val : ℤ))
              else
                (d (x, y)).1.1 ⟨i.val - 2 * s, by omega⟩,
             fun j : Fin (2 * (r + s)) =>
              if hj : j.val < 2 * s then
                (d (x, y)).2.2 ⟨j.val, hj⟩
              else
                G₂.toCA.toFun (uGlue d) (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ)))
          mapsTo := fun d ⟨⟨w₁, hw₁⟩, ⟨u₂, hu₂⟩⟩ => by
            let u₁ : Config3 A := shift3 (0, 0, -2 * (s : ℤ)) (G₁.toCA.toFun w₁)
            let u₂' : Config3 A := shift3 (0, 0, (r : ℤ)) u₂
            let uStar : Config3 A := fun ⟨x, y, z⟩ =>
              if z < 2 * (s : ℤ) - (r : ℤ) then u₂' (x, y, z) else u₁ (x, y, z)
            let wStar : Config3 A := G₁.invCA.toFun uStar
            have huStar_eq : ∀ x y : ℤ,
                (∀ i : Fin (2 * s), (d (x, y)).2.1 i = uStar (x, y, (i.val : ℤ) - (r : ℤ))) ∧
                (∀ j : Fin (2 * r), (d (x, y)).1.2 j = uStar (x, y, (j.val : ℤ) + 2 * (s : ℤ) - (r : ℤ))) := by
              intro x y
              constructor
              · intro i
                dsimp only [uStar]
                have hlt : (i.val : ℤ) - (r : ℤ) < 2 * (s : ℤ) - (r : ℤ) := by have := i.isLt; omega
                rw [if_pos hlt]
                dsimp only [u₂', shift3]; rw [add_zero, add_zero, sub_add_cancel]
                exact (hu₂ x y).1 i
              · intro j
                dsimp only [uStar]
                have hge : ¬ ((j.val : ℤ) + 2 * (s : ℤ) - (r : ℤ) < 2 * (s : ℤ) - (r : ℤ)) := by omega
                rw [if_neg hge]
                dsimp only [u₁, shift3]; rw [add_zero, add_zero]
                have hz : (j.val : ℤ) + 2 * (s : ℤ) - (r : ℤ) + -2 * (s : ℤ) = (j.val : ℤ) - (r : ℤ) := by ring
                rw [hz]; exact (hw₁ x y).2 j
            refine ⟨wStar, fun x y => ⟨fun i => ?_, fun j => ?_⟩⟩
            · dsimp only
              split_ifs with hi
              · apply G₁.invCA.local_eq
                intro dx dy dz _ _ hdz
                have hdz' : |dz| ≤ (r : ℤ) := le_trans hdz (by exact_mod_cast h₁.2)
                have := abs_le.mp hdz'
                exact huGlue_eq d uStar huStar_eq (x + dx) (y + dy) ((i.val : ℤ) + dz) (by omega) (by omega)
              · have hw1_inv : G₁.invCA.toFun u₁ (x, y, (i.val : ℤ)) = w₁ (x, y, (i.val : ℤ) - 2 * (s : ℤ)) := by
                  dsimp only [u₁]
                  rw [G₁.invCA.shift_eq, G₁.left_inv]
                  dsimp only [shift3]; rw [add_zero, add_zero]
                  have hz : (i.val : ℤ) + -2 * (s : ℤ) = (i.val : ℤ) - 2 * (s : ℤ) := by ring
                  rw [hz]
                have heq : wStar (x, y, (i.val : ℤ)) = G₁.invCA.toFun u₁ (x, y, (i.val : ℤ)) := by
                  apply G₁.invCA.local_eq
                  intro dx dy dz _ _ hdz
                  have hdz' : |dz| ≤ (r : ℤ) := le_trans hdz (by exact_mod_cast h₁.2)
                  have := abs_le.mp hdz'
                  dsimp only [uStar]
                  rw [if_neg (by omega)]
                rw [heq, hw1_inv, (hw₁ x y).1]
                have hz : ((i.val - 2 * s : ℕ) : ℤ) = (i.val : ℤ) - 2 * (s : ℤ) := by omega
                rw [hz]
            · dsimp only
              have hcomp_wStar : (G₂.comp G₁).toCA.toFun wStar = G₂.toCA.toFun uStar := by
                dsimp only [RevCA3.comp, CA3.comp, wStar]; rw [G₁.right_inv]
              rw [hcomp_wStar]
              split_ifs with hj
              · have hv2 : G₂.toCA.toFun u₂' (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ)) =
                    G₂.toCA.toFun u₂ (x, y, (j.val : ℤ) - (s : ℤ)) := by
                  dsimp only [u₂']
                  rw [G₂.toCA.shift_eq]; dsimp only [shift3]; rw [add_zero, add_zero]
                  have hz : (j.val : ℤ) - ((r + s : ℕ) : ℤ) + (r : ℤ) = (j.val : ℤ) - (s : ℤ) := by push_cast; ring
                  rw [hz]
                have heq : G₂.toCA.toFun uStar (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ)) =
                    G₂.toCA.toFun u₂' (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ)) := by
                  apply G₂.toCA.local_eq
                  intro dx dy dz _ _ hdz
                  have hdz' : |dz| ≤ (s : ℤ) := le_trans hdz (by exact_mod_cast h₂.1)
                  have := abs_le.mp hdz'
                  dsimp only [uStar]
                  rw [if_pos (by push_cast; omega)]
                rw [heq, hv2, (hu₂ x y).2 ⟨j.val, hj⟩]
              · apply G₂.toCA.local_eq
                intro dx dy dz _ _ hdz
                have hdz' : |dz| ≤ (s : ℤ) := le_trans hdz (by exact_mod_cast h₂.1)
                have := abs_le.mp hdz'
                exact huGlue_eq d uStar huStar_eq (x + dx) (y + dy)
                  ((j.val : ℤ) - ((r + s : ℕ) : ℤ) + dz) (by push_cast; omega) (by have := j.isLt; push_cast; omega)
          shift_eq := fun ⟨vx, vy⟩ d _ => by
            funext ⟨x, y⟩
            dsimp only [shift2]
            rw [huGlue_shift, G₁.invCA.shift_eq, G₂.toCA.shift_eq]
            dsimp only [shift3]
            apply Prod.ext <;> (funext k; dsimp only; split_ifs <;> simp only [add_zero])
          radius := max G₁.invCA.xyRadius G₂.toCA.xyRadius
          local_eq := fun d₁ _ d₂ _ ⟨x, y⟩ h => by
            have h0 : d₁ (x, y) = d₂ (x, y) := by
              have := h 0 0 (by simp) (by simp); simpa using this
            dsimp only
            apply Prod.ext <;> (funext k; dsimp only; split_ifs)
            · apply G₁.invCA.local_eq
              intro dx dy dz hdx hdy _
              have hbox := h dx dy (le_trans hdx (by exact_mod_cast le_max_left _ _))
                                   (le_trans hdy (by exact_mod_cast le_max_left _ _))
              dsimp only [uGlue]; rw [hbox]
            · rw [h0]
            · rw [h0]
            · apply G₂.toCA.local_eq
              intro dx dy dz hdx hdy _
              have hbox := h dx dy (le_trans hdx (by exact_mod_cast le_max_right _ _))
                                   (le_trans hdy (by exact_mod_cast le_max_right _ _))
              dsimp only [uGlue]; rw [hbox] }
      left_inv := fun c ⟨w, hw⟩ => by
        funext ⟨x, y⟩
        dsimp only
        let dImg : Config2 (((Fin (2 * r) → A) × (Fin (2 * r) → A)) × ((Fin (2 * s) → A) × (Fin (2 * s) → A))) :=
          fun p =>
            ((fun i : Fin (2 * r) => (c (p.1, p.2)).1 ⟨2 * s + i.val, by omega⟩,
              fun j : Fin (2 * r) => uFull c (p.1, p.2, 2 * (s : ℤ) - (r : ℤ) + (j.val : ℤ))),
             (fun i : Fin (2 * s) => uFull c (p.1, p.2, -(r : ℤ) + (i.val : ℤ)),
              fun j : Fin (2 * s) => (c (p.1, p.2)).2 ⟨j.val, by omega⟩))
        have huG_eq : ∀ x' y' z' : ℤ, -(r : ℤ) ≤ z' → z' < 2 * (s : ℤ) + (r : ℤ) →
            uGlue dImg (x', y', z') = G₁.toCA.toFun w (x', y', z') := by
          intro x' y' z' hzlo hzhi
          apply huGlue_eq dImg (G₁.toCA.toFun w) _ x' y' z' hzlo hzhi
          intro a b
          refine ⟨fun i => ?_, fun j => ?_⟩
          · dsimp only [dImg]
            rw [huFull_eq c w hw a b _ (by omega) (by have := i.isLt; omega)]
            have hz : -(r : ℤ) + (i.val : ℤ) = (i.val : ℤ) - (r : ℤ) := by ring
            rw [hz]
          · dsimp only [dImg]
            rw [huFull_eq c w hw a b _ (by omega) (by have := j.isLt; omega)]
            have hz : 2 * (s : ℤ) - (r : ℤ) + (j.val : ℤ) = (j.val : ℤ) + 2 * (s : ℤ) - (r : ℤ) := by ring
            rw [hz]
        apply Prod.ext <;> (funext k; dsimp only; split_ifs with hk)
        · rw [(hw x y).1, ← G₁.left_inv w]
          apply G₁.invCA.local_eq
          intro dx dy dz _ _ hdz
          have hdz' : |dz| ≤ (r : ℤ) := le_trans hdz (by exact_mod_cast h₁.2)
          have := abs_le.mp hdz'
          exact huG_eq (x + dx) (y + dy) ((k.val : ℤ) + dz) (by omega) (by omega)
        · exact congr_arg (c (x, y)).1 (Fin.ext (by dsimp only; omega))
        · rfl
        · rw [(hw x y).2]
          dsimp only [RevCA3.comp, CA3.comp]
          apply G₂.toCA.local_eq
          intro dx dy dz _ _ hdz
          have hdz' : |dz| ≤ (s : ℤ) := le_trans hdz (by exact_mod_cast h₂.1)
          have := abs_le.mp hdz'
          exact huG_eq (x + dx) (y + dy) ((k.val : ℤ) - ((r + s : ℕ) : ℤ) + dz)
            (by push_cast; omega) (by have := k.isLt; push_cast; omega)
      right_inv := fun d ⟨⟨w₁, hw₁⟩, ⟨u₂, hu₂⟩⟩ => by
        let u₁ : Config3 A := shift3 (0, 0, -2 * (s : ℤ)) (G₁.toCA.toFun w₁)
        let u₂' : Config3 A := shift3 (0, 0, (r : ℤ)) u₂
        let uStar : Config3 A := fun ⟨x, y, z⟩ =>
          if z < 2 * (s : ℤ) - (r : ℤ) then u₂' (x, y, z) else u₁ (x, y, z)
        let wStar : Config3 A := G₁.invCA.toFun uStar
        have huStar_eq : ∀ x y : ℤ,
            (∀ i : Fin (2 * s), (d (x, y)).2.1 i = uStar (x, y, (i.val : ℤ) - (r : ℤ))) ∧
            (∀ j : Fin (2 * r), (d (x, y)).1.2 j = uStar (x, y, (j.val : ℤ) + 2 * (s : ℤ) - (r : ℤ))) := by
          intro x y
          constructor
          · intro i; dsimp only [uStar]
            rw [if_pos (by have := i.isLt; omega)]
            dsimp only [u₂', shift3]; rw [add_zero, add_zero, sub_add_cancel]; exact (hu₂ x y).1 i
          · intro j; dsimp only [uStar]
            rw [if_neg (by omega)]
            dsimp only [u₁, shift3]; rw [add_zero, add_zero]
            have hz : (j.val : ℤ) + 2 * (s : ℤ) - (r : ℤ) + -2 * (s : ℤ) = (j.val : ℤ) - (r : ℤ) := by ring
            rw [hz]; exact (hw₁ x y).2 j
        -- cInv is the image of d under invMap, witnessed by wStar
        let cInv : Config2 ((Fin (2 * (r + s)) → A) × (Fin (2 * (r + s)) → A)) :=
          fun ⟨x, y⟩ =>
            (fun i : Fin (2 * (r + s)) =>
              if hi : i.val < 2 * s then G₁.invCA.toFun (uGlue d) (x, y, (i.val : ℤ))
              else (d (x, y)).1.1 ⟨i.val - 2 * s, by omega⟩,
             fun j : Fin (2 * (r + s)) =>
              if hj : j.val < 2 * s then (d (x, y)).2.2 ⟨j.val, hj⟩
              else G₂.toCA.toFun (uGlue d) (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ)))
        have hcInv_wit : ∀ x y : ℤ,
            (∀ i : Fin (2 * (r + s)), (cInv (x, y)).1 i = wStar (x, y, (i.val : ℤ))) ∧
            (∀ j : Fin (2 * (r + s)), (cInv (x, y)).2 j = (G₂.comp G₁).toCA.toFun wStar (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ))) := by
          intro x y
          constructor
          · intro i; dsimp only [cInv]
            split_ifs with hi
            · apply G₁.invCA.local_eq
              intro dx dy dz _ _ hdz
              have hdz' : |dz| ≤ (r : ℤ) := le_trans hdz (by exact_mod_cast h₁.2)
              have := abs_le.mp hdz'
              exact huGlue_eq d uStar huStar_eq (x + dx) (y + dy) ((i.val : ℤ) + dz) (by omega) (by omega)
            · have hw1_inv : G₁.invCA.toFun u₁ (x, y, (i.val : ℤ)) = w₁ (x, y, (i.val : ℤ) - 2 * (s : ℤ)) := by
                dsimp only [u₁]; rw [G₁.invCA.shift_eq, G₁.left_inv]
                dsimp only [shift3]; rw [add_zero, add_zero]
                have hz : (i.val : ℤ) + -2 * (s : ℤ) = (i.val : ℤ) - 2 * (s : ℤ) := by ring
                rw [hz]
              have heq : wStar (x, y, (i.val : ℤ)) = G₁.invCA.toFun u₁ (x, y, (i.val : ℤ)) := by
                apply G₁.invCA.local_eq
                intro dx dy dz _ _ hdz
                have hdz' : |dz| ≤ (r : ℤ) := le_trans hdz (by exact_mod_cast h₁.2)
                have := abs_le.mp hdz'
                dsimp only [uStar]; rw [if_neg (by omega)]
              rw [heq, hw1_inv, (hw₁ x y).1]
              have hz : ((i.val - 2 * s : ℕ) : ℤ) = (i.val : ℤ) - 2 * (s : ℤ) := by omega
              rw [hz]
          · intro j; dsimp only [cInv]
            have hcomp : (G₂.comp G₁).toCA.toFun wStar = G₂.toCA.toFun uStar := by
              dsimp only [RevCA3.comp, CA3.comp, wStar]; rw [G₁.right_inv]
            rw [hcomp]
            split_ifs with hj
            · have hv2 : G₂.toCA.toFun u₂' (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ)) =
                  G₂.toCA.toFun u₂ (x, y, (j.val : ℤ) - (s : ℤ)) := by
                dsimp only [u₂']; rw [G₂.toCA.shift_eq]; dsimp only [shift3]
                rw [add_zero, add_zero]
                have hz : (j.val : ℤ) - ((r + s : ℕ) : ℤ) + (r : ℤ) = (j.val : ℤ) - (s : ℤ) := by push_cast; ring
                rw [hz]
              have heq : G₂.toCA.toFun uStar (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ)) =
                  G₂.toCA.toFun u₂' (x, y, (j.val : ℤ) - ((r + s : ℕ) : ℤ)) := by
                apply G₂.toCA.local_eq
                intro dx dy dz _ _ hdz
                have hdz' : |dz| ≤ (s : ℤ) := le_trans hdz (by exact_mod_cast h₂.1)
                have := abs_le.mp hdz'
                dsimp only [uStar]; rw [if_pos (by push_cast; omega)]
              rw [heq, hv2, (hu₂ x y).2 ⟨j.val, hj⟩]
            · apply G₂.toCA.local_eq
              intro dx dy dz _ _ hdz
              have hdz' : |dz| ≤ (s : ℤ) := le_trans hdz (by exact_mod_cast h₂.1)
              have := abs_le.mp hdz'
              exact huGlue_eq d uStar huStar_eq (x + dx) (y + dy)
                ((j.val : ℤ) - ((r + s : ℕ) : ℤ) + dz) (by push_cast; omega) (by have := j.isLt; push_cast; omega)
        funext ⟨x, y⟩
        dsimp only
        apply Prod.ext <;> apply Prod.ext <;> (funext k; dsimp only)
        · have hnot : ¬ (2 * s + k.val < 2 * s) := by omega
          rw [dif_neg hnot]
          exact congr_arg (d (x, y)).1.1 (Fin.ext (by dsimp only; omega))
        · change uFull cInv (x, y, 2 * (s : ℤ) - (r : ℤ) + (k.val : ℤ)) = (d (x, y)).1.2 k
          rw [huFull_eq cInv wStar hcInv_wit x y _ (by omega) (by have := k.isLt; omega)]
          have : G₁.toCA.toFun wStar = uStar := G₁.right_inv uStar
          rw [this, (huStar_eq x y).2 k]
          have hz : 2 * (s : ℤ) - (r : ℤ) + (k.val : ℤ) = (k.val : ℤ) + 2 * (s : ℤ) - (r : ℤ) := by ring
          rw [hz]
        · change uFull cInv (x, y, -(r : ℤ) + (k.val : ℤ)) = (d (x, y)).2.1 k
          rw [huFull_eq cInv wStar hcInv_wit x y _ (by omega) (by have := k.isLt; omega)]
          have : G₁.toCA.toFun wStar = uStar := G₁.right_inv uStar
          rw [this, (huStar_eq x y).1 k]
          have hz : -(r : ℤ) + (k.val : ℤ) = (k.val : ℤ) - (r : ℤ) := by ring
          rw [hz]
        · rw [dif_pos k.isLt] }

/-- Every finite composition of cell permutations and generalized partial shifts has a slice space
    `ℛ_r` (for some `r ≥ 1`) conjugate to a 2D full shift over a finite nonempty alphabet. -/
theorem sliceSpace_of_compOfElemLayers {A : Type*} [Fintype A] [Nonempty A]
    (G : RevCA3 A) (hG : IsCompOfElemLayers G.toCA.toFun) :
    ∃ (r : ℕ) (_ : 0 < r) (B : Type) (_ : Fintype B) (_ : Nonempty B),
      Nonempty (Conj2 (SliceSpace r G) (FullShift2 B)) := by
  classical
  rcases hG with ⟨fs, hfs, hcomp⟩
  suffices h : ∀ (ls : List (Config3 A → Config3 A)), (∀ f ∈ ls, IsElemLayer f) →
      ∃ (H : RevCA3 A) (r : ℕ) (_ : 0 < r),
        H.toCA.toFun = ls.foldr (fun f acc => f ∘ acc) id ∧
        H.zBound r ∧
        ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B),
          Nonempty (Conj2 (SliceSpace r H) (FullShift2 B)) by
    rcases h fs hfs with ⟨H, r, hr, hHfun, _, B, hBfin, hBne, ⟨e⟩⟩
    have hEq : SliceSpace r G = SliceSpace r H := sliceSpace_congr r (hcomp.symm.trans hHfun.symm)
    refine ⟨r, hr, B, hBfin, hBne, ?_⟩
    rw [hEq]
    exact ⟨e⟩
  intro ls
  induction ls with
  | nil =>
    intro _
    refine ⟨cellPermCA (Equiv.refl A), 1, Nat.one_pos, rfl, ⟨by simp [cellPermCA], by simp [cellPermCA]⟩,
      Fin (3 * 1) → ULift (Fin (Fintype.card A)), inferInstance, ?_, ?_⟩
    · have : Nonempty (Fin (Fintype.card A)) := ⟨⟨0, Fintype.card_pos⟩⟩
      exact ⟨fun _ => ULift.up ⟨0, Fintype.card_pos⟩⟩
    · let eA : A ≃ ULift (Fin (Fintype.card A)) := (Fintype.equivFin A).trans Equiv.ulift.symm
      exact ⟨(sliceSpace_cellPerm 1 (Equiv.refl A)).trans
        (Conj2.ofEquiv (Equiv.arrowCongr (Equiv.refl _) eA))⟩
  | cons f rest ih =>
    intro hmem
    have hf : IsElemLayer f := hmem f List.mem_cons_self
    have hrest : ∀ g ∈ rest, IsElemLayer g := fun g hg => hmem g (List.mem_cons_of_mem f hg)
    rcases ih hrest with ⟨H₁, r₁, hr₁, hH₁fun, hH₁z, B₁, hB₁fin, hB₁ne, ⟨e₁⟩⟩
    -- Build canonical RevCA3 H₂ for f with zBound r₂ and Conj2 to a full shift FullShift2 B₂
    have hlayer : ∃ (H₂ : RevCA3 A) (r₂ : ℕ) (_ : 0 < r₂),
        H₂.toCA.toFun = f ∧ H₂.zBound r₂ ∧
        ∃ (B₂ : Type) (_ : Fintype B₂) (_ : Nonempty B₂),
          Nonempty (Conj2 (SliceSpace r₂ H₂) (FullShift2 B₂)) := by
      rcases hf with ⟨π, rfl⟩ | ⟨ι, hι, B, hBfin, e, v, rfl⟩
      · refine ⟨cellPermCA π, 1, Nat.one_pos, rfl, ⟨by simp [cellPermCA], by simp [cellPermCA]⟩,
          Fin (3 * 1) → ULift (Fin (Fintype.card A)), inferInstance, ?_, ?_⟩
        · exact ⟨fun _ => ULift.up ⟨0, Fintype.card_pos⟩⟩
        · let eA : A ≃ ULift (Fin (Fintype.card A)) := (Fintype.equivFin A).trans Equiv.ulift.symm
          exact ⟨(sliceSpace_cellPerm 1 π).trans
            (Conj2.ofEquiv (Equiv.arrowCongr (Equiv.refl _) eA))⟩
      · let r₂ := max 1 (maxZRad v)
        have hr₂ : 0 < r₂ := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
        have hz₂ : (partialShiftCA e v).zBound r₂ :=
          ⟨le_max_right _ _, le_max_right _ _⟩
        haveI : ∀ i : ι, Finite (TrackDom r₂ (v i).2.2) := fun i => finite_trackDom r₂ (v i).2.2
        letI : ∀ i : ι, Fintype (TrackDom r₂ (v i).2.2) := fun i => Fintype.ofFinite _
        obtain ⟨a₀⟩ := ‹Nonempty A›
        refine ⟨partialShiftCA e v, r₂, hr₂, rfl, hz₂,
          ∀ i : ι, TrackDom r₂ (v i).2.2 → B i, inferInstance, ⟨fun i _ => e a₀ i⟩,
          ⟨sliceSpace_partialShift e v r₂⟩⟩
    rcases hlayer with ⟨H₂, r₂, hr₂, hH₂fun, hH₂z, B₂, hB₂fin, hB₂ne, ⟨e₂⟩⟩
    refine ⟨H₂.comp H₁, r₁ + r₂, by omega, ?_, RevCA3.zBound_comp hH₁z hH₂z,
      B₁ × B₂, inferInstance, ⟨⟨Classical.arbitrary B₁, Classical.arbitrary B₂⟩⟩, ?_⟩
    · funext c
      change H₂.toCA.toFun (H₁.toCA.toFun c) = f (List.foldr (fun f acc => f ∘ acc) id rest c)
      rw [hH₁fun, hH₂fun]
    · exact ⟨(sliceSpace_comp H₁ H₂ r₁ r₂ hH₁z hH₂z).trans
        ((e₁.prod e₂).trans (Conj2.prodFull B₁ B₂))⟩

/-! ### Part 4: The 3D counterexample CA (Equation 16) and its slice space -/

/-- Layerwise 2D slice of a 3D configuration at height `z`. -/
abbrev layer2 {A : Type*} (w : Config3 A) (z : ℤ) : Config2 A :=
  fun p => w (p.1, p.2, z)

section AbstractLayerCA

variable {SymX' SymY' T' : Type*} {SX : Set (Config2 SymX')} {SY : Set (Config2 SymY')}
  (Φ : Conj2 (ProdShift2 SX SY) (FullShift2 T'))

/-- Apply `Φ⁻¹` to horizontal layer `z` of `w`, returning the `(X, Y)` pair at `(x, y)`. -/
def invLayer (w : Config3 T') (z : ℤ) : Config2 (SymX' × SymY') :=
  Φ.invMap.toFun (layer2 w z)

/-- Abstract layer-shift 3D reversible CA built from a 2D conjugacy `Φ : SX × SY ≃ FullShift2 T'`:
    `(Fw)_z = Φ(X_z, Y_{z+1})` where `(X_z, Y_z) = Φ⁻¹(w_z)`. -/
def layerShiftCA : RevCA3 T' where
  toCA :=
    { toFun := fun w ⟨x, y, z⟩ =>
        Φ.toMap.toFun
          (fun p => ((invLayer Φ w z p).1, (invLayer Φ w (z + 1) p).2)) (x, y)
      shift_eq := fun ⟨vx, vy, vz⟩ w => by
        funext ⟨x, y, z⟩
        dsimp only [shift3]
        have h1 : (fun p : ℤ × ℤ =>
            ((invLayer Φ (shift3 (vx, vy, vz) w) z p).1,
             (invLayer Φ (shift3 (vx, vy, vz) w) (z + 1) p).2)) =
            shift2 (vx, vy) (fun p =>
              ((invLayer Φ w (z + vz) p).1,
               (invLayer Φ w (z + vz + 1) p).2)) := by
          funext p
          dsimp only [invLayer, shift2]
          have hl1 : layer2 (shift3 (vx, vy, vz) w) z = shift2 (vx, vy) (layer2 w (z + vz)) := rfl
          have hl2 : layer2 (shift3 (vx, vy, vz) w) (z + 1) = shift2 (vx, vy) (layer2 w (z + vz + 1)) := by
            funext q; dsimp only [layer2, shift3, shift2]; rw [show z + 1 + vz = z + vz + 1 by ring]
          rw [hl1, hl2]
          have hL := congr_fun (Φ.invMap.shift_eq (vx, vy) (layer2 w (z + vz)) trivial) p
          have hR := congr_fun (Φ.invMap.shift_eq (vx, vy) (layer2 w (z + vz + 1)) trivial) p
          apply Prod.ext
          · dsimp only; exact congr_arg Prod.fst hL
          · dsimp only; exact congr_arg Prod.snd hR
        rw [h1]
        have hmem : (fun p => ((invLayer Φ w (z + vz) p).1, (invLayer Φ w (z + vz + 1) p).2)) ∈
            ProdShift2 SX SY :=
          ⟨(Φ.invMap.mapsTo (layer2 w (z + vz)) trivial).1,
           (Φ.invMap.mapsTo (layer2 w (z + vz + 1)) trivial).2⟩
        exact congr_fun (Φ.toMap.shift_eq (vx, vy) _ hmem) (x, y)
      xyRadius := Φ.invMap.radius + Φ.toMap.radius
      zRadius := 1
      local_eq := fun w₁ w₂ ⟨x, y, z⟩ h => by
        have hmem₁ : (fun p => ((invLayer Φ w₁ z p).1, (invLayer Φ w₁ (z + 1) p).2)) ∈ ProdShift2 SX SY :=
          ⟨(Φ.invMap.mapsTo (layer2 w₁ z) trivial).1, (Φ.invMap.mapsTo (layer2 w₁ (z + 1)) trivial).2⟩
        have hmem₂ : (fun p => ((invLayer Φ w₂ z p).1, (invLayer Φ w₂ (z + 1) p).2)) ∈ ProdShift2 SX SY :=
          ⟨(Φ.invMap.mapsTo (layer2 w₂ z) trivial).1, (Φ.invMap.mapsTo (layer2 w₂ (z + 1)) trivial).2⟩
        apply Φ.toMap.local_eq _ hmem₁ _ hmem₂ (x, y)
        intro dx dy hdx hdy
        dsimp only [invLayer]
        apply Prod.ext
        · dsimp only
          apply congr_arg Prod.fst
          apply Φ.invMap.local_eq _ trivial _ trivial (x + dx, y + dy)
          intro ex ey hex hey
          have hbox := h (dx + ex) (dy + ey) 0
            (by have := abs_add_le dx ex; push_cast; linarith)
            (by have := abs_add_le dy ey; push_cast; linarith) (by simp)
          simpa [layer2, add_assoc] using hbox
        · dsimp only
          apply congr_arg Prod.snd
          apply Φ.invMap.local_eq _ trivial _ trivial (x + dx, y + dy)
          intro ex ey hex hey
          have hbox := h (dx + ex) (dy + ey) 1
            (by have := abs_add_le dx ex; push_cast; linarith)
            (by have := abs_add_le dy ey; push_cast; linarith) (by norm_num)
          simpa [layer2, add_assoc] using hbox }
  invCA :=
    { toFun := fun w ⟨x, y, z⟩ =>
        Φ.toMap.toFun
          (fun p => ((invLayer Φ w z p).1, (invLayer Φ w (z - 1) p).2)) (x, y)
      shift_eq := fun ⟨vx, vy, vz⟩ w => by
        funext ⟨x, y, z⟩
        dsimp only [shift3]
        have h1 : (fun p : ℤ × ℤ =>
            ((invLayer Φ (shift3 (vx, vy, vz) w) z p).1,
             (invLayer Φ (shift3 (vx, vy, vz) w) (z - 1) p).2)) =
            shift2 (vx, vy) (fun p =>
              ((invLayer Φ w (z + vz) p).1,
               (invLayer Φ w (z + vz - 1) p).2)) := by
          funext p
          dsimp only [invLayer, shift2]
          have hl1 : layer2 (shift3 (vx, vy, vz) w) z = shift2 (vx, vy) (layer2 w (z + vz)) := rfl
          have hl2 : layer2 (shift3 (vx, vy, vz) w) (z - 1) = shift2 (vx, vy) (layer2 w (z + vz - 1)) := by
            funext q; dsimp only [layer2, shift3, shift2]; rw [show z - 1 + vz = z + vz - 1 by ring]
          rw [hl1, hl2]
          have hL := congr_fun (Φ.invMap.shift_eq (vx, vy) (layer2 w (z + vz)) trivial) p
          have hR := congr_fun (Φ.invMap.shift_eq (vx, vy) (layer2 w (z + vz - 1)) trivial) p
          apply Prod.ext
          · dsimp only; exact congr_arg Prod.fst hL
          · dsimp only; exact congr_arg Prod.snd hR
        rw [h1]
        have hmem : (fun p => ((invLayer Φ w (z + vz) p).1, (invLayer Φ w (z + vz - 1) p).2)) ∈
            ProdShift2 SX SY :=
          ⟨(Φ.invMap.mapsTo (layer2 w (z + vz)) trivial).1,
           (Φ.invMap.mapsTo (layer2 w (z + vz - 1)) trivial).2⟩
        exact congr_fun (Φ.toMap.shift_eq (vx, vy) _ hmem) (x, y)
      xyRadius := Φ.invMap.radius + Φ.toMap.radius
      zRadius := 1
      local_eq := fun w₁ w₂ ⟨x, y, z⟩ h => by
        have hmem₁ : (fun p => ((invLayer Φ w₁ z p).1, (invLayer Φ w₁ (z - 1) p).2)) ∈ ProdShift2 SX SY :=
          ⟨(Φ.invMap.mapsTo (layer2 w₁ z) trivial).1, (Φ.invMap.mapsTo (layer2 w₁ (z - 1)) trivial).2⟩
        have hmem₂ : (fun p => ((invLayer Φ w₂ z p).1, (invLayer Φ w₂ (z - 1) p).2)) ∈ ProdShift2 SX SY :=
          ⟨(Φ.invMap.mapsTo (layer2 w₂ z) trivial).1, (Φ.invMap.mapsTo (layer2 w₂ (z - 1)) trivial).2⟩
        apply Φ.toMap.local_eq _ hmem₁ _ hmem₂ (x, y)
        intro dx dy hdx hdy
        dsimp only [invLayer]
        apply Prod.ext
        · dsimp only
          apply congr_arg Prod.fst
          apply Φ.invMap.local_eq _ trivial _ trivial (x + dx, y + dy)
          intro ex ey hex hey
          have hbox := h (dx + ex) (dy + ey) 0
            (by have := abs_add_le dx ex; push_cast; linarith)
            (by have := abs_add_le dy ey; push_cast; linarith) (by simp)
          simpa [layer2, add_assoc] using hbox
        · dsimp only
          apply congr_arg Prod.snd
          apply Φ.invMap.local_eq _ trivial _ trivial (x + dx, y + dy)
          intro ex ey hex hey
          have hbox := h (dx + ex) (dy + ey) (-1)
            (by have := abs_add_le dx ex; push_cast; linarith)
            (by have := abs_add_le dy ey; push_cast; linarith) (by norm_num)
          simpa [layer2, add_assoc, sub_eq_add_neg] using hbox }
  left_inv w := by
    funext ⟨x, y, z⟩
    dsimp only
    have hLayer : ∀ z' : ℤ,
        invLayer Φ (fun ⟨x', y', z''⟩ =>
          Φ.toMap.toFun (fun p => ((invLayer Φ w z'' p).1, (invLayer Φ w (z'' + 1) p).2)) (x', y')) z' =
        fun p => ((invLayer Φ w z' p).1, (invLayer Φ w (z' + 1) p).2) := by
      intro z'
      have hmem : (fun p => ((invLayer Φ w z' p).1, (invLayer Φ w (z' + 1) p).2)) ∈ ProdShift2 SX SY :=
        ⟨(Φ.invMap.mapsTo (layer2 w z') trivial).1,
         (Φ.invMap.mapsTo (layer2 w (z' + 1)) trivial).2⟩
      exact Φ.left_inv _ hmem
    rw [hLayer z, hLayer (z - 1)]
    dsimp only
    rw [sub_add_cancel]
    have hpair : (fun p => ((invLayer Φ w z p).1, (invLayer Φ w z p).2)) = invLayer Φ w z := rfl
    rw [hpair]
    exact congr_fun (Φ.right_inv (layer2 w z) trivial) (x, y)
  right_inv w := by
    funext ⟨x, y, z⟩
    dsimp only
    have hLayer : ∀ z' : ℤ,
        invLayer Φ (fun ⟨x', y', z''⟩ =>
          Φ.toMap.toFun (fun p => ((invLayer Φ w z'' p).1, (invLayer Φ w (z'' - 1) p).2)) (x', y')) z' =
        fun p => ((invLayer Φ w z' p).1, (invLayer Φ w (z' - 1) p).2) := by
      intro z'
      have hmem : (fun p => ((invLayer Φ w z' p).1, (invLayer Φ w (z' - 1) p).2)) ∈ ProdShift2 SX SY :=
        ⟨(Φ.invMap.mapsTo (layer2 w z') trivial).1,
         (Φ.invMap.mapsTo (layer2 w (z' - 1)) trivial).2⟩
      exact Φ.left_inv _ hmem
    rw [hLayer z, hLayer (z + 1)]
    dsimp only
    rw [add_sub_cancel_right]
    have hpair : (fun p => ((invLayer Φ w z p).1, (invLayer Φ w z p).2)) = invLayer Φ w z := rfl
    rw [hpair]
    exact congr_fun (Φ.right_inv (layer2 w z) trivial) (x, y)

/-- Helper: `invLayer Φ ((layerShiftCA Φ).toCA.toFun w) z` splits into `(X_z, Y_{z+1})`. -/
lemma invLayer_layerShift (w : Config3 T') (z : ℤ) :
    invLayer Φ ((layerShiftCA Φ).toCA.toFun w) z =
      fun p => ((invLayer Φ w z p).1, (invLayer Φ w (z + 1) p).2) := by
  have hmem : (fun p => ((invLayer Φ w z p).1, (invLayer Φ w (z + 1) p).2)) ∈ ProdShift2 SX SY :=
    ⟨(Φ.invMap.mapsTo (layer2 w z) trivial).1,
     (Φ.invMap.mapsTo (layer2 w (z + 1)) trivial).2⟩
  exact Φ.left_inv _ hmem

/-- Fine-grid slice space of `layerShiftCA Φ`:
    `ℛ_p(F) ≃ SX × ℱ_{T'^{3p - 1}}` for every `p ≥ 1`. -/
def sliceSpace_layerShift_fine (defX : SymX') (defY : SymY')
    (hdefY : (fun _ : ℤ × ℤ => defY) ∈ SY) (p : ℕ) (hp : 0 < p) :
    Conj2 (SliceSpace p (layerShiftCA Φ))
          (ProdShift2 SX (FullShift2 (Fin (3 * p - 1) → T'))) where
  toMap :=
    { toFun := fun c pos =>
        ((Φ.invMap.toFun (fun q => (c q).2 ⟨0, by omega⟩) pos).1,
         fun k =>
          if hk : k.val < p - 1 then
            Φ.toMap.toFun
              (fun q =>
                ((Φ.invMap.toFun (fun r => (c r).2 ⟨k.val + 1, by omega⟩) q).1,
                 (Φ.invMap.toFun (fun r => (c r).2 ⟨k.val, by omega⟩) q).2)) pos
          else
            (c pos).1 ⟨k.val - (p - 1), by omega⟩)
      mapsTo := fun c _ => by
        refine ⟨?_, trivial⟩
        exact (Φ.invMap.mapsTo (fun q => (c q).2 ⟨0, by omega⟩) trivial).1
      shift_eq := fun v c _ => by
        funext pos
        dsimp only [shift2]
        apply Prod.ext
        · dsimp only
          exact congr_arg Prod.fst (congr_fun (Φ.invMap.shift_eq v (fun q => (c q).2 ⟨0, by omega⟩) trivial) pos)
        · funext k; dsimp only
          split_ifs with hk
          · have hsh : (fun q =>
                ((Φ.invMap.toFun (fun r => (c (r.1 + v.1, r.2 + v.2)).2 ⟨k.val + 1, by omega⟩) q).1,
                 (Φ.invMap.toFun (fun r => (c (r.1 + v.1, r.2 + v.2)).2 ⟨k.val, by omega⟩) q).2)) =
                shift2 v (fun q =>
                  ((Φ.invMap.toFun (fun r => (c r).2 ⟨k.val + 1, by omega⟩) q).1,
                   (Φ.invMap.toFun (fun r => (c r).2 ⟨k.val, by omega⟩) q).2)) := by
              funext q
              dsimp only [shift2]
              have h1 := congr_fun (Φ.invMap.shift_eq v (fun r => (c r).2 ⟨k.val + 1, by omega⟩) trivial) q
              have h2 := congr_fun (Φ.invMap.shift_eq v (fun r => (c r).2 ⟨k.val, by omega⟩) trivial) q
              apply Prod.ext
              · dsimp only; exact congr_arg Prod.fst h1
              · dsimp only; exact congr_arg Prod.snd h2
            rw [hsh]
            have hmem : (fun q =>
                ((Φ.invMap.toFun (fun r => (c r).2 ⟨k.val + 1, by omega⟩) q).1,
                 (Φ.invMap.toFun (fun r => (c r).2 ⟨k.val, by omega⟩) q).2)) ∈ ProdShift2 SX SY :=
              ⟨(Φ.invMap.mapsTo _ trivial).1, (Φ.invMap.mapsTo _ trivial).2⟩
            exact congr_fun (Φ.toMap.shift_eq v _ hmem) pos
          · rfl
      radius := Φ.invMap.radius + Φ.toMap.radius
      local_eq := fun c₁ _ c₂ _ pos h => by
        apply Prod.ext
        · dsimp only
          apply congr_arg Prod.fst
          apply Φ.invMap.local_eq _ trivial _ trivial pos
          intro dx dy hdx hdy
          exact congr_arg (fun x => x.2 ⟨0, by omega⟩)
            (h dx dy (le_trans hdx (by exact_mod_cast Nat.le_add_right _ _))
                     (le_trans hdy (by exact_mod_cast Nat.le_add_right _ _)))
        · funext k; dsimp only
          split_ifs with hk
          · have hmem₁ : (fun q =>
                ((Φ.invMap.toFun (fun r => (c₁ r).2 ⟨k.val + 1, by omega⟩) q).1,
                 (Φ.invMap.toFun (fun r => (c₁ r).2 ⟨k.val, by omega⟩) q).2)) ∈ ProdShift2 SX SY :=
              ⟨(Φ.invMap.mapsTo _ trivial).1, (Φ.invMap.mapsTo _ trivial).2⟩
            have hmem₂ : (fun q =>
                ((Φ.invMap.toFun (fun r => (c₂ r).2 ⟨k.val + 1, by omega⟩) q).1,
                 (Φ.invMap.toFun (fun r => (c₂ r).2 ⟨k.val, by omega⟩) q).2)) ∈ ProdShift2 SX SY :=
              ⟨(Φ.invMap.mapsTo _ trivial).1, (Φ.invMap.mapsTo _ trivial).2⟩
            apply Φ.toMap.local_eq _ hmem₁ _ hmem₂ pos
            intro dx dy hdx hdy
            dsimp only
            apply Prod.ext
            · dsimp only
              apply congr_arg Prod.fst
              apply Φ.invMap.local_eq _ trivial _ trivial (pos.1 + dx, pos.2 + dy)
              intro ex ey hex hey
              have hbox := h (dx + ex) (dy + ey)
                (by have := abs_add_le dx ex; push_cast; linarith)
                (by have := abs_add_le dy ey; push_cast; linarith)
              simpa [add_assoc] using congr_arg (fun x => x.2 ⟨k.val + 1, by omega⟩) hbox
            · dsimp only
              apply congr_arg Prod.snd
              apply Φ.invMap.local_eq _ trivial _ trivial (pos.1 + dx, pos.2 + dy)
              intro ex ey hex hey
              have hbox := h (dx + ex) (dy + ey)
                (by have := abs_add_le dx ex; push_cast; linarith)
                (by have := abs_add_le dy ey; push_cast; linarith)
              simpa [add_assoc] using congr_arg (fun x => x.2 ⟨k.val, by omega⟩) hbox
          · have h0 := h 0 0 (by simp; positivity) (by simp; positivity)
            simp only [add_zero] at h0; rw [h0] }
  invMap :=
    { toFun := fun d pos =>
        (fun i => (d pos).2 ⟨i.val + (p - 1), by omega⟩,
         fun j =>
          Φ.toMap.toFun
            (fun q =>
              (if hj : j.val = 0 then (d q).1
               else (Φ.invMap.toFun (fun r => (d r).2 ⟨j.val - 1, by omega⟩) q).1,
               (Φ.invMap.toFun (fun r => (d r).2 ⟨j.val, by omega⟩) q).2)) pos)
      mapsTo := fun d ⟨hdX, _⟩ => by
        let t0 : Config2 T' :=
          Φ.toMap.toFun (fun q => ((d q).1, defY))
        let tDef : Config2 T' :=
          Φ.toMap.toFun (fun _ => (defX, defY))
        let w : Config3 T' := fun ⟨x, y, z⟩ =>
          if h1 : 1 - (p : ℤ) ≤ z ∧ z < 2 * (p : ℤ) then
            (d (x, y)).2 ⟨(z + (p : ℤ) - 1).toNat, by omega⟩
          else if z = -(p : ℤ) then
            t0 (x, y)
          else
            tDef (x, y)
        have ht0_inv : Φ.invMap.toFun t0 = fun q => ((d q).1, defY) :=
          Φ.left_inv _ ⟨hdX, hdefY⟩
        refine ⟨w, fun x y => ⟨fun i => ?_, fun j => ?_⟩⟩
        · dsimp only [w]
          have h1 : 1 - (p : ℤ) ≤ (i.val : ℤ) ∧ (i.val : ℤ) < 2 * (p : ℤ) := by
            have := i.isLt; constructor <;> omega
          rw [dif_pos h1]
          exact congr_arg (d (x, y)).2 (Fin.ext (by dsimp only; omega))
        · dsimp only [layerShiftCA]
          congr 1; funext q
          apply Prod.ext
          · split_ifs with hj
            · have hzm : (j.val : ℤ) - (p : ℤ) = -(p : ℤ) := by omega
              have hlay : layer2 w ((j.val : ℤ) - (p : ℤ)) = t0 := by
                funext r; dsimp only [layer2, w]; rw [hzm]
                have hnot : ¬ (1 - (p : ℤ) ≤ -(p : ℤ) ∧ -(p : ℤ) < 2 * (p : ℤ)) := by omega
                rw [dif_neg hnot, if_pos rfl]
              dsimp only [invLayer]; rw [hlay, ht0_inv]
            · have h1 : 1 - (p : ℤ) ≤ (j.val : ℤ) - (p : ℤ) ∧ (j.val : ℤ) - (p : ℤ) < 2 * (p : ℤ) := by
                have := j.isLt; constructor <;> omega
              have hlay : layer2 w ((j.val : ℤ) - (p : ℤ)) = fun r => (d r).2 ⟨j.val - 1, by omega⟩ := by
                funext r; dsimp only [layer2, w]
                rw [dif_pos h1]
                exact congr_arg (d r).2 (Fin.ext (by dsimp only; omega))
              dsimp only [invLayer]; rw [hlay]
          · have h1 : 1 - (p : ℤ) ≤ (j.val : ℤ) - (p : ℤ) + 1 ∧ (j.val : ℤ) - (p : ℤ) + 1 < 2 * (p : ℤ) := by
              have := j.isLt; constructor <;> omega
            have hlay : layer2 w ((j.val : ℤ) - (p : ℤ) + 1) = fun r => (d r).2 ⟨j.val, by omega⟩ := by
              funext r; dsimp only [layer2, w]
              rw [dif_pos h1]
              exact congr_arg (d r).2 (Fin.ext (by dsimp only; omega))
            dsimp only [invLayer]; rw [hlay]
      shift_eq := fun v d ⟨hdX, _⟩ => by
        funext pos
        dsimp only [shift2]
        apply Prod.ext
        · rfl
        · funext j; dsimp only
          have hsh : (fun q =>
              (if hj : j.val = 0 then (d (q.1 + v.1, q.2 + v.2)).1
               else (Φ.invMap.toFun (fun r => (d (r.1 + v.1, r.2 + v.2)).2 ⟨j.val - 1, by omega⟩) q).1,
               (Φ.invMap.toFun (fun r => (d (r.1 + v.1, r.2 + v.2)).2 ⟨j.val, by omega⟩) q).2)) =
              shift2 v (fun q =>
                (if hj : j.val = 0 then (d q).1
                 else (Φ.invMap.toFun (fun r => (d r).2 ⟨j.val - 1, by omega⟩) q).1,
                 (Φ.invMap.toFun (fun r => (d r).2 ⟨j.val, by omega⟩) q).2)) := by
            funext q
            dsimp only [shift2]
            have h2 := congr_fun (Φ.invMap.shift_eq v (fun r => (d r).2 ⟨j.val, by omega⟩) trivial) q
            apply Prod.ext
            · dsimp only
              split_ifs with hj
              · rfl
              · exact congr_arg Prod.fst (congr_fun (Φ.invMap.shift_eq v (fun r => (d r).2 ⟨j.val - 1, by omega⟩) trivial) q)
            · dsimp only
              exact congr_arg Prod.snd h2
          rw [hsh]
          have hmem : (fun q =>
              (if hj : j.val = 0 then (d q).1
               else (Φ.invMap.toFun (fun r => (d r).2 ⟨j.val - 1, by omega⟩) q).1,
               (Φ.invMap.toFun (fun r => (d r).2 ⟨j.val, by omega⟩) q).2)) ∈ ProdShift2 SX SY := by
            refine ⟨?_, (Φ.invMap.mapsTo _ trivial).2⟩
            by_cases hj : j.val = 0
            · simpa [hj] using hdX
            · simpa [hj] using (Φ.invMap.mapsTo (fun r => (d r).2 ⟨j.val - 1, by omega⟩) trivial).1
          exact congr_fun (Φ.toMap.shift_eq v _ hmem) pos
      radius := Φ.invMap.radius + Φ.toMap.radius
      local_eq := fun d₁ ⟨hd₁, _⟩ d₂ ⟨hd₂, _⟩ pos h => by
        apply Prod.ext
        · funext i; dsimp only
          have h0 := h 0 0 (by simp; positivity) (by simp; positivity)
          simp only [add_zero] at h0; rw [h0]
        · funext j; dsimp only
          have hmem₁ : (fun q =>
              (if hj : j.val = 0 then (d₁ q).1
               else (Φ.invMap.toFun (fun r => (d₁ r).2 ⟨j.val - 1, by omega⟩) q).1,
               (Φ.invMap.toFun (fun r => (d₁ r).2 ⟨j.val, by omega⟩) q).2)) ∈ ProdShift2 SX SY := by
            refine ⟨?_, (Φ.invMap.mapsTo _ trivial).2⟩
            by_cases hj : j.val = 0
            · simpa [hj] using hd₁
            · simpa [hj] using (Φ.invMap.mapsTo (fun r => (d₁ r).2 ⟨j.val - 1, by omega⟩) trivial).1
          have hmem₂ : (fun q =>
              (if hj : j.val = 0 then (d₂ q).1
               else (Φ.invMap.toFun (fun r => (d₂ r).2 ⟨j.val - 1, by omega⟩) q).1,
               (Φ.invMap.toFun (fun r => (d₂ r).2 ⟨j.val, by omega⟩) q).2)) ∈ ProdShift2 SX SY := by
            refine ⟨?_, (Φ.invMap.mapsTo _ trivial).2⟩
            by_cases hj : j.val = 0
            · simpa [hj] using hd₂
            · simpa [hj] using (Φ.invMap.mapsTo (fun r => (d₂ r).2 ⟨j.val - 1, by omega⟩) trivial).1
          apply Φ.toMap.local_eq _ hmem₁ _ hmem₂ pos
          intro dx dy hdx hdy
          dsimp only
          apply Prod.ext
          · dsimp only
            split_ifs with hj
            · exact congr_arg Prod.fst (h dx dy
                (le_trans hdx (by exact_mod_cast Nat.le_add_left _ _))
                (le_trans hdy (by exact_mod_cast Nat.le_add_left _ _)))
            · apply congr_arg Prod.fst
              apply Φ.invMap.local_eq _ trivial _ trivial (pos.1 + dx, pos.2 + dy)
              intro ex ey hex hey
              have hbox := h (dx + ex) (dy + ey)
                (by have := abs_add_le dx ex; push_cast; linarith)
                (by have := abs_add_le dy ey; push_cast; linarith)
              simpa [add_assoc] using congr_arg (fun x => x.2 ⟨j.val - 1, by omega⟩) hbox
          · dsimp only
            apply congr_arg Prod.snd
            apply Φ.invMap.local_eq _ trivial _ trivial (pos.1 + dx, pos.2 + dy)
            intro ex ey hex hey
            have hbox := h (dx + ex) (dy + ey)
              (by have := abs_add_le dx ex; push_cast; linarith)
              (by have := abs_add_le dy ey; push_cast; linarith)
            simpa [add_assoc] using congr_arg (fun x => x.2 ⟨j.val, by omega⟩) hbox }
  left_inv := fun c ⟨w, hw⟩ => by
    have hc2 : ∀ j : Fin (2 * p), (fun q => (c q).2 j) = layer2 ((layerShiftCA Φ).toCA.toFun w) ((j.val : ℤ) - (p : ℤ)) :=
      fun j => funext fun ⟨x, y⟩ => (hw x y).2 j
    have hinv_c2 : ∀ j : Fin (2 * p),
        Φ.invMap.toFun (fun q => (c q).2 j) =
          fun q => ((invLayer Φ w ((j.val : ℤ) - (p : ℤ)) q).1,
                    (invLayer Φ w ((j.val : ℤ) - (p : ℤ) + 1) q).2) := by
      intro j; rw [hc2 j]; exact invLayer_layerShift Φ w ((j.val : ℤ) - (p : ℤ))
    have hT : ∀ (m : ℕ) (hm : m < 3 * p - 1),
        (fun q =>
          if hk : m < p - 1 then
            Φ.toMap.toFun
              (fun q' =>
                ((Φ.invMap.toFun (fun r => (c r).2 ⟨m + 1, by omega⟩) q').1,
                 (Φ.invMap.toFun (fun r => (c r).2 ⟨m, by omega⟩) q').2)) q
          else
            (c q).1 ⟨m - (p - 1), by omega⟩) =
        layer2 w ((m : ℤ) + 1 - (p : ℤ)) := by
      intro m hm
      funext q
      split_ifs with hk
      · rw [hinv_c2 ⟨m + 1, by omega⟩, hinv_c2 ⟨m, by omega⟩]
        dsimp only
        have hz1 : ((m + 1 : ℕ) : ℤ) - (p : ℤ) = (m : ℤ) + 1 - (p : ℤ) := by push_cast; ring
        have hz2 : (m : ℤ) - (p : ℤ) + 1 = (m : ℤ) + 1 - (p : ℤ) := by ring
        rw [hz1, hz2]
        have hpair : (fun q' => ((invLayer Φ w ((m : ℤ) + 1 - (p : ℤ)) q').1,
                                  (invLayer Φ w ((m : ℤ) + 1 - (p : ℤ)) q').2)) =
            Φ.invMap.toFun (layer2 w ((m : ℤ) + 1 - (p : ℤ))) := rfl
        rw [hpair]
        exact congr_fun (Φ.right_inv (layer2 w ((m : ℤ) + 1 - (p : ℤ))) trivial) q
      · rw [(hw q.1 q.2).1]
        have hz : ((m - (p - 1) : ℕ) : ℤ) = (m : ℤ) + 1 - (p : ℤ) := by omega
        dsimp only [layer2]; rw [hz]
    funext ⟨x, y⟩
    dsimp only
    apply Prod.ext <;> funext k <;> dsimp only
    · have hnot : ¬ (k.val + (p - 1) < p - 1) := by omega
      rw [dif_neg hnot]
      exact congr_arg (c (x, y)).1 (Fin.ext (by dsimp only; omega))
    · trans Φ.toMap.toFun (Φ.invMap.toFun (fun r => (c r).2 k)) (x, y)
      · congr 1; funext q
        rw [hinv_c2 k]
        apply Prod.ext
        · dsimp only
          by_cases hk0 : k.val = 0
          · rw [dif_pos hk0, hinv_c2 ⟨0, by omega⟩]; dsimp only; rw [hk0]
          · rw [dif_neg hk0, hT (k.val - 1) (by omega)]
            dsimp only [invLayer]
            have hz : ((k.val - 1 : ℕ) : ℤ) + 1 - (p : ℤ) = (k.val : ℤ) - (p : ℤ) := by omega
            rw [hz]
        · dsimp only
          rw [hT k.val (by omega)]
          dsimp only [invLayer]
          have hz : (k.val : ℤ) + 1 - (p : ℤ) = (k.val : ℤ) - (p : ℤ) + 1 := by ring
          rw [hz]
      · exact congr_fun (Φ.right_inv (fun r => (c r).2 k) trivial) (x, y)
  right_inv := fun d ⟨hdX, _⟩ => by
    have hinv_img : ∀ (m : ℕ) (hm : m < 2 * p),
        Φ.invMap.toFun (fun r =>
          Φ.toMap.toFun (fun q =>
            (if hj : m = 0 then (d q).1
             else (Φ.invMap.toFun (fun r' => (d r').2 ⟨m - 1, by omega⟩) q).1,
             (Φ.invMap.toFun (fun r' => (d r').2 ⟨m, by omega⟩) q).2)) r) =
          fun q =>
            (if hj : m = 0 then (d q).1
             else (Φ.invMap.toFun (fun r' => (d r').2 ⟨m - 1, by omega⟩) q).1,
             (Φ.invMap.toFun (fun r' => (d r').2 ⟨m, by omega⟩) q).2) := by
      intro m hm
      refine Φ.left_inv _ ⟨?_, (Φ.invMap.mapsTo _ trivial).2⟩
      by_cases hj : m = 0
      · simpa [hj] using hdX
      · simpa [hj] using (Φ.invMap.mapsTo (fun r' => (d r').2 ⟨m - 1, by omega⟩) trivial).1
    funext ⟨x, y⟩
    dsimp only
    apply Prod.ext
    · dsimp only
      rw [hinv_img 0 (by omega)]; simp
    · funext k; dsimp only
      by_cases hk : k.val < p - 1
      · rw [dif_pos hk, hinv_img (k.val + 1) (by omega), hinv_img k.val (by omega)]
        dsimp only
        have hne : k.val + 1 ≠ 0 := Nat.succ_ne_zero _
        simp only [hne, ↓reduceDIte, Nat.add_sub_cancel]
        have hpair : (fun q => ((Φ.invMap.toFun (fun r => (d r).2 k) q).1,
                                (Φ.invMap.toFun (fun r => (d r).2 k) q).2)) =
            Φ.invMap.toFun (fun r => (d r).2 k) := rfl
        rw [hpair]
        exact congr_fun (Φ.right_inv (fun r => (d r).2 k) trivial) (x, y)
      · rw [dif_neg hk]
        exact congr_arg (d (x, y)).2 (Fin.ext (by dsimp only; omega))

end AbstractLayerCA

/-- The 3D reversible cellular automaton `F` of Equation (16):
    `(Fw)_z = Φ(X_z, Y_{z+1})` where `(X_z, Y_z) = Φ⁻¹(w_z)`. -/
noncomputable def counterexampleCA : RevCA3 AlphaT :=
  layerShiftCA PhiConj

/-- Fine-grid slice space of `counterexampleCA`:
    `ℛ_p(F) ≃ X × ℱ_{T^{3p - 1}}` for every `p ≥ 1`. -/
noncomputable def sliceSpace_counterexample_fine (p : ℕ) (hp : 0 < p) :
    Conj2 (SliceSpace p counterexampleCA)
          (ProdShift2 ShiftX (FullShift2 (Fin (3 * p - 1) → AlphaT))) :=
  sliceSpace_layerShift_fine PhiConj defaultSymX defaultSymX const_defaultSymX_mem_Y p hp

/-- Blocking commutes with taking slice spaces:
    `ℛ_r(G^{[a, b, c₀]}) ≃ (ℛ_{r * c₀}(G))^{[a, b]}`. -/
def sliceSpace_block_conj {A : Type*} (a b c₀ r : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀) (G : RevCA3 A) :
    Conj2 (SliceSpace r (G.block a b c₀ ha hb hc))
          (BlockShift2 a b ha hb (SliceSpace (r * c₀) G)) where
  toMap :=
    { toFun := fun C ⟨X, Y⟩ ⟨i, j⟩ =>
        (fun s : Fin (2 * (r * c₀)) =>
           (C (X, Y)).1 ⟨s.val / c₀, Nat.div_lt_of_lt_mul (by have := s.isLt; linarith)⟩
             (i, j, ⟨s.val % c₀, Nat.mod_lt _ hc⟩),
         fun t : Fin (2 * (r * c₀)) =>
           (C (X, Y)).2 ⟨t.val / c₀, Nat.div_lt_of_lt_mul (by have := t.isLt; linarith)⟩
             (i, j, ⟨t.val % c₀, Nat.mod_lt _ hc⟩))
      mapsTo := fun C ⟨W, hW⟩ => by
        change (block2 a b ha hb).symm _ ∈ SliceSpace (r * c₀) G
        refine ⟨(block3 a b c₀ ha hb hc).symm W, fun x y => ⟨fun s => ?_, fun t => ?_⟩⟩
        · dsimp only [block2, Equiv.coe_fn_symm_mk]
          rw [(hW (x / (a : ℤ)) (y / (b : ℤ))).1]
          dsimp only [block3, Equiv.coe_fn_symm_mk]
          have hdiv : (s.val : ℤ) / (c₀ : ℤ) = ((s.val / c₀ : ℕ) : ℤ) := rfl
          have hmod : ((s.val : ℤ) % (c₀ : ℤ)).toNat = s.val % c₀ := by
            have : (s.val : ℤ) % (c₀ : ℤ) = ((s.val % c₀ : ℕ) : ℤ) := rfl
            rw [this, Int.toNat_natCast]
          rw [hdiv]
          apply congr_arg (W (x / (a : ℤ), y / (b : ℤ), ((s.val / c₀ : ℕ) : ℤ)))
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · rfl
            · apply Fin.ext; dsimp only; exact hmod.symm
        · dsimp only [block2, Equiv.coe_fn_symm_mk]
          rw [(hW (x / (a : ℤ)) (y / (b : ℤ))).2]
          dsimp only [RevCA3.block, CA3.block, block3, Equiv.coe_fn_mk]
          have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
          have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
          have hx : (a : ℤ) * (x / (a : ℤ)) + ↑(x % (a : ℤ)).toNat = x := by
            rw [Int.toNat_of_nonneg (Int.emod_nonneg x (ne_of_gt ha0))]; exact Int.mul_ediv_add_emod x a
          have hy : (b : ℤ) * (y / (b : ℤ)) + ↑(y % (b : ℤ)).toNat = y := by
            rw [Int.toNat_of_nonneg (Int.emod_nonneg y (ne_of_gt hb0))]; exact Int.mul_ediv_add_emod y b
          have hz : (c₀ : ℤ) * (((t.val / c₀ : ℕ) : ℤ) - (r : ℤ)) + ((t.val % c₀ : ℕ) : ℤ) =
              (t.val : ℤ) - ((r * c₀ : ℕ) : ℤ) := by
            have hdm : c₀ * (t.val / c₀) + t.val % c₀ = t.val := Nat.div_add_mod t.val c₀
            have hdmZ : (c₀ : ℤ) * ((t.val / c₀ : ℕ) : ℤ) + ((t.val % c₀ : ℕ) : ℤ) = (t.val : ℤ) := by
              exact_mod_cast hdm
            push_cast; linarith
          rw [hx, hy, hz]
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun C₁ _ C₂ _ ⟨X, Y⟩ h => by
        have hp : C₁ (X, Y) = C₂ (X, Y) := by simpa using h 0 0 (by simp) (by simp)
        funext ⟨i, j⟩; dsimp only; rw [hp] }
  invMap :=
    { toFun := fun D ⟨X, Y⟩ =>
        (fun u ⟨i, j, k⟩ => (D (X, Y) (i, j)).1 ⟨u.val * c₀ + k.val, by have := u.isLt; have := k.isLt; nlinarith⟩,
         fun v ⟨i, j, k⟩ => (D (X, Y) (i, j)).2 ⟨v.val * c₀ + k.val, by have := v.isLt; have := k.isLt; nlinarith⟩)
      mapsTo := fun D ⟨w, hw⟩ => by
        refine ⟨block3 a b c₀ ha hb hc w, fun X Y => ⟨fun u => ?_, fun v => ?_⟩⟩
        · funext ⟨i, j, k⟩; dsimp only
          have hbl : D (X, Y) (i, j) =
              (block2 a b ha hb).symm D ((a : ℤ) * X + (i.val : ℤ), (b : ℤ) * Y + (j.val : ℤ)) :=
            (congr_fun (congr_fun (Equiv.apply_symm_apply (block2 a b ha hb) D) (X, Y)) (i, j)).symm
          rw [hbl, (hw _ _).1]
          dsimp only [block3, Equiv.coe_fn_mk]
          have hz : ((u.val * c₀ + k.val : ℕ) : ℤ) = (c₀ : ℤ) * (u.val : ℤ) + (k.val : ℤ) := by push_cast; ring
          rw [hz]
        · funext ⟨i, j, k⟩; dsimp only
          have hbl : D (X, Y) (i, j) =
              (block2 a b ha hb).symm D ((a : ℤ) * X + (i.val : ℤ), (b : ℤ) * Y + (j.val : ℤ)) :=
            (congr_fun (congr_fun (Equiv.apply_symm_apply (block2 a b ha hb) D) (X, Y)) (i, j)).symm
          rw [hbl, (hw _ _).2]
          dsimp only [RevCA3.block, CA3.block]
          rw [Equiv.symm_apply_apply]
          dsimp only [block3, Equiv.coe_fn_mk]
          have hz : ((v.val * c₀ + k.val : ℕ) : ℤ) - ((r * c₀ : ℕ) : ℤ) =
              (c₀ : ℤ) * ((v.val : ℤ) - (r : ℤ)) + (k.val : ℤ) := by push_cast; ring
          rw [hz]
      shift_eq := fun _ _ _ => rfl
      radius := 0
      local_eq := fun D₁ _ D₂ _ ⟨X, Y⟩ h => by
        have hp : D₁ (X, Y) = D₂ (X, Y) := by simpa using h 0 0 (by simp) (by simp)
        dsimp only; rw [hp] }
  left_inv := fun C _ => by
    funext ⟨X, Y⟩
    dsimp only
    apply Prod.ext <;> (funext u ⟨i, j, k⟩; dsimp only)
    · have hdiv : (u.val * c₀ + k.val) / c₀ = u.val := by
        rw [mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt k.isLt, add_zero]
      have hmod : (u.val * c₀ + k.val) % c₀ = k.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
      have hu : ∀ h, (⟨(u.val * c₀ + k.val) / c₀, h⟩ : Fin (2 * r)) = u := fun _ => Fin.ext hdiv
      have hk : ∀ h, (⟨(u.val * c₀ + k.val) % c₀, h⟩ : Fin c₀) = k := fun _ => Fin.ext hmod
      rw [hu, hk]
    · have hdiv : (u.val * c₀ + k.val) / c₀ = u.val := by
        rw [mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt k.isLt, add_zero]
      have hmod : (u.val * c₀ + k.val) % c₀ = k.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
      have hu : ∀ h, (⟨(u.val * c₀ + k.val) / c₀, h⟩ : Fin (2 * r)) = u := fun _ => Fin.ext hdiv
      have hk : ∀ h, (⟨(u.val * c₀ + k.val) % c₀, h⟩ : Fin c₀) = k := fun _ => Fin.ext hmod
      rw [hu, hk]
  right_inv := fun D _ => by
    funext ⟨X, Y⟩ ⟨i, j⟩
    dsimp only
    apply Prod.ext <;> (funext s; dsimp only)
    · have hdm : s.val / c₀ * c₀ + s.val % c₀ = s.val := by
        rw [mul_comm]; exact Nat.div_add_mod s.val c₀
      have hs : ∀ h, (⟨s.val / c₀ * c₀ + s.val % c₀, h⟩ : Fin (2 * (r * c₀))) = s := fun _ => Fin.ext hdm
      rw [hs]
    · have hdm : s.val / c₀ * c₀ + s.val % c₀ = s.val := by
        rw [mul_comm]; exact Nat.div_add_mod s.val c₀
      have hs : ∀ h, (⟨s.val / c₀ * c₀ + s.val % c₀, h⟩ : Fin (2 * (r * c₀))) = s := fun _ => Fin.ext hdm
      rw [hs]

/-- Slice space of any blocked version `counterexampleCA.block a b c₀`:
    `ℛ_r(F^{[a, b, c₀]}) ≃ X^{[a, b]} × ℱ_C` with finite nonempty `C`. -/
noncomputable def sliceSpace_counterexample_block (a b c₀ r : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀) (hr : 0 < r) :
    Conj2 (SliceSpace r (counterexampleCA.block a b c₀ ha hb hc))
          (ProdShift2 (BlockShift2 a b ha hb ShiftX)
                      (FullShift2 (Fin a × Fin b → Fin (3 * (r * c₀) - 1) → AlphaT))) :=
  let e1 := sliceSpace_block_conj a b c₀ r ha hb hc counterexampleCA
  let e2 := (sliceSpace_counterexample_fine (r * c₀) (Nat.mul_pos hr hc)).block a b ha hb
  let e3 := Conj2.blockProd a b ha hb ShiftX (FullShift2 (Fin (3 * (r * c₀) - 1) → AlphaT))
  (e1.trans e2).trans e3

/-! ### Part 5: Main Theorem (blocked local reversibility is impossible) -/

/-- **Main Theorem (Blocked Local Reversibility)**:
    Under ANY periodic blocking `a × b × c₀` (`a, b, c₀ ≥ 1`), the 3D reversible CA `counterexampleCA`
    cannot be expressed as a finite composition of cell permutations and generalized partial shifts. -/
theorem counterexample_not_locally_reversible_blocked
    (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀) :
    ¬ IsCompOfElemLayers (counterexampleCA.block a b c₀ ha hb hc).toCA.toFun := by
  intro hloc
  obtain ⟨r, hr, B, hBfin, hBne, ⟨eFull⟩⟩ :=
    sliceSpace_of_compOfElemLayers (counterexampleCA.block a b c₀ ha hb hc) hloc
  let eBlock := sliceSpace_counterexample_block a b c₀ r ha hb hc hr
  let Ψ := eBlock.symm.trans eFull
  exact no_conj_fullShift a b ha hb (Fin a × Fin b → Fin (3 * (r * c₀) - 1) → AlphaT) B Ψ

/-! ### Part 6: Reduction from arbitrary periodic block permutations and partial shifts -/

/-- Standard periodic block permutation of period `(p₁, p₂, p₃)`. -/
def stdBlockPerm {A : Type*} (p₁ p₂ p₃ : ℕ) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (π : (Fin p₁ × Fin p₂ × Fin p₃ → A) ≃ (Fin p₁ × Fin p₂ × Fin p₃ → A)) :
    Config3 A → Config3 A :=
  fun c => (block3 p₁ p₂ p₃ hp₁ hp₂ hp₃).symm (fun p => π (block3 p₁ p₂ p₃ hp₁ hp₂ hp₃ c p))

/-- Periodic residue-class shift: each residue class `(i, j, k) ∈ Fin p₁ × Fin p₂ × Fin p₃`
    is shifted by `(p₁ * dx, p₂ * dy, p₃ * dz)` (preserving residue classes mod `(p₁, p₂, p₃)`). -/
def gatherShift {A : Type*} (p₁ p₂ p₃ : ℕ) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (disp : Fin p₁ × Fin p₂ × Fin p₃ → ℤ × ℤ × ℤ) : Config3 A → Config3 A :=
  fun c ⟨x, y, z⟩ =>
    let d := disp (modFin p₁ hp₁ x, modFin p₂ hp₂ y, modFin p₃ hp₃ z)
    c (x + (p₁ : ℤ) * d.1, y + (p₂ : ℤ) * d.2.1, z + (p₃ : ℤ) * d.2.2)

/-- General periodic block permutation: allows arbitrary period `(p₁, p₂, p₃)`, arbitrary grid
    offset `o ∈ ℤ³` (covering shifted Margolus partitions), arbitrary residue-class block offsets
    `disp`, and arbitrary block permutation `π`. -/
def IsPeriodicBlockPerm {A : Type*} (f : Config3 A → Config3 A) : Prop :=
  ∃ (p₁ p₂ p₃ : ℕ) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (o : ℤ × ℤ × ℤ)
    (disp : Fin p₁ × Fin p₂ × Fin p₃ → ℤ × ℤ × ℤ)
    (π : (Fin p₁ × Fin p₂ × Fin p₃ → A) ≃ (Fin p₁ × Fin p₂ × Fin p₃ → A)),
    f =
      shift3 (-o.1, -o.2.1, -o.2.2) ∘
      gatherShift p₁ p₂ p₃ hp₁ hp₂ hp₃ (fun r => (-(disp r).1, -(disp r).2.1, -(disp r).2.2)) ∘
      stdBlockPerm p₁ p₂ p₃ hp₁ hp₂ hp₃ π ∘
      gatherShift p₁ p₂ p₃ hp₁ hp₂ hp₃ disp ∘
      shift3 o

/-- A general locally reversible layer on `ℤ³`: either a periodic block permutation or a
    generalized partial shift. -/
def IsGeneralLocalLayer {A : Type*} (f : Config3 A → Config3 A) : Prop :=
  IsPeriodicBlockPerm f ∨ IsPartialShift f

/-- A map on `Config3 A` is locally reversible if it is a finite composition of periodic block
    permutations and generalized partial shifts. -/
def IsLocallyReversible {A : Type*} (F : Config3 A → Config3 A) : Prop :=
  ∃ fs : List (Config3 A → Config3 A),
    (∀ f ∈ fs, IsGeneralLocalLayer f) ∧
    fs.foldr (fun f acc => f ∘ acc) id = F

private lemma isCompOfElemLayers_id {A : Type*} : IsCompOfElemLayers (id : Config3 A → Config3 A) :=
  ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl⟩

private lemma isCompOfElemLayers_single {A : Type*} {f : Config3 A → Config3 A} (hf : IsElemLayer f) :
    IsCompOfElemLayers f :=
  ⟨[f], fun g hg => by rw [List.mem_singleton.mp hg]; exact hf, rfl⟩

private lemma isCompOfElemLayers_comp {A : Type*} {f g : Config3 A → Config3 A}
    (hf : IsCompOfElemLayers f) (hg : IsCompOfElemLayers g) :
    IsCompOfElemLayers (f ∘ g) := by
  rcases hf with ⟨fs, hfs, rfl⟩
  rcases hg with ⟨gs, hgs, rfl⟩
  refine ⟨fs ++ gs, fun h hh => ?_, ?_⟩
  · rcases List.mem_append.mp hh with h1 | h2
    · exact hfs h h1
    · exact hgs h h2
  · clear hfs hgs
    induction fs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.cons_append, List.foldr_cons]
      funext c; exact congr_arg x (congr_fun ih c)

abbrev blockConj {A : Type*} (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀)
    (f : Config3 A → Config3 A) :
    Config3 (Fin a × Fin b × Fin c₀ → A) → Config3 (Fin a × Fin b × Fin c₀ → A) :=
  fun C => block3 a b c₀ ha hb hc (f ((block3 a b c₀ ha hb hc).symm C))

private lemma blockConj_comp {A : Type*} (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀)
    (f g : Config3 A → Config3 A) :
    blockConj a b c₀ ha hb hc (f ∘ g) =
      blockConj a b c₀ ha hb hc f ∘ blockConj a b c₀ ha hb hc g := by
  funext C; simp only [blockConj, Function.comp_apply, Equiv.symm_apply_apply]

/-- Modular translation on `Fin a` by `d : ℤ` is a bijection. -/
private def modAddEquiv (a : ℕ) (ha : 0 < a) (d : ℤ) : Fin a ≃ Fin a where
  toFun i := modFin a ha ((i.val : ℤ) + d)
  invFun i := modFin a ha ((i.val : ℤ) - d)
  left_inv i := by
    dsimp only
    rw [sub_eq_add_neg, modFin_add_modFin, ← sub_eq_add_neg, add_sub_cancel_right, modFin_nat]
    ext; exact Nat.mod_eq_of_lt i.isLt
  right_inv i := by
    dsimp only
    rw [modFin_add_modFin, sub_add_cancel, modFin_nat]
    ext; exact Nat.mod_eq_of_lt i.isLt

/-- Any generalized partial shift on `A` becomes a composition of a cell permutation and a
    generalized partial shift after any `(a, b, c₀)` blocking. -/
private lemma blockConj_partialShift {A : Type*} (a b c₀ : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀)
    {ι : Type} [Fintype ι] {B : ι → Type} [∀ t, Fintype (B t)]
    (e : A ≃ ∀ t, B t) (v : ι → ℤ × ℤ × ℤ) :
    IsCompOfElemLayers (blockConj a b c₀ ha hb hc (partialShiftCA e v).toCA.toFun) := by
  let Idx := (Fin a × Fin b × Fin c₀) × ι
  let eBlk : (Fin a × Fin b × Fin c₀ → A) ≃ (∀ idx : Idx, B idx.2) :=
    { toFun := fun blk idx => e (blk idx.1) idx.2
      invFun := fun f ijk => e.symm (fun t => f (ijk, t))
      left_inv := fun blk => by funext ijk; simp
      right_inv := fun f => by funext ⟨ijk, t⟩; simp }
  let σ : Idx ≃ Idx :=
    { toFun := fun idx =>
        ((modAddEquiv a ha (v idx.2).1 idx.1.1,
          modAddEquiv b hb (v idx.2).2.1 idx.1.2.1,
          modAddEquiv c₀ hc (v idx.2).2.2 idx.1.2.2), idx.2)
      invFun := fun idx =>
        (((modAddEquiv a ha (v idx.2).1).symm idx.1.1,
          (modAddEquiv b hb (v idx.2).2.1).symm idx.1.2.1,
          (modAddEquiv c₀ hc (v idx.2).2.2).symm idx.1.2.2), idx.2)
      left_inv := fun ⟨⟨i, j, k⟩, t⟩ => by dsimp only; simp
      right_inv := fun ⟨⟨i, j, k⟩, t⟩ => by dsimp only; simp }
  let V : Idx → ℤ × ℤ × ℤ := fun idx =>
    (((idx.1.1.val : ℤ) + (v idx.2).1) / (a : ℤ),
     ((idx.1.2.1.val : ℤ) + (v idx.2).2.1) / (b : ℤ),
     ((idx.1.2.2.val : ℤ) + (v idx.2).2.2) / (c₀ : ℤ))
  let W : Idx → ℤ × ℤ × ℤ := fun idx => V (σ.symm idx)
  let π : (Fin a × Fin b × Fin c₀ → A) ≃ (Fin a × Fin b × Fin c₀ → A) :=
    eBlk.trans
      ({ toFun := fun f idx => f (σ idx)
         invFun := fun f idx => f (σ.symm idx)
         left_inv := fun f => by
           funext ⟨⟨i, j, k⟩, t⟩
           simp only [σ, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
           have hp :
               ((modAddEquiv a ha (v t).1) ((modAddEquiv a ha (v t).1).symm i),
                (modAddEquiv b hb (v t).2.1) ((modAddEquiv b hb (v t).2.1).symm j),
                (modAddEquiv c₀ hc (v t).2.2) ((modAddEquiv c₀ hc (v t).2.2).symm k)) = (i, j, k) := by
             simp only [Equiv.apply_symm_apply]
           let g : Fin a × Fin b × Fin c₀ → B t := fun p => f (p, t)
           exact congr_arg g hp
         right_inv := fun f => by
           funext ⟨⟨i, j, k⟩, t⟩
           simp only [σ, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
           have hp :
               ((modAddEquiv a ha (v t).1).symm ((modAddEquiv a ha (v t).1) i),
                (modAddEquiv b hb (v t).2.1).symm ((modAddEquiv b hb (v t).2.1) j),
                (modAddEquiv c₀ hc (v t).2.2).symm ((modAddEquiv c₀ hc (v t).2.2) k)) = (i, j, k) := by
             simp only [Equiv.symm_apply_apply]
           let g : Fin a × Fin b × Fin c₀ → B t := fun p => f (p, t)
           exact congr_arg g hp } : (∀ idx : Idx, B idx.2) ≃ (∀ idx : Idx, B idx.2))
      |>.trans eBlk.symm
  have hEq : blockConj a b c₀ ha hb hc (partialShiftCA e v).toCA.toFun =
      (cellPermCA π).toCA.toFun ∘ (partialShiftCA eBlk W).toCA.toFun := by
    funext C ⟨X, Y, Z⟩ ⟨i, j, k⟩
    dsimp only [blockConj, Function.comp_apply, cellPermCA, partialShiftCA, π, Equiv.trans_apply,
      Equiv.coe_fn_mk, eBlk, block3, Equiv.coe_fn_symm_mk]
    congr 1; funext t
    simp only [Equiv.apply_symm_apply]
    have hW : W (σ ((i, j, k), t)) = V ((i, j, k), t) := by dsimp only [W]; rw [Equiv.symm_apply_apply]
    rw [hW]
    have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
    have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
    have hc0 : (0 : ℤ) < c₀ := by exact_mod_cast hc
    have hX : ((a : ℤ) * X + (i.val : ℤ) + (v t).1) / (a : ℤ) = X + ((i.val : ℤ) + (v t).1) / (a : ℤ) := by
      have : (a : ℤ) * X + (i.val : ℤ) + (v t).1 = (a : ℤ) * X + ((i.val : ℤ) + (v t).1) := by ring
      rw [this, Int.mul_add_ediv_left _ _ (ne_of_gt ha0)]
    have hY : ((b : ℤ) * Y + (j.val : ℤ) + (v t).2.1) / (b : ℤ) = Y + ((j.val : ℤ) + (v t).2.1) / (b : ℤ) := by
      have : (b : ℤ) * Y + (j.val : ℤ) + (v t).2.1 = (b : ℤ) * Y + ((j.val : ℤ) + (v t).2.1) := by ring
      rw [this, Int.mul_add_ediv_left _ _ (ne_of_gt hb0)]
    have hZ : ((c₀ : ℤ) * Z + (k.val : ℤ) + (v t).2.2) / (c₀ : ℤ) = Z + ((k.val : ℤ) + (v t).2.2) / (c₀ : ℤ) := by
      have : (c₀ : ℤ) * Z + (k.val : ℤ) + (v t).2.2 = (c₀ : ℤ) * Z + ((k.val : ℤ) + (v t).2.2) := by ring
      rw [this, Int.mul_add_ediv_left _ _ (ne_of_gt hc0)]
    have hXm : ((a : ℤ) * X + (i.val : ℤ) + (v t).1) % (a : ℤ) = ((i.val : ℤ) + (v t).1) % (a : ℤ) := by
      have : (a : ℤ) * X + (i.val : ℤ) + (v t).1 = (a : ℤ) * X + ((i.val : ℤ) + (v t).1) := by ring
      rw [this, Int.mul_add_emod_self_left]
    have hYm : ((b : ℤ) * Y + (j.val : ℤ) + (v t).2.1) % (b : ℤ) = ((j.val : ℤ) + (v t).2.1) % (b : ℤ) := by
      have : (b : ℤ) * Y + (j.val : ℤ) + (v t).2.1 = (b : ℤ) * Y + ((j.val : ℤ) + (v t).2.1) := by ring
      rw [this, Int.mul_add_emod_self_left]
    have hZm : ((c₀ : ℤ) * Z + (k.val : ℤ) + (v t).2.2) % (c₀ : ℤ) = ((k.val : ℤ) + (v t).2.2) % (c₀ : ℤ) := by
      have : (c₀ : ℤ) * Z + (k.val : ℤ) + (v t).2.2 = (c₀ : ℤ) * Z + ((k.val : ℤ) + (v t).2.2) := by ring
      rw [this, Int.mul_add_emod_self_left]
    simp only [V, σ, modAddEquiv, modFin, Equiv.coe_fn_mk]
    apply congr_fun (congr_arg e ?_) t
    rw [hX, hY, hZ]
    apply congr_arg (C _)
    apply Prod.ext
    · apply Fin.ext; dsimp only; rw [hXm]
    · apply Prod.ext
      · apply Fin.ext; dsimp only; rw [hYm]
      · apply Fin.ext; dsimp only; rw [hZm]
  rw [hEq]
  exact isCompOfElemLayers_comp
    (isCompOfElemLayers_single (Or.inl ⟨π, rfl⟩))
    (isCompOfElemLayers_single (Or.inr ⟨Idx, inferInstance, fun idx => B idx.2, inferInstance, eBlk, W, rfl⟩))

/-- A uniform shift `shift3 o` is a single-track partial shift, hence becomes elementary layers
    under any `(a, b, c₀)` blocking. -/
private lemma blockConj_shift3 {A : Type} [Fintype A] (a b c₀ : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀) (o : ℤ × ℤ × ℤ) :
    IsCompOfElemLayers (blockConj a b c₀ ha hb hc (shift3 o : Config3 A → Config3 A)) := by
  let eUnit : A ≃ (Unit → A) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => by funext ⟨⟩; rfl }
  have hshift : (shift3 o : Config3 A → Config3 A) = (partialShiftCA eUnit (fun _ => o)).toCA.toFun := by
    funext c ⟨x, y, z⟩; rfl
  rw [hshift]
  exact blockConj_partialShift a b c₀ ha hb hc eUnit (fun _ => o)

/-- Any `gatherShift` of period `(p₁, p₂, p₃)` becomes `cellPermCA ∘ partialShiftCA` under any
    multiple blocking `(a, b, c₀)` with `p₁ ∣ a`, `p₂ ∣ b`, `p₃ ∣ c₀`. -/
private lemma blockConj_gatherShift {A : Type} [Fintype A]
    (a b c₀ p₁ p₂ p₃ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (hd₁ : p₁ ∣ a) (hd₂ : p₂ ∣ b) (hd₃ : p₃ ∣ c₀)
    (disp : Fin p₁ × Fin p₂ × Fin p₃ → ℤ × ℤ × ℤ) :
    IsCompOfElemLayers (blockConj a b c₀ ha hb hc (gatherShift (A := A) p₁ p₂ p₃ hp₁ hp₂ hp₃ disp)) := by
  rcases hd₁ with ⟨q₁, hq₁⟩
  rcases hd₂ with ⟨q₂, hq₂⟩
  rcases hd₃ with ⟨q₃, hq₃⟩
  have hmod_mul : ∀ {p q : ℕ} (hp : 0 < p) (hq : 0 < p * q) (z d : ℤ),
      modFin p hp ((modFin (p * q) hq (z + (p : ℤ) * d)).val : ℤ) = modFin p hp z := by
    intro p q hp hq z d
    ext; dsimp only [modFin]
    have hne : ((p * q : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hne)]
    have hdvd : (p : ℤ) ∣ ((p * q : ℕ) : ℤ) := ⟨q, by push_cast; rfl⟩
    rw [Int.emod_emod_of_dvd _ hdvd, Int.add_mul_emod_self_left]
  let red : Fin a × Fin b × Fin c₀ → Fin p₁ × Fin p₂ × Fin p₃ := fun ⟨i, j, k⟩ =>
    (modFin p₁ hp₁ (i.val : ℤ), modFin p₂ hp₂ (j.val : ℤ), modFin p₃ hp₃ (k.val : ℤ))
  have hred_shift : ∀ (ijk : Fin a × Fin b × Fin c₀) (s : ℤ),
      let d := disp (red ijk)
      red (modFin a ha ((ijk.1.val : ℤ) + (p₁ : ℤ) * (s * d.1)),
           modFin b hb ((ijk.2.1.val : ℤ) + (p₂ : ℤ) * (s * d.2.1)),
           modFin c₀ hc ((ijk.2.2.val : ℤ) + (p₃ : ℤ) * (s * d.2.2))) = red ijk := by
    intro ⟨i, j, k⟩ s
    dsimp only [red]
    apply Prod.ext
    · subst hq₁; exact hmod_mul hp₁ ha (i.val : ℤ) _
    · apply Prod.ext
      · subst hq₂; exact hmod_mul hp₂ hb (j.val : ℤ) _
      · subst hq₃; exact hmod_mul hp₃ hc (k.val : ℤ) _
  let τ : (Fin a × Fin b × Fin c₀) ≃ (Fin a × Fin b × Fin c₀) :=
    { toFun := fun ijk =>
        let d := disp (red ijk)
        (modFin a ha ((ijk.1.val : ℤ) + (p₁ : ℤ) * d.1),
         modFin b hb ((ijk.2.1.val : ℤ) + (p₂ : ℤ) * d.2.1),
         modFin c₀ hc ((ijk.2.2.val : ℤ) + (p₃ : ℤ) * d.2.2))
      invFun := fun ijk =>
        let d := disp (red ijk)
        (modFin a ha ((ijk.1.val : ℤ) - (p₁ : ℤ) * d.1),
         modFin b hb ((ijk.2.1.val : ℤ) - (p₂ : ℤ) * d.2.1),
         modFin c₀ hc ((ijk.2.2.val : ℤ) - (p₃ : ℤ) * d.2.2))
      left_inv := fun ⟨i, j, k⟩ => by
        have hr : red (modFin a ha ((i.val : ℤ) + (p₁ : ℤ) * (disp (red (i, j, k))).1),
                       modFin b hb ((j.val : ℤ) + (p₂ : ℤ) * (disp (red (i, j, k))).2.1),
                       modFin c₀ hc ((k.val : ℤ) + (p₃ : ℤ) * (disp (red (i, j, k))).2.2)) =
            red (i, j, k) := by
          simpa using hred_shift (i, j, k) 1
        dsimp only; rw [hr]
        apply Prod.ext
        · dsimp only
          rw [sub_eq_add_neg, modFin_add_modFin, ← sub_eq_add_neg, add_sub_cancel_right, modFin_nat]
          ext; exact Nat.mod_eq_of_lt i.isLt
        · apply Prod.ext
          · dsimp only
            rw [sub_eq_add_neg, modFin_add_modFin, ← sub_eq_add_neg, add_sub_cancel_right, modFin_nat]
            ext; exact Nat.mod_eq_of_lt j.isLt
          · dsimp only
            rw [sub_eq_add_neg, modFin_add_modFin, ← sub_eq_add_neg, add_sub_cancel_right, modFin_nat]
            ext; exact Nat.mod_eq_of_lt k.isLt
      right_inv := fun ⟨i, j, k⟩ => by
        have hr : red (modFin a ha ((i.val : ℤ) - (p₁ : ℤ) * (disp (red (i, j, k))).1),
                       modFin b hb ((j.val : ℤ) - (p₂ : ℤ) * (disp (red (i, j, k))).2.1),
                       modFin c₀ hc ((k.val : ℤ) - (p₃ : ℤ) * (disp (red (i, j, k))).2.2)) =
            red (i, j, k) := by
          have := hred_shift (i, j, k) (-1)
          simpa [sub_eq_add_neg] using this
        dsimp only; rw [hr]
        apply Prod.ext
        · dsimp only; rw [modFin_add_modFin, sub_add_cancel, modFin_nat]; ext; exact Nat.mod_eq_of_lt i.isLt
        · apply Prod.ext
          · dsimp only; rw [modFin_add_modFin, sub_add_cancel, modFin_nat]; ext; exact Nat.mod_eq_of_lt j.isLt
          · dsimp only; rw [modFin_add_modFin, sub_add_cancel, modFin_nat]; ext; exact Nat.mod_eq_of_lt k.isLt }
  let V : Fin a × Fin b × Fin c₀ → ℤ × ℤ × ℤ := fun ijk =>
    let d := disp (red ijk)
    (((ijk.1.val : ℤ) + (p₁ : ℤ) * d.1) / (a : ℤ),
     ((ijk.2.1.val : ℤ) + (p₂ : ℤ) * d.2.1) / (b : ℤ),
     ((ijk.2.2.val : ℤ) + (p₃ : ℤ) * d.2.2) / (c₀ : ℤ))
  let W : Fin a × Fin b × Fin c₀ → ℤ × ℤ × ℤ := fun ijk => V (τ.symm ijk)
  let π : (Fin a × Fin b × Fin c₀ → A) ≃ (Fin a × Fin b × Fin c₀ → A) :=
    { toFun := fun f ijk => f (τ ijk)
      invFun := fun f ijk => f (τ.symm ijk)
      left_inv := fun f => by funext ijk; dsimp only; rw [Equiv.apply_symm_apply]
      right_inv := fun f => by funext ijk; dsimp only; rw [Equiv.symm_apply_apply] }
  have hEq : blockConj a b c₀ ha hb hc (gatherShift (A := A) p₁ p₂ p₃ hp₁ hp₂ hp₃ disp) =
      (cellPermCA π).toCA.toFun ∘ (partialShiftCA (Equiv.refl (Fin a × Fin b × Fin c₀ → A)) W).toCA.toFun := by
    funext C ⟨X, Y, Z⟩ ⟨i, j, k⟩
    dsimp only [blockConj, Function.comp_apply, cellPermCA, partialShiftCA, π, Equiv.refl_apply,
      Equiv.refl_symm, Equiv.coe_fn_mk, block3, Equiv.coe_fn_symm_mk, gatherShift]
    have hW : W (τ (i, j, k)) = V (i, j, k) := by dsimp only [W]; rw [Equiv.symm_apply_apply]
    rw [hW]
    have hred_eq :
        (modFin p₁ hp₁ ((a : ℤ) * X + (i.val : ℤ)),
         modFin p₂ hp₂ ((b : ℤ) * Y + (j.val : ℤ)),
         modFin p₃ hp₃ ((c₀ : ℤ) * Z + (k.val : ℤ))) = red (i, j, k) := by
      dsimp only [red]
      apply Prod.ext
      · dsimp only; ext; dsimp only [modFin]
        have ha' : (a : ℤ) = (p₁ : ℤ) * (q₁ : ℤ) := by exact_mod_cast hq₁
        rw [ha', show (p₁ : ℤ) * (q₁ : ℤ) * X + (i.val : ℤ) = (p₁ : ℤ) * ((q₁ : ℤ) * X) + (i.val : ℤ) by ring,
            Int.mul_add_emod_self_left]
      · apply Prod.ext
        · dsimp only; ext; dsimp only [modFin]
          have hb' : (b : ℤ) = (p₂ : ℤ) * (q₂ : ℤ) := by exact_mod_cast hq₂
          rw [hb', show (p₂ : ℤ) * (q₂ : ℤ) * Y + (j.val : ℤ) = (p₂ : ℤ) * ((q₂ : ℤ) * Y) + (j.val : ℤ) by ring,
              Int.mul_add_emod_self_left]
        · dsimp only; ext; dsimp only [modFin]
          have hc' : (c₀ : ℤ) = (p₃ : ℤ) * (q₃ : ℤ) := by exact_mod_cast hq₃
          rw [hc', show (p₃ : ℤ) * (q₃ : ℤ) * Z + (k.val : ℤ) = (p₃ : ℤ) * ((q₃ : ℤ) * Z) + (k.val : ℤ) by ring,
              Int.mul_add_emod_self_left]
    rw [hred_eq]
    have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
    have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
    have hc0 : (0 : ℤ) < c₀ := by exact_mod_cast hc
    set d := disp (red (i, j, k))
    have hX : ((a : ℤ) * X + (i.val : ℤ) + (p₁ : ℤ) * d.1) / (a : ℤ) = X + ((i.val : ℤ) + (p₁ : ℤ) * d.1) / (a : ℤ) := by
      have : (a : ℤ) * X + (i.val : ℤ) + (p₁ : ℤ) * d.1 = (a : ℤ) * X + ((i.val : ℤ) + (p₁ : ℤ) * d.1) := by ring
      rw [this, Int.mul_add_ediv_left _ _ (ne_of_gt ha0)]
    have hY : ((b : ℤ) * Y + (j.val : ℤ) + (p₂ : ℤ) * d.2.1) / (b : ℤ) = Y + ((j.val : ℤ) + (p₂ : ℤ) * d.2.1) / (b : ℤ) := by
      have : (b : ℤ) * Y + (j.val : ℤ) + (p₂ : ℤ) * d.2.1 = (b : ℤ) * Y + ((j.val : ℤ) + (p₂ : ℤ) * d.2.1) := by ring
      rw [this, Int.mul_add_ediv_left _ _ (ne_of_gt hb0)]
    have hZ : ((c₀ : ℤ) * Z + (k.val : ℤ) + (p₃ : ℤ) * d.2.2) / (c₀ : ℤ) = Z + ((k.val : ℤ) + (p₃ : ℤ) * d.2.2) / (c₀ : ℤ) := by
      have : (c₀ : ℤ) * Z + (k.val : ℤ) + (p₃ : ℤ) * d.2.2 = (c₀ : ℤ) * Z + ((k.val : ℤ) + (p₃ : ℤ) * d.2.2) := by ring
      rw [this, Int.mul_add_ediv_left _ _ (ne_of_gt hc0)]
    have hXm : ((a : ℤ) * X + (i.val : ℤ) + (p₁ : ℤ) * d.1) % (a : ℤ) = ((i.val : ℤ) + (p₁ : ℤ) * d.1) % (a : ℤ) := by
      have : (a : ℤ) * X + (i.val : ℤ) + (p₁ : ℤ) * d.1 = (a : ℤ) * X + ((i.val : ℤ) + (p₁ : ℤ) * d.1) := by ring
      rw [this, Int.mul_add_emod_self_left]
    have hYm : ((b : ℤ) * Y + (j.val : ℤ) + (p₂ : ℤ) * d.2.1) % (b : ℤ) = ((j.val : ℤ) + (p₂ : ℤ) * d.2.1) % (b : ℤ) := by
      have : (b : ℤ) * Y + (j.val : ℤ) + (p₂ : ℤ) * d.2.1 = (b : ℤ) * Y + ((j.val : ℤ) + (p₂ : ℤ) * d.2.1) := by ring
      rw [this, Int.mul_add_emod_self_left]
    have hZm : ((c₀ : ℤ) * Z + (k.val : ℤ) + (p₃ : ℤ) * d.2.2) % (c₀ : ℤ) = ((k.val : ℤ) + (p₃ : ℤ) * d.2.2) % (c₀ : ℤ) := by
      have : (c₀ : ℤ) * Z + (k.val : ℤ) + (p₃ : ℤ) * d.2.2 = (c₀ : ℤ) * Z + ((k.val : ℤ) + (p₃ : ℤ) * d.2.2) := by ring
      rw [this, Int.mul_add_emod_self_left]
    simp only [V, τ, modFin, Equiv.coe_fn_mk]
    rw [hX, hY, hZ]
    apply congr_arg (C _)
    apply Prod.ext
    · apply Fin.ext; dsimp only; rw [hXm]
    · apply Prod.ext
      · apply Fin.ext; dsimp only; rw [hYm]
      · apply Fin.ext; dsimp only; rw [hZm]
  rw [hEq]
  exact isCompOfElemLayers_comp
    (isCompOfElemLayers_single (Or.inl ⟨π, rfl⟩))
    (isCompOfElemLayers_single (Or.inr
      ⟨Fin a × Fin b × Fin c₀, inferInstance, fun _ => A, inferInstance,
       Equiv.refl _, W, rfl⟩))

/-- Any `stdBlockPerm` of period `(p₁, p₂, p₃)` becomes a single cell permutation under any
    multiple blocking `(a, b, c₀)` with `p₁ ∣ a`, `p₂ ∣ b`, `p₃ ∣ c₀`. -/
private lemma blockConj_stdBlockPerm {A : Type*}
    (a b c₀ p₁ p₂ p₃ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (hd₁ : p₁ ∣ a) (hd₂ : p₂ ∣ b) (hd₃ : p₃ ∣ c₀)
    (π : (Fin p₁ × Fin p₂ × Fin p₃ → A) ≃ (Fin p₁ × Fin p₂ × Fin p₃ → A)) :
    IsCellPerm (blockConj a b c₀ ha hb hc (stdBlockPerm p₁ p₂ p₃ hp₁ hp₂ hp₃ π)) := by
  rcases hd₁ with ⟨q₁, hq₁⟩
  rcases hd₂ with ⟨q₂, hq₂⟩
  rcases hd₃ with ⟨q₃, hq₃⟩
  have hq₁pos : 0 < q₁ := by nlinarith
  have hq₂pos : 0 < q₂ := by nlinarith
  have hq₃pos : 0 < q₃ := by nlinarith
  let splitFin : ∀ {m p q : ℕ}, 0 < p → m = p * q → (Fin m ≃ Fin q × Fin p) := by
    intro m p q hp hm
    refine
      { toFun := fun i => (⟨i.val / p, Nat.div_lt_of_lt_mul (by rw [← hm]; exact i.isLt)⟩,
                           ⟨i.val % p, Nat.mod_lt _ hp⟩)
        invFun := fun ⟨u, r⟩ => ⟨p * u.val + r.val, by
          have := u.isLt; have := r.isLt; rw [hm]; nlinarith⟩
        left_inv := fun i => by ext; dsimp only; exact Nat.div_add_mod i.val p
        right_inv := fun ⟨u, r⟩ => by
          apply Prod.ext <;> ext <;> dsimp only
          · rw [Nat.mul_add_div hp, Nat.div_eq_of_lt r.isLt, add_zero]
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt] }
  let s₁ := splitFin hp₁ hq₁
  let s₂ := splitFin hp₂ hq₂
  let s₃ := splitFin hp₃ hq₃
  let eSub : (Fin a × Fin b × Fin c₀ → A) ≃
      ((Fin q₁ × Fin q₂ × Fin q₃) → (Fin p₁ × Fin p₂ × Fin p₃ → A)) :=
    { toFun := fun blk ⟨u, v, w⟩ ⟨r₁, r₂, r₃⟩ =>
        blk (s₁.symm (u, r₁), s₂.symm (v, r₂), s₃.symm (w, r₃))
      invFun := fun g ⟨i, j, k⟩ =>
        g ((s₁ i).1, (s₂ j).1, (s₃ k).1) ((s₁ i).2, (s₂ j).2, (s₃ k).2)
      left_inv := fun blk => by funext ⟨i, j, k⟩; dsimp only; simp
      right_inv := fun g => by funext ⟨u, v, w⟩ ⟨r₁, r₂, r₃⟩; dsimp only; simp }
  let bigPerm : (Fin a × Fin b × Fin c₀ → A) ≃ (Fin a × Fin b × Fin c₀ → A) :=
    eSub.trans (Equiv.arrowCongr (Equiv.refl _) π) |>.trans eSub.symm
  refine ⟨bigPerm, ?_⟩
  funext C ⟨X, Y, Z⟩ ⟨i, j, k⟩
  simp only [blockConj, stdBlockPerm, cellPermCA, bigPerm, Equiv.trans_apply, Equiv.arrowCongr_apply,
    Equiv.refl_symm, eSub, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  change π (fun ijk : Fin p₁ × Fin p₂ × Fin p₃ =>
      ((block3 a b c₀ ha hb hc).symm C)
        ((p₁ : ℤ) * (((a : ℤ) * X + (i.val : ℤ)) / (p₁ : ℤ)) + (ijk.1.val : ℤ),
         (p₂ : ℤ) * (((b : ℤ) * Y + (j.val : ℤ)) / (p₂ : ℤ)) + (ijk.2.1.val : ℤ),
         (p₃ : ℤ) * (((c₀ : ℤ) * Z + (k.val : ℤ)) / (p₃ : ℤ)) + (ijk.2.2.val : ℤ)))
      (⟨(((a : ℤ) * X + (i.val : ℤ)) % (p₁ : ℤ)).toNat, by
          have hp0 : (0 : ℤ) < p₁ := by exact_mod_cast hp₁
          have := Int.emod_nonneg ((a : ℤ) * X + (i.val : ℤ)) (ne_of_gt hp0)
          have := Int.emod_lt_of_pos ((a : ℤ) * X + (i.val : ℤ)) hp0; omega⟩,
       ⟨(((b : ℤ) * Y + (j.val : ℤ)) % (p₂ : ℤ)).toNat, by
          have hp0 : (0 : ℤ) < p₂ := by exact_mod_cast hp₂
          have := Int.emod_nonneg ((b : ℤ) * Y + (j.val : ℤ)) (ne_of_gt hp0)
          have := Int.emod_lt_of_pos ((b : ℤ) * Y + (j.val : ℤ)) hp0; omega⟩,
       ⟨(((c₀ : ℤ) * Z + (k.val : ℤ)) % (p₃ : ℤ)).toNat, by
          have hp0 : (0 : ℤ) < p₃ := by exact_mod_cast hp₃
          have := Int.emod_nonneg ((c₀ : ℤ) * Z + (k.val : ℤ)) (ne_of_gt hp0)
          have := Int.emod_lt_of_pos ((c₀ : ℤ) * Z + (k.val : ℤ)) hp0; omega⟩) =
    π (fun ijk : Fin p₁ × Fin p₂ × Fin p₃ =>
        C (X, Y, Z) (s₁.symm ((s₁ i).1, ijk.1), s₂.symm ((s₂ j).1, ijk.2.1), s₃.symm ((s₃ k).1, ijk.2.2)))
      ((s₁ i).2, (s₂ j).2, (s₃ k).2)
  have h1 : ∀ {m p q : ℕ} (hm : 0 < m) (hp : 0 < p) (hmq : m = p * q) (X : ℤ) (i : Fin m),
      ((m : ℤ) * X + (i.val : ℤ)) / (p : ℤ) = (q : ℤ) * X + ((i.val / p : ℕ) : ℤ) ∧
      (((m : ℤ) * X + (i.val : ℤ)) % (p : ℤ)).toNat = i.val % p := by
    intro m p q hm hp hmq X i
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
    have hmZ : (m : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hmq
    have hrew : (m : ℤ) * X + (i.val : ℤ) = (p : ℤ) * ((q : ℤ) * X) + (i.val : ℤ) := by
      rw [hmZ]; ring
    constructor
    · rw [hrew, Int.mul_add_ediv_left _ _ (ne_of_gt hp0)]; rfl
    · rw [hrew, Int.mul_add_emod_self_left]
      have : (i.val : ℤ) % (p : ℤ) = ((i.val % p : ℕ) : ℤ) := rfl
      rw [this, Int.toNat_natCast]
  have ⟨hxD, hxM⟩ := h1 ha hp₁ hq₁ X i
  have ⟨hyD, hyM⟩ := h1 hb hp₂ hq₂ Y j
  have ⟨hzD, hzM⟩ := h1 hc hp₃ hq₃ Z k
  rw [hxD, hyD, hzD]
  have hsubEq :
      (fun ijk : Fin p₁ × Fin p₂ × Fin p₃ =>
        ((block3 a b c₀ ha hb hc).symm C)
          ((p₁ : ℤ) * ((q₁ : ℤ) * X + ((i.val / p₁ : ℕ) : ℤ)) + (ijk.1.val : ℤ),
           (p₂ : ℤ) * ((q₂ : ℤ) * Y + ((j.val / p₂ : ℕ) : ℤ)) + (ijk.2.1.val : ℤ),
           (p₃ : ℤ) * ((q₃ : ℤ) * Z + ((k.val / p₃ : ℕ) : ℤ)) + (ijk.2.2.val : ℤ))) =
      fun ijk : Fin p₁ × Fin p₂ × Fin p₃ =>
        C (X, Y, Z) (s₁.symm ((s₁ i).1, ijk.1), s₂.symm ((s₂ j).1, ijk.2.1), s₃.symm ((s₃ k).1, ijk.2.2)) := by
    funext ⟨r₁, r₂, r₃⟩
    have hstep : ∀ {m p q : ℕ} (hm : 0 < m) (hp : 0 < p) (hmq : m = p * q) (X : ℤ)
        (i : Fin m) (r : Fin p),
        (p : ℤ) * ((q : ℤ) * X + ((i.val / p : ℕ) : ℤ)) + (r.val : ℤ) =
          (m : ℤ) * X + ((p * (i.val / p) + r.val : ℕ) : ℤ) := by
      intro m p q hm hp hmq X i r
      have hmZ : (m : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hmq
      rw [hmZ]; push_cast; ring
    rw [hstep ha hp₁ hq₁ X i r₁, hstep hb hp₂ hq₂ Y j r₂, hstep hc hp₃ hq₃ Z k r₃]
    have hlt : ∀ {m p q : ℕ} (hp : 0 < p) (hmq : m = p * q) (i : Fin m) (r : Fin p),
        p * (i.val / p) + r.val < m := by
      intro m p q hp hmq i r
      have hdiv : i.val / p < q := Nat.div_lt_of_lt_mul (by rw [← hmq]; exact i.isLt)
      have := r.isLt; nlinarith
    let f₁ : Fin a := ⟨p₁ * (i.val / p₁) + r₁.val, hlt hp₁ hq₁ i r₁⟩
    let f₂ : Fin b := ⟨p₂ * (j.val / p₂) + r₂.val, hlt hp₂ hq₂ j r₂⟩
    let f₃ : Fin c₀ := ⟨p₃ * (k.val / p₃) + r₃.val, hlt hp₃ hq₃ k r₃⟩
    change ((block3 a b c₀ ha hb hc).symm C)
      ((a : ℤ) * X + (f₁.val : ℤ), (b : ℤ) * Y + (f₂.val : ℤ), (c₀ : ℤ) * Z + (f₃.val : ℤ)) = _
    have hbl := congr_fun (congr_fun (Equiv.apply_symm_apply (block3 a b c₀ ha hb hc) C) (X, Y, Z)) (f₁, f₂, f₃)
    exact hbl
  rw [hsubEq]
  apply congr_arg (π _)
  apply Prod.ext
  · apply Fin.ext; simp only [s₁, splitFin, Equiv.coe_fn_mk]; exact hxM
  · apply Prod.ext
    · apply Fin.ext; simp only [s₂, splitFin, Equiv.coe_fn_mk]; exact hyM
    · apply Fin.ext; simp only [s₃, splitFin, Equiv.coe_fn_mk]; exact hzM

/-- Any finite composition of periodic block permutations and generalized partial shifts on
    `Config3 A` (for a finite alphabet `A`) becomes a finite composition of cell permutations and
    generalized partial shifts after blocking by a common multiple of the block-permutation periods. -/
theorem isLocallyReversible_implies_blocked_elem {A : Type} [Fintype A]
    {F : Config3 A → Config3 A} (hF : IsLocallyReversible F) :
    ∃ (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀),
      IsCompOfElemLayers (blockConj a b c₀ ha hb hc F) := by
  rcases hF with ⟨fs, hfs, hcomp⟩
  have hex : ∀ ls : List (Config3 A → Config3 A),
      (∀ f ∈ ls, IsGeneralLocalLayer f) →
      ∃ (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀),
        ∀ a' b' c' : ℕ, 0 < a' → 0 < b' → 0 < c' → a ∣ a' → b ∣ b' → c₀ ∣ c' →
          ∀ ha' hb' hc',
            IsCompOfElemLayers (blockConj a' b' c' ha' hb' hc' (ls.foldr (fun f acc => f ∘ acc) id)) := by
    intro ls
    induction ls with
    | nil =>
      intro _
      refine ⟨1, 1, 1, Nat.one_pos, Nat.one_pos, Nat.one_pos, fun a' b' c' _ _ _ _ _ _ ha' hb' hc' => ?_⟩
      have hid : blockConj a' b' c' ha' hb' hc' (id : Config3 A → Config3 A) = id := by
        funext C; exact Equiv.apply_symm_apply (block3 a' b' c' ha' hb' hc') C
      rw [List.foldr_nil, hid]
      exact isCompOfElemLayers_id
    | cons f rest ih =>
      intro hmem
      have hf := hmem f List.mem_cons_self
      have hrest := fun g hg => hmem g (List.mem_cons_of_mem f hg)
      rcases ih hrest with ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hih⟩
      rcases hf with ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, o, disp, π, rfl⟩ | ⟨ι, hι, B, hB, e, v, rfl⟩
      · refine ⟨a₁ * p₁, b₁ * p₂, c₁ * p₃, Nat.mul_pos ha₁ hp₁, Nat.mul_pos hb₁ hp₂, Nat.mul_pos hc₁ hp₃,
          fun a' b' c' ha' hb' hc' hda hdb hdc _ _ _ => ?_⟩
        have hda₁ : a₁ ∣ a' := dvd_trans (dvd_mul_right a₁ p₁) hda
        have hdb₁ : b₁ ∣ b' := dvd_trans (dvd_mul_right b₁ p₂) hdb
        have hdc₁ : c₁ ∣ c' := dvd_trans (dvd_mul_right c₁ p₃) hdc
        have hdp₁ : p₁ ∣ a' := dvd_trans (dvd_mul_left p₁ a₁) hda
        have hdp₂ : p₂ ∣ b' := dvd_trans (dvd_mul_left p₂ b₁) hdb
        have hdp₃ : p₃ ∣ c' := dvd_trans (dvd_mul_left p₃ c₁) hdc
        rw [List.foldr_cons, blockConj_comp]
        refine isCompOfElemLayers_comp ?_ (hih a' b' c' ha' hb' hc' hda₁ hdb₁ hdc₁ ha' hb' hc')
        rw [blockConj_comp, blockConj_comp, blockConj_comp, blockConj_comp]
        exact isCompOfElemLayers_comp (blockConj_shift3 a' b' c' ha' hb' hc' _)
          (isCompOfElemLayers_comp (blockConj_gatherShift a' b' c' p₁ p₂ p₃ ha' hb' hc' hp₁ hp₂ hp₃ hdp₁ hdp₂ hdp₃ _)
            (isCompOfElemLayers_comp
              (isCompOfElemLayers_single (Or.inl (blockConj_stdBlockPerm a' b' c' p₁ p₂ p₃ ha' hb' hc' hp₁ hp₂ hp₃ hdp₁ hdp₂ hdp₃ π)))
              (isCompOfElemLayers_comp (blockConj_gatherShift a' b' c' p₁ p₂ p₃ ha' hb' hc' hp₁ hp₂ hp₃ hdp₁ hdp₂ hdp₃ disp)
                (blockConj_shift3 a' b' c' ha' hb' hc' o))))
      · refine ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, fun a' b' c' ha' hb' hc' hda hdb hdc _ _ _ => ?_⟩
        rw [List.foldr_cons, blockConj_comp]
        exact isCompOfElemLayers_comp
          (blockConj_partialShift a' b' c' ha' hb' hc' e v)
          (hih a' b' c' ha' hb' hc' hda hdb hdc ha' hb' hc')
  rcases hex fs hfs with ⟨a, b, c₀, ha, hb, hc, hblk⟩
  refine ⟨a, b, c₀, ha, hb, hc, ?_⟩
  rw [← hcomp]
  exact hblk a b c₀ ha hb hc dvd_rfl dvd_rfl dvd_rfl ha hb hc

/-- **Main Theorem (General Local Reversibility on `ℤ³`)**:
    `counterexampleCA` cannot be written as a finite composition of arbitrary periodic block
    permutations (with arbitrary periods, arbitrary Margolus offsets, and arbitrary residue-class
    tiling offsets) and generalized partial shifts. -/
theorem counterexample_not_locally_reversible :
    ¬ IsLocallyReversible counterexampleCA.toCA.toFun := by
  intro hloc
  rcases isLocallyReversible_implies_blocked_elem hloc with ⟨a, b, c₀, ha, hb, hc, hElem⟩
  exact counterexample_not_locally_reversible_blocked a b c₀ ha hb hc hElem

/-- **Summary Theorem (Negative Answer to Toffoli–Margolus 1990 Conjecture 8.1 / Kari 2018 Problem 3)**:
    There exists a finite nonempty alphabet `A` and a 3D reversible cellular automaton `F : RevCA3 A`
    which is NOT locally reversible:
    1. Under ANY periodic blocking `a × b × c₀` (`a, b, c₀ ≥ 1`), `F^{[a, b, c₀]}` cannot be written
       as a finite composition of cell permutations and generalized partial shifts.
    2. On `ℤ³`, `F` cannot be written as a finite composition of arbitrary periodic block permutations
       and generalized partial shifts. -/
theorem exists_non_locally_reversible_3D_CA :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (F : RevCA3 A),
      (∀ (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀),
        ¬ IsCompOfElemLayers (F.block a b c₀ ha hb hc).toCA.toFun) ∧
      ¬ IsLocallyReversible F.toCA.toFun :=
  ⟨AlphaT, inferInstance, inferInstance, counterexampleCA,
   counterexample_not_locally_reversible_blocked,
   counterexample_not_locally_reversible⟩

end RevCA

-- ===== Solution =====
/-!
# Proof of the statement in `Challenge.lean`

The counterexample is `RevCA.counterexampleCA` over the finite nonempty alphabet `RevCA.AlphaT`
constructed in `RevCA/CA3D.lean` from the two-dimensional subshifts of finite type `RevCA.ShiftX`
and `RevCA.ShiftY` (`RevCA/Factors2D.lean`, `RevCA/Quat.lean`, `RevCA/Positivity.lean`).
This file transports `RevCA.counterexampleCA` from `ℤ × ℤ × ℤ` to `Fin 3 → ℤ`, verifies that it is
a reversible 3D cellular automaton in the neighbourhood/local-rule sense, and bridges arbitrary
rectangular groupings and general fundamental-domain block permutations to
`RevCA.isLocallyReversible_implies_blocked_elem` and
`RevCA.counterexample_not_locally_reversible_blocked`.
-/

namespace ReversibleCellularAutomata

/-- A 3D cellular automaton on an alphabet `A`: a map on `A^{ℤ³}` given by a finite neighbourhood
`N ⊂ ℤ³` and a local rule `f : (N → A) → A`. -/
def IsCellularAutomaton {A : Type*} (F : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A)) : Prop :=
  ∃ (N : Finset (Fin 3 → ℤ)) (f : (N → A) → A),
    ∀ (c : (Fin 3 → ℤ) → A) (ξ : Fin 3 → ℤ),
      F c ξ = f (fun ν => c (ξ + ν.1))

/-- A 3D cellular automaton is reversible if it has a two-sided inverse that is also a 3D cellular
automaton. -/
def IsReversibleCA {A : Type*} (F : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A)) : Prop :=
  IsCellularAutomaton F ∧
  ∃ G : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A),
    IsCellularAutomaton G ∧ Function.LeftInverse G F ∧ Function.RightInverse G F

/-- Grouping cells of `ℤ³` into rectangular blocks of size `n 0 × n 1 × n 2`:
`groupConfig n c ζ ρ = c (i ↦ n i * ζ i + ρ i)`. -/
def groupConfig {A : Type*} (n : Fin 3 → ℕ) (c : (Fin 3 → ℤ) → A) :
    (Fin 3 → ℤ) → ((∀ i : Fin 3, Fin (n i)) → A) :=
  fun ζ ρ => c (fun i => (n i : ℤ) * ζ i + (ρ i : ℤ))

/-- A block permutation of `B^{ℤ³}`: given positive periods `m : Fin 3 → ℕ`, a finite set
`D ⊂ ℤ³` whose translates `D + m ⊙ κ` (`κ ∈ ℤ³`) partition `ℤ³`, and a permutation `π` of `B^D`,
`G` applies `π` independently to every block `D + m ⊙ κ`. -/
def IsBlockPermutation {B : Type*}
    (G : ((Fin 3 → ℤ) → B) → ((Fin 3 → ℤ) → B)) : Prop :=
  ∃ (m : Fin 3 → ℕ) (_ : ∀ i, 0 < m i) (D : Finset (Fin 3 → ℤ))
    (_ : Function.Bijective (fun p : (Fin 3 → ℤ) × D =>
      fun i : Fin 3 => (m i : ℤ) * p.1 i + p.2.1 i))
    (π : (D → B) ≃ (D → B)),
    ∀ (c : (Fin 3 → ℤ) → B) (κ : Fin 3 → ℤ) (ρ : D),
      G c (fun i => (m i : ℤ) * κ i + ρ.1 i) =
        π (fun ρ' => c (fun i => (m i : ℤ) * κ i + ρ'.1 i)) ρ

/-- A partial shift of `B^{ℤ³}`: given a finite track index `ι`, track alphabets `T : ι → Type`,
a bijection `χ : B ≃ ∀ i, T i`, and shift vectors `v : ι → ℤ³`, `G` shifts each track `i`
independently by `v i`. -/
def IsPartialShift {B : Type}
    (G : ((Fin 3 → ℤ) → B) → ((Fin 3 → ℤ) → B)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (T : ι → Type) (χ : B ≃ ∀ i, T i) (v : ι → Fin 3 → ℤ),
    ∀ (c : (Fin 3 → ℤ) → B) (ξ : Fin 3 → ℤ) (i : ι),
      χ (G c ξ) i = χ (c (ξ + v i)) i

/-- A map `F` on `A^{ℤ³}` is locally reversible if, after grouping cells into rectangular blocks
of some size `n 0 × n 1 × n 2` (`n i ≥ 1`), the grouped map `F^{[n]}` is a finite composition of
block permutations and partial shifts. -/
def IsLocallyReversible {A : Type}
    (F : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A)) : Prop :=
  ∃ (n : Fin 3 → ℕ) (_ : ∀ i, 0 < n i)
    (Gs : List (((Fin 3 → ℤ) → (∀ i : Fin 3, Fin (n i)) → A) →
                ((Fin 3 → ℤ) → (∀ i : Fin 3, Fin (n i)) → A))),
    (∀ G ∈ Gs, IsBlockPermutation G ∨ IsPartialShift G) ∧
    ∀ c, groupConfig n (F c) = Gs.foldr (fun G acc => G ∘ acc) id (groupConfig n c)

/-! ### Bridge between `Fin 3 → ℤ` and `ℤ × ℤ × ℤ` -/

private def e3 : (Fin 3 → ℤ) ≃ (ℤ × ℤ × ℤ) where
  toFun ξ := (ξ 0, ξ 1, ξ 2)
  invFun p := fun i =>
    match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2
  left_inv ξ := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨x, y, z⟩
    rfl

private lemma e3_add (ξ ν : Fin 3 → ℤ) :
    e3 (ξ + ν) = ((e3 ξ).1 + (e3 ν).1, (e3 ξ).2.1 + (e3 ν).2.1, (e3 ξ).2.2 + (e3 ν).2.2) := rfl

private lemma e3_symm_add (p q : ℤ × ℤ × ℤ) :
    e3.symm (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2) = e3.symm p + e3.symm q := by
  apply e3.injective
  simp only [Equiv.apply_symm_apply, e3_add]

private def cfgEquiv {A : Type*} : ((Fin 3 → ℤ) → A) ≃ RevCA.Config3 A where
  toFun c p := c (e3.symm p)
  invFun c ξ := c (e3 ξ)
  left_inv c := by funext ξ; simp
  right_inv c := by funext p; simp

private def conjToFin3 {A : Type*} (F : RevCA.Config3 A → RevCA.Config3 A) :
    ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A) :=
  fun c => cfgEquiv.symm (F (cfgEquiv c))

private def conjToProd3 {A : Type*} (G : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A)) :
    RevCA.Config3 A → RevCA.Config3 A :=
  fun c => cfgEquiv (G (cfgEquiv.symm c))

private lemma ca3_to_isCellularAutomaton {A : Type*} [Nonempty A] (F : RevCA.CA3 A) :
    IsCellularAutomaton (conjToFin3 F.toFun) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let rxy : ℤ := F.xyRadius
  let rz : ℤ := F.zRadius
  let box : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc (-rxy) rxy ×ˢ (Finset.Icc (-rxy) rxy ×ˢ Finset.Icc (-rz) rz)
  let N : Finset (Fin 3 → ℤ) := box.map e3.symm.toEmbedding
  let f : (N → A) → A := fun u =>
    F.toFun (fun p => if h : e3.symm p ∈ N then u ⟨e3.symm p, h⟩ else a₀) (0, 0, 0)
  refine ⟨N, f, fun c ξ => ?_⟩
  change F.toFun (cfgEquiv c) (e3 ξ) = f (fun ν => c (ξ + ν.1))
  have hsh : F.toFun (cfgEquiv c) (e3 ξ) =
      F.toFun (RevCA.shift3 (e3 ξ) (cfgEquiv c)) (0, 0, 0) := by
    have := congr_fun (F.shift_eq (e3 ξ) (cfgEquiv c)) (0, 0, 0)
    simpa [RevCA.shift3_apply] using this.symm
  rw [hsh]
  apply F.local_eq
  intro dx dy dz hdx hdy hdz
  have hmem : e3.symm (0 + dx, 0 + dy, 0 + dz) ∈ N := by
    simp only [N, box, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_product, Finset.mem_Icc]
    refine ⟨(dx, dy, dz), ?_, by simp⟩
    exact ⟨abs_le.mp hdx, abs_le.mp hdy, abs_le.mp hdz⟩
  dsimp only [f]
  rw [dif_pos hmem]
  simp only [RevCA.shift3_apply, cfgEquiv, Equiv.coe_fn_mk, zero_add]
  congr 1
  apply e3.injective
  simp [e3_add, add_comm]

private lemma revCA3_to_isReversibleCA {A : Type*} [Nonempty A] (F : RevCA.RevCA3 A) :
    IsReversibleCA (conjToFin3 F.toCA.toFun) := by
  refine ⟨ca3_to_isCellularAutomaton F.toCA, conjToFin3 F.invCA.toFun,
    ca3_to_isCellularAutomaton F.invCA, ?_, ?_⟩
  · intro c
    simp only [conjToFin3, Equiv.apply_symm_apply, F.left_inv, Equiv.symm_apply_apply]
  · intro c
    simp only [conjToFin3, Equiv.apply_symm_apply, F.right_inv, Equiv.symm_apply_apply]

/-! ### Bridging general block permutations and partial shifts to `RevCA` -/

private lemma blockPerm_to_periodicBlockPerm {B : Type}
    {G : ((Fin 3 → ℤ) → B) → ((Fin 3 → ℤ) → B)} (hG : IsBlockPermutation G) :
    RevCA.IsPeriodicBlockPerm (conjToProd3 G) := by
  classical
  rcases hG with ⟨m, hm, D, hbij, π, hGeq⟩
  let Φ : (Fin 3 → ℤ) × D ≃ (Fin 3 → ℤ) := Equiv.ofBijective _ hbij
  let p₁ := m 0; let p₂ := m 1; let p₃ := m 2
  have hp₁ : 0 < p₁ := hm 0
  have hp₂ : 0 < p₂ := hm 1
  have hp₃ : 0 < p₃ := hm 2
  let red : D → Fin p₁ × Fin p₂ × Fin p₃ := fun ρ =>
    (RevCA.modFin p₁ hp₁ (ρ.1 0), RevCA.modFin p₂ hp₂ (ρ.1 1), RevCA.modFin p₃ hp₃ (ρ.1 2))
  have hred_bij : Function.Bijective red := by
    constructor
    · intro ρ₁ ρ₂ hEq
      have h0 : ρ₁.1 0 % (p₁ : ℤ) = ρ₂.1 0 % (p₁ : ℤ) := by
        have := congr_arg (fun t => t.1.val) hEq
        dsimp only [red, RevCA.modFin] at this
        have h1 := Int.emod_nonneg (ρ₁.1 0) (ne_of_gt (by exact_mod_cast hp₁ : (0 : ℤ) < p₁))
        have h2 := Int.emod_nonneg (ρ₂.1 0) (ne_of_gt (by exact_mod_cast hp₁ : (0 : ℤ) < p₁))
        omega
      have h1 : ρ₁.1 1 % (p₂ : ℤ) = ρ₂.1 1 % (p₂ : ℤ) := by
        have := congr_arg (fun t => t.2.1.val) hEq
        dsimp only [red, RevCA.modFin] at this
        have h1' := Int.emod_nonneg (ρ₁.1 1) (ne_of_gt (by exact_mod_cast hp₂ : (0 : ℤ) < p₂))
        have h2' := Int.emod_nonneg (ρ₂.1 1) (ne_of_gt (by exact_mod_cast hp₂ : (0 : ℤ) < p₂))
        omega
      have h2 : ρ₁.1 2 % (p₃ : ℤ) = ρ₂.1 2 % (p₃ : ℤ) := by
        have := congr_arg (fun t => t.2.2.val) hEq
        dsimp only [red, RevCA.modFin] at this
        have h1' := Int.emod_nonneg (ρ₁.1 2) (ne_of_gt (by exact_mod_cast hp₃ : (0 : ℤ) < p₃))
        have h2' := Int.emod_nonneg (ρ₂.1 2) (ne_of_gt (by exact_mod_cast hp₃ : (0 : ℤ) < p₃))
        omega
      let κ : Fin 3 → ℤ := fun i => (ρ₁.1 i - ρ₂.1 i) / (m i : ℤ)
      have hΦeq : Φ (0, ρ₁) = Φ (κ, ρ₂) := by
        funext i
        dsimp only [Φ, Equiv.ofBijective_apply, κ]
        have hm_eq : ρ₁.1 i % (m i : ℤ) = ρ₂.1 i % (m i : ℤ) := by
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
        have hdvd : (m i : ℤ) ∣ ρ₁.1 i - ρ₂.1 i :=
          ⟨ρ₁.1 i / (m i : ℤ) - ρ₂.1 i / (m i : ℤ), by
            have hdiv1 := Int.mul_ediv_add_emod (ρ₁.1 i) (m i : ℤ)
            have hdiv2 := Int.mul_ediv_add_emod (ρ₂.1 i) (m i : ℤ)
            linarith⟩
        have hmul := Int.mul_ediv_cancel' hdvd
        change (m i : ℤ) * (0 : ℤ) + ρ₁.1 i = (m i : ℤ) * ((ρ₁.1 i - ρ₂.1 i) / (m i : ℤ)) + ρ₂.1 i
        linarith
      have hpair := Φ.injective hΦeq
      exact (Prod.mk.inj hpair).2
    · intro ⟨r₁, r₂, r₃⟩
      let x : Fin 3 → ℤ := e3.symm ((r₁.val : ℤ), (r₂.val : ℤ), (r₃.val : ℤ))
      obtain ⟨⟨κ, ρ⟩, hκρ⟩ := Φ.surjective x
      refine ⟨ρ, ?_⟩
      have hcoord : ∀ i : Fin 3, (m i : ℤ) * κ i + ρ.1 i = x i := fun i => congr_fun hκρ i
      dsimp only [red]
      apply Prod.ext
      · apply Fin.ext
        have h0 := hcoord 0
        have hp0 : (0 : ℤ) < p₁ := by exact_mod_cast hp₁
        have hmod : ρ.1 0 % (p₁ : ℤ) = (r₁.val : ℤ) := by
          have : ((p₁ : ℤ) * κ 0 + ρ.1 0) % (p₁ : ℤ) = (r₁.val : ℤ) % (p₁ : ℤ) := by
            rw [show (p₁ : ℤ) * κ 0 + ρ.1 0 = x 0 from h0]; rfl
          rw [Int.mul_add_emod_self_left,
              Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r₁.isLt : (r₁.val : ℤ) < p₁)] at this
          exact this
        dsimp only [RevCA.modFin]; rw [hmod]; exact Int.toNat_natCast _
      · apply Prod.ext
        · apply Fin.ext
          have h1 := hcoord 1
          have hmod : ρ.1 1 % (p₂ : ℤ) = (r₂.val : ℤ) := by
            have : ((p₂ : ℤ) * κ 1 + ρ.1 1) % (p₂ : ℤ) = (r₂.val : ℤ) % (p₂ : ℤ) := by
              rw [show (p₂ : ℤ) * κ 1 + ρ.1 1 = x 1 from h1]; rfl
            rw [Int.mul_add_emod_self_left,
                Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r₂.isLt : (r₂.val : ℤ) < p₂)] at this
            exact this
          dsimp only [RevCA.modFin]; rw [hmod]; exact Int.toNat_natCast _
        · apply Fin.ext
          have h2 := hcoord 2
          have hmod : ρ.1 2 % (p₃ : ℤ) = (r₃.val : ℤ) := by
            have : ((p₃ : ℤ) * κ 2 + ρ.1 2) % (p₃ : ℤ) = (r₃.val : ℤ) % (p₃ : ℤ) := by
              rw [show (p₃ : ℤ) * κ 2 + ρ.1 2 = x 2 from h2]; rfl
            rw [Int.mul_add_emod_self_left,
                Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r₃.isLt : (r₃.val : ℤ) < p₃)] at this
            exact this
          dsimp only [RevCA.modFin]; rw [hmod]; exact Int.toNat_natCast _
  let eD : D ≃ Fin p₁ × Fin p₂ × Fin p₃ := Equiv.ofBijective red hred_bij
  let disp : Fin p₁ × Fin p₂ × Fin p₃ → ℤ × ℤ × ℤ := fun r =>
    let ρ := eD.symm r
    (ρ.1 0 / (p₁ : ℤ), ρ.1 1 / (p₂ : ℤ), ρ.1 2 / (p₃ : ℤ))
  have hdisp_eq : ∀ r : Fin p₁ × Fin p₂ × Fin p₃,
      (p₁ : ℤ) * (disp r).1 + (r.1.val : ℤ) = (eD.symm r).1 0 ∧
      (p₂ : ℤ) * (disp r).2.1 + (r.2.1.val : ℤ) = (eD.symm r).1 1 ∧
      (p₃ : ℤ) * (disp r).2.2 + (r.2.2.val : ℤ) = (eD.symm r).1 2 := by
    intro r
    have hred_symm : red (eD.symm r) = r := eD.apply_symm_apply r
    have h0 : (r.1.val : ℤ) = (eD.symm r).1 0 % (p₁ : ℤ) := by
      have := congr_arg (fun t => t.1.val) hred_symm
      dsimp only [red, RevCA.modFin] at this
      have hnn := Int.emod_nonneg ((eD.symm r).1 0) (ne_of_gt (by exact_mod_cast hp₁ : (0 : ℤ) < p₁))
      omega
    have h1 : (r.2.1.val : ℤ) = (eD.symm r).1 1 % (p₂ : ℤ) := by
      have := congr_arg (fun t => t.2.1.val) hred_symm
      dsimp only [red, RevCA.modFin] at this
      have hnn := Int.emod_nonneg ((eD.symm r).1 1) (ne_of_gt (by exact_mod_cast hp₂ : (0 : ℤ) < p₂))
      omega
    have h2 : (r.2.2.val : ℤ) = (eD.symm r).1 2 % (p₃ : ℤ) := by
      have := congr_arg (fun t => t.2.2.val) hred_symm
      dsimp only [red, RevCA.modFin] at this
      have hnn := Int.emod_nonneg ((eD.symm r).1 2) (ne_of_gt (by exact_mod_cast hp₃ : (0 : ℤ) < p₃))
      omega
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [disp]; rw [h0]; exact Int.mul_ediv_add_emod _ _
    · dsimp only [disp]; rw [h1]; exact Int.mul_ediv_add_emod _ _
    · dsimp only [disp]; rw [h2]; exact Int.mul_ediv_add_emod _ _
  let π' : (Fin p₁ × Fin p₂ × Fin p₃ → B) ≃ (Fin p₁ × Fin p₂ × Fin p₃ → B) :=
    (Equiv.arrowCongr eD.symm (Equiv.refl B)).trans (π.trans (Equiv.arrowCongr eD (Equiv.refl B)))
  refine ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, (0, 0, 0), disp, π', ?_⟩
  funext c ⟨x, y, z⟩
  obtain ⟨⟨κ, ρ⟩, hκρ⟩ := Φ.surjective (e3.symm (x, y, z))
  have hx : x = (p₁ : ℤ) * κ 0 + ρ.1 0 := by
    have := congr_fun hκρ 0; simpa [Φ, e3, p₁] using this.symm
  have hy : y = (p₂ : ℤ) * κ 1 + ρ.1 1 := by
    have := congr_fun hκρ 1; simpa [Φ, e3, p₂] using this.symm
  have hz : z = (p₃ : ℤ) * κ 2 + ρ.1 2 := by
    have := congr_fun hκρ 2; simpa [Φ, e3, p₃] using this.symm
  have hLHS : conjToProd3 G c (x, y, z) =
      π (fun ρ' => c ((p₁ : ℤ) * κ 0 + ρ'.1 0, (p₂ : ℤ) * κ 1 + ρ'.1 1, (p₃ : ℤ) * κ 2 + ρ'.1 2)) ρ := by
    change G (cfgEquiv.symm c) (e3.symm (x, y, z)) = _
    rw [← hκρ]
    change G (cfgEquiv.symm c) (fun i => (m i : ℤ) * κ i + ρ.1 i) = _
    rw [hGeq (cfgEquiv.symm c) κ ρ]
    rfl
  rw [hLHS]
  let r : Fin p₁ × Fin p₂ × Fin p₃ := eD ρ
  have hr_symm : eD.symm r = ρ := eD.symm_apply_apply ρ
  have hd := hdisp_eq r
  rw [hr_symm] at hd
  have hx' : x = (p₁ : ℤ) * (κ 0 + (disp r).1) + (r.1.val : ℤ) := by linarith [hx, hd.1]
  have hy' : y = (p₂ : ℤ) * (κ 1 + (disp r).2.1) + (r.2.1.val : ℤ) := by linarith [hy, hd.2.1]
  have hz' : z = (p₃ : ℤ) * (κ 2 + (disp r).2.2) + (r.2.2.val : ℤ) := by linarith [hz, hd.2.2]
  have hmodx : RevCA.modFin p₁ hp₁ x = r.1 := by
    apply Fin.ext
    rw [hx']; dsimp only [RevCA.modFin]
    rw [RevCA.emod_mul_add_fin hp₁]
    exact Int.toNat_natCast r.1.val
  have hmody : RevCA.modFin p₂ hp₂ y = r.2.1 := by
    apply Fin.ext
    rw [hy']; dsimp only [RevCA.modFin]
    rw [RevCA.emod_mul_add_fin hp₂]
    exact Int.toNat_natCast r.2.1.val
  have hmodz : RevCA.modFin p₃ hp₃ z = r.2.2 := by
    apply Fin.ext
    rw [hz']; dsimp only [RevCA.modFin]
    rw [RevCA.emod_mul_add_fin hp₃]
    exact Int.toNat_natCast r.2.2.val
  have hshift0 : ∀ f : RevCA.Config3 B, RevCA.shift3 (0, 0, 0) f = f := by
    intro f; funext ⟨a, b, d⟩; simp [RevCA.shift3]
  have hshift0' : (-((0 : ℤ)), -((0 : ℤ)), -((0 : ℤ))) = (0, 0, 0) := by norm_num
  simp only [Function.comp_apply, hshift0', hshift0]
  dsimp only [RevCA.gatherShift]
  rw [hmodx, hmody, hmodz]
  have hx_sub : x + (p₁ : ℤ) * -(disp r).1 = (p₁ : ℤ) * κ 0 + (r.1.val : ℤ) := by linarith [hx']
  have hy_sub : y + (p₂ : ℤ) * -(disp r).2.1 = (p₂ : ℤ) * κ 1 + (r.2.1.val : ℤ) := by linarith [hy']
  have hz_sub : z + (p₃ : ℤ) * -(disp r).2.2 = (p₃ : ℤ) * κ 2 + (r.2.2.val : ℤ) := by linarith [hz']
  rw [hx_sub, hy_sub, hz_sub]
  dsimp only [RevCA.stdBlockPerm, RevCA.block3, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
  rw [RevCA.ediv_mul_add_fin hp₁, RevCA.ediv_mul_add_fin hp₂, RevCA.ediv_mul_add_fin hp₃]
  have hmod_r1 : (⟨(((p₁ : ℤ) * κ 0 + (r.1.val : ℤ)) % (p₁ : ℤ)).toNat, by
      have hp0 : (0 : ℤ) < p₁ := by exact_mod_cast hp₁
      have := Int.emod_nonneg ((p₁ : ℤ) * κ 0 + (r.1.val : ℤ)) (ne_of_gt hp0)
      have := Int.emod_lt_of_pos ((p₁ : ℤ) * κ 0 + (r.1.val : ℤ)) hp0; omega⟩ : Fin p₁) = r.1 := by
    apply Fin.ext; dsimp only; rw [RevCA.emod_mul_add_fin hp₁]; exact Int.toNat_natCast _
  have hmod_r2 : (⟨(((p₂ : ℤ) * κ 1 + (r.2.1.val : ℤ)) % (p₂ : ℤ)).toNat, by
      have hp0 : (0 : ℤ) < p₂ := by exact_mod_cast hp₂
      have := Int.emod_nonneg ((p₂ : ℤ) * κ 1 + (r.2.1.val : ℤ)) (ne_of_gt hp0)
      have := Int.emod_lt_of_pos ((p₂ : ℤ) * κ 1 + (r.2.1.val : ℤ)) hp0; omega⟩ : Fin p₂) = r.2.1 := by
    apply Fin.ext; dsimp only; rw [RevCA.emod_mul_add_fin hp₂]; exact Int.toNat_natCast _
  have hmod_r3 : (⟨(((p₃ : ℤ) * κ 2 + (r.2.2.val : ℤ)) % (p₃ : ℤ)).toNat, by
      have hp0 : (0 : ℤ) < p₃ := by exact_mod_cast hp₃
      have := Int.emod_nonneg ((p₃ : ℤ) * κ 2 + (r.2.2.val : ℤ)) (ne_of_gt hp0)
      have := Int.emod_lt_of_pos ((p₃ : ℤ) * κ 2 + (r.2.2.val : ℤ)) hp0; omega⟩ : Fin p₃) = r.2.2 := by
    apply Fin.ext; dsimp only; rw [RevCA.emod_mul_add_fin hp₃]; exact Int.toNat_natCast _
  simp only [hmod_r1, hmod_r2, hmod_r3]
  simp only [π', Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply]
  rw [show eD.symm (r.1, r.2.1, r.2.2) = ρ from hr_symm]
  apply congr_fun (congr_arg π ?_) ρ
  funext ρ'
  let r' := eD ρ'
  have hr'_symm : eD.symm r' = ρ' := eD.symm_apply_apply ρ'
  have hd' := hdisp_eq r'
  rw [hr'_symm] at hd'
  have hmr1 : RevCA.modFin p₁ hp₁ ((p₁ : ℤ) * κ 0 + (r'.1.val : ℤ)) = r'.1 := by
    apply Fin.ext; dsimp only [RevCA.modFin]; rw [RevCA.emod_mul_add_fin hp₁]; exact Int.toNat_natCast _
  have hmr2 : RevCA.modFin p₂ hp₂ ((p₂ : ℤ) * κ 1 + (r'.2.1.val : ℤ)) = r'.2.1 := by
    apply Fin.ext; dsimp only [RevCA.modFin]; rw [RevCA.emod_mul_add_fin hp₂]; exact Int.toNat_natCast _
  have hmr3 : RevCA.modFin p₃ hp₃ ((p₃ : ℤ) * κ 2 + (r'.2.2.val : ℤ)) = r'.2.2 := by
    apply Fin.ext; dsimp only [RevCA.modFin]; rw [RevCA.emod_mul_add_fin hp₃]; exact Int.toNat_natCast _
  change _ = c (((p₁ : ℤ) * κ 0 + (r'.1.val : ℤ)) +
      (p₁ : ℤ) * (disp (RevCA.modFin p₁ hp₁ ((p₁ : ℤ) * κ 0 + (r'.1.val : ℤ)),
                        RevCA.modFin p₂ hp₂ ((p₂ : ℤ) * κ 1 + (r'.2.1.val : ℤ)),
                        RevCA.modFin p₃ hp₃ ((p₃ : ℤ) * κ 2 + (r'.2.2.val : ℤ)))).1,
    ((p₂ : ℤ) * κ 1 + (r'.2.1.val : ℤ)) +
      (p₂ : ℤ) * (disp (RevCA.modFin p₁ hp₁ ((p₁ : ℤ) * κ 0 + (r'.1.val : ℤ)),
                        RevCA.modFin p₂ hp₂ ((p₂ : ℤ) * κ 1 + (r'.2.1.val : ℤ)),
                        RevCA.modFin p₃ hp₃ ((p₃ : ℤ) * κ 2 + (r'.2.2.val : ℤ)))).2.1,
    ((p₃ : ℤ) * κ 2 + (r'.2.2.val : ℤ)) +
      (p₃ : ℤ) * (disp (RevCA.modFin p₁ hp₁ ((p₁ : ℤ) * κ 0 + (r'.1.val : ℤ)),
                        RevCA.modFin p₂ hp₂ ((p₂ : ℤ) * κ 1 + (r'.2.1.val : ℤ)),
                        RevCA.modFin p₃ hp₃ ((p₃ : ℤ) * κ 2 + (r'.2.2.val : ℤ)))).2.2)
  rw [hmr1, hmr2, hmr3]
  congr 1
  apply Prod.ext
  · linarith [hd'.1]
  · apply Prod.ext <;> linarith [hd'.2.1, hd'.2.2]

private lemma partialShift_to_revCAPartialShift {B : Type} [Fintype B] [Nonempty B]
    {G : ((Fin 3 → ℤ) → B) → ((Fin 3 → ℤ) → B)} (hG : IsPartialShift G) :
    RevCA.IsPartialShift (conjToProd3 G) := by
  classical
  rcases hG with ⟨ι, hι, T, χ, v, hGeq⟩
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have hTfin : ∀ i : ι, Fintype (T i) := fun i => by
    have hinj : Function.Injective (fun x : T i => χ.symm (Function.update (χ b₀) i x)) := by
      intro x y hxy
      have := congr_fun (congr_arg χ hxy) i
      simpa using this
    have : Finite (T i) := Finite.of_injective _ hinj
    exact Fintype.ofFinite (T i)
  refine ⟨ι, hι, T, hTfin, χ, fun i => e3 (v i), ?_⟩
  funext c ⟨x, y, z⟩
  dsimp only [conjToProd3, RevCA.partialShiftCA, cfgEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  apply χ.injective
  funext i
  rw [hGeq (fun ξ => c (e3 ξ)) (e3.symm (x, y, z)) i, Equiv.apply_symm_apply]
  rfl

/-! ### Conjugation by a cellwise alphabet equivalence and nested blocking -/

private def mapCfg {A B : Type*} (e : A ≃ B) : RevCA.Config3 A ≃ RevCA.Config3 B where
  toFun c p := e (c p)
  invFun c p := e.symm (c p)
  left_inv c := by funext p; simp
  right_inv c := by funext p; simp

private def conjCell {A B : Type*} (e : A ≃ B) (f : RevCA.Config3 A → RevCA.Config3 A) :
    RevCA.Config3 B → RevCA.Config3 B :=
  fun c => mapCfg e (f ((mapCfg e).symm c))

private lemma isGeneralLocalLayer_conjCell {A B : Type} (e : A ≃ B)
    {f : RevCA.Config3 A → RevCA.Config3 A} (hf : RevCA.IsGeneralLocalLayer f) :
    RevCA.IsGeneralLocalLayer (conjCell e f) := by
  rcases hf with ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, o, disp, π, rfl⟩ | ⟨ι, hι, T, hT, χ, v, rfl⟩
  · left
    let eBlk : (Fin p₁ × Fin p₂ × Fin p₃ → A) ≃ (Fin p₁ × Fin p₂ × Fin p₃ → B) :=
      Equiv.arrowCongr (Equiv.refl _) e
    refine ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, o, disp, eBlk.symm.trans (π.trans eBlk), ?_⟩
    funext c ⟨x, y, z⟩
    simp only [conjCell, mapCfg, Function.comp_apply, RevCA.shift3, RevCA.gatherShift,
      RevCA.stdBlockPerm, RevCA.block3, eBlk, Equiv.trans_apply, Equiv.arrowCongr_apply,
      Equiv.arrowCongr_symm, Equiv.refl_apply, Equiv.refl_symm, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk]
    rfl
  · right
    refine ⟨ι, hι, T, hT, e.symm.trans χ, v, ?_⟩
    funext c ⟨x, y, z⟩
    simp only [conjCell, mapCfg, RevCA.partialShiftCA, Equiv.trans_apply, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]

private lemma isCompOfElemLayers_conjCell {A B : Type} (e : A ≃ B)
    {F : RevCA.Config3 A → RevCA.Config3 A} (hF : RevCA.IsCompOfElemLayers F) :
    RevCA.IsCompOfElemLayers (conjCell e F) := by
  rcases hF with ⟨fs, hfs, rfl⟩
  refine ⟨fs.map (conjCell e), ?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩
    rcases hfs f hf with ⟨π, rfl⟩ | ⟨ι, hι, T, hT, χ, v, rfl⟩
    · left
      refine ⟨e.symm.trans (π.trans e), ?_⟩
      funext c p
      simp [conjCell, mapCfg, RevCA.cellPermCA]
    · right
      refine ⟨ι, hι, T, hT, e.symm.trans χ, v, ?_⟩
      funext c ⟨x, y, z⟩
      simp [conjCell, mapCfg, RevCA.partialShiftCA]
  · induction fs with
    | nil =>
      funext c p; simp [conjCell, mapCfg]
    | cons f rest ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [ih (fun g hg => hfs g (List.mem_cons_of_mem f hg))]
      funext c p
      simp [conjCell, mapCfg]

private def splitFin {n m : ℕ} (hn : 0 < n) : Fin (n * m) ≃ Fin m × Fin n where
  toFun i :=
    (⟨i.val / n, Nat.div_lt_of_lt_mul i.isLt⟩,
     ⟨i.val % n, Nat.mod_lt _ hn⟩)
  invFun p := ⟨n * p.1.val + p.2.val, by
    have := p.1.isLt; have := p.2.isLt; nlinarith⟩
  left_inv i := by ext; dsimp only; exact Nat.div_add_mod i.val n
  right_inv p := by
    apply Prod.ext <;> ext <;> dsimp only
    · rw [Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

private def nestedBlockEquiv {A : Type*} (n₀ n₁ n₂ m₀ m₁ m₂ : ℕ)
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    (Fin m₀ × Fin m₁ × Fin m₂ → Fin n₀ × Fin n₁ × Fin n₂ → A) ≃
    (Fin (n₀ * m₀) × Fin (n₁ * m₁) × Fin (n₂ * m₂) → A) where
  toFun g ijk :=
    let s₀ := splitFin hn₀ ijk.1
    let s₁ := splitFin hn₁ ijk.2.1
    let s₂ := splitFin hn₂ ijk.2.2
    g (s₀.1, s₁.1, s₂.1) (s₀.2, s₁.2, s₂.2)
  invFun h uvw r :=
    h ((splitFin hn₀).symm (uvw.1, r.1),
       (splitFin hn₁).symm (uvw.2.1, r.2.1),
       (splitFin hn₂).symm (uvw.2.2, r.2.2))
  left_inv g := by
    funext ⟨u, v, w⟩ ⟨r₀, r₁, r₂⟩
    dsimp only; simp
  right_inv h := by
    funext ⟨i, j, k⟩
    dsimp only; simp

private lemma nested_block3_eq {A : Type*} (n₀ n₁ n₂ m₀ m₁ m₂ : ℕ)
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (c : RevCA.Config3 A) :
    mapCfg (nestedBlockEquiv n₀ n₁ n₂ m₀ m₁ m₂ hn₀ hn₁ hn₂)
      (RevCA.block3 m₀ m₁ m₂ hm₀ hm₁ hm₂ (RevCA.block3 n₀ n₁ n₂ hn₀ hn₁ hn₂ c)) =
    RevCA.block3 (n₀ * m₀) (n₁ * m₁) (n₂ * m₂)
      (Nat.mul_pos hn₀ hm₀) (Nat.mul_pos hn₁ hm₁) (Nat.mul_pos hn₂ hm₂) c := by
  funext ⟨x, y, z⟩ ⟨i, j, k⟩
  change c ((n₀ : ℤ) * ((m₀ : ℤ) * x + ((i.val / n₀ : ℕ) : ℤ)) + ((i.val % n₀ : ℕ) : ℤ),
            (n₁ : ℤ) * ((m₁ : ℤ) * y + ((j.val / n₁ : ℕ) : ℤ)) + ((j.val % n₁ : ℕ) : ℤ),
            (n₂ : ℤ) * ((m₂ : ℤ) * z + ((k.val / n₂ : ℕ) : ℤ)) + ((k.val % n₂ : ℕ) : ℤ)) =
         c (((n₀ * m₀ : ℕ) : ℤ) * x + (i.val : ℤ),
            ((n₁ * m₁ : ℕ) : ℤ) * y + (j.val : ℤ),
            ((n₂ * m₂ : ℕ) : ℤ) * z + (k.val : ℤ))
  have h1 : ∀ {n m : ℕ} (x : ℤ) (i : Fin (n * m)),
      (n : ℤ) * ((m : ℤ) * x + ((i.val / n : ℕ) : ℤ)) + ((i.val % n : ℕ) : ℤ) =
        ((n * m : ℕ) : ℤ) * x + (i.val : ℤ) := by
    intro n m x i
    have hdm : n * (i.val / n) + i.val % n = i.val := Nat.div_add_mod i.val n
    have hdmZ : (n : ℤ) * ((i.val / n : ℕ) : ℤ) + ((i.val % n : ℕ) : ℤ) = (i.val : ℤ) := by
      exact_mod_cast hdm
    push_cast; linarith
  rw [h1 x i, h1 y j, h1 z k]

/-! ### Main theorem -/

private lemma not_locallyReversible_of_not_blocked {A : Type} [Fintype A] [Nonempty A]
    (F : RevCA.RevCA3 A)
    (hnot : ∀ (a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c₀),
      ¬ RevCA.IsCompOfElemLayers (F.block a b c₀ ha hb hc).toCA.toFun) :
    ¬ IsLocallyReversible (conjToFin3 F.toCA.toFun) := by
  rintro ⟨n, hn, Gs, hGs, hcomp⟩
  let n₀ := n 0; let n₁ := n 1; let n₂ := n 2
  have hn₀ : 0 < n₀ := hn 0
  have hn₁ : 0 < n₁ := hn 1
  have hn₂ : 0 < n₂ := hn 2
  let eIdx : (∀ i : Fin 3, Fin (n i)) ≃ Fin n₀ × Fin n₁ × Fin n₂ :=
    { toFun := fun ρ => (ρ 0, ρ 1, ρ 2)
      invFun := fun p i =>
        match i with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2.1
        | ⟨2, _⟩ => p.2.2
      left_inv := fun ρ => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨i, j, k⟩ => rfl }
  let eBlk : ((∀ i : Fin 3, Fin (n i)) → A) ≃ (Fin n₀ × Fin n₁ × Fin n₂ → A) :=
    Equiv.arrowCongr eIdx (Equiv.refl _)
  have hgroup : ∀ c : RevCA.Config3 A,
      mapCfg eBlk (cfgEquiv (groupConfig n (cfgEquiv.symm c))) =
        RevCA.block3 n₀ n₁ n₂ hn₀ hn₁ hn₂ c := by
    intro c
    funext ⟨x, y, z⟩ ⟨i, j, k⟩
    rfl
  let fs : List (RevCA.Config3 (Fin n₀ × Fin n₁ × Fin n₂ → A) →
                 RevCA.Config3 (Fin n₀ × Fin n₁ × Fin n₂ → A)) :=
    Gs.map (fun G => conjCell eBlk (conjToProd3 G))
  have hfs_layer : ∀ f ∈ fs, RevCA.IsGeneralLocalLayer f := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨G, hGmem, rfl⟩
    apply isGeneralLocalLayer_conjCell eBlk
    rcases hGs G hGmem with hbp | hps
    · exact Or.inl (blockPerm_to_periodicBlockPerm hbp)
    · exact Or.inr (partialShift_to_revCAPartialShift hps)
  have hfs_fold : ∀ (ls : List (((Fin 3 → ℤ) → (∀ i : Fin 3, Fin (n i)) → A) →
                                ((Fin 3 → ℤ) → (∀ i : Fin 3, Fin (n i)) → A))) C,
      (ls.map (fun G => conjCell eBlk (conjToProd3 G))).foldr (fun f acc => f ∘ acc) id C =
        mapCfg eBlk (cfgEquiv (ls.foldr (fun G acc => G ∘ acc) id
          (cfgEquiv.symm ((mapCfg eBlk).symm C)))) := by
    intro ls C
    induction ls with
    | nil =>
      simp
    | cons G rest ih =>
      simp only [List.map_cons, List.foldr_cons, Function.comp_apply]
      rw [ih]
      dsimp only [conjCell, conjToProd3]
      simp only [Equiv.symm_apply_apply]
  have hBlockedLoc :
      RevCA.IsLocallyReversible (F.block n₀ n₁ n₂ hn₀ hn₁ hn₂).toCA.toFun := by
    refine ⟨fs, hfs_layer, ?_⟩
    funext C
    rw [hfs_fold Gs C]
    set c : RevCA.Config3 A := (RevCA.block3 n₀ n₁ n₂ hn₀ hn₁ hn₂).symm C
    have hC : C = RevCA.block3 n₀ n₁ n₂ hn₀ hn₁ hn₂ c := (Equiv.apply_symm_apply _ C).symm
    have hpre : cfgEquiv.symm ((mapCfg eBlk).symm C) = groupConfig n (cfgEquiv.symm c) := by
      rw [hC, ← hgroup c, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [hpre, ← hcomp (cfgEquiv.symm c)]
    have hFc : conjToFin3 F.toCA.toFun (cfgEquiv.symm c) =
        cfgEquiv.symm (F.toCA.toFun c) := by
      simp [conjToFin3]
    rw [hFc, hgroup]
    rfl
  obtain ⟨m₀, m₁, m₂, hm₀, hm₁, hm₂, hElem⟩ :=
    RevCA.isLocallyReversible_implies_blocked_elem hBlockedLoc
  let eNest := nestedBlockEquiv (A := A) n₀ n₁ n₂ m₀ m₁ m₂ hn₀ hn₁ hn₂
  have hElem' := isCompOfElemLayers_conjCell eNest hElem
  have hEqCA :
      conjCell eNest (RevCA.blockConj m₀ m₁ m₂ hm₀ hm₁ hm₂
        (F.block n₀ n₁ n₂ hn₀ hn₁ hn₂).toCA.toFun) =
      (F.block (n₀ * m₀) (n₁ * m₁) (n₂ * m₂)
        (Nat.mul_pos hn₀ hm₀) (Nat.mul_pos hn₁ hm₁) (Nat.mul_pos hn₂ hm₂)).toCA.toFun := by
    funext C
    set c : RevCA.Config3 A :=
      (RevCA.block3 (n₀ * m₀) (n₁ * m₁) (n₂ * m₂)
        (Nat.mul_pos hn₀ hm₀) (Nat.mul_pos hn₁ hm₁) (Nat.mul_pos hn₂ hm₂)).symm C
    have hC : C = RevCA.block3 (n₀ * m₀) (n₁ * m₁) (n₂ * m₂)
        (Nat.mul_pos hn₀ hm₀) (Nat.mul_pos hn₁ hm₁) (Nat.mul_pos hn₂ hm₂) c :=
      (Equiv.apply_symm_apply _ C).symm
    dsimp only [conjCell, RevCA.blockConj, RevCA.RevCA3.block, RevCA.CA3.block]
    conv_lhs =>
      rw [hC, ← nested_block3_eq n₀ n₁ n₂ m₀ m₁ m₂ hn₀ hn₁ hn₂ hm₀ hm₁ hm₂ c]
    conv_rhs => rw [hC]
    simp only [eNest, Equiv.symm_apply_apply]
    exact nested_block3_eq n₀ n₁ n₂ m₀ m₁ m₂ hn₀ hn₁ hn₂ hm₀ hm₁ hm₂ (F.toCA.toFun c)
  rw [hEqCA] at hElem'
  exact hnot (n₀ * m₀) (n₁ * m₁) (n₂ * m₂)
    (Nat.mul_pos hn₀ hm₀) (Nat.mul_pos hn₁ hm₁) (Nat.mul_pos hn₂ hm₂) hElem'

theorem exists_non_locally_reversible_3d_ca :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (F : ((Fin 3 → ℤ) → A) → ((Fin 3 → ℤ) → A)),
      IsReversibleCA F ∧ ¬ IsLocallyReversible F :=
  ⟨RevCA.AlphaT, inferInstance, inferInstance,
    conjToFin3 RevCA.counterexampleCA.toCA.toFun,
    revCA3_to_isReversibleCA RevCA.counterexampleCA,
    not_locallyReversible_of_not_blocked RevCA.counterexampleCA
      RevCA.counterexample_not_locally_reversible_blocked⟩

end ReversibleCellularAutomata

namespace RevCABridge

open ReversibleCellularAutomata

variable {A : Type} {q : ℕ}

/-- The alphabet after the trivial grouping of cells into `1 × 1 × 1` blocks. -/
abbrev GB (A : Type) := (∀ i : Fin 3, Fin ((fun _ : Fin 3 => 1) i)) → A

instance : Unique (∀ i : Fin 3, Fin ((fun _ : Fin 3 => 1) i)) :=
  inferInstanceAs (Unique (∀ _ : Fin 3, Fin 1))

def eB (e : A ≃ Fin q) : GB A ≃ Fin q :=
  (Equiv.funUnique (∀ i : Fin 3, Fin ((fun _ : Fin 3 => 1) i)) A).trans e

def up (e : A ≃ Fin q) (c : (Fin 3 → ℤ) → Fin q) : (Fin 3 → ℤ) → GB A :=
  fun ζ => (eB e).symm (c ζ)

def dn (e : A ≃ Fin q) (g : (Fin 3 → ℤ) → GB A) : (Fin 3 → ℤ) → Fin q :=
  fun ζ => eB e (g ζ)

lemma up_dn (e : A ≃ Fin q) (g : (Fin 3 → ℤ) → GB A) : up e (dn e g) = g := by
  funext ζ
  simp [up, dn]

lemma dn_up (e : A ≃ Fin q) (c : (Fin 3 → ℤ) → Fin q) : dn e (up e c) = c := by
  funext ζ
  simp [up, dn]

def conj (e : A ≃ Fin q) (G : ((Fin 3 → ℤ) → Fin q) → ((Fin 3 → ℤ) → Fin q)) :
    ((Fin 3 → ℤ) → GB A) → ((Fin 3 → ℤ) → GB A) :=
  fun g => up e (G (dn e g))

lemma fold_conj (e : A ≃ Fin q)
    (ops : List (((Fin 3 → ℤ) → Fin q) → ((Fin 3 → ℤ) → Fin q)))
    (g : (Fin 3 → ℤ) → GB A) :
    (ops.map (conj e)).foldr (fun G acc => G ∘ acc) id g =
      up e (ops.foldr Function.comp id (dn e g)) := by
  induction ops generalizing g with
  | nil => simp [up_dn]
  | cons G rest ih =>
    simp only [List.map_cons, List.foldr_cons, Function.comp_apply]
    rw [ih]
    simp [conj, dn_up]

lemma conj_shift (e : A ≃ Fin q) {G : ((Fin 3 → ℤ) → Fin q) → ((Fin 3 → ℤ) → Fin q)}
    (h : OMA.S_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever.IsPartialShift
      (d := 3) (q := q) G) :
    ReversibleCellularAutomata.IsPartialShift (conj e G) := by
  obtain ⟨m, size, e', shift, hs⟩ := h
  refine ⟨Fin m, inferInstance, fun j => Fin (size j), (eB e).trans e', shift, ?_⟩
  intro g ξ i
  show e' (eB e ((eB e).symm (G (dn e g) ξ))) i = e' (eB e (g (ξ + shift i))) i
  rw [Equiv.apply_symm_apply, hs]
  rfl

lemma conj_block (e : A ≃ Fin q) {G : ((Fin 3 → ℤ) → Fin q) → ((Fin 3 → ℤ) → Fin q)}
    (h : OMA.S_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever.IsBlockPermutation
      (d := 3) (q := q) G) :
    ReversibleCellularAutomata.IsBlockPermutation (conj e G) := by
  classical
  obtain ⟨width, origin, perm, hw, hp⟩ := h
  let pt : (∀ j, Fin (width j)) → (Fin 3 → ℤ) := fun cell j => origin j + ((cell j).val : ℤ)
  have hpt_inj : Function.Injective pt := by
    intro c1 c2 h12
    funext j
    have h3 := congrFun h12 j
    simp only [pt] at h3
    exact Fin.ext (by omega)
  let D : Finset (Fin 3 → ℤ) := Finset.univ.image pt
  let emb : (∀ j, Fin (width j)) → D :=
    fun cell => ⟨pt cell, Finset.mem_image_of_mem pt (Finset.mem_univ cell)⟩
  have hemb : Function.Bijective emb := by
    constructor
    · intro c1 c2 h12
      exact hpt_inj (congrArg Subtype.val h12)
    · rintro ⟨x, hx⟩
      obtain ⟨cell, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨cell, rfl⟩
  let eD : (∀ j, Fin (width j)) ≃ D := Equiv.ofBijective emb hemb
  have hval : ∀ (cell : ∀ j, Fin (width j)) (j : Fin 3),
      (eD cell).1 j = origin j + ((cell j).val : ℤ) := fun _ _ => rfl
  have hsite : ∀ (κ : Fin 3 → ℤ) (cell : ∀ j, Fin (width j)),
      (fun i => (width i : ℤ) * κ i + (eD cell).1 i) =
        OMA.S_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever.site
          width origin κ cell := by
    intro κ cell
    funext i
    simp only [hval,
      OMA.S_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever.site]
    ring
  have hwpos : ∀ i, (0 : ℤ) < width i := fun i => by exact_mod_cast hw i
  have hbij : Function.Bijective
      (fun p : (Fin 3 → ℤ) × D => fun i : Fin 3 => (width i : ℤ) * p.1 i + p.2.1 i) := by
    constructor
    · rintro ⟨κ1, ρ1⟩ ⟨κ2, ρ2⟩ h12
      obtain ⟨c1, rfl⟩ := eD.surjective ρ1
      obtain ⟨c2, rfl⟩ := eD.surjective ρ2
      have key : ∀ i, κ1 i = κ2 i ∧ c1 i = c2 i := by
        intro i
        have hi := congrFun h12 i
        simp only [hval] at hi
        have hwi := hwpos i
        have h1 : ((c1 i).val : ℤ) < width i := by exact_mod_cast (c1 i).isLt
        have h2 : ((c2 i).val : ℤ) < width i := by exact_mod_cast (c2 i).isLt
        have h1' : (0 : ℤ) ≤ ((c1 i).val : ℤ) := Int.natCast_nonneg _
        have h2' : (0 : ℤ) ≤ ((c2 i).val : ℤ) := Int.natCast_nonneg _
        have hk : κ1 i = κ2 i := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h5 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ κ2 i - κ1 i by omega) hwi.le
            nlinarith
          · have h5 := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ κ1 i - κ2 i by omega) hwi.le
            nlinarith
        refine ⟨hk, Fin.ext ?_⟩
        rw [hk] at hi
        have h6 : ((c1 i).val : ℤ) = ((c2 i).val : ℤ) := by linarith
        exact_mod_cast h6
      have hκ : κ1 = κ2 := funext fun i => (key i).1
      have hc : c1 = c2 := funext fun i => (key i).2
      subst hκ
      subst hc
      rfl
    · intro x
      refine ⟨(fun i => (x i - origin i) / (width i : ℤ),
        eD (fun i => ⟨((x i - origin i) % (width i : ℤ)).toNat, ?_⟩)), ?_⟩
      · have h0 := Int.emod_nonneg (x i - origin i) (ne_of_gt (hwpos i))
        have h1 := Int.emod_lt_of_pos (x i - origin i) (hwpos i)
        omega
      · funext i
        have h0 := Int.emod_nonneg (x i - origin i) (ne_of_gt (hwpos i))
        have h7 := Int.mul_ediv_add_emod (x i - origin i) (width i : ℤ)
        simp only [hval]
        rw [Int.toNat_of_nonneg h0]
        linarith
  refine ⟨width, hw, D, hbij,
    (Equiv.arrowCongr eD.symm (eB e)).trans (perm.trans (Equiv.arrowCongr eD.symm (eB e)).symm), ?_⟩
  intro g κ ρ
  obtain ⟨cell, rfl⟩ := eD.surjective ρ
  have hφ : (fun c' : (∀ j, Fin (width j)) =>
      eB e (g (fun i => (width i : ℤ) * κ i + (eD c').1 i))) =
      fun c' => dn e g
        (OMA.S_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever.site
          width origin κ c') := by
    funext c'
    rw [hsite κ c']
    rfl
  show _ = (eB e).symm (perm (fun c' : (∀ j, Fin (width j)) =>
      eB e (g (fun i => (width i : ℤ) * κ i + (eD c').1 i))) (eD.symm (eD cell)))
  rw [hφ, Equiv.symm_apply_apply, hsite κ cell]
  show (eB e).symm (G (dn e g)
    (OMA.S_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever.site
      width origin κ cell)) = _
  rw [hp]

end RevCABridge

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever.main) := by
  intro h
  obtain ⟨A, hfin, hne, F, ⟨⟨N, f, hf⟩, Ginv, -, hleft, hright⟩, hnot⟩ :=
    ReversibleCellularAutomata.exists_non_locally_reversible_3d_ca
  have hq : 0 < Fintype.card A := Fintype.card_pos
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let F' : ((Fin 3 → ℤ) → Fin (Fintype.card A)) → ((Fin 3 → ℤ) → Fin (Fintype.card A)) :=
    fun c ξ => e (F (fun x => e.symm (c x)) ξ)
  have hCA : OMA.S_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever.IsCellularAutomaton
      (d := 3) (q := Fintype.card A) F' :=
    ⟨N, fun u => e (f (fun ν => e.symm (u ν))), fun c i => by
      show e (F (fun x => e.symm (c x)) i) = _
      rw [hf]⟩
  have hbij : Function.Bijective F' := by
    constructor
    · intro c1 c2 h12
      have h3 : F (fun x => e.symm (c1 x)) = F (fun x => e.symm (c2 x)) := by
        funext ξ
        exact e.injective (congrFun h12 ξ)
      have h4 := hleft.injective h3
      funext x
      exact e.symm.injective (congrFun h4 x)
    · intro c'
      obtain ⟨c0, hc0⟩ := hright.surjective (fun x => e.symm (c' x))
      refine ⟨fun x => e (c0 x), ?_⟩
      funext ξ
      show e (F (fun x => e.symm (e (c0 x))) ξ) = c' ξ
      simp only [Equiv.symm_apply_apply]
      rw [hc0]
      simp
  obtain ⟨ops, hops, hfold⟩ := h 3 (Fintype.card A) F' le_rfl hq hCA hbij
  apply hnot
  refine ⟨fun _ => 1, fun _ => Nat.one_pos, ops.map (RevCABridge.conj e), ?_, ?_⟩
  · intro G hG
    obtain ⟨G0, hG0, rfl⟩ := List.mem_map.mp hG
    rcases hops G0 hG0 with hb | hs
    · exact Or.inl (RevCABridge.conj_block e hb)
    · exact Or.inr (RevCABridge.conj_shift e hs)
  · intro c
    rw [RevCABridge.fold_conj, hfold]
    have hdn : RevCABridge.dn e (ReversibleCellularAutomata.groupConfig (fun _ => 1) c) =
        fun ξ => e (c ξ) := by
      funext ξ
      show e (c (fun i => ((1 : ℕ) : ℤ) * ξ i + ((default : ∀ i : Fin 3, Fin ((fun _ : Fin 3 => 1) i)) i : ℤ))) = e (c ξ)
      congr 2
      funext i
      simp
    rw [hdn]
    have hF' : F' (fun ξ => e (c ξ)) = fun ξ => e (F c ξ) := by
      funext ξ
      show e (F (fun x => e.symm (e (c x))) ξ) = e (F c ξ)
      simp only [Equiv.symm_apply_apply]
    rw [hF']
    funext ζ ρ
    show F c (fun i => ((1 : ℕ) : ℤ) * ζ i + ((ρ i : Fin 1) : ℤ)) = e.symm (e (F c ζ))
    rw [Equiv.symm_apply_apply]
    congr 1
    funext i
    simp
