import OMAReductions.R_arxiv_2412_16150_R1

/-!
Symmetry of the quasi-isometry relation of mapping tori.

The Cayley graph is connected, so the word distance is attained by a path. It is then
symmetric and satisfies the triangle inequality. A coarse inverse of the given map is a
choice of a point whose image is `C`-close.
-/

open OMA.S_arxiv_2412_16150

namespace OMA.QISymm

variable {r : ℕ}

/-- There is a path of length `k` from `x` to `y`. -/
def PathLen (φ : MulAut (Fiber r)) (x y : TorusVertex r) (k : ℕ) : Prop :=
  ∃ v : ℕ → TorusVertex r, v 0 = x ∧ v k = y ∧
    ∀ i < k, TorusAdjacent φ (v i) (v (i+1))

theorem adj_symm {φ : MulAut (Fiber r)} {x y : TorusVertex r}
    (h : TorusAdjacent φ x y) : TorusAdjacent φ y x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, s, e, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · refine Or.inr ⟨h1.symm, s, !e, ?_⟩
    rw [h2, ← h1]
    cases e <;> simp

theorem path_refl (φ : MulAut (Fiber r)) (x : TorusVertex r) : PathLen φ x x 0 :=
  ⟨fun _ => x, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

theorem path_step {φ : MulAut (Fiber r)} {x y : TorusVertex r}
    (h : TorusAdjacent φ x y) : PathLen φ x y 1 := by
  refine ⟨fun i => if i = 0 then x else y, by simp, by simp, ?_⟩
  intro i hi
  have hi0 : i = 0 := by omega
  rw [hi0]
  simpa using h

theorem path_trans {φ : MulAut (Fiber r)} {x y z : TorusVertex r} {a b : ℕ}
    (h1 : PathLen φ x y a) (h2 : PathLen φ y z b) : PathLen φ x z (a + b) := by
  obtain ⟨v, v0, va, hv⟩ := h1
  obtain ⟨w, w0, wb, hw⟩ := h2
  refine ⟨fun i => if i ≤ a then v i else w (i - a), ?_, ?_, ?_⟩
  · simp [v0]
  · dsimp only
    by_cases h : a + b ≤ a
    · have hb : b = 0 := by omega
      rw [if_pos h, hb, Nat.add_zero, va, ← w0, ← wb, hb]
    · rw [if_neg h, Nat.add_sub_cancel_left]
      exact wb
  · intro i hi
    dsimp only
    by_cases h : i + 1 ≤ a
    · have h' : i ≤ a := by omega
      rw [if_pos h, if_pos h']
      exact hv i (by omega)
    · by_cases h' : i ≤ a
      · have hia : i = a := by omega
        have e1 : v i = w 0 := by rw [hia, va, w0]
        have e2 : i + 1 - a = 0 + 1 := by omega
        rw [if_pos h', if_neg h, e1, e2]
        exact hw 0 (by omega)
      · have e2 : i + 1 - a = (i - a) + 1 := by omega
        rw [if_neg h', if_neg h, e2]
        exact hw (i - a) (by omega)

theorem path_symm {φ : MulAut (Fiber r)} {x y : TorusVertex r} {k : ℕ}
    (h : PathLen φ x y k) : PathLen φ y x k := by
  obtain ⟨v, v0, vk, hv⟩ := h
  refine ⟨fun i => v (k - i), by simpa using vk, by simpa using v0, ?_⟩
  intro i hi
  dsimp only
  have key := adj_symm (hv (k - (i+1)) (by omega))
  have e : k - (i+1) + 1 = k - i := by omega
  rwa [e] at key

/-- Reachability in the Cayley graph. -/
def Reach (φ : MulAut (Fiber r)) (x y : TorusVertex r) : Prop := ∃ k, PathLen φ x y k

theorem reach_refl (φ : MulAut (Fiber r)) (x : TorusVertex r) : Reach φ x x :=
  ⟨0, path_refl φ x⟩

theorem reach_step {φ : MulAut (Fiber r)} {x y : TorusVertex r}
    (h : TorusAdjacent φ x y) : Reach φ x y := ⟨1, path_step h⟩

theorem reach_trans {φ : MulAut (Fiber r)} {x y z : TorusVertex r}
    (h1 : Reach φ x y) (h2 : Reach φ y z) : Reach φ x z := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨a + b, path_trans ha hb⟩

theorem reach_symm {φ : MulAut (Fiber r)} {x y : TorusVertex r}
    (h : Reach φ x y) : Reach φ y x := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, path_symm ha⟩

theorem reach_level (φ : MulAut (Fiber r)) (g : Fiber r) (k : ℤ) :
    Reach φ (g, 0) (g, k) := by
  induction k using Int.induction_on with
  | zero => exact reach_refl φ _
  | succ i ih =>
    refine reach_trans ih (reach_step (Or.inl ⟨rfl, Or.inl ?_⟩))
    rfl
  | pred i ih =>
    refine reach_trans ih (reach_step (Or.inl ⟨rfl, Or.inr ?_⟩))
    show (-(i:ℤ)) = (-(i:ℤ) - 1) + 1
    omega

theorem reach_word (φ : MulAut (Fiber r)) (w : Fiber r) :
    ∀ g : Fiber r, Reach φ (g, 0) (g * w, 0) := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    intro g
    rw [mul_one]
    exact reach_refl φ _
  | of s =>
    intro g
    refine reach_step (Or.inr ⟨rfl, s, true, ?_⟩)
    show g * FreeGroup.of s = g * (φ ^ (0:ℤ)) (if true = true then FreeGroup.of s else (FreeGroup.of s)⁻¹)
    simp
  | inv_of s _ =>
    intro g
    refine reach_step (Or.inr ⟨rfl, s, false, ?_⟩)
    show g * (FreeGroup.of s)⁻¹ = g * (φ ^ (0:ℤ)) (if false = true then FreeGroup.of s else (FreeGroup.of s)⁻¹)
    simp
  | mul x y hx hy =>
    intro g
    have h := reach_trans (hx g) (hy (g * x))
    rwa [mul_assoc] at h

theorem reach_all (φ : MulAut (Fiber r)) (x y : TorusVertex r) : Reach φ x y := by
  obtain ⟨g, k⟩ := x
  obtain ⟨g', k'⟩ := y
  have h1 : Reach φ (g, k) (g, 0) := reach_symm (reach_level φ g k)
  have h2 : Reach φ (g, 0) (g * (g⁻¹ * g'), 0) := reach_word φ (g⁻¹ * g') g
  rw [mul_inv_cancel_left] at h2
  exact reach_trans h1 (reach_trans h2 (reach_level φ g' k'))

theorem dist_path (φ : MulAut (Fiber r)) (x y : TorusVertex r) :
    PathLen φ x y (torusDist φ x y) :=
  Nat.sInf_mem (s := {k : ℕ | PathLen φ x y k}) (reach_all φ x y)

theorem dist_le {φ : MulAut (Fiber r)} {x y : TorusVertex r} {k : ℕ}
    (h : PathLen φ x y k) : torusDist φ x y ≤ k :=
  Nat.sInf_le (s := {k : ℕ | PathLen φ x y k}) h

theorem dist_triangle (φ : MulAut (Fiber r)) (x y z : TorusVertex r) :
    torusDist φ x z ≤ torusDist φ x y + torusDist φ y z :=
  dist_le (path_trans (dist_path φ x y) (dist_path φ y z))

theorem dist_comm (φ : MulAut (Fiber r)) (x y : TorusVertex r) :
    torusDist φ x y = torusDist φ y x :=
  le_antisymm (dist_le (path_symm (dist_path φ y x))) (dist_le (path_symm (dist_path φ x y)))

end OMA.QISymm

open OMA.QISymm in
theorem OMA.solution : OMA.R_arxiv_2412_16150_R1.H2 := by
  unfold OMA.R_arxiv_2412_16150_R1.H2 OMA.S_arxiv_2412_16150.MappingToriQuasiIsometric
  rintro r s - - φ ψ ⟨f, K, C, hK, hf, hsurj⟩
  choose g hg using hsurj
  refine ⟨g, K, 2 * K * C + 3 * C, hK, ?_, ?_⟩
  · intro y y'
    have a1 := (hf (g y) (g y')).1
    have a2 := (hf (g y) (g y')).2
    have b1 := hg y
    have b2 := hg y'
    have c1 := dist_comm ψ y (f (g y))
    have c2 := dist_comm ψ y' (f (g y'))
    have t1 := dist_triangle ψ (f (g y)) y (f (g y'))
    have t2 := dist_triangle ψ y y' (f (g y'))
    have t3 := dist_triangle ψ y (f (g y)) y'
    have t4 := dist_triangle ψ (f (g y)) (f (g y')) y'
    have hD : torusDist ψ (f (g y)) (f (g y')) ≤ torusDist ψ y y' + 2 * C := by omega
    have hKD := Nat.mul_le_mul_left K hD
    constructor
    · nlinarith [Nat.zero_le (K * C)]
    · nlinarith [Nat.zero_le (K * C)]
  · intro x
    refine ⟨f x, ?_⟩
    have a1 := (hf x (g (f x))).1
    have b1 := hg (f x)
    have hKD := Nat.mul_le_mul_left K b1
    nlinarith [Nat.zero_le (K * C)]
