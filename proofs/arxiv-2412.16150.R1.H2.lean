import OMAReductions.R_arxiv_2412_16150_R1

open OMA.S_arxiv_2412_16150

namespace TorusPaths

variable {r : ℕ} {φ : MulAut (Fiber r)} {x y z : TorusVertex r} {m n : ℕ}

def Path (φ : MulAut (Fiber r)) (x y : TorusVertex r) (n : ℕ) : Prop :=
  ∃ v : ℕ → TorusVertex r, v 0 = x ∧ v n = y ∧
    ∀ i < n, TorusAdjacent φ (v i) (v (i+1))

theorem join (a : Path φ x y m) (b : Path φ y z n) : Path φ x z (m+n) := by
  obtain ⟨v,hv,he,hstep⟩ := a
  obtain ⟨w,hw,hf,hstep'⟩ := b
  let u := fun i : ℕ => if i < m then v i else w (i-m)
  have l (i : ℕ) (hi : i ≤ m) : u i = v i := by
    rcases hi.eq_or_lt with rfl | h
    · simp [u,hw,he]
    · simp [u,h]
  have p (i : ℕ) (hi : m ≤ i) : u i = w (i-m) := by simp [u,not_lt.mpr hi]
  refine ⟨u, (l 0 (by omega)).trans hv, ?_, ?_⟩
  · rw [p _ (by omega), Nat.add_sub_cancel_left, hf]
  · intro i hi
    by_cases h : i < m
    · rw [l _ h.le, l _ h]
      exact hstep i h
    · rw [p _ (by omega), p _ (by omega), show i+1-m = i-m+1 by omega]
      exact hstep' _ (by omega)

theorem edge_symm (h : TorusAdjacent φ x y) : TorusAdjacent φ y x := by
  rcases h with ⟨e, h⟩ | ⟨e,s,b,h⟩
  · exact Or.inl ⟨e.symm,h.symm⟩
  · refine Or.inr ⟨e.symm,s,!b,?_⟩
    cases b <;> simp [h, ← e]

theorem rev (a : Path φ x y m) : Path φ y x m := by
  obtain ⟨v,hv,he,hstep⟩ := a
  refine ⟨fun i => v (m-i), by simpa using he, by simpa using hv, ?_⟩
  intro i hi
  have h := edge_symm (hstep (m-(i+1)) (by omega))
  rwa [show m-(i+1)+1 = m-i by omega] at h

def Reach (φ : MulAut (Fiber r)) (x y : TorusVertex r) : Prop := ∃ m, Path φ x y m

theorem stay : Reach φ x x :=
  ⟨0, fun _ => x, rfl, rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem edge (h : TorusAdjacent φ x y) : Reach φ x y := by
  refine ⟨1, fun i => if i = 0 then x else y, rfl, rfl, ?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  exact h

theorem chain (a : Reach φ x y) (b : Reach φ y z) : Reach φ x z := by
  obtain ⟨_,a⟩ := a
  obtain ⟨_,b⟩ := b
  exact ⟨_,join a b⟩

theorem vertical (φ : MulAut (Fiber r)) (a : Fiber r) (k : ℤ) :
    Reach φ (a,0) (a,k) := by
  refine Int.induction_on k stay ?_ ?_
  · intro j h
    exact chain h (edge (Or.inl ⟨rfl, Or.inl (by simp)⟩))
  · intro j h
    exact chain h (edge (Or.inl ⟨rfl, Or.inr (by simp)⟩))

theorem horizontal (φ : MulAut (Fiber r)) (w : Fiber r) :
    ∀ a, Reach φ (a,0) (a*w,0) := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · intro a
    simpa using (stay (φ := φ) (x := (a,0)))
  · intro s a
    exact edge (Or.inr ⟨rfl,s,true,by simp⟩)
  · intro s _ a
    exact edge (Or.inr ⟨rfl,s,false,by simp⟩)
  · intro u v h k a
    simpa [mul_assoc] using chain (h a) (k (a*u))

theorem connected (φ : MulAut (Fiber r)) (x y : TorusVertex r) : Reach φ x y := by
  obtain ⟨a,i⟩ := x
  obtain ⟨b,j⟩ := y
  obtain ⟨m,h⟩ := vertical φ a i
  have h0 : Reach φ (a,0) (b,0) := by simpa using horizontal φ (a⁻¹*b) a
  exact chain ⟨m,rev h⟩ (chain h0 (vertical φ b j))

theorem shortest (φ : MulAut (Fiber r)) (x y : TorusVertex r) :
    Path φ x y (torusDist φ x y) :=
  Nat.sInf_mem (s := {k | Path φ x y k}) (connected φ x y)

theorem back (φ : MulAut (Fiber r)) (x y : TorusVertex r) :
    torusDist φ x y ≤ torusDist φ y x :=
  Nat.sInf_le (s := {k | Path φ x y k}) (rev (shortest φ y x))

theorem triangle (φ : MulAut (Fiber r)) (x y z : TorusVertex r) :
    torusDist φ x z ≤ torusDist φ x y + torusDist φ y z :=
  Nat.sInf_le (s := {k | Path φ x z k}) (join (shortest φ x y) (shortest φ y z))

end TorusPaths

open TorusPaths in
theorem OMA.solution : OMA.R_arxiv_2412_16150_R1.H2 := by
  rintro r s _ _ φ ψ ⟨f,K,C,hK,hf,hs⟩
  choose g hg using hs
  refine ⟨g,K, K*(C+C) + C+C+C,hK,?_,?_⟩
  · intro x y
    constructor
    · have h := triangle ψ x (f (g x)) y
      have h' := triangle ψ (f (g x)) (f (g y)) y
      have hy := (back ψ (f (g y)) y).trans (hg y)
      have hxy := (hf (g x) (g y)).2
      have hx := hg x
      omega
    · have h : torusDist ψ (f (g x)) (f (g y)) ≤ torusDist ψ x y + (C+C) := by
        have a := triangle ψ (f (g x)) x (f (g y))
        have b := triangle ψ x y (f (g y))
        have c := (back ψ (f (g x)) x).trans (hg x)
        have d := hg y
        omega
      have e := Nat.mul_le_mul_left K h
      rw [Nat.mul_add] at e
      have d := (hf (g x) (g y)).1
      omega
  · intro x
    refine ⟨f x, ?_⟩
    have a := (hf x (g (f x))).1
    have b := Nat.mul_le_mul_left K (hg (f x))
    rw [Nat.mul_add]
    omega
