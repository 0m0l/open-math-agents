import OMAStatements.S_mo_447450
import Mathlib

-- Problem: chains of centralizers in GL_n(k) (MathOverflow 447450)
-- Credit: @yhay81
-- The k-span V(Z) of a centralizer Z = C(S) consists of matrices commuting with S, so
-- Z = GL ∩ V(Z); hence Z ↦ V(Z) is strictly monotone and dim V(Z) ≤ n² drops at each step.

namespace OMA.S_mo_447450.Pf

variable {k : Type} [Field k] {n : ℕ}

/-- The `k`-span of a set of invertible matrices. -/
def V (Z : Set (GL (Fin n) k)) : Submodule k (Matrix (Fin n) (Fin n) k) :=
  Submodule.span k ((fun g : GL (Fin n) k => (g : Matrix (Fin n) (Fin n) k)) '' Z)

lemma recover (S : Set (GL (Fin n) k)) (g : GL (Fin n) k) :
    g ∈ Subgroup.centralizer S ↔ (g : Matrix (Fin n) (Fin n) k) ∈ V (Subgroup.centralizer S) := by
  constructor
  · intro hg
    exact Submodule.subset_span ⟨g, hg, rfl⟩
  · intro hg
    have key : ∀ s ∈ S, (s : Matrix (Fin n) (Fin n) k) * g = g * s := by
      intro s hs
      refine Submodule.span_induction (p := fun M _ => (s : Matrix (Fin n) (Fin n) k) * M = M * s)
        ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨h, hh, rfl⟩
        have := Subgroup.mem_centralizer_iff.mp hh s hs
        exact congrArg (fun u : GL (Fin n) k => (u : Matrix (Fin n) (Fin n) k)) this
      · simp
      · intro x y _ _ hx hy
        rw [mul_add, add_mul, hx, hy]
      · intro a x _ hx
        rw [Matrix.mul_smul, Matrix.smul_mul, hx]
    rw [Subgroup.mem_centralizer_iff]
    intro s hs
    exact Units.ext (key s hs)

end OMA.S_mo_447450.Pf

open OMA.S_mo_447450.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_447450.main := by
  intro k _ n m S hS
  let W : Fin (m + 1) → Submodule k (Matrix (Fin n) (Fin n) k) :=
    fun i => V (Subgroup.centralizer (S i) : Set (GL (Fin n) k))
  have hW : StrictAnti W := by
    intro i j hij
    have hlt := hS hij
    refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr hlt.le)))
      ?_
    intro heq
    apply hlt.ne
    ext g
    rw [recover, recover]
    change _ ∈ W j ↔ _ ∈ W i
    rw [heq]
  let f : Fin (m + 1) → ℕ := fun i => Module.finrank k (W i)
  have hf : ∀ i j : Fin (m + 1), i < j → f j < f i := fun i j hij =>
    Submodule.finrank_lt_finrank_of_lt (hW hij)
  have step : ∀ t : ℕ, (ht : t < m + 1) → f ⟨t, ht⟩ + t ≤ f 0 := by
    intro t
    induction t with
    | zero => intro ht; simp
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hf ⟨t, by omega⟩ ⟨t + 1, ht⟩ (by simp [Fin.lt_def])
      omega
  have hm := step m (by omega)
  have h0 : f 0 ≤ n ^ 2 := by
    have := Submodule.finrank_le (W 0)
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at this
    simp only [f]
    nlinarith
  omega
