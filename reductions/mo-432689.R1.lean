import OMAStatements.S_mo_432689

/-! Separate the genuine game invariant, a polynomial verifier operating on
the explicit input, and the open hardness reduction. -/
namespace OMA.R_mo_432689_R1
open OMA.S_mo_432689

/-- Every winning play has n-1 moves and a quadratically bounded explicit certificate. -/
def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (r : Fin n) (w : List (Move n)),
  wins G r w → w.length = n-1 ∧ (certificate w).length ≤ 2*(n*n)

/-- A single polynomial-time machine on all bit strings parses the tree,
checks its distances and simulates the supplied legal moves. -/
def H2 : Prop := ∃ v : Bits × Bits → Bool, poly paired (fun b => [b]) v ∧
  ∀ x y, v (x,y) = true ↔ ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (r : Fin n)
    (w : List (Move n)), G.IsTree ∧ encode G r = x ∧ certificate w = y ∧ wins G r w

/-- Polynomial-time many-one hardness on arbitrary binary input languages. -/
def H3 : Prop := ∀ L : Bits → Prop, inNP L → ∃ f : Bits → Bits,
  poly id id f ∧ ∀ x, L x ↔ ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (r : Fin n),
    G.IsTree ∧ encode G r = f x ∧ ∃ w, wins G r w

lemma order_le_input {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) :
    n ≤ (encode G r).length := by
  unfold encode unary
  simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_432689.main := by
  rintro short ⟨v,machine,correct⟩ hard
  refine ⟨⟨v,2,2,machine,?_⟩,hard⟩
  intro x
  constructor
  · rintro ⟨n,G,r,tree,rfl,w,win⟩
    have order := order_le_input G r
    have bound : n ≤ (encode G r).length + 1 := by omega
    refine ⟨certificate w,(short n G r w win).2.trans ?_,(correct _ _).mpr
      ⟨n,G,r,w,tree,rfl,rfl,win⟩⟩
    rw [pow_two]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul bound bound)
  · rintro ⟨y,_,yes⟩
    obtain ⟨n,G,r,w,tree,encoding,_,win⟩ := (correct _ _).mp yes
    exact ⟨n,G,r,tree,encoding,w,win⟩

end OMA.R_mo_432689_R1
