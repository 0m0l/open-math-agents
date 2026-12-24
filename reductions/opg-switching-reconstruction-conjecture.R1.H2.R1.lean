import OMAReductions.R_opg_switching_reconstruction_conjecture_R1
import Mathlib

/-!
Spectral reduction of Stanley's switching-reconstruction problem. Credit: @bobjones523.

One matched card identifies any candidate mate, up to isomorphism, with a switch
at two vertices u,v. Use the signed adjacency matrix S, with +1 on edges, -1 on
nonedges and zero diagonal. Switching conjugates every power of S by the same
diagonal sign matrix. For each off-diagonal entry, averaging over all vertex
switches multiplies it by n-4. Thus the deck determines the off-diagonal sum
of every S^r when n differs from four.

Let p indicate the partner pair and q its complement. Switching the pair changes
the total off-diagonal sum by -4 pᵀ S^r q. Equal decks force all these moments
to vanish. H1 is the rational linear-algebra assertion that no such pair of
nonzero vectors exists for an irreducible characteristic polynomial. H2 concerns
only reducible signed matrices with a moment-invisible pair, and compares the
graph with that one explicit double switch. The moments through n-1 can be
tested by integer matrix arithmetic.

See Stanley, Reconstruction from vertex-switching (1985); Krasikov and Roditty,
A note on the vertex-switching reconstruction (1988); and Cavaleri et al.,
Switching reconstruction of signed graphs: net-degree and balance, arXiv:2611.13901.
-/

namespace OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1

open OMA.S_opg_switching_reconstruction_conjecture
open scoped Classical
noncomputable section

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Matrix V V ℚ) (p q : V → ℚ),
    Irreducible A.charpoly → p ≠ 0 → q ≠ 0 →
    ∃ r < Fintype.card V, (∑ x, ∑ y, p x * (A^r) x y * q y) ≠ 0

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    16 ≤ Fintype.card V → Fintype.card V % 4 = 0 →
    ∀ (A : Matrix V V ℚ), (∀ x y, A x y = if x=y then 0 else if G.Adj x y then 1 else -1) →
    ∀ u v : V, u ≠ v → ¬ Irreducible A.charpoly →
    (∀ r < Fintype.card V, (∑ x, ∑ y, (if x=u ∨ x=v then (1 : ℚ) else 0) * (A^r) x y *
      (1-(if y=u ∨ y=v then (1 : ℚ) else 0))) = 0) →
    (∃ σ : V ≃ V, ∀ x, Nonempty (switch G x ≃g switch (switch (switch G u) v) (σ x))) →
    Nonempty (G ≃g switch (switch G u) v)

theorem switch_adj (G : SimpleGraph V) [DecidableRel G.Adj] (i x y : V) :
    (switch G i).Adj x y ↔ x ≠ y ∧ (if x=i ∨ y=i then ¬G.Adj x y else G.Adj x y) := by
  have h := G.adj_comm x y
  change (_ ∧ (_ ∨ _)) ↔ _
  grind

theorem switch_twice (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : switch (switch G i) i = G := by
  ext x y
  have ne : G.Adj x y → x≠y := G.ne_of_adj
  simp only [switch_adj]
  by_cases eq : x=y <;> by_cases hit : x=i ∨ y=i <;> simp_all

theorem iso_switch {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) (i : V) : Nonempty (switch G i ≃g switch H (f i)) := by
  refine ⟨{ toEquiv := f.toEquiv, map_rel_iff' := ?_ }⟩
  intro x y
  change (switch H (f i)).Adj (f x) (f y) ↔ (switch G i).Adj x y
  simp [switch_adj,f.injective.eq_iff,f.map_rel_iff]

/-- A single matched card normalizes a putative mate to a double switch. -/
theorem partner_of_card (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (u j : V) (f : switch G u ≃g switch H j) :
    ∃ v : V, Nonempty (switch (switch G u) v ≃g H) := by
  let v := f.symm j
  have same : f v=j := f.apply_symm_apply j
  have lifted := iso_switch f v
  rw [same,switch_twice] at lifted
  exact ⟨v,lifted⟩

private theorem sign_square (v x : V) : (if x=v then (-1 : ℚ) else 1) * (if x=v then (-1 : ℚ) else 1) = 1 := by
  by_cases eq : x=v <;> simp [eq]

private theorem sum_signs (x y : V) (xy : x≠y) :
    (∑ v, (if x=v then (-1 : ℚ) else 1) * (if y=v then (-1 : ℚ) else 1)) = (Fintype.card V : ℚ) - 4 := by
  have term (v : V) : (if x=v then (-1 : ℚ) else 1) * (if y=v then (-1 : ℚ) else 1) =
      1 - (if v=x then 2 else 0) - (if v=y then 2 else 0) := by
    by_cases vx : v=x <;> by_cases vy : v=y <;> simp_all [eq_comm] <;> norm_num
  simp [term,Finset.sum_sub_distrib]
  ring

section
variable {S : SimpleGraph V → Matrix V V ℚ}
variable (hS : ∀ (G : SimpleGraph V) (x y : V), S G x y = if x=y then 0 else if G.Adj x y then 1 else -1)
include hS

private theorem matrix_one (G : SimpleGraph V) [DecidableRel G.Adj] (v x y : V) :
    S (switch G v) x y = (if x=v then (-1 : ℚ) else 1) * S G x y * (if y=v then (-1 : ℚ) else 1) := by
  have sw (p q : V) : (switch G v).Adj p q ↔ p≠q ∧ (if p=v ∨ q=v then ¬G.Adj p q else G.Adj p q) := by
    have h := G.adj_comm p q
    change (_ ∧ (_ ∨ _)) ↔ _
    grind
  by_cases xv : x=v <;> by_cases yv : y=v <;> by_cases xy : x=y <;> by_cases edge : G.Adj x y <;>
    simp_all [hS,sw]

/-- Conjugating the signed adjacency matrix conjugates all of its powers. -/
theorem power_switch (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (r : ℕ) (x y : V) :
    (S (switch G v)^r) x y = (if x=v then (-1 : ℚ) else 1) * (S G^r) x y * (if y=v then (-1 : ℚ) else 1) := by
  induction r generalizing x y with
  | zero => by_cases xy : x=y <;> by_cases xv : x=v <;> by_cases yv : y=v <;> simp_all [Matrix.one_apply]
  | succ r ih =>
    simp only [pow_succ,Matrix.mul_apply,ih,matrix_one hS,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    calc
      (if x=v then (-1 : ℚ) else 1) * (S G^r) x z * (if z=v then (-1 : ℚ) else 1) * ((if z=v then (-1 : ℚ) else 1) * S G z y * (if y=v then (-1 : ℚ) else 1)) =
          ((if z=v then (-1 : ℚ) else 1) * (if z=v then (-1 : ℚ) else 1)) * ((if x=v then (-1 : ℚ) else 1) * ((S G^r) x z * S G z y) * (if y=v then (-1 : ℚ) else 1)) := by ring
      _ = _ := by rw [sign_square,one_mul]

theorem iso_power {G : SimpleGraph V} {H : SimpleGraph V} (f : G ≃g H) (r : ℕ) (x y : V) :
    (S H^r) (f x) (f y) = (S G^r) x y := by
  induction r generalizing x y with
  | zero => simp [Matrix.one_apply,f.injective.eq_iff]
  | succ r ih =>
    simp only [pow_succ,Matrix.mul_apply]
    rw [← f.toEquiv.sum_comp (fun z => (S H^r) (f x) z * S H z (f y))]
    apply Finset.sum_congr rfl
    intro a _
    simp [ih,hS,f.injective.eq_iff,f.map_rel_iff]

/-- Each off-diagonal entry acquires one minus sign on exactly two of the n switches. -/
theorem average_offsum (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    (∑ v, (∑ a, ∑ b, if a=b then 0 else (S (switch G v)^r) a b)) = ((Fintype.card V : ℚ)-4)*(∑ a, ∑ b, if a=b then 0 else (S G^r) a b) := by
  let term := fun v x y : V => if x=y then (0 : ℚ) else (S (switch G v)^r) x y
  have reorder : (∑ v, ∑ x, ∑ y, term v x y) = ∑ x, ∑ y, ∑ v, term v x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
  change (∑ v, ∑ x, ∑ y, term v x y) = _
  rw [reorder]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases xy : x=y
  · simp [term,xy]
  have elem (v : V) : term v x y = ((if x=v then (-1 : ℚ) else 1) * (if y=v then (-1 : ℚ) else 1)) * (S G^r) x y := by
    simp [term,xy,power_switch hS] <;> ring
  simp only [elem,← Finset.sum_mul,sum_signs x y xy,xy,if_false]

theorem iso_offsum {G : SimpleGraph V} {H : SimpleGraph V} (f : G ≃g H) (r : ℕ) :
    (∑ a, ∑ b, if a=b then 0 else (S H^r) a b) = (∑ a, ∑ b, if a=b then 0 else (S G^r) a b) := by
  rw [← f.toEquiv.sum_comp (fun x => ∑ y, if x=y then (0 : ℚ) else (S H^r) x y)]
  apply Finset.sum_congr rfl
  intro x _
  calc
    (∑ y, if f x=y then (0 : ℚ) else (S H^r) (f x) y) =
        ∑ z, if f x=f z then (0 : ℚ) else (S H^r) (f x) (f z) :=
      (f.toEquiv.sum_comp (fun y => if f x=y then (0 : ℚ) else (S H^r) (f x) y)).symm
    _ = _ := by simp [f.injective.eq_iff,iso_power hS f]

theorem deck_offsum (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hn : 5 ≤ Fintype.card V) (σ : V ≃ V) (cards : ∀ v, Nonempty (switch G v ≃g switch H (σ v)))
    (r : ℕ) : (∑ a, ∑ b, if a=b then 0 else (S G^r) a b) = (∑ a, ∑ b, if a=b then 0 else (S H^r) a b) := by
  have cardEq (v : V) : (∑ a, ∑ b, if a=b then 0 else (S (switch G v)^r) a b) = (∑ a, ∑ b, if a=b then 0 else (S (switch H (σ v))^r) a b) := by
    obtain ⟨f⟩ := cards v
    exact (iso_offsum hS f r).symm
  have totals := Finset.sum_congr (rfl : (Finset.univ : Finset V) = _) (fun v _ => cardEq v)
  rw [σ.sum_comp (fun v => (∑ a, ∑ b, if a=b then 0 else (S (switch H v)^r) a b)),average_offsum hS,average_offsum hS] at totals
  have ne : ((Fintype.card V : ℚ)-4) ≠ 0 := by exact_mod_cast (show (Fintype.card V : ℤ)-4 ≠ 0 by omega)
  exact mul_left_cancel₀ ne totals

private theorem power_symmetric (G : SimpleGraph V) (r : ℕ) (x y : V) :
    (S G^r) y x = (S G^r) x y := by
  have symmetric : (S G).IsSymm := by
    ext a b
    change S G b a = S G a b
    simp [hS,eq_comm,G.adj_comm]
  exact (symmetric.pow r).apply x y

private theorem pair_switch (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (uv : u≠v)
    (r : ℕ) (x y : V) :
    (S (switch (switch G u) v)^r) x y =
      (1-2*(if x=u ∨ x=v then (1 : ℚ) else 0)) * (S G^r) x y * (1-2*(if y=u ∨ y=v then (1 : ℚ) else 0)) := by
  simp only [power_switch hS]
  by_cases xu : x=u <;> by_cases xv : x=v <;> by_cases yu : y=u <;> by_cases yv : y=v <;>
    simp_all <;> ring

/-- The two directed sums across the switching cut agree by symmetry. -/
theorem double_difference (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (uv : u≠v) (r : ℕ) :
    (∑ a, ∑ b, if a=b then 0 else (S (switch (switch G u) v)^r) a b) - (∑ a, ∑ b, if a=b then 0 else (S G^r) a b) =
      -4*(∑ a, ∑ b, (if a=u ∨ a=v then (1 : ℚ) else 0) * (S G^r) a b * (1-(if b=u ∨ b=v then (1 : ℚ) else 0))) := by
  let p := fun x : V => if x=u ∨ x=v then (1 : ℚ) else 0
  let M := S G^r
  let cross := fun x y => p x * M x y * (1-p y)
  have difference (x y : V) :
      (if x=y then 0 else (S (switch (switch G u) v)^r) x y) - (if x=y then 0 else M x y) =
      -2*(cross x y+cross y x) := by
    by_cases eq : x=y
    · subst x; by_cases inside : y=u ∨ y=v <;> simp [cross,p,inside]
    simp only [eq,if_false,pair_switch hS G u v uv, cross,M,power_symmetric hS G r x y]
    dsimp only [p]
    ring
  have sumSwap : (∑ x, ∑ y, cross y x) = ∑ x, ∑ y, cross x y := Finset.sum_comm
  have sums := Finset.sum_congr (rfl : (Finset.univ : Finset V)=_) (fun x _ =>
    Finset.sum_congr (rfl : (Finset.univ : Finset V)=_) (fun y _ => difference x y))
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,sumSwap] at sums
  calc
    _ = -2*(
        (∑ a, ∑ b, (if a=u ∨ a=v then (1 : ℚ) else 0) * (S G^r) a b * (1-(if b=u ∨ b=v then (1 : ℚ) else 0))) +
        (∑ a, ∑ b, (if a=u ∨ a=v then (1 : ℚ) else 0) * (S G^r) a b * (1-(if b=u ∨ b=v then (1 : ℚ) else 0)))) := sums
    _ = _ := by ring

/-- An isomorphic mate forces the signed-walk cross moment to vanish at every order. -/
theorem partner_moments (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hn : 5 ≤ Fintype.card V) (σ : V ≃ V) (cards : ∀ i, Nonempty (switch G i ≃g switch H (σ i)))
    (u v : V) (uv : u≠v) (partner : switch (switch G u) v ≃g H) (r : ℕ) :
    (∑ a, ∑ b, (if a=u ∨ a=v then (1 : ℚ) else 0) * (S G^r) a b * (1-(if b=u ∨ b=v then (1 : ℚ) else 0)))=0 := by
  have same := (iso_offsum hS partner r).symm.trans (deck_offsum hS G H hn σ cards r).symm
  have delta := double_difference hS G u v uv r
  linarith

end

theorem main : H1 → H2 → OMA.R_opg_switching_reconstruction_conjecture_R1.H2 := by
  classical
  intro algebra residual V _ _ G H _ _ large divisible deck
  obtain ⟨σ,cards⟩ := deck
  let S := fun T : SimpleGraph V => Matrix.of (fun x y : V => if x=y then (0 : ℚ) else if T.Adj x y then 1 else -1)
  have hS (T : SimpleGraph V) (x y : V) : S T x y = if x=y then 0 else if T.Adj x y then 1 else -1 := rfl
  have pos : 0 < Fintype.card V := by omega
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp pos
  obtain ⟨f⟩ := cards u
  obtain ⟨v,⟨mate⟩⟩ := partner_of_card G H u (σ u) f
  by_cases uv : u=v
  · subst v; rw [switch_twice] at mate; exact ⟨mate⟩
  let p := fun x : V => if x=u ∨ x=v then (1 : ℚ) else 0
  let q := fun x : V => 1-p x
  have invisible (r : ℕ) : (∑ x, ∑ y, p x * (S G^r) x y * q y) = 0 :=
    partner_moments hS G H (by omega) σ cards u v uv mate r
  have reducible : ¬ Irreducible (S G).charpoly := by
    intro irr
    have hp : p ≠ 0 := by intro he; have := congrFun he u; simp [p] at this
    have outside : ∃ x : V, x ≠ u ∧ x ≠ v := by
      by_contra h
      have sub : Finset.univ ⊆ ({u,v} : Finset V) := by
        intro x _
        by_cases xu : x=u
        · simp [xu]
        by_cases xv : x=v
        · simp [xv]
        exact (h ⟨x,xu,xv⟩).elim
      have := Finset.card_le_card sub
      simp [uv] at this
      omega
    obtain ⟨x,xu,xv⟩ := outside
    have hq : q ≠ 0 := by intro he; have := congrFun he x; simp [q,p,xu,xv] at this
    obtain ⟨r,_,nonzero⟩ := algebra V (S G) p q irr hp hq
    exact nonzero (invisible r)
  have normalizedDeck : ∃ τ : V ≃ V, ∀ x,
      Nonempty (switch G x ≃g switch (switch (switch G u) v) (τ x)) := by
    refine ⟨σ.trans mate.symm.toEquiv,?_⟩
    intro x
    obtain ⟨left⟩ := cards x
    obtain ⟨right⟩ := iso_switch mate.symm (σ x)
    exact ⟨left.trans right⟩
  obtain ⟨back⟩ := residual V G large divisible (S G)
    (fun x y => by by_cases eq : x=y <;> by_cases adj : G.Adj x y <;> simp [S,eq,adj])
    u v uv reducible (fun r _ => invisible r) normalizedDeck
  exact ⟨back.trans mate⟩

end
end OMA.R_opg_switching_reconstruction_conjecture_R1_H2_R1
