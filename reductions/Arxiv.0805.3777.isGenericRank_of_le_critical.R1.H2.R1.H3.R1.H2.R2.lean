import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1

/- Friedland, Conjecture 5.1. The new last slice is at c+1=b+a−3.
For a=2d+2 with d divisible by four, the first width has integral
rank per slice. The next has only one spare equation. Two-row
interpolation proves that start uniformly. Sharp growth supplies
all later widths. Full row rank gives the exact last-slice gain. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R2

/-- Full tangent span suffices for the rank gain in the last slice. -/
private theorem increment_of_span {a b c r : ℕ}
    (spans : ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∃ z : Fin r → Fin (c+1) → ℂ, ∀ T : Fin a → Fin b → Fin (c+1) → ℂ,
      ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin (c+1) → ℂ, ∀ i j k, T i j k =
        ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))) :
    let V := Fin r × (Fin a ⊕ (Fin b ⊕ Fin (c+1)))
    let R := MvPolynomial V ℂ
    let coord : V → R := MvPolynomial.X
    let P : Matrix ((Fin a × Fin b) × Fin (c+1)) V R := fun row col =>
      col.2.elim (fun i => if i=row.1.1 then coord (col.1,.inr (.inl row.1.2))*coord (col.1,.inr (.inr row.2)) else 0)
        (Sum.elim (fun j => if j=row.1.2 then coord (col.1,.inl row.1.1)*coord (col.1,.inr (.inr row.2)) else 0)
          (fun k => if k=row.2 then coord (col.1,.inl row.1.1)*coord (col.1,.inr (.inl row.1.2)) else 0))
    let G := P.map (algebraMap R (FractionRing R))
    let old := G.submatrix (fun q : (Fin a × Fin b) × Fin c => (q.1,q.2.castSucc)) id
    G.rank = old.rank + a*b := by
  classical
  intro V R coord P G old
  have hs : Function.Surjective G.mulVec :=
    (CriticalTensor.Unrestricted.generic_surjective_iff P).mpr
      ((CriticalJacobian.restricted_tangent_iff id P (fun _ _ _ _ _ => rfl)).mp spans)
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    ((UnrestrictedSlice.surjective_iff_increment G).mp hs).2

/-- The unbounded family on the two-row parity of the interpolation problem. -/
def H1 : Prop :=
  ∀ d b : ℕ, 12≤d → d%4=0 → d*(4*d-1)≤2*b →
    let a:=2*d+2
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- Last-slice rank increment on the complementary inputs. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b < c → c+1 < (a-1)*(b-1) →
    (c+1=b+(a-3) → ∀ d : ℕ, 12≤d → d%4=0 → a=2*d+2 → 2*b<d*(4*d-1)) →
    let r' := (a*b*(c+1) ⌈/⌉ (a+b+(c+1)-2))
    let V := Fin r' × (Fin a ⊕ (Fin b ⊕ Fin (c+1)))
    let R := MvPolynomial V ℂ
    let coord : V → R := MvPolynomial.X
    let P : Matrix ((Fin a × Fin b) × Fin (c+1)) V R := fun row col =>
      col.2.elim (fun i => if i=row.1.1 then coord (col.1,.inr (.inl row.1.2))*coord (col.1,.inr (.inr row.2)) else 0)
        (Sum.elim (fun j => if j=row.1.2 then coord (col.1,.inl row.1.1)*coord (col.1,.inr (.inr row.2)) else 0)
          (fun k => if k=row.2 then coord (col.1,.inl row.1.1)*coord (col.1,.inr (.inl row.1.2)) else 0))
    let G := P.map (algebraMap R (FractionRing R))
    let old := G.submatrix (fun q : (Fin a × Fin b) × Fin c => (q.1,q.2.castSucc)) id
    G.rank = old.rank + a*b

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1.H2 := by
  intro rows rest a b c ha ab bc strict
  by_cases hit : ∃ d : ℕ, 12≤d ∧ d%4=0 ∧ a=2*d+2 ∧ c+1=b+(a-3) ∧ d*(4*d-1)≤2*b
  · obtain ⟨d,hd,parity,rfl,eq,wide⟩ := hit
    have witness := rows d b hd parity wide
    dsimp only at witness
    rw [← eq] at witness
    exact increment_of_span (c:=c) witness
  apply rest a b c ha ab bc strict
  intro eq d hd parity first
  by_contra! width
  exact hit ⟨d,hd,parity,first,eq,width⟩

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R2
