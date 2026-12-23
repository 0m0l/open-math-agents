import OMAStatements.S_mo_271115

-- Credit: @vavo
/-!
The column shifts control the row sizes by a collection of inequalities.
Only these sizes enter the packing lemma. It translates arbitrary row subsets
of the given sizes to disjoint sets. The diameter estimate is independent.
-/

namespace OMA.R_mo_271115_R2
open OMA.S_mo_271115 Finset

/-- Choose the vertical shifts to meet the row load bounds. -/
def H1 : Prop :=
  ∀ n : ℕ, 34 < n → n ≠ 37 → ∀ [NeZero n], ∀ S : Finset (Cell n), S.card = n →
    ∃ v : Shifts n,
    let A := S.image fun p => (p.2, p.1 + v p.2)
    let f := fun x : Fin n => (univ.filter fun j : Fin n => (j,x) ∈ A).card
    (∑ x, f x) = n ∧
    let B := ∑ x, if 3 ≤ f x then f x else 0
    let p : ℕ := ∑ x, if f x = 2 then 1 else 0
    let U : ℕ := ∑ x, if f x = 5 ∨ f x = 8 ∨ f x = 9 then 1 else 0
    let T : ℕ := ∑ x, if 4 ≤ f x ∧ f x ≤ 9 then 1 else 0
    let w := ∑ x, if f x ≤ 1 then 0 else
      4*f x-2+(if 6 ≤ f x then 1 else 0)+(if 10 ≤ f x then 1 else 0)
    3*(B+2*p) < 2*n ∧ 2*(B+p) < n ∧ 250*w < 500*n+17*p ∧
    50*B+56*p+100*w+50*U < 225*n ∧ 10*B+11*p+10*w+10*T < 25*n ∧
    2*B+2*p+3*w+T+2*U < 7*n ∧
    (∑ x, if f x ≤ 2 then 0 else if f x < 6 then 21*(f x-1) else 18*f x) < 6*n ∧
    ∀ k ≥ 4, (∑ x, if k ≤ f x then k*f x-(if f x=k then 2 else 0) else 0) < n

/-- Pack the rows by translations in the cyclic group. -/
def H2 : Prop :=
  ∀ n : ℕ, 34 < n → n ≠ 37 → ∀ [NeZero n], ∀ R : Fin n → Finset (Fin n),
    let f := fun x => (R x).card
    (∑ x, f x) = n →
    (let B := ∑ x, if 3 ≤ f x then f x else 0
    let p : ℕ := ∑ x, if f x = 2 then 1 else 0
    let U : ℕ := ∑ x, if f x = 5 ∨ f x = 8 ∨ f x = 9 then 1 else 0
    let T : ℕ := ∑ x, if 4 ≤ f x ∧ f x ≤ 9 then 1 else 0
    let w := ∑ x, if f x ≤ 1 then 0 else
      4*f x-2+(if 6 ≤ f x then 1 else 0)+(if 10 ≤ f x then 1 else 0)
    3*(B+2*p) < 2*n ∧ 2*(B+p) < n ∧ 250*w < 500*n+17*p ∧
    50*B+56*p+100*w+50*U < 225*n ∧ 10*B+11*p+10*w+10*T < 25*n ∧
    2*B+2*p+3*w+T+2*U < 7*n ∧
    (∑ x, if f x ≤ 2 then 0 else if f x < 6 then 21*(f x-1) else 18*f x) < 6*n ∧
    ∀ k ≥ 4, (∑ x, if k ≤ f x then k*f x-(if f x=k then 2 else 0) else 0) < n) →
    ∃ w : Shifts n, ∀ i ∈ (univ : Finset (Fin n)), ∀ j ∈ (univ : Finset (Fin n)),
      i ≠ j → Disjoint ((R i).image fun x => x-w i) ((R j).image fun x => x-w j)

/-- Route the balanced colourings. -/
def H3 : Prop :=
  ∀ n : ℕ, 34 < n → n ≠ 37 →
    diameterAtMost n (if n % 2 = 0 then 6*n-3 else 6*n+3)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_271115.main := by
  intro vertical pack diameter n hn ne
  letI : NeZero n := ⟨by omega⟩
  refine ⟨?_,diameter n hn ne⟩
  intro S sz
  obtain ⟨v,total,bounds⟩ := vertical n hn ne S sz
  let r (p : Cell n) := p.1 + v p.2
  let A := S.image fun p => (p.2, r p)
  let R (i : Fin n) := univ.filter fun j : Fin n => (j,i) ∈ A
  obtain ⟨w,ok⟩ := pack n hn ne R total bounds
  let f (p : Cell n) := p.2 - w (r p)
  have pos (x : Cell n) (hx : x ∈ S) :
      f x ∈ (R (r x)).image (fun j => j-w (r x)) :=
    mem_image.mpr ⟨x.2,mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨x,hx,rfl⟩⟩,rfl⟩
  have inj : Set.InjOn f (↑S) := by
    intro x hx y hy e
    by_cases eq : r x = r y
    · unfold f at e
      rw [eq] at e
      have h := sub_left_inj.mp e
      unfold r at eq
      rw [h] at eq
      exact Prod.ext (add_right_cancel eq) h
    exact (disjoint_left.mp (ok _ (mem_univ _) _ (mem_univ _) eq) (pos x hx)
      (e.symm ▸ pos y hy)).elim
  have full : S.image f = univ := eq_univ_of_card (S.image f) (by
    rw [card_image_iff.mpr inj,sz,Fintype.card_fin])
  refine ⟨v,fun i => -w i,?_⟩
  intro j
  change ∃! p, p ∈ S ∧ p.2 + -w (r p) = j
  simp only [← sub_eq_add_neg]
  obtain ⟨p,hp,e⟩ := mem_image.mp (show j ∈ S.image f from full.symm ▸ mem_univ j)
  exact ⟨p, ⟨hp,e⟩,fun q hq => inj hq.1 hp (hq.2.trans e.symm)⟩

end OMA.R_mo_271115_R2
