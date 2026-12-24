import OMAReductions.R_oeis_a023393_R1
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Split the unit-disk packing obstruction by midpoint diameter

This reduction of the upper bounds from @n1stal's R1 isolates the radius-6 case.
A close pairing can be projected onto a slightly larger antipodal packing.
The other six radii are left in two explicit groups.
-/

namespace OMA.R_oeis_a023393_R1_H2_R2
open OMA.S_oeis_a023393

/-- No antipodal packing of 28 centers of separation 2 fits in center radius 5.013. -/
def H1 : Prop :=
  let sq : (ℝ × ℝ) → ℝ := fun p => p.1^2 + p.2^2
  let d : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) := fun p q => (p.1-q.1,p.2-q.2)
  ¬ ∃ p : Fin 14 → Bool → (ℝ × ℝ),
    (∀ i b, sq (p i b) ≤ (5013/1000 : ℝ)^2) ∧
    (∀ i j b c, i≠j ∨ b≠c → 4 ≤ sq (d (p i b) (p j c))) ∧
    (∀ i b, p i (!b) = (-(p i b).1,-(p i b).2))

/-- No radius-6 packing whose every pairing has midpoint diameter greater than 0.1439. -/
def H2 : Prop :=
  let P := EuclideanSpace ℝ (Fin 2)
  let m : P → P → P := fun x y => (1/2 : ℝ) • (x+y)
  ¬ ∃ c : Fin 28 → P,
    (∀ i, ‖c i‖+1≤6) ∧ (∀ i j, i≠j → 2≤dist (c i) (c j)) ∧
    ¬ ∃ e : (Fin 14 × Bool) ≃ Fin 28,
      ∀ i j, dist (m (c (e (i,false))) (c (e (i,true))))
        (m (c (e (j,false))) (c (e (j,true)))) ^ 2 ≤ (1439/10000 : ℝ)^2

def H3 : Prop := (¬ Packable 7 39) ∧ (¬ Packable 8 51) ∧ (¬ Packable 9 65)

def H4 : Prop := (¬ Packable 10 81) ∧ (¬ Packable 11 99) ∧ (¬ Packable 12 119)

/-- Project each close pair onto its half-difference, losing at most the square of the
pair-midpoint diameter in squared separation. A factor of 5013 / 5000 restores it. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a023393_R1.H2 := by
  intro hAnti hFar hEarly hLate
  have hSix : ¬ Packable 6 28 := by
    rintro ⟨c, inside, apart⟩
    let P := EuclideanSpace ℝ (Fin 2)
    let m : P → P → P := fun x y => (1/2 : ℝ) • (x+y)
    let close := ∃ e : (Fin 14 × Bool) ≃ Fin 28,
      ∀ i j, dist (m (c (e (i,false))) (c (e (i,true))))
        (m (c (e (j,false))) (c (e (j,true)))) ^ 2 ≤ (1439/10000 : ℝ)^2
    by_cases hc : close
    · obtain ⟨e, he⟩ := hc
      let f (u : P) : ℝ × ℝ := (u 0,u 1)
      let sq (p : ℝ × ℝ) : ℝ := p.1^2 + p.2^2
      let d (p q : ℝ × ℝ) : ℝ × ℝ := (p.1-q.1,p.2-q.2)
      let mid (p q : ℝ × ℝ) : ℝ × ℝ := ((p.1+q.1)/2,(p.2+q.2)/2)
      let dip (p q : ℝ × ℝ) : ℝ × ℝ := ((p.1-q.1)/2,(p.2-q.2)/2)
      let scale (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (t*p.1,t*p.2)
      let p (i : Fin 14) (b : Bool) := f (c (e (i,b)))
      let q (i : Fin 14) (b : Bool) := scale (5013/5000) (dip (p i b) (p i (!b)))
      have hnorm (x : P) : sq (f x) = ‖x‖^2 := by
        rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
      have hd (x y : P) : sq (d (f x) (f y)) = dist x y ^ 2 := by
        rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
        rfl
      have hmid (x y : P) : f (m x y) = mid (f x) (f y) := by
        apply Prod.ext
        · change (1/2 : ℝ) * (x 0 + y 0) = (x 0 + y 0) / 2
          ring
        · change (1/2 : ℝ) * (x 1 + y 1) = (x 1 + y 1) / 2
          ring
      have hI i b : sq (p i b) ≤ 25 := by
        change sq (f (c (e (i,b)))) ≤ 25
        rw [hnorm]
        have hh := inside (e (i,b))
        have h0 := norm_nonneg (c (e (i,b)))
        nlinarith
      have hS (i j : Fin 14) (b b' : Bool) (h : i ≠ j ∨ b ≠ b') :
          4 ≤ sq (d (p i b) (p j b')) := by
        change 4 ≤ sq (d (f (c (e (i,b)))) (f (c (e (j,b')))))
        rw [hd]
        have ne : e (i,b) ≠ e (j,b') := by
          intro h0
          have h1 := e.injective h0
          exact h.elim (fun ha => ha (congrArg Prod.fst h1))
            (fun hb => hb (congrArg Prod.snd h1))
        have hx := apart (e (i,b)) (e (j,b')) ne
        nlinarith
      have hm i j :
          sq (d (mid (p i false) (p i true)) (mid (p j false) (p j true))) ≤
            (1439/10000 : ℝ)^2 := by
        dsimp [p]
        rw [← hmid, ← hmid, hd]
        exact he i j
      have midSwap (a b : ℝ × ℝ) : mid b a = mid a b := by
        ext <;> simp [mid] <;> ring
      have pairOne (a b : ℝ × ℝ) :
          sq (dip a b)+sq (mid a b) = (sq a + sq b)/2 := by
        simp [sq,dip,mid]
        ring
      have pairTwo (a b x y : ℝ × ℝ) :
          sq (d (dip a b) (dip x y)) + sq (d (mid a b) (mid x y)) =
              (sq (d a x)+sq (d b y))/2 := by
        simp [sq,d,dip,mid]
        ring
      have sqScale (t : ℝ) (a : ℝ × ℝ) : sq (scale t a) = t^2*sq a := by
        simp [scale,sq]
        ring
      have dScale (t : ℝ) (a b : ℝ × ℝ) : d (scale t a) (scale t b) = scale t (d a b) := by
        ext <;> simp [scale,d] <;> ring
      have cross (a b : ℝ × ℝ) : d (dip a b) (dip b a) = d a b := by
        ext <;> simp [d,dip] <;> ring
      apply hAnti
      refine ⟨q,?_,?_,?_⟩
      · intro i b
        have hp := pairOne (p i b) (p i (!b))
        have hn : 0 ≤ sq (mid (p i b) (p i (!b))) := by unfold sq; positivity
        have hi : sq (dip (p i b) (p i (!b))) ≤ 25 := by
          linarith [hI i b,hI i (!b)]
        change sq (scale (5013/5000) (dip (p i b) (p i (!b)))) ≤ (5013/1000 : ℝ)^2
        rw [sqScale]
        nlinarith only [hi]
      · intro i j b b' h
        have hlow : (4-(1439/10000 : ℝ)^2) ≤
            sq (d (dip (p i b) (p i (!b))) (dip (p j b') (p j (!b')))) := by
          by_cases hij : i=j
          · subst j
            rcases h with hx | hh
            · exact (hx rfl).elim
            cases b <;> cases b'
            · exact (hh rfl).elim
            · change (4-(1439/10000 : ℝ)^2) ≤
                sq (d (dip (p i false) (p i true)) (dip (p i true) (p i false)))
              rw [cross]
              linarith [hS i i false true (Or.inr (by decide))]
            · change (4-(1439/10000 : ℝ)^2) ≤
                sq (d (dip (p i true) (p i false)) (dip (p i false) (p i true)))
              rw [cross]
              linarith [hS i i true false (Or.inr (by decide))]
            · exact (hh rfl).elim
          · have hm' : sq (d (mid (p i b) (p i (!b))) (mid (p j b') (p j (!b')))) ≤
                (1439/10000 : ℝ)^2 := by
              cases b <;> cases b' <;>
                simp only [Bool.not_false, Bool.not_true,midSwap (p i false) (p i true),
                  midSwap (p j false) (p j true)] <;> exact hm i j
            have hpair := pairTwo (p i b) (p i (!b)) (p j b') (p j (!b'))
            linarith [hS i j b b' (Or.inl hij),hS i j (!b) (!b') (Or.inl hij)]
        change 4 ≤ sq (d (scale (5013/5000) (dip (p i b) (p i (!b))))
          (scale (5013/5000) (dip (p j b') (p j (!b')))))
        rw [dScale,sqScale]
        nlinarith only [hlow]
      · intro i b
        cases b <;> ext <;> simp [q,scale,dip] <;> ring
    · exact hFar ⟨c,inside,apart,hc⟩
  intro r k h
  simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at h
  rcases h with h | h | h | h | h | h | h
  · rcases h with ⟨rfl,rfl⟩
    exact hSix
  · rcases h with ⟨rfl,rfl⟩
    exact hEarly.1
  · rcases h with ⟨rfl,rfl⟩
    exact hEarly.2.1
  · rcases h with ⟨rfl,rfl⟩
    exact hEarly.2.2
  · rcases h with ⟨rfl,rfl⟩
    exact hLate.1
  · rcases h with ⟨rfl,rfl⟩
    exact hLate.2.1
  · rcases h with ⟨rfl,rfl⟩
    exact hLate.2.2

end OMA.R_oeis_a023393_R1_H2_R2
