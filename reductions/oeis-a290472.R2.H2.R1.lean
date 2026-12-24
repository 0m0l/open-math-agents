import OMAReductions.R_oeis_a290472_R2

-- Reduction oeis-a290472.R2.H2.R1 of step oeis-a290472.R2.H2.
-- Credit: @kimihiro64
-- Two rational norm symmetries supply a second positive-x representation:
-- (x,y) -> ((x+3y)/2,(x-y)/2) and (x,z) -> ((3x±7z)/4,(x∓3z)/4).
-- Taking absolute values is legitimate because the form is diagonal.

namespace OMA.R_oeis_a290472_R2_H2_R1

open OMA.S_oeis_a290472 (a)

private abbrev R (n x y z : ℕ) : Prop :=
  0 < x ∧ x^2 + 3*y^2 + 7*z^2 = 6*n+1

private def box (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (6*n+2) ×ˢ Finset.range (6*n+2) ×ˢ Finset.range (6*n+2)).filter
    fun v => R n v.1 v.2.1 v.2.2

private theorem mem_box {n x y z : ℕ} (h : R n x y z) : (x,y,z) ∈ box n := by
  have small (u : ℕ) (hu : u^2 ≤ 6*n+1) : u < 6*n+2 := by
    by_contra! h'
    have hp := Nat.pow_le_pow_left h' 2
    nlinarith
  obtain ⟨hx,he⟩ := h
  simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨small x (by omega), small y (by omega), small z (by omega)⟩, hx,he⟩

private theorem distinct {n x y z u v w : ℕ} (h : R n x y z) (h' : R n u v w)
    (hneq : u ≠ x) : a n ≠ 1 := by
  intro hc
  change (box n).card = 1 at hc
  have hxy : (x,y,z) ≠ (u,v,w) := fun e => hneq (congrArg Prod.fst e).symm
  have hsub : ({(x,y,z),(u,v,w)} : Finset (ℕ × ℕ × ℕ)) ⊆ box n := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact mem_box h
    · exact mem_box h'
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hxy, hc] at hle
  omega

private theorem cast_abs_sq (z : ℤ) : (z.natAbs : ℤ)^2 = z^2 := by
  simpa only [pow_two, Int.natCast_mul] using (Int.natAbs_mul_self (a := z))

private theorem abs_rep {n : ℕ} {X Y Z : ℤ} (hx : X ≠ 0)
    (hs : X^2+3*Y^2+7*Z^2=6*(n:ℤ)+1) :
    R n X.natAbs Y.natAbs Z.natAbs := by
  refine ⟨Nat.pos_of_ne_zero (fun h => hx (Int.natAbs_eq_zero.mp h)),?_⟩
  have he : (X.natAbs:ℤ)^2+3*(Y.natAbs:ℤ)^2+7*(Z.natAbs:ℤ)^2=6*(n:ℤ)+1 := by
    simpa only [cast_abs_sq] using hs
  exact_mod_cast he

private theorem sq_emod (x m : ℤ) : x^2%m=((x%m)^2)%m := by
  simpa only [pow_two] using Int.mul_emod x x m

private theorem sq_two (x : ℤ) : x^2%2=x%2 := by
  rw [sq_emod]
  have hh : x%2=0 ∨ x%2=1 := by omega
  rcases hh with h | h <;> simp [h]

private theorem parityXY {n x y z : ℕ} (h : R n x y z) (hz : (z:ℤ)%2=1) :
    (x:ℤ)%2=(y:ℤ)%2 := by
  have he : (x:ℤ)^2+3*(y:ℤ)^2+7*(z:ℤ)^2=6*(n:ℤ)+1 := by exact_mod_cast h.2
  have hx := sq_two (x:ℤ)
  have hy := sq_two (y:ℤ)
  have hz' := sq_two (z:ℤ)
  omega

private theorem first_symmetry {n x y z : ℕ} (h : R n x y z)
    (hp : (x:ℤ)%2=(y:ℤ)%2) (hu : a n = 1) : x=3*y := by
  by_contra hneq
  let X : ℤ := x
  let Y : ℤ := y
  let U := (X+3*Y)/2
  let V := (X-Y)/2
  have hu2 : 2*U=X+3*Y := by dsimp [U,X,Y]; omega
  have hv2 : 2*V=X-Y := by dsimp [V,X,Y]; omega
  have hx : 0<X := by dsimp [X]; exact_mod_cast h.1
  have hy : 0≤Y := by dsimp [Y]; positivity
  have hpU : 0<U := by omega
  have he : U^2+3*V^2=X^2+3*Y^2 := by
    have h4 : 4*(U^2+3*V^2)=4*(X^2+3*Y^2) := by
      calc
        _ = (2*U)^2+3*(2*V)^2 := by ring
        _ = _ := by rw [hu2,hv2]; ring
    omega
  have hI : X^2+3*Y^2+7*(z:ℤ)^2=6*(n:ℤ)+1 := by dsimp [X,Y]; exact_mod_cast h.2
  have hnew := abs_rep (n:=n) (Y:=V) (Z:=(z:ℤ)) (ne_of_gt hpU)
    (by rw [he,hI])
  have hnew' : R n U.natAbs V.natAbs z := by simpa using hnew
  have hne : U.natAbs ≠ x := by
    intro ha
    have hU := Int.natAbs_of_nonneg hpU.le
    rw [ha] at hU
    have eq : X=3*Y := by omega
    exact hneq (by dsimp [X,Y] at eq; exact_mod_cast eq)
  exact distinct h hnew' hne hu

private theorem norm7 {X Z U V : ℤ}
    (h : (4*U)^2+7*(4*V)^2=16*(X^2+7*Z^2)) :
    U^2+7*V^2=X^2+7*Z^2 := by
  nlinarith only [h]

set_option maxHeartbeats 1000000 in
/-- Any unique representation with an odd last coordinate has x=3y and y even. -/
theorem odd_shape {n x y z : ℕ} (h : R n x y z) (hz : z%2=1)
    (hu : a n=1) : x=3*y ∧ y%2=0 := by
  let X : ℤ := x
  let Y : ℤ := y
  let Z : ℤ := z
  have hzI : Z%2=1 := by dsimp [Z]; omega
  have hxy := first_symmetry h (parityXY h hzI) hu
  refine ⟨hxy,?_⟩
  by_contra heven
  have hxI : X=3*Y := by dsimp [X,Y]; exact_mod_cast hxy
  have hI : X^2+3*Y^2+7*Z^2=6*(n:ℤ)+1 := by dsimp [X,Y,Z]; exact_mod_cast h.2
  have hx3 : X%3=0 := by omega
  have hz3 : Z%3≠0 := by
    intro h0
    have h1 := sq_emod X 3
    have h2 := sq_emod Z 3
    rw [hx3] at h1
    rw [h0] at h2
    norm_num at h1 h2
    omega
  have hxo : x%2=1 := by omega
  have hxodd : X%2=1 := by dsimp [X]; omega
  have hxpos : 0<X := by dsimp [X]; exact_mod_cast h.1
  have hzpos : 0<Z := by dsimp [Z];omega
  have finish (U V : ℤ) (h0 : U≠0) (hn : U.natAbs≠x) (hnorm : U^2+7*V^2=X^2+7*Z^2) :
      False := by
    have hnew := abs_rep (n:=n) (Y:=Y) (Z:=V) h0 (by linarith only [hI,hnorm])
    have hnew' : R n U.natAbs y V.natAbs := by simpa [Y] using hnew
    exact distinct h hnew' hn hu
  by_cases hm : X%4=Z%4
  · let U := (3*X-7*Z)/4
    let V := (X+3*Z)/4
    have hu4 : 4*U=3*X-7*Z := by dsimp [U];omega
    have hv4 : 4*V=X+3*Z := by dsimp [V];omega
    have hn : U^2+7*V^2=X^2+7*Z^2 := by
      apply norm7
      rw [hu4,hv4]
      ring
    apply finish U V (by omega) ?_ hn
    intro he
    rcases Int.natAbs_eq_iff.mp he with hh | hh <;> omega
  · let U := (3*X+7*Z)/4
    let V := (X-3*Z)/4
    have hu4 : 4*U=3*X+7*Z := by dsimp [U];omega
    have hv4 : 4*V=X-3*Z := by dsimp [V];omega
    have hn : U^2+7*V^2=X^2+7*Z^2 := by
      apply norm7
      rw [hu4,hv4]
      ring
    apply finish U V (by omega) ?_ hn
    intro he
    rcases Int.natAbs_eq_iff.mp he with hh | hh <;> omega

/-- The residual case with an odd last coordinate and the forced degenerate first pair. -/
def H1 : Prop := ∀ n : ℕ, 286<n →
  (∃ y z : ℕ, y%2=0 ∧ z%2=1 ∧ R n (3*y) y z) → a n≠1

/-- The residual case where all representations have an even last coordinate. -/
def H2 : Prop := ∀ n : ℕ, 286<n →
  (∀ x y z : ℕ, R n x y z → z%2=0) → a n≠1

theorem main : H1 → H2 → OMA.R_oeis_a290472_R2.H2 := by
  intro h1 h2 n hn
  constructor
  · intro hu
    exfalso
    by_cases he : ∃ x y z : ℕ, R n x y z ∧ z%2=1
    · obtain ⟨x,y,z,hr,hz⟩ := he
      obtain ⟨hxy,hy⟩ := odd_shape hr hz hu
      subst x
      exact h1 n hn ⟨y,z,hy,hz,hr⟩ hu
    · apply h2 n hn ?_ hu
      intro x y z hr
      by_contra hz
      exact he ⟨x,y,z,hr,by omega⟩
  · intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega

end OMA.R_oeis_a290472_R2_H2_R1
