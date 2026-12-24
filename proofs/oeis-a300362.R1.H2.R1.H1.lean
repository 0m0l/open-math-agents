import OMAReductions.R_oeis_a300362_R1_H2_R1

-- Sun's A300362, statement by @JeremyDevs. The reductions by @ddanila
-- suggest a two-square rotation. Keep x+2y and z+2w fixed and rotate
-- their orthogonal complements (2x-y, 2z-w) by a suitable quarter turn.
open OMA.S_oeis_a300362 OMA.R_oeis_a300362_R1

namespace Seven225

lemma realize (p : ℕ) (X Y : ℤ)
    (hn : X^2 + Y^2 = 20 * ((p:ℤ)^2)^2)
    (hs : Y + 2*X ≠ 0) (hm : 5 ∣ Y + 2*X) (he : 2 ∣ Y)
    (hx : 5 ∣ 18*(p:ℤ)^2 - X) : 1 < a (7*p^2) := by
  let M : ℤ := (p:ℤ)^2
  have hm0 : 0 ≤ M := sq_nonneg _
  change X^2 + Y^2 = 20 * M^2 at hn
  change 5 ∣ 18*M - X at hx
  have bx : -9*M ≤ 2*X ∧ 2*X ≤ 9*M := by
    constructor <;> nlinarith [sq_nonneg Y]
  have by' : -9*M ≤ 2*Y ∧ 2*Y ≤ 9*M := by
    constructor <;> nlinarith [sq_nonneg X]
  obtain ⟨j,hj⟩ := hx
  obtain ⟨k,hk⟩ : 5 ∣ 24*M - Y := by omega
  let x := (9*M-2*j).toNat
  let y := j.toNat
  let z := (12*M-2*k).toNat
  let w := k.toNat
  have fx : (x:ℤ) = 9*M-2*j := Int.toNat_of_nonneg (by omega)
  have fy : (y:ℤ) = j := Int.toNat_of_nonneg (by omega)
  have fz : (z:ℤ) = 12*M-2*k := Int.toNat_of_nonneg (by omega)
  have fw : (w:ℤ) = k := Int.toNat_of_nonneg (by omega)
  have ux : (x:ℤ)+2*y = 9*M := by omega
  have uz : (z:ℤ)+2*w = 12*M := by omega
  have uX : 2*(x:ℤ)-y = X := by omega
  have uY : 2*(z:ℤ)-w = Y := by omega
  have eq : x^2+y^2+z^2+w^2 = (7*p^2)^2 := by
    have e1 : 5*((x:ℤ)^2+y^2+z^2+w^2) = (9*M)^2+(12*M)^2+20*M^2 := by
      rw [← ux, ← uz, ← hn, ← uX, ← uY]
      ring
    have e2 : (x:ℤ)^2+y^2+z^2+w^2 = (7*M)^2 := by nlinarith
    unfold M at e2
    exact_mod_cast e2
  have ea : x+2*y = 9*p^2 := by unfold M at ux; exact_mod_cast ux
  have eb : z+2*w = 12*p^2 := by unfold M at uz; exact_mod_cast uz
  have hp : P (7*p^2) x y z w := by
    refine ⟨eq, ⟨3*p, by rw [ea]; ring⟩, by omega, ⟨2*p, ?_⟩, Nat.even_iff.mpr (by omega)⟩
    rw [show 2*p*(2*p) = 4*p^2 by ring]
    omega
  have base := scale 7 p 1 4 4 4
    ⟨by decide, ⟨3,rfl⟩, by decide, ⟨2,rfl⟩, by decide⟩
  rw [show p*p*7 = 7*p^2 by ring] at base
  apply (Set.one_lt_ncard (finite_reps _)).mpr
  refine ⟨(x,y,z,w),hp,(p*p*1,p*p*4,p*p*4,p*p*4),base,?_⟩
  intro same
  simp only [Prod.mk.injEq] at same
  rcases same with ⟨h1,h2,h3,h4⟩
  apply hs
  rw [← uX, ← uY,h1,h2,h3,h4]
  push_cast
  ring

lemma select (M X Y : ℤ) (h5 : 5 ∣ Y+2*X) (h : 5 ∣ X ↔ 5 ∣ M) :
    5 ∣ 18*M-X ∨ 5 ∣ 18*M+X ∨ 5 ∣ 18*M-Y ∨ 5 ∣ 18*M+Y := by
  have test : ∀ m x y : ZMod 5, y+2*x = 0 → (x = 0 ↔ m = 0) →
      18*m-x = 0 ∨ 18*m+x = 0 ∨ 18*m-y = 0 ∨ 18*m+y = 0 := by decide
  have red (x : ℤ) : (5:ℤ) ∣ x ↔ (x : ZMod 5) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).symm
  simp only [red, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat] at h5 h ⊢
  exact test _ _ _ h5 h

lemma turn (p : ℕ) (X Y : ℤ)
    (hn : X^2 + Y^2 = 20 * ((p:ℤ)^2)^2)
    (hs : Y + 2*X ≠ 0) (ht : X - 2*Y ≠ 0)
    (hm : 5 ∣ Y + 2*X) (he : 2 ∣ Y) (hf : 2 ∣ X) (hp : (p:ℤ) ∣ X) :
    1 < a (7*p^2) := by
  have h5 : Prime (5:ℤ) := by norm_num
  have equiv : 5 ∣ X ↔ 5 ∣ (p:ℤ)^2 := by
    constructor
    · intro hx
      have hy : 5 ∣ Y := by omega
      obtain ⟨x,hx'⟩ := hx
      obtain ⟨y,hy'⟩ := hy
      have hd : 5 ∣ 4 * ((p:ℤ)^2)^2 := by
        refine ⟨x^2+y^2, ?_⟩
        rw [hx',hy'] at hn
        apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
        linear_combination -hn
      exact h5.dvd_of_dvd_pow ((h5.dvd_or_dvd hd).resolve_left (by decide))
    · exact fun h => dvd_trans (h5.dvd_of_dvd_pow h) hp
  rcases select _ _ _ hm equiv with h|h|h|h
  · exact realize p X Y hn hs hm he h
  · exact realize p (-X) (-Y) (by simpa using hn) (by omega) (by omega) (by omega) (by omega)
  · exact realize p Y (-X) (by simpa [add_comm] using hn) (by omega) (by omega) (by omega) h
  · exact realize p (-Y) X (by simpa [add_comm] using hn) (by omega) (by omega) hf (by omega)

lemma nonsquare {p : ℕ} (hp : p.Prime) (x : ℕ) (h : x^2 = p) : False := by
  have h1 := hp.two_le
  have h2 : 0 < x := by
    by_contra! he
    have hzero : x = 0 := by omega
    subst x
    norm_num at h
    omega
  have h3 : p ≤ x := Nat.le_of_dvd h2 (hp.dvd_of_dvd_pow (show p ∣ x^2 by rw [h]))
  nlinarith

end Seven225

open Seven225

theorem OMA.solution : OMA.R_oeis_a300362_R1_H2_R1.H1 := by
  intro p hp hr
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hpos : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hn : (u:ℤ)^2 + (v:ℤ)^2 = (p:ℤ) := by exact_mod_cast huv
  have ha : (u:ℤ)^2 - (v:ℤ)^2 ≠ 0 := by omega
  have hu : (u:ℤ) ≠ 0 := by
    intro he
    have hu0 : u = 0 := by omega
    exact nonsquare hp v (by simpa [hu0] using huv)
  have hv : (v:ℤ) ≠ 0 := by
    intro he
    have hv0 : v = 0 := by omega
    exact nonsquare hp u (by simpa [hv0] using huv)
  let A := (u:ℤ)^2 - (v:ℤ)^2
  let B := 2*(u:ℤ)*v
  have hb : B ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hu) hv
  refine turn p ((p:ℤ)*(-2*A-4*B)) ((p:ℤ)*(4*A-2*B)) ?_ ?_ ?_ ?_ ?_ ?_ (dvd_mul_right _ _)
  · have h : A^2+B^2 = (p:ℤ)^2 := by
      rw [← hn]
      unfold A B
      ring
    linear_combination 20*(p:ℤ)^2*h
  · convert mul_ne_zero (mul_ne_zero (by decide : (-10:ℤ) ≠ 0) hpos) hb using 1
    ring
  · convert mul_ne_zero (mul_ne_zero (by decide : (-10:ℤ) ≠ 0) hpos) ha using 1
    unfold A
    ring
  · exact ⟨-2*(p:ℤ)*B, by ring⟩
  · exact ⟨(p:ℤ)*(2*A-B), by ring⟩
  · exact ⟨(p:ℤ)*(-A-2*B), by ring⟩
