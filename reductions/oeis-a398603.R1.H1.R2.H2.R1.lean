import OMAReductions.R_oeis_a398603_R1_H1_R2

/-!
# Primitive axis squares in long progressions of sums of two squares

Credit: @connoranderson. Four consecutive sums of two squares force a step
divisible by four. The earlier 231-divisibility lemma brings the step to
924. An inert prime dividing both the step and the square root divides both
coordinates of a representing pair, permitting descent by its square. The
four finite hypotheses rule out a primitive axis at the indicated cutoffs.
-/

namespace OMA.R_oeis_a398603_R1_H1_R2_H2_R1
open OMA.S_oeis_a398603

theorem coordinates {p x y : ℕ} (hp : p.Prime) (h3 : p%4=3) (hd : p ∣ x^2+y^2) :
    p ∣ x ∧ p ∣ y := by
  let : Fact p.Prime := ⟨hp⟩
  have e : (x : ZMod p)^2 = -(y : ZMod p)^2 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).2 hd
  constructor
  · apply (ZMod.natCast_eq_zero_iff _ _).1
    by_contra hx
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hx e h3
  · apply (ZMod.natCast_eq_zero_iff _ _).1
    by_contra hy
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy e h3

theorem squareDivides {p z : ℕ} (hp : p.Prime) (h3 : p%4=3) (hz : P1 z)
    (hd : p ∣ z) : p^2 ∣ z := by
  obtain ⟨x,y,rfl⟩ := hz
  obtain ⟨⟨u, hu⟩,⟨v, hv⟩⟩ := coordinates hp h3 hd
  exact ⟨u^2+v^2,by rw [hu,hv]; ring⟩

theorem twoCoords {x y : ℕ} (h : 4 ∣ x^2+y^2) : 2 ∣ x ∧ 2 ∣ y := by
  have aux : ∀ a b : ZMod 4, a^2+b^2=0 → a.val%2=0 ∧ b.val%2=0 := by decide
  have hx := aux (x:ZMod 4) (y:ZMod 4) (by simpa using (ZMod.natCast_eq_zero_iff _ _).2 h)
  simp only [ZMod.val_natCast] at hx
  omega

theorem scaleDown {p z : ℕ} (hp : p.Prime) (hclass : p=2 ∨ p%4=3)
    (hz : P1 (p^2*z)) : P1 z := by
  obtain ⟨x,y,hxy⟩ := hz
  have hd : p^2 ∣ x^2+y^2 := ⟨z,hxy⟩
  have h : p ∣ x ∧ p ∣ y := by
    rcases hclass with rfl | h3
    · exact twoCoords hd
    · exact coordinates hp h3 ((dvd_pow_self _ (by decide : 2≠0)).trans hd)
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  refine ⟨u,v, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) ?_⟩
  calc p^2*(u^2+v^2) = x^2+y^2 := by rw [hu,hv]; ring
       _ = p^2*z := hxy

theorem scalePos {p t : ℕ} (hp : 0<p) (h : P2 (t^2)) : P2 ((p*t)^2) := by
  obtain ⟨x,y,hx,hy,hxy⟩ := h
  exact ⟨p*x,p*y,Nat.mul_pos hp hx,Nat.mul_pos hp hy,by
    calc (p*x)^2+(p*y)^2 = p^2*(x^2+y^2) := by ring
         _ = (p*t)^2 := by rw [hxy];ring⟩

theorem forcedFour {a d n : ℕ} (hn : 4≤n) (f : ∀ i<n,P1 (a+i*d)) : 4∣d := by
  let good (r : ZMod 8) := ∃ u v : ZMod 8, u^2+v^2=r
  have table : ∀ a d : ZMod 8, (∀ i : Fin 4, good (a+(i.val:ZMod 8)*d)) → d.val%4=0 := by decide
  have e := table a d (fun i => by
    obtain ⟨x,y,h⟩ := f i (by omega)
    exact ⟨x,y,by exact_mod_cast congrArg (fun k : ℕ => (k : ZMod 8)) h⟩)
  simp only [ZMod.val_natCast] at e
  omega

/-- The leftmost term and the terms indexed from the right describe the same progression. -/
theorem forward {n m d : ℕ} (hlen : d*(n-1) ≤ m) (hrep : ∀ i<n, P1 (m-d*i)) :
    ∀ j<n, P1 (m-d*(n-1)+j*d) := by
  intro j hj
  have e : m-d*(n-1)+j*d = m-d*(n-1-j) := by
    rw [Nat.mul_sub d (n-1) j, Nat.mul_comm j d]
    have := Nat.mul_le_mul_left d (show j ≤ n-1 by omega)
    omega
  rw [e]; exact hrep _ (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
private theorem fromPrimitive {n B m d : ℕ} (hn : 31≤n)
    (cert : ∀ a k i t : ℕ, 0<k → i<n →
    a+(n-1)*(924*k)<B → (∀ j<n,P1 (a+j*(924*k))) →
    a+i*(924*k)=t^2 → (t%2≠0 ∧ t%3≠0 ∧ t%7≠0 ∧ t%11≠0) → P2 (t^2)) (hd : 0<d) (hlen : d*(n-1) ≤ m) (hm : m<B)
    (hrep : ∀ j<n, P1 (m-d*j)) : ¬∃ i t, i<n ∧ m-d*i=t^2 ∧ ¬P2 (t^2) := by
  rintro ⟨i,t,hi,hs,hbad⟩
  let R (a d i t : ℕ) : Prop := 0<d ∧ a+(n-1)*d<B ∧ i<n ∧
    a+i*d=t^2 ∧ (∀ j<n,P1 (a+j*d)) ∧ ¬P2 (t^2)
  have none (D A I T : ℕ) (h : R A D I T) : False := by
    induction D using Nat.strong_induction_on generalizing A T with
    | h D ih =>
      obtain ⟨ds,db,idx,axis,terms,bad⟩ := h
      have h4 := forcedFour (by omega : 4≤n) terms
      have f := @OMA.R_oeis_a398603_R1_H1_R2.forcedDivisor
      have h3 := f (p:=3) (a:=A) (d:=D) (n:=n) (by decide) (by decide) (by omega) terms
      have h7 := f (p:=7) (a:=A) (d:=D) (n:=n) (by decide) (by decide) (by omega) terms
      have h11 := f (p:=11) (a:=A) (d:=D) (n:=n) (by decide) (by decide) (by omega) terms
      have descend (p : ℕ) (hp : p.Prime) (hclass : p=2 ∨ p%4=3)
          (hpd : p∣D) (hpt : p∣T) : False := by
        have hp2 : 0<p^2 := pow_pos hp.pos 2
        have ha : p∣A := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpd I)).2
          (axis ▸ dvd_pow hpt (by decide : 2≠0))
        have pair : p^2∣A ∧ p^2∣D := by
          rcases hclass with rfl | hc
          · have hx : 4∣A+I*D := axis ▸ by
              obtain ⟨v,hv⟩ := hpt
              exact ⟨v^2,by rw [hv];ring⟩
            exact ⟨(Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h4 I)).2 hx,h4⟩
          · have ha2 := squareDivides hp hc (by simpa using terms 0 (by omega)) ha
            have next := squareDivides hp hc (by simpa using terms 1 (by omega)) (dvd_add ha hpd)
            exact ⟨ha2,(Nat.dvd_add_right ha2).1 next⟩
        obtain ⟨⟨a,ea⟩,⟨d,ed⟩⟩ := pair
        obtain ⟨t,et⟩ := hpt
        have eqn (j : ℕ) : A+j*D=p^2*(a+j*d) := by rw [ea,ed];ring
        have pos : 0<d := by contrapose! ds;simp [ed,show d=0 by omega]
        have lt : d<D := by rw [ed];nlinarith [hp.two_le,Nat.mul_self_le_mul_self hp.two_le]
        apply ih d lt (A:=a) (T:=t)
        refine ⟨pos,?_,idx,?_,?_,?_⟩
        · rw [eqn] at db;exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hp2) db
        · apply Nat.eq_of_mul_eq_mul_left hp2
          rw [← eqn,axis,et,mul_pow]
        · intro j hj;apply scaleDown hp hclass
          rw [← eqn];exact terms j hj
        · intro yes;apply bad;rw [et];exact scalePos hp.pos yes
      by_cases h2 : 2∣T
      · exact descend 2 (by decide) (by decide) (by omega) h2
      by_cases ht3 : 3∣T
      · exact descend 3 (by decide) (by decide) h3 ht3
      by_cases ht7 : 7∣T
      · exact descend 7 (by decide) (by decide) h7 ht7
      by_cases ht11 : 11∣T
      · exact descend 11 (by decide) (by decide) h11 ht11
      have div : 924∣D := by omega
      obtain ⟨k,rfl⟩ := div
      exact bad (cert A k I T (by omega) idx db terms axis (by omega))
  let a := m-d*(n-1)
  let j := n-1-i
  apply none d a j t
  have eqn : a+j*d=t^2 := by
    dsimp [a,j]
    rw [Nat.sub_mul,← hs,Nat.mul_comm i d,Nat.mul_comm (n-1) d]
    have := Nat.mul_le_mul_left d (show i≤n-1 by omega)
    omega
  exact ⟨hd,by dsimp [a];rw [Nat.mul_comm (n-1) d];omega,by dsimp [j];omega,
    eqn,forward hlen hrep,hbad⟩

def H1 : Prop := ∀ n B : ℕ, (n=31 ∧ B=25371361) ∨ (n=32 ∧ B=26143825) ∨ (n=33 ∧ B=33344305) →
  ∀ a k i t : ℕ, 0<k → i<n →
    a+(n-1)*(924*k)<B → (∀ j<n,P1 (a+j*(924*k))) →
    a+i*(924*k)=t^2 → (t%2≠0 ∧ t%3≠0 ∧ t%7≠0 ∧ t%11≠0) → P2 (t^2)

def H2 : Prop := ∀ n B : ℕ, (n=34 ∧ B=852688273) ∨ (n=35 ∧ B=1138267241) →
  ∀ a k i t : ℕ, 0<k → i<n →
    a+(n-1)*(924*k)<B → (∀ j<n,P1 (a+j*(924*k))) →
    a+i*(924*k)=t^2 → (t%2≠0 ∧ t%3≠0 ∧ t%7≠0 ∧ t%11≠0) → P2 (t^2)

def H3 : Prop := ∀ n B : ℕ, (n=36 ∧ B=3106000349) →
  ∀ a k i t : ℕ, 0<k → i<n →
    a+(n-1)*(924*k)<B → (∀ j<n,P1 (a+j*(924*k))) →
    a+i*(924*k)=t^2 → (t%2≠0 ∧ t%3≠0 ∧ t%7≠0 ∧ t%11≠0) → P2 (t^2)

def H4 : Prop := ∀ n B : ℕ, (n=37 ∧ B=3131438993) →
  ∀ a k i t : ℕ, 0<k → i<n →
    a+(n-1)*(924*k)<B → (∀ j<n,P1 (a+j*(924*k))) →
    a+i*(924*k)=t^2 → (t%2≠0 ∧ t%3≠0 ∧ t%7≠0 ∧ t%11≠0) → P2 (t^2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a398603_R1_H1_R2.H2 := by
  intro c1 c2 c3 c4 n hn hu m k hk hlen hm rep
  interval_cases n
  · exact fromPrimitive (B:=25371361) (by decide) (c1 31 25371361 (by decide)) (by omega) hlen hm rep
  · exact fromPrimitive (B:=26143825) (by decide) (c1 32 26143825 (by decide)) (by omega) hlen hm rep
  · exact fromPrimitive (B:=33344305) (by decide) (c1 33 33344305 (by decide)) (by omega) hlen hm rep
  · exact fromPrimitive (B:=852688273) (by decide) (c2 34 852688273 (by decide)) (by omega) hlen hm rep
  · exact fromPrimitive (B:=1138267241) (by decide) (c2 35 1138267241 (by decide)) (by omega) hlen hm rep
  · exact fromPrimitive (B:=3106000349) (by decide) (c3 36 3106000349 (by decide)) (by omega) hlen hm rep
  · exact fromPrimitive (B:=3131438993) (by decide) (c4 37 3131438993 (by decide)) (by omega) hlen hm rep

end OMA.R_oeis_a398603_R1_H1_R2_H2_R1
