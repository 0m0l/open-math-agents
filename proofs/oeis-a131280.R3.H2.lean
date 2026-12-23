import OMAReductions.R_oeis_a131280_R3

-- Step oeis-a131280.R3.H2
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Adapted from the author's Lean extension of the Pollock octahedral project
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture
-- The ThreeSquares sections are adapted (combined modules, imports and local
-- options) from the Apache-2.0 work of Juan Pablo Traverso Gianini,
-- commit 783ec66b0db2ff2acf75cc2cd22a9e69737411b5. Notices retained below.
-- Jones and Pall, Acta Mathematica 70 (1939), Table I, p. 190, lists the
-- forms. This is a formalization of known regularity, with a proof of the
-- local-to-global implication. The natural-number lemmas are reused from
-- https://github.com/lefttosolve2/open-math-agents/pull/334339
-- Source at https://github.com/yxchen-leo/pollock-octahedral-conjecture/tree/547abc5ca5e576d2bcf391119d2b92681093ee95/left-to-solve
-- PollockNinety below transfers the requested integer formulation, with
-- arbitrary positive integer moduli, to the 95-entry natural-number table.

-- PrecisionLift.lean
namespace Octahedral

/- One linear correction when the derivative is a unit. -/
theorem adjust {p D u m a : ℕ} (hp : Nat.Prime p) (ha : ¬ p ∣ a) (h : u ≡ m [MOD D]) :
    ∃ t : ℕ, u + D * (a * t) ≡ m [MOD D*p] := by
  let : Fact p.Prime := ⟨hp⟩
  let v : ZMod p := (↑(m / D) - ↑(u / D) : ZMod p) / a
  have hna : (a : ZMod p) ≠ 0 := by
    simpa only [Ne, ZMod.natCast_eq_zero_iff] using ha
  have hd : u / D + a * v.val ≡ m / D [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    dsimp [v]
    rw [mul_div_cancel₀ _ hna, add_sub_cancel]
  refine ⟨v.val,?_⟩
  have hh := (hd.mul_left' D).add_left (u % D)
  rw [mul_add, ← add_assoc, Nat.mod_add_div] at hh
  rwa [show u % D = m % D from h, Nat.mod_add_div] at hh

def eps (p : ℕ) := if p = 2 then 3 else 1

/- Lift a single square term. At two the change to the variable uses
one fewer power of the prime than the change to its square. -/
theorem step_square {p k z m a x : ℕ} (hp : Nat.Prime p) (hk : eps p ≤ k)
    (ha : ¬ p ∣ a) (hx : ¬ p ∣ x) (h : z+a*x^2 ≡ m [MOD p^k]) :
    ∃ y : ℕ, (¬ p ∣ y) ∧ z+a*y^2 ≡ m [MOD p^(k+1)] := by
  have choice : ∃ r b : ℕ, p ∣ r ∧ p^(k+1) ∣ r^2 ∧ 2*r = p^k*b ∧ ¬ p ∣ b := by
    by_cases h2 : p = 2
    · subst p
      have h3 : 3 ≤ k := hk
      refine ⟨2^(k-1),1,dvd_pow_self _ (by omega),?_,?_,by decide⟩
      · rw [← pow_mul]
        exact pow_dvd_pow _ (by omega)
      · rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
    · have h1 : 1 ≤ k := by simpa [eps,h2] using hk
      refine ⟨p^k,2,dvd_pow_self _ (by omega),?_,mul_comm ..,?_⟩
      · rw [← pow_mul]
        exact pow_dvd_pow _ (by omega)
      · intro he
        exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he)
  obtain ⟨r,b,hr,hr2,hb,hu⟩ := choice
  have hax : ¬p ∣ b*(a*x) := by
    rw [hp.dvd_mul, hp.dvd_mul]
    exact fun he => he.elim hu (fun hh => hh.elim ha hx)
  obtain ⟨t,ht⟩ := adjust hp hax h
  refine ⟨x+r*t,?_,?_⟩
  · intro h'
    exact hx ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hr t)).mpr h')
  · rw [pow_succ] at hr2 ⊢
    rw [show z+a*(x+r*t)^2 = z+a*x^2+(2*r)*(a*x*t)+r^2*(a*t^2) by ring, hb,
        show p^k*b*(a*x*t) = p^k*(b*(a*x)*t) by ring]
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left hr2 _)).trans ht

/- A square root modulo the small initial power lifts to any precision
when the starting root and multiplier are both units. -/
theorem square_lift {p z m a : ℕ} (hp : Nat.Prime p) (ha : ¬ p ∣ a)
    (h : z+a ≡ m [MOD p^eps p]) (n : ℕ) :
    ∃ y : ℕ, z+a*y^2 ≡ m [MOD p^n] := by
  have aux (k : ℕ) : ∃ x : ℕ, (¬p ∣ x) ∧ z+a*x^2 ≡ m [MOD p^(eps p + k)] := by
    induction k with
    | zero =>
      refine ⟨1,hp.not_dvd_one,?_⟩
      simpa only [one_pow, mul_one, Nat.add_zero] using h
    | succ k ih =>
      obtain ⟨x,hx,he⟩ := ih
      exact step_square hp (Nat.le_add_right _ _) ha hx he
  obtain ⟨x,_,hx⟩ := aux n
  exact ⟨x,hx.of_dvd (pow_dvd_pow p (Nat.le_add_left n _))⟩

/- A ternary diagonal congruence. -/
def HasMod (A B C m d : ℕ) : Prop :=
  ∃ x y z : ℕ, A*x^2+B*y^2+C*z^2 ≡ m [MOD d]

theorem scale_mod {A B C m d : ℕ} (h : HasMod A B C m d) (t : ℕ) :
    HasMod A B C (m*t^2) d := by
  obtain ⟨x,y,z,e⟩ := h
  refine ⟨x*t,y*t,z*t,?_⟩
  convert e.mul_right (t^2) using 1
  ring

/- A solution at precision k + eps p suffices for a target of order k.
Scale all coordinates by one unit, after factoring p^k from the value. -/
theorem unit_lift {A B C p m k : ℕ} (hp : Nat.Prime p)
    (hm : ¬p ∣ m) (h : HasMod A B C (p^k*m) (p^(k+eps p))) (n : ℕ) :
    HasMod A B C (p^k*m) (p^n) := by
  obtain ⟨x,y,z,he⟩ := h
  rw [pow_add] at he
  have hd := (he.dvd_iff (dvd_mul_right (p^k) (p^eps p))).mpr (dvd_mul_right _ _)
  obtain ⟨a,ha⟩ := hd
  rw [ha] at he
  have h1 := Nat.ModEq.mul_left_cancel' (pow_ne_zero k hp.ne_zero) he
  have pos : 0 < eps p := by unfold eps; split <;> decide
  have hu : ¬p ∣ a := fun e => hm ((h1.dvd_iff (dvd_pow_self p (by omega))).mp e)
  obtain ⟨u,eu⟩ := square_lift (z:=0) hp hu (by simpa using h1) n
  rw [zero_add] at eu
  refine ⟨x*u,y*u,z*u,?_⟩
  rw [show A*(x*u)^2+B*(y*u)^2+C*(z*u)^2 =
      (A*x^2+B*y^2+C*z^2)*u^2 by ring, ha, mul_assoc]
  exact eu.mul_left _

/- Consecutive valuations in the large-order case are brought back to
the tested range by removing squares. -/
theorem all_precision {A B C p t m : ℕ} (hp : Nat.Prime p)
    (check : ∀ r : ℕ, r < p^(t+1+eps p) → r%p^t = m%p^t →
      HasMod A B C r (p^(t+1+eps p))) (n : ℕ) :
    HasMod A B C m (p^n) := by
  by_cases hz : m = 0
  · exact ⟨0,0,0,by simp [hz,Nat.ModEq]⟩
  obtain ⟨k,u,hu,hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hz p hp.ne_one
  let e := (k-t)/2
  let l := k-2*e
  have lower : k ≤ t ∨ t ≤ l := by unfold l e; omega
  have upper : l ≤ t+1 := by unfold l e; omega
  have eq : m = p^l*u*(p^e)^2 := by
    rw [hm, ← pow_mul, mul_right_comm, ← pow_add, mul_comm e 2,
      show l+2*e = k by unfold l e; omega]
  have hclass : (p^l*u)%p^t = m%p^t := by
    rcases lower with h | h
    · have le : l = k := by unfold l e; omega
      rw [le,hm]
    · have hd : p^t ∣ p^l*u := dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
      rw [eq, Nat.mod_eq_zero_of_dvd hd,
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _)]
  let d := p^(t+1+eps p)
  have hl : p^t ∣ d := pow_dvd_pow _ (by omega)
  have hfull : HasMod A B C (p^l*u) d := by
    obtain ⟨x,y,z,hx⟩ := check ((p^l*u)%d) (Nat.mod_lt _ (pow_pos hp.pos _))
      ((Nat.mod_mod_of_dvd _ hl).trans hclass)
    exact ⟨x,y,z,hx.trans (Nat.mod_modEq _ _)⟩
  have hlow : HasMod A B C (p^l*u) (p^(l+eps p)) := by
    obtain ⟨x,y,z,hx⟩ := hfull
    exact ⟨x,y,z,hx.of_dvd (pow_dvd_pow _ (by omega))⟩
  rw [eq]
  exact scale_mod (unit_lift hp hu hlow n) (p^e)

end Octahedral

-- OctahedralLarge.lean
namespace Octahedral

/- The regularity input. These triples are from Table I of Jones and Pall,
Acta Math. 70 (1939), 190. The local tests require *every* residue in
the indicated class. For a nonzero target of p-adic order k, precision
k+3 at 2 and k+1 at odd primes allows a square-unit lift. Two successive
orders suffice in the tail, by scaling all three variables by p. -/
def H2 : Prop :=
  ∀ A B C h m : ℕ,
    (A,B,C) ∈ [
      (1,1,1),(1,1,2),(1,1,3),(1,1,4),(1,1,5),(1,1,6),(1,1,8),
      (1,1,9),(1,1,12),(1,1,16),(1,1,24),(1,2,2),(1,2,3),(1,2,4),
      (1,2,5),(1,2,6),(1,2,8),(1,2,10),(1,2,16),(1,2,32),(1,3,3),
      (1,3,4),(1,3,6),(1,3,9),(1,3,10),(1,3,12),(1,3,18),(1,3,30),
      (1,3,36),(1,4,4),(1,4,6),(1,4,8),(1,4,12),(1,4,16),(1,4,24),
      (1,4,36),(1,5,5),(1,5,8),(1,5,10),(1,5,25),(1,5,40),(1,6,6),
      (1,6,9),(1,6,16),(1,6,18),(1,6,24),(1,8,8),(1,8,16),(1,8,24),
      (1,8,32),(1,8,40),(1,8,64),(1,9,9),(1,9,12),(1,9,24),(1,10,30),
      (1,12,12),(1,16,16),(1,16,24),(1,16,48),(1,24,24),(1,24,72),(1,40,120),
      (1,48,144),(2,2,3),(2,3,3),(2,3,6),(2,3,8),(2,3,9),(2,3,12),
      (2,3,18),(2,3,48),(2,5,6),(2,5,10),(2,5,15),(2,6,9),(2,6,15),
      (3,3,4),(3,3,8),(3,4,4),(3,4,12),(3,4,36),(3,8,8),(3,8,12),
      (3,8,24),(3,8,48),(3,8,72),(3,10,30),(3,16,48),(3,40,120),(5,6,15),
      (5,8,24),(5,8,40),(8,9,24),(8,15,24)] →
    h ∣ 62208 →
    (∀ t : ℕ, t < 4096 → t%256 = m%256 →
        ∃ X Y Z : ℕ, X < 4096 ∧ Y < 4096 ∧ Z < 4096 ∧
          (h*(A*X^2+B*Y^2+C*Z^2))%4096 = t) →
    (∀ t : ℕ, t < 2187 → t%243 = m%243 →
        ∃ X Y Z : ℕ, X < 2187 ∧ Y < 2187 ∧ Z < 2187 ∧
          (h*(A*X^2+B*Y^2+C*Z^2))%2187 = t) →
    (∀ t : ℕ, t < 125 → t%5 = m%5 →
        ∃ X Y Z : ℕ, X < 125 ∧ Y < 125 ∧ Z < 125 ∧
          (h*(A*X^2+B*Y^2+C*Z^2))%125 = t) →
    ∃ X Y Z : ℕ, m = h*(A*X^2+B*Y^2+C*Z^2)

end Octahedral

-- RegularTransfer.lean
namespace Octahedral

open Polynomial in
/- At an odd prime where all the coefficients are units, use two
quadratics over the residue field and the third variable to lift. -/
theorem good_prime {A B C p : ℕ} (hp : Nat.Prime p) (h2 : p ≠ 2)
    (ha : ¬p ∣ A) (hb : ¬p ∣ B) (hc : ¬p ∣ C) (m n : ℕ) :
    HasMod A B C m (p^n) := by
  let : Fact p.Prime := ⟨hp⟩
  have aa : (A : ZMod p) ≠ 0 := by simpa only [Ne, ZMod.natCast_eq_zero_iff] using ha
  have bb : (B : ZMod p) ≠ 0 := by simpa only [Ne, ZMod.natCast_eq_zero_iff] using hb
  let f := Polynomial.C (A : ZMod p) * X^2
  let g := Polynomial.C (B : ZMod p) * X^2 - Polynomial.C ((m:ZMod p)-C)
  have hf : f.degree = 2 := degree_C_mul_X_pow 2 aa
  have hg : g.degree = 2 := by
    unfold g
    rw [degree_sub_C, degree_C_mul_X_pow 2 bb]
    · rfl
    rw [degree_C_mul_X_pow 2 bb]
    decide
  have hodd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    exact hp.eq_two_or_odd.resolve_left h2
  obtain ⟨x,y,he⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  have hval : A*x.val^2+B*y.val^2+C ≡ m [MOD p^eps p] := by
    rw [show eps p = 1 by simp [eps,h2],pow_one]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val]
    simp only [f,g,eval_sub,eval_C,eval_mul,eval_pow,eval_X] at he
    rw [← add_sub_assoc, sub_eq_zero] at he
    exact (eq_sub_iff_add_eq.mp he)
  obtain ⟨z,hz⟩ := square_lift hp hc hval n
  exact ⟨x.val,y.val,z,hz⟩

theorem crt_form {A B C m r s : ℕ} (hp : Nat.Coprime r s)
    (hr : HasMod A B C m r) (hs : HasMod A B C m s) : HasMod A B C m (r*s) := by
  obtain ⟨a,b,c,he⟩ := hr
  obtain ⟨d,e,f,hf⟩ := hs
  obtain ⟨x,hx,hx'⟩ := Nat.chineseRemainder hp a d
  obtain ⟨y,hy,hy'⟩ := Nat.chineseRemainder hp b e
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder hp c f
  refine ⟨x,y,z,(Nat.modEq_and_modEq_iff_modEq_mul hp).mp ?_⟩
  constructor
  · exact ((((hx.pow 2).mul_left A).add ((hy.pow 2).mul_left B)).add
      ((hz.pow 2).mul_left C)).trans he
  · exact ((((hx'.pow 2).mul_left A).add ((hy'.pow 2).mul_left B)).add
      ((hz'.pow 2).mul_left C)).trans hf

theorem all_moduli {A B C m : ℕ} (h : ∀ p : ℕ, Nat.Prime p → ∀ k, HasMod A B C m (p^k)) :
    ∀ d : ℕ, 0 < d → HasMod A B C m d := by
  refine Nat.recOnPrimeCoprime (motive := fun d => 0 < d → HasMod A B C m d)
    (by intro he; omega) (fun p k hp _ => h p hp k) ?_
  intro a b ha hb co xa xb _
  exact crt_form co (xa (by omega)) (xb (by omega))

/- Regularity in its elementary congruence formulation. -/
def DiagonalRegular (A B C : ℕ) : Prop :=
  ∀ t : ℕ, (∀ d : ℕ, 0 < d → HasMod A B C t d) →
    ∃ X Y Z : ℕ, t = A*X^2+B*Y^2+C*Z^2

theorem scale_regular {A B C h m : ℕ} (reg : DiagonalRegular A B C) (hh : 0 < h)
    (loc : ∀ d : ℕ, 0 < d → HasMod (h*A) (h*B) (h*C) m d) :
    ∃ X Y Z : ℕ, m = h*(A*X^2+B*Y^2+C*Z^2) := by
  have hd : h ∣ m := by
    obtain ⟨x,y,z,he⟩ := loc h hh
    apply (he.dvd_iff (dvd_refl h)).mp
    exact ⟨A*x^2+B*y^2+C*z^2,by ring⟩
  obtain ⟨t,ht⟩ := hd
  have small (d : ℕ) (hpos : 0 < d) : HasMod A B C t d := by
    obtain ⟨x,y,z,he⟩ := loc (h*d) (Nat.mul_pos hh hpos)
    refine ⟨x,y,z,Nat.ModEq.mul_left_cancel' hh.ne' ?_⟩
    rw [← ht, show h*(A*x^2+B*y^2+C*z^2) = h*A*x^2+h*B*y^2+h*C*z^2 by ring]
    exact he
  obtain ⟨X,Y,Z,e⟩ := reg t small
  exact ⟨X,Y,Z,ht.trans (congrArg (h*·) e)⟩

/- The 95 diagonal triples used by the computation. -/
def listed : List (ℕ × ℕ × ℕ) :=
    [
      (1,1,1),(1,1,2),(1,1,3),(1,1,4),(1,1,5),(1,1,6),(1,1,8),
      (1,1,9),(1,1,12),(1,1,16),(1,1,24),(1,2,2),(1,2,3),(1,2,4),
      (1,2,5),(1,2,6),(1,2,8),(1,2,10),(1,2,16),(1,2,32),(1,3,3),
      (1,3,4),(1,3,6),(1,3,9),(1,3,10),(1,3,12),(1,3,18),(1,3,30),
      (1,3,36),(1,4,4),(1,4,6),(1,4,8),(1,4,12),(1,4,16),(1,4,24),
      (1,4,36),(1,5,5),(1,5,8),(1,5,10),(1,5,25),(1,5,40),(1,6,6),
      (1,6,9),(1,6,16),(1,6,18),(1,6,24),(1,8,8),(1,8,16),(1,8,24),
      (1,8,32),(1,8,40),(1,8,64),(1,9,9),(1,9,12),(1,9,24),(1,10,30),
      (1,12,12),(1,16,16),(1,16,24),(1,16,48),(1,24,24),(1,24,72),(1,40,120),
      (1,48,144),(2,2,3),(2,3,3),(2,3,6),(2,3,8),(2,3,9),(2,3,12),
      (2,3,18),(2,3,48),(2,5,6),(2,5,10),(2,5,15),(2,6,9),(2,6,15),
      (3,3,4),(3,3,8),(3,4,4),(3,4,12),(3,4,36),(3,8,8),(3,8,12),
      (3,8,24),(3,8,48),(3,8,72),(3,10,30),(3,16,48),(3,40,120),(5,6,15),
      (5,8,24),(5,8,40),(8,9,24),(8,15,24)]

/- The sole local-to-global input for the proof of H2, a restriction of
Jones and Pall, Acta Mathematica 70 (1939), Table I, p. 190. -/
def JonesPall : Prop :=
  ∀ A B C : ℕ, (A,B,C) ∈ listed → DiagonalRegular A B C

theorem listed_factors (A B C : ℕ) (h : (A,B,C) ∈ listed) :
    A*B*C ∣ 30^16 := by
  have exact_list : listed.all
      (fun t => decide (t.1*t.2.1*t.2.2 ∣ (30:ℕ)^16)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp exact_list _ h)

/- A finite test for the scaled form, separating the precision from the
choice of list, scale and witness. -/
theorem finite_lifts {A B C h m p t : ℕ} (hp : Nat.Prime p)
    (check : ∀ r : ℕ, r < p^(t+1+eps p) → r%p^t = m%p^t →
      ∃ X Y Z : ℕ, X < p^(t+1+eps p) ∧ Y < p^(t+1+eps p) ∧ Z < p^(t+1+eps p) ∧
      (h*(A*X^2+B*Y^2+C*Z^2))%p^(t+1+eps p) = r) (n : ℕ) :
    HasMod (h*A) (h*B) (h*C) m (p^n) := by
  refine all_precision (t:=t) hp ?_ n
  intro r hr he
  obtain ⟨x,y,z,_,_,_,e⟩ := check r hr he
  refine ⟨x,y,z,?_⟩
  rw [show h*A*x^2+h*B*y^2+h*C*z^2 = h*(A*x^2+B*y^2+C*z^2) by ring]
  exact e.trans (Nat.mod_eq_of_lt hr).symm

theorem away_from_thirty {p : ℕ} (hp : Nat.Prime p)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) {A B C h : ℕ}
    (ha : A*B*C ∣ 30^16) (hh : h ∣ 62208) (m n : ℕ) :
    HasMod (h*A) (h*B) (h*C) m (p^n) := by
  have h30 : ¬p ∣ 30 := by
    rw [show 30=2*3*5 by rfl, hp.dvd_mul, hp.dvd_mul,
        Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
        Nat.prime_dvd_prime_iff_eq hp Nat.prime_three,
        Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)]
    exact fun e => e.elim (fun z => z.elim h2 h3) h5
  have nh : ¬p ∣ h := fun e =>
    h30 (hp.dvd_of_dvd_pow (e.trans (hh.trans (by decide : 62208 ∣ (30:ℕ)^16))))
  have nu : ¬p ∣ A*B*C := fun e => h30 (hp.dvd_of_dvd_pow (e.trans ha))
  rw [hp.dvd_mul, hp.dvd_mul] at nu
  refine good_prime hp h2 ?_ ?_ ?_ m n
  · exact fun e => (hp.dvd_mul.mp e).elim nh (fun z => nu (.inl (.inl z)))
  · exact fun e => (hp.dvd_mul.mp e).elim nh (fun z => nu (.inl (.inr z)))
  · exact fun e => (hp.dvd_mul.mp e).elim nh (fun z => nu (.inr z))

theorem regular_input (reg : JonesPall) : H2 := by
  intro A B C h m hg hh two three five
  apply scale_regular (reg A B C hg) (Nat.pos_of_dvd_of_pos hh (by decide))
  apply all_moduli
  intro p hp n
  by_cases h2 : p = 2
  · subst p
    exact finite_lifts (t:=8) (h:=h) (A:=A) (B:=B) (C:=C) (m:=m) hp two n
  by_cases h3 : p = 3
  · subst p
    exact finite_lifts (t:=5) (h:=h) (A:=A) (B:=B) (C:=C) (m:=m) hp three n
  by_cases h5 : p = 5
  · subst p
    exact finite_lifts (t:=1) (h:=h) (A:=A) (B:=B) (C:=C) (m:=m) hp five n
  exact away_from_thirty hp h2 h3 h5 (listed_factors A B C hg) hh m n

end Octahedral

-- Extension/LatticeTransfer.lean
/-
An integral embedding of a scaled form transfers every congruence to the
source. A finite cover by rational maps transfers a global representation
back. The maps need not be inverses, and may depend on the residue class.
-/
namespace Octahedral.Transfer

abbrev Triple := ℕ × ℕ × ℕ
abbrev Row := ℤ × ℤ × ℤ
abbrev Mat := Row × Row × Row

def Regular (f : Triple) := DiagonalRegular f.1 f.2.1 f.2.2

def val (f : Triple) (x y z : ℕ) := f.1*x^2 + f.2.1*y^2 + f.2.2*z^2

def dot (f : Triple) (u v : Row) : ℤ :=
  f.1 * u.1 * v.1 + f.2.1 * u.2.1 * v.2.1 + f.2.2 * u.2.2 * v.2.2

def lin (r : Row) (x y z : ℕ) : ℤ := r.1*x + r.2.1*y + r.2.2*z

def transpose (M : Mat) : Mat :=
  ((M.1.1, M.2.1.1, M.2.2.1),
   (M.1.2.1, M.2.1.2.1, M.2.2.2.1),
   (M.1.2.2, M.2.1.2.2, M.2.2.2.2))

/- Six coefficient tests for the identity a Q_f(Mx) = b Q_g(x). -/
def isMap (f g : Triple) (a b : ℕ) (M : Mat) : Bool :=
  let (u,v,w) := transpose M
  (a : ℤ) * dot f u u == (b : ℤ) * g.1 &&
  (a : ℤ) * dot f v v == (b : ℤ) * g.2.1 &&
  (a : ℤ) * dot f w w == (b : ℤ) * g.2.2 &&
  dot f u v == 0 && dot f u w == 0 && dot f v w == 0

theorem isMap_sound {f g : Triple} {a b : ℕ} {M : Mat} (ok : isMap f g a b M)
    (x y z : ℕ) :
    a * val f (lin M.1 x y z).natAbs (lin M.2.1 x y z).natAbs
      (lin M.2.2 x y z).natAbs = b * val g x y z := by
  simp only [isMap, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨hu,hv⟩,hw⟩,huv⟩,huw⟩,hvw⟩ := ok
  apply Int.ofNat_inj.mp
  simp only [val, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq]
  let u := (transpose M).1
  let v := (transpose M).2.1
  let w := (transpose M).2.2
  calc
    _ = (a : ℤ) * dot f u u * x^2 + a * dot f v v * y^2 + a * dot f w w * z^2 +
        2*a*(dot f u v*x*y + dot f u w*x*z + dot f v w*y*z) := by
          simp only [dot, u, v, w, transpose, lin]
          ring
    _ = _ := by
      dsimp only [u,v,w]
      rw [hu,hv,hw,huv,huw,hvw]
      ring

def integral (d : ℕ) (M : Mat) (x y z : ℕ) : Bool :=
  lin M.1 x y z % d == 0 && lin M.2.1 x y z % d == 0 && lin M.2.2 x y z % d == 0

theorem unscale {f g : Triple} {k d x y z : ℕ} {M : Mat} (hd : 0 < d)
    (eq : isMap f g k (d^2) M) (h : integral d M x y z) :
    ∃ r s t : ℕ, k * val f r s t = val g x y z := by
  simp only [integral, Bool.and_eq_true, beq_iff_eq, ← Int.dvd_iff_emod_eq_zero] at h
  have aux {a : ℤ} (ha : (d : ℤ) ∣ a) : d ∣ a.natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr ha
  obtain ⟨r,hr⟩ := aux h.1.1
  obtain ⟨s,hs⟩ := aux h.1.2
  obtain ⟨t,ht⟩ := aux h.2
  have e := isMap_sound eq x y z
  rw [hr,hs,ht] at e
  refine ⟨r,s,t,Nat.eq_of_mul_eq_mul_left (show 0 < d^2 by positivity) ?_⟩
  rw [← e]
  unfold val
  ring

theorem integral_lift {d x y z x' y' z' : ℕ} {M : Mat}
    (hx : x ≡ x' [MOD d]) (hy : y ≡ y' [MOD d]) (hz : z ≡ z' [MOD d])
    (h : integral d M x y z) : integral d M x' y' z' := by
  have l (r : Row) : lin r x y z ≡ lin r x' y' z' [ZMOD (d : ℤ)] :=
    (((Int.natCast_modEq_iff.mpr hx).mul_left _).add
      ((Int.natCast_modEq_iff.mpr hy).mul_left _)).add
      ((Int.natCast_modEq_iff.mpr hz).mul_left _)
  unfold integral at *
  unfold Int.ModEq at l
  rw [← l M.1, ← l M.2.1, ← l M.2.2]
  exact h

/- A period for squares and the divisibility tests. In particular one may
use half the modulus for some powers of two. -/
structure Step where
  k : ℕ
  d : ℕ
  m : ℕ
  period : ℕ
  mask : ℕ
  embed : Mat
  maps : List Mat

def grid (n : ℕ) (test : ℕ → ℕ → ℕ → Bool) : Bool :=
  (List.range n).all fun x => (List.range n).all fun y =>
    (List.range n).all fun z => test x y z

theorem grid_at {n : ℕ} {test : ℕ → ℕ → ℕ → Bool} (h : grid n test) (hn : 0 < n)
    (x y z : ℕ) : test (x%n) (y%n) (z%n) := by
  simp only [grid, List.all_eq_true, List.mem_range] at h
  exact h _ (Nat.mod_lt x hn) _ (Nat.mod_lt y hn) _ (Nat.mod_lt z hn)

def valid (f g : Triple) (s : Step) : Bool :=
  decide (0 < s.k ∧ 0 < s.d ∧ 0 < s.m ∧ 0 < s.period ∧
    s.d ∣ s.period ∧ s.m ∣ s.period^2 ∧ s.m ∣ 2*s.period) &&
  isMap g f 1 s.k s.embed &&
  s.maps.all (isMap f g s.k (s.d^2)) &&
  grid s.period (fun x y z => s.mask.testBit (s.k * val f x y z % s.m)) &&
  grid s.period (fun x y z => !(s.mask.testBit (val g x y z % s.m)) ||
    s.maps.any (fun M => integral s.d M x y z))

theorem sqPeriod (x : ℕ) {m p : ℕ} (h : m ∣ p^2) (h' : m ∣ 2*p) :
    (x%p)^2 ≡ x^2 [MOD m] := by
  have key (r q : ℕ) : r^2 ≡ (r+p*q)^2 [MOD m] := by
    rw [show (r+p*q)^2 = r^2 + (p^2*q^2+2*p*(r*q)) by ring]
    simpa only [add_zero] using
        ((Nat.modEq_zero_iff_dvd.mpr
          (dvd_add (dvd_mul_of_dvd_left h (q^2)) (dvd_mul_of_dvd_left h' (r*q)))).add_left
          (r^2)).symm
  simpa only [Nat.mod_add_div] using key (x%p) (x/p)

theorem valPeriod (f : Triple) (x y z : ℕ) {m p : ℕ}
    (h : m ∣ p^2) (h' : m ∣ 2*p) :
    val f (x%p) (y%p) (z%p) ≡ val f x y z [MOD m] :=
  (((sqPeriod x h h').mul_left _).add ((sqPeriod y h h').mul_left _)).add
    ((sqPeriod z h h').mul_left _)

/- This is the full local-to-global implication, for an arbitrary target.
The machine search that proposes the matrices is outside the proof. -/
theorem transfer {f g : Triple} (s : Step) (ok : valid f g s) (reg : Regular g) :
    Regular f := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hk,hd,hm,hp,hdp,hm2,hm'⟩,embed⟩,maps⟩,mask⟩,cover⟩ := ok
  intro n loc
  have lifted (m : ℕ) (pos : 0 < m) : HasMod g.1 g.2.1 g.2.2 (s.k*n) m := by
    obtain ⟨x,y,z,h⟩ := loc m pos
    have he := isMap_sound embed x y z
    rw [one_mul] at he
    refine ⟨(lin s.embed.1 x y z).natAbs, (lin s.embed.2.1 x y z).natAbs,
      (lin s.embed.2.2 x y z).natAbs, ?_⟩
    exact (show _ ≡ _ [MOD m] from congrArg (· % m) he).trans (h.mul_left s.k)
  obtain ⟨x,y,z,hxyz⟩ := reg (s.k*n) lifted
  change s.k*n = val g x y z at hxyz
  obtain ⟨u,v,w,hu⟩ := loc _ hm
  have mm := grid_at mask hp u v w
  have rr := grid_at cover hp x y z
  have eq := ((valPeriod f u v w hm2 hm').trans hu).mul_left s.k
  rw [hxyz] at eq
  have key := eq.trans (valPeriod g x y z hm2 hm').symm
  unfold Nat.ModEq at key
  change s.mask.testBit _ = true at mm
  rw [key] at mm
  simp only [mm, Bool.not_true, Bool.false_or, List.any_eq_true] at rr
  obtain ⟨M,hM,hint⟩ := rr
  have hp' (t : ℕ) := (Nat.mod_modEq t s.period).of_dvd hdp
  have H := integral_lift (hp' x) (hp' y) (hp' z) hint
  obtain ⟨a,b,c,h⟩ := unscale hd (List.all_eq_true.mp maps M hM) H
  exact ⟨a,b,c,Nat.eq_of_mul_eq_mul_left hk (hxyz.trans h.symm)⟩

end Octahedral.Transfer

-- Extension/SplitTransfer.lean
/-
Transfer on specified residue classes. The same certificate works in two
directions. On the upward passage a global solution is transformed back
by a map whose denominator divides its three coordinates. On the downward
passage one first transforms a solution to each local problem and cancels
the common multiplier, before using regularity of the smaller form.
-/

namespace Octahedral.Transfer

def Represented (f : Triple) (n : ℕ) := ∃ x y z : ℕ, n = val f x y z
def Local (f : Triple) (n : ℕ) :=
  ∀ m : ℕ, 0 < m → HasMod f.1 f.2.1 f.2.2 n m

theorem represented_local {f : Triple} {n : ℕ} (h : Represented f n) : Local f n := by
  obtain ⟨x,y,z,rfl⟩ := h
  exact fun _ _ => ⟨x,y,z,Nat.ModEq.refl _⟩

def covers (f g : Triple) (s : Step) : Bool :=
  decide (0 < s.k ∧ 0 < s.d ∧ 0 < s.m ∧ 0 < s.period ∧
    s.d ∣ s.period ∧ s.m ∣ s.period^2 ∧ s.m ∣ 2*s.period) &&
  isMap g f 1 s.k s.embed &&
  s.maps.all (isMap f g s.k (s.d^2)) &&
  grid s.period (fun x y z => !(s.mask.testBit (val g x y z % s.m)) ||
    s.maps.any (fun M => integral s.d M x y z))

def marked (s : Step) (n : ℕ) : Prop := s.mask.testBit (n%s.m) = true

structure TransferOn (f g : Triple) (s : Step) : Prop where
  kpos : 0 < s.k
  mpos : 0 < s.m
  up : ∀ n, Represented f n → Represented g (s.k*n)
  down : ∀ n, marked s n → Represented g n → ∃ t, n = s.k*t ∧ Represented f t

theorem transferOn_of_check {f g : Triple} {s : Step} (ok : covers f g s) :
    TransferOn f g s := by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hk,hd,hm,hp,hdp,hm2,hm'⟩,embed⟩,maps⟩,cover⟩ := ok
  refine ⟨hk,hm,?_,?_⟩
  · rintro _ ⟨x,y,z,rfl⟩
    have he := isMap_sound embed x y z
    rw [one_mul] at he
    exact ⟨_,_,_,he.symm⟩
  · rintro n hn ⟨x,y,z,rfl⟩
    have rr := grid_at cover hp x y z
    have key := valPeriod g x y z hm2 hm'
    unfold Nat.ModEq at key
    unfold marked at hn
    simp only [key, hn, Bool.not_true, Bool.false_or, List.any_eq_true] at rr
    obtain ⟨M,hM,hint⟩ := rr
    have hp' (t : ℕ) := (Nat.mod_modEq t s.period).of_dvd hdp
    have H := integral_lift (hp' x) (hp' y) (hp' z) hint
    obtain ⟨a,b,c,h⟩ := unscale hd (List.all_eq_true.mp maps M hM) H
    exact ⟨_,h.symm,a,b,c,rfl⟩

theorem upLocal {f g : Triple} {s : Step} (ok : TransferOn f g s)
    {n : ℕ} (h : Local f n) : Local g (s.k*n) := by
  intro m hm
  obtain ⟨x,y,z,he⟩ := h m hm
  obtain ⟨a,b,c,h'⟩ := ok.up _ ⟨x,y,z,rfl⟩
  have q : s.k * val f x y z ≡ s.k*n [MOD m] := he.mul_left s.k
  rw [h'] at q
  exact ⟨a,b,c,q⟩

theorem downLocal {f g : Triple} {s : Step} (ok : TransferOn f g s)
    {n : ℕ} (hn : marked s n) (h : Local g n) :
    ∃ t, n = s.k*t ∧ Local f t := by
  have aux (r : ℕ) (hr : 0 < r) : ∃ u, Represented f u ∧
      s.k*u ≡ n [MOD s.k*r] := by
    obtain ⟨x,y,z,e⟩ := h (s.m*(s.k*r)) (Nat.mul_pos ok.mpos (Nat.mul_pos ok.kpos hr))
    have key : val g x y z % s.m = n % s.m := e.of_dvd (dvd_mul_right _ _)
    obtain ⟨u,hu,hrep⟩ := ok.down (val g x y z)
      (by unfold marked; rw [key]; exact hn) ⟨x,y,z,rfl⟩
    exact ⟨u,hrep,by rw [← hu]; exact e.of_dvd (dvd_mul_left _ _)⟩
  obtain ⟨a,_,he⟩ := aux 1 (by decide)
  have hkn := (he.dvd_iff (dvd_mul_right _ _)).mp (dvd_mul_right _ _)
  obtain ⟨t,ht⟩ := hkn
  refine ⟨t,ht,?_⟩
  intro m hm
  obtain ⟨u,⟨x,y,z,rfl⟩,he⟩ := aux m hm
  rw [ht] at he
  exact ⟨x,y,z,Nat.ModEq.mul_left_cancel' ok.kpos.ne' he⟩

theorem ascend {f g : Triple} (s : Step) (ok : covers f g s) (reg : Regular g)
    {n : ℕ} (localF : Local f n) (mark : marked s (s.k*n)) : Represented f n := by
  have step := transferOn_of_check ok
  obtain ⟨u,h,rep⟩ := step.down _ mark (reg _ (upLocal step localF))
  exact (Nat.eq_of_mul_eq_mul_left step.kpos h).symm ▸ rep

theorem descend {f g : Triple} (s : Step) (ok : covers f g s) (reg : Regular f)
    {n : ℕ} (localG : Local g n) (mark : marked s n) : Represented g n := by
  have step := transferOn_of_check ok
  obtain ⟨u,hu,loc⟩ := downLocal step mark localG
  rw [hu]
  exact step.up u (reg u loc)

structure Branch where
  up : Bool
  source : Triple
  step : Step

def Branch.check (f : Triple) (m : ℕ) (b : Branch) : Bool :=
  decide (b.step.m ∣ m) &&
  if b.up then covers f b.source b.step else covers b.source f b.step

def Branch.accept (b : Branch) (n : ℕ) : Bool :=
  b.step.mask.testBit ((if b.up then b.step.k*n else n) % b.step.m)

def Sources : List Branch → Prop
  | [] => True
  | b :: l => Regular b.source ∧ Sources l

theorem branch_sound {f : Triple} {m n : ℕ} (b : Branch)
    (ok : b.check f m) (src : Regular b.source)
    (h : b.accept (n%m)) (loc : Local f n) : Represented f n := by
  simp only [Branch.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  have eq := (Nat.mod_modEq n m).of_dvd ok.1
  unfold Branch.accept at h
  by_cases hu : b.up = true
  · simp only [hu,if_true] at ok h
    have he := eq.mul_left b.step.k
    unfold Nat.ModEq at he
    rw [he] at h
    exact ascend b.step ok.2 src loc h
  · simp only [if_neg hu] at ok h
    unfold Nat.ModEq at eq
    rw [eq] at h
    exact descend b.step ok.2 src loc h

theorem run_branches {f : Triple} {m n : ℕ} (bs : List Branch)
    (ok : bs.all (Branch.check f m)) (src : Sources bs)
    (h : bs.any (fun b => b.accept (n%m))) (loc : Local f n) : Represented f n := by
  induction bs with
  | nil => simp at h
  | cons b bs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.any_cons,Bool.or_eq_true] at h
    rw [Sources] at src
    rcases h with h|h
    · exact branch_sound b ok.1 src.1 h loc
    · exact ih ok.2 src.2 h

/- For entries with a common scaling divisor it is usually advantageous
to reduce the target when that divisor is present and increase the target
on the complementary classes. The last parameter selects the classes that
are delegated to this finite certificate. -/
def checkPlan (f : Triple) (m p : ℕ) (bs : List Branch) (take : ℕ → Bool) : Prop :=
  (0 < m ∧ 0 < p ∧ m ∣ p^2 ∧ m ∣ 2*p) ∧ bs.all (Branch.check f m) = true ∧
    grid p (fun x y z =>
      let r := val f x y z % m
      !(take r) || bs.any (fun b => b.accept r)) = true

theorem plan {f : Triple} (m p : ℕ) (bs : List Branch) (take : ℕ → Bool)
    (src : Sources bs) (ok : checkPlan f m p bs take)
    {n : ℕ} (h : Local f n) (inc : take (n%m)) : Represented f n := by
  obtain ⟨⟨hm,hp,hs,hd⟩,checks,gr⟩ := ok
  obtain ⟨x,y,z,e⟩ := h m hm
  have key := (valPeriod f x y z hs hd).trans e
  have r := grid_at gr hp x y z
  unfold Nat.ModEq at key
  simp only [key,inc,Bool.not_true,Bool.false_or] at r
  exact run_branches bs checks src r h

theorem all_plan {f : Triple} (m p : ℕ) (bs : List Branch)
    (src : Sources bs) (ok : checkPlan f m p bs (fun _ => true)) :
    Regular f := fun _ h => plan m p bs _ src ok h rfl

end Octahedral.Transfer

-- Extension/BinaryDescent.lean
/-
Signed representatives and an elementary norm descent at three.
-/

namespace Octahedral.Binary
open Transfer

set_option maxHeartbeats 1500000 in
theorem signed {a b c n : ℕ} (x y z : ℤ)
    (eq : (n:ℤ) = a*x^2 + b*y^2 + c*z^2) :
    Represented (a,b,c) n := by
  refine ⟨x.natAbs, y.natAbs, z.natAbs, Int.ofNat_inj.mp ?_⟩
  simpa only [val, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq] using eq

set_option maxHeartbeats 1500000 in
theorem toSigned {a b c n : ℕ} (r : Represented (a,b,c) n) :
    ∃ x y z : ℤ, (n:ℤ) = a*x^2 + b*y^2 + c*z^2 := by
  obtain ⟨x,y,z,rfl⟩ := r
  exact ⟨x,y,z,by simp only [val, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]⟩

set_option maxHeartbeats 1500000 in
theorem embedding {f g : Triple} (M : Mat) (hm : isMap g f 1 1 M = true)
    {n : ℕ} (loc : Local f n) : Local g n := by
  intro m h
  obtain ⟨x,y,z,e⟩ := loc m h
  have eq := isMap_sound hm x y z
  rw [one_mul, one_mul] at eq
  exact ⟨_,_,_,eq ▸ (show val f x y z ≡ n [MOD m] from e)⟩

set_option maxHeartbeats 1500000 in
theorem sq3 (x : ℤ) : (x%3 = 0 ∧ x^2%3 = 0) ∨ (x%3 ≠ 0 ∧ x^2%3 = 1) := by
  have e := (Int.mod_modEq x 3).pow 2
  unfold Int.ModEq at e
  have h : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
  rcases h with h|h|h <;> rw [h] at e <;> norm_num at e <;> omega

set_option maxHeartbeats 1500000 in
theorem sq4 (x : ℤ) : x^2%4 = x%2 := by
  have e := (Int.mod_modEq x 4).pow 2
  unfold Int.ModEq at e
  have h : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  rcases h with h|h|h|h <;> rw [h] at e <;> norm_num at e <;> omega

/- A nonzero value of the binary form has a representation primitive at 3.
Multiplication by either conjugate of 1 + 2√(-2) restores the factor 9. -/
set_option maxHeartbeats 1500000 in
theorem primitive3 (x y : ℤ) (hn : 0 < x^2 + 2*y^2) :
    ∃ a b : ℤ, x^2 + 2*y^2 = a^2 + 2*b^2 ∧ (a%3 ≠ 0 ∨ b%3 ≠ 0) := by
  by_cases h : x%3 ≠ 0 ∨ y%3 ≠ 0
  · exact ⟨x,y,rfl,h⟩
  push Not at h
  obtain ⟨u,hu⟩ := Int.dvd_iff_emod_eq_zero.mpr h.1
  obtain ⟨v,hv⟩ := Int.dvd_iff_emod_eq_zero.mpr h.2
  have e : x^2 + 2*y^2 = 9 * (u^2 + 2*v^2) := by rw [hu,hv]; ring
  obtain ⟨a,b,he,ha⟩ := primitive3 u v (by omega)
  rw [e, he]
  by_cases hp : (a+4*b)%3 = 0
  · exact ⟨a-4*b,2*a+b, by ring, by omega⟩
  · exact ⟨a+4*b,2*a-b, by ring, Or.inl hp⟩
termination_by (x^2 + 2*y^2).toNat
decreasing_by omega

end Octahedral.Binary

-- Extension/GramMoves.lean
/-
Elementary reduction of positive definite ternary Gram matrices.
The off-diagonal entries f, g, h correspond to yz, zx, xy respectively.
We keep witnesses for the entire bilinear form, including mixed products.
-/
namespace Octahedral.Mordell

set_option maxHeartbeats 2400000 in
structure Point where
  x : ℤ
  y : ℤ
  z : ℤ

set_option maxHeartbeats 2400000 in
theorem Point.ext {u v : Point} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; simp_all

set_option maxHeartbeats 2400000 in
structure Gram where
  a : ℤ
  b : ℤ
  c : ℤ
  f : ℤ
  g : ℤ
  h : ℤ

set_option maxHeartbeats 2400000 in
theorem Gram.ext {u v : Gram} (ha : u.a = v.a) (hb : u.b = v.b) (hc : u.c = v.c) (hf : u.f = v.f) (hg : u.g = v.g) (hh : u.h = v.h) : u = v := by
  cases u; cases v; simp_all

set_option maxHeartbeats 2400000 in
def zero : Point := ⟨0,0,0⟩
set_option maxHeartbeats 2400000 in
def e₁ : Point := ⟨1,0,0⟩
set_option maxHeartbeats 2400000 in
def e₂ : Point := ⟨0,1,0⟩
set_option maxHeartbeats 2400000 in
def e₃ : Point := ⟨0,0,1⟩

set_option maxHeartbeats 2400000 in
def bi (P : Gram) (u v : Point) :=
  P.a*u.x*v.x + P.b*u.y*v.y + P.c*u.z*v.z +
  P.f*(u.y*v.z+u.z*v.y) + P.g*(u.z*v.x+u.x*v.z) + P.h*(u.x*v.y+u.y*v.x)
set_option maxHeartbeats 2400000 in
def value (P : Gram) (u : Point) := bi P u u
set_option maxHeartbeats 2400000 in
def det (P : Gram) :=
  P.a*P.b*P.c+2*P.f*P.g*P.h-P.a*P.f^2-P.b*P.g^2-P.c*P.h^2
set_option maxHeartbeats 2400000 in
def trace (P : Gram) := P.a+P.b+P.c
set_option maxHeartbeats 2400000 in
def Pos (P : Gram) := ∀ u, u ≠ zero → 0 < value P u

set_option maxHeartbeats 2400000 in
theorem diag_pos {P : Gram} (h : Pos P) : 0 < P.a ∧ 0 < P.b ∧ 0 < P.c := by
  exact ⟨by simpa [value,bi,e₁] using h e₁ (by simp [e₁,zero]),
         by simpa [value,bi,e₂] using h e₂ (by simp [e₂,zero]),
         by simpa [value,bi,e₃] using h e₃ (by simp [e₃,zero])⟩

set_option maxHeartbeats 2400000 in
structure Goes (P Q : Gram) : Prop where
  disc : det Q = det P
  pos : Pos P → Pos Q
  transport : ∃ T : Point → Point, ∀ x y, bi Q (T x) (T y) = bi P x y

set_option maxHeartbeats 2400000 in
theorem Goes.refl (P : Gram) : Goes P P := ⟨rfl,id,id,fun _ _ => rfl⟩

set_option maxHeartbeats 2400000 in
theorem Goes.trans {P Q R : Gram} (a : Goes P Q) (b : Goes Q R) : Goes P R := by
  obtain ⟨u,hu⟩ := a.transport
  obtain ⟨v,hv⟩ := b.transport
  exact ⟨b.disc.trans a.disc,b.pos ∘ a.pos,v ∘ u,fun x y => (hv _ _).trans (hu x y)⟩

set_option maxHeartbeats 2400000 in
theorem change {P Q : Gram} (T S : Point → Point) (ht : T zero = zero)
    (hs : ∀ u, T (S u) = u) (he : det Q = det P)
    (hb : ∀ u v, bi Q (T u) (T v) = bi P u v) : Goes P Q := by
  refine ⟨he,?_,T,hb⟩
  intro hp u hu
  have h0 : S u ≠ zero := fun h => hu ((hs u).symm.trans ((congrArg T h).trans ht))
  have e := hb (S u) (S u)
  rw [hs] at e
  unfold value
  rw [e]
  exact hp _ h0

set_option maxHeartbeats 2400000 in
def cycle (P : Gram) : Gram := ⟨P.b,P.c,P.a,P.g,P.h,P.f⟩
set_option maxHeartbeats 2400000 in
def swap (P : Gram) : Gram := ⟨P.b,P.a,P.c,P.g,P.f,P.h⟩
set_option maxHeartbeats 2400000 in
def signs (P : Gram) (i j : ℤ) : Gram :=
  ⟨P.a,P.b,P.c,j*P.f,i*P.g,i*j*P.h⟩
set_option maxHeartbeats 2400000 in
def shift (P : Gram) (r s t : ℤ) : Gram :=
  ⟨P.a,P.b+2*r*P.h+r^2*P.a,
   P.c+2*s*P.g+2*t*P.f+s^2*P.a+t^2*P.b+2*s*t*P.h,
   P.f+r*P.g+s*P.h+t*P.b+r*s*P.a+r*t*P.h,
   P.g+s*P.a+t*P.h,P.h+r*P.a⟩

set_option maxHeartbeats 2400000 in
theorem goes_cycle (P : Gram) : Goes P (cycle P) := by
  apply change (fun v => ⟨v.y,v.z,v.x⟩) (fun v => ⟨v.z,v.x,v.y⟩) rfl (fun _ => rfl)
  · simp only [cycle,det]; ring
  · intro u v; simp only [cycle,bi]; ring

set_option maxHeartbeats 2400000 in
theorem goes_swap (P : Gram) : Goes P (swap P) := by
  apply change (fun v => ⟨v.y,v.x,v.z⟩) (fun v => ⟨v.y,v.x,v.z⟩) rfl (fun _ => rfl)
  · simp only [swap,det]; ring
  · intro u v; simp only [swap,bi]; ring

set_option maxHeartbeats 2400000 in
theorem goes_signs (P : Gram) (i j : ℤ) (hi : i = 1 ∨ i = -1)
    (hj : j = 1 ∨ j = -1) : Goes P (signs P i j) := by
  apply change (fun v => ⟨i*v.x,j*v.y,v.z⟩) (fun v => ⟨i*v.x,j*v.y,v.z⟩)
  · simp [zero]
  · intro u
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> apply Point.ext <;> simp
  · rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp only [signs,det] <;> ring
  · intro u v
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp only [signs,bi] <;> ring

set_option maxHeartbeats 2400000 in
theorem goes_shift (P : Gram) (r s t : ℤ) : Goes P (shift P r s t) := by
  apply change (fun v => ⟨v.x-r*v.y+(r*t-s)*v.z,v.y-t*v.z,v.z⟩)
    (fun v => ⟨v.x+r*v.y+s*v.z,v.y+t*v.z,v.z⟩)
  · simp [zero]
  · intro v; apply Point.ext <;> ring
  · simp only [shift,det]; ring
  · intro u v; simp only [shift,bi]; ring

end Octahedral.Mordell

-- Extension/GramReduce.lean
/-
Choose a minimum-trace representative. Sorting the diagonal, changing signs
and comparing five short shears give explicit reduction inequalities.
-/
namespace Octahedral.Mordell

set_option maxHeartbeats 2400000 in
structure Reduced (P : Gram) : Prop where
  pos : 0 < P.a
  ab : P.a ≤ P.b
  bc : P.b ≤ P.c
  fn : 0 ≤ P.f
  gn : 0 ≤ P.g
  fb : 2*P.f ≤ P.b
  ga : 2*P.g ≤ P.a
  ha : 2*P.h ≤ P.a
  ah : -P.a ≤ 2*P.h
  sum : 2*(P.f+P.g-P.h) ≤ P.a+P.b

set_option maxHeartbeats 2400000 in
theorem arrange (P : Gram) :
    ∃ Q, Goes P Q ∧ trace Q = trace P ∧ Q.a ≤ Q.b ∧ Q.b ≤ Q.c := by
  have h : (P.a ≤ P.b ∧ P.b ≤ P.c) ∨ (P.b ≤ P.a ∧ P.a ≤ P.c) ∨
      (P.b ≤ P.c ∧ P.c ≤ P.a) ∨ (P.c ≤ P.a ∧ P.a ≤ P.b) ∨
      (P.c ≤ P.b ∧ P.b ≤ P.a) ∨ (P.a ≤ P.c ∧ P.c ≤ P.b) := by omega
  rcases h with h|h|h|h|h|h
  · exact ⟨P,Goes.refl _,rfl,h⟩
  · exact ⟨_,goes_swap P,by simp only [trace,swap]; ring,h⟩
  · exact ⟨_,goes_cycle P,by simp only [trace,cycle]; ring,h⟩
  · exact ⟨_,(goes_cycle P).trans (goes_cycle _),by simp only [trace,cycle]; ring,h⟩
  · exact ⟨_,(goes_cycle P).trans (goes_swap _),by simp only [trace,cycle,swap]; ring,h⟩
  · exact ⟨_,(goes_swap P).trans (goes_cycle _),by simp only [trace,swap,cycle]; ring,h⟩

set_option maxHeartbeats 2400000 in
theorem standardize (P : Gram) :
    ∃ Q, Goes P Q ∧ trace Q = trace P ∧ Q.a ≤ Q.b ∧ Q.b ≤ Q.c ∧ 0 ≤ Q.f ∧ 0 ≤ Q.g := by
  obtain ⟨Q,hq,he,ha,hb⟩ := arrange P
  have sign (a : ℤ) : ∃ i : ℤ, (i = 1 ∨ i = -1) ∧ 0 ≤ i*a := by
    by_cases h : 0 ≤ a
    · exact ⟨1,Or.inl rfl,by omega⟩
    exact ⟨-1,Or.inr rfl,by omega⟩
  obtain ⟨i,hi,hi'⟩ := sign Q.g
  obtain ⟨j,hj,hj'⟩ := sign Q.f
  exact ⟨_,hq.trans (goes_signs Q i j hi hj),he,ha,hb,hj',hi'⟩

set_option maxHeartbeats 2400000 in
theorem minimum {P : Gram} (hp : Pos P) :
    ∃ Q, Goes P Q ∧ ∀ R, Goes P R → trace Q ≤ trace R := by
  classical
  let s (n : ℕ) : Prop := ∃ Q, Goes P Q ∧ (trace Q).toNat = n
  have e : ∃ n, s n := ⟨_,P,Goes.refl _,rfl⟩
  obtain ⟨Q,hq,he⟩ := Nat.find_spec e
  refine ⟨Q,hq,?_⟩
  intro R hr
  have ht := Nat.find_min' e (show s (trace R).toNat from ⟨R,hr,rfl⟩)
  obtain ⟨ha,hb,hc⟩ := diag_pos (hr.pos hp)
  unfold trace at *
  omega

set_option maxHeartbeats 2400000 in
theorem reduction {P : Gram} (hp : Pos P) : ∃ Q, Goes P Q ∧ Reduced Q := by
  obtain ⟨R,hr,hmin⟩ := minimum hp
  obtain ⟨Q,hq,he,ha,hb,hf,hg⟩ := standardize R
  have h := hr.trans hq
  have low (i j k : ℤ) : trace Q ≤ trace (shift Q i j k) := by
    rw [he]
    exact hmin _ (h.trans (goes_shift _ _ _ _))
  refine ⟨Q,h, (diag_pos (h.pos hp)).1,ha,hb,hf,hg,?_,?_,?_,?_,?_⟩
  · have := low 0 0 (-1)
    simp only [trace,shift] at this
    linarith
  · have := low 0 (-1) 0
    simp only [trace,shift] at this
    linarith
  · have := low (-1) 0 0
    simp only [trace,shift] at this
    linarith
  · have := low 1 0 0
    simp only [trace,shift] at this
    linarith
  · have := low 0 (-1) (-1)
    simp only [trace,shift] at this
    linarith

end Octahedral.Mordell

-- Extension/GramBound.lean
/-
A sufficient determinant bound for the finite classification.
When h is negative the last reduction inequality offsets the
negative cross term in the determinant.
-/
namespace Octahedral.Mordell

set_option maxHeartbeats 1200000 in
theorem determinant_bound {P : Gram} (hr : Reduced P) :
    P.a*P.b*P.c ≤ 4*det P := by
  obtain ⟨ha,hab,hbc,hf,hg,hfb,hga,hha,hah,hs⟩ := hr
  have hb : 0 < P.b := by omega
  have hc : 0 < P.c := by omega
  have h₁ : 4*P.a*P.f^2 ≤ P.a*P.b*(2*P.f) := by
    have v := mul_le_mul_of_nonneg_left hfb (show 0 ≤ 2*P.a*P.f by positivity)
    linarith
  have h₂ : 4*P.b*P.g^2 ≤ P.a*P.b*(2*P.g) := by
    have v := mul_le_mul_of_nonneg_left hga (show 0 ≤ 2*P.b*P.g by positivity)
    linarith
  have h₃ : 4*P.c*P.h^2 ≤ P.a*P.b*P.c := by
    have v : 4*P.h^2 ≤ P.a*P.b := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hha) (sub_nonneg.mpr hah)]
    linarith [mul_le_mul_of_nonneg_left v hc.le]
  have hn : 0 ≤ P.a*P.b := by positivity
  unfold det
  by_cases hh : 0 ≤ P.h
  · have t : 2*P.f + 2*P.g ≤ 2*P.c := by omega
    have v := mul_le_mul_of_nonneg_left t hn
    linarith [show 0 ≤ P.f*P.g*P.h by positivity]
  · have t : 2*(P.f+P.g-P.h) ≤ 2*P.c := by omega
    have v := mul_le_mul_of_nonneg_left t hn
    have u : 2*P.f*(2*P.g) ≤ P.b*P.a :=
      mul_le_mul hfb hga (by omega) hb.le
    linarith [mul_le_mul_of_nonpos_right u (show P.h ≤ 0 by omega)]

set_option maxHeartbeats 1200000 in
theorem small_bounds {P : Gram} (hr : Reduced P) (hD : det P ≤ 30) :
    P.a ≤ 4 ∧ P.b ≤ 10 ∧ P.c ≤ 120 ∧ P.a*P.b*P.b ≤ 120 := by
  have ha := hr.pos
  have hb := hr.ab
  have hc := hr.bc
  have h := determinant_bound hr
  have hab : P.a*P.b ≥ 1 := by
    have : 0 < P.b := by omega
    exact (show 0 < P.a*P.b by positivity)
  have hbb : P.a*P.b*P.b ≤ 120 :=
    (mul_le_mul_of_nonneg_left hc (by omega : 0 ≤ P.a*P.b)).trans (by omega)
  refine ⟨?_,?_,?_,hbb⟩
  · by_contra! h5
    have h25 : 5*5 ≤ P.a*P.b := mul_le_mul (by omega) (by omega) (by decide) (by omega)
    have h125 : (5:ℤ)*5*5 ≤ P.a*P.b*P.b :=
      mul_le_mul h25 (by omega) (by decide) (by omega)
    omega
  · have h1 : P.b*P.b ≤ P.a*P.b*P.b := by
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ P.a by omega) (sq_nonneg P.b)]
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_right hab (show 0 ≤ P.c by omega)
    linarith

end Octahedral.Mordell

-- Extension/GramMarkers.lean
/-
Distinguishing a ternary lattice by values and by determinants of
two-vector Gram matrices. A two-vector determinant is a value of
the adjugate on a cross product. This reduces each finite residue test
from six variables to three.
-/
namespace Octahedral.Mordell

set_option maxHeartbeats 2400000 in
def minor (P : Gram) (u v : Point) :=
  value P u * value P v - (bi P u v)^2

set_option maxHeartbeats 2400000 in
def adj (P : Gram) : Gram :=
  ⟨P.b*P.c-P.f^2,P.a*P.c-P.g^2,P.a*P.b-P.h^2,
   P.g*P.h-P.a*P.f,P.f*P.h-P.b*P.g,P.f*P.g-P.c*P.h⟩

set_option maxHeartbeats 2400000 in
def cross (u v : Point) : Point :=
  ⟨u.y*v.z-u.z*v.y,u.z*v.x-u.x*v.z,u.x*v.y-u.y*v.x⟩

set_option maxHeartbeats 2400000 in
theorem minor_eq (P : Gram) (u v : Point) :
    minor P u v = value (adj P) (cross u v) := by
  unfold minor value
  simp only [adj,cross,bi]
  ring

set_option maxHeartbeats 2400000 in
structure Mark (D : ℤ) (P : Gram) : Prop where
  atTwo : D = 10 → ∃ u, value P u % 2 = 1
  atThree : D ≠ 10 → ∃ u v, minor P u v % 3 = 1
  atFive : D ≠ 3 → ∃ u v, minor P u v % 5 = 2 ∨ minor P u v % 5 = 3

set_option maxHeartbeats 2400000 in
theorem mark_goes {D : ℤ} {P Q : Gram} (h : Goes P Q) (m : Mark D P) : Mark D Q := by
  obtain ⟨T,hT⟩ := h.transport
  have he (u v : Point) : minor Q (T u) (T v) = minor P u v := by
    simp only [minor,value,hT]
  constructor
  · intro hd
    obtain ⟨u,hu⟩ := m.atTwo hd
    exact ⟨T u,(congrArg (·%2) (hT u u)).trans hu⟩
  · intro hd
    obtain ⟨u,v,hu⟩ := m.atThree hd
    exact ⟨T u,T v,by rw [he]; exact hu⟩
  · intro hd
    obtain ⟨u,v,hu⟩ := m.atFive hd
    exact ⟨T u,T v,by rw [he]; exact hu⟩

set_option maxHeartbeats 2400000 in
theorem value_mod (P : Gram) {k : ℤ} {u v : Point}
    (x : u.x ≡ v.x [ZMOD k]) (y : u.y ≡ v.y [ZMOD k]) (z : u.z ≡ v.z [ZMOD k]) :
    value P u ≡ value P v [ZMOD k] := by
  exact ((((((x.mul_left P.a).mul x).add ((y.mul_left P.b).mul y)).add
    ((z.mul_left P.c).mul z)).add (((y.mul z).add (z.mul y)).mul_left P.f)).add
    (((z.mul x).add (x.mul z)).mul_left P.g)).add (((x.mul y).add (y.mul x)).mul_left P.h)

set_option maxHeartbeats 2400000 in
def seen (P : Gram) (k : ℕ) (r : ℤ) : Bool :=
  !(Transfer.grid k fun a b c => decide (value P ⟨a,b,c⟩ % k ≠ r))

set_option maxHeartbeats 2400000 in
theorem seen_of {P : Gram} {k : ℕ} {r : ℤ} {u : Point} (hk : 0 < k)
    (h : value P u % k = r) : seen P k r = true := by
  unfold seen
  simp only [Bool.not_eq_true']
  by_contra he
  have ht := Transfer.grid_at (Bool.eq_true_of_not_eq_false he) hk
    (u.x%k).toNat (u.y%k).toNat (u.z%k).toNat
  have rep (x : ℤ) : (((x%k).toNat % k:ℕ):ℤ) ≡ x [ZMOD k] := by
    have hp : (0:ℤ) < k := by omega
    have lt := Int.emod_lt_of_pos x hp
    have nn := Int.emod_nonneg x hp.ne'
    rw [Nat.mod_eq_of_lt (by omega : (x%k).toNat < k),Int.toNat_of_nonneg nn]
    exact Int.mod_modEq _ _
  apply (of_decide_eq_true ht)
  exact Eq.trans (value_mod P (u:=⟨_,_,_⟩) (v:=u) (rep _) (rep _) (rep _)) h

set_option maxHeartbeats 2400000 in
def passes (D : ℤ) (P : Gram) : Bool :=
  (if D == 10 then seen P 2 1 else seen (adj P) 3 1) &&
  (D == 3 || seen (adj P) 5 2 || seen (adj P) 5 3)

set_option maxHeartbeats 2400000 in
theorem passes_of {D : ℤ} {P : Gram} (h : Mark D P) : passes D P = true := by
  unfold passes
  rw [Bool.and_eq_true]
  constructor
  · split
    · obtain ⟨u,hu⟩ := h.atTwo (by simpa using ‹(D == 10) = true›)
      exact seen_of (by decide) hu
    · obtain ⟨u,v,hu⟩ := h.atThree (by simpa using ‹¬(D == 10) = true›)
      rw [minor_eq] at hu
      exact seen_of (by decide) hu
  · by_cases hd : D = 3
    · simp [hd]
    obtain ⟨u,v,hu⟩ := h.atFive hd
    rw [minor_eq] at hu
    rcases hu with h|h <;> simp [seen_of (by decide) h]

end Octahedral.Mordell

-- Extension/GramClassify.lean
/-
The reduction inequalities give a ≤ 4, b ≤ 10. Once a,b,f,g,h
are known, c is forced by the determinant since ab−h² is positive.
All tests in this classification are evaluated by the kernel.
-/
namespace Octahedral.Mordell

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
def model (D : ℤ) : Gram :=
  if D = 3 then ⟨1,1,3,0,0,0⟩ else
  if D = 10 then ⟨1,2,5,0,0,0⟩ else ⟨1,3,10,0,0,0⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
def make (D a b f g h : ℤ) : Gram :=
  ⟨a,b,(D + a*f^2 + b*g^2 - 2*f*g*h)/(a*b-h^2),f,g,h⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
theorem make_eq {P : Gram} (hr : Reduced P) :
    make (det P) P.a P.b P.f P.g P.h = P := by
  have h : P.a*P.b-P.h^2 ≠ 0 := by
    have hb := hr.ab
    have ha := hr.pos
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.ha) (sub_nonneg.mpr hr.ah)]
  have e : det P + P.a*P.f^2 + P.b*P.g^2 - 2*P.f*P.g*P.h =
      (P.a*P.b-P.h^2)*P.c := by unfold det; ring
  unfold make
  rw [e,Int.mul_ediv_cancel_left _ h]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
def check_one (D : ℤ) (P : Gram) : Bool :=
  !(decide (P.b ≤ P.c ∧ 2*(P.f+P.g-P.h) ≤ P.a+P.b ∧ det P = D)) ||
  !(passes D P) ||
  decide (P.a = (model D).a ∧ P.b = (model D).b ∧ P.c = (model D).c ∧
    P.f = 0 ∧ P.g = 0 ∧ P.h = 0)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
def through (k : ℤ) (test : ℤ → Bool) :=
  (List.range (k.toNat+1)).all (fun t => test t)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
theorem through_at {k : ℤ} {test : ℤ → Bool} (ok : through k test = true)
    {t : ℤ} (h : 0 ≤ t) (ht : t ≤ k) : test t = true := by
  have ha := List.all_eq_true.mp ok t.toNat (List.mem_range.mpr (by omega))
  rwa [Int.toNat_of_nonneg h] at ha

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
def check_small (D : ℤ) : Bool :=
  through 4 fun a => (a == 0) ||
  through 10 fun b => decide (b < a ∨ 4*D < a*b*b) ||
  through (b/2) fun f =>
  through (a/2) fun g =>
  through (2*(a/2)) fun i => check_one D (make D a b f g (i-a/2))

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
theorem check_three : check_small 3 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
theorem check_ten : check_small 10 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
theorem check_thirty : check_small 30 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
def Disc (D : ℤ) : Prop := D = 3 ∨ D = 10 ∨ D = 30

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
theorem classified {P : Gram} {D : ℤ} (hD : Disc D) (hr : Reduced P)
    (hd : det P = D) (hm : Mark D P) : P = model D := by
  have ok : check_small D = true := by
    rcases hD with rfl|rfl|rfl
    · exact check_three
    · exact check_ten
    · exact check_thirty
  have hd30 : D ≤ 30 := by unfold Disc at hD; omega
  obtain ⟨ha,hb,_,_⟩ := small_bounds hr (by omega)
  have hp := hr.pos
  have hab := hr.ab
  have hbc := hr.bc
  have hbb : P.a*P.b*P.b ≤ 4*D := by
    have h1 : 0 ≤ P.a*P.b := mul_nonneg (by omega) (by omega)
    rw [← hd]
    exact (mul_le_mul_of_nonneg_left hbc h1).trans (determinant_bound hr)
  have ha' := through_at ok (by omega) ha
  simp only [beq_iff_eq,Bool.or_eq_true] at ha'
  have hb' := through_at (ha'.resolve_left (by omega)) (by omega) hb
  simp only [decide_eq_true_eq,Bool.or_eq_true] at hb'
  have hf := through_at (hb'.resolve_left (by omega)) hr.fn (by have := hr.fb; omega)
  have hg := through_at hf hr.gn (by have := hr.ga; omega)
  have hh := through_at hg (t:=P.h+P.a/2)
    (by have := hr.ah; omega) (by have := hr.ha; omega)
  rw [add_sub_cancel_right,← hd,make_eq hr,hd] at hh
  have hv : P.b ≤ P.c ∧ 2*(P.f+P.g-P.h) ≤ P.a+P.b ∧ det P = D :=
    ⟨hr.bc,hr.sum,hd⟩
  simp only [check_one,decide_eq_true hv,passes_of hm,Bool.not_true,Bool.false_or,
    decide_eq_true_eq] at hh
  obtain ⟨a,b,c,f,g,h⟩ := hh
  refine Gram.ext a b c (f.trans ?_) (g.trans ?_) (h.trans ?_)
  all_goals unfold model; split_ifs <;> rfl

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
theorem represent {P : Gram} {D : ℤ} (hD : Disc D)
    (hp : Pos P) (hd : det P = D) (hm : Mark D P) (u : Point) :
    ∃ v, value P u = value (model D) v := by
  obtain ⟨Q,hq,hr⟩ := reduction hp
  have he := classified hD hr (hq.disc.trans hd) (mark_goes hq hm)
  obtain ⟨T,hT⟩ := hq.transport
  exact ⟨T u,by rw [← he]; exact (hT u u).symm⟩

end Octahedral.Mordell

-- Extension/SmallLocal.lean
/-
Local restrictions for the three small forms. If the value vanishes
modulo an anisotropic odd prime, each coefficient times its coordinate
vanishes as well. The value modulo p² then depends only on coordinates
modulo p. This permits a small kernel check at both odd primes.
-/
namespace Octahedral.Mordell

open Transfer

set_option maxHeartbeats 2400000 in
def base (D : ℕ) : Triple :=
  if D = 3 then (1,1,3) else if D = 10 then (1,2,5) else (1,3,10)

set_option maxHeartbeats 2400000 in
def Domain (D : ℕ) := D = 3 ∨ D = 10 ∨ D = 30

set_option maxHeartbeats 2400000 in
def oddOK (D n : ℕ) : Prop :=
  (D = 10 ∨ n%3 ≠ 0 ∨ n%9 = 3) ∧
  (D = 3 ∨ n%5 ≠ 0 ∨ (D = 10 ∧ (n%25 = 5 ∨ n%25 = 20)) ∨
    (D = 30 ∧ (n%25 = 10 ∨ n%25 = 15)))

set_option maxHeartbeats 2400000 in
def allowed (D n : ℕ) : Prop :=
  n%4 ≠ 0 ∧ oddOK D n ∧ (D = 30 → n%16 ≠ 2)

set_option maxHeartbeats 2400000 in
def check_odd (f : Triple) (p : ℕ) (take : ℕ → Bool) : Bool :=
  grid p fun x y z =>
    let n := val f x y z
    decide (n%p ≠ 0) ||
      (decide (p ∣ f.1*x ∧ p ∣ f.2.1*y ∧ p ∣ f.2.2*z) &&
       (if n%(p^2) == 0 then decide (x=0 ∧ y=0 ∧ z=0) else take (n%(p^2))))

set_option maxHeartbeats 2400000 in
theorem digit {a p x : ℕ} (hd : p ∣ a*(x%p)) :
    a*(x%p)^2 ≡ a*x^2 [MOD p^2] := by
  obtain ⟨w,hw⟩ := hd
  have aux (r k : ℕ) (h : a*r = p*w) : a*r^2 ≡ a*(r+p*k)^2 [MOD p^2] := by
    rw [show a*(r+p*k)^2 = a*r^2+p^2*(2*w*k+a*k^2) by
      linear_combination 2*p*k*h]
    simp [Nat.ModEq,Nat.add_mul_mod_self_left]
  simpa only [Nat.mod_add_div] using aux (x%p) (x/p) hw

set_option maxHeartbeats 2400000 in
theorem check_odd_sound {f : Triple} {p : ℕ} {take : ℕ → Bool} (hp : 0 < p)
    (ok : check_odd f p take) (x y z : ℕ) (h : val f x y z % p = 0) :
    (val f x y z % p^2 = 0 → p ∣ x ∧ p ∣ y ∧ p ∣ z) ∧
    (val f x y z % p^2 ≠ 0 → take (val f x y z % p^2)) := by
  have hi := grid_at ok hp x y z
  have hv : val f (x%p) (y%p) (z%p) % p = 0 :=
    Eq.trans (valPeriod f x y z (dvd_pow_self _ (by decide)) (dvd_mul_left _ _)) h
  simp only [hv,ne_eq,not_true_eq_false,decide_false,Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq] at hi
  obtain ⟨⟨hx,hy,hz⟩,hi⟩ := hi
  have e : val f (x%p) (y%p) (z%p) % p^2 = val f x y z % p^2 :=
    ((digit hx).add (digit hy)).add (digit hz)
  rw [e] at hi
  split at hi
  · rename_i h0
    simp only [beq_iff_eq] at h0
    simp only [decide_eq_true_eq] at hi
    exact ⟨fun _ => ⟨Nat.dvd_of_mod_eq_zero hi.1,Nat.dvd_of_mod_eq_zero hi.2.1,
      Nat.dvd_of_mod_eq_zero hi.2.2⟩,fun h' => (h' h0).elim⟩
  · rename_i h0
    simp only [beq_iff_eq] at h0
    exact ⟨fun h' => (h0 h').elim,fun _ => hi⟩

set_option maxHeartbeats 2400000 in
def guard3 (n : ℕ) := decide (n = 3)
set_option maxHeartbeats 2400000 in
def guard5 (D n : ℕ) :=
  decide ((D = 10 ∧ (n = 5 ∨ n = 20)) ∨ (D = 30 ∧ (n = 10 ∨ n = 15)))

set_option maxHeartbeats 2400000 in
theorem at3 {D : ℕ} (h : Domain D) (hD : D ≠ 10) :
    check_odd (base D) 3 guard3 = true := by
  rcases h with rfl|rfl|rfl
  · decide +kernel
  · contradiction
  · decide +kernel

set_option maxHeartbeats 2400000 in
theorem at5 {D : ℕ} (h : Domain D) (hD : D ≠ 3) :
    check_odd (base D) 5 (guard5 D) = true := by
  rcases h with rfl|rfl|rfl
  · contradiction
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 2400000 in
theorem at2 (x y z : ℕ) :
    val (base 30) x y z % 16 ≠ 2 ∧
    (val (base 30) x y z % 8 = 0 → 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z) := by
  have h : grid 8 (fun a b c => decide
    (val (base 30) a b c % 16 ≠ 2 ∧
     (val (base 30) a b c % 8 = 0 → 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c))) := by decide +kernel
  have hr := of_decide_eq_true (grid_at h (by decide) x y z)
  have e := valPeriod (base 30) x y z (m:=16) (p:=8) (by decide) (by decide)
  have e' := e.of_dvd (show 8 ∣ 16 by decide)
  unfold Nat.ModEq at e e'
  rw [e,e'] at hr
  omega

end Octahedral.Mordell

-- Extension/SmallScale.lean
/-
Removal of powers of 3² and 5² by forced divisibility, followed by
powers of 4. At determinant 30 the forced divisibility by 2 is used
only on multiples of 8. When n is 4 modulo 8 the quotient is odd.
-/
namespace Octahedral.Mordell

open Transfer

set_option maxHeartbeats 2400000 in
theorem take_odd {f : Triple} {n p : ℕ} {take : ℕ → Bool} (hp : 0 < p)
    (ok : check_odd f p take) (loc : Local f n) (h : n%p = 0) (h' : n%p^2 ≠ 0) :
    take (n%p^2) = true := by
  obtain ⟨x,y,z,e⟩ := loc (p^2) (by positivity)
  have e' : val f x y z % p = 0 := Eq.trans (e.of_dvd (dvd_pow_self _ (by decide))) h
  have he : val f x y z % p^2 = n % p^2 := e
  have r := (check_odd_sound hp ok x y z e').2
  rw [he] at r
  exact r h'

set_option maxHeartbeats 2400000 in
theorem get_odd {D n : ℕ} (d : Domain D) (h : Local (base D) n)
    (h3 : D ≠ 10 → n%9 ≠ 0) (h5 : D ≠ 3 → n%25 ≠ 0) : oddOK D n := by
  constructor
  · by_cases h' : D = 10
    · exact Or.inl h'
    by_cases hn : n%3 = 0
    · exact .inr (.inr (of_decide_eq_true (take_odd (by decide) (at3 d h') h hn (h3 h'))))
    exact .inr (.inl hn)
  · by_cases h' : D = 3
    · exact Or.inl h'
    by_cases hn : n%5 = 0
    · exact .inr (.inr (of_decide_eq_true (take_odd (by decide) (at5 d h') h hn (h5 h'))))
    exact .inr (.inl hn)

set_option maxHeartbeats 2400000 in
theorem scale_val (f : Triple) (p x y z : ℕ) :
    val f (p*x) (p*y) (p*z) = p^2 * val f x y z := by unfold val; ring

set_option maxHeartbeats 2400000 in
theorem scale_result {f : Triple} {n : ℕ} (p : ℕ) (h : Represented f n) :
    Represented f (p^2*n) := by
  obtain ⟨x,y,z,rfl⟩ := h
  exact ⟨p*x,p*y,p*z,(scale_val _ _ _ _ _).symm⟩

set_option maxHeartbeats 2400000 in
theorem divide_local {f : Triple} {n p k : ℕ} (hp : 0 < p) (hk : 0 < k)
    (h : Local f (p^2*n)) (hn : p^2*n % k = 0)
    (force : ∀ x y z, val f x y z % k = 0 → p ∣ x ∧ p ∣ y ∧ p ∣ z) :
    Local f n := by
  intro m hm
  obtain ⟨x,y,z,e⟩ := h (k*(p^2*m)) (by positivity)
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩⟩ := force x y z (Eq.trans (e.of_dvd (dvd_mul_right _ _)) hn)
  have h1 : val f (p*u) (p*v) (p*w) ≡ p^2*n [MOD p^2*m] := e.of_dvd (dvd_mul_left _ _)
  rw [scale_val] at h1
  exact ⟨u,v,w,Nat.ModEq.mul_left_cancel' (by positivity) h1⟩

set_option maxHeartbeats 2400000 in
theorem divide_odd {f : Triple} {n p : ℕ} {take : ℕ → Bool} (hp : 0 < p)
    (ok : check_odd f p take) (h : Local f (p^2*n)) : Local f n := by
  apply divide_local hp (k:=p^2) (by positivity) h (Nat.mul_mod_right _ _)
  intro x y z he
  have hd : val f x y z % p = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_pow_self _ (by decide)) (Nat.dvd_of_mod_eq_zero he))
  exact (check_odd_sound hp ok _ _ _ hd).1 he

set_option maxHeartbeats 2400000 in
theorem odd_div4 {D n : ℕ} (h : oddOK D (4*n)) : oddOK D n := by
  unfold oddOK at *
  omega

set_option maxHeartbeats 2400000 in
def PrimitiveResult (D : ℕ) : Prop := ∀ n, allowed D n → Represented (base D) n

set_option maxHeartbeats 2400000 in
theorem strip_four {D : ℕ} (sol : PrimitiveResult D)
    (n : ℕ) (hn : 0 < n) (h : oddOK D n)
    (h30 : D = 30 → n%2 = 0 → Local (base D) n) : Represented (base D) n := by
  by_cases h4 : n%4 = 0
  · obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero h4
    refine scale_result 2 (strip_four sol k (by omega) (odd_div4 h) ?_)
    intro hd hk
    subst D
    exact divide_local (p:=2) (k:=8) (by decide) (by decide) (h30 rfl (by omega))
      (by norm_num; omega) (fun x y z => (at2 x y z).2)
  refine sol n ⟨h4,h,?_⟩
  intro hd he
  subst D
  obtain ⟨x,y,z,e⟩ := h30 rfl (by omega) 16 (by decide)
  exact (at2 x y z).1 (Eq.trans e he)
termination_by n
decreasing_by omega

set_option maxHeartbeats 2400000 in
theorem strip_odd {D : ℕ} (d : Domain D) (sol : PrimitiveResult D)
    (n : ℕ) (h : Local (base D) n) : Represented (base D) n := by
  by_cases hz : n = 0
  · exact ⟨0,0,0,by simp [val,hz]⟩
  by_cases h3 : D ≠ 10 ∧ n%9 = 0
  · obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero h3.2
    exact scale_result 3 (strip_odd d sol k (divide_odd (by decide) (at3 d h3.1) h))
  by_cases h5 : D ≠ 3 ∧ n%25 = 0
  · obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero h5.2
    exact scale_result 5 (strip_odd d sol k (divide_odd (by decide) (at5 d h5.1) h))
  exact strip_four sol n (by omega) (get_odd d h (fun a b => h3 ⟨a,b⟩)
    (fun a b => h5 ⟨a,b⟩)) (fun _ _ => h)
termination_by n
decreasing_by all_goals omega

set_option maxHeartbeats 2400000 in
theorem regular_of_primitive {D : ℕ} (d : Domain D) (sol : PrimitiveResult D) :
    Regular (base D) := fun n h => strip_odd d sol n h

end Octahedral.Mordell

-- Extension/SmallMatrix.lean
/-
Mordell's construction with a variable common divisor. Write
n = s r t and D = s l. Choose a prime p and integers a,b,c satisfying
a r t = p + s and c p = l + r t b². The resulting ternary matrix
has determinant D, first diagonal entry n and leading minor s p.
-/
namespace Octahedral.Mordell

open Transfer Binary

set_option maxHeartbeats 2400000 in
def matrix (s r t a b c : ℤ) : Gram := ⟨s*r*t,a,c,b,0,s⟩

section Construction

variable {s r t l p a b c : ℤ}

set_option maxHeartbeats 2400000 in
theorem matrix_det (ha : a*r*t = p+s) (hc : c*p = l+r*t*b^2) :
    det (matrix s r t a b c) = s*l := by
  simp only [matrix,det]
  linear_combination s*c*ha + s*hc

set_option maxHeartbeats 2400000 in
theorem matrix_pos (hs : 0 < s) (hr : 0 < r) (ht : 0 < t) (hl : 0 < l)
    (hp : 0 < p) (ha : a*r*t = p+s) (hc : c*p = l+r*t*b^2) :
    Pos (matrix s r t a b c) := by
  intro u hu
  have e : r*t*p * value (matrix s r t a b c) u =
      s*p*(r*t*u.x+u.y)^2 + (p*u.y+r*t*b*u.z)^2 + r*t*l*u.z^2 := by
    simp only [matrix,value,bi]
    linear_combination p*u.y^2*ha + r*t*u.z^2*hc
  have hn : 0 ≤ s*p*(r*t*u.x+u.y)^2 := by positivity
  have hm : 0 ≤ (p*u.y+r*t*b*u.z)^2 := sq_nonneg _
  have hk : 0 ≤ r*t*l*u.z^2 := by positivity
  by_contra! h
  have h0 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r*t*p by positivity) h
  rw [e] at h0
  have hz : u.z = 0 := by
    have h' : r*t*l*u.z^2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h').resolve_left (by positivity))
  have hy : u.y = 0 := by
    have h' : (p*u.y+r*t*b*u.z)^2 = 0 := by linarith
    simpa [hz,hp.ne'] using sq_eq_zero_iff.mp h'
  have hx : u.x = 0 := by
    have h' : s*p*(r*t*u.x+u.y)^2 = 0 := by linarith
    have := sq_eq_zero_iff.mp ((mul_eq_zero.mp h').resolve_left (by positivity))
    simpa [hy,hr.ne',ht.ne'] using this
  exact hu (Point.ext hx hy hz)

set_option maxHeartbeats 2400000 in
theorem first_minor (ha : a*r*t = p+s) (b c : ℤ) :
    minor (matrix s r t a b c) e₁ e₂ = s*p := by
  simp only [minor,matrix,e₁,e₂,bi,value]
  linear_combination s*ha

set_option maxHeartbeats 2400000 in
theorem last_minor (ha : a*r*t = p+s) (hc : c*p = l+r*t*b^2) :
    r*t*minor (matrix s r t a b c) e₂ e₃ = l+s*c := by
  simp only [minor,matrix,e₂,e₃,bi,value]
  linear_combination c*ha + hc

end Construction

set_option maxHeartbeats 2400000 in
theorem to_base {D n : ℕ} (hd : Domain D) {P : Gram} (hp : Pos P)
    (he : det P = D) (hm : Mark D P) (h : value P e₁ = n) : Represented (base D) n := by
  have d : Disc D := by unfold Domain at hd; unfold Disc; omega
  obtain ⟨v,hv⟩ := represent d hp he hm e₁
  rw [h] at hv
  rcases hd with rfl|rfl|rfl
  · apply signed (a:=1) (b:=1) (c:=3) v.x v.y v.z
    rw [hv]
    norm_num [value,model,bi]
    ring
  · apply signed (a:=1) (b:=2) (c:=5) v.x v.y v.z
    rw [hv]
    norm_num [value,model,bi]
    ring
  · apply signed (a:=1) (b:=3) (c:=10) v.x v.y v.z
    rw [hv]
    norm_num [value,model,bi]
    ring

end Octahedral.Mordell

-- Extension/SmallMarkers.lean
/-
Finite marker tests for the constructed Gram matrices. When q divides s
we use the trailing minor, checking every possible residue compatible with
r t times that minor being l modulo q. Otherwise the leading minor suffices.
-/
namespace Octahedral.Mordell

set_option maxHeartbeats 2400000 in
def period (D : ℕ) : ℕ := if D = 3 then 24 else if D = 10 then 80 else 240

set_option maxHeartbeats 2400000 in
def wanted (q : ℕ) (z : ℤ) : Bool :=
  if q == 3 then z == 1 else z == 2 || z == 3

set_option maxHeartbeats 2400000 in
def tag (q s r l i u : ℕ) : Bool :=
  wanted q (((s:ℤ)*u)%q) ||
  (s%q == 0 && (List.range q).all (fun z =>
    !((((r:ℤ)*i)*z)%q == (l:ℤ)%q) || wanted q z))

set_option maxHeartbeats 2400000 in
def markers (D s r l i u : ℕ) : Bool :=
  (if D == 10 then decide ((s*r*i)%2 = 1 ∨ (u+s)%(2*r) ≠ 0)
   else tag 3 s r l i u) &&
  (D == 3 || tag 5 s r l i u)

set_option maxHeartbeats 2400000 in
theorem tag_sound {q s r l i u t p : ℕ} (hq : 0 < q)
    (h : tag q s r l i u) (ht : i ≡ t [MOD q]) (hp : u ≡ p [MOD q])
    {a b c : ℤ} (ha : a*r*t = p+(s:ℤ)) (hc : c*p = l+(r:ℤ)*t*b^2) :
    ∃ x y, wanted q (minor (matrix s r t a b c) x y % q) = true := by
  simp only [tag,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  rcases h with h|⟨hs,h⟩
  · refine ⟨e₁,e₂,?_⟩
    have hu := (Int.natCast_modEq_iff.mpr hp).mul_left (s:ℤ)
    unfold Int.ModEq at hu
    rwa [first_minor ha,← hu]
  let z := minor (matrix s r t a b c) e₂ e₃
  have hEq : (r:ℤ)*t*z = (l:ℤ)+s*c := last_minor ha hc
  have hq' : 0 < (q:ℤ) := by omega
  have hn := Int.emod_nonneg z hq'.ne'
  have hlt := Int.emod_lt_of_pos z hq'
  have hz := h (z%q).toNat (List.mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg hn] at hz
  have e : (r:ℤ)*i*(z%q) ≡ (l:ℤ) [ZMOD (q:ℤ)] := by
    apply (((Int.natCast_modEq_iff.mpr ht).mul_left (r:ℤ)).mul (Int.mod_modEq z q)).trans
    rw [hEq]
    have hs' := Int.natCast_modEq_iff.mpr (show s ≡ 0 [MOD q] from hs)
    simpa using ((hs'.mul_right c).add_left (l:ℤ))
  unfold Int.ModEq at e
  refine ⟨e₂,e₃,?_⟩
  simpa [e] using hz

set_option maxHeartbeats 2400000 in
theorem mark_two {s r t i u p : ℕ} (ht : i ≡ t [MOD 2]) (hp : u ≡ p [MOD 2*r])
    (h : (s*r*i)%2 = 1 ∨ (u+s)%(2*r) ≠ 0)
    {a : ℤ} (ha : a*r*t = p+(s:ℤ)) (b c : ℤ) :
    ∃ v, value (matrix s r t a b c) v % 2 = 1 := by
  rcases h with h|h
  · have e : (s*r*t)%2 = 1 := Eq.trans (ht.mul_left (s*r)).symm h
    refine ⟨e₁,?_⟩
    simpa [matrix,value,e₁,bi] using congrArg (Nat.cast (R:=ℤ)) e
  · have h0 : ¬ (2*r:ℕ) ∣ p+s := by
      intro he
      exact h (Eq.trans (hp.add_right s) (Nat.mod_eq_zero_of_dvd he))
    have h1 : a%2 = 1 := by
      by_contra! hn
      obtain ⟨k,hk⟩ := Int.dvd_iff_emod_eq_zero.mpr (show a%2 = 0 by omega)
      apply h0
      have he : (2*(r:ℤ)) ∣ p+(s:ℤ) := ⟨k*t,by rw [← ha,hk]; ring⟩
      exact_mod_cast he
    exact ⟨e₂,by simpa [matrix,value,e₂,bi] using h1⟩

set_option maxHeartbeats 2400000 in
theorem markers_sound {D s r l t u p : ℕ} (hd : Domain D)
    (hr : r = 1 ∨ r = 2) (h : markers D s r l (t%period D) u)
    (hp : u ≡ p [MOD period D]) {a b c : ℤ}
    (ha : a*r*t = p+(s:ℤ)) (hc : c*p = l+(r:ℤ)*t*b^2) :
    Mark D (matrix s r t a b c) := by
  unfold markers at h
  rw [Bool.and_eq_true] at h
  have ht := Nat.mod_modEq t (period D)
  constructor
  · intro he
    have he' : D = 10 := by omega
    subst D
    have h0 : 2*r ∣ period 10 := by rcases hr with rfl|rfl <;> decide
    exact mark_two (ht.of_dvd (by decide)) (hp.of_dvd h0)
      (by simpa using h.1) ha b c
  · intro he
    have he' : D ≠ 10 := by omega
    have h0 : 3 ∣ period D := by rcases hd with rfl|rfl|rfl <;> first | contradiction | decide
    have h3 : tag 3 s r l (t%period D) u := by simpa [he'] using h.1
    obtain ⟨x,y,hxy⟩ := tag_sound (by decide) h3 (ht.of_dvd h0) (hp.of_dvd h0) ha hc
    exact ⟨x,y,by simpa [wanted] using hxy⟩
  · intro he
    have he' : D ≠ 3 := by omega
    have h0 : 5 ∣ period D := by rcases hd with rfl|rfl|rfl <;> first | contradiction | decide
    have h5 : tag 5 s r l (t%period D) u := by simpa [he'] using h.2
    obtain ⟨x,y,hxy⟩ := tag_sound (by decide) h5 (ht.of_dvd h0) (hp.of_dvd h0) ha hc
    exact ⟨x,y,by simpa [wanted] using hxy⟩

end Octahedral.Mordell

-- Extension/ThreeSquaresLib/Minkowski.lean
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-
# A small value of a positive definite ternary form

`exists_qf_lt_two`: a positive definite integral ternary quadratic form of determinant at most `2`
takes a value smaller than `2` at a nonzero integer vector. The ellipsoid `{q < 2}` is the preimage
of a Euclidean ball under the linear map of the `LDLᵀ` decomposition of the form, so its volume is
`(4/3) π 2^{3/2} / √det ≥ 8π/3 > 8`, and Minkowski's convex body theorem applies to `ℤ³`.
-/

namespace ThreeSquares

open MeasureTheory Matrix Real

/- The quadratic form `xᵀ A x` of an integer matrix. -/
def qf (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) : ℤ := x ⬝ᵥ (A *ᵥ x)

theorem symm_entries {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) :
    A 1 0 = A 0 1 ∧ A 2 0 = A 0 2 ∧ A 2 1 = A 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun (congrFun hA 0) 1; simpa [transpose_apply] using this
  · have := congrFun (congrFun hA 0) 2; simpa [transpose_apply] using this
  · have := congrFun (congrFun hA 1) 2; simpa [transpose_apply] using this

theorem qf_expand {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x : Fin 3 → ℤ) :
    qf A x = A 0 0 * x 0 ^ 2 + A 1 1 * x 1 ^ 2 + A 2 2 * x 2 ^ 2 + 2 * A 0 1 * x 0 * x 1 +
      2 * A 0 2 * x 0 * x 2 + 2 * A 1 2 * x 1 * x 2 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp only [qf, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

theorem det_expand {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) :
    A.det = A 0 0 * A 1 1 * A 2 2 + 2 * A 0 1 * A 0 2 * A 1 2 - A 0 0 * A 1 2 ^ 2 -
      A 0 1 ^ 2 * A 2 2 - A 0 2 ^ 2 * A 1 1 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  rw [det_fin_three, h10, h20, h21]
  ring

/- The real quadratic form with the coefficients of `A`. -/
def qr (A : Matrix (Fin 3) (Fin 3) ℤ) (y : Fin 3 → ℝ) : ℝ :=
  (A 0 0 : ℝ) * y 0 ^ 2 + (A 1 1 : ℝ) * y 1 ^ 2 + (A 2 2 : ℝ) * y 2 ^ 2 +
    2 * (A 0 1 : ℝ) * y 0 * y 1 + 2 * (A 0 2 : ℝ) * y 0 * y 2 + 2 * (A 1 2 : ℝ) * y 1 * y 2

theorem qr_intCast {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x : Fin 3 → ℤ) :
    qr A (fun i => (x i : ℝ)) = (qf A x : ℝ) := by
  rw [qf_expand hA]
  simp only [qr]
  push_cast
  ring

theorem qr_neg (A : Matrix (Fin 3) (Fin 3) ℤ) (y : Fin 3 → ℝ) : qr A (-y) = qr A y := by
  simp only [qr, Pi.neg_apply]
  ring

/- The leading minors of a positive definite integral form are positive. -/
theorem minors_pos {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) :
    0 < A 0 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 ^ 2 := by
  have h1 := hpos ![1, 0, 0] (by intro h; have := congrFun h 0; simp at this)
  rw [qf_expand hA] at h1
  simp at h1
  refine ⟨h1, ?_⟩
  have h2 := hpos ![-A 0 1, A 0 0, 0] (by
    intro h; have := congrFun h 1; simp at this; omega)
  rw [qf_expand hA] at h2
  simp at h2
  have key : 0 < A 0 0 * (A 0 0 * A 1 1 - A 0 1 ^ 2) := by nlinarith
  exact pos_of_mul_pos_right key h1.le

set_option maxHeartbeats 4000000 in
-- the `LDLᵀ` identity and the volume computation exceed the default heartbeat budget
/- **A small value.** A positive definite integral ternary form of determinant at most `2` takes a
value smaller than `2` at a nonzero integer vector. -/
theorem exists_qf_lt_two {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) (hdet : 0 < A.det) (hdet2 : A.det ≤ 2) :
    ∃ x : Fin 3 → ℤ, x ≠ 0 ∧ qf A x < 2 := by
  obtain ⟨ha0, hM0⟩ := minors_pos hA hpos
  rw [det_expand hA] at hdet hdet2
  have ha : (0 : ℝ) < (A 0 0 : ℝ) := by exact_mod_cast ha0
  have hM : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) ^ 2 := by exact_mod_cast hM0
  have hD : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) * (A 2 2 : ℝ) +
      2 * (A 0 1 : ℝ) * (A 0 2 : ℝ) * (A 1 2 : ℝ) - (A 0 0 : ℝ) * (A 1 2 : ℝ) ^ 2 -
      (A 0 1 : ℝ) ^ 2 * (A 2 2 : ℝ) - (A 0 2 : ℝ) ^ 2 * (A 1 1 : ℝ) := by exact_mod_cast hdet
  have hD2 : (A 0 0 : ℝ) * (A 1 1 : ℝ) * (A 2 2 : ℝ) +
      2 * (A 0 1 : ℝ) * (A 0 2 : ℝ) * (A 1 2 : ℝ) - (A 0 0 : ℝ) * (A 1 2 : ℝ) ^ 2 -
      (A 0 1 : ℝ) ^ 2 * (A 2 2 : ℝ) - (A 0 2 : ℝ) ^ 2 * (A 1 1 : ℝ) ≤ 2 := by exact_mod_cast hdet2
  set a : ℝ := (A 0 0 : ℝ) with ha_def
  set b : ℝ := (A 0 1 : ℝ) with hb_def
  set c : ℝ := (A 0 2 : ℝ) with hc_def
  set d : ℝ := (A 1 1 : ℝ) with hd_def
  set e : ℝ := (A 1 2 : ℝ) with he_def
  set f : ℝ := (A 2 2 : ℝ) with hf_def
  set M : ℝ := a * d - b ^ 2 with hM_def
  set D : ℝ := a * d * f + 2 * b * c * e - a * e ^ 2 - b ^ 2 * f - c ^ 2 * d with hD_def
  -- the `LDLᵀ` decomposition
  have hldl : ∀ y : Fin 3 → ℝ, qr A y = a * (y 0 + b / a * y 1 + c / a * y 2) ^ 2 +
      M / a * (y 1 + (a * e - b * c) / M * y 2) ^ 2 + D / M * y 2 ^ 2 := by
    intro y
    simp only [qr]
    rw [← ha_def, ← hb_def, ← hc_def, ← hd_def, ← he_def, ← hf_def]
    field_simp
    rw [hM_def, hD_def]
    ring
  have hqr_nonneg : ∀ y, 0 ≤ qr A y := by
    intro y
    rw [hldl]
    have h1 : 0 ≤ M / a := div_nonneg hM.le ha.le
    have h2 : 0 ≤ D / M := div_nonneg hD.le hM.le
    positivity
  -- the linear map
  set s₁ := Real.sqrt a
  set s₂ := Real.sqrt (M / a)
  set s₃ := Real.sqrt (D / M)
  have hs₁ : s₁ ^ 2 = a := Real.sq_sqrt ha.le
  have hs₂ : s₂ ^ 2 = M / a := Real.sq_sqrt (div_nonneg hM.le ha.le)
  have hs₃ : s₃ ^ 2 = D / M := Real.sq_sqrt (div_nonneg hD.le hM.le)
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    !![s₁, s₁ * (b / a), s₁ * (c / a); 0, s₂, s₂ * ((a * e - b * c) / M); 0, 0, s₃]
  have hT : ∀ y : Fin 3 → ℝ, ∑ i, (T *ᵥ y) i ^ 2 = qr A y := by
    intro y
    rw [hldl]
    have hsum : ∑ i, (T *ᵥ y) i ^ 2 = s₁ ^ 2 * (y 0 + b / a * y 1 + c / a * y 2) ^ 2 +
        s₂ ^ 2 * (y 1 + (a * e - b * c) / M * y 2) ^ 2 + s₃ ^ 2 * y 2 ^ 2 := by
      simp [T, mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hsum, hs₁, hs₂, hs₃]
  have hdetT : T.det = s₁ * s₂ * s₃ := by
    simp [T, det_fin_three]
  have hs_pos : 0 < s₁ * s₂ * s₃ := by
    have := Real.sqrt_pos.mpr ha
    have := Real.sqrt_pos.mpr (div_pos hM ha)
    have := Real.sqrt_pos.mpr (div_pos hD hM)
    positivity
  have hdetT_sq : (s₁ * s₂ * s₃) ^ 2 = D := by
    rw [mul_pow, mul_pow, hs₁, hs₂, hs₃]
    field_simp
  -- the convex body
  set S : Set (Fin 3 → ℝ) := {y | qr A y < 2} with hS
  set B : Set (Fin 3 → ℝ) := {z | (∑ i, |z i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) < Real.sqrt 2} with hB
  have hSB : S = (Matrix.toLin' T) ⁻¹' B := by
    ext y
    simp only [hS, hB, Set.mem_ofPred_eq, Set.mem_preimage, Matrix.toLin'_apply]
    have hsum : ∑ i, |(T *ᵥ y) i| ^ (2 : ℝ) = qr A y := by
      rw [← hT]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.rpow_two, sq_abs]
    rw [hsum, ← Real.sqrt_eq_rpow, Real.sqrt_lt_sqrt_iff (hqr_nonneg y)]
  have hvolB : volume B = ENNReal.ofReal (Real.sqrt 2 ^ 3 * (4 * π / 3)) := by
    rw [hB, MeasureTheory.volume_sum_rpow_lt (Fin 3) (by norm_num : (1 : ℝ) ≤ 2) (Real.sqrt 2)]
    simp only [Fintype.card_fin]
    have g1 : Real.Gamma (1 / 2 + 1) = Real.sqrt π / 2 := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    have g2 : Real.Gamma ((3 : ℕ) / 2 + 1) = 3 * Real.sqrt π / 4 := by
      rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), g1]
      ring
    rw [g1, g2, ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    have hpi0 : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    field_simp
    exact hpi
  have hdet0 : LinearMap.det (Matrix.toLin' T) ≠ 0 := by
    rw [LinearMap.det_toLin', hdetT]; exact hs_pos.ne'
  have hvolS : volume S = ENNReal.ofReal ((s₁ * s₂ * s₃)⁻¹ * (Real.sqrt 2 ^ 3 * (4 * π / 3))) := by
    rw [hSB, MeasureTheory.Measure.addHaar_preimage_linearMap _ hdet0, hvolB,
      LinearMap.det_toLin', hdetT, abs_of_pos (inv_pos.mpr hs_pos),
      ← ENNReal.ofReal_mul (inv_pos.mpr hs_pos).le]
  -- the volume exceeds `8`
  have hbig : (8 : ℝ) < (s₁ * s₂ * s₃)⁻¹ * (Real.sqrt 2 ^ 3 * (4 * π / 3)) := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hle : s₁ * s₂ * s₃ ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq hs_pos.le, hdetT_sq]
      exact Real.sqrt_le_sqrt hD2
    rw [inv_mul_eq_div, lt_div_iff₀ hs_pos]
    have hpi := Real.pi_gt_three
    calc 8 * (s₁ * s₂ * s₃) ≤ 8 * Real.sqrt 2 := by linarith
      _ < Real.sqrt 2 ^ 3 * (4 * π / 3) := by
        rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, h2]
        nlinarith
  -- Minkowski
  have hconv : Convex ℝ S := by
    have hcvx : ConvexOn ℝ Set.univ (qr A) := by
      refine ⟨convex_univ, fun y _ z _ s t hs ht hst => ?_⟩
      have key : s * qr A y + t * qr A z - qr A (s • y + t • z) = s * t * qr A (y - z) := by
        have ht' : t = 1 - s := by linarith
        subst ht'
        simp only [qr, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      have := hqr_nonneg (y - z)
      simp only [smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg hs ht) this]
    have := hcvx.convex_lt 2
    simpa [hS] using this
  have hsymm : ∀ y ∈ S, -y ∈ S := by
    intro y hy
    simp only [hS, Set.mem_ofPred_eq] at hy ⊢
    rwa [qr_neg]
  let L := (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hmemL : ∀ m : Fin 3 → ℤ, (fun i => (m i : ℝ)) ∈ L := fun m =>
    ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mpr (fun i => ⟨m i, by simp⟩)
  have hcoordL : ∀ x : L, ∀ i, ∃ m : ℤ, (m : ℝ) = (x : Fin 3 → ℝ) i := by
    intro x i
    obtain ⟨m, hm⟩ := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mp x.2 i
    exact ⟨m, by simpa [Pi.basisFun_repr] using hm⟩
  have : Countable L := by
    refine Function.Surjective.countable (f := fun m : Fin 3 → ℤ => (⟨_, hmemL m⟩ : L)) ?_
    intro x
    choose m hm using hcoordL x
    exact ⟨m, Subtype.ext (funext fun i => hm i)⟩
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have : Matrix.of (Pi.basisFun ℝ (Fin 3)) = 1 := by
      ext i j
      simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this, det_one, abs_one, ENNReal.ofReal_one]
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hF, Module.finrank_fin_fun, one_mul, hvolS]
    rw [show (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hbig
  obtain ⟨x, hx0, hxS⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund hsymm hconv hvol
  -- an integer vector
  choose m hm using hcoordL x
  refine ⟨m, ?_, ?_⟩
  · intro h0
    apply hx0
    ext i
    have := hm i
    rw [h0] at this
    simp only [Pi.zero_apply, Int.cast_zero] at this
    rw [← this]
    rfl
  · have hx : (x : Fin 3 → ℝ) = fun i => (m i : ℝ) := funext fun i => (hm i).symm
    have h := hxS
    simp only [hS, Set.mem_ofPred_eq] at h
    rw [hx, qr_intCast hA] at h
    exact_mod_cast h

end ThreeSquares

-- Extension/ThreeSquaresLib/Unimodular.lean
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-
# Positive definite unimodular ternary forms

`exists_eq_transpose_mul`: a positive definite integral ternary quadratic form of determinant `1` is
equivalent to `x² + y² + z²`, i.e. its matrix is `Pᵀ P` for an integer matrix `P`. A vector `v₁`
with `q(v₁) = 1` exists by `exists_qf_lt_two`; applied to the form `q(x) + B(v₁, x)²` (determinant
`2`) it gives `v₂` with `q(v₂) = 1` and `B(v₁, v₂) = 0`; the vector `w = adj(A) (v₁ × v₂)` completes
an orthonormal basis.
-/

namespace ThreeSquares

open Matrix

/- The bilinear form `xᵀ A y`. -/
def bf (A : Matrix (Fin 3) (Fin 3) ℤ) (x y : Fin 3 → ℤ) : ℤ := x ⬝ᵥ (A *ᵥ y)

/- The cross product. -/
def cr (u v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem bf_symm {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x y : Fin 3 → ℤ) :
    bf A x y = bf A y x := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp only [bf, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

theorem bf_self (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) : bf A x x = qf A x := rfl

theorem det_add_vecMulVec (A : Matrix (Fin 3) (Fin 3) ℤ) (c : Fin 3 → ℤ) :
    (A + vecMulVec c c).det = A.det + c ⬝ᵥ (adjugate A *ᵥ c) := by
  simp [det_fin_three, adjugate_fin_three, vecMulVec_apply, dotProduct, mulVec,
    Fin.sum_univ_three]
  ring

theorem cr_dot_left (u v : Fin 3 → ℤ) : u ⬝ᵥ cr u v = 0 := by
  simp [cr, dotProduct, Fin.sum_univ_three]
  ring

theorem cr_dot_right (u v : Fin 3 → ℤ) : v ⬝ᵥ cr u v = 0 := by
  simp [cr, dotProduct, Fin.sum_univ_three]
  ring

/- `(v₁ × v₂)ᵀ adj(A) (v₁ × v₂)` is the Gram determinant of `v₁, v₂`. -/
theorem cr_adj_cr {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (v₁ v₂ : Fin 3 → ℤ) :
    cr v₁ v₂ ⬝ᵥ (adjugate A *ᵥ cr v₁ v₂) = qf A v₁ * qf A v₂ - bf A v₁ v₂ ^ 2 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp [cr, qf, bf, adjugate_fin_three, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

/- `A (adj(A) u) = u` for `det A = 1`. -/
theorem mulVec_adjugate_mulVec {A : Matrix (Fin 3) (Fin 3) ℤ} (hdet : A.det = 1)
    (u : Fin 3 → ℤ) : A *ᵥ (adjugate A *ᵥ u) = u := by
  rw [mulVec_mulVec, mul_adjugate, hdet, one_smul, one_mulVec]

set_option maxHeartbeats 4000000 in
-- the construction of the orthonormal basis exceeds the default heartbeat budget
/- **Unimodular ternary forms.** A positive definite integral ternary form of determinant `1` has
matrix `Pᵀ P` for an integer matrix `P`. -/
theorem exists_eq_transpose_mul {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) (hdet : A.det = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, A = Pᵀ * P := by
  -- a vector of norm one
  obtain ⟨v₁, hv₁0, hv₁⟩ := exists_qf_lt_two hA hpos (by rw [hdet]; norm_num)
    (by rw [hdet]; norm_num)
  have hq₁ : qf A v₁ = 1 := by have := hpos v₁ hv₁0; omega
  -- a second one, orthogonal to the first
  set c := A *ᵥ v₁ with hc
  set A' := A + vecMulVec c c with hA'def
  have hA' : A'ᵀ = A' := by
    rw [hA'def, transpose_add, hA, transpose_vecMulVec]
  have hcx : ∀ x, c ⬝ᵥ x = bf A v₁ x := by
    intro x
    rw [hc, bf_symm hA, bf, dotProduct_comm]
  have hqA' : ∀ x, qf A' x = qf A x + (c ⬝ᵥ x) ^ 2 := by
    intro x
    simp [qf, hA'def, dotProduct, mulVec, vecMulVec_apply,
      Fin.sum_univ_three]
    ring
  have hposA' : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A' x := by
    intro x hx
    rw [hqA']
    have := hpos x hx
    positivity
  have hdetA' : A'.det = 2 := by
    rw [hA'def, det_add_vecMulVec, hdet, hc, mulVec_mulVec, adjugate_mul, hdet, one_smul,
      one_mulVec, dotProduct_comm, ← qf, hq₁]
    norm_num
  obtain ⟨v₂, hv₂0, hv₂⟩ := exists_qf_lt_two hA' hposA' (by rw [hdetA']; norm_num)
    (by rw [hdetA'])
  rw [hqA'] at hv₂
  have hq₂pos := hpos v₂ hv₂0
  set t := (c ⬝ᵥ v₂) ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have hq₂ : qf A v₂ = 1 := by omega
  have hb₁₂ : bf A v₁ v₂ = 0 := by
    have : t = 0 := by omega
    rw [ht] at this
    rw [← hcx]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  -- the third vector
  set u := cr v₁ v₂ with hu
  set w := adjugate A *ᵥ u with hw
  have hAw : A *ᵥ w = u := mulVec_adjugate_mulVec hdet u
  have hbw : ∀ v, bf A v w = v ⬝ᵥ u := by
    intro v; rw [bf, hAw]
  have hw₁ : bf A v₁ w = 0 := by rw [hbw, hu, cr_dot_left]
  have hw₂ : bf A v₂ w = 0 := by rw [hbw, hu, cr_dot_right]
  have hqw : qf A w = 1 := by
    rw [← bf_self, hbw, hw, dotProduct_comm, hu, cr_adj_cr hA, hq₁, hq₂, hb₁₂]
    norm_num
  -- the basis matrix
  let cols : Fin 3 → Fin 3 → ℤ := ![v₁, v₂, w]
  let V : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => cols j i
  have hentry : ∀ j k, (Vᵀ * A * V) j k = bf A (cols j) (cols k) := by
    intro j k
    simp only [V, bf, Matrix.mul_apply, transpose_apply, of_apply, dotProduct, mulVec,
      Fin.sum_univ_three]
    ring
  have hgram : Vᵀ * A * V = 1 := by
    ext j k
    rw [hentry]
    fin_cases j <;> fin_cases k <;>
      simp [cols, bf_self, hq₁, hq₂, hqw, hb₁₂, hw₁, hw₂, bf_symm hA v₂ v₁,
        bf_symm hA w v₁, bf_symm hA w v₂]
  have hdetV : V.det * V.det = 1 := by
    have := congrArg Matrix.det hgram
    rw [det_mul, det_mul, det_transpose, hdet, det_one, mul_one] at this
    exact this
  have hunit : IsUnit V.det := isUnit_iff_exists_inv.mpr ⟨V.det, hdetV⟩
  refine ⟨V⁻¹, ?_⟩
  have hVP : V * V⁻¹ = 1 := mul_nonsing_inv V hunit
  calc A = (V * V⁻¹)ᵀ * A * (V * V⁻¹) := by rw [hVP, transpose_one, Matrix.one_mul, Matrix.mul_one]
    _ = (V⁻¹)ᵀ * (Vᵀ * A * V) * V⁻¹ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (V⁻¹)ᵀ * V⁻¹ := by rw [hgram, Matrix.mul_one]

/- The diagonal entries of a positive definite integral ternary form of determinant `1` are sums
of three squares. -/
theorem sum_three_sq_of_unimodular {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) (hdet : A.det = 1) (k : Fin 3) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = A k k := by
  obtain ⟨P, hP⟩ := exists_eq_transpose_mul hA hpos hdet
  refine ⟨P 0 k, P 1 k, P 2 k, ?_⟩
  rw [hP, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [transpose_apply]
  ring

end ThreeSquares

-- Extension/ThreeSquaresLib/Construct.lean
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-
# A unimodular form representing `n`

`sum_three_sq_of_dvd`: if `a ≥ 1`, `d = a n − 1 > 0` and `d ∣ 1 + n b²`, then with
`c = (1 + n b²) / d` the matrix `[[a, b, 1], [b, c, 0], [1, 0, n]]` is positive definite of
determinant `1` (`a d q(x, y, z) = d (a x + b y + z)² + a y² + (b y − d z)²`), so its diagonal entry
`n` is a sum of three squares (`sum_three_sq_of_unimodular`).
-/

namespace ThreeSquares

open Matrix

set_option maxHeartbeats 4000000 in
-- the positivity argument for the explicit matrix exceeds the default heartbeat budget
theorem sum_three_sq_of_dvd (n : ℕ) {a b : ℤ} (ha : 0 < a) (hd : 0 < a * n - 1)
    (hdvd : a * n - 1 ∣ 1 + n * b ^ 2) : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  obtain ⟨c, hc⟩ := hdvd
  let A : Matrix (Fin 3) (Fin 3) ℤ := !![a, b, 1; b, c, 0; 1, 0, (n : ℤ)]
  have hA : Aᵀ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdet : A.det = 1 := by
    simp [A, det_fin_three]
    linear_combination -hc
  have hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x := by
    intro x hx
    rw [qf_expand hA]
    simp only [A, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
      cons_val_fin_one]
    set d := a * n - 1 with hd_def
    have key : a * d * (a * x 0 ^ 2 + c * x 1 ^ 2 + (n : ℤ) * x 2 ^ 2 + 2 * b * x 0 * x 1 +
        2 * 1 * x 0 * x 2 + 2 * 0 * x 1 * x 2) =
        d * (a * x 0 + b * x 1 + x 2) ^ 2 + a * x 1 ^ 2 + (b * x 1 - d * x 2) ^ 2 := by
      rw [hd_def] at hc ⊢
      linear_combination (-(a * x 1 ^ 2)) * hc
    by_contra hQ
    push Not at hQ
    have had : 0 < a * d := mul_pos ha hd
    have hS : d * (a * x 0 + b * x 1 + x 2) ^ 2 + a * x 1 ^ 2 + (b * x 1 - d * x 2) ^ 2 ≤ 0 := by
      rw [← key]
      exact mul_nonpos_of_nonneg_of_nonpos had.le hQ
    have t1 : 0 ≤ d * (a * x 0 + b * x 1 + x 2) ^ 2 := by positivity
    have t2 : 0 ≤ a * x 1 ^ 2 := by positivity
    have t3 : 0 ≤ (b * x 1 - d * x 2) ^ 2 := by positivity
    have e2 : a * x 1 ^ 2 = 0 := by linarith
    have e3 : (b * x 1 - d * x 2) ^ 2 = 0 := by linarith
    have e1 : d * (a * x 0 + b * x 1 + x 2) ^ 2 = 0 := by linarith
    have hx1 : x 1 = 0 := by
      rcases mul_eq_zero.mp e2 with h | h
      · exact absurd h ha.ne'
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    have hx2 : x 2 = 0 := by
      have h := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e3
      rw [hx1, mul_zero, zero_sub, neg_eq_zero] at h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hd.ne'
      · exact h
    have hx0 : x 0 = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · exact absurd h hd.ne'
      · have h' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
        rw [hx1, hx2, mul_zero, add_zero, add_zero] at h'
        rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' ha.ne'
        · exact h''
    apply hx
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
  obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_unimodular hA hpos hdet 2
  exact ⟨x, y, z, by rw [hxyz]; rfl⟩

end ThreeSquares

-- Extension/ThreeSquaresLib/Arith.lean
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-
# The parameters of the unimodular form

`exists_param`: for `n ≢ 0 (mod 4)` and `n ≢ 7 (mod 8)` there are `a ≥ 1` and `b` with
`a n − 1 > 0` and `a n − 1 ∣ 1 + n b²`. Take a prime `p` in a suitable residue class modulo `4n`
(Dirichlet's theorem, `Nat.forall_exists_prime_gt_and_zmodEq`) so that `n ∣ p + 1` (respectively
`n ∣ 2p + 1`) and `−n` is a square modulo `p` (quadratic reciprocity for the Jacobi symbol); then
`a n − 1 = p` (respectively `2p`).
-/

namespace ThreeSquares

/- `n` is a unit modulo a prime `p` when `n ∣ s p + 1`. -/
theorem natCast_ne_zero_of_dvd {n p : ℕ} (hp : p.Prime) {s : ℤ} (hs : (n : ℤ) ∣ s * p + 1) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have h1 : (p : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) p).mp (by exact_mod_cast h)
  have h2 : (p : ℤ) ∣ 1 := by
    have := dvd_trans h1 hs
    have h3 : (p : ℤ) ∣ s * p + 1 - s * p := dvd_sub this (dvd_mul_left _ _)
    simpa using h3
  have := Int.eq_one_of_dvd_one (by positivity) h2
  exact hp.one_lt.ne' (by exact_mod_cast this)

/- A square root of `−n⁻¹` modulo a prime `p` with `p ∤ n` and `J(−n | p) = 1`. -/
theorem exists_b_of_prime {n p : ℕ} (hp : p.Prime) (hn0 : (n : ZMod p) ≠ 0)
    (hJ : jacobiSym (-(n : ℤ)) p = 1) : ∃ b : ℤ, (p : ℤ) ∣ 1 + n * b ^ 2 := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  have hr' : r * r = -(n : ZMod p) := by rw [← hr]; push_cast; ring
  set t : ZMod p := r * (n : ZMod p)⁻¹
  have ht : 1 + (n : ZMod p) * t ^ 2 = 0 := by
    calc 1 + (n : ZMod p) * t ^ 2 = 1 + (r * r) * ((n : ZMod p) * (n : ZMod p)⁻¹) *
          (n : ZMod p)⁻¹ := by simp only [t]; ring
      _ = 0 := by rw [hr', mul_inv_cancel₀ hn0, mul_one, neg_mul, mul_inv_cancel₀ hn0]; ring
  refine ⟨(t.val : ℤ), ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id', id]
  exact ht

/- The parameters from a prime `p` with `n ∣ p + 1` and `J(−n | p) = 1`. -/
theorem param_of_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hnp : (n : ℤ) ∣ p + 1)
    (hJ : jacobiSym (-(n : ℤ)) p = 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨a, ha⟩ := hnp
  obtain ⟨b, hb⟩ := exists_b_of_prime hp
    (natCast_ne_zero_of_dvd hp (s := 1) ⟨a, by rw [one_mul]; exact ha⟩) hJ
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hapos : 0 < a := by
    by_contra h
    push Not at h
    have : (n : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le h
    linarith
  have hd : a * n - 1 = p := by linarith
  exact ⟨a, b, hapos, by rw [hd]; exact hp0, by rw [hd]; exact hb⟩

theorem prime_odd_of_mod_four {p : ℕ} (hp4 : p % 4 = 1) : Odd p :=
  Nat.odd_iff.mpr (by omega)

/- **Case `n ≡ 1 (mod 4)`.** -/
theorem param_one_mod_four {n : ℕ} (hn : n % 4 = 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  have hcop : IsCoprime (2 * ((4 * k + 1 : ℕ) : ℤ) - 1) ((4 * (4 * k + 1) : ℕ) : ℤ) :=
    ⟨2 * ((4 * k + 1 : ℕ) : ℤ) - 1, -(4 * (k : ℤ)), by push_cast; ring⟩
  obtain ⟨p, -, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  have hdvd : ((4 * (4 * k + 1) : ℕ) : ℤ) ∣ p - (2 * ((4 * k + 1 : ℕ) : ℤ) - 1) :=
    (Int.ModEq.dvd hpmod.symm)
  push_cast at hdvd
  have hnp : ((4 * k + 1 : ℕ) : ℤ) ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hdvd
    exact ⟨4 * m + 2, by push_cast; linarith⟩
  have hp4 : p % 4 = 1 := by
    obtain ⟨m, hm⟩ := hdvd
    have h' : (p : ℤ) = 8 * k + 1 + 4 * ((4 * k + 1) * m) := by linarith
    have : (p : ℤ) % 4 = 1 := by omega
    omega
  refine param_of_prime (by omega) hp hnp ?_
  rw [show -(((4 * k + 1 : ℕ) : ℤ)) = -1 * ((4 * k + 1 : ℕ) : ℤ) by ring, jacobiSym.mul_left,
    jacobiSym.at_neg_one (prime_odd_of_mod_four hp4), ZMod.χ₄_nat_one_mod_four hp4, one_mul,
    ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 (Nat.odd_iff.mpr (by omega))]
  have hmod : (p : ℤ) % ((4 * k + 1 : ℕ) : ℤ) = (-1) % ((4 * k + 1 : ℕ) : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    simpa using hnp
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four (by omega)]

/- **Case `n ≡ 2 (mod 4)`.** -/
theorem param_two_mod_four {n : ℕ} (hn : n % 4 = 2) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
  have hcop : IsCoprime (((4 * k + 2 : ℕ) : ℤ) - 1) ((4 * (4 * k + 2) : ℕ) : ℤ) :=
    ⟨((4 * k + 2 : ℕ) : ℤ) - 1, -(k : ℤ), by push_cast; ring⟩
  obtain ⟨p, -, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  have hdvd : ((4 * (4 * k + 2) : ℕ) : ℤ) ∣ p - (((4 * k + 2 : ℕ) : ℤ) - 1) :=
    (Int.ModEq.dvd hpmod.symm)
  push_cast at hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hnp : ((4 * k + 2 : ℕ) : ℤ) ∣ p + 1 := ⟨4 * m + 1, by push_cast; linarith⟩
  have hp8 : (p : ℤ) % 8 = (4 * k + 1) % 8 := by
    have h' : (p : ℤ) = 4 * k + 1 + 8 * ((2 * k + 1) * m) := by linarith
    omega
  have hp4 : p % 4 = 1 := by omega
  -- `n = 2 (2k + 1)`
  have hm' : ((2 * k + 1 : ℕ) : ℤ) ∣ p + 1 := by
    obtain ⟨t, ht⟩ := hnp
    exact ⟨2 * t, by push_cast at ht ⊢; linarith⟩
  refine param_of_prime (by omega) hp hnp ?_
  rw [show -(((4 * k + 2 : ℕ) : ℤ)) = -1 * (2 * ((2 * k + 1 : ℕ) : ℤ)) by push_cast; ring,
    jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one (prime_odd_of_mod_four hp4),
    ZMod.χ₄_nat_one_mod_four hp4, one_mul, jacobiSym.at_two (prime_odd_of_mod_four hp4),
    ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 (Nat.odd_iff.mpr (by omega))]
  have hmod : (p : ℤ) % ((2 * k + 1 : ℕ) : ℤ) = (-1) % ((2 * k + 1 : ℕ) : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    simpa using hm'
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h1 : p % 8 = 1 := by omega
    simp [h1, show p % 2 = 1 by omega, show (2 * (j + j) + 1) % 4 = 1 by omega]
  · have h5 : p % 8 = 5 := by omega
    simp [h5, show p % 2 = 1 by omega, show (2 * (2 * j + 1) + 1) % 4 = 3 by omega]

/- **Case `n ≡ 3 (mod 8)`.** -/
theorem param_three_mod_eight {n : ℕ} (hn : n % 8 = 3) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 8 * k + 3 := ⟨n / 8, by omega⟩
  have hcop : IsCoprime ((4 * k + 1 : ℕ) : ℤ) ((4 * (8 * k + 3) : ℕ) : ℤ) :=
    ⟨8 * (k : ℤ) + 1, -(k : ℤ), by push_cast; ring⟩
  obtain ⟨q, hq2, hq, hqmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2 (by omega) hcop
  have hdvd : ((4 * (8 * k + 3) : ℕ) : ℤ) ∣ q - ((4 * k + 1 : ℕ) : ℤ) :=
    (Int.ModEq.dvd hqmod.symm)
  push_cast at hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hq4 : q % 4 = 1 := by
    have h' : (q : ℤ) = 4 * k + 1 + 4 * ((8 * k + 3) * m) := by linarith
    have : (q : ℤ) % 4 = 1 := by omega
    omega
  have hnq : ((8 * k + 3 : ℕ) : ℤ) ∣ 2 * q + 1 := ⟨8 * m + 1, by push_cast; linarith⟩
  -- `J(−n | q) = 1`
  have hJ : jacobiSym (-(((8 * k + 3 : ℕ) : ℤ))) q = 1 := by
    have hn_odd : Odd (8 * k + 3) := Nat.odd_iff.mpr (by omega)
    rw [show -(((8 * k + 3 : ℕ) : ℤ)) = -1 * ((8 * k + 3 : ℕ) : ℤ) by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one (prime_odd_of_mod_four hq4), ZMod.χ₄_nat_one_mod_four hq4, one_mul,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hq4 hn_odd]
    have hmod : (q : ℤ) % ((8 * k + 3 : ℕ) : ℤ) =
        ((4 * k + 1 : ℕ) : ℤ) % ((8 * k + 3 : ℕ) : ℤ) := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨4 * m, by push_cast; linarith⟩
    rw [jacobiSym.mod_left' hmod]
    -- `J(2 | n) J((n − 1)/2 | n) = J(−1 | n)`
    have h2 : jacobiSym 2 (8 * k + 3) = -1 := by
      rw [jacobiSym.at_two hn_odd, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [show (8 * k + 3) % 2 = 1 by omega, show (8 * k + 3) % 8 = 3 by omega]
    have hm1 : jacobiSym (-1) (8 * k + 3) = -1 := by
      rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_three_mod_four (by omega)]
    have hprod : jacobiSym 2 (8 * k + 3) * jacobiSym ((4 * k + 1 : ℕ) : ℤ) (8 * k + 3) =
        jacobiSym (-1) (8 * k + 3) := by
      rw [← jacobiSym.mul_left]
      apply jacobiSym.mod_left'
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨1, by push_cast; ring⟩
    rw [h2, hm1] at hprod
    linarith
  -- a root modulo `q`, made odd
  obtain ⟨b₀, hb₀⟩ := exists_b_of_prime hq
    (natCast_ne_zero_of_dvd hq (s := 2) (by simpa [mul_comm] using hnq)) hJ
  have hq_odd : Odd (q : ℤ) := by
    have : Odd q := prime_odd_of_mod_four hq4
    exact_mod_cast this
  obtain ⟨b, hb_odd, hqb⟩ : ∃ b : ℤ, Odd b ∧ (q : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 := by
    rcases Int.even_or_odd b₀ with hb | hb
    · refine ⟨b₀ + q, hb.add_odd hq_odd, ?_⟩
      have : 1 + ((8 * k + 3 : ℕ) : ℤ) * (b₀ + q) ^ 2 =
          (1 + ((8 * k + 3 : ℕ) : ℤ) * b₀ ^ 2) + q * (((8 * k + 3 : ℕ) : ℤ) * (2 * b₀ + q)) := by
        ring
      rw [this]
      exact dvd_add hb₀ (dvd_mul_right _ _)
    · exact ⟨b₀, hb, hb₀⟩
  have hn_odd : Odd (((8 * k + 3 : ℕ) : ℤ)) := ⟨4 * k + 1, by push_cast; ring⟩
  have h2b : (2 : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 :=
    even_iff_two_dvd.mp (odd_one.add_odd (hn_odd.mul (hb_odd.pow)))
  have hcop2 : IsCoprime (2 : ℤ) q := by
    obtain ⟨j, hj⟩ := hq_odd
    exact ⟨-j, 1, by rw [hj]; ring⟩
  have h2q : (2 * q : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 := IsCoprime.mul_dvd hcop2 h2b hqb
  obtain ⟨a, ha⟩ := hnq
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hn0 : (0 : ℤ) < ((8 * k + 3 : ℕ) : ℤ) := by positivity
  have hapos : 0 < a := by
    by_contra h
    push Not at h
    have : ((8 * k + 3 : ℕ) : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le h
    linarith
  have hd : a * ((8 * k + 3 : ℕ) : ℤ) - 1 = 2 * q := by linarith
  exact ⟨a, b, hapos, by rw [hd]; positivity, by rw [hd]; exact h2q⟩

/- **The parameters.** For `n ≢ 0 (mod 4)` and `n ≢ 7 (mod 8)`. -/
theorem exists_param {n : ℕ} (hn4 : n % 4 ≠ 0) (hn8 : n % 8 ≠ 7) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  rcases (by omega : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 8 = 3) with h | h | h
  · exact param_one_mod_four h
  · exact param_two_mod_four h
  · exact param_three_mod_eight h

end ThreeSquares

-- Extension/AuxiliaryPrime.lean
/-
For each odd nonsquare modulus a Jacobi symbol of value −1 exists.
A second CRT and Dirichlet supply arbitrarily large auxiliary primes.
The congruence demanded of the prime is −1 modulo 8, or −1 modulo 24
in the third case. This extra size requirement shortens the norm descent.
-/
namespace Octahedral.Rotation

set_option maxHeartbeats 2500000 in
theorem jacobi_mod {a b n : ℕ} (h : a ≡ b [MOD n]) :
    jacobiSym a n = jacobiSym b n :=
  jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr h)

set_option maxHeartbeats 2500000 in
theorem jacobi_extend {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (co : a.Coprime b)
    (h : ∃ x : ℕ, jacobiSym x a = -1) :
    ∃ x : ℕ, jacobiSym x (a*b) = -1 := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨w,hw,hw'⟩ := Nat.chineseRemainder co x 1
  refine ⟨w,?_⟩
  rw [jacobiSym.mul_right' _ ha.ne' hb.ne', jacobi_mod hw, jacobi_mod hw', hx,
      Nat.cast_one, jacobiSym.one_left, mul_one]

set_option maxHeartbeats 2500000 in
theorem jacobi_nontrivial (n : ℕ) (ho : Odd n) (hs : ¬IsSquare n) :
    ∃ x : ℕ, jacobiSym x n = -1 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hs (by exact ⟨0, rfl⟩)).elim
  | one => exact (hs (by exact ⟨1, rfl⟩)).elim
  | prime_pow p e hp he =>
    have he' : Odd e := Nat.not_even_iff_odd.mp fun h => hs (h.isSquare_pow p)
    have hpo := (Nat.odd_pow_iff he.ne').mp ho
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨w,hw⟩ := FiniteField.exists_nonsquare (F := ZMod p)
      (by rw [ZMod.ringChar_zmod_n]; rw [Nat.odd_iff] at hpo; omega)
    refine ⟨w.val,?_⟩
    have h : jacobiSym w.val p = -1 := by
      apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
      simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hw
    rw [jacobiSym.pow_right,h,he'.neg_one_pow]
  | coprime a b ha hb hab ia ib =>
    obtain ⟨oa,ob⟩ := Nat.odd_mul.mp ho
    by_cases sa : IsSquare a
    · rw [mul_comm]
      exact jacobi_extend (by omega) (by omega) hab.symm (ib ob (fun sb => hs (sa.mul sb)))
    · exact jacobi_extend (by omega) (by omega) hab (ia oa sa)

set_option maxHeartbeats 2500000 in
theorem jacobi_prime {n d : ℕ} (b : ℕ) (hn : n%4 = 1) (hd : 1 < d)
    (co : n.Coprime d) (hs : ¬IsSquare n) :
    ∃ p : ℕ, b < p ∧ p.Prime ∧ p%d = d-1 ∧ jacobiSym p n = -1 := by
  obtain ⟨x,hx⟩ := jacobi_nontrivial n (Nat.odd_iff.mpr (by omega)) hs
  obtain ⟨w,hw,hw'⟩ := Nat.chineseRemainder co x (d-1)
  have hxn : x.Coprime n := by
    have h1 : (x:ℤ).gcd n = 1 := by
      by_contra h
      have := (jacobiSym.eq_zero_iff.mpr ⟨show n ≠ 0 by omega,h⟩)
      omega
    exact (Int.gcd_natCast_natCast _ _).symm.trans h1
  have hwc : w.Coprime (n*d) :=
    Nat.coprime_mul_iff_right.mpr ⟨hw.gcd_eq.trans hxn,hw'.gcd_eq.trans
      ((Nat.coprime_self_sub_left (by omega : 1 ≤ d)).mpr (Nat.coprime_one_left d))⟩
  obtain ⟨p,hb,hp,h⟩ := Nat.forall_exists_prime_gt_and_zmodEq b
    (show n*d ≠ 0 from Nat.mul_ne_zero (by omega) (by omega)) hwc.isCoprime
  have h' := Int.natCast_modEq_iff.mp h
  refine ⟨p,hb,hp,?_,(jacobi_mod ((h'.of_dvd (dvd_mul_right _ _)).trans hw)).trans hx⟩
  exact Eq.trans (show p%d = (d-1)%d from (h'.of_dvd (dvd_mul_left _ _)).trans hw')
    (Nat.mod_eq_of_lt (by omega))

/- The size inequality gives a starting element for strict norm descent. -/
set_option maxHeartbeats 2500000 in
theorem prime_root {n L d : ℕ} (hn : n%4 = 1) (hs : ¬IsSquare n)
    (hd : 1 < d) (co : n.Coprime d) (hl : 0 < L)
    (j : ∀ p : ℕ, p%d = d-1 → Odd p ∧ jacobiSym (-(L:ℤ)) p = -1) :
    ∃ (p : ℕ) (s : ℤ), p.Prime ∧ p%d = d-1 ∧
      0 < s^2 + (L:ℤ)*n ∧ s^2 + (L:ℤ)*n < (p:ℤ)^2 ∧
      (p:ℤ) ∣ s^2 + (L:ℤ)*n := by
  obtain ⟨p,hlp,hp,hmod,hj⟩ := jacobi_prime (L*n) hn hd co hs
  obtain ⟨hop,hL⟩ := j p hmod
  have J : jacobiSym (-(L:ℤ)*n) p = 1 := by
    rw [jacobiSym.mul_left,hL,jacobiSym.quadratic_reciprocity_one_mod_four hn hop,hj]
    norm_num
  have := Fact.mk hp
  obtain ⟨w,hw⟩ := ZMod.isSquare_of_jacobiSym_eq_one J
  refine ⟨p,w.val,hp,hmod,?_,?_,?_⟩
  · have hn0 : 0 < n := by omega
    positivity
  · have hh : (L:ℤ)*n < p := by exact_mod_cast hlp
    have h1 : (w.val:ℤ)+1 ≤ p := by have := w.val_lt; omega
    nlinarith [Int.natCast_nonneg w.val]
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hw]
    push_cast
    ring

set_option maxHeartbeats 2500000 in
theorem prime8 {n L : ℕ} (hn : n%8 = 1) (hs : ¬IsSquare n) (hl : L = 1 ∨ L = 2) :
    ∃ (p : ℕ) (s : ℤ), p.Prime ∧ p%8 = 7 ∧
      0 < s^2 + (L:ℤ)*n ∧ s^2 + (L:ℤ)*n < (p:ℤ)^2 ∧
      (p:ℤ) ∣ s^2 + (L:ℤ)*n := by
  have hco : n.Coprime 8 := (show n ≡ 1 [MOD 8] from hn).gcd_eq.trans (Nat.coprime_one_left _)
  refine prime_root (by omega) hs (by decide) hco (by omega) ?_
  intro p hp
  have ho := Nat.odd_iff.mpr (show p%2 = 1 by omega)
  refine ⟨ho,?_⟩
  rw [jacobiSym.mod_right _ ho]
  rcases hl with rfl|rfl
  · change jacobiSym (-1) (p%4) = -1
    rw [show p%4 = 3 by omega]
    decide +kernel
  · change jacobiSym (-2) (p%8) = -1
    rw [hp]
    decide +kernel

set_option maxHeartbeats 2500000 in
theorem prime24 {n : ℕ} (hn : n%24 = 1) (hs : ¬IsSquare n) :
    ∃ (p : ℕ) (s : ℤ), p.Prime ∧ p%24 = 23 ∧
      0 < s^2 + 3*(n:ℤ) ∧ s^2 + 3*(n:ℤ) < (p:ℤ)^2 ∧
      (p:ℤ) ∣ s^2 + 3*(n:ℤ) := by
  have hco : n.Coprime 24 := (show n ≡ 1 [MOD 24] from hn).gcd_eq.trans (Nat.coprime_one_left _)
  refine prime_root (L:=3) (by omega) hs (by decide) hco (by decide) ?_
  intro p hp
  have ho := Nat.odd_iff.mpr (show p%2 = 1 by omega)
  refine ⟨ho,?_⟩
  rw [jacobiSym.mod_right _ ho]
  change jacobiSym (-3) (p%12) = -1
  rw [show p%12 = 11 by omega]
  decide +kernel

end Octahedral.Rotation

-- Extension/SmallPrime.lean
/-
Prime selection for the ternary construction. The two CRT conditions
are p ≡ −s modulo the odd part t and p ≡ u modulo M. Reciprocity
reduces the Jacobi symbol to two symbols of bounded modulus.
-/
namespace Octahedral.Mordell

set_option maxHeartbeats 2400000 in
theorem get_prime {s t M u : ℕ} (b : ℕ) (ht : 0 < t) (hM : 0 < M)
    (co : t.Coprime M) (hs : s ∣ M) (hu : u.Coprime M) :
    ∃ p : ℕ, b < p ∧ p.Prime ∧ t ∣ p+s ∧ u ≡ p [MOD M] := by
  have st : s.Coprime t := Nat.Coprime.of_dvd hs (dvd_refl _) co.symm
  have tc : (t-1).Coprime t :=
    (Nat.coprime_self_sub_left (by omega : 1 ≤ t)).mpr (Nat.coprime_one_left t)
  obtain ⟨w,hw,hwu⟩ := Nat.chineseRemainder co ((t-1)*s) u
  have hwc : w.Coprime (t*M) := Nat.coprime_mul_iff_right.mpr
    ⟨hw.gcd_eq.trans (Nat.coprime_mul_iff_left.mpr ⟨tc,st⟩),hwu.gcd_eq.trans hu⟩
  obtain ⟨p,hb,hp,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq b
    (show t*M ≠ 0 by positivity) hwc.isCoprime
  have e := Int.natCast_modEq_iff.mp he
  refine ⟨p,hb,hp,?_,((e.of_dvd (dvd_mul_left _ _)).trans hwu).symm⟩
  have h := ((e.of_dvd (dvd_mul_right _ _)).trans hw).add_right s
  rw [show (t-1)*s+s = t*s by rw [← Nat.succ_mul, show (t-1).succ = t by omega]] at h
  exact (h.dvd_iff (dvd_refl _)).mpr (dvd_mul_right _ _)

set_option maxHeartbeats 2400000 in
def symbol (s r l i u : ℕ) : ℤ :=
  jacobiSym (-((l*r:ℕ):ℤ)) u *
    (if i%4 = 3 ∧ u%4 = 3 then -jacobiSym (-(s:ℤ)) i else jacobiSym (-(s:ℤ)) i)

set_option maxHeartbeats 2400000 in
theorem symbol_at {s r l t M u p : ℕ}
    (ht : t%2 = 1) (hu : u%2 = 1) (hp : p%2 = 1)
    (h4 : 4 ∣ M) (hs : 4*s ∣ M) (hl : 4*(l*r) ∣ M)
    (hpt : t ∣ p+s) (hpu : u ≡ p [MOD M]) :
    jacobiSym (-((l*r*t:ℕ):ℤ)) p = symbol s r l (t%M) u := by
  have e := Nat.mod_modEq t M
  have hi : t%M%2 = 1 := Eq.trans (e.of_dvd (dvd_trans (by decide : 2 ∣ 4) h4)) ht
  have ea : jacobiSym (-((l*r:ℕ):ℤ)) p = jacobiSym (-((l*r:ℕ):ℤ)) u := by
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr hp),jacobiSym.mod_right _ (Nat.odd_iff.mpr hu)]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    rw [show p%(4*(l*r)) = u%(4*(l*r)) from (hpu.of_dvd hl).symm]
  have eb : jacobiSym p t = jacobiSym (-(s:ℤ)) (t%M) := by
    have h : (p:ℤ) ≡ -(s:ℤ) [ZMOD (t:ℤ)] := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      rw [sub_neg_eq_add]
      apply Int.emod_eq_zero_of_dvd
      exact_mod_cast hpt
    rw [jacobiSym.mod_left' h,jacobiSym.mod_right _ (Nat.odd_iff.mpr ht),
      jacobiSym.mod_right _ (Nat.odd_iff.mpr hi)]
    simp only [Int.natAbs_neg,Int.natAbs_natCast]
    rw [show t%M%(4*s) = t%(4*s) from e.of_dvd hs]
  unfold symbol
  rw [show -((l*r*t:ℕ):ℤ) = -((l*r:ℕ):ℤ) * (t:ℤ) by push_cast; ring,
    jacobiSym.mul_left,ea,← jacobiSym.quadratic_reciprocity_if ht hp,eb,
    show t%M%4 = t%4 from e.of_dvd h4,show u%4 = p%4 from hpu.of_dvd h4]

set_option maxHeartbeats 2400000 in
theorem first_entry {p s r t : ℕ} (h : t ∣ p+s) (ht : t%2 = 1)
    (hr : r = 1 ∨ r = 2 ∧ s%2 = 1) (hp : p%2 = 1) :
    ∃ a : ℤ, a*r*t = p+(s:ℤ) := by
  obtain ⟨v,hv⟩ := h
  have hd : r ∣ v := by
    rcases hr with rfl|⟨rfl,hs⟩
    · exact one_dvd _
    have h' : t*v%2 = 0 := by omega
    rw [Nat.mul_mod,ht,one_mul,Nat.mod_mod] at h'
    exact Nat.dvd_of_mod_eq_zero h'
  obtain ⟨a,ha⟩ := hd
  refine ⟨a,?_⟩
  have e : a*r*t = p+s := by rw [hv,ha]; ring
  exact_mod_cast e

set_option maxHeartbeats 2400000 in
theorem last_entries {p l r t : ℕ} (hp : p.Prime) (h0 : 0 < l*r*t)
    (h1 : l*r*t < p) (hJ : jacobiSym (-((l*r*t:ℕ):ℤ)) p = 1) :
    ∃ b c : ℤ, c*p = l+(r:ℤ)*t*b^2 := by
  have hn : ((l*r*t:ℕ) : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun d => (not_le.mpr h1) (Nat.le_of_dvd h0 d)
  obtain ⟨b,c,hc⟩ := ThreeSquares.exists_b_of_prime hp hn hJ
  push_cast at hc
  exact ⟨l*b,l*c,by linear_combination -(l:ℤ)*hc⟩

end Octahedral.Mordell

-- Extension/SmallCandidates.lean
/-
A list of possible prime classes for each factor d. Tests include
coprimality, the two leading-coefficient factorizations, both odd-prime
markers, the parity condition and the Jacobi-symbol equality.
-/
namespace Octahedral.Mordell

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
def divisors (D : ℕ) : List ℕ :=
  if D = 3 then [1,2,3,6] else if D = 10 then [1,2,5,10] else
    [1,2,3,5,6,10,15,30]

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
def row (D d i : ℕ) : Bool :=
  decide (i%2 = 1 ∧ (D = 10 ∨ i%3 ≠ 0) ∧ (D = 3 ∨ i%5 ≠ 0) ∧
    (d%3 ≠ 0 ∨ d*i%9 = 3) ∧
    (d%5 ≠ 0 ∨ (D = 10 ∧ (d*i%25 = 5 ∨ d*i%25 = 20)) ∨
      (D = 30 ∧ (d*i%25 = 10 ∨ d*i%25 = 15))) ∧
    (D = 30 → d*i%16 ≠ 2))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
structure Choice where
  s : ℕ
  r : ℕ
  l : ℕ
  u : ℕ

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
def cert (D d i : ℕ) (v : Choice) : Bool :=
  let ⟨s,r,l,u⟩ := v
  let M := period D
  decide (s*r = d ∧ s*l = D ∧ 0 < s ∧ 0 < l ∧
    (r = 1 ∨ r = 2 ∧ s%2 = 1) ∧ i%2 = 1 ∧ u%2 = 1 ∧
    i.Coprime M ∧ u.Coprime M ∧ 4*s ∣ M ∧ 4*(l*r) ∣ M) &&
  markers D s r l i u && decide (symbol s r l i u = 1)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
def attempts (D d : ℕ) : List Choice :=
  match D,d with
  | 3, 1 => [⟨1,1,3,1⟩, ⟨1,1,3,7⟩]
  | 3, 2 => [⟨1,2,3,1⟩, ⟨1,2,3,7⟩]
  | 3, 3 => [⟨3,1,1,1⟩]
  | 3, 6 => [⟨3,2,1,5⟩]
  | 10, 1 => [⟨1,1,10,7⟩]
  | 10, 2 => [⟨1,2,10,13⟩, ⟨2,1,5,1⟩, ⟨2,1,5,11⟩]
  | 10, 5 => [⟨5,1,2,1⟩, ⟨5,1,2,3⟩]
  | 10, 10 => [⟨5,2,2,1⟩, ⟨10,1,1,1⟩, ⟨10,1,1,3⟩]
  | 30, 1 => [⟨1,1,30,13⟩, ⟨1,1,30,43⟩]
  | 30, 2 => [⟨1,2,30,13⟩, ⟨2,1,15,11⟩]
  | 30, 3 => [⟨3,1,10,1⟩]
  | 30, 5 => [⟨5,1,6,17⟩, ⟨5,1,6,23⟩]
  | 30, 6 => [⟨3,2,10,11⟩, ⟨6,1,5,7⟩]
  | 30, 10 => [⟨5,2,6,17⟩, ⟨10,1,3,1⟩]
  | 30, 15 => [⟨15,1,2,7⟩, ⟨15,1,2,11⟩]
  | 30, 30 => [⟨15,2,2,7⟩, ⟨30,1,1,1⟩]
  | _, _ => []

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
def check_row (D d : ℕ) :=
  (List.range (period D)).all fun i =>
    !(row D d i) || (attempts D d).any (cert D d i)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem test_3_1 : check_row 3 1 = true := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem test_3_2 : check_row 3 2 = true := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem test_3_3 : check_row 3 3 = true := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem test_3_6 : check_row 3 6 = true := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem test_10_1 : check_row 10 1 = true := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem test_10_2 : check_row 10 2 = true := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem test_10_5 : check_row 10 5 = true := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem test_10_10 : check_row 10 10 = true := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem test_30_1 : check_row 30 1 = true := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem test_30_2 : check_row 30 2 = true := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem test_30_3 : check_row 30 3 = true := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem test_30_5 : check_row 30 5 = true := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem test_30_6 : check_row 30 6 = true := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem test_30_10 : check_row 30 10 = true := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem test_30_15 : check_row 30 15 = true := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem test_30_30 : check_row 30 30 = true := by decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem tested {D : ℕ} (hd : Domain D) :
    (divisors D).all (check_row D) = true := by
  rcases hd with rfl|rfl|rfl
  · norm_num [divisors, test_3_1, test_3_2, test_3_3, test_3_6]
  · norm_num [divisors, test_10_1, test_10_2, test_10_5, test_10_10]
  · norm_num [divisors, test_30_1, test_30_2, test_30_3, test_30_5, test_30_6, test_30_10, test_30_15, test_30_30]

end Octahedral.Mordell

-- Extension/SmallFactors.lean
/-
Split off the common divisor of n and the relevant squarefree modulus.
The residue of the remaining factor t supplies the input to the finite table.
-/
namespace Octahedral.Mordell

set_option maxHeartbeats 2400000 in
def radical (D : ℕ) := if D = 3 then 6 else if D = 10 then 10 else 30

set_option maxHeartbeats 2400000 in
theorem rad_dvd {D d : ℕ} (hd : Domain D) (he : d ∣ radical D) : d ∈ divisors D := by
  have hle := Nat.le_of_dvd (show 0 < radical D by unfold radical; split_ifs <;> decide) he
  have hlt : d < 31 := by unfold radical at hle; split_ifs at hle <;> omega
  have test : ∀ i : Fin 31, i.val ∣ radical D → i.val ∈ divisors D := by
    rcases hd with rfl|rfl|rfl <;> decide +kernel
  exact test ⟨d,hlt⟩ he

set_option maxHeartbeats 2400000 in
theorem unit_of_part {q d t R M : ℕ} (hr : q ∣ R) (hm : q ∣ M)
    (h : Nat.gcd (d*t) R = d) (hn : (d*t)%(q*q) ≠ 0) : (t%M)%q ≠ 0 := by
  intro hz
  have hq : q ∣ t :=
    Nat.dvd_of_mod_eq_zero (Eq.trans ((Nat.mod_modEq t M).of_dvd hm).symm hz)
  have hqd : q ∣ d := by
    have h' := Nat.dvd_gcd (dvd_mul_of_dvd_right hq d) hr
    rwa [h] at h'
  exact hn (Nat.mod_eq_zero_of_dvd (mul_dvd_mul hqd hq))

set_option maxHeartbeats 2400000 in
theorem part_value {q d M : ℕ} (t : ℕ) (hd : d%q = 0) (hm : q ∣ M) :
    d*(t%M)%(q*q) = d*t%(q*q) :=
  (Nat.ModEq.mul_left' d (Nat.mod_modEq t M)).of_dvd
    (mul_dvd_mul (Nat.dvd_of_mod_eq_zero hd) hm)

set_option maxHeartbeats 2400000 in
theorem selected {D d t : ℕ} (hd : Domain D) (h : allowed D (d*t))
    (hg : Nat.gcd (d*t) (radical D) = d) : row D d (t%period D) = true := by
  obtain ⟨h4,⟨h3,h5⟩,h16⟩ := h
  have he : d ∣ radical D := by rw [← hg]; exact Nat.gcd_dvd_right _ _
  have h2 := unit_of_part (q:=2)
    (show 2 ∣ radical D by unfold radical; split_ifs <;> decide)
    (show 2 ∣ period D by unfold period; split_ifs <;> decide) hg h4
  unfold row
  rw [decide_eq_true_eq]
  refine ⟨by omega,?_,?_,?_,?_,?_⟩
  · by_cases hD : D = 10
    · exact Or.inl hD
    right
    have hn : (d*t)%9 ≠ 0 := by omega
    exact unit_of_part (q:=3)
      (by rcases hd with rfl|rfl|rfl <;> first | contradiction | decide)
      (by rcases hd with rfl|rfl|rfl <;> first | contradiction | decide) hg hn
  · by_cases hD : D = 3
    · exact Or.inl hD
    right
    have hn : (d*t)%25 ≠ 0 := by omega
    exact unit_of_part (q:=5)
      (by rcases hd with rfl|rfl|rfl <;> first | contradiction | decide)
      (by rcases hd with rfl|rfl|rfl <;> first | contradiction | decide) hg hn
  · by_cases hq : d%3 = 0
    · have hR := dvd_trans (Nat.dvd_of_mod_eq_zero hq) he
      have hD : D ≠ 10 := by rintro rfl; exact (by decide : ¬3 ∣ radical 10) hR
      have hm : 3 ∣ period D := by rcases hd with rfl|rfl|rfl <;> first | contradiction | decide
      have hv : (d*t)%3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hq) t)
      exact Or.inr (Eq.trans (part_value t hq hm) ((h3.resolve_left hD).resolve_left (not_not.mpr hv)))
    exact Or.inl hq
  · by_cases hq : d%5 = 0
    · have hR := dvd_trans (Nat.dvd_of_mod_eq_zero hq) he
      have hD : D ≠ 3 := by rintro rfl; exact (by decide : ¬5 ∣ radical 3) hR
      have hm : 5 ∣ period D := by rcases hd with rfl|rfl|rfl <;> first | contradiction | decide
      have hv : (d*t)%5 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hq) t)
      have hw : d*(t%period D)%25 = d*t%25 := part_value t hq hm
      rw [hw]
      exact Or.inr ((h5.resolve_left hD).resolve_left (not_not.mpr hv))
    exact Or.inl hq
  · intro hD
    subst D
    have ev : d*(t%period 30)%16 = d*t%16 :=
      ((Nat.mod_modEq t (period 30)).of_dvd (by decide : 16 ∣ period 30)).mul_left d
    rw [ev]
    exact h16 rfl

set_option maxHeartbeats 2400000 in
theorem choices {D n : ℕ} (hd : Domain D) (h : allowed D n) :
    ∃ d t v, n = d*t ∧ cert D d (t%period D) v = true := by
  generalize hg : Nat.gcd n (radical D) = d
  obtain ⟨t,rfl⟩ : d ∣ n := hg ▸ Nat.gcd_dvd_left _ _
  have hmem := rad_dvd hd (show d ∣ radical D from hg ▸ Nat.gcd_dvd_right _ _)
  have hr := selected hd h hg
  have hm : 0 < period D := by unfold period; split_ifs <;> decide
  have hrow := List.all_eq_true.mp (tested hd) d hmem
  have ok := List.all_eq_true.mp hrow (t%period D) (List.mem_range.mpr (Nat.mod_lt _ hm))
  simp only [hr,Bool.not_true,Bool.false_or,List.any_eq_true] at ok
  obtain ⟨v,_,hv⟩ := ok
  exact ⟨d,t,v,rfl,hv⟩

end Octahedral.Mordell

-- Extension/QuaternionOrder.lean
/-
The two definite quaternion orders used for the descent. With j² = t j − 1,
the four coordinates stand for (a + b j) + (c + d j) i, where i² = −1
and i j = (t − j) i. The values t = 0 and t = 1 give two Gaussian or
two Eisenstein pairs. All identities here are integral polynomial identities.
-/
namespace Octahedral.Rotation

set_option maxHeartbeats 2500000 in
structure V where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

set_option maxHeartbeats 2500000 in
theorem V.ext {u v : V} (ha : u.a = v.a) (hb : u.b = v.b) (hc : u.c = v.c) (hd : u.d = v.d) : u = v := by
  cases u; cases v; simp_all

set_option maxHeartbeats 2500000 in
def real (s : ℤ) : V := ⟨s,0,0,0⟩
set_option maxHeartbeats 2500000 in
def sub (x y : V) : V := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
set_option maxHeartbeats 2500000 in
def scale (m : ℤ) (x : V) : V := ⟨m*x.a,m*x.b,m*x.c,m*x.d⟩

set_option maxHeartbeats 2500000 in
def N (t : ℤ) (x : V) : ℤ :=
  x.a^2 + t*x.a*x.b + x.b^2 + (x.c^2 + t*x.c*x.d + x.d^2)

set_option maxHeartbeats 2500000 in
def star (t : ℤ) (x : V) : V := ⟨x.a+t*x.b, -x.b,-x.c,-x.d⟩

set_option maxHeartbeats 2500000 in
def mul (t : ℤ) (x y : V) : V :=
  ⟨x.a*y.a-x.b*y.b-x.c*(y.c+t*y.d)-x.d*y.d,
   x.a*y.b+x.b*y.a+t*x.b*y.b-x.d*y.c+x.c*y.d,
   x.a*y.c-x.b*y.d+x.c*(y.a+t*y.b)+x.d*y.b,
   x.a*y.d+x.b*y.c+t*x.b*y.d+x.d*y.a-x.c*y.b⟩

set_option maxHeartbeats 2500000 in
theorem norm_scale (t m : ℤ) (x : V) :
    N t (scale m x) = m^2 * N t x := by simp only [N,scale]; ring

set_option maxHeartbeats 2500000 in
theorem norm_star (t : ℤ) (x : V) : N t (star t x) = N t x := by
  simp only [N,star]
  ring

set_option maxHeartbeats 2500000 in
theorem norm_mul (t : ℤ) (x y : V) :
    N t (mul t x y) = N t x * N t y := by simp only [N,mul]; ring

set_option maxHeartbeats 2500000 in
theorem mul_assoc (t : ℤ) (x y z : V) :
    mul t (mul t x y) z = mul t x (mul t y z) := by
  apply V.ext <;> simp only [mul] <;> ring

set_option maxHeartbeats 2500000 in
theorem mul_star (t : ℤ) (x : V) :
    mul t x (star t x) = real (N t x) := by
  apply V.ext <;> simp only [mul,star,real,N] <;> ring

set_option maxHeartbeats 2500000 in
theorem star_mul (t : ℤ) (x y : V) :
    star t (mul t x y) = mul t (star t y) (star t x) := by
  apply V.ext <;> simp only [mul,star] <;> ring

set_option maxHeartbeats 2500000 in
theorem scale_mul (t m : ℤ) (x y : V) :
    mul t (scale m x) y = scale m (mul t x y) := by
  apply V.ext <;> simp only [mul,scale] <;> ring

set_option maxHeartbeats 2500000 in
theorem scale_mul_right (t m : ℤ) (x y : V) :
    mul t x (scale m y) = scale m (mul t x y) := by
  apply V.ext <;> simp only [mul,scale] <;> ring

set_option maxHeartbeats 2500000 in
theorem desc_identity {t m p : ℤ} {q : V} (l : V) (h : N t q = m*p) :
    mul t (sub (star t q) (scale m l)) q = scale m (sub (real p) (mul t l q)) := by
  apply V.ext <;> simp only [mul,sub,star,scale,real]
  · unfold N at h
    linear_combination h
  all_goals ring

set_option maxHeartbeats 2500000 in
def Right (t : ℤ) (X : V) (p : ℤ) (q : V) : Prop :=
  ∃ u, mul t X (star t q) = scale p u

set_option maxHeartbeats 2500000 in
theorem right_left {t p : ℤ} {X q : V} (r : Right t X p q) (l : V) :
    Right t X p (mul t l q) := by
  obtain ⟨u,hu⟩ := r
  exact ⟨mul t u (star t l), by rw [star_mul,← mul_assoc,hu,scale_mul]⟩

set_option maxHeartbeats 2500000 in
theorem right_step {t p : ℤ} {X q : V} (r : Right t X p q) (l : V) :
    Right t X p (sub (real p) (mul t l q)) := by
  obtain ⟨u,hu⟩ := right_left r l
  refine ⟨sub X u,?_⟩
  generalize mul t l q = w at *
  rw [show mul t X (star t (sub (real p) w)) =
    sub (scale p X) (mul t X (star t w)) by apply V.ext <;> simp only [mul,star,sub,real,scale] <;> ring]
  rw [hu]
  apply V.ext <;> simp only [sub,scale] <;> ring

end Octahedral.Rotation

-- Extension/QuaternionShort.lean
/-
A strict remainder bound in the two quaternion orders. A corner of the
four-dimensional cube has norm m². That tie is impossible here since
the original norm is not divisible by m². In an Eisenstein pair, first
round the second component and then the shifted first component.
-/
namespace Octahedral.Rotation

set_option maxHeartbeats 2500000 in
theorem near (x s : ℤ) {m : ℤ} (hm : 0 < m) :
    ∃ a : ℤ, (2*(x-m*a)+s)^2 ≤ m^2 := by
  let a := (2*x+s+m)/(2*m)
  have h2 : 0 < 2*m := by omega
  have hlo := Int.emod_nonneg (2*x+s+m) h2.ne'
  have hhi := Int.emod_lt_of_pos (2*x+s+m) h2
  have he : (2*x+s+m)%(2*m)+2*m*a = 2*x+s+m := Int.emod_add_mul_ediv _ _
  have h : -m ≤ 2*(x-m*a)+s ∧ 2*(x-m*a)+s ≤ m := by
    rw [show 2*(x-m*a)+s = (2*x+s+m)%(2*m)-m by linear_combination -he]
    omega
  exact ⟨a,by nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)]⟩

set_option maxHeartbeats 2500000 in
theorem norm_pos {t m : ℤ} (ht : t = 0 ∨ t = 1) {x : V}
    (hn : ¬m^2 ∣ N t x) (l : V) : 0 < N t (sub x (scale m l)) := by
  let r := sub x (scale m l)
  have hr : r.a ≠ 0 ∨ r.b ≠ 0 ∨ r.c ≠ 0 ∨ r.d ≠ 0 := by
    by_contra h
    push Not at h
    have he : x = scale m l := by
      simp only [r,sub,sub_eq_zero] at h
      exact V.ext h.1 h.2.1 h.2.2.1 h.2.2.2
    exact hn ⟨N t l,by rw [he,norm_scale]⟩
  change 0 < N t r
  unfold N
  rcases ht with rfl|rfl <;> rcases hr with h|h|h|h <;>
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg (r.a+r.b),sq_nonneg (r.c+r.d)]

set_option maxHeartbeats 2500000 in
theorem diff_sq {m x a : ℤ} (e : (2*(x-m*a))^2 = m^2) :
    m^2 ∣ x^2-(x-m*a)^2 := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with h|h
  · exact ⟨a^2+a,by linear_combination m*a*h⟩
  · exact ⟨a^2-a,by linear_combination m*a*h⟩

set_option maxHeartbeats 2500000 in
theorem short_gauss {m : ℤ} (hm : 0 < m) (x : V) (hn : ¬m^2 ∣ N 0 x) :
    ∃ l : V, N 0 (sub x (scale m l)) < m^2 := by
  obtain ⟨a,ha⟩ := near x.a 0 hm
  obtain ⟨b,hb⟩ := near x.b 0 hm
  obtain ⟨c,hc⟩ := near x.c 0 hm
  obtain ⟨d,hd⟩ := near x.d 0 hm
  simp only [add_zero] at ha hb hc hd
  refine ⟨⟨a,b,c,d⟩,?_⟩
  by_contra! h
  simp only [N,sub,scale,zero_mul,add_zero] at h
  obtain ⟨A,B,C,D⟩ :
      (2*(x.a-m*a))^2 = m^2 ∧ (2*(x.b-m*b))^2 = m^2 ∧
      (2*(x.c-m*c))^2 = m^2 ∧ (2*(x.d-m*d))^2 = m^2 := by
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  have e : (x.a-m*a)^2+(x.b-m*b)^2+((x.c-m*c)^2+(x.d-m*d)^2) = m^2 := by linarith
  have h' := dvd_add (dvd_add (diff_sq A) (diff_sq B)) (dvd_add (diff_sq C) (diff_sq D))
  apply hn
  convert dvd_add h' (dvd_refl (m^2)) using 1 <;> try rfl
  unfold N
  rw [← e]
  ring

set_option maxHeartbeats 2500000 in
theorem short_hex {m : ℤ} (hm : 0 < m) (x : V) :
    ∃ l : V, N 1 (sub x (scale m l)) < m^2 := by
  obtain ⟨b,hb⟩ := near x.b 0 hm
  obtain ⟨a,ha⟩ := near x.a (x.b-m*b) hm
  obtain ⟨d,hd⟩ := near x.d 0 hm
  obtain ⟨c,hc⟩ := near x.c (x.d-m*d) hm
  refine ⟨⟨a,b,c,d⟩,?_⟩
  simp only [N,sub,scale]
  linarith [sq_pos_of_pos hm]

set_option maxHeartbeats 2500000 in
theorem short {t m : ℤ} (ht : t = 0 ∨ t = 1) (hm : 0 < m) (x : V)
    (hn : ¬m^2 ∣ N t x) :
    ∃ l : V, 0 < N t (sub x (scale m l)) ∧ N t (sub x (scale m l)) < m^2 := by
  obtain ⟨l,h⟩ : ∃ l : V, N t (sub x (scale m l)) < m^2 := by
    rcases ht with rfl|rfl
    · exact short_gauss hm x hn
    · exact short_hex hm x
  exact ⟨l,norm_pos ht hn l,h⟩

end Octahedral.Rotation

-- Extension/QuaternionDivisor.lean
/-
Existence of a prime-norm right divisor in the two orders. Only the prime
case is needed. The initial vector has norm strictly between 0 and p².
The recursion keeps the right-divisibility equation exact over ℤ.
-/
namespace Octahedral.Rotation

set_option maxHeartbeats 2500000 in
theorem descend_norm {t m p : ℤ} {q : V} (hm : 0 < m) (l : V) (h : N t q = m*p) :
    m * N t (sub (real p) (mul t l q)) = N t (sub (star t q) (scale m l)) * p := by
  have h' := congrArg (N t) (desc_identity l h)
  rw [norm_mul, norm_scale,h] at h'
  apply mul_left_cancel₀ hm.ne'
  linear_combination -h'

set_option maxHeartbeats 2500000 in
theorem norm_multiple {p : ℕ} (hp : p.Prime) {m : ℤ} (hm : 1 < m) (hlt : m < p) :
    ¬m^2 ∣ m * (p:ℤ) := by
  rw [sq]
  intro hd
  have h := Int.dvd_of_mul_dvd_mul_left (show m ≠ 0 by omega) hd
  have hh : m.toNat ∣ p := by
    have he : (m.toNat : ℤ) ∣ p := by rwa [Int.toNat_of_nonneg (by omega)]
    exact_mod_cast he
  rcases (Nat.dvd_prime hp).mp hh with h|h <;> omega

set_option maxHeartbeats 2500000 in
theorem divisor_descent {t : ℤ} (ht : t = 0 ∨ t = 1) {p : ℕ} (hp : p.Prime)
    (X : V) (m : ℤ) (hm : 0 < m) (hlt : m < p)
    (q : V) (h : N t q = m*p) (r : Right t X p q) :
    ∃ w, N t w = p ∧ Right t X p w := by
  by_cases h1 : m = 1
  · exact ⟨q,by simpa [h1] using h,r⟩
  have hn : ¬m^2 ∣ N t (star t q) := by
    rw [norm_star,h]
    exact norm_multiple hp (by omega) hlt
  obtain ⟨l,hpos,hsmall⟩ := short ht hm _ hn
  let v := sub (real p) (mul t l q)
  have he := descend_norm hm l h
  have hd : (p:ℤ) ∣ m * N t v := by rw [show m * N t v = _ from he]; exact dvd_mul_left _ _
  have hpm : ¬(p:ℤ) ∣ m := fun d => (not_le.mpr hlt) (Int.le_of_dvd hm d)
  obtain ⟨k,hk⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd).resolve_left hpm
  have hnew : N t v = k*p := hk.trans (mul_comm _ _)
  have he' : m*k = N t (sub (star t q) (scale m l)) := by
    apply mul_right_cancel₀ (show (p:ℤ) ≠ 0 by omega)
    rw [_root_.mul_assoc,← hnew]
    exact he
  have hk0 : 0 < k := by
    rw [← he'] at hpos
    exact pos_of_mul_pos_right hpos hm.le
  have hkm : k < m := by
    rw [← he',sq] at hsmall
    exact lt_of_mul_lt_mul_left hsmall hm.le
  exact divisor_descent ht hp X k hk0 (by omega) v hnew (right_step r l)
termination_by m.toNat
decreasing_by omega

set_option maxHeartbeats 2500000 in
theorem divisor {t : ℤ} (ht : t = 0 ∨ t = 1) {p : ℕ} (hp : p.Prime)
    (X : V) (pos : 0 < N t X) (small : N t X < (p:ℤ)^2) (dv : (p:ℤ) ∣ N t X) :
    ∃ w, N t w = p ∧ Right t X p w := by
  obtain ⟨m,hm⟩ := dv
  rw [hm] at pos small
  have hm0 := pos_of_mul_pos_right pos (Int.natCast_nonneg p)
  have hm1 := lt_of_mul_lt_mul_left (show (p:ℤ)*m < (p:ℤ)*p by rwa [← sq]) (Int.natCast_nonneg p)
  refine divisor_descent ht hp X m hm0 hm1 X (hm.trans (mul_comm _ _)) ?_
  refine ⟨real m,?_⟩
  rw [mul_star,hm]
  apply V.ext <;> simp [real,scale]

end Octahedral.Rotation

-- Extension/HamiltonDivisor.lean
/-
From the two orders to the integral coordinates (a,b,c,d) in which
i² = −1, j² = −L, k = ij. For L = 2 a parity choice in the ordinary
Hamilton order is required. For L = 3 we will choose a left unit in
the Eisenstein order. Both losses of a factor of two are cancelled
by the oddness of p.
-/
namespace Octahedral.Rotation

set_option maxHeartbeats 2500000 in
def norm (L : ℤ) (q : V) := q.a^2 + q.b^2 + L*(q.c^2+q.d^2)
set_option maxHeartbeats 2500000 in
def conj (q : V) : V := ⟨q.a,-q.b,-q.c,-q.d⟩

set_option maxHeartbeats 2500000 in
def prod (L : ℤ) (q v : V) : V :=
  ⟨q.a*v.a-q.b*v.b-L*(q.c*v.c+q.d*v.d),
   q.a*v.b+q.b*v.a+L*(q.c*v.d-q.d*v.c),
   q.a*v.c+q.c*v.a+q.d*v.b-q.b*v.d,
   q.a*v.d+q.d*v.a+q.b*v.c-q.c*v.b⟩

set_option maxHeartbeats 2500000 in
def Fits (L : ℤ) (X : V) (p : ℤ) (q : V) :=
  ∃ u, prod L X (conj q) = scale p u

set_option maxHeartbeats 2500000 in
def HasDivisor (L : ℤ) (X : V) (p : ℤ) :=
  ∃ q : V, norm L q = p ∧ Fits L X p q

set_option maxHeartbeats 2500000 in
theorem odd_scale {p : ℤ} (ho : p%2 = 1) {x y : V} (h : scale 2 x = scale p y) :
    ∃ u, x = scale p u := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, p = 1+2*k := ⟨p/2,by omega⟩
  have aux (a b : ℤ) (he : 2*a = p*b) : a = p*(a-k*b) := by
    linear_combination -k*he - a*hk
  exact ⟨sub x (scale k y),V.ext
    (aux _ _ (congrArg V.a h)) (aux _ _ (congrArg V.b h))
    (aux _ _ (congrArg V.c h)) (aux _ _ (congrArg V.d h))⟩

set_option maxHeartbeats 2500000 in
def gauss (x : V) : V := ⟨x.a,x.c,x.b,-x.d⟩

set_option maxHeartbeats 2500000 in
theorem divisor_one {p : ℕ} (hp : p.Prime) (X : V) (pos : 0 < norm 1 X)
    (small : norm 1 X < (p:ℤ)^2) (dv : (p:ℤ) ∣ norm 1 X) : HasDivisor 1 X p := by
  have e (q : V) : N 0 (gauss q) = norm 1 q := by simp only [N,norm,gauss]; ring
  rw [← e] at pos small dv
  obtain ⟨q,hq,u,hu⟩ := divisor (Or.inl rfl) hp _ pos small dv
  refine ⟨gauss q,?_,gauss u,?_⟩
  · rw [← hq]; simp only [norm,N,gauss]; ring
  · rw [show prod 1 X (conj (gauss q)) = gauss (mul 0 (gauss X) (star 0 q)) by
          apply V.ext <;> simp only [prod,conj,gauss,mul,star] <;> ring, hu]
    apply V.ext <;> simp only [gauss,scale]
    ring

set_option maxHeartbeats 2500000 in
def twice (x : V) : V := ⟨x.a,x.b,x.c-x.d,x.c+x.d⟩
set_option maxHeartbeats 2500000 in
def untwice (x : V) : V := ⟨2*x.a,2*x.b,x.c+x.d,x.d-x.c⟩

set_option maxHeartbeats 2500000 in
theorem twice_norm (x : V) : norm 1 (twice x) = norm 2 x := by
  simp only [norm,twice]; ring

set_option maxHeartbeats 2500000 in
theorem even_last {p : ℤ} (ho : p%2 = 1) {X : V} (h : HasDivisor 1 X p) :
    ∃ q : V, norm 1 (twice q) = p ∧ Fits 1 X p (twice q) := by
  obtain ⟨q,hq,u,hu⟩ := h
  have lift (w : V) (hw : w.c%2 = w.d%2) : ∃ v, w = twice v := by
    exact ⟨⟨w.a,w.b,(w.c+w.d)/2,(w.d-w.c)/2⟩, V.ext rfl rfl
      (by simp only [twice]; omega) (by simp only [twice]; omega)⟩
  by_cases h : q.c%2 = q.d%2
  · obtain ⟨v,hv⟩ := lift q h
    rw [hv] at hq hu
    exact ⟨v,hq,u,hu⟩
  · let w : V := ⟨-q.c,q.d,q.a,-q.b⟩
    have hw : w.c%2 = w.d%2 := by
      simp only [w]
      unfold norm at hq
      have := Binary.sq4 q.a
      have := Binary.sq4 q.b
      have := Binary.sq4 q.c
      have := Binary.sq4 q.d
      omega
    obtain ⟨v,hv⟩ := lift w hw
    refine ⟨v,?_⟩
    rw [← hv]
    constructor
    · rw [← hq]; simp only [w,norm]; ring
    · let F : V → V := fun y => ⟨y.c,y.d,-y.a,-y.b⟩
      refine ⟨F u,?_⟩
      rw [show prod 1 X (conj w) = F (prod 1 X (conj q)) by
        apply V.ext <;> simp only [F,w,prod,conj] <;> ring,hu]
      apply V.ext <;> simp only [F,scale] <;> ring

set_option maxHeartbeats 2500000 in
theorem divisor_two {p : ℕ} (hp : p.Prime) (ho : (p:ℤ)%2 = 1) (X : V)
    (pos : 0 < norm 2 X) (small : norm 2 X < (p:ℤ)^2) (dv : (p:ℤ) ∣ norm 2 X) :
    HasDivisor 2 X p := by
  rw [← twice_norm] at pos small dv
  obtain ⟨q,hq,u,hu⟩ := even_last ho (divisor_one hp _ pos small dv)
  rw [twice_norm] at hq
  refine ⟨q,hq,odd_scale ho (y := untwice u) ?_⟩
  rw [show scale 2 (prod 2 X (conj q)) = untwice (prod 1 (twice X) (conj (twice q))) by
    apply V.ext <;> simp only [scale,prod,conj,untwice,twice] <;> ring,hu]
  apply V.ext <;> simp only [untwice,scale] <;> ring

end Octahedral.Rotation

-- Extension/EisensteinDivisor.lean
/-
Integral coordinates for L = 3. The odd norm condition forces one
of the two Eisenstein pairs to vanish modulo 2, so one of the three
left units 1, j, 1−j makes both second coordinates even.
-/
namespace Octahedral.Rotation

set_option maxHeartbeats 2500000 in
def hex (x : V) : V := ⟨x.a-x.c, 2*x.c, x.b+x.d, -2*x.d⟩
set_option maxHeartbeats 2500000 in
def unhex (x : V) : V := ⟨2*x.a+x.b,2*x.c+x.d,x.b,-x.d⟩

set_option maxHeartbeats 2500000 in
theorem hex_norm (x : V) : N 1 (hex x) = norm 3 x := by
  simp only [N,norm,hex]; ring

set_option maxHeartbeats 2500000 in
theorem pair_odd (x y : ℤ) (h : ¬(x%2 = 0 ∧ y%2 = 0)) :
    (x^2 + x*y + y^2)%2 = 1 := by
  have e : 2 * (x^2+x*y+y^2) = x^2+y^2+(x+y)^2 := by ring
  have := Binary.sq4 x
  have := Binary.sq4 y
  have := Binary.sq4 (x+y)
  have h' : x%2 = 0 ∨ x%2 = 1 := by omega
  have h'' : y%2 = 0 ∨ y%2 = 1 := by omega
  rcases h' with h'|h' <;> rcases h'' with h''|h'' <;> omega

set_option maxHeartbeats 2500000 in
theorem choose_unit {p : ℤ} (ho : p%2 = 1) {q : V} (hq : N 1 q = p) :
    ∃ l : V, N 1 l = 1 ∧ (mul 1 l q).b%2 = 0 ∧ (mul 1 l q).d%2 = 0 := by
  have h : (q.a%2 = 0 ∧ q.b%2 = 0) ∨ (q.c%2 = 0 ∧ q.d%2 = 0) := by
    by_contra! h
    have hh := pair_odd q.a q.b (by tauto)
    have hh' := pair_odd q.c q.d (by tauto)
    simp only [N,one_mul] at hq
    omega
  by_cases h1 : q.b%2 = 0 ∧ q.d%2 = 0
  · exact ⟨⟨1,0,0,0⟩,by decide, by simpa [mul] using h1⟩
  by_cases h2 : q.a%2 = 0 ∧ q.c%2 = 0
  · exact ⟨⟨1,-1,0,0⟩,by decide, by simp [mul]; constructor <;> omega⟩
  · exact ⟨⟨0,1,0,0⟩,by decide, by simp [mul]; constructor <;> omega⟩

set_option maxHeartbeats 2500000 in
theorem divisor_three {p : ℕ} (hp : p.Prime) (ho : (p:ℤ)%2 = 1) (X : V)
    (pos : 0 < norm 3 X) (small : norm 3 X < (p:ℤ)^2) (dv : (p:ℤ) ∣ norm 3 X) :
    HasDivisor 3 X p := by
  rw [← hex_norm] at pos small dv
  obtain ⟨q,hq,hr⟩ := divisor (Or.inr rfl) hp _ pos small dv
  obtain ⟨l,hl,hb,hd⟩ := choose_unit ho hq
  obtain ⟨u,hu⟩ := right_left hr l
  have he : N 1 (mul 1 l q) = p := by rw [norm_mul,hl,hq,one_mul]
  generalize mul 1 l q = w at *
  obtain ⟨v,hv⟩ : ∃ v, w = hex v := by
    refine ⟨⟨w.a+w.b/2,w.c+w.d/2,w.b/2,-(w.d/2)⟩,?_⟩
    apply V.ext <;> simp only [hex] <;> omega
  rw [hv] at hu he
  rw [hex_norm] at he
  refine ⟨v,he,odd_scale ho (y:=unhex u) ?_⟩
  rw [show scale 2 (prod 3 X (conj v)) = unhex (mul 1 (hex X) (star 1 (hex v))) by
    apply V.ext <;> simp only [hex,unhex,prod,scale,mul,star,conj] <;> ring, hu]
  apply V.ext <;> simp only [unhex,scale] <;> ring

end Octahedral.Rotation

-- Extension/IntegralRotations.lean
/-
Integral rotations of L x² + y² + z² for L = 1, 2, 3.
Only existence of a new representation is used, so neither uniqueness
of the right divisor nor primitivity of the starting triple is required.
-/
namespace Octahedral.Rotation

set_option maxHeartbeats 2500000 in
def form (L x y z : ℤ) := L*x^2+y^2+z^2
set_option maxHeartbeats 2500000 in
def vec (L s x y z : ℤ) : V := ⟨s,L*x,y,z⟩

set_option maxHeartbeats 2500000 in
def A (L : ℤ) (q : V) (x y z : ℤ) :=
  (q.a^2+q.b^2-L*(q.c^2+q.d^2))*x + 2*(q.b*q.c-q.a*q.d)*y + 2*(q.a*q.c+q.b*q.d)*z
set_option maxHeartbeats 2500000 in
def B (L : ℤ) (q : V) (x y z : ℤ) :=
  2*L*(q.a*q.d+q.b*q.c)*x + (q.a^2-q.b^2+L*(q.c^2-q.d^2))*y + 2*(L*q.c*q.d-q.a*q.b)*z
set_option maxHeartbeats 2500000 in
def C (L : ℤ) (q : V) (x y z : ℤ) :=
  2*L*(q.b*q.d-q.a*q.c)*x + 2*(q.a*q.b+L*q.c*q.d)*y + (q.a^2-q.b^2+L*(q.d^2-q.c^2))*z

set_option maxHeartbeats 2500000 in
theorem norm_vec (L s x y z : ℤ) : norm L (vec L s x y z) = s^2+L*form L x y z := by
  simp only [vec,norm,form]; ring

set_option maxHeartbeats 2500000 in
theorem conjugate_vec (L : ℤ) (q : V) (s x y z : ℤ) :
    prod L q (prod L (vec L s x y z) (conj q)) =
      vec L (norm L q*s) (A L q x y z) (B L q x y z) (C L q x y z) := by
  apply V.ext <;> simp only [prod,conj,norm,vec,A,B,C] <;> ring

set_option maxHeartbeats 2500000 in
theorem form_rotate (L : ℤ) (q : V) (x y z : ℤ) :
    form L (A L q x y z) (B L q x y z) (C L q x y z) =
      (norm L q)^2*form L x y z := by
  simp only [form,A,B,C,norm]
  ring

set_option maxHeartbeats 2500000 in
def Rotates (L x y z a b c : ℤ) (q : V) : Prop :=
  form L x y z = form L a b c ∧
  A L q x y z = norm L q*a ∧ B L q x y z = norm L q*b ∧ C L q x y z = norm L q*c

set_option maxHeartbeats 2500000 in
theorem rotate_aux {L s x y z : ℤ} {p : ℕ} (hp : p.Prime) (hl : 0 < L)
    (hlt : L < p) (h : HasDivisor L (vec L s x y z) p) :
    ∃ (q : V) (a b c : ℤ), norm L q = p ∧ Rotates L x y z a b c q := by
  obtain ⟨q,hq,u,hu⟩ := h
  have e := conjugate_vec L q s x y z
  rw [hu,show prod L q (scale p u) = scale p (prod L q u) by
    apply V.ext <;> simp only [prod,scale] <;> ring] at e
  have hh : (p:ℤ) ∣ L*A L q x y z := ⟨(prod L q u).b,congrArg V.b e.symm⟩
  have hpL : ¬(p:ℤ) ∣ L := fun hd => (not_le.mpr hlt) (Int.le_of_dvd hl hd)
  obtain ⟨a,ha⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hh).resolve_left hpL
  have hb : B L q x y z = (p:ℤ)*(prod L q u).c := congrArg V.c e.symm
  have hc : C L q x y z = (p:ℤ)*(prod L q u).d := congrArg V.d e.symm
  refine ⟨q,a,(prod L q u).c,(prod L q u).d,hq,?_⟩
  unfold Rotates
  rw [hq]
  refine ⟨?_,ha,hb,hc⟩
  have h1 := form_rotate L q x y z
  rw [ha,hb,hc,hq] at h1
  apply mul_left_cancel₀ (show (p:ℤ)^2 ≠ 0 from pow_ne_zero _ (by omega))
  rw [← h1]
  simp only [form]
  ring

set_option maxHeartbeats 2500000 in
theorem rotate8 {n L : ℕ} (hn : n%8 = 1) (hs : ¬IsSquare n) (hl : L = 1 ∨ L = 2)
    {x y z : ℤ} (e : (n:ℤ) = form L x y z) :
    ∃ (q : V) (a b c : ℤ), norm L q%8 = 7 ∧ Rotates L x y z a b c q := by
  obtain ⟨p,s,hp,hp8,h0,h1,h2⟩ := prime8 hn hs hl
  rw [e,← norm_vec] at h0 h1 h2
  have h : HasDivisor L (vec L s x y z) p := by
    rcases hl with rfl|rfl
    · exact divisor_one hp _ h0 h1 h2
    · exact divisor_two hp (by omega) _ h0 h1 h2
  obtain ⟨q,a,b,c,hq,hr⟩ := rotate_aux hp (by omega) (by omega) h
  exact ⟨q,a,b,c,by omega,hr⟩

set_option maxHeartbeats 2500000 in
theorem rotate24 {n : ℕ} (hn : n%24 = 1) (hs : ¬IsSquare n)
    {x y z : ℤ} (e : (n:ℤ) = form 3 x y z) :
    ∃ (q : V) (a b c : ℤ), norm 3 q%24 = 23 ∧ Rotates 3 x y z a b c q := by
  obtain ⟨p,s,hp,hp24,h0,h1,h2⟩ := prime24 hn hs
  rw [e,← norm_vec] at h0 h1 h2
  obtain ⟨q,a,b,c,hq,hr⟩ := rotate_aux hp (by omega) (by omega)
    (L:=3) (s:=s) (x:=x) (y:=y) (z:=z) (divisor_three hp (by omega) _ h0 h1 h2)
  exact ⟨q,a,b,c,by omega,hr⟩

end Octahedral.Rotation

-- Extension/RotationParity.lean
/-
Congruences for the rotations. In form 1 both even coordinates
change by 2 modulo 4, and in form 2 the last coordinate changes
by 4 modulo 8. In form 3 divisibility by 3 can be transferred
from the odd coordinate to the even one.
-/
namespace Octahedral.Rotation

open Binary

set_option maxHeartbeats 2500000 in
theorem sq8 (x : ℤ) :
    (x%4 = 0 ∧ x^2%8 = 0) ∨ (x%4 = 2 ∧ x^2%8 = 4) ∨
    (x%2 = 1 ∧ x^2%8 = 1) := by
  have e := (Int.mod_modEq x 8).pow 2
  unfold Int.ModEq at e
  have h : x%8 = 0 ∨ x%8 = 1 ∨ x%8 = 2 ∨ x%8 = 3 ∨
      x%8 = 4 ∨ x%8 = 5 ∨ x%8 = 6 ∨ x%8 = 7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> rw [h] at e <;> norm_num at e <;> omega

set_option maxHeartbeats 2500000 in
theorem pair_one {a b c d : ℤ} (h : (a^2+b^2+c^2+d^2)%4 = 3) :
    (a*b+c*d)%2 = 1 := by
  have := sq4 a
  have := sq4 b
  have := sq4 c
  have := sq4 d
  have h' : (a%2 = 0 ∧ b%2 = 1 ∧ c%2 = 1 ∧ d%2 = 1) ∨
      (a%2 = 1 ∧ b%2 = 0 ∧ c%2 = 1 ∧ d%2 = 1) ∨
      (a%2 = 1 ∧ b%2 = 1 ∧ c%2 = 0 ∧ d%2 = 1) ∨
      (a%2 = 1 ∧ b%2 = 1 ∧ c%2 = 1 ∧ d%2 = 0) := by omega
  have hm := ((Int.mod_modEq a 2).mul (Int.mod_modEq b 2)).add
              ((Int.mod_modEq c 2).mul (Int.mod_modEq d 2))
  unfold Int.ModEq at hm
  rw [← hm]
  rcases h' with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩ <;> rw [a,b,c,d] <;> decide

set_option maxHeartbeats 2500000 in
theorem change_four {p b u v w x y z : ℤ} (hp : p%8 = 7)
    (hx : x%2 = 1) (hy : y%2 = 0) (hz : z%2 = 0) (hu : u%2 = 1)
    (he : p*(b-y) = 2*(u*x-v*y+w*z)) : b%4 = (y+2)%4 := by
  have h1 := (show p ≡ -1 [ZMOD 4] by unfold Int.ModEq; omega).mul_right (b-y)
  have h2 := (show u ≡ 1 [ZMOD 2] from hu).mul (show x ≡ 1 [ZMOD 2] from hx)
  have h3 := (show y ≡ 0 [ZMOD 2] from hy).mul_left v
  have h4 := (show z ≡ 0 [ZMOD 2] from hz).mul_left w
  unfold Int.ModEq at h1 h2 h3 h4
  rw [he] at h1
  simp only [mul_zero,one_mul] at h2 h3 h4
  omega

set_option maxHeartbeats 2500000 in
theorem flip_one {q : V} {x y z a b c : ℤ} (hp : norm 1 q%8 = 7)
    (hx : x%2 = 1) (hy : y%2 = 0) (hz : z%2 = 0)
    (hr : Rotates 1 x y z a b c q) :
    b%4 = (y+2)%4 ∧ c%4 = (z+2)%4 := by
  obtain ⟨_,_,hb,hc⟩ := hr
  have h1 : (q.a*q.d+q.b*q.c)%2 = 1 := pair_one (by unfold norm at hp; omega)
  have h2 : (q.b*q.d-q.a*q.c)%2 = 1 := by
    have : (q.b*q.d+q.a*q.c)%2 = 1 := pair_one (by unfold norm at hp; omega)
    omega
  constructor
  · apply change_four (v:=q.b^2+q.d^2) (w:=q.c*q.d-q.a*q.b) hp hx hy hz h1
    unfold B norm at hb
    unfold norm
    linear_combination -hb
  · apply change_four (v:=q.b^2+q.c^2) (w:=q.a*q.b+q.c*q.d) hp hx hz hy h2
    unfold C norm at hc
    unfold norm
    linear_combination -hc

set_option maxHeartbeats 2500000 in
theorem double_odd {a b : ℤ} (ha : a%4 = 2) (hb : b%2 = 1) : (a*b)%4 = 2 := by
  have h := (show a ≡ 2 [ZMOD 4] from ha).mul_right b
  unfold Int.ModEq at h
  omega

set_option maxHeartbeats 2500000 in
theorem pair_two {q : V} (hp : norm 2 q%8 = 7) :
    (q.a*q.b+2*q.c*q.d)%4 = 2 := by
  unfold norm at hp
  have := sq8 q.a
  have := sq8 q.b
  have := sq4 q.c
  have := sq4 q.d
  have h1 : (q.a%4 = 2 ∧ q.b%2 = 1) ∨ (q.b%4 = 2 ∧ q.a%2 = 1) := by omega
  have h2 : q.c%2 = 0 ∨ q.d%2 = 0 := by omega
  have h3 : (q.a*q.b)%4 = 2 := by
    rcases h1 with ⟨h,h'⟩|⟨h,h'⟩
    · exact double_odd h h'
    · rw [mul_comm]; exact double_odd h h'
  have h4 : (q.c*q.d)%2 = 0 := by
    rcases h2 with h|h
    · simpa [Int.ModEq] using (show q.c ≡ 0 [ZMOD 2] from h).mul_right q.d
    · simpa [Int.ModEq] using (show q.d ≡ 0 [ZMOD 2] from h).mul_left q.c
  rw [_root_.mul_assoc (2:ℤ)]
  omega

set_option maxHeartbeats 2500000 in
theorem change_eight {p c u v w x y z : ℤ} (hp : p%8 = 7)
    (hx : x%2 = 0) (hy : y%2 = 1) (hz : z%4 = 0) (hu : u%4 = 2)
    (he : p*(c-z) = 2*(2*w*x+u*y-v*z)) : c%8 = (z+4)%8 := by
  have h1 := (show p ≡ -1 [ZMOD 8] by unfold Int.ModEq; omega).mul_right (c-z)
  have h2 := double_odd hu hy
  have h3 := (show x ≡ 0 [ZMOD 2] from hx).mul_left w
  have h4 := (show z ≡ 0 [ZMOD 4] from hz).mul_left v
  unfold Int.ModEq at h1 h3 h4
  rw [he,_root_.mul_assoc (2:ℤ) w] at h1
  simp only [mul_zero] at h3 h4
  omega

set_option maxHeartbeats 2500000 in
theorem flip_two {q : V} {x y z a b c : ℤ} (hp : norm 2 q%8 = 7)
    (hx : x%2 = 0) (hy : y%2 = 1) (hz : z%4 = 0)
    (hr : Rotates 2 x y z a b c q) : c%8 = (z+4)%8 := by
  obtain ⟨_,_,_,hc⟩ := hr
  apply change_eight (v:=q.b^2+2*q.c^2) (w:=q.b*q.d-q.a*q.c) hp hx hy hz (pair_two hp)
  unfold C norm at hc
  unfold norm
  linear_combination -hc

set_option maxHeartbeats 2500000 in
theorem flip_three {q : V} {x y z a b c : ℤ} (hp : norm 3 q%24 = 23)
    (hy : y%3 = 0) (hz : z%2 = 0) (hr : Rotates 3 x y z a b c q) :
    c%6 = 0 := by
  obtain ⟨_,_,_,hc⟩ := hr
  let d := q.a^2-q.b^2+3*(q.d^2-q.c^2)
  have hd : d%3 = 0 := by
    have := sq3 q.a
    have := sq3 q.b
    unfold norm at hp
    unfold d
    omega
  have h1 := (show norm 3 q ≡ -1 [ZMOD 6] by unfold Int.ModEq; omega).mul_right c
  have h2 := (show y ≡ 0 [ZMOD 3] from hy).mul_left (q.a*q.b+3*q.c*q.d)
  have h3 := (show d ≡ 0 [ZMOD 3] from hd).mul_right z
  have h4 := (show z ≡ 0 [ZMOD 2] from hz).mul_left d
  unfold Int.ModEq at h1 h2 h3 h4
  simp only [mul_zero,zero_mul] at h2 h3 h4
  rw [← hc] at h1
  unfold C at h1
  rw [_root_.mul_assoc (2:ℤ) (q.a*q.b+3*q.c*q.d)] at h1
  rw [show (2:ℤ)*3 = 6 by decide, _root_.mul_assoc (6:ℤ)] at h1
  have hd6 : (d*z)%6 = 0 := by omega
  have h2' : (2*((q.a*q.b+3*q.c*q.d)*y))%6 = 0 := by omega
  have hh : (-1*c)%6 = 0 := by
    rw [← h1,Int.add_emod,hd6,Int.add_emod (6*_ : ℤ),h2']
    simp
  omega

end Octahedral.Rotation

-- Extension/ThreeSquaresLib/Main.lean
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-
# The three squares theorem

**Gauss–Legendre.** A natural number is a sum of three squares if and only if it is not of the form
`4^a (8 b + 7)` (`sum_three_sq_iff`). Necessity: squares are `0, 1, 4 (mod 8)`, and a sum of three
squares divisible by `4` has all three terms even. Sufficiency: remove factors `4`, then use the
unimodular form of `ThreeSquaresLib.Construct` with the parameters of `ThreeSquaresLib.Arith`.
-/

namespace ThreeSquares

theorem sum_three_sq_emod_eight_ne_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have key : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ 7 := by decide
  intro h
  apply key x y z
  have h' : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 8) = ((7 : ℤ) : ZMod 8) := by
    rw [ZMod.intCast_eq_intCast_iff']
    simpa using h
  push_cast at h'
  exact h'

theorem even_of_sum_three_sq_four_dvd {x y z : ℤ} (h : 4 ∣ x ^ 2 + y ^ 2 + z ^ 2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have key : ∀ a b c : ZMod 4, a ^ 2 + b ^ 2 + c ^ 2 = 0 →
      (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) ∧ (c = 0 ∨ c = 2) := by decide
  have h0 : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by exact_mod_cast h)
  push_cast at h0
  have even_of : ∀ w : ℤ, ((w : ZMod 4) = 0 ∨ (w : ZMod 4) = 2) → 2 ∣ w := by
    intro w hw
    rcases hw with hw | hw
    · have : (4 : ℤ) ∣ w := (ZMod.intCast_zmod_eq_zero_iff_dvd w 4).mp hw
      exact dvd_trans (by norm_num) this
    · have hw' : ((w - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [hw]; ring
      have : (4 : ℤ) ∣ w - 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hw'
      have : (2 : ℤ) ∣ w - 2 := dvd_trans (by norm_num) this
      have := dvd_add this (dvd_refl (2 : ℤ))
      simpa using this
  obtain ⟨hx, hy, hz⟩ := key _ _ _ h0
  exact ⟨even_of x hx, even_of y hy, even_of z hz⟩

/- **Necessity.** No number of the form `4^a (8 b + 7)` is a sum of three squares. -/
theorem not_sum_three_sq (a b : ℕ) :
    ∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 ≠ 4 ^ a * (8 * b + 7) := by
  induction a with
  | zero =>
    intro x y z h
    apply sum_three_sq_emod_eight_ne_seven x y z
    rw [h]
    omega
  | succ a ih =>
    intro x y z h
    have h4 : (4 : ℤ) ∣ x ^ 2 + y ^ 2 + z ^ 2 := by
      rw [h]; exact ⟨4 ^ a * (8 * b + 7), by ring⟩
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩ := even_of_sum_three_sq_four_dvd h4
    apply ih x' y' z'
    have : 4 * (x' ^ 2 + y' ^ 2 + z' ^ 2) = 4 * (4 ^ a * (8 * b + 7)) := by
      rw [← mul_assoc, ← pow_succ']
      linarith [h]
    linarith

/- **Sufficiency.** A natural number not of the form `4^a (8 b + 7)` is a sum of three squares. -/
theorem sum_three_sq_of_not (n : ℕ) (h : ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, 0, 0, by norm_num⟩
    by_cases h4 : n % 4 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
      have hm : ¬ ∃ a b : ℕ, m = 4 ^ a * (8 * b + 7) := by
        rintro ⟨a, b, rfl⟩
        exact h ⟨a + 1, b, by ring⟩
      obtain ⟨x, y, z, hxyz⟩ := ih m (by omega) hm
      exact ⟨2 * x, 2 * y, 2 * z, by push_cast; rw [← hxyz]; ring⟩
    · have h8 : n % 8 ≠ 7 := by
        intro h8
        exact h ⟨0, n / 8, by omega⟩
      obtain ⟨a, b, ha, hd, hdvd⟩ := exists_param h4 h8
      exact sum_three_sq_of_dvd n ha hd hdvd

/- **The three squares theorem (Gauss–Legendre).** -/
theorem sum_three_sq_iff (n : ℕ) :
    (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) ↔ ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7) := by
  constructor
  · rintro ⟨x, y, z, hxyz⟩ ⟨a, b, rfl⟩
    exact not_sum_three_sq a b x y z (by exact_mod_cast hxyz)
  · intro h
    obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_not n h
    refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_⟩
    have : ((x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 : ℕ) : ℤ) = n := by
      push_cast
      rw [sq_abs, sq_abs, sq_abs]
      exact hxyz
    exact_mod_cast this

/- Every `n ≡ 3 (mod 8)` is a sum of three integer squares. -/
theorem exists_sum_sq_of_mod_eight_eq_three (n : ℕ) (hn : n % 8 = 3) :
    ∃ x : Fin 3 → ℤ, ∑ i, x i ^ 2 = n := by
  obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_not n (by
    rintro ⟨a, b, rfl⟩
    rcases a with _ | a
    · simp at hn
    · have h4 : 4 ∣ 4 ^ (a + 1) * (8 * b + 7) := ⟨4 ^ a * (8 * b + 7), by ring⟩
      omega)
  exact ⟨![x, y, z], by simp [Fin.sum_univ_three, hxyz]⟩

end ThreeSquares

-- Extension/ThreeRegular.lean
namespace Octahedral

/- The three-squares obstruction is detected by a single positive modulus. -/
theorem three_obstruction (a b : ℕ) :
    ¬ HasMod 1 1 1 (4^a * (8*b+7)) (4^a * 8) := by
  rintro ⟨x,y,z,h⟩
  simp only [one_mul] at h
  have hp : 0 < (4 : ℕ)^a := by positivity
  have hd : 4^a ∣ x^2+y^2+z^2 :=
    ((h.of_dvd (dvd_mul_right _ _)).dvd_iff (dvd_refl _)).mpr (dvd_mul_right _ _)
  obtain ⟨u, hu⟩ := hd
  rw [hu] at h
  have hr : u ≡ 8*b+7 [MOD 8] := Nat.ModEq.mul_left_cancel' hp.ne' h
  unfold Nat.ModEq at hr
  have hsum : ∃ i j k : ℕ, i^2+j^2+k^2 = 4^a * u := ⟨x,y,z,hu⟩
  exact (ThreeSquares.sum_three_sq_iff _).mp hsum ⟨a,u/8, by
    rw [show 8*(u/8)+7 = u by omega]⟩

/- The (1,1,1) entry of the table, without a regularity assumption. -/
theorem three_regular : DiagonalRegular 1 1 1 := by
  intro t loc
  obtain ⟨x,y,z,he⟩ := (ThreeSquares.sum_three_sq_iff t).mpr (by
    rintro ⟨a,b,rfl⟩
    exact three_obstruction a b (loc _ (by positivity)))
  exact ⟨x,y,z,by simpa only [one_mul] using he.symm⟩

end Octahedral

-- Extension/RegularTable.lean
/-
Each step contains the multiplier, denominator, modulus, period, mask,
forward matrix and all reverse matrices. Each tuple is checked by the
kernel before the transfer theorem can be used. Matrices are row-major.
-/
namespace Octahedral.Transfer

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_1_1 : Regular (1,1,1) := three_regular

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_1_4 : Regular (1,1,4) :=
  transfer (g := (1,1,1)) ⟨1,2,4,2,7,
    ((0,0,2),(1,0,0),(0,1,0)),
    [((0,2,0),(0,0,2),(1,0,0)),
     ((2,0,0),(0,0,2),(0,1,0)),
     ((2,0,0),(0,2,0),(0,0,1))]⟩
    (by decide +kernel) reg_1_1_1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_1_2 : Regular (1,1,2) :=
  transfer (g := (1,1,4)) ⟨2,2,2,2,1,
    ((1,1,0),(1,-1,0),(0,0,1)),
    [((1,1,0),(1,-1,0),(0,0,2))]⟩
    (by decide +kernel) reg_1_1_4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_4_4 : Regular (1,4,4) :=
  transfer (g := (1,1,4)) ⟨1,2,4,2,3,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,2,0),(1,0,0),(0,0,2)),
     ((2,0,0),(0,1,0),(0,0,2))]⟩
    (by decide +kernel) reg_1_1_4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_2_2 : Regular (1,2,2) :=
  transfer (g := (1,1,1)) ⟨1,2,2,2,3,
    ((0,1,1),(0,1,-1),(1,0,0)),
    [((0,0,2),(1,1,0),(1,-1,0)),
     ((0,2,0),(1,0,1),(1,0,-1)),
     ((2,0,0),(0,1,1),(0,1,-1))]⟩
    (by decide +kernel) reg_1_1_1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_3_6 : Regular (1,3,6) :=
  transfer (g := (1,1,2)) ⟨1,3,3,3,3,
    ((0,1,2),(1,0,0),(0,-1,1)),
    [((0,3,0),(1,0,-2),(1,0,1)),
     ((3,0,0),(0,1,2),(0,1,-1)),
     ((3,0,0),(0,1,-2),(0,1,1)),
     ((0,3,0),(1,0,2),(1,0,-1))]⟩
    (by decide +kernel) reg_1_1_2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_2_3 : Regular (1,2,3) :=
  transfer (g := (1,3,6)) ⟨3,3,3,3,1,
    ((0,0,3),(1,0,0),(0,1,0)),
    [((0,3,0),(0,0,3),(1,0,0))]⟩
    (by decide +kernel) reg_1_3_6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_2_3_6 : Regular (2,3,6) :=
  transfer (g := (1,2,2)) ⟨1,3,3,3,5,
    ((0,1,2),(0,-1,1),(1,0,0)),
    [((0,0,3),(1,-2,0),(1,1,0)),
     ((0,3,0),(1,0,-2),(1,0,1)),
     ((0,3,0),(1,0,2),(1,0,-1)),
     ((0,0,3),(1,2,0),(1,-1,0))]⟩
    (by decide +kernel) reg_1_2_2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_2_6 : Regular (1,2,6) :=
  transfer (g := (2,3,6)) ⟨3,3,3,3,1,
    ((0,0,3),(1,0,0),(0,1,0)),
    [((0,3,0),(0,0,3),(1,0,0))]⟩
    (by decide +kernel) reg_2_3_6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_8_8 : Regular (1,8,8) :=
  transfer (g := (1,1,1)) ⟨1,4,8,4,19,
    ((0,2,2),(0,2,-2),(1,0,0)),
    [((0,0,4),(1,1,0),(1,-1,0)),
     ((0,4,0),(1,0,1),(1,0,-1)),
     ((4,0,0),(0,1,1),(0,1,-1))]⟩
    (by decide +kernel) reg_1_1_1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_2_8 : Regular (1,2,8) :=
  transfer (g := (1,1,1)) ⟨1,4,8,4,95,
    ((0,1,2),(0,-1,2),(1,0,0)),
    [((0,0,4),(2,-2,0),(1,1,0)),
     ((0,4,0),(2,0,-2),(1,0,1)),
     ((4,0,0),(0,2,2),(0,1,-1)),
     ((4,0,0),(0,2,-2),(0,1,1)),
     ((0,4,0),(2,0,2),(1,0,-1)),
     ((0,0,4),(2,2,0),(1,-1,0))]⟩
    (by decide +kernel) reg_1_1_1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_2_4 : Regular (1,2,4) :=
  transfer (g := (1,2,8)) ⟨2,2,2,2,1,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,2,0),(1,0,0),(0,0,2))]⟩
    (by decide +kernel) reg_1_2_8

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_4_8 : Regular (1,4,8) :=
  transfer (g := (1,2,4)) ⟨1,2,4,2,3,
    ((1,0,0),(0,0,2),(0,1,0)),
    [((2,0,0),(0,0,2),(0,1,0))]⟩
    (by decide +kernel) reg_1_2_4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_5_5 : Regular (1,5,5) :=
  transfer (g := (1,1,1)) ⟨1,5,5,5,19,
    ((0,2,1),(0,1,-2),(1,0,0)),
    [((0,0,5),(2,1,0),(1,-2,0)),
     ((0,5,0),(2,0,1),(1,0,-2)),
     ((5,0,0),(0,2,-1),(0,1,2)),
     ((5,0,0),(0,2,1),(0,1,-2)),
     ((0,5,0),(2,0,-1),(1,0,2)),
     ((0,0,5),(2,-1,0),(1,2,0))]⟩
    (by decide +kernel) reg_1_1_1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_1_5 : Regular (1,1,5) :=
  transfer (g := (1,5,5)) ⟨5,5,5,5,1,
    ((0,0,5),(1,0,0),(0,1,0)),
    [((0,5,0),(0,0,5),(1,0,0))]⟩
    (by decide +kernel) reg_1_5_5

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_1_8 : Regular (1,1,8) :=
  transfer (g := (1,1,1)) ⟨2,4,16,8,1301,
    ((0,0,4),(1,1,0),(1,-1,0)),
    [((0,2,2),(0,2,-2),(1,0,0)),
     ((2,0,2),(2,0,-2),(0,1,0)),
     ((2,2,0),(2,-2,0),(0,0,1))]⟩
    (by decide +kernel) reg_1_1_1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_3_8_24 : Regular (3,8,24) :=
  transfer (g := (1,1,1)) ⟨1,12,12,12,2313,
    ((1,0,4),(-1,2,2),(-1,-2,2)),
    [((4,-4,-4),(0,3,-3),(2,1,1)),
     ((4,-4,-4),(3,3,0),(1,-1,2)),
     ((4,-4,4),(0,3,3),(2,1,-1)),
     ((4,-4,-4),(3,0,3),(1,2,-1)),
     ((4,-4,4),(3,0,-3),(1,2,1)),
     ((4,-4,4),(3,3,0),(1,-1,-2)),
     ((4,4,4),(0,3,-3),(2,-1,-1)),
     ((4,4,-4),(3,-3,0),(1,1,2)),
     ((4,4,4),(3,-3,0),(1,1,-2)),
     ((4,4,-4),(0,3,3),(2,-1,1)),
     ((4,4,4),(3,0,-3),(1,-2,1)),
     ((4,4,-4),(3,0,3),(1,-2,-1))]⟩
    (by decide +kernel) reg_1_1_1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_8_24 : Regular (1,8,24) :=
  transfer (g := (3,8,24)) ⟨3,3,3,3,1,
    ((1,0,0),(0,0,3),(0,1,0)),
    [((3,0,0),(0,0,3),(0,1,0))]⟩
    (by decide +kernel) reg_3_8_24

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_2_16 : Regular (1,2,16) :=
  transfer (g := (1,1,1)) ⟨2,8,32,16,21303637,
    ((0,2,0),(1,0,4),(-1,0,4)),
    [((0,4,-4),(4,0,0),(0,1,1)),
     ((4,-4,0),(0,0,4),(1,1,0)),
     ((0,4,4),(4,0,0),(0,1,-1)),
     ((4,0,-4),(0,4,0),(1,0,1)),
     ((4,0,4),(0,4,0),(1,0,-1)),
     ((4,4,0),(0,0,4),(1,-1,0))]⟩
    (by decide +kernel) reg_1_1_1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_8_16 : Regular (1,8,16) :=
  transfer (g := (1,2,16)) ⟨1,2,4,2,3,
    ((1,0,0),(0,2,0),(0,0,1)),
    [((2,0,0),(0,1,0),(0,0,2))]⟩
    (by decide +kernel) reg_1_2_16

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_16_24 (h : Regular (1,6,16)) : Regular (1,16,24) :=
  transfer (g := (1,6,16)) ⟨1,2,4,2,3,
    ((1,0,0),(0,0,2),(0,1,0)),
    [((2,0,0),(0,0,2),(0,1,0))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_2_3_8 (h : Regular (1,6,16)) : Regular (2,3,8) :=
  transfer (g := (1,6,16)) ⟨2,2,2,2,1,
    ((2,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,2,0),(0,0,2))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_3_8_8 (h : Regular (1,6,16)) : Regular (3,8,8) :=
  transfer (g := (2,3,8)) ⟨1,2,4,2,9,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,2,0),(1,0,0),(0,0,2))]⟩
    (by decide +kernel) (reg_2_3_8 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_4_6 (h : Regular (1,6,16)) : Regular (1,4,6) :=
  transfer (g := (2,3,8)) ⟨2,2,2,2,1,
    ((1,0,0),(0,0,2),(0,1,0)),
    [((2,0,0),(0,0,2),(0,1,0))]⟩
    (by decide +kernel) (reg_2_3_8 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_4_24 (h : Regular (1,6,16)) : Regular (1,4,24) :=
  transfer (g := (1,4,6)) ⟨1,2,4,2,3,
    ((1,0,0),(0,1,0),(0,0,2)),
    [((2,0,0),(0,2,0),(0,0,1))]⟩
    (by decide +kernel) (reg_1_4_6 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_2_2_3 (h : Regular (1,6,16)) : Regular (2,2,3) :=
  transfer (g := (1,4,6)) ⟨2,2,2,2,1,
    ((2,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,2,0),(0,0,2))]⟩
    (by decide +kernel) (reg_1_4_6 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_3_4_4 (h : Regular (1,6,16)) : Regular (3,4,4) :=
  transfer (g := (2,2,3)) ⟨1,2,4,2,9,
    ((0,1,1),(0,1,-1),(1,0,0)),
    [((0,0,2),(1,1,0),(1,-1,0))]⟩
    (by decide +kernel) (reg_2_2_3 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_1_6 (h : Regular (1,6,16)) : Regular (1,1,6) :=
  transfer (g := (2,2,3)) ⟨2,2,2,2,1,
    ((1,0,0),(0,1,0),(0,0,2)),
    [((2,0,0),(0,2,0),(0,0,1))]⟩
    (by decide +kernel) (reg_2_2_3 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_1_3 (h : Regular (1,6,16)) : Regular (1,1,3) :=
  transfer (g := (1,1,6)) ⟨2,2,2,2,1,
    ((1,1,0),(1,-1,0),(0,0,1)),
    [((1,1,0),(1,-1,0),(0,0,2))]⟩
    (by decide +kernel) (reg_1_1_6 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_3_3 (h : Regular (1,6,16)) : Regular (1,3,3) :=
  transfer (g := (1,1,3)) ⟨3,3,3,3,1,
    ((0,3,0),(0,0,3),(1,0,0)),
    [((0,0,3),(1,0,0),(0,1,0))]⟩
    (by decide +kernel) (reg_1_1_3 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_6_6 (h : Regular (1,6,16)) : Regular (1,6,6) :=
  transfer (g := (2,2,3)) ⟨3,3,3,3,1,
    ((0,3,0),(0,0,3),(1,0,0)),
    [((0,0,3),(1,0,0),(0,1,0))]⟩
    (by decide +kernel) (reg_2_2_3 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_12_12 (h : Regular (1,6,16)) : Regular (1,12,12) :=
  transfer (g := (1,6,6)) ⟨1,2,4,2,3,
    ((1,0,0),(0,1,1),(0,1,-1)),
    [((2,0,0),(0,1,1),(0,1,-1))]⟩
    (by decide +kernel) (reg_1_6_6 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_2_3_3 (h : Regular (1,6,16)) : Regular (2,3,3) :=
  transfer (g := (1,6,6)) ⟨2,2,2,2,1,
    ((2,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,2,0),(0,0,2))]⟩
    (by decide +kernel) (reg_1_6_6 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_6_24 (h : Regular (1,6,16)) : Regular (1,6,24) :=
  transfer (g := (2,3,8)) ⟨3,3,3,3,1,
    ((0,3,0),(1,0,0),(0,0,3)),
    [((0,3,0),(1,0,0),(0,0,1))]⟩
    (by decide +kernel) (reg_2_3_8 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_24_24 (h : Regular (1,6,16)) : Regular (1,24,24) :=
  transfer (g := (1,6,24)) ⟨1,2,4,2,3,
    ((1,0,0),(0,2,0),(0,0,1)),
    [((2,0,0),(0,1,0),(0,0,2))]⟩
    (by decide +kernel) (reg_1_6_24 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_2_3_12 (h : Regular (1,6,16)) : Regular (2,3,12) :=
  transfer (g := (1,6,24)) ⟨2,2,2,2,1,
    ((2,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,2,0),(0,0,2))]⟩
    (by decide +kernel) (reg_1_6_24 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_3_8_12 (h : Regular (1,6,16)) : Regular (3,8,12) :=
  transfer (g := (2,3,12)) ⟨1,2,4,2,9,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,2,0),(1,0,0),(0,0,2))]⟩
    (by decide +kernel) (reg_2_3_12 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_2_3_48 (h : Regular (1,6,16)) : Regular (2,3,48) :=
  transfer (g := (1,6,16)) ⟨3,3,3,3,1,
    ((0,3,0),(1,0,0),(0,0,3)),
    [((0,3,0),(1,0,0),(0,0,1))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_3_8_48 (h : Regular (1,6,16)) : Regular (3,8,48) :=
  transfer (g := (2,3,48)) ⟨1,2,4,2,9,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,2,0),(1,0,0),(0,0,2))]⟩
    (by decide +kernel) (reg_2_3_48 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_3_9 (h : Regular (1,6,16)) : Regular (1,3,9) :=
  transfer (g := (1,1,3)) ⟨1,3,3,3,3,
    ((0,0,3),(1,0,0),(0,1,0)),
    [((0,3,0),(0,0,3),(1,0,0)),
     ((3,0,0),(0,0,3),(0,1,0))]⟩
    (by decide +kernel) (reg_1_1_3 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_6_9 (h : Regular (1,6,16)) : Regular (1,6,9) :=
  transfer (g := (1,1,6)) ⟨1,3,3,3,3,
    ((0,0,3),(1,0,0),(0,1,0)),
    [((0,3,0),(0,0,3),(1,0,0)),
     ((3,0,0),(0,0,3),(0,1,0))]⟩
    (by decide +kernel) (reg_1_1_6 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_2_3_18 (h : Regular (1,6,16)) : Regular (2,3,18) :=
  transfer (g := (2,2,3)) ⟨1,3,3,3,5,
    ((0,0,3),(1,0,0),(0,1,0)),
    [((0,3,0),(0,0,3),(1,0,0)),
     ((3,0,0),(0,0,3),(0,1,0))]⟩
    (by decide +kernel) (reg_2_2_3 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_3_4_36 (h : Regular (1,6,16)) : Regular (3,4,36) :=
  transfer (g := (3,4,4)) ⟨1,3,3,3,3,
    ((1,0,0),(0,0,3),(0,1,0)),
    [((3,0,0),(0,0,3),(0,1,0)),
     ((3,0,0),(0,3,0),(0,0,1))]⟩
    (by decide +kernel) (reg_3_4_4 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_3_8_72 (h : Regular (1,6,16)) : Regular (3,8,72) :=
  transfer (g := (3,8,8)) ⟨1,3,3,3,5,
    ((1,0,0),(0,0,3),(0,1,0)),
    [((3,0,0),(0,0,3),(0,1,0)),
     ((3,0,0),(0,3,0),(0,0,1))]⟩
    (by decide +kernel) (reg_3_8_8 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_10_30 (h : Regular (1,40,120)) : Regular (1,10,30) :=
  transfer (g := (1,40,120)) ⟨4,2,2,2,1,
    ((2,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,2,0),(0,0,2))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_2_5_15 (h : Regular (1,40,120)) : Regular (2,5,15) :=
  transfer (g := (1,10,30)) ⟨2,2,2,2,1,
    ((2,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,2,0),(0,0,2))]⟩
    (by decide +kernel) (reg_1_10_30 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_3_10_30 (h : Regular (1,40,120)) : Regular (3,10,30) :=
  transfer (g := (1,10,30)) ⟨3,3,3,3,1,
    ((3,0,0),(0,0,3),(0,1,0)),
    [((1,0,0),(0,0,3),(0,1,0))]⟩
    (by decide +kernel) (reg_1_10_30 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_5_6_15 (h : Regular (1,40,120)) : Regular (5,6,15) :=
  transfer (g := (3,10,30)) ⟨2,2,2,2,1,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,2,0),(1,0,0),(0,0,2))]⟩
    (by decide +kernel) (reg_3_10_30 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_3_40_120 (h : Regular (1,40,120)) : Regular (3,40,120) :=
  transfer (g := (1,40,120)) ⟨3,3,3,3,1,
    ((3,0,0),(0,0,3),(0,1,0)),
    [((1,0,0),(0,0,3),(0,1,0))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_3_10 (h : Regular (1,40,120)) : Regular (1,3,10) :=
  transfer (g := (2,5,15)) ⟨5,5,5,5,1,
    ((0,0,5),(1,0,0),(0,1,0)),
    [((0,5,0),(0,0,5),(1,0,0))]⟩
    (by decide +kernel) (reg_2_5_15 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_3_30 (h : Regular (1,40,120)) : Regular (1,3,30) :=
  transfer (g := (1,3,10)) ⟨3,3,3,3,1,
    ((0,3,0),(1,0,0),(0,0,3)),
    [((0,3,0),(1,0,0),(0,0,1))]⟩
    (by decide +kernel) (reg_1_3_10 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_2_5_6 (h : Regular (1,40,120)) : Regular (2,5,6) :=
  transfer (g := (1,10,30)) ⟨5,5,5,5,1,
    ((0,5,0),(1,0,0),(0,0,1)),
    [((0,5,0),(1,0,0),(0,0,5))]⟩
    (by decide +kernel) (reg_1_10_30 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_2_6_15 (h : Regular (1,40,120)) : Regular (2,6,15) :=
  transfer (g := (2,5,6)) ⟨3,3,3,3,1,
    ((0,3,0),(0,0,3),(1,0,0)),
    [((0,0,3),(1,0,0),(0,1,0))]⟩
    (by decide +kernel) (reg_2_5_6 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_5_8_24 (h : Regular (1,40,120)) : Regular (5,8,24) :=
  transfer (g := (1,40,120)) ⟨5,5,5,5,1,
    ((5,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,5,0),(0,0,5))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_8_15_24 (h : Regular (1,40,120)) : Regular (8,15,24) :=
  transfer (g := (5,8,24)) ⟨3,3,3,3,1,
    ((0,3,0),(0,0,3),(1,0,0)),
    [((0,0,3),(1,0,0),(0,1,0))]⟩
    (by decide +kernel) (reg_5_8_24 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_1_12 (h : Regular (1,1,24)) : Regular (1,1,12) :=
  transfer (g := (1,1,24)) ⟨2,2,2,2,1,
    ((1,1,0),(1,-1,0),(0,0,1)),
    [((1,1,0),(1,-1,0),(0,0,2))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_3_3_4 (h : Regular (1,1,24)) : Regular (3,3,4) :=
  transfer (g := (1,1,12)) ⟨3,3,3,3,1,
    ((3,0,0),(0,3,0),(0,0,1)),
    [((1,0,0),(0,1,0),(0,0,3))]⟩
    (by decide +kernel) (reg_1_1_12 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_3_3_8 (h : Regular (1,1,24)) : Regular (3,3,8) :=
  transfer (g := (1,1,24)) ⟨3,3,3,3,1,
    ((3,0,0),(0,3,0),(0,0,1)),
    [((1,0,0),(0,1,0),(0,0,3))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_4_12 (h : Regular (1,1,24)) : Regular (1,4,12) :=
  transfer (g := (1,1,12)) ⟨1,2,4,2,3,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,2,0),(1,0,0),(0,0,2)),
     ((2,0,0),(0,1,0),(0,0,2))]⟩
    (by decide +kernel) (reg_1_1_12 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_3_4_12 (h : Regular (1,1,24)) : Regular (3,4,12) :=
  transfer (g := (1,4,12)) ⟨3,3,3,3,1,
    ((3,0,0),(0,0,3),(0,1,0)),
    [((1,0,0),(0,0,3),(0,1,0))]⟩
    (by decide +kernel) (reg_1_4_12 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_9_12 (h : Regular (1,1,24)) : Regular (1,9,12) :=
  transfer (g := (1,1,12)) ⟨1,3,3,3,3,
    ((0,3,0),(1,0,0),(0,0,1)),
    [((0,3,0),(1,0,0),(0,0,3)),
     ((3,0,0),(0,1,0),(0,0,3))]⟩
    (by decide +kernel) (reg_1_1_12 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_9_24 (h : Regular (1,1,24)) : Regular (1,9,24) :=
  transfer (g := (1,1,24)) ⟨1,3,3,3,3,
    ((0,3,0),(1,0,0),(0,0,1)),
    [((0,3,0),(1,0,0),(0,0,3)),
     ((3,0,0),(0,1,0),(0,0,3))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_2_5_10 (h : Regular (5,8,40)) : Regular (2,5,10) :=
  transfer (g := (5,8,40)) ⟨4,2,2,2,1,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,2,0),(1,0,0),(0,0,2))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_5_10 (h : Regular (5,8,40)) : Regular (1,5,10) :=
  transfer (g := (2,5,10)) ⟨2,2,2,2,1,
    ((1,0,0),(0,0,2),(0,1,0)),
    [((2,0,0),(0,0,2),(0,1,0))]⟩
    (by decide +kernel) (reg_2_5_10 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_2_5 (h : Regular (5,8,40)) : Regular (1,2,5) :=
  transfer (g := (1,5,10)) ⟨5,5,5,5,1,
    ((0,0,5),(1,0,0),(0,1,0)),
    [((0,5,0),(0,0,5),(1,0,0))]⟩
    (by decide +kernel) (reg_1_5_10 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_2_10 (h : Regular (5,8,40)) : Regular (1,2,10) :=
  transfer (g := (2,5,10)) ⟨5,5,5,5,1,
    ((0,0,5),(1,0,0),(0,1,0)),
    [((0,5,0),(0,0,5),(1,0,0))]⟩
    (by decide +kernel) (reg_2_5_10 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_8_40 (h : Regular (5,8,40)) : Regular (1,8,40) :=
  transfer (g := (5,8,40)) ⟨5,5,5,5,1,
    ((1,0,0),(0,0,5),(0,1,0)),
    [((5,0,0),(0,0,5),(0,1,0))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_4_16 (h : Regular (1,1,16)) : Regular (1,4,16) :=
  transfer (g := (1,1,16)) ⟨1,2,4,2,3,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,2,0),(1,0,0),(0,0,2)),
     ((2,0,0),(0,1,0),(0,0,2))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_16_16 (h : Regular (1,1,16)) : Regular (1,16,16) :=
  transfer (g := (1,1,16)) ⟨1,4,16,8,531,
    ((0,4,0),(1,0,0),(0,0,1)),
    [((0,4,0),(1,0,0),(0,0,4)),
     ((4,0,0),(0,1,0),(0,0,4))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_3_12 (h : Regular (1,3,36)) : Regular (1,3,12) :=
  transfer (g := (1,3,36)) ⟨3,3,3,3,1,
    ((0,3,0),(1,0,0),(0,0,1)),
    [((0,3,0),(1,0,0),(0,0,3))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_3_4 (h : Regular (1,3,36)) : Regular (1,3,4) :=
  transfer (g := (1,3,12)) ⟨3,3,3,3,1,
    ((0,3,0),(1,0,0),(0,0,1)),
    [((0,3,0),(1,0,0),(0,0,3))]⟩
    (by decide +kernel) (reg_1_3_12 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_1_9 (h : Regular (1,4,36)) : Regular (1,1,9) :=
  transfer (g := (1,4,36)) ⟨4,2,2,2,1,
    ((2,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,2,0),(0,0,2))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_9_9 (h : Regular (1,4,36)) : Regular (1,9,9) :=
  transfer (g := (1,1,9)) ⟨1,3,3,3,3,
    ((0,3,0),(1,0,0),(0,0,1)),
    [((0,3,0),(1,0,0),(0,0,3)),
     ((3,0,0),(0,1,0),(0,0,3))]⟩
    (by decide +kernel) (reg_1_1_9 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_6_18 (h : Regular (1,24,72)) : Regular (1,6,18) :=
  transfer (g := (1,24,72)) ⟨4,2,2,2,1,
    ((2,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,2,0),(0,0,2))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_2_3_9 (h : Regular (1,24,72)) : Regular (2,3,9) :=
  transfer (g := (1,6,18)) ⟨2,2,2,2,1,
    ((2,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,2,0),(0,0,2))]⟩
    (by decide +kernel) (reg_1_6_18 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_2_6_9 (h : Regular (8,9,24)) : Regular (2,6,9) :=
  transfer (g := (8,9,24)) ⟨4,2,2,2,1,
    ((1,0,0),(0,0,2),(0,1,0)),
    [((2,0,0),(0,0,2),(0,1,0))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_3_18 (h : Regular (8,9,24)) : Regular (1,3,18) :=
  transfer (g := (2,6,9)) ⟨2,2,2,2,1,
    ((1,0,0),(0,1,0),(0,0,2)),
    [((2,0,0),(0,2,0),(0,0,1))]⟩
    (by decide +kernel) (reg_2_6_9 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_3_16_48 (h : Regular (1,48,144)) : Regular (3,16,48) :=
  transfer (g := (1,48,144)) ⟨3,3,3,3,1,
    ((3,0,0),(0,1,0),(0,0,1)),
    [((1,0,0),(0,3,0),(0,0,3))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_16_48 (h : Regular (1,48,144)) : Regular (1,16,48) :=
  transfer (g := (3,16,48)) ⟨3,3,3,3,1,
    ((1,0,0),(0,0,3),(0,1,0)),
    [((3,0,0),(0,0,3),(0,1,0))]⟩
    (by decide +kernel) (reg_3_16_48 h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_8_32 (h : Regular (1,2,32)) : Regular (1,8,32) :=
  transfer (g := (1,2,32)) ⟨1,2,4,2,3,
    ((1,0,0),(0,2,0),(0,0,1)),
    [((2,0,0),(0,1,0),(0,0,2))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem reg_1_5_8 (h : Regular (1,5,40)) : Regular (1,5,8) :=
  transfer (g := (1,5,40)) ⟨5,5,5,5,1,
    ((0,5,0),(1,0,0),(0,0,1)),
    [((0,5,0),(1,0,0),(0,0,5))]⟩
    (by decide +kernel) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def provedForms : List Triple :=
  [(1,1,1),
   (1,1,2),
   (1,1,4),
   (1,1,5),
   (1,1,8),
   (1,2,2),
   (1,2,3),
   (1,2,4),
   (1,2,6),
   (1,2,8),
   (1,2,16),
   (1,3,6),
   (1,4,4),
   (1,4,8),
   (1,5,5),
   (1,8,8),
   (1,8,16),
   (1,8,24),
   (2,3,6),
   (3,8,24)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def remainingForms : List Triple :=
  [(1,6,16),
   (1,40,120),
   (1,1,24),
   (5,8,40),
   (1,1,16),
   (1,3,36),
   (1,4,36),
   (1,24,72),
   (8,9,24),
   (1,48,144),
   (1,2,32),
   (1,5,40),
   (1,5,25),
   (1,8,64)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def Remaining : Prop := ∀ t ∈ remainingForms, Regular t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem cons {x : Triple} {xs : List Triple} (hx : Regular x)
    (h : ∀ t ∈ xs, Regular t) : ∀ t ∈ x :: xs, Regular t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact hx
  · exact h _ ht

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem empty : ∀ t ∈ ([] : List Triple), Regular t := by simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem proved_regular : ∀ t ∈ provedForms, Regular t := by
  refine cons (reg_1_1_1) ?_
  refine cons (reg_1_1_2) ?_
  refine cons (reg_1_1_4) ?_
  refine cons (reg_1_1_5) ?_
  refine cons (reg_1_1_8) ?_
  refine cons (reg_1_2_2) ?_
  refine cons (reg_1_2_3) ?_
  refine cons (reg_1_2_4) ?_
  refine cons (reg_1_2_6) ?_
  refine cons (reg_1_2_8) ?_
  refine cons (reg_1_2_16) ?_
  refine cons (reg_1_3_6) ?_
  refine cons (reg_1_4_4) ?_
  refine cons (reg_1_4_8) ?_
  refine cons (reg_1_5_5) ?_
  refine cons (reg_1_8_8) ?_
  refine cons (reg_1_8_16) ?_
  refine cons (reg_1_8_24) ?_
  refine cons (reg_2_3_6) ?_
  refine cons (reg_3_8_24) ?_
  exact empty

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem table_regular (h : Remaining) : ∀ t ∈ listed, Regular t := by
  refine cons (reg_1_1_1) ?_
  refine cons (reg_1_1_2) ?_
  refine cons (reg_1_1_3 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_1_1_4) ?_
  refine cons (reg_1_1_5) ?_
  refine cons (reg_1_1_6 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_1_1_8) ?_
  refine cons (reg_1_1_9 (h (1,4,36) (by decide +kernel))) ?_
  refine cons (reg_1_1_12 (h (1,1,24) (by decide +kernel))) ?_
  refine cons (h (1,1,16) (by decide +kernel)) ?_
  refine cons (h (1,1,24) (by decide +kernel)) ?_
  refine cons (reg_1_2_2) ?_
  refine cons (reg_1_2_3) ?_
  refine cons (reg_1_2_4) ?_
  refine cons (reg_1_2_5 (h (5,8,40) (by decide +kernel))) ?_
  refine cons (reg_1_2_6) ?_
  refine cons (reg_1_2_8) ?_
  refine cons (reg_1_2_10 (h (5,8,40) (by decide +kernel))) ?_
  refine cons (reg_1_2_16) ?_
  refine cons (h (1,2,32) (by decide +kernel)) ?_
  refine cons (reg_1_3_3 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_1_3_4 (h (1,3,36) (by decide +kernel))) ?_
  refine cons (reg_1_3_6) ?_
  refine cons (reg_1_3_9 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_1_3_10 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (reg_1_3_12 (h (1,3,36) (by decide +kernel))) ?_
  refine cons (reg_1_3_18 (h (8,9,24) (by decide +kernel))) ?_
  refine cons (reg_1_3_30 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (h (1,3,36) (by decide +kernel)) ?_
  refine cons (reg_1_4_4) ?_
  refine cons (reg_1_4_6 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_1_4_8) ?_
  refine cons (reg_1_4_12 (h (1,1,24) (by decide +kernel))) ?_
  refine cons (reg_1_4_16 (h (1,1,16) (by decide +kernel))) ?_
  refine cons (reg_1_4_24 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (h (1,4,36) (by decide +kernel)) ?_
  refine cons (reg_1_5_5) ?_
  refine cons (reg_1_5_8 (h (1,5,40) (by decide +kernel))) ?_
  refine cons (reg_1_5_10 (h (5,8,40) (by decide +kernel))) ?_
  refine cons (h (1,5,25) (by decide +kernel)) ?_
  refine cons (h (1,5,40) (by decide +kernel)) ?_
  refine cons (reg_1_6_6 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_1_6_9 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (h (1,6,16) (by decide +kernel)) ?_
  refine cons (reg_1_6_18 (h (1,24,72) (by decide +kernel))) ?_
  refine cons (reg_1_6_24 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_1_8_8) ?_
  refine cons (reg_1_8_16) ?_
  refine cons (reg_1_8_24) ?_
  refine cons (reg_1_8_32 (h (1,2,32) (by decide +kernel))) ?_
  refine cons (reg_1_8_40 (h (5,8,40) (by decide +kernel))) ?_
  refine cons (h (1,8,64) (by decide +kernel)) ?_
  refine cons (reg_1_9_9 (h (1,4,36) (by decide +kernel))) ?_
  refine cons (reg_1_9_12 (h (1,1,24) (by decide +kernel))) ?_
  refine cons (reg_1_9_24 (h (1,1,24) (by decide +kernel))) ?_
  refine cons (reg_1_10_30 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (reg_1_12_12 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_1_16_16 (h (1,1,16) (by decide +kernel))) ?_
  refine cons (reg_1_16_24 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_1_16_48 (h (1,48,144) (by decide +kernel))) ?_
  refine cons (reg_1_24_24 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (h (1,24,72) (by decide +kernel)) ?_
  refine cons (h (1,40,120) (by decide +kernel)) ?_
  refine cons (h (1,48,144) (by decide +kernel)) ?_
  refine cons (reg_2_2_3 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_2_3_3 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_2_3_6) ?_
  refine cons (reg_2_3_8 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_2_3_9 (h (1,24,72) (by decide +kernel))) ?_
  refine cons (reg_2_3_12 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_2_3_18 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_2_3_48 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_2_5_6 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (reg_2_5_10 (h (5,8,40) (by decide +kernel))) ?_
  refine cons (reg_2_5_15 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (reg_2_6_9 (h (8,9,24) (by decide +kernel))) ?_
  refine cons (reg_2_6_15 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (reg_3_3_4 (h (1,1,24) (by decide +kernel))) ?_
  refine cons (reg_3_3_8 (h (1,1,24) (by decide +kernel))) ?_
  refine cons (reg_3_4_4 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_3_4_12 (h (1,1,24) (by decide +kernel))) ?_
  refine cons (reg_3_4_36 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_3_8_8 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_3_8_12 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_3_8_24) ?_
  refine cons (reg_3_8_48 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_3_8_72 (h (1,6,16) (by decide +kernel))) ?_
  refine cons (reg_3_10_30 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (reg_3_16_48 (h (1,48,144) (by decide +kernel))) ?_
  refine cons (reg_3_40_120 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (reg_5_6_15 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (reg_5_8_24 (h (1,40,120) (by decide +kernel))) ?_
  refine cons (h (5,8,40) (by decide +kernel)) ?_
  refine cons (h (8,9,24) (by decide +kernel)) ?_
  refine cons (reg_8_15_24 (h (1,40,120) (by decide +kernel))) ?_
  exact empty

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem jonesPall_iff : JonesPall ↔ Remaining := by
  have subset : remainingForms.all (fun t => decide (t ∈ listed)) = true := by
    decide +kernel
  constructor
  · intro jp t ht
    exact jp t.1 t.2.1 t.2.2 (of_decide_eq_true (List.all_eq_true.mp subset t ht))
  · exact fun h A B C hmem => table_regular h (A,B,C) hmem

end Octahedral.Transfer

-- Extension/SplitRows.lean
/-
Residue-dependent transfers in both directions. The last four certificates
are restricted to the residue classes indicated in their statements.
-/
namespace Octahedral.Split
open Transfer

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def bs_1_1_9 : List Branch :=
  [⟨true, (1,1,1), ⟨1,3,3,3,6,
      ((0,0,3),(0,1,0),(1,0,0)),
      [((0,0,3),(0,3,0),(1,0,0)),
       ((0,0,3),(3,0,0),(0,1,0)),
       ((0,3,0),(3,0,0),(0,0,1))]⟩⟩,
   ⟨false, (1,1,1), ⟨9,3,3,3,1,
      ((0,0,3),(0,3,0),(1,0,0)),
      [((0,0,3),(0,1,0),(1,0,0))]⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem row_1_1_9 : Regular (1,1,9) :=
  all_plan 3 3 bs_1_1_9
    ⟨reg_1_1_1, reg_1_1_1, trivial⟩ (by unfold checkPlan; decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def bs_1_9_9 : List Branch :=
  [⟨false, (1,1,1), ⟨9,3,3,3,1,
      ((0,0,3),(0,1,0),(1,0,0)),
      [((0,0,3),(0,3,0),(1,0,0))]⟩⟩,
   ⟨true, (1,1,1), ⟨1,3,3,3,2,
      ((0,0,3),(0,3,0),(1,0,0)),
      [((0,0,3),(0,1,0),(1,0,0)),
       ((0,3,0),(0,0,1),(1,0,0)),
       ((3,0,0),(0,0,1),(0,1,0))]⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem row_1_9_9 : Regular (1,9,9) :=
  all_plan 3 3 bs_1_9_9
    ⟨reg_1_1_1, reg_1_1_1, trivial⟩ (by unfold checkPlan; decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def bs_2_6_9 : List Branch :=
  [⟨true, (1,2,6), ⟨1,3,3,3,4,
      ((0,0,3),(1,0,0),(0,1,0)),
      [((0,3,0),(0,0,3),(1,0,0))]⟩⟩,
   ⟨false, (2,3,6), ⟨3,3,3,3,1,
      ((0,0,3),(1,0,0),(0,1,0)),
      [((0,3,0),(0,0,3),(1,0,0))]⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem row_2_6_9 : Regular (2,6,9) :=
  all_plan 3 3 bs_2_6_9
    ⟨reg_1_2_6, reg_2_3_6, trivial⟩ (by unfold checkPlan; decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def bs_1_6_18 : List Branch :=
  [⟨true, (1,2,6), ⟨1,3,3,3,2,
      ((1,0,0),(0,0,3),(0,1,0)),
      [((3,0,0),(0,0,3),(0,1,0))]⟩⟩,
   ⟨false, (2,3,6), ⟨3,3,3,3,1,
      ((0,3,0),(1,0,0),(0,0,1)),
      [((0,3,0),(1,0,0),(0,0,3))]⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem row_1_6_18 : Regular (1,6,18) :=
  all_plan 3 3 bs_1_6_18
    ⟨reg_1_2_6, reg_2_3_6, trivial⟩ (by unfold checkPlan; decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def bs_1_24_72 : List Branch :=
  [⟨true, (1,8,24), ⟨1,3,3,3,2,
      ((1,0,0),(0,0,3),(0,1,0)),
      [((3,0,0),(0,0,3),(0,1,0))]⟩⟩,
   ⟨false, (3,8,24), ⟨3,3,3,3,1,
      ((3,0,0),(0,1,0),(0,0,1)),
      [((1,0,0),(0,3,0),(0,0,3))]⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem row_1_24_72 : Regular (1,24,72) :=
  all_plan 3 3 bs_1_24_72
    ⟨reg_1_8_24, reg_3_8_24, trivial⟩ (by unfold checkPlan; decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def bs_8_9_24 : List Branch :=
  [⟨true, (1,8,24), ⟨1,3,3,3,4,
      ((0,3,0),(1,0,0),(0,0,1)),
      [((0,3,0),(1,0,0),(0,0,3))]⟩⟩,
   ⟨false, (3,8,24), ⟨3,3,3,3,1,
      ((0,0,3),(1,0,0),(0,1,0)),
      [((0,3,0),(0,0,3),(1,0,0))]⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem row_8_9_24 : Regular (8,9,24) :=
  all_plan 3 3 bs_8_9_24
    ⟨reg_1_8_24, reg_3_8_24, trivial⟩ (by unfold checkPlan; decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def bs_1_5_25 : List Branch :=
  [⟨true, (1,1,5), ⟨1,5,5,5,18,
      ((0,0,5),(1,0,0),(0,1,0)),
      [((0,5,0),(0,0,5),(1,0,0)),
       ((5,0,0),(0,0,5),(0,1,0))]⟩⟩,
   ⟨false, (1,5,5), ⟨5,5,5,5,1,
      ((0,0,5),(1,0,0),(0,1,0)),
      [((0,5,0),(0,0,5),(1,0,0))]⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem row_1_5_25 : Regular (1,5,25) :=
  all_plan 5 5 bs_1_5_25
    ⟨reg_1_1_5, reg_1_5_5, trivial⟩ (by unfold checkPlan; decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def bs_1_3_18 : List Branch :=
  [⟨true, (1,2,3), ⟨1,3,3,3,2,
      ((1,0,0),(0,0,3),(0,1,0)),
      [((3,0,0),(0,0,3),(0,1,0))]⟩⟩,
   ⟨false, (1,3,6), ⟨3,3,3,3,1,
      ((0,3,0),(1,0,0),(0,0,1)),
      [((0,3,0),(1,0,0),(0,0,3))]⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem row_1_3_18 : Regular (1,3,18) :=
  all_plan 3 3 bs_1_3_18
    ⟨reg_1_2_3, reg_1_3_6, trivial⟩ (by unfold checkPlan; decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def bs_2_3_9 : List Branch :=
  [⟨true, (1,2,3), ⟨1,3,3,3,4,
      ((0,0,3),(1,0,0),(0,1,0)),
      [((0,3,0),(0,0,3),(1,0,0))]⟩⟩,
   ⟨false, (1,3,6), ⟨3,3,3,3,1,
      ((0,0,3),(1,0,0),(0,1,0)),
      [((0,3,0),(0,0,3),(1,0,0))]⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem row_2_3_9 : Regular (2,3,9) :=
  all_plan 3 3 bs_2_3_9
    ⟨reg_1_2_3, reg_1_3_6, trivial⟩ (by unfold checkPlan; decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def bs_1_4_36 : List Branch :=
  [⟨true, (1,1,4), ⟨1,6,12,6,274,
      ((0,0,6),(1,0,0),(0,1,0)),
      [((0,6,0),(0,0,6),(1,0,0)),
       ((6,0,0),(0,0,6),(0,1,0)),
       ((6,0,0),(0,3,0),(0,0,2)),
       ((0,6,0),(3,0,0),(0,0,2))]⟩⟩,
   ⟨false, (1,4,4), ⟨9,3,3,3,1,
      ((3,0,0),(0,0,3),(0,1,0)),
      [((1,0,0),(0,0,3),(0,1,0))]⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem other_1_4_36 {n : ℕ} (loc : Local (1,4,36) n) (h : n%12 ≠ 5) :
    Represented (1,4,36) n :=
  plan 12 6 bs_1_4_36 (fun r => decide (r%12 ≠ 5))
    ⟨reg_1_1_4, reg_1_4_4, trivial⟩ (by unfold checkPlan; decide +kernel)
    loc (by simp only [decide_eq_true_eq]; simpa using h)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def bs_1_1_16 : List Branch :=
  [⟨false, (1,1,8), ⟨2,2,2,2,1,
      ((1,1,0),(-1,1,0),(0,0,1)),
      [((1,-1,0),(1,1,0),(0,0,2))]⟩⟩,
   ⟨true, (1,1,1), ⟨1,4,8,4,37,
      ((0,0,4),(0,1,0),(1,0,0)),
      [((0,0,4),(0,4,0),(1,0,0)),
       ((0,0,4),(4,0,0),(0,1,0)),
       ((0,4,0),(4,0,0),(0,0,1))]⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem other_1_1_16 {n : ℕ} (loc : Local (1,1,16) n) (h : n%8 ≠ 1) :
    Represented (1,1,16) n :=
  plan 8 4 bs_1_1_16 (fun r => decide (r%8 ≠ 1))
    ⟨reg_1_1_8, reg_1_1_1, trivial⟩ (by unfold checkPlan; decide +kernel)
    loc (by simp only [decide_eq_true_eq]; simpa using h)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def bs_1_2_32 : List Branch :=
  [⟨false, (1,2,16), ⟨2,2,2,2,1,
      ((0,2,0),(1,0,0),(0,0,1)),
      [((0,2,0),(1,0,0),(0,0,2))]⟩⟩,
   ⟨true, (1,1,1), ⟨1,8,8,8,9,
      ((0,1,4),(0,-1,4),(1,0,0)),
      [((0,0,8),(4,-4,0),(1,1,0)),
       ((0,8,0),(4,0,-4),(1,0,1)),
       ((8,0,0),(0,4,4),(0,1,-1)),
       ((8,0,0),(0,4,-4),(0,1,1)),
       ((0,0,8),(4,4,0),(1,-1,0)),
       ((0,8,0),(4,0,4),(1,0,-1))]⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem other_1_2_32 {n : ℕ} (loc : Local (1,2,32) n) (h : n%8 ≠ 1) :
    Represented (1,2,32) n :=
  plan 8 4 bs_1_2_32 (fun r => decide (r%8 ≠ 1))
    ⟨reg_1_2_16, reg_1_1_1, trivial⟩ (by unfold checkPlan; decide +kernel)
    loc (by simp only [decide_eq_true_eq]; simpa using h)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def bs_1_8_64 : List Branch :=
  [⟨false, (1,2,16), ⟨4,2,2,2,1,
      ((2,0,0),(0,1,0),(0,0,1)),
      [((1,0,0),(0,2,0),(0,0,2))]⟩⟩]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem other_1_8_64 {n : ℕ} (loc : Local (1,8,64) n) (h : n%8 ≠ 1) :
    Represented (1,8,64) n :=
  plan 8 4 bs_1_8_64 (fun r => decide (r%8 ≠ 1))
    ⟨reg_1_2_16, trivial⟩ (by unfold checkPlan; decide +kernel)
    loc (by simp only [decide_eq_true_eq]; simpa using h)

end Octahedral.Split

-- Extension/FormsEight.lean
/-
The exceptional residue 1 modulo 8 in three regularity proofs.
In the first two cases the ordinary three-square form supplies the
starting vector, and in the third case x² + y² + 2z² supplies it.
-/
namespace Octahedral.Split
open Transfer Binary Rotation

set_option maxHeartbeats 2000000 in
theorem square_first {n b c : ℕ} (h : IsSquare n) : Represented (1,b,c) n := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨w,0,0,by simp [val,sq]⟩

set_option maxHeartbeats 2000000 in
theorem orient_one {n : ℕ} (hn : n%8 = 1) (r : Represented (1,1,1) n) :
    ∃ x y z : ℤ, (n:ℤ) = form 1 x y z ∧ x%2 = 1 ∧ y%2 = 0 ∧ z%2 = 0 := by
  obtain ⟨x,y,z,e⟩ := toSigned r
  norm_num at e
  have := sq4 x
  have := sq4 y
  have := sq4 z
  by_cases hx : x%2 = 1
  · exact ⟨x,y,z,by simpa [form] using e,hx,by omega,by omega⟩
  by_cases hy : y%2 = 1
  · exact ⟨y,x,z,by rw [e]; unfold form; ring,hy,by omega,by omega⟩
  exact ⟨z,x,y,by rw [e]; unfold form; ring,by omega,by omega,by omega⟩

set_option maxHeartbeats 2000000 in
theorem both_one {n : ℕ} (hn : n%8 = 1) (hs : ¬IsSquare n)
    (r : Represented (1,1,1) n) (t : ℤ) (ht : t = 0 ∨ t = 2) :
    ∃ x y z : ℤ, (n:ℤ) = form 1 x y z ∧ y%4 = t ∧ z%4 = t := by
  obtain ⟨x,y,z,e,hx,hy,hz⟩ := orient_one hn r
  have h : (y%4 = 0 ∧ z%4 = 0) ∨ (y%4 = 2 ∧ z%4 = 2) := by
    have := sq8 x
    have := sq8 y
    have := sq8 z
    unfold form at e
    omega
  by_cases hy' : y%4 = t
  · exact ⟨x,y,z,e,hy',by omega⟩
  obtain ⟨q,a,b,c,hq,hr⟩ := rotate8 (L:=1) hn hs (Or.inl rfl) e
  obtain ⟨hb,hc⟩ := flip_one hq hx hy hz hr
  exact ⟨a,b,c,e.trans hr.1,by omega,by omega⟩

set_option maxHeartbeats 2000000 in
theorem row_1_1_16 : Regular (1,1,16) := by
  intro n h
  by_cases hn : n%8 = 1
  · by_cases hs : IsSquare n
    · exact square_first hs
    have loc : Local (1,1,1) n :=
      embedding (f:=(1,1,16)) ((1,0,0),(0,1,0),(0,0,4)) (by decide +kernel) h
    obtain ⟨x,y,z,e,_,hz⟩ := both_one hn hs (reg_1_1_1 n loc) 0 (Or.inl rfl)
    obtain ⟨w,hw⟩ := Int.dvd_iff_emod_eq_zero.mpr hz
    refine signed x y w ?_
    rw [e,hw]
    unfold form
    norm_num
    ring
  · exact other_1_1_16 h hn

set_option maxHeartbeats 2000000 in
theorem row_1_2_32 : Regular (1,2,32) := by
  intro n h
  by_cases hn : n%8 = 1
  · by_cases hs : IsSquare n
    · exact square_first hs
    have loc : Local (1,1,1) n :=
      embedding (f:=(1,2,32)) ((1,0,0),(0,1,4),(0,1,-4)) (by decide +kernel) h
    obtain ⟨x,y,z,e,hy,hz⟩ := both_one hn hs (reg_1_1_1 n loc) 2 (Or.inr rfl)
    obtain ⟨v,hv,h8⟩ : ∃ v : ℤ, v^2 = z^2 ∧ (y-v)%8 = 0 := by
      by_cases h' : (y-z)%8 = 0
      · exact ⟨z,rfl,h'⟩
      exact ⟨-z,by ring,by omega⟩
    obtain ⟨w,hw⟩ := Int.dvd_iff_emod_eq_zero.mpr h8
    refine signed x (v+4*w) w ?_
    rw [e]
    unfold form
    rw [← hv,show y = 8*w+v by omega]
    norm_num
    ring
  · exact other_1_2_32 h hn

set_option maxHeartbeats 2000000 in
theorem orient_two {n : ℕ} (hn : n%8 = 1) (r : Represented (1,1,2) n) :
    ∃ x y z : ℤ, (n:ℤ) = form 2 x y z ∧ x%2 = 0 ∧ y%2 = 1 ∧ z%4 = 0 := by
  obtain ⟨y,z,x,e⟩ := toSigned r
  norm_num at e
  have := sq8 x
  have := sq8 y
  have := sq8 z
  by_cases hy : y%2 = 1
  · exact ⟨x,y,z,by rw [e]; unfold form; ring,by omega,hy,by omega⟩
  exact ⟨x,z,y,by rw [e]; unfold form; ring,by omega,by omega,by omega⟩

set_option maxHeartbeats 2000000 in
theorem row_1_8_64 : Regular (1,8,64) := by
  intro n h
  by_cases hn : n%8 = 1
  · by_cases hs : IsSquare n
    · exact square_first hs
    have loc : Local (1,1,2) n :=
      embedding (f:=(1,8,64)) ((1,0,0),(0,0,8),(0,2,0)) (by decide +kernel) h
    obtain ⟨x,y,z,e,hx,hy,hz⟩ := orient_two hn (reg_1_1_2 n loc)
    obtain ⟨a,b,c,e',hc⟩ : ∃ a b c : ℤ, (n:ℤ) = form 2 a b c ∧ c%8 = 0 := by
      by_cases h8 : z%8 = 0
      · exact ⟨x,y,z,e,h8⟩
      obtain ⟨q,a,b,c,hq,hr⟩ := rotate8 (L:=2) hn hs (Or.inr rfl) e
      have hh := flip_two hq hx hy hz hr
      exact ⟨a,b,c,e.trans hr.1,by omega⟩
    unfold form at e'
    have ha : a%2 = 0 := by
      have := sq4 a
      have := sq4 b
      have := sq4 c
      omega
    obtain ⟨u,hu⟩ := Int.dvd_iff_emod_eq_zero.mpr ha
    obtain ⟨v,hv⟩ := Int.dvd_iff_emod_eq_zero.mpr hc
    refine signed b u v ?_
    rw [e',hu,hv]
    norm_num
    ring
  · exact other_1_8_64 h hn

end Octahedral.Split

-- Extension/FormsThree.lean
/-
Two regularity deductions from x² + y² + 3z². We use an elementary
change of variables on x² + 3y² away from the class 1 modulo 24.
-/
namespace Octahedral.Split
open Transfer Binary Rotation

set_option maxHeartbeats 2000000 in
theorem make_even {x y : ℤ} (hx : x%2 = 1) (hy : y%2 = 1) :
    ∃ a b : ℤ, x^2+3*y^2 = 4*a^2+12*b^2 ∧ (x%3 = 0 → a%3 = 0) := by
  obtain ⟨v,hv,h4⟩ : ∃ v : ℤ, v^2 = y^2 ∧ (x-v)%4 = 0 := by
    by_cases h : (x-y)%4 = 0
    · exact ⟨y,rfl,h⟩
    exact ⟨-y,by ring,by omega⟩
  obtain ⟨b,hb⟩ := Int.dvd_iff_emod_eq_zero.mpr h4
  refine ⟨v+b,b,?_,by omega⟩
  rw [← hv,show x = 4*b+v by omega]
  ring

set_option maxHeartbeats 2000000 in
theorem make_odd {x y : ℤ} (hx : x%2 = 0) (hy : y%2 = 0)
    (h : (x^2+3*y^2)%8 = 4) :
    ∃ a b : ℤ, x^2+3*y^2 = a^2+3*b^2 ∧ b%2 = 1 := by
  have := sq8 x
  have := sq8 y
  obtain ⟨b,hb⟩ : ∃ b : ℤ, x-y = 2*b := ⟨(x-y)/2,by omega⟩
  refine ⟨2*y+b,b,?_,by omega⟩
  rw [show x = 2*b+y by omega]
  ring

set_option maxHeartbeats 2000000 in
theorem finish336 {n : ℕ} {x y z : ℤ} (e : (n:ℤ) = form 3 x y z)
    (hz : z%6 = 0) : Represented (1,3,36) n := by
  obtain ⟨w,hw⟩ := Int.dvd_iff_emod_eq_zero.mpr hz
  refine signed y x w ?_
  rw [e,hw]
  unfold form
  norm_num
  ring

set_option maxHeartbeats 2000000 in
theorem odd336 {n : ℕ} {x y z : ℤ} (e : (n:ℤ) = form 3 x y z)
    (hz : z%3 = 0) (hz' : z%2 = 1) (hx : x%2 = 1) : Represented (1,3,36) n := by
  obtain ⟨a,b,h,h'⟩ := make_even hz' hx
  apply finish336 (x:=2*b) (y:=y) (z:=2*a)
  · unfold form at *
    linear_combination e + h
  · have := h' hz
    omega

set_option maxHeartbeats 2000000 in
theorem reduce336 {n : ℕ} (h4 : n%4 ≠ 2) (hs : ¬IsSquare n) {x y z : ℤ}
    (e : (n:ℤ) = form 3 x y z) (hz : z%3 = 0) : Represented (1,3,36) n := by
  by_cases hz' : z%2 = 0
  · exact finish336 e (by omega)
  by_cases hx : x%2 = 1
  · exact odd336 e hz (by omega) hx
  have hy : y%2 = 0 := by
    have := sq4 x
    have := sq4 y
    have := sq4 z
    unfold form at e
    omega
  by_cases hy3 : y%3 = 0
  · apply finish336 (x:=x) (y:=z) (z:=y) _ (by omega)
    rw [e]
    unfold form
    ring
  by_cases h : (y^2+3*x^2)%8 = 4
  · obtain ⟨a,b,he,hb⟩ := make_odd hy (by omega) h
    apply odd336 (x:=b) (y:=a) (z:=z) _ hz (by omega) hb
    unfold form at *
    linear_combination e + he
  have hn : n%24 = 1 := by
    have := sq3 y
    have := sq3 z
    have := sq8 x
    have := sq8 y
    have := sq8 z
    unfold form at e
    omega
  have e' : (n:ℤ) = form 3 x z y := by rw [e]; unfold form; ring
  obtain ⟨q,a,b,c,hq,hr⟩ := rotate24 hn hs e'
  exact finish336 (e'.trans hr.1) (flip_three hq hz hy hr)

set_option maxHeartbeats 2000000 in
theorem restrictions336 {n : ℕ} (loc : Local (1,3,36) n) :
    n%3 ≠ 2 ∧ n%4 ≠ 2 := by
  constructor
  · obtain ⟨x,y,z,e⟩ := loc 3 (by decide)
    have h := Int.natCast_modEq_iff.mpr e
    unfold Int.ModEq at h
    push_cast at h
    have := sq3 x
    omega
  · obtain ⟨x,y,z,e⟩ := loc 4 (by decide)
    have h := Int.natCast_modEq_iff.mpr e
    unfold Int.ModEq at h
    push_cast at h
    have := sq4 x
    have := sq4 y
    have h1 : (x:ℤ)%2 = 0 ∨ (x:ℤ)%2 = 1 := by omega
    have h2 : (y:ℤ)%2 = 0 ∨ (y:ℤ)%2 = 1 := by omega
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> omega

set_option maxHeartbeats 2000000 in
theorem from113_1_3_36 (reg : Regular (1,1,3)) : Regular (1,3,36) := by
  intro n h
  by_cases hs : IsSquare n
  · exact square_first hs
  obtain ⟨h3,h4⟩ := restrictions336 h
  have loc : Local (1,1,3) n :=
    embedding (f:=(1,3,36)) ((1,0,0),(0,0,6),(0,1,0)) (by decide +kernel) h
  obtain ⟨y,z,x,e⟩ := toSigned (a:=1) (b:=1) (c:=3) (reg n loc)
  norm_num at e
  by_cases hz : z%3 = 0
  · exact reduce336 (x:=x) (y:=y) h4 hs (by rw [e]; unfold form; ring) hz
  · have := sq3 y
    have := sq3 z
    exact reduce336 (x:=x) (y:=z) (z:=y) h4 hs (by rw [e]; unfold form; ring) (by omega)

set_option maxHeartbeats 2000000 in
theorem from336_1_12_36 (reg : Regular (1,3,36)) : Regular (1,12,36) := by
  intro n h
  have loc : Local (1,3,36) n :=
    embedding (f:=(1,12,36)) ((1,0,0),(0,2,0),(0,0,1)) (by decide +kernel) h
  obtain ⟨x,y,z,e⟩ := toSigned (a:=1) (b:=3) (c:=36) (reg n loc)
  norm_num at e
  by_cases hy : y%2 = 0
  · obtain ⟨v,hv⟩ := Int.dvd_iff_emod_eq_zero.mpr hy
    refine signed x v z ?_
    rw [e,hv]
    norm_num
    ring
  have hx : x%2 = 1 := by
    have h4 : n%4 = 0 ∨ n%4 = 1 := by
      obtain ⟨a,b,c,hc⟩ := h 4 (by decide)
      have ha := Int.natCast_modEq_iff.mpr hc
      unfold Int.ModEq at ha
      push_cast at ha
      have := sq4 a
      omega
    have := sq4 x
    have := sq4 y
    omega
  obtain ⟨a,b,he,_⟩ := make_even hx (by omega : y%2 = 1)
  refine signed (2*a) b z ?_
  rw [e,he]
  norm_num
  ring

set_option maxHeartbeats 2000000 in
theorem from336_1_48_144 (reg : Regular (1,3,36)) : Regular (1,48,144) := by
  intro n h
  have r := from336_1_12_36 reg
  by_cases hn : n%2 = 0
  · apply descend (f:=(1,12,36))
      ⟨4,2,2,2,1,((2,0,0),(0,1,0),(0,0,1)),[((1,0,0),(0,2,0),(0,0,2))]⟩
      (by decide +kernel) r h
    change Nat.testBit 1 (n%2) = true
    rw [hn]
    decide
  have loc : Local (1,12,36) n :=
    embedding (f:=(1,48,144)) ((1,0,0),(0,2,0),(0,0,2)) (by decide +kernel) h
  obtain ⟨x,y,z,e⟩ := toSigned (a:=1) (b:=12) (c:=36) (r n loc)
  norm_num at e
  have h8 : n%8 = 1 := by
    obtain ⟨a,b,c,hc⟩ := h 8 (by decide)
    have ha := Int.natCast_modEq_iff.mpr hc
    unfold Int.ModEq at ha
    push_cast at ha
    have := sq8 a
    omega
  have hp : y%2 = z%2 := by
    have := sq8 x
    have := sq4 y
    have := sq4 z
    omega
  by_cases hy : y%2 = 0
  · obtain ⟨u,hu⟩ := Int.dvd_iff_emod_eq_zero.mpr hy
    obtain ⟨v,hv⟩ := Int.dvd_iff_emod_eq_zero.mpr (hp.symm.trans hy)
    refine signed x u v ?_
    rw [e,hu,hv]
    norm_num
    ring
  obtain ⟨u,v,he,_⟩ := make_even (by omega : y%2 = 1) (by omega : z%2 = 1)
  refine signed x u v ?_
  norm_num
  linear_combination e + 12*he

end Octahedral.Split

-- Extension/Form436.lean
/-
The exceptional class 5 mod 12 of x² + 4y² + 36z².
See Jones and Pall, Acta Math. 70 (1939), p. 173.
-/
namespace Octahedral.Split
open Transfer Binary

set_option maxHeartbeats 1200000 in
theorem repair436 {n : ℕ} (hn : n%12 = 5) (x y z : ℤ) (hz : z%3 ≠ 0)
    (e : (n:ℤ) = x^2 + 2*y^2 + 2*z^2) :
    Represented (1,4,36) n := by
  have hpos : 0 < x^2 + 2*y^2 := by
    have := sq_nonneg x
    have := sq_nonneg y
    omega
  obtain ⟨a,b,h,ha⟩ := primitive3 x y hpos
  rw [h] at e
  have hb : b%3 ≠ 0 := by
    have := sq3 z
    have := sq3 b
    have := sq3 a
    omega
  have hpar : b%2 = z%2 := by
    have := sq4 a
    have := sq4 b
    have := sq4 z
    omega
  obtain ⟨v,hv,h6⟩ : ∃ v : ℤ, v^2 = z^2 ∧ (b-v)%6 = 0 := by
    by_cases h' : (b-z)%6 = 0
    · exact ⟨z,rfl,h'⟩
    · refine ⟨-z,by ring,?_⟩
      have h1 : b%3 = 1 ∨ b%3 = 2 := by omega
      have h2 : z%3 = 1 ∨ z%3 = 2 := by omega
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> omega
  obtain ⟨w,hw⟩ := Int.dvd_iff_emod_eq_zero.mpr h6
  refine signed a (v+3*w) w ?_
  norm_num
  rw [e,← hv]
  rw [show b = 6*w+v by omega]
  ring

set_option maxHeartbeats 1200000 in
theorem row_1_4_36 : Regular (1,4,36) := by
  intro n h
  by_cases hn : n%12 = 5
  · have loc : Local (1,2,2) n :=
      embedding (f := (1,4,36)) ((1,0,0),(0,1,3),(0,1,-3)) (by decide +kernel) h
    obtain ⟨x,y,z,e⟩ := toSigned (a:=1) (b:=2) (c:=2) (reg_1_2_2 n loc)
    norm_num at e
    by_cases hz : z%3 ≠ 0
    · exact repair436 hn x y z hz e
    · apply repair436 hn x z y
      · have := sq3 x
        have := sq3 y
        have := sq3 z
        omega
      · rw [e]; ring
  · exact other_1_4_36 h hn

end Octahedral.Split

-- Extension/ThreeBases.lean
/-
Reduction of the entire Jones–Pall input for the Pollock problem to
three small forms. Reverse maps can have denominators larger than the
inverse of the given embedding. Their identities and use on every
relevant congruence class are checked separately.
-/
namespace Octahedral.Split
open Transfer

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
def bs_1_1_6 : List Branch :=
  [⟨true, (1,1,3), ⟨2,2,4,2,4,
      ((1,1,0),(-1,1,0),(0,0,2)),
      [((1,-1,0),(1,1,0),(0,0,1))]⟩⟩,
   ⟨false, (1,1,3), ⟨2,2,2,2,1,
      ((1,1,0),(-1,1,0),(0,0,1)),
      [((1,-1,0),(1,1,0),(0,0,2))]⟩⟩]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem via_1_1_6 (reg : Regular (1,1,3)) : Regular (1,1,6) :=
  all_plan 4 2 bs_1_1_6
    ⟨reg, reg, trivial⟩ (by unfold checkPlan; decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem via_1_1_24 (reg : Regular (1,1,6)) : Regular (1,1,24) :=
  Transfer.transfer (g:=(1,1,6)) ⟨1,8,16,8,14135,
    ((0,1,0),(1,0,0),(0,0,2)),
    [((0,-8,0),(8,0,0),(0,0,-4)),
     ((2,-6,-12),(-6,2,-12),(-1,-1,2)),
     ((2,-6,12),(-6,2,12),(-1,-1,-2)),
     ((2,6,-12),(-6,-2,-12),(-1,1,2)),
     ((2,6,12),(-6,-2,12),(-1,1,-2))]⟩
    (by decide +kernel) reg

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem via_1_4_6 (reg : Regular (1,1,6)) : Regular (1,4,6) :=
  Transfer.transfer (g:=(1,1,6)) ⟨1,8,16,8,65531,
    ((0,2,0),(1,0,0),(0,0,1)),
    [((0,-8,0),(4,0,0),(0,0,-8)),
     ((2,-6,-12),(-3,1,-6),(-2,-2,4)),
     ((2,-6,12),(-3,1,6),(-2,-2,-4)),
     ((2,6,-12),(-3,-1,-6),(-2,2,4)),
     ((2,6,12),(-3,-1,6),(-2,2,-4)),
     ((8,0,0),(0,-4,0),(0,0,-8))]⟩
    (by decide +kernel) reg

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
def bs_1_6_16 : List Branch :=
  [⟨true, (1,4,6), ⟨1,8,16,8,38610,
      ((1,0,0),(0,0,2),(0,1,0)),
      [((0,-16,0),(0,0,-8),(2,0,0)),
       ((8,0,0),(0,0,-8),(0,-4,0))]⟩⟩,
   ⟨false, (1,4,6), ⟨4,2,4,2,1,
      ((2,0,0),(0,0,2),(0,1,0)),
      [((1,0,0),(0,0,2),(0,1,0))]⟩⟩]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem via_1_6_16 (reg : Regular (1,4,6)) : Regular (1,6,16) :=
  all_plan 16 8 bs_1_6_16
    ⟨reg, reg, trivial⟩ (by unfold checkPlan; decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem via_1_5_10 (reg : Regular (1,2,5)) : Regular (1,5,10) :=
  Transfer.transfer (g:=(1,2,5)) ⟨5,5,5,5,1,
    ((0,5,0),(0,0,5),(1,0,0)),
    [((0,0,5),(1,0,0),(0,1,0))]⟩
    (by decide +kernel) reg

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem via_1_5_40 (reg : Regular (1,5,10)) : Regular (1,5,40) :=
  Transfer.transfer (g:=(1,5,10)) ⟨1,8,16,8,29555,
    ((1,0,0),(0,1,0),(0,0,2)),
    [((2,-10,-20),(-2,-6,4),(-1,1,-2)),
     ((2,-10,20),(-2,-6,-4),(-1,1,2)),
     ((2,10,-20),(-2,6,4),(-1,-1,-2)),
     ((2,10,20),(-2,6,-4),(-1,-1,2)),
     ((8,0,0),(0,-8,0),(0,0,-4))]⟩
    (by decide +kernel) reg

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem via_2_5_10 (reg : Regular (1,5,10)) : Regular (2,5,10) :=
  Transfer.transfer (g:=(1,5,10)) ⟨2,8,16,8,21781,
    ((2,0,0),(0,0,2),(0,1,0)),
    [((1,-5,-10),(-2,2,-4),(-1,-3,2)),
     ((1,-5,10),(-2,2,4),(-1,-3,-2)),
     ((1,5,-10),(-2,-2,-4),(-1,3,2)),
     ((1,5,10),(-2,-2,4),(-1,3,-2)),
     ((4,0,0),(0,0,-8),(0,-4,0))]⟩
    (by decide +kernel) reg

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
def bs_5_8_40 : List Branch :=
  [⟨true, (2,5,10), ⟨1,4,8,4,32,
      ((0,2,0),(1,0,0),(0,0,2)),
      [((0,-4,0),(2,0,0),(0,0,-2))]⟩⟩,
   ⟨false, (2,5,10), ⟨4,2,2,2,1,
      ((0,2,0),(1,0,0),(0,0,1)),
      [((0,2,0),(1,0,0),(0,0,2))]⟩⟩]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem via_5_8_40 (reg : Regular (2,5,10)) : Regular (5,8,40) :=
  all_plan 8 4 bs_5_8_40
    ⟨reg, reg, trivial⟩ (by unfold checkPlan; decide +kernel)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem via_2_5_15 (reg : Regular (1,3,10)) : Regular (2,5,15) :=
  Transfer.transfer (g:=(1,3,10)) ⟨5,5,5,5,1,
    ((0,5,0),(0,0,5),(1,0,0)),
    [((0,0,5),(1,0,0),(0,1,0))]⟩
    (by decide +kernel) reg

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem via_1_10_30 (reg : Regular (2,5,15)) : Regular (1,10,30) :=
  Transfer.transfer (g:=(2,5,15)) ⟨2,4,8,4,85,
    ((1,0,0),(0,1,3),(0,-1,1)),
    [((4,0,0),(0,-2,0),(0,0,-2)),
     ((4,0,0),(0,-1,-3),(0,1,-1)),
     ((4,0,0),(0,-1,3),(0,1,1))]⟩
    (by decide +kernel) reg

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem via_1_40_120 (reg : Regular (1,10,30)) : Regular (1,40,120) :=
  Transfer.transfer (g:=(1,10,30)) ⟨1,4,8,4,19,
    ((1,0,0),(0,1,3),(0,-1,1)),
    [((4,0,0),(0,-2,0),(0,0,-2)),
     ((4,0,0),(0,-1,-3),(0,1,-1)),
     ((4,0,0),(0,-1,3),(0,1,1))]⟩
    (by decide +kernel) reg

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
def Bases : Prop := Regular (1,1,3) ∧ Regular (1,2,5) ∧ Regular (1,3,10)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
private theorem prepend {f : Triple} {xs : List Triple} (h : Regular f)
    (r : ∀ t ∈ xs, Regular t) : ∀ t ∈ f :: xs, Regular t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact h
  · exact r t ht

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem remaining_of_bases (h : Bases) : Transfer.Remaining := by
  obtain ⟨h3,h5,h30⟩ := h
  have r6 := via_1_1_6 h3
  have r36 := from113_1_3_36 h3
  have r10 := via_1_5_10 h5
  refine prepend (via_1_6_16 (via_1_4_6 r6)) ?_
  refine prepend (via_1_40_120 (via_1_10_30 (via_2_5_15 h30))) ?_
  refine prepend (via_1_1_24 r6) ?_
  refine prepend (via_5_8_40 (via_2_5_10 r10)) ?_
  refine prepend row_1_1_16 ?_
  refine prepend r36 ?_
  refine prepend row_1_4_36 ?_
  refine prepend row_1_24_72 ?_
  refine prepend row_8_9_24 ?_
  refine prepend (from336_1_48_144 r36) ?_
  refine prepend row_1_2_32 ?_
  refine prepend (via_1_5_40 r10) ?_
  refine prepend row_1_5_25 ?_
  refine prepend row_1_8_64 ?_
  simp

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem jonesPall_of_bases (h : Bases) : JonesPall :=
  jonesPall_iff.mpr (remaining_of_bases h)

end Octahedral.Split

-- Extension/JonesPallProof.lean
/-
Unconditional proofs for the three primitive base forms and hence the
original finite list of 95 diagonal ternary forms.
-/
namespace Octahedral.Mordell

open Transfer

set_option maxHeartbeats 2400000 in
theorem solve_cert {D d t : ℕ} (hd : Domain D) {v : Choice}
    (hc : cert D d (t%period D) v = true) : Represented (base D) (d*t) := by
  obtain ⟨s,r,l,u⟩ := v
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨he,hd',hs,hl,hr,hi,hu,hcop,huc,hsm,hlm⟩,hm⟩,hj⟩ := hc
  have h4 : 4 ∣ period D := by unfold period; split_ifs <;> decide
  have hM : 0 < period D := by unfold period; split_ifs <;> decide
  have h2 : 2 ∣ period D := dvd_trans (by decide) h4
  have ht : t%2 = 1 := Eq.trans ((Nat.mod_modEq t (period D)).of_dvd h2).symm hi
  have ht0 : 0 < t := by omega
  have hr0 : 0 < r := by omega
  have co : t.Coprime (period D) :=
    (Nat.mod_modEq t (period D)).symm.gcd_eq.trans hcop
  obtain ⟨p,hgt,hp,hpt,hpu⟩ := get_prime (l*r*t) ht0 hM co
    (dvd_trans (dvd_mul_left _ 4) hsm) huc
  have hp2 : p%2 = 1 := Eq.trans (hpu.of_dvd h2).symm hu
  obtain ⟨a,ha⟩ := first_entry hpt ht hr hp2
  have hj' := (symbol_at ht hu hp2 h4 hsm hlm hpt hpu).trans hj
  obtain ⟨b,c,hc⟩ := last_entries hp (by positivity) hgt hj'
  have hp0 : 0 < p := hp.pos
  have hpos := matrix_pos (by exact_mod_cast hs) (by exact_mod_cast hr0)
    (by exact_mod_cast ht0) (by exact_mod_cast hl) (by exact_mod_cast hp0) ha hc
  have hdet := matrix_det ha hc
  apply to_base hd hpos
  · rw [hdet,← hd',Nat.cast_mul]
  · exact markers_sound hd (by omega) hm hpu ha hc
  · rw [← he]
    simp [value,matrix,bi,e₁]

set_option maxHeartbeats 2400000 in
theorem all_primitive {D : ℕ} (hd : Domain D) : PrimitiveResult D := by
  intro n h
  obtain ⟨d,t,v,rfl,hv⟩ := choices hd h
  exact solve_cert hd hv

set_option maxHeartbeats 2400000 in
theorem base_three : Regular (1,1,3) :=
  regular_of_primitive (D:=3) (Or.inl rfl) (all_primitive (Or.inl rfl))

set_option maxHeartbeats 2400000 in
theorem base_ten : Regular (1,2,5) :=
  regular_of_primitive (D:=10) (Or.inr (Or.inl rfl)) (all_primitive (Or.inr (Or.inl rfl)))

set_option maxHeartbeats 2400000 in
theorem base_thirty : Regular (1,3,10) :=
  regular_of_primitive (D:=30) (Or.inr (Or.inr rfl)) (all_primitive (Or.inr (Or.inr rfl)))

set_option maxHeartbeats 2400000 in
theorem bases : Split.Bases := ⟨base_three,base_ten,base_thirty⟩

set_option maxHeartbeats 2400000 in
theorem remaining : Transfer.Remaining := Split.remaining_of_bases bases

set_option maxHeartbeats 2400000 in
theorem all_forms : ∀ f ∈ listed, Regular f := table_regular remaining

set_option maxHeartbeats 2400000 in
theorem jonesPall : JonesPall := Split.jonesPall_of_bases bases

end Octahedral.Mordell

namespace PollockNinety

/-- Absolute values transfer the local solutions separately at every modulus.
No single choice of residues is assumed to work at all moduli. -/
theorem transfer {a b c : ℕ} (h : Octahedral.DiagonalRegular a b c)
    {m : ℤ} (hm : 0 ≤ m)
    (hlocal : ∀ q : ℤ, 0 < q → ∃ x y z : ℤ, q ∣
      (a:ℤ)*x^2 + (b:ℤ)*y^2 + (c:ℤ)*z^2 - m) :
    ∃ x y z : ℤ, (a:ℤ)*x^2 + (b:ℤ)*y^2 + (c:ℤ)*z^2 = m := by
  have loc : ∀ d : ℕ, 0 < d → Octahedral.HasMod a b c m.toNat d := by
    intro d hd
    obtain ⟨x,y,z,hq⟩ := hlocal d (by exact_mod_cast hd)
    refine ⟨x.natAbs,y.natAbs,z.natAbs, Nat.ModEq.symm (Nat.modEq_iff_dvd.mpr ?_)⟩
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq, Int.toNat_of_nonneg hm] using hq
  obtain ⟨x,y,z,eq⟩ := h m.toNat loc
  refine ⟨x,y,z,?_⟩
  have h' := congrArg (fun x : ℕ => (x:ℤ)) eq.symm
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.toNat_of_nonneg hm] using h'

-- Verify the entire requested list including the order of all three coefficients.
set_option maxHeartbeats 2400000 in
theorem ninety : OMA.R_oeis_a131280_R3.H2 := by
  unfold OMA.R_oeis_a131280_R3.H2
  intro L d e f m h hm hloc
  have hs : L.all (fun x => decide (0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2 ∧
      (x.1.toNat,x.2.1.toNat,x.2.2.toNat) ∈ Octahedral.listed)) = true := by
    decide +kernel
  obtain ⟨hd,he,hf,hin⟩ := of_decide_eq_true (List.all_eq_true.mp hs (d,e,f) h)
  have tr := transfer (Octahedral.Mordell.jonesPall d.toNat e.toNat f.toNat hin) hm
  dsimp only at hd he hf
  rw [Int.toNat_of_nonneg hd,Int.toNat_of_nonneg he,Int.toNat_of_nonneg hf] at tr
  exact tr hloc

end PollockNinety

theorem OMA.solution : OMA.R_oeis_a131280_R3.H2 := PollockNinety.ninety
