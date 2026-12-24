import OMAReductions.R_oeis_a290342_R1_H2_R1_H2_R1

-- Step oeis-a290342.R1.H2.R1.H2.R1.H1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A290342

/-!
# A fourth-power bound for the number of representations by x² + 2y²

A class of integer points of norm nt whose pairwise determinants are
multiples of t costs at most two points when n = 1. For pᵉ exactly
dividing n, split the points primitive at p into at most two directions
modulo pᵉ. In each direction the determinant modulus grows to pᵉt.
The remaining points have both coordinates divisible by p and descend
by two powers. This gives a factor e+1, or just 1 at 2, 5, 7 and 13.

The fourth power of the resulting bound is at most 240 n. The argument
uses signed integer pairs throughout and needs no representation formula.
-/
namespace BinaryCensus

open Finset

private def Covered (P : ℤ → ℤ → Prop) (c : ℕ) : Prop :=
  ∃ B : Finset (ℤ × ℤ), B.card ≤ c ∧ ∀ x y, P x y → (x,y) ∈ B

private structure Slice (n t : ℕ) (P : ℤ → ℤ → Prop) : Prop where
  norm : ∀ {x y : ℤ}, P x y → x^2+2*y^2=(n:ℤ)*t
  cross : ∀ {x y u v : ℤ}, P x y → P u v → (t:ℤ) ∣ x*v-u*y

private def Bound (n c : ℕ) : Prop :=
  ∀ t : ℕ, 0 < t → n.Coprime t → ∀ P : ℤ → ℤ → Prop, Slice n t P → Covered P c

private theorem combine {P Q R : ℤ → ℤ → Prop} {a b : ℕ}
    (left : Covered P a) (right : Covered Q b)
    (h : ∀ x y, R x y → P x y ∨ Q x y) : Covered R (a+b) := by
  obtain ⟨S,hs,fs⟩ := left
  obtain ⟨T,ht,ft⟩ := right
  refine ⟨S ∪ T,(card_union_le _ _).trans (Nat.add_le_add hs ht), fun x y hr => mem_union.mpr ?_⟩
  exact (h x y hr).imp (fs x y) (ft x y)

private theorem single : Bound 1 2 := by
  intro t ht _ P H
  by_cases ne : ∃ a b, P a b
  · obtain ⟨a,b,h⟩ := ne
    refine ⟨{(a,b),(-a,-b)},(card_insert_le _ _).trans (by simp),?_⟩
    intro x y hx
    have h₁ : a^2+2*b^2=(t:ℤ) := by simpa using H.norm h
    have h₂ : x^2+2*y^2=(t:ℤ) := by simpa using H.norm hx
    have pos : 0 < (t:ℤ)^2 := by positivity
    obtain ⟨k,hk⟩ := H.cross h hx
    have sq : (a*x+2*b*y)^2 + 2*(t:ℤ)^2*k^2 = (t:ℤ)^2 := by
      calc
        _ = (a*x+2*b*y)^2 + 2*(a*y-x*b)^2 := by rw [hk]; ring
        _ = (a^2+2*b^2)*(x^2+2*y^2) := by ring
        _ = _ := by rw [h₁,h₂,pow_two]
    have zero : k=0 := by
      by_contra hn
      have big : 1 ≤ k^2 := by
        rcases (by omega : k ≤ -1 ∨ 1 ≤ k) with h|h <;> nlinarith
      nlinarith only [sq,pos,sq_nonneg (a*x+2*b*y),mul_le_mul_of_nonneg_left big pos.le]
    rw [zero] at hk sq
    have dot : (a*x+2*b*y)^2 = (t:ℤ)^2 := by simpa using sq
    have tp : (t:ℤ) ≠ 0 := by omega
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp dot with hd|hd
    · have ex : x=a := by
        apply mul_left_cancel₀ tp
        linear_combination a*hd - 2*b*hk - x*h₁
      have ey : y=b := by
        apply mul_left_cancel₀ tp
        linear_combination b*hd + a*hk - y*h₁
      simp [ex,ey]
    · have ex : x= -a := by
        apply mul_left_cancel₀ tp
        linear_combination a*hd - 2*b*hk - x*h₁
      have ey : y= -b := by
        apply mul_left_cancel₀ tp
        linear_combination b*hd + a*hk - y*h₁
      simp [ex,ey]
  · exact ⟨∅,by simp,fun x y h => (ne ⟨x,y,h⟩).elim⟩

private theorem mergeDvd {s t : ℕ} {z : ℤ} (cp : s.Coprime t)
    (hs : (s:ℤ) ∣ z) (ht : (t:ℤ) ∣ z) : ((s*t:ℕ):ℤ) ∣ z := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact cp.mul_dvd_of_dvd_of_dvd (by simpa using Int.natAbs_dvd_natAbs.mpr hs)
    (by simpa using Int.natAbs_dvd_natAbs.mpr ht)

private theorem cancelDvd {s t : ℕ} {z : ℤ} (cp : s.Coprime t)
    (h : (s:ℤ) ∣ (t:ℤ)*z) : (s:ℤ) ∣ z := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  apply cp.dvd_of_dvd_mul_left
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast,Int.natAbs_natCast] at h
  exact h

private theorem direction {p k : ℕ} (hp : p.Prime)
    {a b x y u v : ℤ} (hb : ¬ (p:ℤ) ∣ b)
    (left : (p:ℤ)^k ∣ a*y - x*b)
    (right : (p:ℤ)^k ∣ a*v - u*b) : (p:ℤ)^k ∣ x*v-u*y := by
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right k hb
  have h := dvd_sub (dvd_mul_of_dvd_left right y) (dvd_mul_of_dvd_left left v)
  convert h using 1
  ring

private theorem opposite {p k : ℕ} (hp : p.Prime) (two : p ≠ 2)
    {a b x y : ℤ} (hb : ¬ (p:ℤ) ∣ b) (hy : ¬ (p:ℤ) ∣ y)
    (A : (p:ℤ) ∣ a^2+2*b^2)
    (E : (p:ℤ)^k ∣ (a^2+2*b^2)*y^2 - (x^2+2*y^2)*b^2) :
    (p:ℤ)^k ∣ a*y-x*b ∨ (p:ℤ)^k ∣ (-a)*y-x*b := by
  have pr := Nat.prime_iff_prime_int.mp hp
  have h2 : ¬ (p:ℤ) ∣ 2 := by
    intro h
    have : p ∣ 2 := by exact_mod_cast h
    exact two (le_antisymm (Nat.le_of_dvd (by decide) this) hp.two_le)
  have ha : ¬ (p:ℤ) ∣ a := by
    intro bad
    have h := (dvd_add_right (dvd_pow bad (by decide : 2 ≠ 0))).mp A
    exact hb (pr.dvd_of_dvd_pow ((pr.dvd_or_dvd h).resolve_left h2))
  have div : (p:ℤ)^k ∣ (a*y-x*b)*((-a)*y-x*b) := by
    rw [show (a*y-x*b)*((-a)*y-x*b) =
        -((a^2+2*b^2)*y^2 - (x^2+2*y^2)*b^2) by ring]
    exact dvd_neg.mpr E
  by_cases m : (p:ℤ) ∣ a*y-x*b
  · left
    apply pr.pow_dvd_of_dvd_mul_right k _ div
    intro n
    have h : (p:ℤ) ∣ 2*(a*y) := by
      rw [show 2*(a*y)=a*y-x*b-((-a)*y-x*b) by ring]
      exact dvd_sub m n
    exact hy ((pr.dvd_or_dvd ((pr.dvd_or_dvd h).resolve_left h2)).resolve_left ha)
  · exact Or.inr (pr.pow_dvd_of_dvd_mul_left k m div)

private theorem normDvd {n t p k : ℕ} {P : ℤ → ℤ → Prop}
    (H : Slice (p^k*n) t P) {x y : ℤ} (hx : P x y) :
    (p:ℤ)^k ∣ x^2+2*y^2 := by
  rw [H.norm hx]
  push_cast
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private theorem firstDvd {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (h : (p:ℤ) ∣ x^2+2*y^2) (hy : (p:ℤ) ∣ y) : (p:ℤ) ∣ x := by
  exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
    ((dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hy (by decide : 2 ≠ 0)) 2)).mp h)

private theorem splitPrimitive {n c p t k : ℕ} (hp : p.Prime) (two : p ≠ 2)
    (pn : ¬ p ∣ n) (hn : Bound n c) (hk : 0 < k)
    (tp : 0 < t) (nt : n.Coprime t) (pt : p.Coprime t)
    {P : ℤ → ℤ → Prop} (H : Slice (p^k*n) t P) :
    Covered (fun x y => P x y ∧ ¬ (p:ℤ) ∣ y) (2*c) := by
  by_cases ne : ∃ a b, P a b ∧ ¬ (p:ℤ) ∣ b
  · obtain ⟨a,b,ab,hb⟩ := ne
    let D := fun r x y : ℤ => P x y ∧ (p:ℤ)^k ∣ r*y-x*b
    have thin (r : ℤ) : Covered (D r) c := by
      apply hn (p^k*t) (by have := hp.pos; positivity)
        ((((hp.coprime_iff_not_dvd.mpr pn).symm).pow_right k).mul_right nt)
      constructor
      · intro x y h
        rw [H.norm h.1]
        push_cast
        ring
      · intro x y u v h g
        apply mergeDvd (pt.pow_left k) _ (H.cross h.1 g.1)
        rw [Nat.cast_pow]
        exact direction hp hb h.2 g.2
    rw [two_mul]
    apply combine (thin a) (thin (-a))
    rintro x y ⟨h,hy⟩
    have m := normDvd H ab
    have cut := dvd_trans (dvd_pow_self (p:ℤ) (by omega : k ≠ 0)) m
    have v := dvd_sub (dvd_mul_of_dvd_left m (y^2)) (dvd_mul_of_dvd_left (normDvd H h) (b^2))
    exact (opposite hp two hb hy cut v).imp (fun l => ⟨h,l⟩) (fun l => ⟨h,l⟩)
  · exact ⟨∅,by simp,fun x y h => (ne ⟨x,y,h⟩).elim⟩

private theorem scaleDown {n c p t : ℕ} (hp : p.Prime) (pt : p.Coprime t)
    {P : ℤ → ℤ → Prop} (H : Slice (p^2*n) t P)
    (ih : ∀ Q, Slice n t Q → Covered Q c) :
    Covered (fun x y => P x y ∧ (p:ℤ) ∣ y) c := by
  let Q := fun u v : ℤ => P (p*u) (p*v)
  have lift : Slice n t Q := by
    constructor
    · intro u v huv
      have eq := H.norm huv
      push_cast at eq
      apply mul_left_cancel₀ (show (p:ℤ)^2 ≠ 0 by have := hp.pos; positivity)
      linear_combination eq
    · intro x y u v h g
      apply cancelDvd (pt.symm.pow_right 2)
      rw [Nat.cast_pow]
      have rel := H.cross h g
      convert rel using 1
      ring
  obtain ⟨B,hb,b⟩ := ih Q lift
  refine ⟨B.image (fun w => (p*w.1,p*w.2)),card_image_le.trans hb,?_⟩
  rintro x y ⟨h,hy⟩
  have hx := firstDvd hp (dvd_trans (dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)) (normDvd H h)) hy
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact mem_image.mpr ⟨(u,v),b u v h,rfl⟩

private theorem singlePower {n t p : ℕ} (hp : p.Prime)
    (pn : ¬ p ∣ n) (pt : p.Coprime t)
    {P : ℤ → ℤ → Prop} (H : Slice (p^1*n) t P)
    {x y : ℤ} (h : P x y) : ¬ (p:ℤ) ∣ y := by
  intro hy
  have hx := firstDvd hp (by simpa using normDvd H h) hy
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  have eq := H.norm h
  push_cast at eq
  have w : (p:ℤ) ∣ ((n*t:ℕ):ℤ) := by
    refine ⟨u^2+2*v^2,?_⟩
    push_cast
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by have := hp.pos; positivity)
    linear_combination -eq
  exact ((hp.dvd_mul.mp (Int.natCast_dvd_natCast.mp w)).elim pn (hp.coprime_iff_not_dvd.mp pt))

private theorem smallMod {p : ℤ} (h : p=5 ∨ p=7 ∨ p=13)
    {x y : ℤ} (dv : p ∣ x^2+2*y^2) : p ∣ y := by
  have rule : ∀ i j : ℕ, i<13 → j<13 → ((i:ℤ)^2+2*(j:ℤ)^2)%p=0 → j%p=0 := by
    suffices ∀ i : ℕ, i < 13 → ∀ j : ℕ, j < 13 →
        ((i:ℤ)^2+2*(j:ℤ)^2)%p=0 → (j:ℤ)%p=0 from fun i j a b => this i a j b
    rcases h with rfl|rfl|rfl <;> decide +kernel
  have pos : 0 < p := by omega
  have r (z : ℤ) : ((z%p).toNat:ℤ)=z%p := Int.toNat_of_nonneg (Int.emod_nonneg z pos.ne')
  have u (z : ℤ) : (z%p).toNat < 13 := by have := Int.emod_lt z pos.ne';omega
  have m := rule _ _ (u x) (u y)
  rw [r,r,Int.emod_emod] at m
  apply Int.dvd_of_emod_eq_zero
  apply m
  have e := Int.emod_eq_zero_of_dvd dv
  simpa only [pow_two,Int.add_emod,Int.mul_emod,Int.emod_emod] using e

private theorem evenCoord {x y : ℤ} (dv : (4:ℤ) ∣ x^2+2*y^2) : (2:ℤ) ∣ y := by
  have m := (dvd_add_left (dvd_mul_right (2:ℤ) (y^2))).mp (dvd_trans (by decide : (2:ℤ) ∣ 4) dv)
  obtain ⟨a,ha⟩ := Int.prime_two.dvd_of_dvd_pow m
  obtain ⟨b,hb⟩ := dv
  rw [ha] at hb
  apply Int.prime_two.dvd_of_dvd_pow (n:=2)
  exact ⟨b-a^2,by nlinarith only [hb]⟩

private def inert (p : ℕ) : Prop := p=2 ∨ p=5 ∨ p=7 ∨ p=13
private instance (p : ℕ) : Decidable (inert p) := by unfold inert;infer_instance

private def cost (p k : ℕ) : ℕ := if inert p then 1 else k+1

private theorem ramified {n c t : ℕ} (hn : Bound n c)
    (pn : ¬ 2 ∣ n) (tp : 0 < t) (nt : n.Coprime t) (pt : Nat.Coprime 2 t)
    {P : ℤ → ℤ → Prop} (H : Slice (2^1*n) t P) : Covered P c := by
  have ev {x y} (h : P x y) : (2:ℤ) ∣ x := by
    have e : (2:ℤ) ∣ x^2+2*y^2 := by simpa using normDvd H h
    exact Int.prime_two.dvd_of_dvd_pow ((dvd_add_left (dvd_mul_right _ _)).mp e)
  apply hn (2*t) (by omega) ((Nat.prime_two.coprime_iff_not_dvd.mpr pn).symm.mul_right nt)
  constructor
  · intro x y h
    rw [H.norm h]
    push_cast
    ring
  · intro x y u v h g
    apply mergeDvd pt _ (H.cross h g)
    norm_num
    exact dvd_sub (dvd_mul_of_dvd_left (ev h) _) (dvd_mul_of_dvd_left (ev g) _)

private theorem liftPower {p n c : ℕ} (hp : p.Prime)
    (pn : ¬ p ∣ n) (hn : Bound n c)
    {t : ℕ} (tp : 0 < t) (nt : n.Coprime t) (pt : p.Coprime t)
    (k : ℕ) : ∀ P, Slice (p^k*n) t P → Covered P (cost p k*c) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro P H
    cases k with
    | zero =>
      have e : cost p 0 = 1 := by simp [cost]
      rw [e,one_mul]
      exact hn t tp nt P (by simpa using H)
    | succ k =>
      have lower (j : ℕ) (hj : k = j+1) :
          Covered (fun x y => P x y ∧ (p:ℤ) ∣ y) (cost p j*c) := by
        have e : p^(k+1)*n = p^2*(p^j*n) := by rw [hj,pow_add];ring
        rw [e] at H
        exact scaleDown hp pt H (ih j (by omega))
      by_cases bad : inert p
      · rw [cost,if_pos bad,one_mul]
        by_cases singleTwo : p=2 ∧ k=0
        · obtain ⟨rfl,rfl⟩ := singleTwo
          exact ramified hn pn tp nt pt H
        have force {x y} (h : P x y) : (p:ℤ) ∣ y := by
          have d := normDvd H h
          rcases bad with rfl|small
          · have h4 := dvd_trans (pow_dvd_pow (2:ℤ) (show 2 ≤ k+1 by omega)) (by simpa using d :
                (2:ℤ)^(k+1) ∣ x^2+2*y^2)
            norm_num
            exact evenCoord (by norm_num at h4;exact h4)
          · apply smallMod _ (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) d)
            omega
        cases k with
        | zero =>
          exact ⟨∅,by simp,fun _ _ h => (singlePower hp pn pt H h (force h)).elim⟩
        | succ j =>
          have l := lower j rfl
          rw [cost,if_pos bad,one_mul] at l
          obtain ⟨B,hb,F⟩ := l
          exact ⟨B,hb,fun x y h => F x y ⟨h,force h⟩⟩
      · have prim := splitPrimitive hp (fun h => bad (Or.inl h)) pn hn
          (Nat.succ_pos k) tp nt pt H
        rw [cost,if_neg bad]
        cases k with
        | zero =>
          obtain ⟨B,hb,F⟩ := prim
          exact ⟨B,hb,fun x y h => F x y ⟨h,singlePower hp pn pt H h⟩⟩
        | succ j =>
          have l := lower j rfl
          rw [cost,if_neg bad] at l
          rw [show (j+1+1+1)*c = 2*c+(j+1)*c by ring]
          apply combine prim l
          intro x y h
          by_cases v : (p:ℤ) ∣ y
          · exact Or.inr ⟨h,v⟩
          · exact Or.inl ⟨h,v⟩

private theorem allLarge (p k : ℕ) (hp : 16 ≤ p) : (k+1)^4 ≤ p^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ (2*(k+1))^4 := Nat.pow_le_pow_left (by omega) _
      _ = (k+1)^4*16 := by ring
      _ ≤ _ := by rw [pow_succ p];exact Nat.mul_le_mul ih hp

private theorem threeCost (k : ℕ) : (k+1)^4 ≤ 10*3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases low : k<3
    · interval_cases k <;> decide
    have step := Nat.pow_le_pow_left (show 4*(k+1+1) ≤ 5*(k+1) by omega) 4
    rw [pow_succ 3]
    nlinarith only [step,ih,Nat.zero_le (3^k)]

private theorem elevenCost (k : ℕ) : 16*(k+1)^4 ≤ 24*11^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases low : k=0
    · subst k;decide
    have step := Nat.pow_le_pow_left (show 2*(k+1+1) ≤ 3*(k+1) by omega) 4
    rw [pow_succ 11]
    nlinarith only [step,ih,Nat.zero_le (11^k)]

private def F (n : ℕ) := (if 3 ∣ n then 10 else 1) * (if 11 ∣ n then 24 else 16)

private theorem accumulate {p n k : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) (kp : 0 < k) :
    (cost p k)^4 * F n ≤ F (p^k*n) * p^k := by
  have d : p ∣ p^k*n := dvd_mul_of_dvd_left (dvd_pow_self _ kp.ne') _
  have dv : n ∣ p^k*n := dvd_mul_left _ _
  have a : (if 3 ∣ n then 10 else 1) ≤ (if 3 ∣ p^k*n then 10 else 1) := by
    by_cases h3 : 3 ∣ n
    · rw [if_pos h3,if_pos (dvd_trans h3 dv)]
    · rw [if_neg h3];split <;> decide
  have b : (if 11 ∣ n then 24 else 16) ≤ (if 11 ∣ p^k*n then 24 else 16) := by
    by_cases h11 : 11 ∣ n
    · rw [if_pos h11,if_pos (dvd_trans h11 dv)]
    · rw [if_neg h11];split <;> decide
  by_cases p3 : p=3
  · subst p
    rw [cost,if_neg (by decide : ¬ inert 3),F,F,if_neg h,if_pos d,one_mul]
    nlinarith only [Nat.mul_le_mul (threeCost k) b]
  by_cases p11 : p=11
  · subst p
    rw [cost,if_neg (by decide : ¬ inert 11),F,F,if_neg h,if_pos d]
    nlinarith only [Nat.mul_le_mul (elevenCost k) a]
  have other : (cost p k)^4 ≤ p^k := by
    by_cases sm : inert p
    · rw [cost,if_pos sm,one_pow]
      exact Nat.one_le_pow k p hp.pos
    have large : 16 ≤ p := by
      by_contra! bad
      unfold inert at sm
      interval_cases p <;> contradiction
    rw [cost,if_neg sm]
    exact allLarge p k large
  rw [mul_comm (F _)]
  exact Nat.mul_le_mul other (Nat.mul_le_mul a b)

private theorem globalBound (n : ℕ) (np : 0 < n) : ∃ c, Bound n c ∧ c^4 ≤ F n * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=1
    · subst n
      exact ⟨2,single,by decide⟩
    obtain ⟨p,hp,pn⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨k,m,pm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd np.ne' p hp.ne_one
    have kp : 0 < k := Nat.pos_of_ne_zero (by intro hk;subst k;apply pm;simpa using pn)
    have mp : 0 < m := Nat.pos_of_ne_zero (by intro hm;subst m;simp at np)
    have lt : m < p^k*m := by
      have h := Nat.pow_le_pow_right hp.pos kp
      have p2 := hp.two_le
      rw [pow_one] at h
      nlinarith
    obtain ⟨c,bc,cc⟩ := ih m lt mp
    refine ⟨cost p k*c,?_,?_⟩
    · intro t tp cop
      exact liftPower hp pm bc tp (Nat.Coprime.of_dvd_left (dvd_mul_left _ _) cop)
        (Nat.Coprime.of_dvd_left pn cop) k
    · rw [mul_pow]
      calc
        _ ≤ (cost p k)^4 * (F m*m) := Nat.mul_le_mul_left _ cc
        _ ≤ _ := by
          rw [← mul_assoc,← mul_assoc]
          exact Nat.mul_le_mul_right _ (accumulate hp pm kp)

theorem fourth (m : ℕ) (hm : 0 < m) :
    ∃ B : Finset (ℤ × ℤ), B.card^4 ≤ 240*m ∧
      ∀ x y : ℤ, x^2+2*y^2=(m:ℤ) → (x,y) ∈ B := by
  obtain ⟨c,bc,hc⟩ := globalBound m hm
  have s : Slice m 1 (fun x y => x^2+2*y^2=(m:ℤ)) := by
    constructor
    · intros;simpa
    · intros;simp
  obtain ⟨B,hB,F'⟩ := bc 1 (by decide) (by simp) _ s
  have h : F m ≤ 240 := by unfold F;split <;> split <;> decide
  exact ⟨B,(Nat.pow_le_pow_left hB 4).trans (hc.trans (Nat.mul_le_mul_right _ h)),F'⟩

end BinaryCensus

theorem OMA.solution : OMA.R_oeis_a290342_R1_H2_R1_H2_R1.H1 := by
  intro m hm
  obtain ⟨B,hB,h⟩ := BinaryCensus.fourth m (by omega)
  refine ⟨B,?_,h⟩
  by_cases lim : B.card ≤ 256
  · exact (Nat.pow_le_pow_left lim 3).trans hm
  have : 240*B.card^3 ≤ 240*m := by
    calc
      _ ≤ B.card*B.card^3 := Nat.mul_le_mul_right _ (by omega)
      _ = B.card^4 := by ring
      _ ≤ 240*m := hB
  omega
