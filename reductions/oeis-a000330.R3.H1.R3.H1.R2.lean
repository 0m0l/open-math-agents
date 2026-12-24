import OMAReductions.R_oeis_a000330_R3_H1_R3

-- Credit: @ihor-sokoliuk
/-!
For a fixed total t = a + b + c + 1, the complements t-a, t-b, t-c have
known sum and product. A smallest absolute divisor leaves a quadratic whose
discriminant detects the other two factors. The local conditions retain
exactly one fifth of all totals for each target, before any factorization.
-/

namespace OMA.R_oeis_a000330_R3_H1_R3_H1_R2

open OMA.S_oeis_a000330

def H1 : Prop := ∃ t : ℤ,
    4 ≤ t % 8 ∧ t % 9 ≠ 3 ∧ t % 9 ≠ 8 ∧ t % 5 ≠ 0 ∧ t % 5 ≠ 3 ∧ t % 7 ≠ 3 ∧
    let m := generalizedPolygonalPyramidal 4 t - 5323
    ∃ d ∈ m.divisors, d.natAbs ^ 3 ≤ m.natAbs ∧
      let D := (2*t+1-d)^2 - 4*(m/d)
      D.sqrt * D.sqrt = D

def H2 : Prop := ∃ t : ℤ,
    2 ≤ t % 8 ∧ t % 8 ≤ 5 ∧ t % 9 ≠ 3 ∧ t % 9 ≠ 8 ∧ t % 5 ≠ 1 ∧ t % 5 ≠ 4 ∧
    t % 7 ≠ 3 ∧
    let m := generalizedPolygonalPyramidal 4 t - 8782
    ∃ d ∈ m.divisors, d.natAbs ^ 3 ≤ m.natAbs ∧
      let D := (2*t+1-d)^2 - 4*(m/d)
      D.sqrt * D.sqrt = D

private theorem times_six (x : ℤ) :
    6 * generalizedPolygonalPyramidal 4 x = x*(x+1)*(2*x+1) := by
  have h := PyramidWitnesses.reflected x
  norm_num [generalizedPolygonalPyramidal] at h ⊢
  rw [show -((-x-1)*x*(2*(-x-1)+1)) = -(x*(x+1)*(2*x+1)) by ring] at h
  generalize x*(x+1)*(2*x+1) = z at h ⊢
  omega

theorem complement_product (t a b c : ℤ) (h : t = a + b + c + 1) :
    generalizedPolygonalPyramidal 4 t -
      (generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b +
        generalizedPolygonalPyramidal 4 c) = (t-a)*(t-b)*(t-c) := by
  apply mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0)
  rw [mul_sub, mul_add, mul_add, times_six t, times_six a, times_six b, times_six c, h]
  ring

private theorem split_pair (s q r : ℤ) (e : r*r = s^2-4*q) :
    ∃ v w : ℤ, v+w=s ∧ v*w=q := by
  have hm : s % 2 = r % 2 := by
    have h : (s % 2)^2 ≡ (r % 2)^2 [ZMOD 2] := by
      calc
        _ ≡ s^2 [ZMOD 2] := (Int.mod_modEq _ _).pow _
        _ ≡ r^2 [ZMOD 2] := by rw [Int.ModEq, pow_two r, e]; omega
        _ ≡ _ [ZMOD 2] := ((Int.mod_modEq _ _).pow _).symm
    rw [Int.ModEq] at h
    rcases (show s%2=0 ∨ s%2=1 by omega) with hs|hs <;>
      rcases (show r%2=0 ∨ r%2=1 by omega) with hr|hr <;> rw [hs,hr] at h <;> omega
  refine ⟨(s+r)/2, (s-r)/2, by omega, ?_⟩
  have hp : 2*((s+r)/2) = s+r := by omega
  have hn : 2*((s-r)/2) = s-r := by omega
  apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
  rw [show 4*((s+r)/2*((s-r)/2)) = 2*((s+r)/2)*(2*((s-r)/2)) by ring, hp, hn]
  nlinarith

theorem reconstruct (n t d : ℤ) (hd : d ∈ (generalizedPolygonalPyramidal 4 t - n).divisors)
    (hs : let D := (2*t+1-d)^2 - 4*((generalizedPolygonalPyramidal 4 t - n)/d)
          D.sqrt * D.sqrt = D) :
    ∃ a b c : ℤ, n = generalizedPolygonalPyramidal 4 a +
      generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c := by
  obtain ⟨v,w,hv,hw⟩ := split_pair (2*t+1-d) ((generalizedPolygonalPyramidal 4 t - n)/d) _ hs
  have h := complement_product t (t-d) (t-v) (t-w) (by omega)
  simp only [sub_sub_cancel, mul_assoc, hw, Int.mul_ediv_cancel_of_dvd
    (Int.dvd_of_mem_divisors hd)] at h
  exact ⟨t-d,t-v,t-w,by omega⟩

private theorem sieve {n t u v : ℤ}
    (e : t*(t+1)*(2*t+1) = 6*(n+u*v*(2*t+1-u-v)))
    (p : ℕ) (hp : 0 < p) (C : ℤ → Prop)
    (test : ∀ i j k : Fin p,
      let a : ℤ := i.val
      let b : ℤ := j.val
      let c : ℤ := k.val
      (a*(a+1)*(2*a+1) - 6*(n+b*c*(2*a+1-b-c))) % p = 0 → C a) :
    C (t % p) := by
  have reduce (z : ℤ) : ∃ i : Fin p, (i.val : ℤ) = z % p := by
    have h := Int.emod_nonneg z (by omega : (p:ℤ) ≠ 0)
    have g := Int.emod_lt_of_pos z (by omega : (0:ℤ) < p)
    exact ⟨⟨(z % p).toNat, by omega⟩, by simp [Int.toNat_of_nonneg h]⟩
  obtain ⟨i,hi⟩ := reduce t
  obtain ⟨j,hj⟩ := reduce u
  obtain ⟨k,hk⟩ := reduce v
  specialize test i j k
  dsimp only at test
  rw [hi,hj,hk] at test
  apply test
  have eq : (t%p)*(t%p+1)*(2*(t%p)+1) - 6*(n+(u%p)*(v%p)*(2*(t%p)+1-u%p-v%p)) ≡
      t*(t+1)*(2*t+1) - 6*(n+u*v*(2*t+1-u-v)) [ZMOD p] := by
    gcongr <;> exact Int.mod_modEq _ _
  rw [Int.ModEq,e,sub_self,Int.zero_emod] at eq
  exact eq

private theorem sieve_first {t u v : ℤ}
    (e : t*(t+1)*(2*t+1) = 6*(5323+u*v*(2*t+1-u-v))) :
    4 ≤ t % 8 ∧ t % 9 ≠ 3 ∧ t % 9 ≠ 8 ∧ t % 5 ≠ 0 ∧ t % 5 ≠ 3 ∧ t % 7 ≠ 3 := by
  have h8 := sieve e 8 (by decide) (fun a => 4 ≤ a) (by decide +kernel)
  have h9 := sieve e 9 (by decide) (fun a => a ≠ 3 ∧ a ≠ 8) (by decide +kernel)
  have h5 := sieve e 5 (by decide) (fun a => a ≠ 0 ∧ a ≠ 3) (by decide +kernel)
  have h7 := sieve e 7 (by decide) (fun a => a ≠ 3) (by decide +kernel)
  exact ⟨h8,h9.1,h9.2,h5.1,h5.2,h7⟩



private theorem sieve_second {t u v : ℤ}
    (e : t*(t+1)*(2*t+1) = 6*(8782+u*v*(2*t+1-u-v))) :
    2 ≤ t % 8 ∧ t % 8 ≤ 5 ∧ t % 9 ≠ 3 ∧ t % 9 ≠ 8 ∧ t % 5 ≠ 1 ∧ t % 5 ≠ 4 ∧
    t % 7 ≠ 3 := by
  have h8 := sieve e 8 (by decide) (fun a => 2 ≤ a ∧ a ≤ 5) (by decide +kernel)
  have h9 := sieve e 9 (by decide) (fun a => a ≠ 3 ∧ a ≠ 8) (by decide +kernel)
  have h5 := sieve e 5 (by decide) (fun a => a ≠ 1 ∧ a ≠ 4) (by decide +kernel)
  have h7 := sieve e 7 (by decide) (fun a => a ≠ 3) (by decide +kernel)
  exact ⟨h8.1,h8.2,h9.1,h9.2,h5.1,h5.2,h7⟩

private theorem nonzero (t n : ℤ) (hn : n = 5323 ∨ n = 8782) :
    generalizedPolygonalPyramidal 4 t - n ≠ 0 := by
  intro he
  have e : (t%5)*(t%5+1)*(2*(t%5)+1) ≡ t*(t+1)*(2*t+1) [ZMOD 5] := by
    gcongr <;> exact Int.mod_modEq _ _
  rw [← times_six t,sub_eq_zero.mp he, Int.ModEq] at e
  rcases hn with rfl|rfl <;>
    rcases (show t%5=0 ∨ t%5=1 ∨ t%5=2 ∨ t%5=3 ∨ t%5=4 by omega) with h|h|h|h|h <;>
    rw [h] at e <;> norm_num at e

private theorem pick (s m u v w : ℤ) (e : u+v+w=s) (f : u*v*w=m) :
    ∃ d x y : ℤ, d+x+y=s ∧ d*x*y=m ∧ d.natAbs ≤ x.natAbs ∧ d.natAbs ≤ y.natAbs := by
  rcases le_total u.natAbs v.natAbs with h|h
  · rcases le_total u.natAbs w.natAbs with g|g
    · exact ⟨u,v,w,e,f,h,g⟩
    · exact ⟨w,u,v,by omega,by rw [← f]; ring,g,g.trans h⟩
  · rcases le_total v.natAbs w.natAbs with g|g
    · exact ⟨v,u,w,by omega,by rw [← f]; ring,h,g⟩
    · exact ⟨w,u,v,by omega,by rw [← f]; ring,g.trans h,g⟩

theorem necessary (t n a b c : ℤ) (ht : t = a+b+c+1) (hn : n = 5323 ∨ n = 8782)
    (h : n = generalizedPolygonalPyramidal 4 a +
      generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) :
    ∃ d ∈ (generalizedPolygonalPyramidal 4 t - n).divisors,
      d.natAbs ^ 3 ≤ (generalizedPolygonalPyramidal 4 t - n).natAbs ∧
      (∃ x : ℤ, t*(t+1)*(2*t+1) = 6*(n+d*x*(2*t+1-d-x))) ∧
      let D := (2*t+1-d)^2 - 4*((generalizedPolygonalPyramidal 4 t - n)/d)
      D.sqrt * D.sqrt = D := by
  have prod := complement_product t a b c ht
  rw [← h] at prod
  obtain ⟨d,x,y,hs,hm,hx,hy⟩ :=
    pick (2*t+1) _ (t-a) (t-b) (t-c) (by omega) prod.symm
  have hnz := nonzero t n hn
  have hd : d ≠ 0 := by
    intro hz
    apply hnz
    rw [← hm,hz,zero_mul,zero_mul]
  refine ⟨d,Int.mem_divisors.mpr ⟨⟨x*y,by rw [←hm,mul_assoc]⟩,hnz⟩,?_,⟨x,?_⟩,?_⟩
  · rw [←hm,Int.natAbs_mul,Int.natAbs_mul,pow_succ,sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hy
  · rw [← times_six,show 2*t+1-d-x = y by omega,hm]
    ring
  · dsimp only
    apply (Int.exists_mul_self _).mp
    refine ⟨x-y,?_⟩
    rw [← hm,mul_assoc d x y,Int.mul_ediv_cancel_left _ hd,show 2*t+1-d=x+y by omega]
    ring

theorem first_iff : H1 ↔ ∃ a b c : ℤ, (5323 : ℤ) = generalizedPolygonalPyramidal 4 a +
    generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c := by
  constructor
  · rintro ⟨t,_,_,_,_,_,_,d,hd,_,hs⟩
    exact reconstruct 5323 t d hd hs
  · rintro ⟨a,b,c,h⟩
    obtain ⟨d,hd,hb,⟨x,e⟩,hs⟩ := necessary (a+b+c+1) 5323 a b c rfl (.inl rfl) h
    obtain ⟨p,q,r,s,u,v⟩ := sieve_first e
    exact ⟨a+b+c+1,p,q,r,s,u,v,d,hd,hb,hs⟩

theorem second_iff : H2 ↔ ∃ a b c : ℤ, (8782 : ℤ) = generalizedPolygonalPyramidal 4 a +
    generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c := by
  constructor
  · rintro ⟨t,_,_,_,_,_,_,_,d,hd,_,hs⟩
    exact reconstruct 8782 t d hd hs
  · rintro ⟨a,b,c,h⟩
    obtain ⟨d,hd,hb,⟨x,e⟩,hs⟩ := necessary (a+b+c+1) 8782 a b c rfl (.inr rfl) h
    obtain ⟨p,q,r,s,u,v,w⟩ := sieve_second e
    exact ⟨a+b+c+1,p,q,r,s,u,v,w,d,hd,hb,hs⟩

-- The following triple comes from
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a000330.R3.H1.R2.H3.R1.lean
theorem witness_13527 :
    (13527 : ℤ) = generalizedPolygonalPyramidal 4 (-5918869029) +
      generalizedPolygonalPyramidal 4 (-5558772470) + generalizedPolygonalPyramidal 4 7237571096 :=
  by decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a000330_R3_H1_R3.H1 := by
  intro h1 h2 n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl
  · exact first_iff.mp h1
  · exact second_iff.mp h2
  · exact ⟨-5918869029,-5558772470,7237571096,witness_13527⟩

end OMA.R_oeis_a000330_R3_H1_R3_H1_R2
