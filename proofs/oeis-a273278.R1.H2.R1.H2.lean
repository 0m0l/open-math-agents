import OMAReductions.R_oeis_a273278_R1_H2_R1
import Mathlib

/- https://oeis.org/A273278. Formalize the odd y,z observation by
@loeforte (desk note 1418837). Split the difference of two squares
(t-xy)(t+xy), recovering x by exact division in the converse. -/
-- Credit: @pankajarm

private theorem parity (x y z w t : ℕ) (hs : (x^2+y^2+z^2+w^2)%8 = 7)
    (ht : x^2*y^2 + 3*y^2*z^2 + 2*z^2*w^2 = t*t) : y%2=1 ∧ z%2=1 := by
  have sq (a : ℕ) : Nat.ModEq 8 ((a%4)^2) (a^2) := by
    have tab : ∀ i : Fin 8, (i.val%4)^2%8 = i.val^2%8 := by decide +kernel
    change (a%4)^2%8 = a^2%8
    rw [Nat.pow_mod a]
    simpa only [Nat.mod_mod_of_dvd a (show 4 ∣ 8 by decide)] using
      tab ⟨a%8, Nat.mod_lt a (by decide)⟩
  have tab : ∀ i j k l u : Fin 4, (i.val^2+j.val^2+k.val^2+l.val^2)%8 = 7 →
      (i.val^2*j.val^2+3*j.val^2*k.val^2+2*k.val^2*l.val^2)%8 = u.val^2%8 →
      j.val%2 = 1 ∧ k.val%2 = 1 := by decide +kernel
  have hs' := (((sq x).add (sq y)).add (sq z)).add (sq w)
  have ht' := (((sq x).mul (sq y)).add (((Nat.ModEq.refl (n := 8) 3).mul
    (sq y)).mul (sq z))).add (((Nat.ModEq.refl (n := 8) 2).mul (sq z)).mul (sq w))
  rw [← pow_two t] at ht
  rw [ht] at ht'
  have h := tab ⟨x%4,by omega⟩ ⟨y%4,by omega⟩ ⟨z%4,by omega⟩ ⟨w%4,by omega⟩
    ⟨t%4,by omega⟩ (Eq.trans hs' hs) (ht'.trans (sq t).symm)
  simpa only [Nat.mod_mod_of_dvd y (show 2 ∣ 4 by decide),
    Nat.mod_mod_of_dvd z (show 2 ∣ 4 by decide)] using h

theorem OMA.solution : OMA.R_oeis_a273278_R1_H2_R1.H2 := by
  intro n hn
  constructor
  · rintro ⟨x,y,z,w,h,t,ht⟩
    rw [h] at hn
    obtain ⟨hy,hz⟩ := parity x y z w t hn ht
    have hle : x*y ≤ t := by
      by_contra! hlt
      have hl := Nat.mul_self_lt_mul_self hlt
      rw [← ht, ← pow_two (x*y), mul_pow] at hl
      omega
    let d := t - x*y
    have hd : t = d + x*y := (Nat.sub_add_cancel hle).symm
    refine ⟨y,z,w,d,d+2*y*x,hy,hz,Nat.le_add_right ..,?_,?_,?_⟩
    · rw [hd] at ht
      nlinarith only [ht]
    · rw [Nat.add_sub_cancel_left]
      exact dvd_mul_right _ _
    · have hp : 0 < 2*y := by omega
      rwa [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hp]
  · rintro ⟨y,z,w,d,e,_,_,hle,he,hdiv,hn'⟩
    let x := (e-d)/(2*y)
    have hdx : 2*y*x = e-d := Nat.mul_div_cancel' hdiv
    have he' : e = d + 2*y*x := by omega
    refine ⟨x,y,z,w,hn',d+x*y,?_⟩
    rw [he'] at he
    nlinarith only [he]
