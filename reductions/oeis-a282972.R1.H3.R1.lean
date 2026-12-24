import OMAReductions.R_oeis_a282972_R1

/-!
For the third diagonal norm family, simultaneous scaling removes every
fourth-power divisor. Squares have the witness x=t=0. When n=0 mod 4,
both square coordinates are even; dividing their terms by 4 changes
4*x^4 into x^4. When n=3 mod 4 the coefficient must be even, both square
coordinates must be odd, and the parity of x is determined by n mod 8.
Credit to @parton69 for the parent diagonal-family reduction.
-/

namespace DiagonalQuartic

private theorem coeff_mod_four {d : ℕ}
    (hd : d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229]) :
    d%4=1 ∨ d%4=2 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem even_coefficients {d : ℕ}
    (hd : d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229]) (h : d%4=2) :
    d ∈ [2,10,26,34,74,122,202,290,2042] ∧ d%8=2 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | omega

private theorem sq_residue_four (u : ℕ) : u^2%4=u%2 := by
  have H := (Nat.mod_modEq u 4).pow 2
  change (u%4)^2%4 = u^2%4 at H
  have h := Nat.mod_mod_of_dvd u (by decide : 2 ∣ 4)
  have ht := Nat.mod_lt u (by decide : 0 < 4)
  generalize he : u%4 = v at *
  interval_cases v <;> norm_num at H h ⊢ <;> omega

private theorem sq_residue_eight {u : ℕ} (hodd : u%2=1) : u^2%8=1 := by
  have H := (Nat.mod_modEq u 8).pow 2
  change (u%8)^2%8 = u^2%8 at H
  have h := Nat.mod_mod_of_dvd u (by decide : 2 ∣ 8)
  have ht := Nat.mod_lt u (by decide : 0 < 8)
  generalize he : u%8 = v at *
  interval_cases v <;> norm_num at H h ⊢ <;> omega

private theorem quartic_mod_eight (x : ℕ) : (4*x^4)%8 = 4*(x%2) := by
  have hey := ((Nat.mod_modEq x 2).pow 4).symm
  have H : x^4%2 = x%2 := by
    change x^4%2 = (x%2)^4%2 at hey
    rw [hey]
    have ht := Nat.mod_lt x (by decide : 0 < 2)
    generalize he : x%2 = v at *
    interval_cases v <;> decide
  rw [show (8:ℕ) = 4*2 by decide,Nat.mul_mod_mul_left,H]

private theorem norm_mod_four {d x t w n : ℕ} (h : 4*x^4+d*t^2+w^2=n) :
    (d%4*(t%2)+w%2)%4 = n%4 := by
  have ht : t%2 ≡ t^2 [MOD 4] := by
    change (t%2)%4 = t^2%4
    rw [sq_residue_four,Nat.mod_eq_of_lt (by omega)]
  have hw : w%2 ≡ w^2 [MOD 4] := by
    change (w%2)%4 = w^2%4
    rw [sq_residue_four,Nat.mod_eq_of_lt (by omega)]
  have hx : 0 ≡ 4*x^4 [MOD 4] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 4 _)
    |>.symm
  have hh := (hx.add ((Nat.mod_modEq d 4).mul ht)).add hw
  simpa only [zero_add,h,Nat.ModEq] using hh

theorem norm_divide_four {d x t w m : ℕ}
    (hd : d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229])
    (hw : 0 < w) (h : 4*x^4+d*t^2+w^2=4*m) :
    ∃ a b : ℕ, t=2*a ∧ w=2*b ∧ 0 < b ∧ x^4+d*a^2+b^2=m := by
  have H := norm_mod_four h
  have ht0 : t%2 = 0 ∨ t%2 = 1 := by omega
  have hw0 : w%2 = 0 ∨ w%2 = 1 := by omega
  have hpar : t%2=0 ∧ w%2=0 := by
    rcases coeff_mod_four hd with hd' | hd' <;>
      rcases ht0 with ht | ht <;> rcases hw0 with hw' | hw' <;>
      simp_all
  let a := t/2
  let b := w/2
  have ht : t = 2*a := by dsimp [a]; omega
  have hb : w = 2*b := by dsimp [b]; omega
  refine ⟨a,b,ht,hb,by omega,?_⟩
  have hh : 4*(x^4+d*a^2+b^2) = 4*m := by
    calc
      _ = 4*x^4+d*(2*a)^2+(2*b)^2 := by ring
      _ = 4*m := by rwa [← ht,← hb]
  omega

theorem norm_three_mod_four {d x t w n : ℕ}
    (hd : d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229])
    (hn : n%4=3) (h : 4*x^4+d*t^2+w^2=n) :
    d ∈ [2,10,26,34,74,122,202,290,2042] ∧ t%2=1 ∧ w%2=1 ∧
      n%8 = 4*(x%2)+3 := by
  have H := norm_mod_four h
  rw [hn] at H
  have ht0 : t%2 = 0 ∨ t%2 = 1 := by omega
  have hw0 : w%2 = 0 ∨ w%2 = 1 := by omega
  have hpar : d%4=2 ∧ t%2=1 ∧ w%2=1 := by
    rcases coeff_mod_four hd with hd' | hd' <;>
      rcases ht0 with ht | ht <;> rcases hw0 with hw | hw <;>
      simp_all
  obtain ⟨hd',hd8⟩ := even_coefficients hd hpar.1
  refine ⟨hd',hpar.2.1,hpar.2.2,?_⟩
  have ht8 := sq_residue_eight hpar.2.1
  have hw8 := sq_residue_eight hpar.2.2
  have hx8 := quartic_mod_eight x
  have hdt : (d*t^2)%8 = 2 := by rw [Nat.mul_mod,hd8,ht8]
  rw [← h, Nat.add_mod _ (w^2), hw8, Nat.add_mod (4*x^4), hdt,hx8]
  omega

theorem fourth_power_core
    (h : ∀ n : ℕ, 0 < n → ¬ 16 ∣ n → (∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) →
      ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ 4*x^4+d*t^2+w^2=n) :
    OMA.R_oeis_a282972_R1.H3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hn16
    by_cases hcore : ∀ a : ℕ, 1 < a → ¬ a^4 ∣ n
    · exact h n hn hn16 hcore
    · push Not at hcore
      obtain ⟨a,ha,m,hm⟩ := hcore
      have ha4 : 1 < a^4 := one_lt_pow₀ ha (by decide)
      have hmpos : 0 < m := by
        by_contra! hzero
        simp [show m=0 by omega] at hm
        omega
      have hmlt : m < n := by calc
        m < a^4*m := by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right ha4 hmpos
        _ = n := hm.symm
      have hm16 : ¬ 16 ∣ m := fun hh => hn16 (hm ▸ dvd_mul_of_dvd_right hh _)
      obtain ⟨d,hd,x,t,w,hw,heq⟩ := ih m hmlt hmpos hm16
      refine ⟨d,hd,a*x,a^2*t,a^2*w,by positivity,?_⟩
      calc
        _ = a^4*(4*x^4+d*t^2+w^2) := by ring
        _ = n := by rw [heq,hm]


end DiagonalQuartic

namespace OMA.R_oeis_a282972_R1_H3_R1

/-- A non-square fourth-power-free input in the classes 1 and 2 modulo 4. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (n%4=1 ∨ n%4=2) → ¬ IsSquare n →
    (∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) →
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ 4*x^4+d*t^2+w^2=n

/-- The residue 3 modulo 8 forces even x and odd t,w. -/
def H2 : Prop :=
  ∀ n : ℕ, n%8=3 → (∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) →
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 64*x^4+d*t^2+w^2=n

/-- The residue 7 modulo 8 forces odd x, t and w. -/
def H3 : Prop :=
  ∀ n : ℕ, n%8=7 → (∀ a : ℕ, 1 < a → ¬ a^4 ∣ n) →
    ∃ d ∈ [2,10,26,34,74,122,202,290,2042], ∃ x t w : ℕ,
      t%2=1 ∧ w%2=1 ∧ 4*(2*x+1)^4+d*t^2+w^2=n

/-- For inputs 4*m the positive square and the binary coefficient term divide by 4. -/
def H4 : Prop :=
  ∀ m : ℕ, 0 < m → ¬ 4 ∣ m → ¬ IsSquare m →
    (∀ a : ℕ, 1 < a → ¬ a^4 ∣ m) →
    ∃ d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229],
      ∃ x t w : ℕ, 0 < w ∧ x^4+d*t^2+w^2=m

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a282972_R1.H3 := by
  intro h1 h2 h3 h4
  apply DiagonalQuartic.fourth_power_core
  intro n hn hn16 hcore
  have hsub {d : ℕ} (hd : d ∈ [2,10,26,34,74,122,202,290,2042]) :
      d ∈ [1,2,10,13,26,34,74,122,157,202,290,1741,2042,4229] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  by_cases hs : IsSquare n
  · obtain ⟨w,hw⟩ := hs
    refine ⟨1,by decide,0,0,w,?_,?_⟩
    · by_contra! hzero
      simp [show w=0 by omega] at hw
      omega
    · simpa only [zero_pow (show 4≠0 by decide),zero_pow (show 2≠0 by decide),
        mul_zero,zero_add,pow_two] using hw.symm
  by_cases hn4 : 4 ∣ n
  · obtain ⟨m,hm⟩ := hn4
    have hm4 : ¬ 4 ∣ m := by
      rintro ⟨k,hk⟩
      exact hn16 ⟨k,by omega⟩
    have hms : ¬ IsSquare m := by
      rintro ⟨w,hw⟩
      exact hs ⟨2*w,by rw [hm,hw]; ring⟩
    have hmc (a : ℕ) (ha : 1 < a) : ¬ a^4 ∣ m := fun h =>
      hcore a ha (hm ▸ dvd_mul_of_dvd_right h _)
    obtain ⟨d,hd,x,t,w,hw,h⟩ := h4 m (by omega) hm4 hms hmc
    refine ⟨d,hd,x,2*t,2*w,by omega,?_⟩
    calc
      _ = 4*(x^4+d*t^2+w^2) := by ring
      _ = n := by rw [h,hm]
  · have hremainder : n%4=1 ∨ n%4=2 ∨ n%4=3 := by
      have hh := Nat.dvd_iff_mod_eq_zero.not.mp hn4
      omega
    rcases hremainder with h | h | h
    · exact h1 n hn (Or.inl h) hs hcore
    · exact h1 n hn (Or.inr h) hs hcore
    · by_cases h8 : n%8=3
      · obtain ⟨d,hd,x,t,w,_,hw,heq⟩ := h2 n h8 hcore
        refine ⟨d,hsub hd,2*x,t,w,by omega,?_⟩
        calc
          _ = 64*x^4+d*t^2+w^2 := by ring
          _ = n := heq
      · obtain ⟨d,hd,x,t,w,_,hw,heq⟩ := h3 n (by omega) hcore
        exact ⟨d,hsub hd,2*x+1,t,w,by omega,heq⟩


end OMA.R_oeis_a282972_R1_H3_R1
