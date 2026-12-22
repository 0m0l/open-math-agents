import OMAReductions.R_arxiv_2107_03197_R1

-- Reduction arxiv-2107.03197.R1.H2.R1 of step arxiv-2107.03197.R1.H2
-- Credit: @Hallfred

namespace OMA.R_arxiv_2107_03197_R1_H2_R1

/- Let T=C², X=B²-A² and Y=4 area. The five distances with horizontal
legs X, T±X and 3T±X and common vertical leg Y are integral. Recording a
distance z by the factors z-u and z+u of Y² makes the problem a finite
divisor search for each Y. X is odd, and one of the other four legs is
4 modulo 8. These two legs force 16 ∣ Y. Reduction modulo 3 gives
3 ∣ Y, and the longest-side condition bounds the third leg.

Write r<s for the two smallest half-gaps between paired factors. Their
sum is T. The other three half-gaps are determined by which one is X.
-/

/-- The central leg X is the smaller of the two shortest legs. -/
def H1 : Prop := ¬ ∃ r s y : ℤ, 0 < r ∧ r < s ∧ Odd r ∧ Even s ∧
    IsSquare (r+s) ∧ 0 < y ∧ 48 ∣ y ∧
    (2*r+s)^2+y^2 ≤ 4*(r+s)^2 ∧
    ∀ u ∈ [r,s,2*r+s,2*r+3*s,4*r+3*s],
      ∃ b : ℤ, 0 < b ∧ b*(b+2*u) = y^2

/-- The central leg X is the larger of the two shortest legs. -/
def H2 : Prop := ¬ ∃ r s y : ℤ, 0 < r ∧ r < s ∧ Even r ∧ Odd s ∧
    IsSquare (r+s) ∧ 0 < y ∧ 48 ∣ y ∧
    (r+2*s)^2+y^2 ≤ 4*(r+s)^2 ∧
    ∀ u ∈ [r,s,r+2*s,3*r+2*s,3*r+4*s],
      ∃ b : ℤ, 0 < b ∧ b*(b+2*u) = y^2

lemma residues (z : ℤ) : z^2 % 8 = 0 ∨ z^2 % 8 = 1 ∨ z^2 % 8 = 4 := by
  rw [sq, Int.mul_emod]
  have hl := Int.emod_nonneg z (by decide : (8:ℤ) ≠ 0)
  have hu := Int.emod_lt_of_pos z (by decide : (0:ℤ) < 8)
  interval_cases z % 8 <;> norm_num

lemma oddLeg {x y : ℤ} (hx : Odd x) (h : IsSquare (x^2+y^2)) : 4 ∣ y := by
  obtain ⟨z,hz⟩ := h
  rw [← sq] at hz
  obtain ⟨t,ht⟩ := hx
  have hxx : x^2 % 8 = 1 := by
    rw [sq, Int.mul_emod]
    have hl := Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)
    have hu := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 8)
    generalize heq : x % 8 = r at *
    interval_cases r <;> norm_num <;> omega
  have hr := residues z
  rw [← hz, Int.add_emod, hxx] at hr
  have hy : y^2 % 8 = 0 := by have := residues y; omega
  rw [sq, Int.mul_emod] at hy
  have hl := Int.emod_nonneg y (by decide : (8:ℤ) ≠ 0)
  have hu := Int.emod_lt_of_pos y (by decide : (0:ℤ) < 8)
  generalize heq : y % 8 = r at *
  interval_cases r <;> norm_num at hy <;> omega

lemma fourLeg {x y : ℤ} (hx : x % 8 = 4) (hy : 4 ∣ y)
    (h : IsSquare (x^2+y^2)) : 16 ∣ y := by
  obtain ⟨v,rfl⟩ := hy
  have ht : ∃ t : ℤ, x = 4*(2*t+1) := ⟨x/8, by omega⟩
  obtain ⟨t,rfl⟩ := ht
  have hq : IsSquare ((2*t+1)^2+v^2) := by
    apply Rat.isSquare_intCast_iff.mp
    obtain ⟨z,hz⟩ := h
    refine ⟨(z:ℚ)/4,?_⟩
    have hcast := congrArg (fun n : ℤ => (n:ℚ)) hz
    push_cast at hcast ⊢
    linear_combination hcast / 16
  have := oddLeg (x:=2*t+1) ⟨t,rfl⟩ hq
  omega

lemma pair {u y : ℤ} (hy : 0 < y) (h : IsSquare (u^2+y^2)) :
    ∃ b : ℤ, 0 < b ∧ b*(b+2*u) = y^2 := by
  obtain ⟨z,hz⟩ := h
  have hs := sq_abs z
  refine ⟨|z|-u, ?_, ?_⟩
  · have : u < |z| := by
      by_contra! he
      nlinarith [abs_nonneg z, mul_self_le_mul_self (abs_nonneg z) he]
    omega
  · nlinarith

lemma legPattern {x t y : ℤ} (ht : Odd t) (hx : Odd x) (hy : 4 ∣ y)
    (h₁ : IsSquare ((t-x)^2+y^2)) (h₂ : IsSquare ((t+x)^2+y^2))
    (h₃ : IsSquare ((3*t-x)^2+y^2)) (h₄ : IsSquare ((3*t+x)^2+y^2)) : 16 ∣ y := by
  obtain ⟨i,hi⟩ := ht
  obtain ⟨j,hj⟩ := hx
  have cases : (t-x)%8 = 4 ∨ (t+x)%8 = 4 ∨ (3*t-x)%8 = 4 ∨ (3*t+x)%8 = 4 := by
    omega
  rcases cases with h|h|h|h
  · exact fourLeg h hy h₁
  · exact fourLeg h hy h₂
  · exact fourLeg h hy h₃
  · exact fourLeg h hy h₄

lemma parity {t x y z : ℤ} (ht : Odd t)
    (he : (t-x)^2 + y^2 = (2*z)^2) : Odd x := by
  obtain ⟨i,hi⟩ := ht
  by_contra hn
  have ho : Odd (t-x) := by
    rw [Int.odd_iff] at hn ⊢
    omega
  have hs : IsSquare ((t-x)^2+y^2) := ⟨2*z, by rw [he,sq]⟩
  obtain ⟨w,hw⟩ := oddLeg ho hs
  obtain ⟨j,hj⟩ := ho
  have eq : 4*(z^2 - j^2 - j - 4*w^2) = 1 := by
    rw [hw,hj] at he
    linear_combination -he
  omega

lemma modThree (x : ℤ) : (3 ∣ x ∧ x^2 % 3 = 0) ∨ x^2 % 3 = 1 := by
  rw [sq, Int.mul_emod]
  have hl := Int.emod_nonneg x (by decide : (3:ℤ) ≠ 0)
  have hu := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 3)
  generalize h : x % 3 = r at *
  interval_cases r <;> norm_num; omega

lemma threeHeight {x y c z : ℤ} (h : x^2+y^2 = (c*z)^2)
    (hs : IsSquare ((c^2-x)^2+y^2)) : 3 ∣ y := by
  by_contra hn
  obtain ⟨w,hw⟩ := hs
  rw [← sq] at hw
  have hy : y^2 % 3 = 1 := by have := modThree y; omega
  have ha := congrArg (fun a : ℤ => a % 3) h
  have hb := congrArg (fun a : ℤ => a % 3) hw
  rw [Int.add_emod,hy] at ha hb
  have hx := modThree x
  have hcx := modThree (c^2-x)
  have hz := modThree (c*z)
  have hw' := modThree w
  have hc : 3 ∣ c^2 := by omega
  have hd : 3 ∣ c := (by decide : Prime (3:ℤ)).dvd_of_dvd_pow hc
  have he : 3 ∣ (c*z)^2 := dvd_pow (dvd_mul_of_dvd_left hd z) (by decide)
  omega

theorem main : H1 → H2 → OMA.R_arxiv_2107_03197_R1.H2 := by
  intro left right
  rintro ⟨A,B,C,hA,hAB,hBC,hC,_,oddC,hH,h₁,h₂,h₃⟩
  rw [Rat.isSquare_intCast_iff] at hH h₁ h₂ h₃
  obtain ⟨w,hw⟩ := hH
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  obtain ⟨z,hz⟩ := h₃
  let x : ℤ := (B:ℤ)^2 - (A:ℤ)^2
  let t : ℤ := (C:ℤ)^2
  let y : ℤ := |w|
  have hy : 0 < y := by
    have hp : 0 < ((A:ℤ)+B+C)*(-A+B+C)*((A:ℤ)-B+C)*((A:ℤ)+B-C) :=
      mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by omega)) (by omega)
    rw [hw] at hp
    exact abs_pos.mpr (by intro e; rw [e] at hp; simp at hp)
  have ht : Odd t := by
    have hc : Odd (C:ℤ) := by exact_mod_cast oddC
    exact hc.pow
  have he : (t-x)^2+y^2 = (2*((A:ℤ)*C))^2 := by
    dsimp only [t,x,y]
    rw [sq_abs, sq w, ← hw]
    ring
  have hx := parity ht he
  have eq0 : x^2+y^2 = ((C:ℤ)*z)^2 := by
    dsimp only [x,y]
    rw [sq_abs, sq w, ← hw]
    linear_combination (C:ℤ)^2 * hz
  have h0 : IsSquare (x^2+y^2) := ⟨(C:ℤ)*z,eq0.trans (sq _)⟩
  have hm : IsSquare ((t-x)^2+y^2) := ⟨2*((A:ℤ)*C),he.trans (sq _)⟩
  have eqp : (t+x)^2+y^2 = (2*(B:ℤ)*C)^2 := by
    dsimp only [t,x,y]
    rw [sq_abs, sq w, ← hw]
    ring
  have hp : IsSquare ((t+x)^2+y^2) := ⟨2*(B:ℤ)*C,eqp.trans (sq _)⟩
  have bound : (t+x)^2+y^2 ≤ 4*t^2 := by
    rw [eqp]
    have hl : 2*(B:ℤ)*C ≤ 2*t := by dsimp [t]; nlinarith
    exact (pow_le_pow_left₀ (by positivity) hl 2).trans (by nlinarith)
  have hmm : IsSquare ((3*t-x)^2+y^2) := by
    refine ⟨2*(C:ℤ)*v,?_⟩
    dsimp only [t,x,y]
    rw [sq_abs, sq w, ← hw]
    linear_combination 4*(C:ℤ)^2 * hv
  have hpp : IsSquare ((3*t+x)^2+y^2) := by
    refine ⟨2*(C:ℤ)*u,?_⟩
    dsimp only [t,x,y]
    rw [sq_abs, sq w, ← hw]
    linear_combination 4*(C:ℤ)^2 * hu
  have h16 := legPattern ht hx (oddLeg hx h0) hm hp hmm hpp
  have h3 := threeHeight eq0 hm
  have h48 : 48 ∣ y := by omega
  have hx0 : 0 ≤ x := by dsimp [x]; nlinarith
  have htx : 0 < t-x := by dsimp [t,x]; nlinarith
  have heven : Even (t-x) := ht.sub_odd hx
  have hpat : ∀ d ∈ [x,t-x,t+x,3*t-x,3*t+x], ∃ b : ℤ, 0 < b ∧ b*(b+2*d) = y^2 := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl
    · exact pair hy h0
    · exact pair hy hm
    · exact pair hy hp
    · exact pair hy hmm
    · exact pair hy hpp
  have hne : x ≠ t-x := by
    obtain ⟨q,hq⟩ := hx
    obtain ⟨p,hp⟩ := heven
    omega
  rcases lt_or_gt_of_ne hne with h|h
  · refine left ⟨x,t-x,y,?_,h,hx,heven,⟨C,?_⟩,hy,h48,?_,?_⟩
    · obtain ⟨q,hq⟩ := hx
      omega
    · dsimp [t]; ring
    · convert bound using 1 <;> ring
    · convert hpat using 1
      ring_nf
  · refine right ⟨t-x,x,y,htx,h,heven,hx,⟨C,?_⟩,hy,h48,?_,?_⟩
    · dsimp [t]; ring
    · convert bound using 1 <;> ring
    · intro d hd
      apply hpat
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
      rcases hd with h|h|h|h|h <;> omega

end OMA.R_arxiv_2107_03197_R1_H2_R1
