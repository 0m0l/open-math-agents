import OMAReductions.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1
import Mathlib

namespace LittleMimir.A066023.ShiftedCarry46

private def cyclo (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private def scaledQuadratic (n y : ℤ) : ℤ :=
  (n^2-n)*y^2-16*(n^4-n^3+n^2)*y+256*(-n^5+n^4)

private def target (n h : ℤ) : ℤ := 256*n*h*cyclo n

private def approximation (n b : ℤ) : ℤ :=
  16*n^3-8*b*n^2+2*(4-2*b-b^2)*n+(12-6*b-3*b^2-b^3)

private theorem cyclo_pos {n : ℤ} (hn : 28 ≤ n) : 0 < cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  ring_nf
  positivity

private theorem quadratic_monotone {n : ℤ} (hn : 28 ≤ n) :
    MonotoneOn (scaledQuadratic n) (Set.Ici (16*n^2)) := by
  intro x hx y hy hxy
  have hx' : 16*n^2 ≤ x := hx
  have hy' : 16*n^2 ≤ y := hy
  have hnn : 0 ≤ n := by omega
  have hA : 0 ≤ n^2-n := by nlinarith only [mul_nonneg hnn (show 0 ≤ n-1 by omega)]
  have hB : 0 ≤ n^4-n^3-n^2 := by
    have hL : 0 ≤ n^2-n-1 := by nlinarith only [mul_nonneg hnn (show 0 ≤ n-2 by omega),hn]
    nlinarith only [mul_nonneg hL (sq_nonneg n)]
  have hP := mul_le_mul_of_nonneg_left (show 32*n^2 ≤ x+y by linarith only [hx',hy']) hA
  have hC : 0 ≤ (n^2-n)*(x+y)-16*(n^4-n^3+n^2) := by nlinarith only [hP,hB]
  have hD := mul_nonneg (sub_nonneg.mpr hxy) hC
  unfold scaledQuadratic
  nlinarith only [hD]

private theorem no_root_between {n y L h : ℤ} (hn : 28 ≤ n) (hy : 16*n^2 ≤ y)
    (hL : 16*n^2 ≤ L) (hLo : scaledQuadratic n L < target n h)
    (hHi : target n h < scaledQuadratic n (L+1)) : scaledQuadratic n y ≠ target n h := by
  intro hEq
  have hMon := quadratic_monotone hn
  by_cases h : y ≤ L
  · exact (not_lt_of_ge (hEq ▸ hMon hy hL h)) hLo
  · have hOrd : L+1 ≤ y := by omega
    have hStart : 16*n^2 ≤ L+1 := by linarith only [hL]
    exact (not_lt_of_ge (hEq ▸ hMon hStart hy hOrd)) hHi

private theorem first_deficit_bracket {n : ℤ} (hn : 28 ≤ n) :
    16*n^2 ≤ approximation n 1 ∧
    scaledQuadratic n (approximation n 1) < target n (n-2) ∧
    target n (n-2) < scaledQuadratic n (approximation n 1+1) := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold approximation scaledQuadratic target cyclo
  refine ⟨?_,?_,?_⟩
  · rw [←sub_nonneg]; ring_nf; positivity
  · rw [←sub_pos]; ring_nf; positivity
  · rw [←sub_pos]; ring_nf; positivity

private theorem second_deficit_bracket {n : ℤ} (hn : 28 ≤ n) :
    16*n^2 ≤ approximation n 2-1 ∧
    scaledQuadratic n (approximation n 2-1) < target n (n-3) ∧
    target n (n-3) < scaledQuadratic n (approximation n 2-1+1) := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold approximation scaledQuadratic target cyclo
  refine ⟨?_,?_,?_⟩
  · rw [←sub_nonneg]; ring_nf; positivity
  · rw [←sub_pos]; ring_nf; positivity
  · rw [←sub_pos]; ring_nf; positivity

private theorem further_deficit_brackets {n b : ℤ} (hn : 60000 ≤ n) (hb : 2 ≤ b) (hbMax : b ≤ 16) :
    16*n^2 ≤ approximation n b-1 ∧
    scaledQuadratic n (approximation n b-1) < target n (n-b-1) ∧
    target n (n-b-1) < scaledQuadratic n (approximation n b-1+1) := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ n=60000+z := ⟨n-60000,by omega,by ring⟩
  interval_cases b <;> unfold approximation scaledQuadratic target cyclo <;> refine ⟨?_,?_,?_⟩
  all_goals first | rw [←sub_nonneg] | rw [←sub_pos]
  all_goals ring_nf; positivity

private theorem first_cube_cutoff {n : ℤ} (hn : 28 ≤ n) :
    16*n^2 ≤ 16*n^3-24*n^2 ∧ target n (n-4) < scaledQuadratic n (16*n^3-24*n^2) := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold scaledQuadratic target cyclo
  constructor
  · rw [←sub_nonneg]; ring_nf; positivity
  · rw [←sub_pos]; ring_nf; positivity

private theorem further_cube_cutoff {n : ℤ} (hn : 60000 ≤ n) :
    16*n^2 ≤ 16*n^3-136*n^2 ∧ target n (n-18) < scaledQuadratic n (16*n^3-136*n^2) := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ n=60000+z := ⟨n-60000,by omega,by ring⟩
  unfold scaledQuadratic target cyclo
  constructor
  · rw [←sub_nonneg]; ring_nf; positivity
  · rw [←sub_pos]; ring_nf; positivity

/-- The {4,6} carry excludes two more digits at every base and sixteen
at all bases from 60000, giving a quadratic separation from the cube. -/
theorem cube_gap {n m C h : ℤ} (hn : 28 ≤ n) (hm : n^2 < m) (hh : h < n-1)
    (hScale : (n^4+m)*(n*m-1)=cyclo n*C) (hCarry : (n-1)*C-m=n*h) :
    h ≤ n-4 ∧ 3*n^2 < 2*(n^3-m) ∧
      (60000 ≤ n → h ≤ n-18 ∧ 17*n^2 < 2*(n^3-m)) := by
  have hEq : scaledQuadratic n (16*m)=target n h := by
    unfold scaledQuadratic target cyclo at *
    linear_combination 256*(n-1)*hScale+256*(n^6-n^5+n^4-n^3+n^2-n+1)*hCarry
  have hBase : 16*n^2 ≤ 16*m := by linarith only [hm]
  have hStep1 : h≠n-2 := by
    intro he
    rw [he] at hEq
    obtain ⟨hL,hLo,hHi⟩ := first_deficit_bracket hn
    exact (no_root_between hn hBase hL hLo hHi) hEq
  have hStep2 : h≠n-3 := by
    intro he
    rw [he] at hEq
    obtain ⟨hL,hLo,hHi⟩ := second_deficit_bracket hn
    exact (no_root_between hn hBase hL hLo hHi) hEq
  have hMon := quadratic_monotone hn
  have hFac : 0 ≤ 256*n*cyclo n := by
    have hn0 : 0 ≤ n := by omega
    have hf := cyclo_pos hn
    positivity
  have cutoff {H L k : ℤ} (hH : h ≤ H) (hL : 16*n^2 ≤ L) (hUpper : target n H < scaledQuadratic n L)
      (hLine : L=16*n^3-8*k*n^2) : k*n^2 < 2*(n^3-m) := by
    by_contra! hbad
    have hmOrder : L ≤ 16*m := by linarith only [hLine,hbad]
    have h1 := hMon hL hBase hmOrder
    have h2 := mul_le_mul_of_nonneg_right hH hFac
    unfold target at hEq hUpper
    nlinarith only [h1,h2,hUpper,hEq]
  have hShort : h ≤ n-4 := by omega
  obtain ⟨hL,hBound⟩ := first_cube_cutoff hn
  refine ⟨hShort,cutoff hShort hL hBound (k := 3) (by ring),?_⟩
  intro hLarge
  have hSmall : h ≤ n-18 := by
    by_contra! hbad
    let b := n-h-1
    have hB : 2 ≤ b := by dsimp [b]; omega
    have hBmax : b ≤ 16 := by dsimp [b]; omega
    obtain ⟨hL',hLo,hHi⟩ := further_deficit_brackets hLarge hB hBmax
    have he : h=n-b-1 := by dsimp [b]; ring
    rw [he] at hEq
    exact (no_root_between hn hBase hL' hLo hHi) hEq
  obtain ⟨hL',hBound'⟩ := further_cube_cutoff hLarge
  exact ⟨hSmall,cutoff hSmall hL' hBound' (k := 17) (by ring)⟩

set_option maxHeartbeats 1200000 in
private theorem quartic_deficit_bracket {n b : ℤ} (hb : 2 ≤ b) (hn : 2*b^4 ≤ n) :
    16*n^2 ≤ approximation n b-1 ∧
    scaledQuadratic n (approximation n b-1) < target n (n-b-1) ∧
    target n (n-b-1) < scaledQuadratic n (approximation n b-1+1) := by
  obtain ⟨s,hs,rfl⟩ : ∃ s : ℤ, 0 ≤ s ∧ b=2+s := ⟨b-2,by omega,by ring⟩
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ n=2*(2+s)^4+z :=
    ⟨n-2*(2+s)^4,by linarith only [hn],by ring⟩
  unfold approximation scaledQuadratic target cyclo
  refine ⟨?_,?_,?_⟩
  · rw [←sub_nonneg]; ring_nf; positivity
  · rw [←sub_pos]; ring_nf; positivity
  · rw [←sub_pos]; ring_nf; positivity

/-- Below the top carry, an entire fourth-root-sized interval is impossible. -/
theorem quartic_deficit {n m C h : ℤ} (hn : 28 ≤ n) (hm : n^2 < m) (hh : h < n-1)
    (hScale : (n^4+m)*(n*m-1)=cyclo n*C) (hCarry : (n-1)*C-m=n*h) :
    n < 2*(n-1-h)^4 := by
  have hS := (cube_gap hn hm hh hScale hCarry).1
  by_contra! ht
  let b := n-1-h
  have hb : 2 ≤ b := by dsimp [b]; omega
  obtain ⟨hL,hLo,hHi⟩ := quartic_deficit_bracket (n := n) (b := b) hb ht
  have he : n-b-1=h := by dsimp [b]; ring
  rw [he] at hLo hHi
  have hEq : scaledQuadratic n (16*m)=target n h := by
    unfold scaledQuadratic target cyclo at *
    linear_combination 256*(n-1)*hScale+256*(n^6-n^5+n^4-n^3+n^2-n+1)*hCarry
  have hBase : 16*n^2 ≤ 16*m := by linarith only [hm]
  exact (no_root_between hn hBase hL hLo hHi) hEq

/-- The positive carry determines a small, nonzero shifted-denominator residue. -/
theorem shifted_index {n m g u v c h : ℤ} (hg : 0 < g) (hN : n+1=g*u) (hM : m+1=g*v)
    (hhLo : 0 < h) (hhHi : h < n-1) (hCarry : (n-1)*(g^2*c)-m=n*h)
    (hMod : n ∣ h+m^2) :
    ∃ t : ℤ, 0 < t ∧ t < u ∧ h+1=g*t ∧
      v=u+(n-1)*g*c-n*t ∧ n ∣ g^3*c^2-(u-t) := by
  let t := u*h+v-(n-1)*g*c
  have ht : h+1=g*t := by
    dsimp [t]
    linear_combination hCarry+h*hN+hM
  have ht0 : 0 < t := (mul_pos_iff_of_pos_left hg).mp (by linarith only [ht,hhLo])
  have htU : t < u := lt_of_mul_lt_mul_left (by linarith only [ht,hhHi,hN]) hg.le
  have hv : v=u+(n-1)*g*c-n*t := by
    have hT : t=u*h+v-(n-1)*g*c := rfl
    linear_combination -hT-u*ht+t*hN
  have hSum : n ∣ m+g^2*c := ⟨g^2*c-h,by linear_combination -hCarry⟩
  obtain ⟨K,hK⟩ := hSum
  have hSquare : n ∣ m^2-(g^2*c)^2 := ⟨K*(m-g^2*c),by linear_combination (m-g^2*c)*hK⟩
  have hNew := dvd_sub hMod hSquare
  obtain ⟨J,hJ⟩ := hNew
  have hRes : n ∣ g*(g^3*c^2-(u-t)) := ⟨J-1,by linear_combination hJ-ht+hN⟩
  have hCop : IsCoprime n g := ⟨-1,u,by linear_combination -hN⟩
  exact ⟨t,ht0,htU,ht,hv,hCop.dvd_of_dvd_mul_left hRes⟩

end LittleMimir.A066023.ShiftedCarry46

namespace LittleMimir.A066023.WeightedGap46

private def cyclo (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private def quadratic (n m : ℤ) : ℤ :=
  (n^2-n)*m^2-(n^4-n^3+n^2)*m-n^5+n^4

/-- The near-cube deficit is controlled uniformly by the signed cofactor carry. -/
theorem weighted_cube_gap {n m C h : ℤ} (hn : 28 ≤ n) (hm : m < n^3) (hh : h < n-1)
    (hScale : (n^4+m)*(n*m-1)=cyclo n*C) (hCarry : (n-1)*C-m=n*h) :
    (n-1-h)*n^2-n-2 < 2*(n^3-m) := by
  let B := n-1-h
  let H := n^3-m
  let K := n^6+n^4-2*n^3+2*n^2-n
  have hB : 0 < B := by dsimp [B]; omega
  have hH : 0 < H := by dsimp [H]; omega
  have hn0 : 0 < n := by omega
  have hn1 : 0 < n-1 := by omega
  have hN : 0 < n^4*(n-1) := by positivity
  have hPhi : n^5*(n-1) < cyclo n := by
    obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
    unfold cyclo
    rw [←sub_pos]
    ring_nf
    positivity
  have hAtM : quadratic n m=n*h*cyclo n := by
    unfold quadratic cyclo at *
    linear_combination (n-1)*hScale+(n^6-n^5+n^4-n^3+n^2-n+1)*hCarry
  have hDiff : quadratic n (n^3)-quadratic n m=n*B*cyclo n-K := by
    rw [hAtM]
    unfold B K quadratic cyclo
    ring
  have hK : K < n^4*(n-1)*(n+2) := by
    obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
    dsimp [K]
    rw [←sub_pos]
    ring_nf
    positivity
  have hDLo : n^4*(n-1)*(B*n^2-n-2) < quadratic n (n^3)-quadratic n m := by
    nlinarith only [hDiff,hK,mul_lt_mul_of_pos_left hPhi (show 0 < n*B by positivity)]
  have hId : 2*n^4*(n-1)*H-(quadratic n (n^3)-quadratic n m) =
      (n^2-n)*H^2+(n^4-n^3+n^2)*H := by
    unfold H quadratic
    ring
  have hA : 0 ≤ n^2-n := by nlinarith only [mul_nonneg hn0.le hn1.le]
  have hD : 0 < n^4-n^3+n^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ n^3 by positivity) hn1.le, show 0 < n^2 by positivity]
  have hDHi : quadratic n (n^3)-quadratic n m < 2*n^4*(n-1)*H := by
    rw [←sub_pos,hId]
    positivity
  change B*n^2-n-2 < 2*H
  apply lt_of_mul_lt_mul_left _ hN.le
  nlinarith only [hDLo,hDHi]

/-- Numbering the carry in the shifted base puts its cube distance at least
at the scale of the shared shift times the square. -/
theorem weighted_gap_by_shift {n m g u c h t : ℤ} (hn : 28 ≤ n) (hm : m < n^3)
    (hTop : h < n-1) (hN : n+1=g*u) (ht : h+1=g*t)
    (hScale : (n^4+m)*(n*m-1)=cyclo n*(g^2*c))
    (hCarry : (n-1)*(g^2*c)-m=n*h) :
    (g*(u-t)-1)*n^2-n-2 < 2*(n^3-m) := by
  have hRewrite : g*(u-t)-1=n-1-h := by linear_combination -hN+ht
  rw [hRewrite]
  exact weighted_cube_gap hn hm hTop hScale hCarry

end LittleMimir.A066023.WeightedGap46

namespace LittleMimir.A066023.NearCube46

private def cyclo (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

/-- In the exact {4,6} pair, the cubic deficit is bounded below at scale
`n^(9/4)` by the quartic carry interval and its uniform height inequality. -/
theorem cubic_deficit_ninth_power {n m C h : ℤ} (hn : 28 ≤ n) (hm : n^2 < m)
    (hCube : m < n^3) (hh : h < n-1)
    (hScale : (n^4+m)*(n*m-1)=cyclo n*C) (hCarry : (n-1)*C-m=n*h) :
    n^9 < 2*(2*(n^3-m)+n+2)^4 ∧ n^9 < 162*(n^3-m)^4 := by
  let H := n^3-m
  let B := n-1-h
  have hnPos : 0 < n := by omega
  have hH : 0 < H := by dsimp [H]; omega
  have hB : 0 < B := by dsimp [B]; omega
  have hQuartic : n < 2*B^4 := ShiftedCarry46.quartic_deficit hn hm hh hScale hCarry
  have hWeighted : B*n^2-n-2 < 2*H := WeightedGap46.weighted_cube_gap hn hCube hh hScale hCarry
  have hLow : 3*n^2 < 2*H := (ShiftedCarry46.cube_gap hn hm hh hScale hCarry).2.1
  have h1 := mul_lt_mul_of_pos_right hQuartic (show 0 < n^8 by positivity)
  have h2 : n^9 < 2*(B*n^2)^4 := by nlinarith only [h1]
  have h3 : B*n^2 < 2*H+n+2 := by linarith only [hWeighted]
  have h4 := pow_lt_pow_left₀ h3 (show 0 ≤ B*n^2 by positivity) (by decide : 4≠0)
  have h5 : n^9 < 2*(2*H+n+2)^4 := by nlinarith only [h2,h4]
  have h6 : n+2 < H := by
    nlinarith only [hLow,mul_nonneg hnPos.le (show 0 ≤ n-2 by omega),hn]
  have h7 : 2*H+n+2 < 3*H := by linarith only [h6]
  have h8 := pow_lt_pow_left₀ h7 (show 0 ≤ 2*H+n+2 by positivity) (by decide : 4≠0)
  exact ⟨h5,by nlinarith only [h5,h8]⟩

end LittleMimir.A066023.NearCube46

namespace LittleMimir.A066023.Residues46

private def cyclo (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private theorem cyclo_modEq {n m u : ℤ} (h : n ≡ m [ZMOD u]) :
    cyclo n ≡ cyclo m [ZMOD u] := by
  unfold cyclo
  exact ((((((h.pow 6).sub (h.pow 5)).add (h.pow 4)).sub (h.pow 3)).add (h.pow 2)).sub h).add
    Int.ModEq.rfl

/-- The shifted carry preserves the actual cyclotomic root condition modulo
all powers dividing the reduced denominator, as well as the quadratic moment. -/
theorem shifted_denominator_residues {n m g u v c t : ℤ}
    (hN : n+1=g*u) (hM : m+1=g*v) (hv : v=u+(n-1)*g*c-n*t)
    (hUV : IsCoprime u v) (hF : u ∣ cyclo m)
    (hProd : ((n^3-n^2+n-1)*u+v)*(n*v-u)=cyclo n*c) :
    let w := t-2*g*c
    IsCoprime u w ∧ u ∣ cyclo (g*w-1) ∧ u ∣ w^2+7*c := by
  let w := t-2*g*c
  have hvw : v=w+u*(1+g^2*c-g*t) := by
    dsimp [w]
    linear_combination hv+(g*c-t)*hN
  have hVeq : w ≡ v [ZMOD u] := Int.modEq_iff_dvd.mpr ⟨1+g^2*c-g*t,by linear_combination hvw⟩
  have hWcop : IsCoprime u w := by
    obtain ⟨a,b,hab⟩ := hUV
    exact ⟨a+b*(1+g^2*c-g*t), b, by linear_combination hab-b*hvw⟩
  have hMeq : g*w-1 ≡ m [ZMOD u] := by
    have hL := hVeq.mul_left g
    have ht : g*v-1=m := by linarith only [hM]
    simpa only [ht] using hL.sub (Int.ModEq.rfl (a := (1:ℤ)))
  have hFnew : u ∣ cyclo (g*w-1) := (cyclo_modEq hMeq).dvd_iff.mpr hF
  have hWA : v ≡ (n^3-n^2+n-1)*u+v [ZMOD u] :=
    Int.modEq_iff_dvd.mpr ⟨n^3-n^2+n-1,by ring⟩
  have hWB : -v ≡ n*v-u [ZMOD u] :=
    Int.modEq_iff_dvd.mpr ⟨g*v-1,by linear_combination v*hN⟩
  have hPhi : (7:ℤ) ≡ cyclo n [ZMOD u] := by
    have hNmod : (-1:ℤ) ≡ n [ZMOD u] := Int.modEq_iff_dvd.mpr ⟨g,by linarith only [hN]⟩
    simpa [cyclo] using cyclo_modEq hNmod
  have hMoment := hWA.mul hWB
  rw [hProd] at hMoment
  have hVM : -v^2 ≡ 7*c [ZMOD u] := by
    convert hMoment.trans (hPhi.symm.mul_right c) using 1
    ring
  have hWM : -w^2 ≡ 7*c [ZMOD u] := (hVeq.pow 2).neg.trans hVM
  have hDvd := Int.modEq_iff_dvd.mp hWM
  exact ⟨hWcop,hFnew,by rwa [show 7*c-(-w^2)=w^2+7*c by ring] at hDvd⟩

end LittleMimir.A066023.Residues46

open scoped BigOperators

namespace OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1_H2_R1

private def cyclo (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private def witness (n u v : ℤ) (i : Fin 7) : ℤ :=
  ![v,v-u,v+(n-1)*u,(n^2-n+1)*u-v,(n^3-n^2+n-1)*u+v,n^2*v-(n-1)*u,n*v-u] i

private def scaled (n m : ℤ) (i : Fin 7) : ℤ :=
  ![m+1,m-n,m+n^2,n^3-m,n^4+m,n^2*m+1,n*m-1] i

private def orientation (i : Fin 7) : ℤ := if i.val=3 ∨ i.val=6 then -1 else 1

private def supportNorm (k : ℕ) (j : ℤ) : ℤ :=
  match k with
  | 1 => 16807*j^6-16807*j^5+7203*j^4-1715*j^3+245*j^2-21*j+1
  | 2 => 2401*j^6-2401*j^5+1029*j^4-245*j^3+49*j^2+7*j+1
  | 3 => 343*j^6-343*j^5+147*j^4+49*j^3+119*j^2+21*j+1
  | 4 => 49*j^6-49*j^5+49*j^4+231*j^3+161*j^2+7*j+1
  | 5 => 7*j^6-7*j^5+63*j^4+245*j^3+175*j^2-21*j+1
  | 6 => j^6-j^5+57*j^4+139*j^3+253*j^2-29*j+1
  | 7 => j^6+245*j^4+2499*j^2+7
  | _ => 1

private def support (q : Fin 7 → ℤ) : Finset (Fin 7) :=
  Finset.univ.filter fun i => q i ≠ 1

private def chart (n m g u v c : ℤ) (q : Fin 7 → ℤ) : Prop :=
  28≤n ∧ 0<g ∧ n+1=g*u ∧ m+1=g*v ∧
  29≤u ∧ u<v ∧ v<(n^2-n+1)*u ∧
  (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ cyclo n → (p:ℤ)^e < 2*n^4) ∧
  IsCoprime u v ∧ IsCoprime u (g*cyclo n) ∧ IsCoprime (7:ℤ) (g*cyclo n) ∧
  (∀ p : ℕ, p.Prime → (p:ℤ) ∣ u → p%14=1) ∧
  u∣cyclo m ∧ cyclo n∣v*cyclo m ∧
  (∀ i, 0<q i) ∧ (∀ i, q i∣witness n u v i) ∧ (∏ i, q i)=cyclo n ∧
  (∀ i k, i≠k → IsCoprime (q i) (witness n u v k)) ∧
  0<c ∧ (∏ i ∈ support q, witness n u v i)=cyclo n*c ∧ IsCoprime u c ∧
  ((g*v)^(support q).card ≡ 7*(∏ i ∈ support q, orientation i)*g^(support q).card*c [ZMOD u]) ∧
  u∣supportNorm (support q).card ((∏ i ∈ support q, orientation i)*g^(support q).card*c)

private def pairData (n m g u v c : ℤ) (q : Fin 7 → ℤ) (i j : Fin 7) : Prop :=
  chart n m g u v c q ∧ support q={i,j} ∧ i.val < j.val ∧ 4 ≤ j.val ∧
  n^2 < m ∧ m < n^3 ∧ 1 < q i ∧ 1 < q j ∧ q i*q j=cyclo n ∧ IsCoprime (q i) (q j) ∧
  (Int.gcd (cyclo n) (witness n u v i) : ℤ)=q i ∧
  (Int.gcd (cyclo n) (witness n u v j) : ℤ)=q j ∧
  scaled n m i*scaled n m j=cyclo n*(g^2*c) ∧
  (∃ a b : ℤ, 0 < a ∧ 0 < b ∧ witness n u v i=q i*a ∧ witness n u v j=q j*b ∧
    c=a*b ∧ IsCoprime (q i) b ∧ IsCoprime (q j) a)

private theorem phi_lo {n : ℤ} (hn : 28 ≤ n) : n^6-n^5 < cyclo n := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  rw [←sub_pos]
  ring_nf
  positivity

private theorem phi_pos {n : ℤ} (hn : 28 ≤ n) : 0 < cyclo n := by
  nlinarith only [phi_lo hn,mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ n^5 by positivity)]

private theorem mixed_square_residue {n m C X : ℤ} (j : Fin 7) (hj : j=4 ∨ j=6)
    (hEq : X*scaled n m j=cyclo n*C) :
    n^2 ∣ X*(if j=4 then m else n*m-1)-(1-n)*C := by
  rcases hj with rfl|rfl
  · change X*(n^4+m)=cyclo n*C at hEq
    change n^2 ∣ X*m-(1-n)*C
    refine ⟨(n^4-n^3+n^2-n+1)*C-X*n^2,?_⟩
    unfold cyclo at hEq
    linear_combination hEq
  · change X*(n*m-1)=cyclo n*C at hEq
    have hNe : (6:Fin 7)≠4 := by decide
    simp only [if_neg hNe]
    refine ⟨(n^4-n^3+n^2-n+1)*C,?_⟩
    unfold cyclo at hEq
    linear_combination hEq

private theorem initial_six_height {n m C X : ℤ} (hn : 28 ≤ n) (hm : n^2 < m)
    (hC : 0 < C) (hX : X ≤ m+n^2) (hEq : X*(n*m-1)=cyclo n*C) :
    (n-1)*n^4 < 2*m^2 := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := (by positivity : 0 < n^2).trans hm
  have hm1 : 1 ≤ m := by omega
  have hR : 0 < n*m-1 := by
    nlinarith only [mul_le_mul_of_nonneg_left hm1 hn0.le,hn]
  have hP1 := mul_lt_mul_of_pos_right (show X < 2*m by linarith only [hX,hm]) hR
  have hP2 := mul_lt_mul_of_pos_left (show n*m-1 < n*m by omega) (show 0 < 2*m by positivity)
  have hLower := mul_le_mul_of_nonneg_right (show 1 ≤ C by omega) (phi_pos hn).le
  apply lt_of_mul_lt_mul_left _ hn0.le
  nlinarith only [hEq,hP1,hP2,hLower,phi_lo hn]

private theorem three_six_shift_bound {n m g u c : ℤ} (hn : 28 ≤ n) (_hm : 0 < m)
    (hCube : m < n^3) (hg : 0 < g) (hN : n+1=g*u)
    (hEq : (n^3-m)*(n*m-1)=cyclo n*(g^2*c)) :
    4*g*c ≤ u ∧ n ∣ m-g^2*c := by
  have hS := mul_lt_mul_of_pos_left (show n*m-1 < n*m by omega) (show 0 < n^3-m by omega)
  have hR : 4*(n^3-m)*(n*m) ≤ n^7 := by
    have hD := mul_nonneg (show 0 ≤ n by omega) (sq_nonneg (n^3-2*m))
    nlinarith only [hD]
  have hF : n^7 < (n+2)*cyclo n := by
    obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
    unfold cyclo
    rw [←sub_pos]
    ring_nf
    positivity
  have hTop : 4*(g^2*c) < n+2 := by
    apply lt_of_mul_lt_mul_right _ (phi_pos hn).le
    nlinarith only [hEq,hS,hR,hF]
  have hT : 4*(g^2*c) ≤ n+1 := by omega
  have hFinal : 4*g*c ≤ u := by
    apply le_of_mul_le_mul_left _ hg
    nlinarith only [hT,hN]
  refine ⟨hFinal,⟨(n^5-n^4+n^3-n^2+n-1)*(g^2*c)-n^3*m+n^2+m^2,?_⟩⟩
  unfold cyclo at hEq
  linear_combination hEq

private theorem three_four_shift_bound {n m g u c : ℤ} (hn : 28 ≤ n) (hm : n^2 < m)
    (hg : 0 < g) (hN : n+1=g*u) (hEq : (n^4+m)*(n^3-m)=cyclo n*(g^2*c)) :
    g*c < u := by
  have hP : 0 ≤ n^4-n^3+(m+n^2) := by
    have hN0 : 0 ≤ n := by omega
    have hd := mul_nonneg (show 0 ≤ n^3 by positivity) (show 0 ≤ n-1 by omega)
    nlinarith only [hm,hd,sq_nonneg n]
  have hPM : (n^4+m)*(n^3-m) ≤ (n^4+n^2)*(n^3-n^2) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm.le) hP]
  have hF : (n^4+n^2)*(n^3-n^2) < n*cyclo n := by
    obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0 ≤ z ∧ n=28+z := ⟨n-28,by omega,by ring⟩
    unfold cyclo
    rw [←sub_pos]
    ring_nf
    positivity
  have hTop : g^2*c < n := by
    apply lt_of_mul_lt_mul_right _ (phi_pos hn).le
    nlinarith only [hEq,hPM,hF]
  apply lt_of_mul_lt_mul_left _ hg.le
  nlinarith only [hTop,hN]

private def carryData (n m g c h : ℤ) : Prop :=
  0 < h ∧ h < n-1 ∧ (n-1)*(g^2*c)-m=n*h ∧ n ∣ h+m^2 ∧
  cyclo n < n*m^2 ∧ (n-1)*n^4 < m^2 ∧
  h ≤ n-4 ∧ 3*n^2 < 2*(n^3-m) ∧
  (60000 ≤ n → h ≤ n-18 ∧ 17*n^2 < 2*(n^3-m)) ∧
  n < 2*(n-1-h)^4 ∧ (n-1-h)*n^2-n-2 < 2*(n^3-m) ∧
  n^9 < 2*(2*(n^3-m)+n+2)^4 ∧ n^9 < 162*(n^3-m)^4

private def shiftedData (n g u v c h t : ℤ) : Prop :=
  0 < t ∧ t < u ∧ h+1=g*t ∧ v=u+(n-1)*g*c-n*t ∧ n ∣ g^3*c^2-(u-t) ∧
  IsCoprime u (t-2*g*c) ∧ u ∣ cyclo (g*(t-2*g*c)-1) ∧ u ∣ (t-2*g*c)^2+7*c

/-- No mixed low/high pair omitting label 5, with its exact quadratic residue
and additional height or denominator restriction for label 6. -/
def H1 : Prop :=
  ∀ (n m g u v c : ℤ) (q : Fin 7 → ℤ) (i j : Fin 7), pairData n m g u v c q i j →
    i.val < 4 → j.val≠5 → (n-1)*c < u^2 → g ≤ u →
    n^2 ∣ scaled n m i*(if j=4 then m else n*m-1)-(1-n)*(g^2*c) →
    (j=6 → ((i.val < 3 ∧ (n-1)*n^4 < 2*m^2) ∨ (i=3 ∧ 4*g*c ≤ u ∧ n ∣ m-g^2*c))) →
    (i=3 → g*c < u) → False

/-- No pair at labels 4 and 6 after imposing the cube gap, shifted carry,
and actual cyclotomic root condition modulo the reduced denominator. -/
def H2 : Prop :=
  ∀ (n m g u v c h t : ℤ) (q : Fin 7 → ℤ), pairData n m g u v c q 4 6 →
    c < u^2 → carryData n m g c h → shiftedData n g u v c h t → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1.H2
  intro n m g u v c q i j hp _hi5 hj5 hAlt
  change pairData n m g u v c q i j at hp
  change ((i.val < 4 ∧ (n-1)*c < u^2 ∧ g ≤ u) ∨
    (i=4 ∧ j=6 ∧ c < u^2 ∧
      ∃ h : ℤ, 0 < h ∧ h < n-1 ∧ (n-1)*(g^2*c)-m=n*h ∧ n ∣ h+m^2 ∧
        cyclo n < n*m^2 ∧ (n-1)*n^4 < m^2)) at hAlt
  have hPair := hp
  rcases hPair with ⟨hChart,hSupport,_,hjHigh,hm,hCube,_,_,_,_,_,_,hScale,_⟩
  rcases hChart with ⟨hn,hg,hN,hM,_,_,_,_,hUV,_,_,_,huF,_,_,_,_,_,hc,hWProd,_,_,_⟩
  have hm0 : 0 < m := (by positivity : 0 < n^2).trans hm
  have hC : 0 < g^2*c := by positivity
  rcases hAlt with ⟨hi,hCb,hGu⟩|⟨rfl,rfl,hCsmall,h,hhPos,hhTop,hhEq,hhMod,hPhi,hBelow⟩
  · have hj : j=4 ∨ j=6 := by
      have hLt : j.val < 7 := j.isLt
      rcases (show j.val=4 ∨ j.val=6 by omega) with hj4|hj6
      · exact Or.inl (Fin.ext hj4)
      · exact Or.inr (Fin.ext hj6)
    have hResidue := mixed_square_residue j hj hScale
    apply h1 n m g u v c q i j hp hi hj5 hCb hGu hResidue
    · intro hj6
      rw [hj6] at hScale
      change scaled n m i*(n*m-1)=cyclo n*(g^2*c) at hScale
      by_cases hi3 : i.val < 3
      · have hB : scaled n m i ≤ m+n^2 := by
          have hn2 : 1 ≤ n^2 := one_le_pow₀ (by omega)
          fin_cases i <;> norm_num at hi3
          · change m+1 ≤ m+n^2
            exact add_le_add (le_refl m) hn2
          · change m-n ≤ m+n^2
            exact (sub_le_self m (by omega : 0 ≤ n)).trans (le_add_of_nonneg_right (sq_nonneg n))
          · exact le_rfl
        exact Or.inl ⟨hi3,initial_six_height hn hm hC hB hScale⟩
      · have hiEq : i=3 := Fin.ext (by omega)
        rw [hiEq] at hScale
        change (n^3-m)*(n*m-1)=cyclo n*(g^2*c) at hScale
        exact Or.inr ⟨hiEq,three_six_shift_bound hn hm0 hCube hg hN hScale⟩
    · intro hi3
      subst i
      rcases hj with rfl|rfl
      · have hSwap : (n^4+m)*(n^3-m)=cyclo n*(g^2*c) := by
          change (n^3-m)*(n^4+m)=cyclo n*(g^2*c) at hScale
          rwa [mul_comm]
        exact three_four_shift_bound hn hm hg hN hSwap
      · change (n^3-m)*(n*m-1)=cyclo n*(g^2*c) at hScale
        have h4 := (three_six_shift_bound hn hm0 hCube hg hN hScale).1
        nlinarith only [h4,mul_pos hg hc]
  · change (n^4+m)*(n*m-1)=cyclo n*(g^2*c) at hScale
    have hW : ((n^3-n^2+n-1)*u+v)*(n*v-u)=cyclo n*c := by
      rw [hSupport,Finset.prod_insert (by decide),Finset.prod_singleton] at hWProd
      exact hWProd
    obtain ⟨t,htPos,htTop,htEq,hv,htMod⟩ :=
      LittleMimir.A066023.ShiftedCarry46.shifted_index hg hN hM hhPos hhTop hhEq hhMod
    have hShift := LittleMimir.A066023.Residues46.shifted_denominator_residues hN hM hv hUV huF hW
    have hShort := LittleMimir.A066023.ShiftedCarry46.cube_gap hn hm hhTop hScale hhEq
    have hQuartic := LittleMimir.A066023.ShiftedCarry46.quartic_deficit hn hm hhTop hScale hhEq
    have hWeighted := LittleMimir.A066023.WeightedGap46.weighted_cube_gap hn hCube hhTop hScale hhEq
    have hPower := LittleMimir.A066023.NearCube46.cubic_deficit_ninth_power hn hm hCube hhTop hScale hhEq
    exact h2 n m g u v c h t q hp hCsmall
      ⟨hhPos,hhTop,hhEq,hhMod,hPhi,hBelow,hShort.1,hShort.2.1,hShort.2.2,hQuartic,hWeighted,hPower⟩
      ⟨htPos,htTop,htEq,hv,htMod,hShift⟩

end OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1_H2_R1
