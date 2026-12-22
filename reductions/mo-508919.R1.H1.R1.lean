import OMAReductions.R_mo_508919_R1

-- Reduction mo-508919.R1.H1.R1 of step mo-508919.R1.H1
-- Credit: @minimumnz

namespace OMA.R_mo_508919_R1_H1_R1

-- For x = 3t+w the two necessary squares become
-- y² = 3t²+wt+2 and z² = (3w+1)t+w²-6.
-- Reduce the norm equation (6t+w)²-12y² = w²-24 by the unit
-- 7+2√12. The reduced starting pairs form a finite set for each w.
-- The last coordinate recovery uses the parent reduction's argument.
open OMA.R_mo_508919_R1


lemma descend {w t y : ℤ} (hw : 7 ≤ w)
    (ht : 0 < t) (he : y^2 = 3*t^2+w*t+2)
    (hy : -4*y ≤ w+6*t) :
    ∃ (b c : ℤ) (i : ℕ), 0 < b ∧ 6*b < w ∧ c^2 = 3*b^2+w*b+2 ∧
      (fun p : ℤ × ℤ => (w+7*p.1+4*p.2,2*w+12*p.1+7*p.2))^[i] (b,c) = (t,y) := by
  by_cases h : 4*y ≤ w+6*t
  · refine ⟨t,y,0,ht,?_,he,rfl⟩
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy),
      mul_nonneg (show 0 ≤ 6*t-w by omega) (show 0 ≤ w+2*t by omega)]
  let a := w+7*t-4*y
  let z := -2*w-12*t+7*y
  have ha : a < t := by unfold a; omega
  have hz : z^2 = 3*a^2+w*a+2 := by
    dsimp [a,z]
    linear_combination he
  have hl : -4*z ≤ w+6*a := by unfold a z; omega
  have hm : 0 < w+6*a := by
    by_contra! hh
    unfold a at hh
    nlinarith [sq_nonneg (w+6*t),sq_nonneg (w-7),
      mul_self_le_mul_self (show 0 ≤ 7*w+42*t by omega) (show 7*w+42*t ≤ 24*y by omega)]
  have hap : 0 < a := by
    by_contra! hn
    rcases hn.eq_or_lt with h0|h0
    · rw [h0] at hz
      by_cases h1 : z ≥ 2
      · nlinarith
      by_cases h2 : z ≤ -2
      · nlinarith
      interval_cases z <;> norm_num at hz
    · nlinarith [mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) (show 0 ≤ 3*a+w by omega)]
  obtain ⟨b,c,i,hb,hb',hc,hi⟩ := descend hw hap hz hl
  refine ⟨b,c,i+1,hb,hb',hc,?_⟩
  rw [Function.iterate_succ_apply',hi]
  unfold a z
  apply Prod.ext <;> dsimp <;> ring
termination_by t.toNat
decreasing_by omega


lemma normSieve {w t y z : ℤ} (he : y^2 = 3*t^2+w*t+2)
    (hz : z^2 = (3*w+1)*t+w^2-6)
    (p : ℕ) (hp : p.Prime) (hd : (p:ℤ) ∣ w^2-24)
    (no : ¬ IsSquare (12 : ZMod p)) :
    (p:ℤ)^2 ∣ w^2-24 ∧ (∃ r : ℤ, (p:ℤ) ∣ 6*r^2+w-36) := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (6*t+w)^2-12*y^2=w^2-24 := by linear_combination -12*he
  have h : (p:ℤ) ∣ (6*t+w)^2-12*y^2 := hn.symm ▸ hd
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  push_cast at hv
  have hy : (y : ZMod p) = 0 := by
    by_contra hne
    apply no
    refine ⟨(6*t+w)/y,?_⟩
    rw [← sq,div_pow,eq_div_iff (pow_ne_zero 2 hne)]
    linear_combination -hv
  have ha : ((6*t+w:ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hy] at hv
    simpa using hv
  have dy := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
  have da := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  constructor
  · rw [← hn]
    exact dvd_sub (pow_dvd_pow_of_dvd da 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dy 2) 12)
  refine ⟨z,?_⟩
  rw [show 6*z^2+w-36 = (3*w+1)*(6*t+w)+3*(w^2-24) by linear_combination 6*hz]
  exact dvd_add (dvd_mul_of_dvd_right da _) (dvd_mul_of_dvd_right hd _)



lemma noResidue {q : ℕ} {w : ℤ} (hd : (q:ℤ) ∣ 3*w+1)
    (h : ∀ x : ZMod q, x^2+53 ≠ 0) (hs : ∃ z : ℤ, 3*w+1 ∣ z^2+53) : False := by
  obtain ⟨z,hz⟩ := hs
  have k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hd.trans hz)
  push_cast at k
  exact h _ k

set_option maxRecDepth 4096 in
lemma lower {w b c : ℤ} (hw : 7 ≤ w) (hw' : w%24 = 7) (hb : 0 < b)
    (ht : 6*b < w) (he : c^2 = 3*b^2+w*b+2)
    (hs : ∃ z : ℤ, 3*w+1 ∣ z^2+53)
    (hf : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ w^2-24 → ¬ IsSquare (12 : ZMod p) →
      (p:ℤ)^2 ∣ w^2-24 ∧ ∃ r : ℤ, (p:ℤ) ∣ 6*r^2+w-36) :
    175 ≤ w := by
  by_contra! h
  have hi : w=7 ∨ w=31 ∨ w=55 ∨ w=79 ∨ w=103 ∨ w=127 ∨ w=151 := by omega
  rcases hi with h|h|h|h|h|h|h <;> subst w
  · exact noResidue (q:=11) (by decide) (by decide +kernel) hs
  · exact noResidue (q:=47) (by decide) (by decide +kernel) hs
  · have hc : c.natAbs < 28 := by
      have h₁ : b ≤ 9 := by omega
      have h₂ : c^2 < 28^2 := by nlinarith
      rw [sq_lt_sq,abs_lt] at h₂
      norm_num at h₂
      omega
    have chk : ∀ x : Fin 10, ∀ y : Fin 28, (y.val:ℤ)^2 ≠
        3*(x.val:ℤ)^2+55*x.val+2 := by decide +kernel
    apply chk ⟨b.toNat, by omega⟩ ⟨c.natAbs,hc⟩
    simp only [Int.toNat_of_nonneg hb.le,Int.natCast_natAbs,sq_abs,he]
  · exact noResidue (q:=7) (by decide) (by decide +kernel) hs
  · exact noResidue (q:=5) (by decide) (by decide +kernel) hs
  · have h5 : ¬ IsSquare (12 : ZMod 5) := by
      rintro ⟨x,hx⟩
      exact (by decide : ∀ x : ZMod 5, (12:ZMod 5) ≠ x*x) x hx
    exact (by decide : ¬ (5:ℤ)^2 ∣ 127^2-24) (hf 5 (by decide) (by decide) h5).1
  · exact noResidue (q:=227) (by decide) (by decide +kernel) hs

def H1 : Prop :=
  ∀ w b c : ℤ, 175 ≤ w → w%24 = 7 → 0 < b → 6*b < w →
    c^2 = 3*b^2+w*b+2 →
    (∃ z : ℤ, 3*w+1 ∣ z^2+53) →
    (∀ p : ℕ, p.Prime → (p:ℤ) ∣ w^2-24 → ¬ IsSquare (12 : ZMod p) →
      (p:ℤ)^2 ∣ w^2-24 ∧ ∃ r : ℤ, (p:ℤ) ∣ 6*r^2+w-36) →
    b%24 = 17 → (3*b+w)%48 = 34 → ¬ IsSquare ((3*w+1)*b+w^2-6)

def H2 : Prop :=
  ∀ w b c : ℤ, 175 ≤ w → w%24 = 7 → 0 < b → 6*b < w →
    c^2 = 3*b^2+w*b+2 →
    (∃ z : ℤ, 3*w+1 ∣ z^2+53) →
    (∀ p : ℕ, p.Prime → (p:ℤ) ∣ w^2-24 → ¬ IsSquare (12 : ZMod p) →
      (p:ℤ)^2 ∣ w^2-24 ∧ ∃ r : ℤ, (p:ℤ) ∣ 6*r^2+w-36) →
    ∀ i : ℕ, 0 < i →
      let t := ((fun p : ℤ × ℤ => (w+7*p.1+4*p.2,2*w+12*p.1+7*p.2))^[i] (b,c)).1
      t%24 = 17 → (3*t+w)%48 = 34 → ¬ IsSquare ((3*w+1)*t+w^2-6)

theorem main : H1 → H2 → OMA.R_mo_508919_R1.H1 := by
  intro h₁ h₂ n t D d hd hdv hr hs
  let e := D/d
  have ht : t%24 = 17 := by unfold t; omega
  have ht' : 17 ≤ t := by unfold t; omega
  have hp : d*e = 9*t^2-4*t+24 := Int.mul_ediv_cancel' hdv
  have he : 0 < e := pos_of_mul_pos_right (hp.symm ▸ discriminant_pos t) hd.le
  obtain ⟨hxmod,hzmod⟩ := oneDivisorSuffices ht hp hr
  let x := (d+e+6*t)/4
  let z := (e-d)/4
  have hx : d+e+6*t = 4*x := by unfold x; omega
  have hz : e-d = 4*z := by unfold z; omega
  obtain ⟨a,ha⟩ := hs
  change (d+e+6*t)*t+8 = a*a at ha
  rw [hx] at ha
  have heven : Even (a*a) := ⟨2*x*t+4, by linarith⟩
  obtain ⟨y,hay⟩ := (Int.even_mul.mp heven).elim id id
  have hd' : d = 2*x-3*t-2*z := by omega
  have he' : e = 2*x-3*t+2*z := by omega
  rw [hd',he'] at hp
  rw [hay] at ha
  let w := x-3*t
  have hw : w%24=7 := by unfold w; omega
  have hz' : z^2 = (3*w+1)*t+w^2-6 := by unfold w; nlinarith only [hp]
  have hy' : |y|^2 = 3*t^2+w*t+2 := by rw [sq_abs]; unfold w; nlinarith only [ha]
  have hlow : 7 ≤ w := by
    have hpos : 0 < x := by omega
    have hneg : 0 ≤ w := by
      by_contra! hn
      have hsmall : w ≤ -1 := by omega
      have hz2 : z^2 = x*w+t-6 := by unfold w; nlinarith only [hp]
      nlinarith [mul_le_mul_of_nonneg_left hsmall hpos.le,sq_nonneg z,
        show t < x by omega]
    omega
  have hs' : ∃ v : ℤ, 3*w+1 ∣ v^2+53 := by
    refine ⟨3*z,9*t+3*w-1,?_⟩
    linear_combination 9*hz'
  have hf := normSieve hy' hz'
  obtain ⟨b,c,i,hb,htb,hc,hi⟩ := descend hlow (by omega) hy' (by
    have := abs_nonneg y
    omega)
  have hbound := lower hlow hw hb htb hc hs' hf
  have hm : (3*t+w)%48=34 := by unfold w; omega
  have sqz : IsSquare ((3*w+1)*t+w^2-6) := ⟨z,by rw [← hz',sq]⟩
  rcases i with _|i
  · simp only [Function.iterate_zero_apply,Prod.mk.injEq] at hi
    rw [hi.1] at htb hb hc
    exact h₁ w t c hbound hw hb htb hc hs' hf ht hm sqz
  · have h := h₂ w b c hbound hw hb htb hc hs' hf (i+1) (by omega)
    rw [hi] at h
    exact h ht hm sqz

end OMA.R_mo_508919_R1_H1_R1
