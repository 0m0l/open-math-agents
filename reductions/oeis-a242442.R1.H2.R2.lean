import OMAReductions.R_oeis_a242442_R1
import Mathlib

-- Credit: @chenran818
-- Squarefree kernel decomposition, homogeneity, and exceptional prime-multiplier families.
namespace OMA.R_oeis_a242442_R1_H2_R2
theorem decompose (m : ℕ) (hm : 0 < m) :
    ∃ d r : ℕ, Squarefree d ∧ 0 < r ∧ m = d*r^2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : Squarefree m
    · exact ⟨m,1,h,by decide,by simp⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at h
      push Not at h
      obtain ⟨p,hp,hdiv⟩ := h
      obtain ⟨q,hq⟩ := hdiv
      have hp2 := hp.two_le
      have hqpos : 0 < q := by
        by_contra! hqz
        have hq0 : q=0 := by omega
        simp [hq0] at hq
        omega
      have hlt : q < m := by nlinarith [Nat.mul_le_mul_right q (show 1 < p*p by nlinarith)]
      obtain ⟨d,r,hd,hr,he⟩ := ih q hlt hqpos
      exact ⟨d,p*r,hd,by positivity,by rw [hq,he]; ring⟩

theorem residues (d r : ℕ) (h : (d*r^2)%12=1) :
    d%12=1 ∧ (r%6=1 ∨ r%6=5) := by
  rw [pow_two,Nat.mul_mod d (r*r) 12,Nat.mul_mod r r 12] at h
  have hd : d%12<12 := Nat.mod_lt _ (by decide)
  have hr : r%12<12 := Nat.mod_lt _ (by decide)
  have h6 : r%6 = (r%12)%6 := by omega
  rw [h6]
  generalize d%12 = a at *
  generalize r%12 = b at *
  interval_cases a <;> interval_cases b <;> norm_num at *

theorem small_rep (j : ℕ) (hj : j ≤ 64) (h0 : j ≠ 0) (h2 : j ≠ 2) (h9 : j ≠ 9)
    (h10 : j ≠ 10) (s : ℕ) (hs : s=1 ∨ s=5) :
    ∃ u v w : ℕ, Odd u ∧ Odd v ∧ w%6=s ∧ 4*(12*j+1)=3*u^2+24*v^2+w^2 := by
  rcases hs with rfl|rfl
  all_goals interval_cases j
  all_goals try omega
  · exact ⟨3,1,1,by decide,by decide,by decide,by decide⟩
  · exact ⟨5,1,7,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,1,13,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,3,1,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,3,7,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,1,13,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,1,19,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,1,19,by decide,by decide,by decide,by decide⟩
  · exact ⟨13,1,7,by decide,by decide,by decide,by decide⟩
  · exact ⟨9,1,19,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,1,25,by decide,by decide,by decide,by decide⟩
  · exact ⟨5,1,25,by decide,by decide,by decide,by decide⟩
  · exact ⟨13,3,7,by decide,by decide,by decide,by decide⟩
  · exact ⟨9,3,19,by decide,by decide,by decide,by decide⟩
  · exact ⟨15,1,13,by decide,by decide,by decide,by decide⟩
  · exact ⟨5,3,25,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,5,19,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,1,31,by decide,by decide,by decide,by decide⟩
  · exact ⟨5,1,31,by decide,by decide,by decide,by decide⟩
  · exact ⟨19,1,1,by decide,by decide,by decide,by decide⟩
  · exact ⟨13,1,25,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,3,31,by decide,by decide,by decide,by decide⟩
  · exact ⟨17,1,19,by decide,by decide,by decide,by decide⟩
  · exact ⟨19,3,1,by decide,by decide,by decide,by decide⟩
  · exact ⟨11,1,31,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,1,37,by decide,by decide,by decide,by decide⟩
  · exact ⟨17,3,19,by decide,by decide,by decide,by decide⟩
  · exact ⟨13,1,31,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,1,37,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,3,37,by decide,by decide,by decide,by decide⟩
  · exact ⟨9,1,37,by decide,by decide,by decide,by decide⟩
  · exact ⟨13,3,31,by decide,by decide,by decide,by decide⟩
  · exact ⟨19,1,25,by decide,by decide,by decide,by decide⟩
  · exact ⟨23,1,13,by decide,by decide,by decide,by decide⟩
  · exact ⟨9,3,37,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,1,43,by decide,by decide,by decide,by decide⟩
  · exact ⟨19,3,25,by decide,by decide,by decide,by decide⟩
  · exact ⟨21,1,25,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,1,43,by decide,by decide,by decide,by decide⟩
  · exact ⟨15,1,37,by decide,by decide,by decide,by decide⟩
  · exact ⟨9,1,43,by decide,by decide,by decide,by decide⟩
  · exact ⟨21,3,25,by decide,by decide,by decide,by decide⟩
  · exact ⟨27,1,1,by decide,by decide,by decide,by decide⟩
  · exact ⟨17,1,37,by decide,by decide,by decide,by decide⟩
  · exact ⟨21,1,31,by decide,by decide,by decide,by decide⟩
  · exact ⟨23,5,13,by decide,by decide,by decide,by decide⟩
  · exact ⟨27,3,1,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,1,49,by decide,by decide,by decide,by decide⟩
  · exact ⟨5,1,49,by decide,by decide,by decide,by decide⟩
  · exact ⟨15,1,43,by decide,by decide,by decide,by decide⟩
  · exact ⟨29,1,7,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,3,49,by decide,by decide,by decide,by decide⟩
  · exact ⟨5,3,49,by decide,by decide,by decide,by decide⟩
  · exact ⟨17,1,43,by decide,by decide,by decide,by decide⟩
  · exact ⟨11,1,49,by decide,by decide,by decide,by decide⟩
  · exact ⟨27,1,25,by decide,by decide,by decide,by decide⟩
  · exact ⟨21,5,31,by decide,by decide,by decide,by decide⟩
  · exact ⟨13,1,49,by decide,by decide,by decide,by decide⟩
  · exact ⟨23,1,37,by decide,by decide,by decide,by decide⟩
  · exact ⟨27,3,25,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,1,55,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,1,5,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,1,11,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,1,5,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,3,5,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,1,11,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,1,17,by decide,by decide,by decide,by decide⟩
  · exact ⟨5,1,17,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,3,17,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,1,23,by decide,by decide,by decide,by decide⟩
  · exact ⟨5,1,23,by decide,by decide,by decide,by decide⟩
  · exact ⟨11,1,17,by decide,by decide,by decide,by decide⟩
  · exact ⟨15,1,5,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,3,23,by decide,by decide,by decide,by decide⟩
  · exact ⟨13,1,17,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,1,29,by decide,by decide,by decide,by decide⟩
  · exact ⟨11,1,23,by decide,by decide,by decide,by decide⟩
  · exact ⟨5,5,17,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,1,29,by decide,by decide,by decide,by decide⟩
  · exact ⟨13,1,23,by decide,by decide,by decide,by decide⟩
  · exact ⟨9,1,29,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,5,23,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,3,29,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,1,35,by decide,by decide,by decide,by decide⟩
  · exact ⟨9,3,29,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,7,5,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,1,35,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,3,35,by decide,by decide,by decide,by decide⟩
  · exact ⟨9,1,35,by decide,by decide,by decide,by decide⟩
  · exact ⟨15,1,29,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,3,35,by decide,by decide,by decide,by decide⟩
  · exact ⟨19,1,23,by decide,by decide,by decide,by decide⟩
  · exact ⟨9,3,35,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,1,41,by decide,by decide,by decide,by decide⟩
  · exact ⟨5,1,41,by decide,by decide,by decide,by decide⟩
  · exact ⟨19,3,23,by decide,by decide,by decide,by decide⟩
  · exact ⟨21,1,23,by decide,by decide,by decide,by decide⟩
  · exact ⟨15,1,35,by decide,by decide,by decide,by decide⟩
  · exact ⟨5,3,41,by decide,by decide,by decide,by decide⟩
  · exact ⟨25,1,11,by decide,by decide,by decide,by decide⟩
  · exact ⟨11,1,41,by decide,by decide,by decide,by decide⟩
  · exact ⟨17,1,35,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,7,29,by decide,by decide,by decide,by decide⟩
  · exact ⟨13,1,41,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,1,47,by decide,by decide,by decide,by decide⟩
  · exact ⟨5,1,47,by decide,by decide,by decide,by decide⟩
  · exact ⟨5,5,41,by decide,by decide,by decide,by decide⟩
  · exact ⟨13,3,41,by decide,by decide,by decide,by decide⟩
  · exact ⟨23,1,29,by decide,by decide,by decide,by decide⟩
  · exact ⟨27,1,17,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,7,35,by decide,by decide,by decide,by decide⟩
  · exact ⟨11,1,47,by decide,by decide,by decide,by decide⟩
  · exact ⟨23,3,29,by decide,by decide,by decide,by decide⟩
  · exact ⟨27,3,17,by decide,by decide,by decide,by decide⟩
  · exact ⟨13,1,47,by decide,by decide,by decide,by decide⟩
  · exact ⟨19,1,41,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,1,53,by decide,by decide,by decide,by decide⟩
  · exact ⟨5,5,47,by decide,by decide,by decide,by decide⟩
  · exact ⟨31,1,5,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,1,53,by decide,by decide,by decide,by decide⟩
  · exact ⟨21,1,41,by decide,by decide,by decide,by decide⟩
  · exact ⟨9,1,53,by decide,by decide,by decide,by decide⟩

theorem scale_both (d r : ℕ) (hr : r%6=1 ∨ r%6=5)
    (h : ∀ s : ℕ, s=1 ∨ s=5 →
      ∃ u v w : ℕ, Odd u ∧ Odd v ∧ w%6=s ∧ 4*d=3*u^2+24*v^2+w^2) :
    ∃ u v w : ℕ, Odd u ∧ Odd v ∧ w%6=5 ∧
      4*(d*r^2)=3*u^2+24*v^2+w^2 := by
  have hrOdd : Odd r := Nat.odd_iff.mpr (by omega)
  let s := if r%6=1 then 5 else 1
  have hs : s=1 ∨ s=5 := by dsimp [s]; split <;> simp
  obtain ⟨u,v,w,hu,hv,hw,he⟩ := h s hs
  refine ⟨r*u,r*v,r*w,hrOdd.mul hu,hrOdd.mul hv,?_,?_⟩
  · rw [Nat.mul_mod,hw]
    rcases hr with hr|hr
    · simp [s,hr]
    · simp [s,hr]
  · calc
      4*(d*r^2) = (4*d)*r^2 := by ring
      _ = (3*u^2+24*v^2+w^2)*r^2 := by rw [he]
      _ = 3*(r*u)^2+24*(r*v)^2+(r*w)^2 := by ring

theorem factor_scale (d r f : ℕ) (hr : r%6=1 ∨ r%6=5) (hf : f∣r)
    (h : ∀ s : ℕ, s=1 ∨ s=5 →
      ∃ u v w : ℕ, Odd u ∧ Odd v ∧ w%6=s ∧ 4*(d*f^2)=3*u^2+24*v^2+w^2) :
    ∃ u v w : ℕ, Odd u ∧ Odd v ∧ w%6=5 ∧ 4*(d*r^2)=3*u^2+24*v^2+w^2 := by
  obtain ⟨a,ha⟩ := hf
  have ha6 : a%6=1 ∨ a%6=5 := by
    rw [ha,Nat.mul_mod] at hr
    have hf6 : f%6<6 := Nat.mod_lt _ (by decide)
    have ha6 : a%6<6 := Nat.mod_lt _ (by decide)
    generalize f%6 = b at *
    generalize a%6 = c at *
    interval_cases b <;> interval_cases c <;> norm_num at *
  obtain ⟨u,v,w,hu,hv,hw,he⟩ := scale_both (d*f^2) a ha6 h
  refine ⟨u,v,w,hu,hv,hw,?_⟩
  rw [ha]
  convert he using 1; ring

theorem prime_not_two_three (r p : ℕ) (hr : r%6=1 ∨ r%6=5) (hp : p∣r) :
    p≠2 ∧ p≠3 := by
  constructor <;> intro h <;> subst p <;> omega

/-- Both positive signs modulo 6 for large squarefree kernels. -/
def H1 : Prop := ∀ d : ℕ, Squarefree d → d%12=1 → 769<d →
    ∀ s : ℕ, s=1 ∨ s=5 →
    ∃ u v w : ℕ, Odd u ∧ Odd v ∧ w%6=s ∧ 4*d=3*u^2+24*v^2+w^2

/-- Exceptional square class 1, reduced to prime multipliers at least 29. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 29≤p → ∀ s : ℕ, s=1 ∨ s=5 →
    ∃ u v w : ℕ, Odd u ∧ Odd v ∧ w%6=s ∧ 4*(1*p^2)=3*u^2+24*v^2+w^2

/-- Exceptional square class 109, reduced to prime multipliers at least 29. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 29≤p → ∀ s : ℕ, s=1 ∨ s=5 →
    ∃ u v w : ℕ, Odd u ∧ Odd v ∧ w%6=s ∧ 4*(109*p^2)=3*u^2+24*v^2+w^2

theorem small_one (f : ℕ) (hf : f=7 ∨ f=13 ∨ f=17 ∨ f=19 ∨ f=23 ∨ f=25 ∨ f=55 ∨ f=121) (s : ℕ) (hs : s=1 ∨ s=5) :
    ∃ u v w : ℕ, Odd u ∧ Odd v ∧ w%6=s ∧ 4*(1*f^2)=3*u^2+24*v^2+w^2 := by
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hs with rfl|rfl
  · exact ⟨1,1,13,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,1,5,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,1,25,by decide,by decide,by decide,by decide⟩
  · exact ⟨11,1,17,by decide,by decide,by decide,by decide⟩
  · exact ⟨13,1,25,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,5,23,by decide,by decide,by decide,by decide⟩
  · exact ⟨17,3,19,by decide,by decide,by decide,by decide⟩
  · exact ⟨1,3,35,by decide,by decide,by decide,by decide⟩
  · exact ⟨9,1,43,by decide,by decide,by decide,by decide⟩
  · exact ⟨17,1,35,by decide,by decide,by decide,by decide⟩
  · exact ⟨5,1,49,by decide,by decide,by decide,by decide⟩
  · exact ⟨27,1,17,by decide,by decide,by decide,by decide⟩
  · exact ⟨63,1,13,by decide,by decide,by decide,by decide⟩
  · exact ⟨25,1,101,by decide,by decide,by decide,by decide⟩
  · exact ⟨99,5,169,by decide,by decide,by decide,by decide⟩
  · exact ⟨35,5,233,by decide,by decide,by decide,by decide⟩

theorem small_109 (f : ℕ) (hf : f=5 ∨ f=7 ∨ f=11 ∨ f=13 ∨ f=17 ∨ f=19 ∨ f=23) (s : ℕ) (hs : s=1 ∨ s=5) :
    ∃ u v w : ℕ, Odd u ∧ Odd v ∧ w%6=s ∧ 4*(109*f^2)=3*u^2+24*v^2+w^2 := by
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hs with rfl|rfl
  · exact ⟨43,1,73,by decide,by decide,by decide,by decide⟩
  · exact ⟨15,1,101,by decide,by decide,by decide,by decide⟩
  · exact ⟨17,7,139,by decide,by decide,by decide,by decide⟩
  · exact ⟨39,7,125,by decide,by decide,by decide,by decide⟩
  · exact ⟨19,9,223,by decide,by decide,by decide,by decide⟩
  · exact ⟨91,1,167,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,3,271,by decide,by decide,by decide,by decide⟩
  · exact ⟨137,3,131,by decide,by decide,by decide,by decide⟩
  · exact ⟨7,13,349,by decide,by decide,by decide,by decide⟩
  · exact ⟨145,11,245,by decide,by decide,by decide,by decide⟩
  · exact ⟨229,1,7,by decide,by decide,by decide,by decide⟩
  · exact ⟨111,1,347,by decide,by decide,by decide,by decide⟩
  · exact ⟨221,5,289,by decide,by decide,by decide,by decide⟩
  · exact ⟨3,7,479,by decide,by decide,by decide,by decide⟩

theorem exceptional_one (h2 : H2) (r : ℕ) (hr : r%6=1 ∨ r%6=5) (hb : 769<r^2) :
    ∃ u v w : ℕ, Odd u ∧ Odd v ∧ w%6=5 ∧ 4*(1*r^2)=3*u^2+24*v^2+w^2 := by
  by_cases good : ∃ p : ℕ, p.Prime ∧ p∣r ∧ p≠5 ∧ p≠11
  · obtain ⟨p,hp,hpd,hp5,hp11⟩ := good
    apply factor_scale 1 r p hr hpd
    by_cases hlarge : 29≤p
    · exact h2 p hp hlarge
    · obtain ⟨hp2,hp3⟩ := prime_not_two_three r p hr hpd
      have hsmall : p=7 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=25 ∨ p=55 ∨ p=121 := by
        interval_cases p <;> norm_num at *
      exact small_one p hsmall
  have hr1 : r≠1 := by intro h; simp [h] at hb
  let p := r.minFac
  have hp : p.Prime := Nat.minFac_prime hr1
  have hpd : p∣r := Nat.minFac_dvd r
  have hpbad : p=5 ∨ p=11 := by
    by_contra! h
    exact good ⟨p,hp,hpd,h.1,h.2⟩
  obtain ⟨q,hq⟩ := hpd
  have hq1 : q≠1 := by
    intro h
    rw [hq,h] at hb
    rcases hpbad with h|h <;> norm_num [h] at hb
  let l := q.minFac
  have hl : l.Prime := Nat.minFac_prime hq1
  have hld : l∣q := Nat.minFac_dvd q
  have hld' : l∣r := by rw [hq]; exact dvd_mul_of_dvd_right hld p
  have hlbad : l=5 ∨ l=11 := by
    by_contra! h
    exact good ⟨l,hl,hld',h.1,h.2⟩
  have hpl : p*l∣r := by rw [hq]; exact Nat.mul_dvd_mul_left p hld
  have hsmall : p*l=7 ∨ p*l=13 ∨ p*l=17 ∨ p*l=19 ∨ p*l=23 ∨
      p*l=25 ∨ p*l=55 ∨ p*l=121 := by
    rcases hpbad with h|h <;> rcases hlbad with h'|h' <;> norm_num [h,h']
  exact factor_scale 1 r (p*l) hr hpl (small_one (p*l) hsmall)

theorem exceptional_109 (h3 : H3) (r : ℕ) (hr : r%6=1 ∨ r%6=5) (hb : 769<109*r^2) :
    ∃ u v w : ℕ, Odd u ∧ Odd v ∧ w%6=5 ∧ 4*(109*r^2)=3*u^2+24*v^2+w^2 := by
  have hr1 : r≠1 := by intro h; simp [h] at hb
  let p := r.minFac
  have hp : p.Prime := Nat.minFac_prime hr1
  have hpd : p∣r := Nat.minFac_dvd r
  apply factor_scale 109 r p hr hpd
  by_cases hlarge : 29≤p
  · exact h3 p hp hlarge
  · obtain ⟨hp2,hp3⟩ := prime_not_two_three r p hr hpd
    have hsmall : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by
      interval_cases p <;> norm_num at *
    exact small_109 p hsmall

theorem main : H1 → H2 → H3 → OMA.R_oeis_a242442_R1.H2 := by
  intro h1 h2 h3 n hn hne
  let m := 6*n+1
  have hm : 0 < m := by omega
  obtain ⟨d,r,hd,hr,hmul⟩ := decompose m hm
  have hres : (d*r^2)%12=1 := by rw [←hmul]; omega
  obtain ⟨hd12,hr6⟩ := residues d r hres
  have hbound : 769<d*r^2 := by rw [←hmul]; omega
  have hrep : ∃ u v w : ℕ, Odd u ∧ Odd v ∧ w%6=5 ∧ 4*(d*r^2)=3*u^2+24*v^2+w^2 := by
    by_cases hlarge : 769<d
    · exact scale_both d r hr6 (h1 d hd hd12 hlarge)
    by_cases hd1 : d=1
    · subst d
      simp only [one_mul] at hbound
      exact exceptional_one h2 r hr6 hbound
    by_cases hd109 : d=109
    · subst d
      exact exceptional_109 h3 r hr6 hbound
    let j := d/12
    have hj : j≤64 := by omega
    have he : d=12*j+1 := by omega
    have hj0 : j≠0 := by omega
    have hj9 : j≠9 := by omega
    have hj2 : j≠2 := by
      intro hj2
      have hd25 : d=25 := by omega
      exact (Nat.squarefree_iff_prime_squarefree.mp hd 5 (by decide)) (by rw [hd25])
    have hj10 : j≠10 := by
      intro hj10
      have hd121 : d=121 := by omega
      exact (Nat.squarefree_iff_prime_squarefree.mp hd 11 (by decide)) (by rw [hd121])
    apply scale_both d r hr6
    rw [he]
    exact small_rep j hj hj0 hj2 hj9 hj10
  obtain ⟨u,v,w,hu,hv,hw,he⟩ := hrep
  rw [←hmul] at he
  refine ⟨u,v,(w:ℤ),hu,hv,by omega,?_,?_⟩
  · exact_mod_cast hw
  · have he' : (4:ℤ)*(6*(n:ℤ)+1)=3*(u:ℤ)^2+24*(v:ℤ)^2+(w:ℤ)^2 := by
      dsimp [m] at he
      exact_mod_cast he
    linarith

end OMA.R_oeis_a242442_R1_H2_R2
