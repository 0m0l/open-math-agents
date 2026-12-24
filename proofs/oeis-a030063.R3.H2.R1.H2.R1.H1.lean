import OMAReductions.R_oeis_a030063_R3_H2_R1_H2_R1
import Mathlib

/-!
Two half-steps of Pell descent preserve the second coordinate modulo 2d.
A positive point of residue −1 is either the first iterate of (1,−1)
or descends to another positive point of that same residue. There is
no need to assume that the norm-one unit is a fundamental unit.
-/

private def step (a d u : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  ((2*a*d+1)*p.1+2*a*u*p.2, (2*a*d+1)*p.2+2*d*u*p.1)

private def orbit (a d u : ℤ) (k : ℕ) := (step a d u)^[k] (1,-1)

private lemma nextPoint (a d u : ℤ) (k : ℕ) :
    orbit a d u (k+1) = step a d u (orbit a d u k) :=
  Function.iterate_succ_apply' _ _ _

private lemma half {a d u : ℤ} (ha : 0 < a) (had : a < d)
    (hu : 0 < u) (hs : u*u = a*d+1) (X Y : ℤ) (hx : 0 < X) (hy : 0 < Y)
    (hn : d*X^2-a*Y^2 = d-a) :
    let Z := u*X-a*Y
    let W := u*Y-d*X
    0 < Z ∧ d*Z^2-a*W^2 = d-a ∧ X = u*Z+a*W ∧ Y = u*W+d*Z ∧
      (d ≤ Y → 0 < W) := by
  dsimp only
  have hd : 0 < d := by omega
  have hz : (u*X)^2-(a*Y)^2 = X^2+a*(d-a) := by
    linear_combination X^2*hs+a*hn
  have hw : (u*Y)^2-(d*X)^2 = Y^2-d*(d-a) := by
    linear_combination Y^2*hs-d*hn
  refine ⟨?_,?_,?_,?_,?_⟩
  · have := mul_pos ha (sub_pos.mpr had)
    nlinarith only [hz,this,sq_nonneg X,mul_pos hu hx,mul_pos ha hy]
  · linear_combination (d*X^2-a*Y^2)*hs + hn
  · linear_combination -X*hs
  · linear_combination -Y*hs
  · intro h
    have hh : 0 < Y^2-d*(d-a) := by
      nlinarith only [mul_pos hd ha,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Y+d by omega)]
    nlinarith only [hw,hh,mul_pos hu hy,mul_pos hd hx]

private lemma descend {a d u : ℤ} (ha : 0 < a) (had : a < d) (hu : 0 < u)
    (hs : u*u = a*d+1) (t : ℕ) (X Y : ℤ) (ht : Y.toNat = t)
    (hx : 0 < X) (hy : 0 < Y) (hn : d*X^2-a*Y^2 = d-a) (hc : 2*d ∣ Y+1) :
    ∃ m : ℕ, 0 < m ∧ orbit a d u m = (X,Y) := by
  induction t using Nat.strong_induction_on generalizing X Y with
  | h t ih =>
    have hd : 0 < d := by omega
    have hau : a < u := by nlinarith
    have hud : u < d := by
      nlinarith only [hs,hu,show 2 ≤ d by omega,
        mul_nonneg (show 0 ≤ d-a-1 by omega) hd.le]
    obtain ⟨l,hl⟩ := hc
    have hyl : d ≤ Y := by
      have hp : 0 < l := pos_of_mul_pos_right (show 0 < 2*d*l by omega) (by omega)
      nlinarith only [hp,hl,hd]
    let Z := u*X-a*Y
    let W := u*Y-d*X
    obtain ⟨hz,hzw,hx',hy',hw⟩ := half ha had hu hs X Y hx hy hn
    have hw' : 0 < W := hw hyl
    change 0 < Z at hz
    change d*Z^2-a*W^2 = d-a at hzw
    change X = u*Z+a*W at hx'
    change Y = u*W+d*Z at hy'
    let P := u*Z-a*W
    let Q := u*W-d*Z
    obtain ⟨hp,hpq,hz',hw'',hq⟩ := half ha had hu hs Z W hz hw' hzw
    change 0 < P at hp
    change d*P^2-a*Q^2 = d-a at hpq
    change Z = u*P+a*Q at hz'
    change W = u*Q+d*P at hw''
    have he : step a d u (P,Q) = (X,Y) := by
      rw [hx',hy',hz',hw'']
      apply Prod.ext
      · simp only [step]
        linear_combination -P*hs
      · simp only [step]
        linear_combination -Q*hs
    have hwid : W+u = d*(2*u*l-X) := by
      unfold W
      linear_combination u*hl
    by_cases hwlow : W < d
    · have h1 : 2*u*l-X = 1 := by
        have h0 := pos_of_mul_pos_right (show 0 < d*(2*u*l-X) by omega) hd.le
        by_contra! hne
        have := mul_le_mul_of_nonneg_left (show 2 ≤ 2*u*l-X by omega) hd.le
        omega
      rw [h1,mul_one] at hwid
      have hw0 : W = d-u := by omega
      have hz0 : Z = u-a := by
        have hh : d*(Z^2-(u-a)^2) = 0 := by
          rw [hw0] at hzw
          linear_combination hzw - (d-a)*hs
        have hsq := (mul_eq_zero.mp hh).resolve_left hd.ne'
        nlinarith only [hsq,hz,hau]
      have hp0 : P = 1 := by
        unfold P
        rw [hw0,hz0]
        linear_combination hs
      have hq0 : Q = -1 := by
        unfold Q
        rw [hw0,hz0]
        linear_combination -hs
      rw [hp0,hq0] at he
      exact ⟨1,by decide,he⟩
    · have hq' : 0 < Q := hq (by omega)
      have hqc : 2*d ∣ Q+1 := by
        refine ⟨l-Z,?_⟩
        unfold Q
        linear_combination hl-hy'
      have hlt : Q.toNat < t := by
        have heq : Y-Q = 2*(d*Z) := by unfold Q; linear_combination hy'
        have := mul_pos hd hz
        omega
      obtain ⟨m,hm,hmo⟩ := ih _ hlt P Q rfl hp hq' hpq hqc
      refine ⟨m+1,by omega,?_⟩
      rw [nextPoint,hmo,he]

private def idx (a d u : ℤ) (k : ℕ) := ((orbit a d u k).2+1)/(2*d)

private lemma value (a d u : ℤ) (k : ℕ) :
    (orbit a d u k).2+1 = 2*d*idx a d u k := by
  have hdiv : 2*d ∣ (orbit a d u k).2+1 := by
    induction k with
    | zero => change 2*d ∣ (-1:ℤ)+1; simp
    | succ k ih =>
      obtain ⟨l,hl⟩ := ih
      refine ⟨l + a*(orbit a d u k).2 + u*(orbit a d u k).1,?_⟩
      rw [nextPoint]
      simp only [step]
      linear_combination hl
  exact (Int.mul_ediv_cancel' hdiv).symm

theorem OMA.solution : OMA.R_oeis_a030063_R3_H2_R1_H2_R1.H1 := by
  intro a d u i l ha had hu hs hi hl he
  have hd : 0 < d := by omega
  have hd' : 2*d ≠ 0 := by omega
  have hn : d*(2*a*i+1)^2-a*(2*d*l-1)^2 = d-a := by linear_combination 4*a*d*he
  obtain ⟨m,hm,ho⟩ := descend ha had hu hs _ (2*a*i+1) (2*d*l-1) rfl
    (by positivity) (by nlinarith) hn ⟨l,by ring⟩
  have hv := value a d u
  refine ⟨idx a d u,m,?_,?_,?_,hm,?_⟩
  · apply mul_left_cancel₀ hd'
    rw [← hv,mul_zero]
    rfl
  · apply mul_left_cancel₀ hd'
    rw [← hv]
    change (2*a*d+1)*(-1)+2*d*u*1+1 = _
    ring
  · intro k
    apply mul_left_cancel₀ hd'
    have h0 := hv k
    have h1 := hv (k+1)
    have h2 := hv (k+2)
    rw [nextPoint] at h1
    rw [nextPoint,nextPoint] at h2
    simp only [step] at h1 h2
    linear_combination -h2+(4*a*d+2)*h1-h0+4*a*d*(orbit a d u k).2*hs
  · apply mul_left_cancel₀ hd'
    rw [← hv,ho]
    simp
