import OMAStatements.S_mo_424258
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace OMA.S_mo_424258
variable {F : ℝ → ℝ → ℝ} {y : ℝ → ℝ}

private theorem secant (sol : solves F y) {a b c M ε : ℝ}
    (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ 1) (ep : 0 < ε)
    (bound : ∀ t, a ≤ t → t ≤ b → |F t (y t) - c| ≤ M) :
    |y b - y a - (b-a)*c| ≤ (M+ε)*(b-a) := by
  let S : Set ℝ := {x | a ≤ x ∧ x ≤ b ∧ |y x-y a-(x-a)*c| ≤ (M+ε)*(x-a)}
  have start : a ∈ S := ⟨le_rfl,ab,by simp⟩
  have ne : S.Nonempty := ⟨a,start⟩
  have up : ∀ x ∈ S, x ≤ b := fun _ h => h.2.1
  let t := sSup S
  have at' : a ≤ t := le_csSup ⟨b,up⟩ start
  have tb : t ≤ b := csSup_le ne up
  obtain ⟨δ,dp,loc⟩ := sol t (ha.trans at') (tb.trans hb) ε ep
  have step (u : ℝ) (au : a ≤ u) (ub : u ≤ b) (ud : |u-t| < δ) :
      |y u-y t-(u-t)*c| ≤ (M+ε)*|u-t| := by
    have e := loc u (ha.trans au) (ub.trans hb) ud
    have g := mul_le_mul_of_nonneg_left (bound t at' tb) (abs_nonneg (u-t))
    rw [show y u-y t-(u-t)*c = (y u-y t-(u-t)*F t (y t))+(u-t)*(F t (y t)-c) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith
  obtain ⟨u,hu,near⟩ := exists_lt_of_lt_csSup ne (show t-δ < sSup S by change t-δ < t; linarith)
  have ut : u ≤ t := le_csSup ⟨b,up⟩ hu
  have st := step u hu.1 hu.2.1 (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ut)]; linarith)
  rw [abs_sub_comm u t,abs_of_nonneg (sub_nonneg.mpr ut)] at st
  have reach : |y t-y a-(t-a)*c| ≤ (M+ε)*(t-a) := by
    rw [show y t-y a-(t-a)*c = (y u-y a-(u-a)*c) + -(y u-y t-(u-t)*c) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    linarith [hu.2.2]
  rcases tb.eq_or_lt with h|h
  · rw [← h]
    exact reach
  let v := min b (t+δ/2)
  have tv : t < v := lt_min h (by linarith)
  have vb : v ≤ b := min_le_left _ _
  have vs := step v (at'.trans tv.le) vb (by
    rw [abs_of_nonneg (sub_nonneg.mpr tv.le)]
    linarith [show v ≤ t+δ/2 from min_le_right _ _])
  rw [abs_of_nonneg (sub_nonneg.mpr tv.le)] at vs
  have hv : v ∈ S := by
    refine ⟨at'.trans tv.le,vb,?_⟩
    rw [show y v-y a-(v-a)*c = (y t-y a-(t-a)*c)+(y v-y t-(v-t)*c) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  exact False.elim (tv.not_ge (le_csSup ⟨b,up⟩ hv))

private theorem grow {a h : ℝ} (ha : 1 ≤ a) (ab : a ≤ 2) (hp : 0 ≤ h) (L : ℕ) :
    (1+h*(L+1)) * a^(2*(L+1)) ≤ (a+h)^(2*(L+1)) := by
  have ap : 0 < a := by linarith
  have aux (k : ℕ) : (a+(k:ℝ)*h)*a^k ≤ a*(a+h)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ,Nat.cast_succ]
      have one := mul_le_mul_of_nonneg_right ih (show 0 ≤ a+h by linarith)
      have two := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg h))
        (pow_nonneg ap.le k)
      linarith only [one,two]
  have e := aux (2*(L+1))
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at e
  apply le_of_mul_le_mul_left _ ap
  have p := mul_le_mul_of_nonneg_right ab (mul_nonneg
    (mul_nonneg hp (add_nonneg (Nat.cast_nonneg (α:=ℝ) L) zero_le_one))
    (pow_nonneg ap.le (2*(L+1))))
  linarith only [e,p]

private theorem advance (sol : solves F y) {L B : ℝ} (lp : 0 ≤ L)
    (bound : ∀ t, 0 ≤ t → t ≤ 1 → |F t (y t)| ≤ B)
    (lip : ∀ t u x v : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 →
      |F t x - F u v| ≤ L * (|t-u| + |x-v|))
    {t h w v : ℝ} (tp : 0 ≤ t) (hp : 0 < h) (tb : t+h ≤ 1)
    (near : |F t w - v| ≤ h) :
    |y (t+h) - (w+h*v)| ≤ (1+h*L)*|y t-w|+(L*(B+2)+2)*h^2 := by
  have tb' : t ≤ 1 := by linarith
  have bp := (abs_nonneg _).trans (bound t tp tb')
  have slope (u : ℝ) (tu : t ≤ u) (ub : u ≤ t+h) :
      |F u (y u)-v| ≤ L*(h+(B+1)*h+|y t-w|)+h := by
    have e := secant (c:=0) sol tp tu (ub.trans tb) zero_lt_one
      (M:=B) (fun s ts su => by simpa using bound s (tp.trans ts) (su.trans (ub.trans tb)))
    rw [mul_zero,sub_zero] at e
    have p : |y u-w| ≤ (B+1)*h+|y t-w| := by
      rw [show y u-w = (y u-y t)+(y t-w) by ring]
      apply (abs_add_le _ _).trans
      exact add_le_add_left (e.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) _
    rw [show F u (y u)-v = (F u (y u)-F t w)+(F t w-v) by ring]
    apply (abs_add_le _ _).trans
    apply add_le_add _ near
    apply (lip u t (y u) w (tp.trans tu) (ub.trans tb) tp tb').trans
    apply mul_le_mul_of_nonneg_left _ lp
    rw [abs_of_nonneg (sub_nonneg.mpr tu)]
    linarith
  have e := secant sol tp (show t ≤ t+h by linarith) tb hp slope
  rw [add_sub_cancel_left] at e
  rw [show y (t+h)-(w+h*v) = (y (t+h)-y t-h*v)+(y t-w) by ring]
  exact (abs_add_le _ _).trans (by linarith only [e])

end OMA.S_mo_424258
open OMA.S_mo_424258

theorem OMA.solution : type_of% @OMA.S_mo_424258.main := by
  intro F y L B sol bound lip n h z f hp nh init oracle
  let K : ℝ := (L : ℝ)*(B+2)+2
  let k := 2*(L+1)
  have lp : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have kp : 1 ≤ K := by
    have := Nat.cast_nonneg (α:=ℝ) B
    unfold K
    nlinarith
  have hr : 0 < (h : ℝ) := by exact_mod_cast hp
  have grid (i : ℕ) (hi : i ≤ n) : (i : ℚ)*h ≤ 1 := by
    apply le_trans _ nh.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hp.le
  have grid' (i : ℕ) (hi : i ≤ n) : (i : ℝ)*h ≤ 1 := by exact_mod_cast grid i hi
  have inv (i : ℕ) (hi : i ≤ n) :
      |y ((i : ℝ)*h) - (euler h z f i : ℝ)| ≤ K*(1+(i : ℝ)*h)^k*h := by
    induction i with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,euler,add_zero,one_pow,mul_one]
      exact init.trans (by nlinarith)
    | succ i ih =>
      have le := Nat.le_of_succ_le hi
      have tp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hr.le
      have v := oracle ((i : ℚ)*h) (euler h z f i) (mul_nonneg (Nat.cast_nonneg _) hp.le) (grid i le)
      rw [Rat.cast_mul,Rat.cast_natCast] at v
      have hnext : ((i+1 : ℕ) : ℝ)*h = (i : ℝ)*h+h := by rw [Nat.cast_succ,add_mul,one_mul]
      have next := grid' (i+1) hi
      rw [hnext] at next
      rw [hnext,euler,Rat.cast_add,Rat.cast_mul]
      apply (advance sol lp bound lip tp hr next v).trans
      let a := 1+(i : ℝ)*h
      have ap : 1 ≤ a := by unfold a; linarith
      have ag : a ≤ 2 := by unfold a; linarith [grid' i le]
      have kn : 0 ≤ K := by linarith
      have e := mul_le_mul_of_nonneg_left (ih le)
        (add_nonneg zero_le_one (mul_nonneg hr.le lp))
      have g := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (grow ap ag hr.le L) kn) hr.le
      have more := mul_le_mul_of_nonneg_left (one_le_pow₀ ap (n:=k))
        (mul_nonneg kn (sq_nonneg (h:ℝ)))
      change _ ≤ K*(1+((i : ℝ)*h+h))^k*h
      rw [← add_assoc]
      change _ ≤ K*(a+h)^k*h
      change _ ≤ (1+(h:ℝ)*L)*(K*a^k*h) at e
      change _ ≤ K*(a+h)^k*h at g
      change _ + K*(h:ℝ)^2 ≤ _
      linarith only [e,g,more]
  intro i hi
  apply (inv i hi).trans
  apply mul_le_mul_of_nonneg_right _ hr.le
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ K)
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hr.le))
    (by linarith [grid' i hi]) _
