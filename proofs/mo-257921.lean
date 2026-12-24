import OMAStatements.S_mo_257921
open Filter MeasureTheory
open scoped ENNReal
/- We use the algebraic description in the Note of MO 257921.
The finite arguments follow the backwards-table methods of R. Dougherty,
math/9503204, sections 2–4 and 7. The block test is inspired by A. Ferudun,
https://oeis.org/A401963/a401963_3.txt, section 5 (positive density for period 4).
Here we allow a variable final bound and prove almost sure boundedness:
the successive windows [k*2^k,(k+1)*2^(k+1)) fail with summable probabilities.
All needed period and block estimates are proved below. -/

structure Laver where
  T : ℕ → ℕ → ℕ
  e : ℕ → ℕ
  ld : ∀ x y z, T x (T y z) = T (T x y) (T x z)
  red : ∀ x y n, T x y % 2^n = T (x % 2^n) (y % 2^n)
  left : ∀ x, T 0 x = x
  right : ∀ x, T x 0 = 0
  step : ∀ x i, T (x+1) i = T (T (x+1) (i+1)) x
  lt : ∀ x y, 0 < x → T x y < x
  per : ∀ x i, T (x+1) i = T (x+1) (i % 2^(e x))
  inc : ∀ x i j, i < j → j < 2^(e x) → T (x+1) i < T (x+1) j
  last : ∀ x, T (x+1) (2^(e x)-1) = x

namespace OMA.S_mo_257921.ClassicalTables
variable (A : ClassicalTables)

lemma step (x i : ℕ) : A.T (x+1) i = A.T (A.T (x+1) (i+1)) x := by
  let n := x+i+2
  have h := Nat.lt_two_pow_self (n:=n)
  have h1 := A.pred x n (by unfold n at *; omega)
  have h2 := A.pred i n (by unfold n at *; omega)
  simpa only [h1,h2] using A.ld (x+1) (i+1) (2^n-1)

lemma left (i : ℕ) : A.T 0 i = i := by
  have hi : i ≤ 2^i-1 := by have := Nat.lt_two_pow_self (n:=i); omega
  suffices ∀ j, j ≤ 2^i-1 → A.T 0 j = j from this i hi
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => exact A.wrap _
  | of_succ j _ ih =>
    have hj := Nat.lt_two_pow_self (n:=j+1)
    have hh := A.ld 0 (j+1) (2^(j+1)-1)
    rwa [A.pred _ _ hj,ih,A.wrap,A.pred _ _ hj] at hh

lemma lt (z i : ℕ) (hz : 0 < z) : A.T z i < z := by
  induction z using Nat.strong_induction_on generalizing i with
  | h z recHyp =>
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
    let n := x+i+1
    have h := Nat.lt_two_pow_self (n:=n)
    have h1 : x+1 < 2^n := lt_of_le_of_lt (by unfold n; omega) h
    have h2 : i ≤ 2^n-1 := by unfold n at *; omega
    induction h2 using Nat.decreasingInduction with
    | self => rw [A.pred x n h1]; omega
    | of_succ j _ ih =>
      rw [A.step]
      by_cases hj : A.T (x+1) (j+1) = 0
      · rw [hj,A.left]; omega
      exact (recHyp _ ih x (Nat.pos_of_ne_zero hj)).trans ih

lemma big (x n : ℕ) (hx : x+1 < 2^n) : A.T (x+1) (2^n) = 0 := by
  have hs := A.step x (2^n-1)
  rw [A.pred _ _ hx,Nat.sub_add_cancel (by omega)] at hs
  by_contra hn
  have ht := A.lt _ x (Nat.pos_of_ne_zero hn)
  have hu := A.lt (x+1) (2^n) (by omega)
  omega

lemma right (z : ℕ) : A.T z 0 = 0 := by
  cases z with
  | zero => exact A.left _
  | succ x =>
    have hx := Nat.lt_two_pow_self (n:=x+1)
    have h := A.red (x+1) (2^(x+1)) (x+1)
    rwa [A.big _ _ hx,Nat.zero_mod,Nat.mod_eq_of_lt hx,Nat.mod_self,eq_comm] at h

set_option maxHeartbeats 1200000 in
lemma cycle (x : ℕ) : ∃ e : ℕ,
    (∀ i, A.T (x+1) i = A.T (x+1) (i%2^e)) ∧
    (∀ i j, i < j → j < 2^e → A.T (x+1) i < A.T (x+1) j) ∧
    A.T (x+1) (2^e-1) = x := by
  have hx := Nat.lt_two_pow_self (n:=x+1)
  have hex : ∃ p, 0 < p ∧ A.T (x+1) p = 0 :=
    ⟨_, Nat.two_pow_pos _, A.big _ _ hx⟩
  let p := Nat.find hex
  have hp : 0 < p := (Nat.find_spec hex).1
  have hz : A.T (x+1) p = 0 := (Nat.find_spec hex).2
  have shift (i : ℕ) : A.T (x+1) (i+p) = A.T (x+1) i := by
    let n := x+i+p+1
    have hn := Nat.lt_two_pow_self (n:=n)
    have h1 : x+1 < 2^n := lt_of_le_of_lt (by unfold n; omega) hn
    have h2 : p < 2^n := lt_of_le_of_lt (by unfold n; omega) hn
    have h3 : i ≤ 2^n := le_trans (by unfold n; omega : i ≤ n) hn.le
    induction h3 using Nat.decreasingInduction with
    | self =>
      have h := A.red (x+1) (2^n+p) n
      rwa [Nat.mod_eq_of_lt ((A.lt _ _ (Nat.succ_pos x)).trans h1),
        Nat.mod_eq_of_lt h1,Nat.add_mod_left,Nat.mod_eq_of_lt h2,hz,← A.big _ _ h1] at h
    | of_succ j _ ih =>
      rw [A.step x (j+p), A.step x j, show j+p+1=j+1+p by omega,ih]
  have per (i : ℕ) : A.T (x+1) i = A.T (x+1) (i%p) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < p
      · rw [Nat.mod_eq_of_lt hi]
      exact ((congrArg (A.T (x+1)) (Nat.sub_add_cancel (by omega : p ≤ i))).symm.trans
        (shift (i-p))).trans ((ih _ (by omega)).trans (congrArg _ (Nat.mod_eq_sub_mod (by omega)).symm))
  have hdiv : p ∣ 2^(x+1) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hn
    have h := Nat.find_min hex (Nat.mod_lt (2^(x+1)) hp)
    exact h ⟨Nat.pos_of_ne_zero hn, (per _).symm.trans (A.big _ _ hx)⟩
  obtain ⟨e,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  refine ⟨e,?_⟩
  rw [← eq]
  refine ⟨per,?_,?_⟩
  · intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      have hne : A.T (x+1) (j+1) ≠ 0 := fun h => Nat.find_min hex hj ⟨by omega,h⟩
      have hlt : A.T (x+1) j < A.T (x+1) (j+1) := by
        rw [A.step x j]; exact A.lt _ _ (Nat.pos_of_ne_zero hne)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl|h
      · exact hlt
      exact (ih h (by omega)).trans hlt
  · rw [A.step,Nat.sub_add_cancel hp,hz,A.left]

noncomputable def enrich : Laver where
  T := A.T
  e x := (A.cycle x).choose
  ld := A.ld
  red := A.red
  left := A.left
  right := A.right
  step := A.step
  lt := A.lt
  per x := (A.cycle x).choose_spec.1
  inc x := (A.cycle x).choose_spec.2.1
  last x := (A.cycle x).choose_spec.2.2
end OMA.S_mo_257921.ClassicalTables

-- base
namespace Laver
variable (B : Laver)

theorem bound (x : ℕ) : 2^B.e x ≤ x+1 := by
  have h : ∀ i, i < 2^B.e x → i ≤ B.T (x+1) i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (B.inc x i _ (by omega) hi))
  have hp : 0 < 2^B.e x := by positivity
  have hh := h (2^B.e x-1) (by omega)
  rw [B.last] at hh
  omega

theorem zero (x i : ℕ) : B.T (x+1) i = 0 ↔ 2^B.e x ∣ i := by
  rw [B.per x i, Nat.dvd_iff_mod_eq_zero]
  by_cases h : i % 2^B.e x = 0
  · simp [h,B.right]
  have hh := B.inc x 0 _ (Nat.pos_of_ne_zero h) (Nat.mod_lt i (by positivity))
  rw [B.right] at hh
  simp [h,hh.ne']

theorem limE {x n : ℕ} (h : x < 2^n) : B.e x ≤ n :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((B.bound x).trans h)

theorem vanish (x n : ℕ) : B.T (x+1) (2^n) = 0 ↔ B.e x ≤ n := by
  rw [B.zero, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)]

theorem top (x n : ℕ) (h : x < 2^n) : B.T (x+1) (2^n-1) = x := by
  rw [B.step, Nat.sub_add_cancel (by exact Nat.succ_le_of_lt (by positivity : 0 < 2^n) : 1 ≤ 2^n),
    (B.vanish _ _).mpr (B.limE h), B.left]

theorem rowred (x i n : ℕ) : B.T (x+1) i % 2^n = B.T (x%2^n+1) i := by
  rw [B.red, ← Nat.mod_add_mod, ← B.red, Nat.mod_eq_of_lt (lt_of_lt_of_le
    (B.lt _ _ (Nat.succ_pos _)) (Nat.mod_lt x (by positivity)))]

theorem mono (x n : ℕ) : B.e (x%2^n) ≤ B.e x := by
  rw [← B.vanish, ← B.rowred, (B.vanish x _).mpr le_rfl, Nat.zero_mod]

theorem double (x n : ℕ) (hx : x < 2^(n+1)) : B.e x ≤ B.e (x%2^n)+1 := by
  by_contra! hh
  let p := 2^B.e (x%2^n)
  have hp : 0 < p := by unfold p; positivity
  have h : p*2 < 2^B.e x := by
    unfold p
    rw [← pow_succ]
    exact Nat.pow_lt_pow_right (by decide) hh
  have h1 := B.inc x 0 p hp (by omega)
  have h2 := B.inc x p (p*2) (by omega) h
  rw [B.right] at h1
  have a : 2^n ∣ B.T (x+1) p := by
    rw [Nat.dvd_iff_mod_eq_zero,B.rowred,B.zero]
  have b : 2^n ∣ B.T (x+1) (p*2) := by
    rw [Nat.dvd_iff_mod_eq_zero,B.rowred,B.zero]; exact dvd_mul_right _ _
  have c := Nat.le_of_dvd h1 a
  have d := Nat.le_of_dvd (Nat.sub_pos_of_lt h2) (Nat.dvd_sub b a)
  have := B.lt (x+1) (p*2) (by omega)
  rw [pow_succ] at hx
  omega
end Laver

-- prep
namespace Laver
variable (B : Laver)
def Full (L : ℕ) : Prop := ∀ k s x : ℕ, let w := 2^k; w ∣ s → 2^(s+w) ∣ x → B.e x ≤ w → x + 2^s*(2^w-1) < L → B.e (x + 2^s*(2^w-1)) ≤ w + B.e x ∧ ∀ i : ℕ, B.T (x + 2^s*(2^w-1)+1) (2^w*i) = B.T (x+1) i
end Laver
namespace Laver
variable (B : Laver)
theorem transfer (f : ℕ → ℕ) (a : ℕ) (h0 : f 0 = 0)
    (hh : ∀ i, i ≤ a → B.T (f i) (f a) = f (B.T i a)) (t : ℕ) :
    B.T (f a+1) t = f (B.T (a+1) t) := by
  let n := t + B.e a + B.e (f a)
  have ht : t ≤ 2^n := le_trans (by unfold n; omega : t ≤ n) (Nat.lt_two_pow_self.le)
  suffices ∀ u, u ≤ 2^n → B.T (f a+1) u = f (B.T (a+1) u) from this t ht
  intro u hu
  induction hu using Nat.decreasingInduction with
  | self =>
    rw [(B.vanish _ _).mpr (by unfold n; omega), (B.vanish _ _).mpr (by unfold n; omega), h0]
  | of_succ i _ ih =>
    rw [B.step (f a), B.step a i, ih, hh _ (Nat.le_of_lt_succ (B.lt _ _ (by omega)))]

theorem act (z a t : ℕ) : B.T z (B.T (a+1) t) = B.T (B.T z a+1) t :=
  (B.transfer (B.T z) a (B.right z) (fun i _ => (B.ld z i a).symm) t).symm

theorem subE (z a : ℕ) : B.e (B.T z a) ≤ B.e a := by
  rw [← B.vanish, ← B.act, (B.vanish a _).mpr le_rfl, B.right]

theorem lessE {x i : ℕ} (hi : i+1 < 2^B.e x) : B.e (B.T (x+1) i) < B.e x := by
  exact lt_of_le_of_lt (B.subE (x+1) i) ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ((B.bound i).trans_lt hi))

theorem mask (n i : ℕ) (hi : i < 2^n) : B.T (2^n) i = i := by
  have h := B.red (2^n) i n
  rw [Nat.mod_self,B.left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (B.lt _ _ (by positivity))] at h
  exact h

theorem colmod {z n : ℕ} (hz : 0 < z) (hh : z < 2^(n+1)) (i : ℕ) :
    B.T z i = B.T z (i%2^n) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
  have he : B.e a ≤ n := Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((B.bound a).trans_lt hh))
  rw [B.per a i, B.per a (i%2^n),Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 he)]

theorem alig {x n : ℕ} (hx : 2^n ∣ x) (i : ℕ) : 2^n ∣ B.T (x+1) i := by
  rw [Nat.dvd_iff_mod_eq_zero,B.rowred,Nat.mod_eq_zero_of_dvd hx]
  have := B.lt (0+1) i (by decide)
  omega

theorem divGap {a b d : ℕ} (ha : d ∣ a) (hb : d ∣ b) (h : a < b) : a+d ≤ b := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hb ha)
  omega
end Laver

-- finite
namespace Laver

variable (B : Laver)

set_option maxHeartbeats 1200000 in
private lemma fLast (a k : ℕ) (h : 2^B.e a ∣ k+1) :
    B.T (a+1) k = a := by
  rw [B.step a k, (B.zero a (k+1)).2 h, B.left]

set_option maxHeartbeats 1200000 in
private lemma fStep (x y : ℕ) (hx : 0 < x) :
    B.T x y = B.T (B.T x (y+1)) (x-1) := by
  cases x with
  | zero => omega
  | succ x => exact B.step x y

set_option maxHeartbeats 1200000 in
private lemma fBound (a h n : ℕ) (ha : 2^h ∣ a)
    (hb : a < 2^h * 2^(n+1) - 2^h) : B.e a ≤ n := by
  have hp : 0 < (2:ℕ)^h := by positivity
  have hr : (a+1) % 2^h = 1 % 2^h := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd ha, zero_add, Nat.mod_mod]
  have hd (i : ℕ) : 2^h ∣ B.T (a+1) i := by
    apply Nat.dvd_of_mod_eq_zero
    rw [B.red, hr, ← B.red 1 i h]
    have h' := B.lt 1 i (by decide)
    rw [show B.T 1 i = 0 by omega, Nat.zero_mod]
  have hi (i : ℕ) (hh : i < 2^B.e a) : 2^h * i ≤ B.T (a+1) i := by
    induction i with
    | zero => simp
    | succ i ih =>
      specialize ih (by omega)
      have hi' := B.inc a i (i+1) (by omega) hh
      obtain ⟨b, hb'⟩ := hd (i+1)
      rw [hb'] at hi' ⊢
      exact Nat.mul_le_mul_left _ ((Nat.mul_lt_mul_left hp).1 (ih.trans_lt hi'))
  by_contra! hc
  have ht : 2^(n+1) ≤ (2:ℕ)^B.e a := Nat.pow_le_pow_right (by decide) hc
  have h1 : 0 < (2:ℕ)^(n+1) := by positivity
  specialize hi (2^(n+1)-1) (by omega)
  rw [Nat.mul_sub, mul_one] at hi
  have := B.lt (a+1) (2^(n+1)-1) (by omega)
  omega

set_option maxHeartbeats 1200000 in
private lemma fWalk (x h N : ℕ) (hx : 2^h ≤ x) (hb : x ≤ 2^N)
    (hd : 2^h ∣ x)
    (hh : ∀ t : ℕ, x - 2^h < t → t < x → B.e (t-1) ≤ h) :
    B.T x (2^N-2^h) = x - 2^h := by
  have hp : 0 < (2:ℕ)^h := by positivity
  have H (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 2^h) : B.T x (2^N-i) = x-i := by
    induction i, hi using Nat.le_induction with
    | base =>
      have hx' : x - 1 < 2^N := by omega
      simpa only [Nat.sub_add_cancel (show 1 ≤ x by omega)] using B.top (x-1) N hx'
    | succ i hi ih =>
      rw [B.fStep x _ (by omega), show 2^N - (i+1) + 1 = 2^N-i by omega,
        ih (by omega)]
      have ht := hh (x-i) (by omega) (by omega)
      have h1 : 2^B.e (x-i-1) ∣ x-1+1 := by
        rw [Nat.sub_add_cancel (by omega)]
        exact dvd_trans (pow_dvd_pow 2 ht) hd
      have h2 := B.fLast (x-i-1) (x-1) h1
      rw [Nat.sub_add_cancel (by omega)] at h2
      rw [h2]; omega
  exact H _ hp le_rfl

private def Narrow (w : ℕ) : Prop :=
  ∀ x : ℕ, x < 2^(w+w+1) - 2^w → ¬ 2^w ∣ x → B.e (x-1) ≤ w

private def Reach (w : ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → r < w → ∃ y u : ℕ, y < 2^(w+1) ∧ ¬ 2^r ∣ y ∧
    r ≤ u ∧ B.T y (2^u) = 2^w

set_option maxHeartbeats 1200000 in
private lemma fNarrow (w : ℕ) (hw : 0 < w) (h : B.Reach w) : B.Narrow w := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx hd
    have xp : 0 < x := Nat.pos_of_ne_zero (fun he => hd (by rw [he]; simp))
    have hw1 : 1 < (2:ℕ)^w := one_lt_pow₀ (by decide) (by omega)
    have hm : x % 2^w ≠ 0 := fun he => hd (Nat.dvd_of_mod_eq_zero he)
    have hm' : x % 2^w < 2^w := Nat.mod_lt _ (by omega)
    let a := x % 2^w - 1
    have he : x % 2^w = a+1 := by dsimp [a]; omega
    have hr : B.e a < w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1
      ((B.bound a).trans_lt (by omega))
    by_cases hz : B.e a = 0
    · have ht := B.last a
      rw [hz, pow_zero, Nat.sub_self, B.right] at ht
      have h0 : 2^w ∣ x - 1 := by
        apply Nat.dvd_of_mod_eq_zero
        have hx1 := Nat.add_mod (x-1) 1 (2^w)
        rw [Nat.sub_add_cancel xp, Nat.mod_eq_of_lt hw1] at hx1
        have hb : (x-1)%2^w < 2^w := Nat.mod_lt _ (by omega)
        by_cases hs : (x-1)%2^w+1 < 2^w
        · rw [Nat.mod_eq_of_lt hs] at hx1; omega
        · rw [show (x-1)%2^w+1 = 2^w by omega, Nat.mod_self] at hx1; omega
      apply B.fBound _ w _ h0
      rw [← pow_add, ← Nat.add_assoc]
      omega
    obtain ⟨y,u,_,hy,hu,ht⟩ := h (B.e a) (by omega) hr
    have hdd : ¬ 2^w ∣ B.T x y := by
      intro hc
      have hh := Nat.mod_eq_zero_of_dvd hc
      rw [B.red, he, B.zero] at hh
      apply hy
      apply Nat.dvd_of_mod_eq_zero
      rw [← Nat.mod_mod_of_dvd y (pow_dvd_pow 2 hr.le), Nat.mod_eq_zero_of_dvd hh]
    have ht' := B.lt x y xp
    have htp : 0 < B.T x y := Nat.pos_of_ne_zero (fun heq => hdd (by rw [heq]; simp))
    have ht'' := ih (B.T x y) ht' (by omega) hdd
    have hin : 2^w ∣ B.T x (2^u) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [B.red, he, B.zero]
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hr.le), Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hu)]
    have hfin := (B.zero (B.T x y - 1) (B.T x (2^u))).2
      (dvd_trans (pow_dvd_pow 2 ht'') hin)
    rw [Nat.sub_add_cancel htp, ← B.ld, ht, ← Nat.sub_add_cancel xp, B.zero] at hfin
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1
      (Nat.le_of_dvd (by positivity) hfin)


set_option maxHeartbeats 1200000 in
private lemma fShift (h : ℕ) (hn : B.Narrow h) (i : ℕ) (hi : i < 2^(h+1)) :
    B.T (2^(h+h+1) - 2^h + 1) i = 2^h * i := by
  have hp : 0 < (2:ℕ)^h := by positivity
  have hh : 0 < (2:ℕ)^(h+1) := by positivity
  have he : (2:ℕ)^(h+h+1) = 2^h * 2^(h+1) := by rw [← pow_add, Nat.add_assoc]
  let a := 2^(h+h+1) - 2^h
  have ha : a = 2^h * (2^(h+1)-1) := by dsimp [a]; rw [he, Nat.mul_sub, mul_one]
  have hb : B.e a ≤ h+1 := by
    apply B.fBound a h _ (by rw [ha]; exact dvd_mul_right _ _)
    have hm := Nat.mul_lt_mul_of_pos_left
      (show 2^(h+1)-1+1 < (2:ℕ)^(h+1+1) by rw [pow_succ _ (h+1)]; omega) hp
    rw [Nat.mul_add, mul_one] at hm
    rw [ha]; omega
  change B.T (a+1) i = 2^h*i
  refine Nat.decreasingInduction (n := 2^(h+1)-1) (motive := fun j _ => B.T (a+1) j = 2^h * j) ?_ ?_ (m := i) (by omega)
  · intro j hj ih
    rw [B.step a j, ih]
    have hle : 2^h*(j+1) ≤ a := by
      rw [ha]
      exact Nat.mul_le_mul_left _ hj
    have hlo : 2^h ≤ 2^h*(j+1) := by rw [Nat.mul_succ]; omega
    have hbound : 2^h*(j+1) ≤ 2^(h+h+1) := hle.trans (Nat.sub_le _ _)
    have hstep (t : ℕ) (h1 : 2^h*(j+1) - 2^h < t) (h2 : t < 2^h*(j+1)) :
        B.e (t-1) ≤ h := by
      apply hn t (h2.trans_le hle)
      rintro ⟨b,rfl⟩
      rw [Nat.mul_succ, Nat.add_sub_cancel] at h1
      have hi1 := (Nat.mul_lt_mul_left hp).1 h1
      have hi2 := (Nat.mul_lt_mul_left hp).1 h2
      omega
    have hw := B.fWalk (2^h*(j+1)) h (h+h+1) hlo hbound (dvd_mul_right _ _) hstep
    change B.T (2^h*(j+1)) (2^(h+h+1)-2^h) = _
    rw [hw, Nat.mul_succ, Nat.add_sub_cancel]
  · rw [B.fLast a _ (by rw [Nat.sub_add_cancel hh]; exact pow_dvd_pow 2 hb)]
    exact ha

set_option maxHeartbeats 1200000 in
private lemma fReach (k : ℕ) : B.Reach (2^k) := by
  induction k with
  | zero =>
    intro r hr hr'
    simp at hr'; omega
  | succ k ih =>
    let h := 2^k
    have hp : 0 < h := by dsimp [h]; positivity
    have hp' : 1 < (2:ℕ)^h := one_lt_pow₀ (by decide) (by omega)
    have hn := B.fNarrow h hp ih
    have hs := B.fShift h hn
    rw [pow_succ, Nat.mul_two]
    change B.Reach (h+h)
    intro r hr hr'
    have h2 : (2:ℕ)^(h+h+1) = 2^h * 2^(h+1) := by rw [← pow_add, Nat.add_assoc]
    by_cases hl : r ≤ h
    · have ha : (2:ℕ)^h ≤ 2^(h+h+1) := Nat.pow_le_pow_right (by decide) (by omega)
      refine ⟨2^(h+h+1)-2^h+1,h,by omega,?_,hl,?_⟩
      · intro hd
        have hm : 2^r ∣ 2^(h+h+1) - 2^h :=
          Nat.dvd_sub (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ hl)
        have h1 : 2^r ∣ 1 := (Nat.dvd_add_right hm).1 hd
        have hle := Nat.le_of_dvd (by decide : 0 < 1) h1
        have hlo : 1 < (2:ℕ)^r := one_lt_pow₀ (by decide) (by omega)
        omega
      · rw [hs _ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).2 (by omega)),
          ← pow_add]
    · obtain ⟨y,u,hy,hd,hu,ht⟩ := ih (r-h) (by omega) (by omega)
      change y < 2^(h+1) at hy
      have hus : u < h := by
        by_contra! hc
        have hyp : 0 < y := Nat.pos_of_ne_zero (fun hy0 => hd (by rw [hy0]; simp))
        have he : B.e (y-1) ≤ h := by
          have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1
            ((B.bound (y-1)).trans_lt (show y-1+1 < 2^(h+1) by omega))
          omega
        have hz := (B.zero (y-1) (2^u)).2 (pow_dvd_pow 2 (he.trans hc))
        rw [Nat.sub_add_cancel hyp, ht] at hz; exact (Nat.two_pow_pos h).ne' hz
      refine ⟨2^h*y,h+u,?_,?_,by omega,?_⟩
      · rw [h2]
        exact Nat.mul_lt_mul_of_pos_left hy (by positivity)
      · intro hc
        have hpow : (2:ℕ)^r = 2^h*2^(r-h) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hpow] at hc
        exact hd (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^h) hc)
      · rw [pow_add, ← hs y hy, ← hs (2^u)
          ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).2 (by omega)),
          ← B.ld, ht, hs (2^h)
          ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).2 (by omega)), ← pow_add]

set_option maxHeartbeats 1200000 in
theorem small (k a : ℕ) (ha : a < 2^(2^k+2^k)) (hr : a % 2^(2^k) + 1 < 2^(2^k)) :
    B.e a ≤ 2^k := by
  let w : ℕ := 2^k
  have hp : 0 < w := by dsimp [w]; positivity
  have hb : (2:ℕ)^w < 2^(w+w) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).2 (by omega)
  change a < 2^(w+w) at ha
  change a % 2^w + 1 < 2^w at hr
  have ht : a+1 < 2^(w+w+1)-2^w := by rw [pow_succ]; omega
  have hd : ¬ 2^w ∣ a+1 := by
    intro hc
    have := Nat.mod_eq_zero_of_dvd hc
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2^w by omega), Nat.mod_eq_of_lt hr] at this
    omega
  exact B.fNarrow w hp (B.fReach k) _ ht hd

end Laver

-- power
namespace Laver
variable (B : Laver)

set_option maxHeartbeats 1200000 in
private lemma pClass (n y : ℕ) (hy : y < 2^n) (hs : B.T y y = 0) :
    y = 0 ∨ ∃ j : ℕ, y = 2^j := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero] at hy
    exact .inl (by omega)
  | succ n ih =>
    by_cases hb : y < 2^n
    · exact ih y hb hs
    have hm : y % 2^n = y-2^n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt]
      rw [pow_succ] at hy
      omega
    have hred := B.red y y n
    rw [hs, Nat.zero_mod] at hred
    rcases ih _ (Nat.mod_lt y (by positivity)) hred.symm with hz | ⟨t, ht⟩
    · exact .inr ⟨n, by omega⟩
    have hn : t < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1
      (by rw [← ht]; exact Nat.mod_lt y (by positivity))
    have he : y = 2^n + 2^t := by omega
    have hp : 0 < 2^t := by positivity
    have hpp : 0 < 2^n := by positivity
    have hdy : 2^t ∣ y := he.symm ▸ dvd_add (pow_dvd_pow 2 hn.le) (dvd_refl _)
    have hstep : ∀ z, y-2^t < z → z < y → B.e (z-1) ≤ t := by
      intro z hz hzy
      have hd := B.double (z-1) n (by omega)
      have hzmod : (z-1) % 2^n = z-1-2^n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt]
        rw [pow_succ] at hy
        omega
      have hlow : (z-1)%2^n + 1 < 2^t := by omega
      have ht' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1
        ((B.bound ((z-1)%2^n)).trans_lt hlow)
      omega
    have hs' : 2^B.e (y-1) ∣ y := by
      rw [← B.zero, Nat.sub_add_cancel (by omega), hs]
    have hlt : B.e (y-1) ≤ t := by
      by_contra! hh
      have hh' : 2^(t+1) ∣ y := dvd_trans (pow_dvd_pow 2 hh) hs'
      rw [he] at hh'
      have hb' := (Nat.dvd_add_right (pow_dvd_pow 2 hn)).mp hh'
      exact (Nat.not_succ_le_self t)
        ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hb')
    have hz : B.T y (2^t) = 0 := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ y by omega)] using (B.vanish (y-1) t).mpr hlt
    have hwalk : ∀ i, i ≤ 2^t → B.T y (2^t-i) = if i = 0 then 0 else y-i := by
      intro i hi
      induction i with
      | zero => simpa using hz
      | succ i ih =>
        have hw := B.step (y-1) (2^t-(i+1))
        rw [Nat.sub_add_cancel (show 1 ≤ y by omega), show 2^t-(i+1)+1 = 2^t-i by omega,
          ih (by omega)] at hw
        rw [hw, if_neg (Nat.succ_ne_zero _)]
        by_cases hi0 : i = 0
        · simp [hi0, B.left]
        rw [if_neg hi0]
        have hdiv := dvd_trans (pow_dvd_pow 2 (hstep (y-i) (by omega) (by omega))) hdy
        have hs0 := (B.zero (y-i-1) y).mpr hdiv
        have hs1 := B.step (y-i-1) (y-1)
        rw [Nat.sub_add_cancel (show 1 ≤ y by omega), hs0, B.left,
          Nat.sub_add_cancel (show 1 ≤ y-i by omega)] at hs1
        rw [hs1]
        omega
    have hw := hwalk (2^t) le_rfl
    rw [Nat.sub_self, B.right, if_neg hp.ne'] at hw
    omega

theorem power (x i : ℕ) : B.T x (2^i) = 0 ∨ ∃ j : ℕ, B.T x (2^i) = 2^j := by
  have hs : B.T (2^i) (2^i) = 0 := by
    have hp : 0 < 2^i := by positivity
    have h := B.red (2^i) (2^i) i
    rwa [Nat.mod_eq_of_lt (B.lt _ _ hp), Nat.mod_self, B.left] at h
  by_cases hx : x = 0
  · exact Or.inr ⟨i, by rw [hx, B.left]⟩
  exact B.pClass x _ ((B.lt x (2^i) (by omega)).trans (x.lt_two_pow_self))
    (by rw [← B.ld, hs, B.right])

end Laver

-- gap
namespace Laver
variable (B : Laver)

set_option maxHeartbeats 1200000 in
private lemma fPow (j i : ℕ) : B.T (2^j) i = i % 2^j := by
  have hr := B.red (2^j) i j
  rw [Nat.mod_eq_of_lt (B.lt _ _ (by positivity)), Nat.mod_self, B.left] at hr
  exact hr

set_option maxHeartbeats 1200000 in
private lemma fTwo (j : ℕ) : ∃ z, B.T z 1 = 2^j ∧ B.T z 2 = 2^(j+1) := by
  let q := 2^(j+1) + 2^j
  have hp : 0 < (2:ℕ)^j := by positivity
  have he : (2:ℕ)^(j+1) = 2^j*2 := pow_succ _ _
  have he' : (2:ℕ)^(j+1+1) = 2^(j+1)*2 := pow_succ _ _
  have hq : q = 2^(j+1)+2^j := rfl
  have h1 : 2^j ∣ q := dvd_add (pow_dvd_pow 2 (by omega)) (dvd_refl _)
  have h2 : q < 2^(j+1+1) := by omega
  have h3 (t : ℕ) (ht : q - 2^j < t) (ht' : t < q) : B.e (t-1) ≤ j := by
    have hd := B.double (t-1) (j+1) (by omega)
    have hm : (t-1) % 2^(j+1) = t - 1 - 2^(j+1) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hl := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1
      ((B.bound ((t-1) % 2^(j+1))).trans_lt (show (t-1) % 2^(j+1)+1 < 2^j by omega))
    omega
  have hw := B.fWalk q j (j+1+1) (by omega) h2.le h1 h3
  rw [show 2^(j+1+1)-2^j = q by omega, show q-2^j = 2^(j+1) by omega] at hw
  let b := 2^(j+1+1)-4
  have hb : b + 3 = 2^(j+1+1) - 1 := by dsimp [b]; omega
  have h4 : B.T (q+1) (b+3) = q := by rw [hb]; exact B.top q _ h2
  have h5 : B.T (q+1) (b+2) = 2^(j+1) := by rw [B.step, h4, hw]
  have h6 : B.T (q+1) (b+1) = 2^j := by
    rw [B.step, h5, B.fPow, hq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega)]
  have h7 : B.T (q+1) b = 0 := by rw [B.step, h6, B.fPow, Nat.mod_eq_zero_of_dvd h1]
  have heq (i : ℕ) : B.T (q+1) (b+i) = B.T (q+1) i := by
    rw [B.per q (b+i), B.per q i, Nat.add_mod, Nat.mod_eq_zero_of_dvd ((B.zero q b).1 h7),
      zero_add, Nat.mod_mod]
  exact ⟨q+1, (heq 1).symm.trans h6, (heq 2).symm.trans h5⟩

set_option maxHeartbeats 1200000 in
private lemma fPowerInc (x a b j k : ℕ) (hab : a < b)
    (h1 : B.T x (2^a) = 2^j) (h2 : B.T x (2^b) = 2^k) : j < k := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1
  rw [← h1, ← h2]
  have hp : (2:ℕ)^a < 2^b := Nat.pow_lt_pow_right (by decide) hab
  cases x with
  | zero => rw [B.left, B.left]; exact hp
  | succ t =>
    have hh : b < B.e t := by
      by_contra! hc
      rw [(B.vanish t b).2 hc] at h2
      exact (by positivity : 0 < (2:ℕ)^k).ne h2
    exact B.inc t _ _ hp (Nat.pow_lt_pow_right (by decide) hh)

set_option maxHeartbeats 1200000 in
private lemma fPowerGap (x b j k : ℕ)
    (h1 : B.T x 1 = 2^j) (h2 : B.T x (2^b) = 2^k) : j + b ≤ k := by
  induction b generalizing k with
  | zero =>
    rw [pow_zero, h1] at h2
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 h2.le
  | succ b ih =>
    have hp : B.T x (2^b) ≠ 0 := by
      cases x with
      | zero => rw [B.left]; positivity
      | succ t =>
        intro hz
        have hh := (B.vanish _ _).1 hz
        rw [(B.vanish t _).2 (by omega)] at h2
        exact (by positivity : 0 < (2:ℕ)^k).ne h2
    obtain ⟨l,hl⟩ := (B.power x b).resolve_left hp
    have := B.fPowerInc x b (b+1) l k (by omega) hl h2
    specialize ih l hl
    omega

set_option maxHeartbeats 1200000 in
theorem gap (w a : ℕ) (hw : 4 ≤ w) (he : 2 ∣ w) (ha : a < 2^(w+w))
    (hr : a % 16 = 1) : B.e a ≤ w/2 := by
  by_cases hg : B.e a ≤ 1
  · omega
  have hred (i : ℕ) : B.T (a+1) i % 16 = i % 2 := by
    change B.T (a+1) i % 2^4 = _
    rw [B.rowred, show a % 2^4 = 1 from hr]
    exact B.fPow 1 i
  have h1 : B.T (a+1) 1 = 1 := by
    have h := hred 1
    obtain ⟨j,hj⟩ := (B.power (a+1) 0).resolve_left (by rw [pow_zero]; omega)
    rw [pow_zero] at hj
    by_cases hz : j = 0
    · simp [hz] at hj; exact hj
    have hd := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (show 1 ≤ j by omega))
    rw [hj] at h
    have hm := Nat.mod_mod_of_dvd (2^j) (by decide : 2 ∣ 16)
    rw [h, show (2:ℕ)^j % 2 = 0 from hd] at hm
    contradiction
  obtain ⟨r,hr'⟩ := (B.power (a+1) 1).resolve_left (by rw [B.vanish]; omega)
  rw [pow_one] at hr'
  have hr4 : 4 ≤ r := by
    by_contra! hs
    have h := hred 2
    rw [hr', Nat.mod_eq_of_lt (show 2^r < 16 from Nat.pow_lt_pow_right (by decide : 1 < 2) hs)] at h
    have : 0 < (2:ℕ)^r := by positivity
    omega
  have heq (i : ℕ) (hi : i < B.e a) : ∃ j : ℕ, B.T (a+1) (2^i) = 2^j ∧ 4*i ≤ j := by
    induction i with
    | zero => exact ⟨0,by simpa using h1, by omega⟩
    | succ i ih =>
      obtain ⟨j,hj,hj'⟩ := ih (by omega)
      obtain ⟨k,hk⟩ := (B.power (a+1) (i+1)).resolve_left (by rw [B.vanish]; omega)
      obtain ⟨z,hz,hz'⟩ := B.fTwo i
      have hh := B.fPowerGap (B.T (a+1) z) r j k
        (by simpa only [B.ld, h1] using (show B.T (a+1) (B.T z 1) = 2^j by rw [hz,hj])) (by rw [← hr', ← B.ld, hz', hk])
      exact ⟨k,hk,by omega⟩
  obtain ⟨j,hj,hj'⟩ := heq (B.e a-1) (by omega)
  have hl := B.lt (a+1) (2^(B.e a-1)) (by omega)
  rw [hj] at hl
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (hl.trans_le ha)
  omega

end Laver

-- pad

namespace Laver

set_option maxHeartbeats 1200000 in
theorem pad (B : Laver) (L : ℕ) (ih : B.Full L) (s x k : ℕ)
    (hd : 2^k ∣ s) (hx : 2^s ∣ x) (he : B.e x ≤ 2^k)
    (hl : x + (2^s-1) < L) (i : ℕ) :
    B.T (x+2^s) (2^s*i) = B.T (x+1) i := by
  induction s using Nat.strong_induction_on generalizing x k i with
  | h s recHyp =>
    by_cases h0 : s = 0
    · simp [h0]
    obtain ⟨u, hu⟩ := hd
    have hu0 : u ≠ 0 := by intro heq; rw [heq, mul_zero] at hu; contradiction
    obtain ⟨t, _, ⟨m, rfl⟩, ht⟩ := Nat.exists_eq_two_pow_mul_odd hu0
    let w := 2^(k+t)
    let r := 2^(k+t+1)*m
    have hs : s = r+w := by
      rw [hu, ht]
      unfold r w
      rw [pow_succ, pow_add]; ring
    have hw : 0 < w := by unfold w; positivity
    have hr : r < s := by omega
    have hwx : B.e x ≤ w := he.trans (Nat.pow_le_pow_right (by decide) (by omega : k ≤ k+t))
    have hwdiv : w ∣ r := dvd_trans (pow_dvd_pow 2 (by omega : k+t ≤ k+t+1))
      (dvd_mul_right _ _)
    have hx' : 2^(r+w) ∣ x := by rw [← hs]; exact hx
    let z := x + 2^r*(2^w-1)
    have hz : z + 2^r = x + 2^s := by
      unfold z
      rw [add_assoc, ← Nat.mul_succ, show Nat.succ (2^w-1) = 2^w by exact Nat.sub_add_cancel (Nat.two_pow_pos w),
        ← pow_add, ← hs]
    have hpr : 0 < 2^r := by positivity
    have hps : 0 < 2^s := by positivity
    have hzL : z < L := by omega
    obtain ⟨hez, htz⟩ := ih (k+t) r x hwdiv hx' hwx hzL
    have hzd : 2^r ∣ z := dvd_add (dvd_trans (pow_dvd_pow 2 hr.le) hx) (dvd_mul_right _ _)
    have hez' : B.e z ≤ 2^(k+t+1) := by
      rw [pow_succ, mul_two]
      exact hez.trans (Nat.add_le_add_left hwx _)
    have hp := recHyp r hr z (k+t+1) (dvd_mul_right _ _) hzd hez' (by omega) (2^w*i)
    rw [hz, ← mul_assoc, ← pow_add, ← hs] at hp
    exact hp.trans (htz i)

end Laver

namespace Laver

set_option maxHeartbeats 1200000 in
theorem cross (B : Laver) (L : ℕ) (ih : B.Full L) (k s x i : ℕ)
    (hs : 2^k ∣ s) (hx : 2^(s+2^k) ∣ x) (he : B.e x ≤ 2^k)
    (hl : B.T (x+1) i ≤ L) :
    B.T (B.T (x+1) i) (x + 2^s*(2^(2^k)-1)) =
    B.T (B.T (x+1) i) x + 2^s*(2^(2^k)-1) := by
  let w := 2^k
  let D := 2^(s+w)
  let A := 2^s*(2^w-1)
  have hA : A < D := by
    unfold A D
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (by have := Nat.two_pow_pos w; omega)
      (Nat.two_pow_pos s)
  generalize hz : B.T (x+1) i = z at hl ⊢
  change B.T z (x+A) = B.T z x + A
  induction z using Nat.strong_induction_on generalizing x with
  | h z recHyp =>
    by_cases h0 : z = 0
    · simp [h0, B.left]
    have hp : 0 < z := by omega
    let M := z.log2
    have hm : 2^M ≤ z := Nat.log2_self_le h0
    have hm' : z < 2^(M+1) := Nat.lt_log2_self
    have hzD : D ∣ z := by rw [← hz]; exact B.alig hx i
    have hDM : D ∣ 2^M := pow_dvd_pow 2 ((Nat.le_log2 h0).2 (Nat.le_of_dvd hp hzD))
    have hxm : D ∣ x % 2^M := (Nat.dvd_mod_iff hDM).mpr hx
    have hxm' : x % 2^M + A < 2^M := by
      have := divGap hxm hDM (Nat.mod_lt _ (Nat.two_pow_pos M))
      omega
    have hcut : (x+A) % 2^M = x % 2^M + A := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hxm']
    have hzm : z % 2^M < z := (Nat.mod_lt _ (Nat.two_pow_pos M)).trans_le hm
    have hred : B.T (x % 2^M+1) i = z % 2^M := by rw [← B.rowred, hz]
    have hloop := recHyp (z % 2^M) hzm (x % 2^M) hxm ((B.mono _ _).trans he)
      hred (hzm.le.trans hl)
    let v := B.T z (x+A)
    let y := v - A
    have hv : v < z := B.lt _ _ hp
    have hvD : v % D = A := by
      unfold v D
      rw [B.red, Nat.mod_eq_zero_of_dvd hzD, B.left, ← Nat.mod_add_mod,
          Nat.mod_eq_zero_of_dvd hx, zero_add, Nat.mod_eq_of_lt hA]
    have hvA : A ≤ v := hvD ▸ Nat.mod_le v D
    have hyv : y + A = v := Nat.sub_add_cancel hvA
    have hyD : D ∣ y := by
      unfold y
      rw [← hvD]
      exact Nat.dvd_sub_mod _
    have hym : y % 2^M = B.T z x % 2^M := by
      have hvm : v % 2^M = B.T z x % 2^M + A := by
        unfold v
        rw [B.red, hcut, hloop, B.red z x]
      exact Nat.ModEq.add_right_cancel' A (show y+A ≡ B.T z x+A [MOD 2^M] by
        unfold Nat.ModEq
        rw [hyv, ← Nat.mod_add_mod (B.T z x), ← hvm, Nat.mod_mod])
    have hy : B.e y ≤ w := by
      have hdb := B.double y M (by unfold y; omega)
      rw [hym] at hdb
      have hmo := B.mono (B.T z x) M
      have hsm : B.e (B.T z x) < B.e x := by
        let j := i % 2^B.e x
        have hj : B.T (x+1) j = z := (B.per x i).symm.trans hz
        have hj0 : j ≠ 0 := by
          intro hj0
          rw [hj0, B.right] at hj
          exact h0 hj.symm
        have hjb : j < 2^B.e x := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hj1 : j-1+1 = j := by omega
        have hstep := B.step x (j-1)
        rw [hj1, hj] at hstep
        rw [← hstep]
        exact B.lessE (by omega)
      omega
    let j := 2^(M+1)-1
    have h1 : B.T (y+A+1) (2^w*j) = y :=
      ((ih k s y hs hyD hy (by change y + A < L; omega)).2 j).trans
        (B.top y (M+1) (by unfold y; omega))
    have h2 : B.T (x+A+1) (2^w*j) % 2^M = x % 2^M := by
      rw [B.rowred, hcut]
      exact ((ih k s (x % 2^M) hs hxm ((B.mono _ _).trans he)
        (hxm'.trans_le (hm.trans hl))).2 j).trans
          (B.top _ (M+1) (by omega))
    have h3 : y = B.T z x := by
      rw [hyv] at h1
      unfold v at h1
      rw [← B.act] at h1
      exact h1.symm.trans ((B.colmod hp hm' _).trans
        ((congrArg (B.T z) h2).trans (B.colmod hp hm' x).symm))
    exact hyv.symm.trans (congrArg (· + A) h3)

end Laver

-- block
namespace Laver
variable (B : Laver)

/-- Insert a block below a compressed row. -/
def ins (w s x i : ℕ) := B.T (x+1) (i / 2^w) + 2^s*(i % 2^w)

lemma splitIns (w s x i j : ℕ) (hj : j < 2^w) :
    B.ins w s x (2^w*i+j) = B.T (x+1) i + 2^s*j := by
  unfold ins
  rw [Nat.mul_add_div (by positivity : 0 < 2^w), Nat.div_eq_of_lt hj, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

lemma insMono {w s x i j : ℕ} (hx : 2^(s+w) ∣ x)
    (h : i ≤ j) (hj : j < 2^(w+B.e x)) : B.ins w s x i ≤ B.ins w s x j := by
  have pp : 0 < 2^w := by positivity
  have hi : i / 2^w ≤ j / 2^w := Nat.div_le_div_right h
  unfold ins
  rcases hi.eq_or_lt with he|hl
  · have h1 := Nat.mod_add_div i (2^w)
    have h2 := Nat.mod_add_div j (2^w)
    rw [he] at h1 ⊢
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  · rw [pow_add] at hj
    have u := divGap (B.alig hx _) (B.alig hx _)
      (B.inc x _ _ hl ((Nat.div_lt_iff_lt_mul pp).mpr (by rwa [mul_comm])))
    rw [pow_add] at u
    have v := Nat.mul_le_mul_left (2^s) (Nat.mod_lt i pp).le
    omega

lemma endIns (w s x : ℕ) :
    B.ins w s x (2^(w+B.e x)-1) = x + 2^s*(2^w-1) := by
  have hp := Nat.two_pow_pos w
  have hq := Nat.two_pow_pos (B.e x)
  have he : 2^(w+B.e x)-1 = 2^w*(2^B.e x-1)+(2^w-1) := by
    rw [pow_add,Nat.mul_sub,mul_one]
    have := Nat.mul_le_mul_left (2^w) hq
    omega
  rw [he,B.splitIns _ _ _ _ _ (by omega), B.last]

def Rows (L : ℕ) : Prop := ∀ k s x a : ℕ, let w := 2^k
  w ∣ s → 2^(s+w) ∣ x → B.e x ≤ w → a < 2^(w+B.e x) → B.ins w s x a < L →
  ∀ t, B.T (B.ins w s x a+1) t = B.ins w s x (B.T (a+1) t)

lemma lastRow {L : ℕ} (ih : B.Rows L) (k s x : ℕ) (hs : 2^k ∣ s)
    (hx : 2^(s+2^k) ∣ x) (he : B.e x ≤ 2^k)
    (hl : x + 2^s*(2^(2^k)-1) < L) (i : ℕ) :
    B.T (x+2^s*(2^(2^k)-1)+1) i = B.ins (2^k) s x i := by
  let n := 2^k+B.e x
  have hp := Nat.two_pow_pos n
  have hr := ih k s x (2^n-1) hs hx he (by change _ < 2^n; omega)
    (by unfold n; rwa [B.endIns]) i
  rw [Nat.sub_add_cancel hp, B.endIns] at hr
  have heq : B.T (2^n) i = i%2^n := by
    rw [B.colmod (Nat.two_pow_pos n) (Nat.pow_lt_pow_right (by decide) (by omega : n < n+1)),
      B.mask _ _ (Nat.mod_lt _ hp)]
  rw [heq] at hr
  unfold ins at *
  unfold n at hr
  rw [pow_add, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mul_right_div_self] at hr
  rw [B.per x (i/2^(2^k))]
  exact hr

set_option maxHeartbeats 1200000 in
lemma fullOf {L : ℕ} (ih : B.Rows L) : B.Full L := by
  intro k s x w hs hx he hl
  have h := B.lastRow ih k s x hs hx he hl
  have h' (i : ℕ) : B.T (x+2^s*(2^w-1)+1) (2^w*i) = B.T (x+1) i := by
    rw [h]
    change B.ins w s x _ = _
    simp [ins]
  refine ⟨?_,h'⟩
  rw [← B.vanish, pow_add,h',(B.vanish _ _).mpr le_rfl]

lemma lowCol {w s x j : ℕ} (hx : 2^(s+w) ∣ x) :
    ∃ u, B.ins w s x j = 2^s*u ∧ u%2^w = j%2^w := by
  obtain ⟨b,hb⟩ := B.alig hx (j/2^w)
  refine ⟨2^w*b+j%2^w, ?_, by rw [Nat.mul_add_mod,Nat.mod_mod]⟩
  unfold ins
  rw [hb,pow_add,mul_add,mul_assoc]

set_option maxHeartbeats 1200000 in
lemma wrap {L : ℕ} (ih : B.Rows L) (k s x r j : ℕ) (hs : 2^k ∣ s)
    (hx : 2^(s+2^k) ∣ x) (he : B.e x ≤ 2^k)
    (hp : 0 < B.T (x+1) (r+1)) (hl : B.T (x+1) (r+1) ≤ L) :
    B.T (B.T (x+1) (r+1)) (B.ins (2^k) s x j) =
    B.T (B.T (x+1) r + 2^s*(2^(2^k)-1)+1) j := by
  let w := 2^k
  let A := 2^s*(2^w-1)
  let z := B.T (x+1) (r+1)
  let M := z.log2
  have hm : 2^M ≤ z := Nat.log2_self_le hp.ne'
  have hu : z < 2^(M+1) := Nat.lt_log2_self
  have hd : 2^(s+w) ∣ 2^M := pow_dvd_pow 2
    ((Nat.le_log2 hp.ne').mpr (Nat.le_of_dvd hp (B.alig hx _)))
  have hr := (Nat.dvd_mod_iff hd).mpr hx
  have ha : A < 2^(s+w) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (by have := Nat.two_pow_pos w; omega) (by positivity)
  have hb : x%2^M + A < 2^M := by
    have := divGap hr hd (Nat.mod_lt x (Nat.two_pow_pos M))
    omega
  have hrow := B.lastRow ih k s (x%2^M) hs hr ((B.mono _ _).trans he)
    (hb.trans_le (hm.trans hl)) j
  have hc := B.cross L (B.fullOf ih) k s x (r+1) hs hx he hl
  rw [← B.step x r] at hc
  have heq : B.T z (x%2^M + A) = B.T z (x+A) := by
    rw [B.colmod hp hu (x+A), ← Nat.mod_add_mod, Nat.mod_eq_of_lt hb]
  change B.T z _ = B.T (B.T (x+1) r + A + 1) j
  rw [← hc, ← heq, ← B.act, hrow]
  unfold ins
  rw [← B.rowred, B.colmod hp hu, B.colmod hp hu (_ % _ + _), Nat.mod_add_mod]

lemma insZero (w s x : ℕ) : B.ins w s x 0 = 0 := by simp [ins,B.right]

lemma eIns {L : ℕ} (ih : B.Rows L) (k s x a : ℕ) (hs : 2^k ∣ s)
    (hx : 2^(s+2^k) ∣ x) (he : B.e x ≤ 2^k) (ha : a < 2^(2^k+B.e x))
    (hl : B.ins (2^k) s x a < L) : B.e (B.ins (2^k) s x a) ≤ B.e a := by
  rw [← B.vanish, ih k s x a hs hx he ha hl, (B.vanish a _).mpr le_rfl, B.insZero]

set_option maxHeartbeats 1200000 in
lemma insHom {L : ℕ} (ih : B.Rows L) (k s x i j : ℕ) (hs : 2^k ∣ s)
    (hx : 2^(s+2^k) ∣ x) (he : B.e x ≤ 2^k) (hi : i < 2^(2^k+B.e x))
    (hl : B.ins (2^k) s x i ≤ L) :
    B.T (B.ins (2^k) s x i) (B.ins (2^k) s x j) = B.ins (2^k) s x (B.T i j) := by
  cases i with
  | zero => rw [B.insZero, B.left,B.left]
  | succ a =>
    let r := a / 2^(2^k)
    let y := a % 2^(2^k)
    have hp := Nat.two_pow_pos (2^k)
    have hy : y < 2^(2^k) := Nat.mod_lt _ hp
    have eq : a = 2^(2^k)*r+y := (Nat.div_add_mod a _).symm
    have ha : a < 2^((2^k)+B.e x) := Nat.lt_of_succ_lt hi
    have hv : B.ins (2^k) s x a = B.T (x+1) r + 2^s*y := by
      exact rfl
    suffices B.T (B.ins (2^k) s x (a+1)) (B.ins (2^k) s x j) = B.T (B.ins (2^k) s x a+1) j ∧
        B.ins (2^k) s x a < L from this.1.trans (ih k s x a hs hx he ha this.2 j)
    by_cases ht : y+1 < 2^(2^k)
    · have hnext : B.ins (2^k) s x (a+1) = B.ins (2^k) s x a + 2^s := by
        rw [hv,eq,add_assoc,B.splitIns _ _ _ _ _ ht, mul_add,mul_one,add_assoc]
      have hb : B.ins (2^k) s x a + 2^s ≤ L := hnext ▸ hl
      have ps := Nat.two_pow_pos s
      have hm : a % 2^(2^k) + 1 < 2^(2^k) := ht
      have hn := B.small k a (ha.trans_le (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left he _))) hm
      have hb' := (B.eIns ih k s x a hs hx he ha (by omega)).trans hn
      obtain ⟨u,hu,hd⟩ := B.lowCol (j:=j) hx
      obtain ⟨v,hv',_⟩ := B.lowCol (j:=a) hx
      refine ⟨?_,by omega⟩
      rw [hnext, hu,B.pad L (B.fullOf ih) s _ k hs ⟨v,hv'⟩ hb' (by omega)]
      have hmod := congrArg (· % 2^B.e (B.ins (2^k) s x a)) hd
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hb'),Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hb')] at hmod
      rw [B.per _ u,B.per _ j,hmod]
    · have ht' : y+1 = 2^(2^k) := by omega
      have hnext : a+1 = 2^(2^k)*(r+1) := by rw [eq,add_assoc,ht',Nat.mul_succ]
      have hnext' : B.ins (2^k) s x (a+1) = B.T (x+1) (r+1) := by
        rw [hnext]; simp [ins]
      have hr : r+1 < 2^B.e x := by
        change a+1 < 2^((2^k)+B.e x) at hi
        rw [hnext,pow_add] at hi
        exact Nat.lt_of_mul_lt_mul_left hi
      have hlt := B.inc x r (r+1) (by omega) hr
      have hz := divGap (B.alig hx _) (B.alig hx _) hlt
      rw [pow_add] at hz
      have hm := Nat.mul_lt_mul_of_pos_left hy (Nat.two_pow_pos s)
      have hle : B.T (x+1) (r+1) ≤ L := hnext' ▸ hl
      rw [hnext',hv]
      refine ⟨?_,by omega⟩
      rw [show y = 2^(2^k)-1 by omega]
      exact B.wrap ih k s x r j hs hx he (by omega) hle

lemma rows (L : ℕ) : B.Rows L := by
  induction L with
  | zero => intro k s x a w _ _ _ _ h; omega
  | succ L ih =>
    intro k s x a w hs hx he ha hl t
    apply B.transfer (B.ins w s x) a (B.insZero w s x) _ t
    intro i hi
    exact B.insHom ih k s x i a hs hx he (hi.trans_lt ha)
      ((B.insMono hx hi ha).trans (Nat.le_of_lt_succ hl))
end Laver

-- good
open Filter MeasureTheory
open scoped ENNReal

def Good (x : ℕ → ℕ) (k : ℕ) : Prop :=
  let w := 2^k
  (∀ i : ℕ, i < 2*(k+2) → x ((2*k+i)*(w/2)+w/2) / 2^((2*k+i)*(w/2)) + 1 < 2^(w/2)) ∧
  (∃ i : ℕ, i < k+2 ∧ x ((k+i)*w+w) / 2^((k+i)*w) % 16 = 1)


-- det

namespace DetBlocks

def headPart (z s : ℕ) : ℕ := 2^s * (z / 2^s)

lemma down {P : ℕ → Prop} {a b : ℕ} (hab : a ≤ b) (ht : P b)
    (hs : ∀ j, a ≤ j → j < b → P (j+1) → P j) : P a := by
  induction hab with
  | refl => exact ht
  | @step b h ih =>
    exact ih (hs b h (by omega) ht) (fun j hj hl => hs j hj (by omega))

variable (e : ℕ → ℕ)
    (block : ∀ (k s x y : ℕ), let w := 2^k
      w ∣ s → 2^(s+w) ∣ x → e x ≤ w → y < 2^w →
      e (x + 2^s*y) ≤ w+w ∧ (y+1 < 2^w → e (x + 2^s*y) ≤ w) ∧
      (4 ≤ w → y%16=1 → e (x + 2^s*y) ≤ w/2))
    (x : ℕ → ℕ) (hx : ∀ n m : ℕ, n ≤ m → x m % 2^n = x n)

include block hx

lemma cut (N s w k : ℕ) (hw : w = 2^k) (hs : w ∣ s) (ht : s+w ≤ N)
    (hb : e (headPart (x N) (s+w)) ≤ w) :
    e (headPart (x N) s) ≤ w+w ∧
    (x (s+w) / 2^s + 1 < 2^w → e (headPart (x N) s) ≤ w) ∧
    (4 ≤ w → x (s+w) / 2^s % 16 = 1 → e (headPart (x N) s) ≤ w/2) := by
  subst w
  have hy : x (s+2^k) / 2^s = x N / 2^s % 2^(2^k) := by
    rw [← hx _ N ht, pow_add, Nat.mod_mul_right_div_self]
  have he : headPart (x N) s =
      headPart (x N) (s+2^k) + 2^s * (x (s+2^k) / 2^s) := by
    rw [hy]
    unfold headPart
    rw [pow_add, ← Nat.div_div_eq_div_mul, mul_assoc, ← mul_add, Nat.div_add_mod]
  rw [he]
  exact block k s _ _ hs (dvd_mul_right _ _) hb
    (by rw [hy]; exact Nat.mod_lt _ (by positivity))

lemma window (N k : ℕ) (hk : 2 ≤ k) (ht : (k+1)*2^(k+1) ≤ N)
    (hg : Good x k) (hb : e (headPart (x N) ((k+1)*2^(k+1))) ≤ 2^k) :
    e (headPart (x N) (k*2^k)) ≤ 2^(k-1) := by
  let w := 2^k
  let h := 2^(k-1)
  have hw : w = h+h := by
    change 2^k = 2^(k-1)+2^(k-1)
    conv => lhs; rw [show k = k-1+1 by omega, pow_succ, mul_two]
  have h4 : 4 ≤ w := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hh : w/2 = h := by omega
  have top : (k+1)*2^(k+1) = (k+(k+2))*w := by
    rw [pow_succ]; unfold w; ring
  rw [top] at ht hb
  change (∀ i : ℕ, i < 2*(k+2) → x ((2*k+i)*(w/2)+w/2) / 2^((2*k+i)*(w/2)) + 1 < 2^(w/2)) ∧
    (∃ i : ℕ, i < k+2 ∧ x ((k+i)*w+w) / 2^((k+i)*w) % 16 = 1) at hg
  rw [hh] at hg
  obtain ⟨halves, i, hi, hit⟩ := hg
  have reach (j : ℕ) (hj : j < k+2) : (k+j)*w+w ≤ N := by
    rw [← Nat.succ_mul]
    exact le_trans (Nat.mul_le_mul_right w (by omega)) ht
  have full (j : ℕ) (hj : j < k+2) :
      x ((k+j)*w+w) / 2^((k+j)*w) + 1 < 2^w := by
    let s := (k+j)*w
    have hp := halves (2*j+1) (by omega)
    have ha : (2*k+(2*j+1))*h = s+h := by unfold s; rw [hw]; ring
    have ha' : s+h+h = s+w := by omega
    rw [ha, ha', pow_add, ← Nat.div_div_eq_div_mul] at hp
    have hl := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^h)).mp
      (show x (s+w) / 2^s / 2^h < 2^h - 1 by omega)
    change x (s+w) / 2^s + 1 < 2^w
    have ht' : 2^w = 2^h * 2^h := by rw [hw, pow_add]
    rw [ht']
    rw [Nat.sub_mul, one_mul] at hl
    have hpos : 0 < 2^h := by positivity
    exact lt_of_le_of_lt (Nat.add_le_add_left hpos _) (Nat.lt_sub_iff_add_lt.mp hl)
  have pre : e (headPart (x N) ((k+(i+1))*w)) ≤ w := by
    refine down (P := fun j => e (headPart (x N) ((k+j)*w)) ≤ w)
      (a := i+1) (b := k+2) (by omega) hb ?_
    intro j _ hj hp
    rw [← Nat.add_assoc, Nat.succ_mul] at hp
    exact (cut e block x hx N _ w k rfl (dvd_mul_left _ _) (reach j hj) hp).2.1 (full j hj)
  rw [← Nat.add_assoc, Nat.succ_mul] at pre
  have post := (cut e block x hx N _ w k rfl (dvd_mul_left _ _) (reach i hi) pre).2.2 h4 hit
  have hm (j : ℕ) : (k+j)*w = (2*k+2*j)*h := by rw [hw]; ring
  rw [hm, hh] at post
  change e (headPart (x N) (k*w)) ≤ h
  rw [show k*w = (2*k+0)*h by rw [hw]; ring]
  refine down (P := fun j => e (headPart (x N) ((2*k+j)*h)) ≤ h)
    (a := 0) (b := 2*i) (by omega) post ?_
  intro j _ hj hp
  rw [← Nat.add_assoc, Nat.succ_mul] at hp
  have hN : (2*k+j)*h+h ≤ N := by
    rw [← Nat.succ_mul]
    rw [hm] at ht
    exact le_trans (Nat.mul_le_mul_right h (by omega)) ht
  exact (cut e block x hx N _ h (k-1) rfl (dvd_mul_left _ _) hN hp).2.1
    (halves j (by omega))

end DetBlocks

open DetBlocks in
set_option maxHeartbeats 1200000 in
theorem detBound (e : ℕ → ℕ) (hz : e 0 = 0)
    (mono : ∀ x n : ℕ, e (x % 2^n) ≤ e x)
    (block : ∀ (k s x y : ℕ), let w := 2^k
      w ∣ s → 2^(s+w) ∣ x → e x ≤ w → y < 2^w →
      e (x + 2^s*y) ≤ w+w ∧ (y+1 < 2^w → e (x + 2^s*y) ≤ w) ∧
      (4 ≤ w → y%16=1 → e (x + 2^s*y) ≤ w/2))
    (x : ℕ → ℕ) (hx : ∀ n m : ℕ, n ≤ m → x m % 2^n = x n)
    (hg : ∀ᶠ k : ℕ in Filter.atTop, Good x k) : ¬ (∀ m : ℕ, ∃ n : ℕ, m < e (x n)) := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 hg
  let k := 2^(a+2)
  have hk : a+2 < k := (a+2).lt_two_pow_self
  let W := k*2^k
  have hw : W = 2^(a+2+k) := by rw [pow_add]
  intro h
  obtain ⟨n, hn⟩ := h (W+W)
  let b := n+k
  let N := b*2^b
  have hb : b ≤ N := Nat.le_mul_of_pos_right _ (by positivity)
  have hb' : k ≤ b := by unfold b; omega
  have hN : n ≤ N := by unfold b at hb; omega
  have hr : x N < 2^N := by
    rw [← hx N N le_rfl]; exact Nat.mod_lt _ (by positivity)
  have hr' : headPart (x N) N = 0 := by simp [headPart, Nat.div_eq_of_lt hr]
  have hsmall : e (headPart (x N) W) ≤ 2^(k-1) := by
    refine down (P := fun j => e (headPart (x N) (j*2^j)) ≤ 2^(j-1))
      (a := k) (b := b) hb' ?_ ?_
    · change e (headPart (x N) N) ≤ _
      rw [hr', hz]; exact Nat.zero_le _
    · intro j hj hjb hp
      rw [Nat.add_sub_cancel] at hp
      have htop : (j+1)*2^(j+1) ≤ N :=
        Nat.mul_le_mul hjb (Nat.pow_le_pow_right (by decide) hjb)
      exact window e block x hx N j (by omega) htop (ha j (by omega)) hp
  have hwN : W ≤ N := Nat.mul_le_mul hb' (Nat.pow_le_pow_right (by decide) hb')
  have hlim : e (headPart (x N) (0+W)) ≤ W := by
    rw [zero_add]
    exact hsmall.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le k 1)).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  have ht := (cut e block x hx N 0 W (a+2+k) hw (dvd_zero _) (by omega) hlim).1
  simp only [headPart, pow_zero, Nat.div_one, one_mul] at ht
  have ht' := mono (x N) n
  rw [hx n N hN] at ht'
  exact (not_lt_of_ge (ht'.trans ht)) hn

-- prob
namespace LaverProb
open Filter MeasureTheory
open scoped ENNReal

def Chain (x : ℕ → ℕ) := ∀ n m : ℕ, n ≤ m → x m % 2^n = x n

set_option maxHeartbeats 1200000 in
lemma small {x : ℕ → ℕ} (h : Chain x) (n : ℕ) : x n < 2^n :=
  (h n n le_rfl) ▸ Nat.mod_lt (x n) (show 0 < 2^n by positivity)

lemma digitLt {x : ℕ → ℕ} (h : Chain x) (s d : ℕ) : x (s+d) / 2^s < 2^d := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_add]
  exact small h _

variable (μ : Measure (ℕ → ℕ)) [IsProbabilityMeasure μ]
  (coh : ∀ᵐ x ∂μ, Chain x)
  (unif : ∀ n i : ℕ, i < 2^n → μ {x | x n = i} = (2:ℝ≥0∞)⁻¹ ^ n)

include coh unif in
lemma step (s d : ℕ) (B : Finset ℕ) (hB : ∀ b ∈ B, b < 2^d)
    (A D : Set (ℕ → ℕ))
    (ha : ∀ x y, Chain x → Chain y → x s = y s → x ∈ A → y ∈ A)
    (hd : ∀ x, Chain x → x ∈ D → x ∈ A ∧ x (s+d) / 2^s ∈ B) :
    μ.real D ≤ μ.real A * (B.card * (2:ℝ)⁻¹ ^ d) := by
  classical
  let I := (Finset.range (2^s)).filter fun j => ∃ x ∈ A, Chain x ∧ x s = j
  let C := fun j : ℕ => {x : ℕ → ℕ | x s = j}
  have hi : ∀ j ∈ I, j < 2^s := fun j hj =>
    Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hA : (I.card : ℝ) * (2:ℝ)⁻¹ ^ s ≤ μ.real A := by
    have hp : Set.PairwiseDisjoint (↑I) C := by
      intro i _ j _ hij
      exact Set.disjoint_left.mpr fun x h₁ h₂ => hij ((show x s = i from h₁).symm.trans h₂)
    have hm : ∀ j ∈ I, MeasurableSet (C j) := fun j _ =>
      (show Measurable (fun x : ℕ → ℕ => x s) from measurable_pi_apply s) (measurableSet_singleton j)
    calc
      _ = ∑ j ∈ I, μ.real (C j) := by
        rw [Finset.sum_congr (s₂ := I) rfl (g := fun _ => (2:ℝ)⁻¹ ^ s)
          (fun j hj => by simp [Measure.real, C, unif s j (hi j hj)])]
        simp
      _ = μ.real (⋃ j ∈ I, C j) := (measureReal_biUnion_finset hp hm).symm
      _ ≤ _ := by
        apply ENNReal.toReal_mono (measure_ne_top μ A)
        apply measure_mono_ae
        filter_upwards [coh] with x hx hmem
        obtain ⟨j, hj, he⟩ := Set.mem_iUnion₂.mp hmem
        obtain ⟨y, hy, hcy, hyj⟩ := (Finset.mem_filter.mp hj).2
        exact ha y x hcy hx (hyj.trans (show x s = j from he).symm) hy
  let F := fun j b : ℕ => {x : ℕ → ℕ | x (s+d) = j + 2^s*b}
  calc
    μ.real D ≤ μ.real (⋃ j ∈ I, ⋃ b ∈ B, F j b) := by
      apply ENNReal.toReal_mono (measure_ne_top μ _)
      apply measure_mono_ae
      filter_upwards [coh] with x hx hxD
      obtain ⟨hxA, hb⟩ := hd x hx hxD
      refine Set.mem_iUnion₂.mpr ⟨x s, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (small hx s), x, hxA, hx, rfl⟩, ?_⟩
      refine Set.mem_iUnion₂.mpr ⟨_, hb, ?_⟩
      change x (s+d) = x s + 2^s*(x (s+d)/2^s)
      simpa only [hx s (s+d) (by omega)] using (Nat.mod_add_div (x (s+d)) (2^s)).symm
    _ ≤ ∑ j ∈ I, μ.real (⋃ b ∈ B, F j b) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ I, ∑ _b ∈ B, (2:ℝ)⁻¹ ^ (s+d) := by
      refine Finset.sum_le_sum fun j hj => (measureReal_biUnion_finset_le B (F j)).trans ?_
      apply Finset.sum_le_sum
      intro b hb
      have hlt : j + 2^s*b < 2^(s+d) := by
        rw [pow_add]
        have := Nat.mul_le_mul_left (2^s) (hB b hb)
        rw [Nat.mul_succ] at this
        have := hi j hj
        omega
      simp [Measure.real, F, unif _ _ hlt]
    _ = ((I.card : ℝ) * (2:ℝ)⁻¹ ^ s) * (B.card * (2:ℝ)⁻¹ ^ d) := by
      simp only [Finset.sum_const, nsmul_eq_mul, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity)

def miss (k w t : ℕ) : Set (ℕ → ℕ) :=
  {x | ∀ i : ℕ, i < t → x ((k+i)*w+4) / 2^((k+i)*w) ≠ 1}

include coh unif in
set_option maxHeartbeats 1200000 in
lemma missBound (k w : ℕ) (hw : 4 ≤ w) (t : ℕ) :
    μ.real (miss k w t) ≤ (15/16:ℝ)^t := by
  induction t with
  | zero => simp [miss]
  | succ t ih =>
    let B := (Finset.range 16).erase 1
    have hb : ∀ b ∈ B, b < 2^4 := fun _ h =>
      Finset.mem_range.mp (Finset.mem_erase.mp h).2
    have h := step μ coh unif ((k+t)*w) 4 B hb (miss k w t) (miss k w (t+1))
    apply le_trans (h ?_ ?_)
    · have : B.card = 15 := by decide
      rw [this, pow_succ _ t]
      norm_num
      linarith
    · intro x y hx hy he hm i hi
      have hh : (k+i)*w+4 ≤ (k+t)*w := by
        have hm' := Nat.mul_le_mul_right w (show k+i+1 ≤ k+t by omega)
        rw [Nat.succ_mul] at hm'
        omega
      rw [← hy _ _ hh, ← he, hx _ _ hh]
      exact hm i hi
    · intro x hx hm
      exact ⟨fun i hi => hm i (by omega), Finset.mem_erase.mpr
        ⟨hm t (by omega), Finset.mem_range.mpr (digitLt hx _ 4)⟩⟩

def full (s d : ℕ) : Set (ℕ → ℕ) :=
  {x | ¬ x (s+d) / 2^s + 1 < 2^d}

include coh unif in
set_option maxHeartbeats 1200000 in
lemma fullBound (s d : ℕ) : μ.real (full s d) ≤ (2:ℝ)⁻¹ ^ d := by
  have hp : 0 < 2^d := by positivity
  have h := step μ coh unif s d {2^d-1} (by simp) Set.univ (full s d)
    (fun _ _ _ _ _ _ => Set.mem_univ _) (by
      intro x hx hm
      have := digitLt hx s d
      change ¬ x (s+d) / 2^s + 1 < 2^d at hm
      exact ⟨Set.mem_univ _, Finset.mem_singleton.mpr (by omega)⟩)
  simpa using h

def bad (k : ℕ) : Set (ℕ → ℕ) :=
  let w := 2^k
  (⋃ i ∈ Finset.range (2*(k+2)), full ((2*k+i)*(w/2)) (w/2)) ∪ miss k w (k+2)

set_option maxHeartbeats 1200000 in
lemma four (k : ℕ) (hk : 2 ≤ k) : 4 ≤ 2^k :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hk

lemma good_of_not_bad (x : ℕ → ℕ) (hx : Chain x) (k : ℕ) (hk : 2 ≤ k)
    (h : x ∉ bad k) : Good x k := by
  let w := 2^k
  constructor
  · intro i hi
    by_contra hn
    exact h (Or.inl (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, hn⟩))
  · by_contra hn
    apply h
    right
    intro i hi he
    apply hn
    refine ⟨i, hi, ?_⟩
    let s := (k+i)*w
    have hw : 4 ≤ w := four k hk
    change x (s+w) / 2^s % 16 = 1
    rw [← Nat.mod_mul_right_div_self, show 2^s*16 = 2^(s+4) by rw [pow_add]; rfl,
      hx _ _ (Nat.add_le_add_left hw s)]
    exact he

include coh unif in
set_option maxHeartbeats 1200000 in
lemma sumBound : Summable (fun k => μ.real (bad k)) := by
  have ha : Summable (fun k : ℕ => (k : ℝ) * (2:ℝ)⁻¹ ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖(2:ℝ)⁻¹‖ < 1 by norm_num)
  have hb := summable_geometric_of_lt_one (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (by norm_num)
  have hc := summable_geometric_of_lt_one (show 0 ≤ (15/16:ℝ) by norm_num) (by norm_num)
  have ht : Summable (fun k : ℕ => 2*((k:ℝ)+2)*(2:ℝ)⁻¹ ^ k + (15/16:ℝ)^k) := by
    apply (((ha.add (hb.mul_left 2)).mul_left 2).add hc).congr
    intro k
    ring
  apply Summable.of_norm_bounded_eventually_nat ht
  filter_upwards [eventually_ge_atTop 2] with k hk
  rw [Real.norm_of_nonneg measureReal_nonneg]
  let w := 2^k
  have hkw : k ≤ w/2 := by
    have aux : ∀ n : ℕ, 2*n ≤ 2^n := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [pow_succ]
        by_cases hz : n = 0
        · simp [hz]
        · omega
    dsimp [w]
    have := aux k
    omega
  unfold bad
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range (2*(k+2)), (2:ℝ)⁻¹ ^ k := by
        refine Finset.sum_le_sum fun i _ => (fullBound μ coh unif _ _).trans ?_
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hkw
      _ = _ := by simp
  · exact (missBound μ coh unif k w (four k hk) (k+2)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

include coh unif in
lemma aeGood : ∀ᵐ x ∂μ, ∀ᶠ k : ℕ in atTop, Good x k := by
  have hs : (∑' k, μ (bad k)) ≠ ∞ := by
    have ht := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg)
      (sumBound μ coh unif)
    have heq : (∑' k, μ (bad k)) = ∑' k, ENNReal.ofReal (μ.real (bad k)) := by
      apply tsum_congr
      intro k
      exact (ofReal_measureReal (measure_ne_top μ (bad k))).symm
    rw [heq, ← ht]
    exact ENNReal.ofReal_ne_top
  filter_upwards [coh, ae_eventually_notMem hs] with x hx h
  filter_upwards [eventually_ge_atTop 2, h] with k hk hb
  exact good_of_not_bad x hx k hk hb

end LaverProb

theorem prob (e : ℕ → ℕ) (hz : e 0 = 0) (mono : ∀ x n : ℕ, e (x % 2^n) ≤ e x)
    (block : ∀ (k s x y : ℕ), let w := 2^k; w ∣ s → 2^(s+w) ∣ x → e x ≤ w → y < 2^w →
      e (x + 2^s*y) ≤ w+w ∧ (y+1 < 2^w → e (x + 2^s*y) ≤ w) ∧
      (4 ≤ w → y%16=1 → e (x + 2^s*y) ≤ w/2))
    (μ : Measure (ℕ → ℕ)) [IsProbabilityMeasure μ]
    (coh : ∀ᵐ x ∂μ, ∀ n m : ℕ, n ≤ m → x m % 2^n = x n)
    (unif : ∀ n i : ℕ, i < 2^n → μ {x | x n = i} = (2:ℝ≥0∞)⁻¹ ^ n) :
    μ {x | ∀ m : ℕ, ∃ n : ℕ, m < e (x n)} = 0 := by
  apply compl_mem_ae_iff.mp
  filter_upwards [coh, LaverProb.aeGood μ coh unif] with x hx hg
  exact detBound e hz mono block x hx hg


-- end
namespace Laver
set_option maxHeartbeats 1200000 in
theorem blockBound (B : Laver) (k s x y : ℕ) :
    let w := 2^k
    w ∣ s → 2^(s+w) ∣ x → B.e x ≤ w → y < 2^w →
    B.e (x + 2^s*y) ≤ w+w ∧ (y+1 < 2^w → B.e (x + 2^s*y) ≤ w) ∧
    (4 ≤ w → y%16=1 → B.e (x + 2^s*y) ≤ w/2) := by
  intro w hs hx he hy
  let a := 2^w*(2^B.e x-1)+y
  have ha : a < 2^(w+B.e x) := by
    unfold a
    rw [pow_add,Nat.mul_sub,mul_one]
    have := Nat.mul_le_mul_left (2^w) (Nat.two_pow_pos (B.e x))
    omega
  have hb : a < 2^(w+w) := ha.trans_le (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left he _))
  have h := B.eIns (B.rows (B.ins w s x a+1)) k s x a hs hx he ha (Nat.lt_succ_self _)
  have hi : B.ins w s x a = x + 2^s*y := by
    unfold a
    rw [B.splitIns _ _ _ _ _ hy,B.last]
  rw [hi] at h
  have hm : a%2^w = y := by unfold a; rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hy]
  refine ⟨h.trans (B.limE hb),fun ht => h.trans (B.small k a hb (by rw [hm]; exact ht)),?_⟩
  intro hw hr
  have hk : 1 ≤ k := by
    by_contra! hk
    have : k = 0 := by omega
    simp [w,this] at hw
  have hd : 16 ∣ 2^w := pow_dvd_pow 2 hw
  exact h.trans (B.gap w a hw (pow_dvd_pow 2 hk) hb (by
    rw [← Nat.mod_mod_of_dvd a hd, hm,hr]))
end Laver

theorem OMA.solution : type_of% @OMA.S_mo_257921.main := by
  intro A μ hμ coh unif
  let B := A.enrich
  have hz : B.e 0 = 0 := Nat.eq_zero_of_le_zero (B.limE (n:=0) (by decide))
  refine measure_mono_null ?_ (prob B.e hz B.mono B.blockBound μ coh unif)
  intro x hx m
  obtain ⟨n,hm,ht⟩ := hx m
  refine ⟨n,lt_of_not_ge fun he => ht ?_⟩
  change B.T (x n + 1) _ = 0
  rw [B.zero]
  exact Nat.dvd_sub (pow_dvd_pow 2 (he.trans hm.le)) (pow_dvd_pow 2 he)

