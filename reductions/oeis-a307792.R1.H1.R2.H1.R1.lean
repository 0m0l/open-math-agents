import OMAReductions.R_oeis_a307792_R1_H1_R2
import Mathlib

/-
# Even smooth indices of triangular numbers with prescribed digit product

Credit: @William7743 with OpenAI Codex. C. O. Zizka's conjecture is recorded
at https://oeis.org/A307792. This is the even branch from @sturdy4days
after the statement by @luciusacarr and the first split by @jiyongparkphysics.

The terminal digits must be 1, 6 or 28. Removing them gives the following
three tests on products of pairs of linear forms. The identities are proved
in both directions below. These tests beyond the finite interval remain open.

The kernel checks all even indices n = 2^(u+1) * 3^v * 7^w below 10^100.
A quantitative estimate works for unbounded indices. For fixed A prime
to five, in any 10^d consecutive exponents v the triangular numbers with
index A * 3^v and no digit 0 or 5 occur at most 20 * 8^d + 3*d times.
The argument separates powers of 5 dividing 2*n+1 to control collisions.
-/

namespace OMA.R_oeis_a307792_R1_H1_R2_H1_R1

/-- Terminal digit 1. -/
def H1 : Prop :=
  ∀ a : ℕ, 10^98 ≤ a →
    (Nat.digits 10 ((5*a+2)*(4*a+1))).prod ≠ 20*a+6 ∧
    (Nat.digits 10 ((a+1)*(20*a+17))).prod ≠ 20*a+18

/-- Terminal digit 6. -/
def H2 : Prop :=
  ∀ a : ℕ, 10^98 ≤ a →
    (Nat.digits 10 (3*(20*a+11)*(3*a+2))).prod ≠ 10*a+6 ∧
    (Nat.digits 10 (3*(4*a+3)*(15*a+13))).prod ≠ 10*a+8

/-- The critical residue at 5. The final two digits are 28. -/
def H3 : Prop :=
  ∀ a : ℕ, 10^98 ≤ a →
    (Nat.digits 10 ((2*a+1)*(16*a+5))).prod ≠ 5*a+2

namespace DecimalSieve

theorem five_lift (d n : ℕ) (h : 5^(d+1) ∣ 81^n - 1) : 5^d ∣ n := by
  have h0 : emultiplicity 5 (81-1 : ℕ) = (1 : ENat) :=
    emultiplicity_eq_of_dvd_of_not_dvd (k:=1) (by decide) (by decide)
  have hh := Nat.emultiplicity_pow_sub_pow (by decide : Nat.Prime 5)
    (by decide : Odd 5) (by decide : 5 ∣ 81-1) (by decide : ¬5 ∣ 81) n
  rw [one_pow,h0] at hh
  have le := pow_dvd_iff_le_emultiplicity.mp h
  rw [hh,Nat.cast_add,Nat.cast_one,add_comm (d:ENat)] at le
  exact pow_dvd_iff_le_emultiplicity.mpr ((ENat.add_le_add_iff_left (by simp : (1:ENat) ≠ ⊤)).mp le)

theorem exp_injective (A d v w : ℕ) (hu : Nat.Coprime 5 A)
    (h : A * 3^v ≡ A * 3^w [MOD 5^(d+1)]) : v ≡ w [MOD 5^d] := by
  have h3 := Nat.ModEq.cancel_left_of_coprime (hu.pow_left (d+1)) h
  have h₈₁ : 81^v ≡ 81^w [MOD 5^(d+1)] := by
    rw [show 81 = 3^4 by decide,pow_right_comm 3 4 v,pow_right_comm 3 4 w]
    exact h3.pow 4
  suffices aux : ∀ i j : ℕ, i ≤ j → 81^i ≡ 81^j [MOD 5^(d+1)] → i ≡ j [MOD 5^d] by
    rcases le_total v w with l|l
    · exact aux _ _ l h₈₁
    · exact (aux _ _ l h₈₁.symm).symm
  intro i j hij eq
  have e : 1 ≡ 81^(j-i) [MOD 5^(d+1)] := by
    apply Nat.ModEq.cancel_left_of_coprime (((by decide : Nat.Coprime 5 81).pow_left (d+1)).pow_right i)
    rwa [mul_one,← pow_add,Nat.add_sub_of_le hij]
  exact (Nat.modEq_iff_dvd' hij).mpr
    (five_lift d _ ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 81))).mp e))

theorem binary_period (d v : ℕ) : 3^v ≡ 3^(v % 2^d) [MOD 2^(d+1)] := by
  have h := Nat.ModEq.pow_totient ((by decide : Nat.Coprime 3 2).pow_right (d+1))
  rw [Nat.totient_prime_pow Nat.prime_two (by omega),Nat.add_sub_cancel,show 2-1 = (1:ℕ) by decide,mul_one] at h
  simpa only [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,mul_one] using
    (h.pow (v / 2^d)).mul_left (3^(v % 2^d))

theorem twice_tri (n : ℕ) : 2 * (n*(n+1)/2) = n*(n+1) :=
  Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one n)

theorem binary_tri (A d v w : ℕ) (h : v ≡ w [MOD 2^d]) :
    (A*3^v)*(A*3^v+1)/2 ≡ (A*3^w)*(A*3^w+1)/2 [MOD 2^d] := by
  have he : v % 2^d = w % 2^d := h
  have z := binary_period d v
  rw [he] at z
  have eq := (z.trans (binary_period d w).symm).mul_left A
  apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
  rw [twice_tri,twice_tri,← pow_succ']
  exact eq.mul (eq.add_right 1)

theorem strip_five (t m a b : ℕ) (ha : ¬ 5^(t+1) ∣ a)
    (h : 5^m ∣ a*b) : 5^(m-t) ∣ b := by
  induction t generalizing m a with
  | zero =>
    rw [pow_one] at ha
    exact (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr ha).pow_left m).dvd_of_dvd_mul_left h
  | succ t ih =>
    cases m with
    | zero => simp
    | succ m =>
      by_cases hp : 5 ∣ a
      · obtain ⟨z,rfl⟩ := hp
        rw [pow_succ',mul_assoc,mul_dvd_mul_iff_left (by decide : (5:ℕ) ≠ 0)] at h
        rw [pow_succ',mul_dvd_mul_iff_left (by decide : (5:ℕ) ≠ 0)] at ha
        simpa using ih m z ha h
      · have hb := (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hp).pow_left (m+1)).dvd_of_dvd_mul_left h
        exact (pow_dvd_pow 5 (Nat.sub_le _ _)).trans hb

theorem same_or_opposite (t m x y : ℕ)
    (hx : ¬ 5^(t+1) ∣ 2*x+1) (hy : ¬ 5^(t+1) ∣ 2*y+1)
    (h : x*(x+1)/2 ≡ y*(y+1)/2 [MOD 5^m]) :
    x ≡ y [MOD 5^(m-t)] ∨ 5^(m-t) ∣ x+y+1 := by
  wlog le : x ≤ y generalizing x y
  · rcases this y x hy hx h.symm (by omega) with e|e
    · exact Or.inl e.symm
    · exact Or.inr (by rwa [Nat.add_comm x y])
  have e := h.mul_left 2
  rw [twice_tri,twice_tri] at e
  have prod : (x+y+1)*x ≡ (x+y+1)*y [MOD 5^m] := by
    convert e.add_right (x*y) using 1 <;> ring
  rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ le), ← Nat.mul_sub_left_distrib] at prod
  by_cases hd : 5^(t+1) ∣ x+y+1
  · have neg : ¬ 5^(t+1) ∣ y-x := by
      intro eq
      have z := Nat.dvd_sub hd eq
      rw [show x+y+1-(y-x)=2*x+1 by omega] at z
      exact hx z
    rw [mul_comm] at prod
    exact Or.inr (strip_five t m _ _ neg prod)
  · exact Or.inl ((Nat.modEq_iff_dvd' le).mpr (strip_five t m _ _ hd prod))

theorem tri_fixed (t x y : ℕ)
    (hx : 5^t ∣ 2*x+1) (hy : 5^t ∣ 2*y+1) :
    x*(x+1)/2 ≡ y*(y+1)/2 [MOD 5^(2*t)] := by
  have z (n : ℕ) (hn : 5^t ∣ 2*n+1) : 8*(n*(n+1)/2)+1 ≡ 0 [MOD 5^(2*t)] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    have e : 8*(n*(n+1)/2)+1 = (2*n+1)^2 := by
      nlinarith only [twice_tri n]
    rw [e,mul_comm 2 t,pow_mul]
    exact pow_dvd_pow_of_dvd hn 2
  have h := (z _ hx).trans (z _ hy).symm
  exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 5 8).pow_left _)
    (Nat.ModEq.add_right_cancel' 1 h)

open Finset

theorem count_by (s R : Finset ℕ) (f : ℕ → ℕ) (K : ℕ)
    (maps : ∀ x ∈ s, f x ∈ R)
    (cap : ∀ y ∈ R, (s.filter fun x => f x = y).card ≤ K) :
    s.card ≤ R.card * K := by
  have eq : s.filter (fun x => f x ∈ R) = s := Finset.filter_true_of_mem maps
  have h := Finset.sum_card_fiberwise_eq_card_filter s R f
  rw [eq] at h
  rw [← h]
  simpa only [sum_const,smul_eq_mul] using Finset.sum_le_sum cap

theorem good_digit (z j : ℕ) (hl : 10^j ≤ z) (h : ¬5 ∣ (Nat.digits 10 z).prod) :
    (z/10^j) % 5 ≠ 0 := by
  induction j generalizing z with
  | zero =>
    have hz : 0 < z := (pow_pos (by decide : (0:ℕ)<10) _).trans_le hl
    rw [Nat.digits_def' (by decide : 1 < 10) hz, List.prod_cons] at h
    simp only [pow_zero,Nat.div_one]
    intro he
    apply h
    apply dvd_mul_of_dvd_left
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 10)]
    exact he
  | succ j ih =>
    have hz : 0 < z := (pow_pos (by decide : (0:ℕ)<10) _).trans_le hl
    rw [Nat.digits_def' (by decide : 1 < 10) hz,List.prod_cons] at h
    have hq : 10^j ≤ z/10 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 10)]
      rwa [pow_succ] at hl
    rw [pow_succ',← Nat.div_div_eq_div_mul]
    exact ih _ hq (fun h' => h (dvd_mul_of_dvd_right h' _))

theorem lift_column (m r a b : ℕ) (hr : r ≤ m)
    (h₂ : a ≡ b [MOD 2^m]) (h₅ : a ≡ b [MOD 5^r])
    (hd : a/10^r ≡ b/10^r [MOD 5]) : a ≡ b [MOD 5^(r+1)] := by
  have lo : a ≡ b [MOD 10^r] := by
    rw [show 10 = 2*5 by decide,mul_pow]
    exact (Nat.modEq_and_modEq_iff_modEq_mul
      (((by decide : Nat.Coprime 2 5).pow_left r).pow_right r)).mp
        ⟨h₂.of_dvd (pow_dvd_pow 2 hr),h₅⟩
  have hw := (Nat.ModEq.mul_left_cancel_iff' (by positivity : 10^r ≠ 0)).mpr hd
  have low : a%10^r = b%10^r := lo
  have total := hw.add_left (a % 10^r)
  conv_rhs at total => rw [low,Nat.mod_add_div]
  rw [Nat.mod_add_div] at total
  rw [pow_succ]
  exact total.of_dvd (Nat.mul_dvd_mul (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) r) (dvd_refl 5))

/-- Each new decimal column has at most four choices. Its parity is already
fixed, and zero modulo five would rule out the whole digit product. -/
theorem columns (F : ℕ → ℕ) (m K r d : ℕ) (s : Finset ℕ)
    (sum : r+d=m)
    (ok : ∀ x ∈ s, ∀ j < m, (F x/10^j)%5 ≠ 0)
    (two : ∀ x ∈ s, ∀ y ∈ s, F x ≡ F y [MOD 2^m])
    (five : ∀ x ∈ s, ∀ y ∈ s, F x ≡ F y [MOD 5^r])
    (cap : ∀ t : Finset ℕ, t ⊆ s →
      (∀ x ∈ t, ∀ y ∈ t, F x ≡ F y [MOD 5^m]) → t.card ≤ K) :
    s.card ≤ 4^d*K := by
  induction d generalizing r s with
  | zero =>
    obtain rfl : r = m := by omega
    simpa using cap s (Finset.Subset.refl _) five
  | succ d ih =>
    let f (x : ℕ) := (F x / 10^r) % 5
    rw [pow_succ',Nat.mul_assoc]
    have card : (Finset.Icc 1 4).card = 4 := by decide
    nth_rw 1 [← card]
    apply count_by s _ f
    · intro x hx
      have nz : f x ≠ 0 := ok x hx r (by omega)
      have h : f x < 5 := Nat.mod_lt _ (by decide : 0 < 5)
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro a ha
      let t := s.filter (fun x => f x = a)
      have sub : t ⊆ s := Finset.filter_subset _ _
      apply ih (r+1) t (by omega)
      · exact fun x hx => ok x (sub hx)
      · exact fun x hx y hy => two x (sub hx) y (sub hy)
      · intro x hx y hy
        have e : f x = f y :=
          (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
        exact lift_column m r _ _ (by omega)
          (two x (sub hx) y (sub hy)) (five x (sub hx) y (sub hy)) e
      · exact fun u hu => cap u (hu.trans sub)

open Finset

theorem class_card (s : Finset ℕ) (L M K : ℕ) (hp : 0 < M)
    (interval : ∀ x ∈ s, L ≤ x ∧ x < L + K*M)
    (cls : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [MOD M]) :
    s.card ≤ K := by
  have eq : (Finset.range K).card = K := Finset.card_range _
  rw [← eq]
  apply Finset.card_le_card_of_injOn (fun x => (x-L)/M)
  · intro x hx
    have h := interval x hx
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr (by omega))
  · intro x hx y hy hxy
    have ax := (interval x hx).1
    have ay := (interval y hy).1
    have r : (x-L)%M = (y-L)%M := by
      change x-L ≡ y-L [MOD M]
      apply Nat.ModEq.add_left_cancel' L
      rw [Nat.add_sub_of_le ax,Nat.add_sub_of_le ay]
      exact cls x hx y hy
    have d : (x-L)/M = (y-L)/M := hxy
    have e := Nat.mod_add_div (x-L) M
    rw [r,d,Nat.mod_add_div] at e
    omega

theorem power_fiber (A L m d : ℕ) (s : Finset ℕ) (hu : Nat.Coprime 5 A) (hd : d ≤ m)
    (interval : ∀ x ∈ s, L ≤ x ∧ x < L+10^m)
    (same : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [MOD 2^m])
    (match5 : ∀ x ∈ s, ∀ y ∈ s, A*3^x ≡ A*3^y [MOD 5^(d+1)]) :
    s.card ≤ 5^(m-d) := by
  apply class_card s L (2^m*5^d) _ (by positivity)
  · have e : 5^(m-d) * (2^m*5^d) = 10^m := by
      rw [← mul_assoc,mul_comm (5^_) (2^m),mul_assoc,← pow_add,Nat.sub_add_cancel hd,← mul_pow,show 2*5 = (10:ℕ) by decide]
    rw [e]
    exact interval
  · intro x hx y hy
    exact (Nat.modEq_and_modEq_iff_modEq_mul
      (((by decide : Nat.Coprime 2 5).pow_left m).pow_right d)).mp
        ⟨same x hx y hy, exp_injective A d x y hu (match5 x hx y hy)⟩

theorem critical_card (A L m h : ℕ) (s : Finset ℕ) (hu : Nat.Coprime 5 A)
    (hh : 0 < h) (le : h ≤ m)
    (interval : ∀ x ∈ s, L ≤ x ∧ x < L+10^m)
    (same : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [MOD 2^m])
    (critical : ∀ x ∈ s, 5^h ∣ 2*(A*3^x)+1) : s.card ≤ 5^(m-h+1) := by
  rw [show m-h+1=m-(h-1) by omega]
  apply power_fiber A L m (h-1) s hu (by omega) interval same
  intro x hx y hy
  rw [Nat.sub_add_cancel hh]
  have a := Nat.modEq_zero_iff_dvd.mpr (critical x hx)
  have b := Nat.modEq_zero_iff_dvd.mpr (critical y hy)
  exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 5 2).pow_left _)
    (Nat.ModEq.add_right_cancel' 1 (a.trans b.symm))

theorem fiber_bound (A L m t : ℕ) (s : Finset ℕ) (hu : Nat.Coprime 5 A) (ht : 2*t < m)
    (interval : ∀ x ∈ s, L ≤ x ∧ x < L+10^m)
    (same : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [MOD 2^m])
    (exactVal : ∀ x ∈ s, ¬ 5^(t+1) ∣ 2*(A*3^x)+1)
    (eq : ∀ x ∈ s, ∀ y ∈ s,
      (A*3^x)*(A*3^x+1)/2 ≡ (A*3^y)*(A*3^y+1)/2 [MOD 5^m]) :
    s.card ≤ 2*5^(t+1) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · simp
  let n (x : ℕ) := A*3^x
  let U := s.filter fun x => n x ≡ n a [MOD 5^(m-t)]
  let V := s.filter fun x => 5^(m-t) ∣ n x+n a+1
  have cover : s ⊆ U ∪ V := by
    intro x hx
    rcases same_or_opposite t m _ _ (exactVal x hx) (exactVal a ha) (eq x hx a ha) with e|e
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,e⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,e⟩)
  have size (W : Finset ℕ) (hw : W ⊆ s)
      (c : ∀ x ∈ W, ∀ y ∈ W, n x ≡ n y [MOD 5^(m-t)]) :
      W.card ≤ 5^(t+1) := by
    rw [show t+1=m-(m-t-1) by omega]
    apply power_fiber A L m (m-t-1) W hu (by omega)
      (fun x hx => interval x (hw hx)) (fun x hx y hy => same x (hw hx) y (hw hy))
    rw [show m-t-1+1 = m-t by omega]
    exact c
  have sU : U.card ≤ 5^(t+1) := by
    apply size U (Finset.filter_subset _ _)
    intro x hx y hy
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have sV : V.card ≤ 5^(t+1) := by
    apply size V (Finset.filter_subset _ _)
    intro x hx y hy
    have h₁ := Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hx).2
    have h₂ := Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hy).2
    exact Nat.ModEq.add_right_cancel' (n a) (Nat.ModEq.add_right_cancel' 1 (h₁.trans h₂.symm))
  rw [two_mul]
  exact (Finset.card_le_card cover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add sU sV))

open Finset

theorem valuation_split (z h : ℕ) :
    5^h ∣ z ∨ ∃ t < h, 5^t ∣ z ∧ ¬5^(t+1) ∣ z := by
  induction h with
  | zero => simp
  | succ h ih =>
    by_cases hd : 5^(h+1) ∣ z
    · exact Or.inl hd
    right
    rcases ih with h0 | ⟨t,ht,e⟩
    · exact ⟨h,by omega,h0,hd⟩
    · exact ⟨t,by omega,e⟩

theorem strata_sum (m h : ℕ) (hh : 2*h ≤ m+1) :
    (∑ t ∈ Finset.range h, 4^(m-2*t) * (2*5^(t+1)) : ℕ) ≤ 15*4^m := by
  induction h generalizing m with
  | zero => simp
  | succ h ih =>
    cases h with
    | zero =>
      simp only [Finset.sum_range_one,Nat.mul_zero,Nat.sub_zero,Nat.zero_add,pow_one]
      omega
    | succ h =>
      rw [Finset.sum_range_succ']
      have e : (∑ t ∈ Finset.range (h+1), 4^(m-2*(t+1))*(2*5^(t+1+1)) : ℕ) =
          5 * (∑ t ∈ Finset.range (h+1),4^(m-2-2*t)*(2*5^(t+1))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [show m-2*(t+1)=m-2-2*t by omega,pow_succ 5 (t+1)]
        ring
      rw [e]
      have hx := ih (m-2) (by omega)
      have e2 : 4^m = 16*4^(m-2) := by
        rw [show 16 = (4:ℕ)^2 by decide,← pow_add,Nat.add_sub_of_le (by omega)]
      simp only [Nat.mul_zero,Nat.sub_zero,Nat.zero_add,pow_one]
      omega

theorem last_stratum (m h : ℕ) (hh : m ≤ 2*h) :
    5^(m-h+1) ≤ 5*4^m := by
  rw [pow_succ']
  refine Nat.mul_le_mul_left _ ?_
  calc
    5^(m-h) ≤ (4^2)^(m-h) := Nat.pow_le_pow_left (by decide) _
    _ ≤ 4^m := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

open Finset

set_option maxHeartbeats 500000 in
theorem one_binary_class (A L m : ℕ) (F : ℕ → ℕ)
    (eq : ∀ x, F x = (A*3^x)*(A*3^x+1)/2)
    (s : Finset ℕ) (hu : Nat.Coprime 5 A) (hm : 0 < m)
    (interval : ∀ x ∈ s, L ≤ x ∧ x < L+10^m)
    (same : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [MOD 2^m])
    (ok : ∀ x ∈ s, ∀ j < m, (F x/10^j)%5 ≠ 0) : s.card ≤ 20*4^m := by
  classical
  let h := (m+1)/2
  let e (x : ℕ) := 2*(A*3^x)+1
  let high := s.filter fun x => 5^h ∣ e x
  let level (t : ℕ) := s.filter fun x => 5^t ∣ e x ∧ ¬5^(t+1) ∣ e x
  have cover : s ⊆ high ∪ (Finset.range h).biUnion level := by
    intro x hx
    rcases valuation_split (e x) h with a | ⟨t,ht,b⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,a⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨t,Finset.mem_range.mpr ht, Finset.mem_filter.mpr ⟨hx,b⟩⟩)
  have top : high.card ≤ 5*4^m := by
    have sub : high ⊆ s := Finset.filter_subset _ _
    exact (critical_card A L m h high hu (by unfold h;omega) (by unfold h;omega)
      (fun x hx => interval x (sub hx)) (fun x hx y hy => same x (sub hx) y (sub hy))
      (fun x hx => (Finset.mem_filter.mp hx).2)).trans (last_stratum m h (by unfold h;omega))
  have estimate (t) (ht : t ∈ Finset.range h) :
      (level t).card ≤ 4^(m-2*t) * (2*5^(t+1)) := by
    have ht' : 2*t < m := by
      rw [Finset.mem_range] at ht
      unfold h at ht
      omega
    have sub : level t ⊆ s := Finset.filter_subset _ _
    apply columns F m _ (2*t) _ (level t) (by omega) (fun x hx => ok x (sub hx))
    · intro x hx y hy
      rw [eq,eq]
      exact binary_tri A m x y (same _ (sub hx) _ (sub hy))
    · intro x hx y hy
      rw [eq,eq]
      exact tri_fixed t _ _ (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1
    · intro u hu' complete
      apply fiber_bound A L m t u hu ht'
      · exact fun x hx => interval x (sub (hu' hx))
      · exact fun x hx y hy => same x (sub (hu' hx)) y (sub (hu' hy))
      · exact fun x hx => (Finset.mem_filter.mp (hu' hx)).2.2
      · intro x hx y hy
        simpa only [eq] using complete x hx y hy
  have tot : ((Finset.range h).biUnion level).card ≤ 15*4^m := by
    exact (Finset.card_biUnion_le).trans ((Finset.sum_le_sum estimate).trans
      (strata_sum m h (by unfold h;omega)))
  exact ((Finset.card_le_card cover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add top tot))).trans (by omega)

/-- Among any 10^m consecutive exponents, at most 20·8^m survive the
test on the m lowest digits. This holds for any cofactor coprime to 5. -/
theorem suffix_bound (A L m : ℕ) (F : ℕ → ℕ)
    (eq : ∀ x, F x = (A*3^x)*(A*3^x+1)/2)
    (s : Finset ℕ) (hu : Nat.Coprime 5 A) (hm : 0 < m)
    (interval : ∀ x ∈ s, L ≤ x ∧ x < L+10^m)
    (ok : ∀ x ∈ s, ∀ j < m, (F x/10^j)%5 ≠ 0) : s.card ≤ 20*8^m := by
  let R := Finset.range (2^m)
  have e : 20*8^m = R.card * (20*4^m) := by
    unfold R
    rw [Finset.card_range,show 8=(2:ℕ)*4 by decide,mul_pow]
    ring
  rw [e]
  apply count_by s R (fun x => x % 2^m)
  · exact fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
  · intro a _
    let t := s.filter fun x => x % 2^m = a
    have sub : t ⊆ s := Finset.filter_subset _ _
    exact one_binary_class A L m F eq t hu hm (fun x hx => interval x (sub hx))
      (fun _ hx _ hy => (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      (fun x hx => ok x (sub hx))

open Finset Filter

theorem tri_ge_self (x : ℕ) : x ≤ x*(x+1)/2 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  nlinarith [Nat.le_mul_self x]

theorem trial_count (A L m : ℕ) (s : Finset ℕ) (hu : Nat.Coprime 5 A)
    (hm : 0 < m) (interval : ∀ v ∈ s, L ≤ v ∧ v < L+10^m)
    (clean : ∀ v ∈ s, ¬5 ∣ (Nat.digits 10 ((A*3^v)*(A*3^v+1)/2)).prod) :
    s.card ≤ 20 * 8^m + 3*m := by
  let t := s.filter fun v => 3*m ≤ v
  have sub : t ⊆ s := Finset.filter_subset _ _
  have pos : 0 < A := by
    by_contra! bad
    obtain rfl : A = 0 := by omega
    simp at hu
  have bound : t.card ≤ 20*8^m := by
    apply suffix_bound A L m (fun v => (A*3^v)*(A*3^v+1)/2) (fun _ => rfl) t hu hm
      (fun v hv => interval v (sub hv))
    intro v hv j hj
    apply good_digit _ _ _ (clean v (sub hv))
    calc
      10^j ≤ 10^m := Nat.pow_le_pow_right (by decide) hj.le
      _ ≤ (3^3)^m := Nat.pow_le_pow_left (by decide) _
      _ = 3^(3*m) := (pow_mul _ _ _).symm
      _ ≤ 3^v := Nat.pow_le_pow_right (by decide) (Finset.mem_filter.mp hv).2
      _ ≤ A*3^v := Nat.le_mul_of_pos_left _ pos
      _ ≤ _ := tri_ge_self _
  have incl : s ⊆ t ∪ Finset.range (3*m) := by
    intro v hv
    rcases le_or_gt (3*m) v with a|a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,a⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr a)
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add bound (Finset.card_range _).le))

theorem uniform_sparsity (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ A L : ℕ, Nat.Coprime 5 A →
      ∀ s : Finset ℕ, (∀ v ∈ s, L ≤ v ∧ v < L + N) →
        (∀ v ∈ s, ¬ 5 ∣ (Nat.digits 10 ((A*3^v)*(A*3^v+1)/2)).prod) →
        (s.card:ℝ) ≤ ε*N := by
  have tend : Tendsto (fun r : ℕ => (8/10:ℝ)^r) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (tend.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < ε/184)))
  filter_upwards [eventually_ge_atTop (10^K)] with N hN
  intro A L hu s inside clean
  let m := Nat.log 10 N
  have p : 0 < N := (pow_pos (by decide : (0:ℕ) < 10) K).trans_le hN
  have high : N < 10^(m+1) := Nat.lt_pow_succ_log_self (by decide) N
  have low : 10^m ≤ N := Nat.pow_log_le_self _ p.ne'
  have km : K ≤ m := (Nat.le_log_iff_pow_le (by decide) p.ne').2 hN
  have cnt := trial_count A L (m+1) s hu (by omega)
    (fun v hv => ⟨(inside v hv).1,(inside v hv).2.trans (Nat.add_lt_add_left high L)⟩) clean
  have len : m+1 ≤ 8^(m+1) := (Nat.lt_two_pow_self (n:=m+1)).le.trans
      (Nat.pow_le_pow_left (by decide) _)
  have card : s.card ≤ 184 * 8^m := by
    rw [pow_succ] at cnt len
    omega
  have ht : (8/10:ℝ)^m < ε/184 := hK m km
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by norm_num)] at ht
  have hr : (10:ℝ)^m ≤ N := by exact_mod_cast low
  calc
    _ ≤ 184*(8:ℝ)^m := by exact_mod_cast card
    _ ≤ ε*10^m := by linarith only [ht]
    _ ≤ ε*N := mul_le_mul_of_nonneg_left hr he.le

theorem mask_spec (mask : ℕ) (covered : (List.range 10000).all (fun z =>
      z%5 == 0 || z/10%5 == 0 || z/100%5 == 0 || z/1000%5 == 0 || mask.testBit z) = true)
    (y : ℕ) (hy : 10000 ≤ y) (good : ¬5 ∣ (Nat.digits 10 y).prod) :
    mask.testBit (y%10000) = true := by
  have get := List.all_eq_true.mp covered _ (List.mem_range.mpr (Nat.mod_lt y (by decide : 0 < 10000)))
  have h0 : y%10000%5 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd y (by decide : 5 ∣ 10000)]
    simpa using good_digit y 0 (by norm_num;omega) good
  have h1 : y%10000/10%5 ≠ 0 := by
    rw [show 10000 = 10*1000 by decide,Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 1000)]
    exact good_digit y 1 (by norm_num;omega) good
  have h2 : y%10000/100%5 ≠ 0 := by
    rw [show 10000 = 100*100 by decide,Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 100)]
    exact good_digit y 2 (by norm_num;omega) good
  have h3 : y%10000/1000%5 ≠ 0 := by
    rw [show 10000 = 1000*10 by decide,Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 10)]
    exact good_digit y 3 (by norm_num;omega) good
  simp only [Bool.or_eq_true,beq_iff_eq] at get
  rcases get with (((e|e)|e)|e)|e
  · exact (h0 e).elim
  · exact (h1 e).elim
  · exact (h2 e).elim
  · exact (h3 e).elim
  · exact e

theorem good_quotient (k y : ℕ) (h : ¬5 ∣ (Nat.digits 10 y).prod) :
    ¬5 ∣ (Nat.digits 10 (y/10^k)).prod := by
  induction k generalizing y with
  | zero => simpa using h
  | succ k ih =>
    by_cases hy : y=0
    · simp [hy]
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hy),List.prod_cons] at h
    rw [pow_succ',← Nat.div_div_eq_div_mul]
    exact ih _ (fun e => h (dvd_mul_of_dvd_right e _))

theorem cut_clean (mask : ℕ) (covered : (List.range 10000).all (fun z =>
      z%5 == 0 || z/10%5 == 0 || z/100%5 == 0 || z/1000%5 == 0 || mask.testBit z) = true)
    (cut : ℕ → ℕ → Bool)
    (z : ∀ y, cut 0 y = false)
    (step : ∀ k y, cut (k+1) y =
        if y < 10000 then false else !(mask.testBit (y%10000)) || cut k (y/10000))
    (k y : ℕ) (h : ¬ 5 ∣ (Nat.digits 10 y).prod) : cut k y = false := by
  induction k generalizing y with
  | zero => exact z _
  | succ k ih =>
    rw [step]
    split
    · rfl
    · rename_i hy
      have next : ¬5 ∣ (Nat.digits 10 (y/10000)).prod := good_quotient 4 y h
      rw [mask_spec mask covered y (by omega) h,ih (y/10000) next]
      rfl

theorem value_correct (value : ℕ → ℕ → ℕ)
    (z : ∀ y, value 0 y = 1)
    (step : ∀ k y, value (k+1) y = if y=0 then 1 else y%10 * value k (y/10))
    (k y : ℕ) (h : y < 10^k) : value k y = (Nat.digits 10 y).prod := by
  induction k generalizing y with
  | zero =>
    obtain rfl : y = 0 := by rw [pow_zero] at h;omega
    simp [z]
  | succ k ih =>
    rw [step]
    split
    · rename_i e; simp [e]
    · rename_i e
      rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero e), List.prod_cons]
      congr 1
      apply ih
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
      rwa [pow_succ] at h

theorem scan_cell (L : ℕ) (scan : ℕ → (ℕ → Bool) → ℕ → ℕ → Bool)
    (step : ∀ p f k x, scan p f (k+1) x =
      if x < L then f x && scan p f k (x*p) else true)
    (p : ℕ) (hp : 0 < p) (f : ℕ → Bool) (k x : ℕ)
    (yes : scan p f k x = true) (i : ℕ) (hi : i < k) (lt : x*p^i < L) :
    f (x*p^i) = true := by
  induction k generalizing i x with
  | zero => omega
  | succ k ih =>
    have hx := (Nat.le_mul_of_pos_right x (pow_pos hp i)).trans_lt lt
    rw [step,if_pos hx,Bool.and_eq_true] at yes
    cases i with
    | zero => simpa using yes.1
    | succ i =>
      rw [pow_succ',← mul_assoc] at lt ⊢
      exact ih _ yes.2 _ (by omega) lt

theorem scan_rectangle (L : ℕ) (scan : ℕ → (ℕ → Bool) → ℕ → ℕ → Bool)
    (step : ∀ p f k x, scan p f (k+1) x =
      if x < L then f x && scan p f k (x*p) else true)
    (p : ℕ) (hp : 0 < p) (f : ℕ → Bool) (b c x : ℕ) (hb : 0 < b)
    (yes : scan (p^b) (scan p f b) c x = true)
    (i : ℕ) (hi : i < c*b) (lt : x*p^i < L) : f (x*p^i) = true := by
  have he : x*(p^b)^(i/b)*p^(i%b) = x*p^i := by
    rw [mul_assoc,← pow_mul,← pow_add, Nat.div_add_mod]
  rw [← he] at lt ⊢
  have lt' := (Nat.le_mul_of_pos_right _ (pow_pos hp (i%b))).trans_lt lt
  have ok := scan_cell L scan step (p^b) (pow_pos hp _) _ _ _ yes (i/b)
    ((Nat.div_lt_iff_lt_mul hb).mpr hi) lt'
  exact scan_cell L scan step p hp _ _ _ ok (i%b) (Nat.mod_lt _ hb) lt

theorem no_five (u v w : ℕ) : ¬ 5 ∣ 2^(u+1) * 3^v * 7^w := by
  have h : Nat.Prime 5 := by decide
  intro hd
  rcases h.dvd_mul.mp hd with l|r
  · rcases h.dvd_mul.mp l with a|b
    · exact (by decide : ¬5 ∣ 2) (h.dvd_of_dvd_pow a)
    · exact (by decide : ¬5 ∣ 3) (h.dvd_of_dvd_pow b)
  · exact (by decide : ¬5 ∣ 7) (h.dvd_of_dvd_pow r)

theorem exp_limits (u v w : ℕ) (h : 2^(u+1) * 3^v * 7^w < 10^100) :
    u < 332 ∧ v < 210 ∧ w < 120 := by
  have h23 := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (7:ℕ)^w)).trans_lt h
  have h2 := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (3:ℕ)^v)).trans_lt h23
  have h3 := (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^(u+1))).trans_lt h23
  have h7 := (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^(u+1)*3^v)).trans_lt h
  have bound (a j k : ℕ) (ha : 0 < a) (lt : a^j < 10^100) (hi : 10^100 ≤ a^k) : j < k :=
    lt_of_not_ge (fun ge => lt.not_ge (hi.trans (Nat.pow_le_pow_right ha ge)))
  have eq := bound 2 (u+1) 333 (by decide) h2 (by decide +kernel)
  exact ⟨by omega, bound 3 v 210 (by decide) h3 (by decide +kernel),
    bound 7 w 120 (by decide) h7 (by decide +kernel)⟩

set_option maxHeartbeats 500000 in
theorem read_table (j mask : ℕ)
    (covered : (List.range 10000).all (fun z =>
      z%5 == 0 || z/10%5 == 0 || z/100%5 == 0 || z/1000%5 == 0 || mask.testBit z) = true)
    (cut : ℕ → ℕ → Bool)
    (cut0 : ∀ y, cut 0 y = false)
    (cutStep : ∀ k y, cut (k+1) y =
        if y < 10000 then false else !(mask.testBit (y%10000)) || cut k (y/10000))
    (value : ℕ → ℕ → ℕ)
    (v0 : ∀ y, value 0 y = 1)
    (vStep : ∀ k y, value (k+1) y = if y = 0 then 1 else y%10 * value k (y/10))
    (scan : ℕ → (ℕ → Bool) → ℕ → ℕ → Bool)
    (step : ∀ p f k x, scan p f (k+1) x =
        if x < 10^100 then f x && scan p f k (x*p) else true) :
  let pass (x : ℕ) : Bool :=
    let y := x*(x+1)/2
    cut 50 y || value 200 y != x
  let inner := scan (3^15) (scan 3 pass 15) 14
  let row := scan (7^12) (scan 7 inner 12) 10
  (List.range 83).all (fun i => row (2^(4*i+j+1))) = true →
  ∀ u v w : ℕ, u%4=j →
    let n := 2^(u+1)*3^v*7^w
    n < 10^100 → (Nat.digits 10 (n*(n+1)/2)).prod ≠ n := by
  intro pass inner row ok u v w mod n lt eq
  obtain ⟨hu,hv,hw⟩ := exp_limits u v w lt
  have found := List.all_eq_true.mp ok (u/4) (List.mem_range.mpr (by omega))
  change row (2^(4*(u/4)+j+1)) = true at found
  rw [show 4*(u/4)+j=u by omega] at found
  have rn : 2^(u+1)*7^w*3^v = n := by unfold n; ring
  have cap : 2^(u+1)*7^w < 10^100 :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (3:ℕ)^v)).trans_lt (rn.symm ▸ lt)
  have mid := scan_rectangle _ scan step 7 (by decide) inner 12 10 _ (by decide) found w hw cap
  have yes := scan_rectangle _ scan step 3 (by decide) pass 15 14 _ (by decide) mid v hv (rn.symm ▸ lt)
  rw [rn] at yes
  let y := n*(n+1)/2
  have good : ¬ 5 ∣ (Nat.digits 10 y).prod := by
    unfold y
    rw [eq]
    exact no_five _ _ _
  have bound : y < 10^200 := by
    have hq : n+1 ≤ 10^100 := lt
    exact (Nat.div_le_self _ _).trans_lt
      ((Nat.mul_lt_mul_of_lt_of_le lt hq (Nat.succ_pos _)).trans_eq (pow_add 10 100 100).symm)
  change (cut 50 y || value 200 y != n) = true at yes
  rw [cut_clean mask covered cut cut0 cutStep _ _ good,value_correct value v0 vStep _ _ bound] at yes
  unfold y at yes
  simp [eq] at yes

set_option maxRecDepth 32768 in
theorem clear_filter :
  let mask : ℕ := 0xf7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  ∀ z : ℕ, z < 10000 → (z%5 == 0 || z/10%5 == 0 || z/100%5 == 0 || z/1000%5 == 0 || mask.testBit z) = true := by
  have valid : (List.range 10000).all (fun z =>
      z%5 == 0 || z/10%5 == 0 || z/100%5 == 0 || z/1000%5 == 0 || (0xf7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ).testBit z) = true := by
    decide +kernel
  intro mask z hz
  exact List.all_eq_true.mp valid z (List.mem_range.mpr hz)

set_option maxHeartbeats 4000000 in
theorem all_rows (f : ℕ → Bool)
    (h0 : f 0 = true)
    (h1 : f 1 = true)
    (h2 : f 2 = true)
    (h3 : f 3 = true)
    (h4 : f 4 = true)
    (h5 : f 5 = true)
    (h6 : f 6 = true)
    (h7 : f 7 = true)
    (h8 : f 8 = true)
    (h9 : f 9 = true)
    (h10 : f 10 = true)
    (h11 : f 11 = true)
    (h12 : f 12 = true)
    (h13 : f 13 = true)
    (h14 : f 14 = true)
    (h15 : f 15 = true)
    (h16 : f 16 = true)
    (h17 : f 17 = true)
    (h18 : f 18 = true)
    (h19 : f 19 = true)
    (h20 : f 20 = true)
    (h21 : f 21 = true)
    (h22 : f 22 = true)
    (h23 : f 23 = true)
    (h24 : f 24 = true)
    (h25 : f 25 = true)
    (h26 : f 26 = true)
    (h27 : f 27 = true)
    (h28 : f 28 = true)
    (h29 : f 29 = true)
    (h30 : f 30 = true)
    (h31 : f 31 = true)
    (h32 : f 32 = true)
    (h33 : f 33 = true)
    (h34 : f 34 = true)
    (h35 : f 35 = true)
    (h36 : f 36 = true)
    (h37 : f 37 = true)
    (h38 : f 38 = true)
    (h39 : f 39 = true)
    (h40 : f 40 = true)
    (h41 : f 41 = true)
    (h42 : f 42 = true)
    (h43 : f 43 = true)
    (h44 : f 44 = true)
    (h45 : f 45 = true)
    (h46 : f 46 = true)
    (h47 : f 47 = true)
    (h48 : f 48 = true)
    (h49 : f 49 = true)
    (h50 : f 50 = true)
    (h51 : f 51 = true)
    (h52 : f 52 = true)
    (h53 : f 53 = true)
    (h54 : f 54 = true)
    (h55 : f 55 = true)
    (h56 : f 56 = true)
    (h57 : f 57 = true)
    (h58 : f 58 = true)
    (h59 : f 59 = true)
    (h60 : f 60 = true)
    (h61 : f 61 = true)
    (h62 : f 62 = true)
    (h63 : f 63 = true)
    (h64 : f 64 = true)
    (h65 : f 65 = true)
    (h66 : f 66 = true)
    (h67 : f 67 = true)
    (h68 : f 68 = true)
    (h69 : f 69 = true)
    (h70 : f 70 = true)
    (h71 : f 71 = true)
    (h72 : f 72 = true)
    (h73 : f 73 = true)
    (h74 : f 74 = true)
    (h75 : f 75 = true)
    (h76 : f 76 = true)
    (h77 : f 77 = true)
    (h78 : f 78 = true)
    (h79 : f 79 = true)
    (h80 : f 80 = true)
    (h81 : f 81 = true)
    (h82 : f 82 = true) :
    (List.range 83).all f = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have q : ∀ j : Fin 83, f j.val = true := by
    intro j
    fin_cases j <;> assumption
  exact q ⟨i,List.mem_range.mp hi⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem raw_0 :
  let limit : ℕ := 10^100
  let mask : ℕ := 0xf7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let cut (k : ℕ) : ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ prev y => if y < 10000 then false
        else !(mask.testBit (y%10000)) || prev (y/10000)) k
  let value (k : ℕ) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ prev y => if y = 0 then 1 else y%10 * prev (y/10)) k
  let pass (x : ℕ) : Bool :=
    let y := x*(x+1)/2
    cut 50 y || value 200 y != x
  let scan (p : ℕ) (f : ℕ → Bool) (k : ℕ) : ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ prev x => if x < limit then f x && prev (x*p) else true) k
  let inner := scan (3^15) (scan 3 pass 15) 14
  let row := scan (7^12) (scan 7 inner 12) 10
  let run (i : ℕ) := row (2^(4*i+0+1))
  (List.range 83).all run = true := by
  refine all_rows _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem raw_1 :
  let limit : ℕ := 10^100
  let mask : ℕ := 0xf7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let cut (k : ℕ) : ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ prev y => if y < 10000 then false
        else !(mask.testBit (y%10000)) || prev (y/10000)) k
  let value (k : ℕ) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ prev y => if y = 0 then 1 else y%10 * prev (y/10)) k
  let pass (x : ℕ) : Bool :=
    let y := x*(x+1)/2
    cut 50 y || value 200 y != x
  let scan (p : ℕ) (f : ℕ → Bool) (k : ℕ) : ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ prev x => if x < limit then f x && prev (x*p) else true) k
  let inner := scan (3^15) (scan 3 pass 15) 14
  let row := scan (7^12) (scan 7 inner 12) 10
  let run (i : ℕ) := row (2^(4*i+1+1))
  (List.range 83).all run = true := by
  refine all_rows _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem raw_2 :
  let limit : ℕ := 10^100
  let mask : ℕ := 0xf7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let cut (k : ℕ) : ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ prev y => if y < 10000 then false
        else !(mask.testBit (y%10000)) || prev (y/10000)) k
  let value (k : ℕ) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ prev y => if y = 0 then 1 else y%10 * prev (y/10)) k
  let pass (x : ℕ) : Bool :=
    let y := x*(x+1)/2
    cut 50 y || value 200 y != x
  let scan (p : ℕ) (f : ℕ → Bool) (k : ℕ) : ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ prev x => if x < limit then f x && prev (x*p) else true) k
  let inner := scan (3^15) (scan 3 pass 15) 14
  let row := scan (7^12) (scan 7 inner 12) 10
  let run (i : ℕ) := row (2^(4*i+2+1))
  (List.range 83).all run = true := by
  refine all_rows _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem raw_3 :
  let limit : ℕ := 10^100
  let mask : ℕ := 0xf7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let cut (k : ℕ) : ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ prev y => if y < 10000 then false
        else !(mask.testBit (y%10000)) || prev (y/10000)) k
  let value (k : ℕ) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ prev y => if y = 0 then 1 else y%10 * prev (y/10)) k
  let pass (x : ℕ) : Bool :=
    let y := x*(x+1)/2
    cut 50 y || value 200 y != x
  let scan (p : ℕ) (f : ℕ → Bool) (k : ℕ) : ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ prev x => if x < limit then f x && prev (x*p) else true) k
  let inner := scan (3^15) (scan 3 pass 15) 14
  let row := scan (7^12) (scan 7 inner 12) 10
  let run (i : ℕ) := row (2^(4*i+3+1))
  (List.range 83).all run = true := by
  refine all_rows _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

set_option maxHeartbeats 600000 in
theorem link_table (j : ℕ) :
  let limit : ℕ := 10^100
  let mask : ℕ := 0xf7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef78000000000000000000000000000f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef7800f7bdef7bde003def7bdef780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  let cut (k : ℕ) : ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ prev y => if y < 10000 then false
        else !(mask.testBit (y%10000)) || prev (y/10000)) k
  let value (k : ℕ) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ prev y => if y = 0 then 1 else y%10 * prev (y/10)) k
  let pass (x : ℕ) : Bool :=
    let y := x*(x+1)/2
    cut 50 y || value 200 y != x
  let scan (p : ℕ) (f : ℕ → Bool) (k : ℕ) : ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ prev x => if x < limit then f x && prev (x*p) else true) k
  let inner := scan (3^15) (scan 3 pass 15) 14
  let row := scan (7^12) (scan 7 inner 12) 10
  let run (i : ℕ) := row (2^(4*i+j+1))
  (List.range 83).all run = true →
  ∀ u v w : ℕ, u%4=j →
    let n := 2^(u+1)*3^v*7^w
    n < 10^100 → (Nat.digits 10 (n*(n+1)/2)).prod ≠ n := by
  intro limit mask cut value pass scan inner row run checked u v w mod
  have valid : (List.range 10000).all (fun z =>
      z%5 == 0 || z/10%5 == 0 || z/100%5 == 0 || z/1000%5 == 0 || mask.testBit z) = true :=
    List.all_eq_true.mpr (fun z hz => clear_filter z (List.mem_range.mp hz))
  exact read_table j mask valid cut (fun _ => rfl) (fun _ _ => rfl)
    value (fun _ => rfl) (fun _ _ => rfl) scan (fun _ _ _ _ => rfl) checked u v w mod

theorem finite_region (u v w : ℕ) :
    let n := 2^(u+1)*3^v*7^w
    n < 10^100 → (Nat.digits 10 (n*(n+1)/2)).prod ≠ n := by
  have h : u%4=0 ∨ u%4=1 ∨ u%4=2 ∨ u%4=3 := by omega
  rcases h with h|h|h|h
  · exact link_table 0 raw_0 u v w h
  · exact link_table 1 raw_1 u v w h
  · exact link_table 2 raw_2 u v w h
  · exact link_table 3 raw_3 u v w h

set_option maxRecDepth 8192 in
theorem terminal_residues : ∀ x : Fin 1200,
    let n := x.val
    let y := n*(n+1)/2
    2 ∣ n → ¬ 5 ∣ n → ¬ 5 ∣ y%10 → ¬ 5 ∣ y/10%10 →
    (y%10 = 6 → 6 ∣ n) → (y%10 = 8 → 8 ∣ n) →
    (y%10 = 8 → y/10%10 = 2 → 16 ∣ n) →
    n%20=6 ∨ n%20=18 ∨ n%60=36 ∨ n%60=48 ∨ n%80=32 := by
  decide +kernel

theorem last_two (y n : ℕ) (hy : 10 ≤ y) (h : (Nat.digits 10 y).prod = n) :
    y%10 * (y/10%10) ∣ n := by
  rw [← h,Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < y),
      Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < y/10),
      List.prod_cons,List.prod_cons,← mul_assoc]
  exact dvd_mul_right _ _

theorem classes (n : ℕ) (hn : 10 ≤ n) (ev : 2 ∣ n) (hn5 : ¬ 5 ∣ n)
    (h : (Nat.digits 10 (n*(n+1)/2)).prod = n) :
    n%20=6 ∨ n%20=18 ∨ n%60=36 ∨ n%60=48 ∨ n%80=32 := by
  let y := n*(n+1)/2
  have hy : 10 ≤ y := by
    have a : n*2 ≤ n*(n+1) := Nat.mul_le_mul_left _ (by omega)
    unfold y
    omega
  let r := n%1200
  let t := r*(r+1)/2
  have mod : n ≡ r [MOD 200] := (Nat.mod_mod_of_dvd n (by decide : 200 ∣ 1200)).symm
  have ht : y ≡ t [MOD 100] := by
    apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
    unfold y t
    rw [twice_tri,twice_tri]
    exact mod.mul (mod.add_right 1)
  change y%100 = t%100 at ht
  have a : t%10 = y%10 := by omega
  have b : t/10%10 = y/10%10 := by omega
  have dv : t%10 * (t/10%10) ∣ n := by rw [a,b];exact last_two _ _ hy h
  have da := (dvd_mul_right (t%10) (t/10%10)).trans dv
  have db := (dvd_mul_left (t/10%10) (t%10)).trans dv
  have key := terminal_residues ⟨r,Nat.mod_lt _ (by decide)⟩
  change 2 ∣ r → ¬5 ∣ r → ¬5 ∣ t%10 → ¬5 ∣ t/10%10 →
    (t%10=6 → 6 ∣ r) → (t%10=8 → 8 ∣ r) →
    (t%10=8 → t/10%10=2 → 16 ∣ r) → _ at key
  have d6 : t%10 = 6 → 6 ∣ r := by
    intro ht
    rw [ht] at da
    unfold r
    omega
  have d8 : t%10 = 8 → 8 ∣ r := by
    intro ht
    rw [ht] at da
    unfold r
    omega
  have d16 : t%10 = 8 → t/10%10 = 2 → 16 ∣ r := by
    intro ht hs
    rw [ht,hs] at dv
    change 16 ∣ n at dv
    unfold r
    omega
  have result : r%20=6 ∨ r%20=18 ∨ r%60=36 ∨ r%60=48 ∨ r%80=32 :=
    key (by unfold r;omega) (by unfold r;omega) (fun d => hn5 (d.trans da))
      (fun d => hn5 (d.trans db)) d6 d8 d16
  unfold r at result
  omega

theorem append_digit (x d : ℕ) (hp : 0 < d) (hs : d < 10) :
    (Nat.digits 10 (10*x+d)).prod = d * (Nat.digits 10 x).prod := by
  rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < 10*x+d),
    List.prod_cons,show (10*x+d)%10=d by omega,show (10*x+d)/10=x by omega]

theorem remove_1_1 (a : ℕ) :
    (Nat.digits 10 ((20*a+6)*((20*a+6)+1)/2)).prod = 20*a+6 ↔
    (Nat.digits 10 ((5*a+2)*(4*a+1))).prod = 20*a+6 := by
  have e : (20*a+6)*((20*a+6)+1)/2 = 10*((5*a+2)*(4*a+1))+1 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [twice_tri]
    ring
  rw [e,append_digit _ _ (by decide) (by decide)]
  omega

theorem remove_1_2 (a : ℕ) :
    (Nat.digits 10 ((20*a+18)*((20*a+18)+1)/2)).prod = 20*a+18 ↔
    (Nat.digits 10 ((a+1)*(20*a+17))).prod = 20*a+18 := by
  have e : (20*a+18)*((20*a+18)+1)/2 = 10*((a+1)*(20*a+17))+1 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [twice_tri]
    ring
  rw [e,append_digit _ _ (by decide) (by decide)]
  omega

theorem remove_6_1 (a : ℕ) :
    (Nat.digits 10 ((60*a+36)*((60*a+36)+1)/2)).prod = 60*a+36 ↔
    (Nat.digits 10 (3*(20*a+11)*(3*a+2))).prod = 10*a+6 := by
  have e : (60*a+36)*((60*a+36)+1)/2 = 10*(3*(20*a+11)*(3*a+2))+6 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [twice_tri]
    ring
  rw [e,append_digit _ _ (by decide) (by decide)]
  omega

theorem remove_6_2 (a : ℕ) :
    (Nat.digits 10 ((60*a+48)*((60*a+48)+1)/2)).prod = 60*a+48 ↔
    (Nat.digits 10 (3*(4*a+3)*(15*a+13))).prod = 10*a+8 := by
  have e : (60*a+48)*((60*a+48)+1)/2 = 10*(3*(4*a+3)*(15*a+13))+6 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [twice_tri]
    ring
  rw [e,append_digit _ _ (by decide) (by decide)]
  omega

theorem remove_28_1 (a : ℕ) :
    (Nat.digits 10 ((80*a+32)*((80*a+32)+1)/2)).prod = 80*a+32 ↔
    (Nat.digits 10 ((2*a+1)*(16*a+5))).prod = 5*a+2 := by
  have e : (80*a+32)*((80*a+32)+1)/2 = 10*(10*((2*a+1)*(16*a+5))+2)+8 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [twice_tri]
    ring
  rw [e,append_digit _ _ (by decide) (by decide),append_digit _ _ (by decide) (by decide)]
  omega

theorem finish
    (bounded : ∀ u v w : ℕ, let n := 2^(u+1)*3^v*7^w
      n < 10^100 → (Nat.digits 10 (n*(n+1)/2)).prod ≠ n) :
    H1 → H2 → H3 → OMA.R_oeis_a307792_R1_H1_R2.H1 := by
  intro ha hb hc u v w n he
  have lb : 10^100 ≤ n := le_of_not_gt (fun h => bounded u v w h he)
  have even : 2 ∣ n := by
    unfold n
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero _)) _) _
  rcases classes n (by omega) even (no_five u v w) he with a|a|a|a|a
  · let k := n/20
    have repr : n = 20*k+6 := by unfold k; omega
    have ge : 10^98 ≤ k := by omega
    rw [repr] at he
    exact (ha k ge).1 ((remove_1_1 k).mp he)
  · let k := n/20
    have repr : n = 20*k+18 := by unfold k; omega
    have ge : 10^98 ≤ k := by omega
    rw [repr] at he
    exact (ha k ge).2 ((remove_1_2 k).mp he)
  · let k := n/60
    have repr : n = 60*k+36 := by unfold k; omega
    have ge : 10^98 ≤ k := by omega
    rw [repr] at he
    exact (hb k ge).1 ((remove_6_1 k).mp he)
  · let k := n/60
    have repr : n = 60*k+48 := by unfold k; omega
    have ge : 10^98 ≤ k := by omega
    rw [repr] at he
    exact (hb k ge).2 ((remove_6_2 k).mp he)
  · let k := n/80
    have repr : n = 80*k+32 := by unfold k; omega
    have ge : 10^98 ≤ k := by omega
    rw [repr] at he
    exact (hc k ge) ((remove_28_1 k).mp he)

end DecimalSieve

theorem main : H1 → H2 → H3 → OMA.R_oeis_a307792_R1_H1_R2.H1 :=
  DecimalSieve.finish DecimalSieve.finite_region

end OMA.R_oeis_a307792_R1_H1_R2_H1_R1
