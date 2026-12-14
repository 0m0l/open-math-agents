import OMAStatements.S_oeis_a157655
import Mathlib

-- Reduction oeis-a157655.R1
-- Credit: @para1lel
/-!
A term without a 1 has every digit in {2,...,9}. We rule out p < 10^8
by a sieve of consecutive odd integers. Only 24 starting positions of
three or more digits need a further digit check or a short prime witness.

For longer words let P be the product of the digits. Take three consecutive
intervals of length floor(P/3) immediately after the word's value. In each
interval let E be the square of the positive part of 1 minus the normalized
sum of log q over primes q. All three deficits are 1 for a counterexample.
H1, H2 and H3 are open mean square estimates. They replace one factor 1/P
at a time by E at a cost of at most 13 times the digit count. The initial
sum over words of length d is at most 5^(-d), by factoring over the digits.
The final sum is therefore strictly below one for every d ≥ 9.
-/
namespace OMA.R_oeis_a157655_R1
open Finset OMA.S_oeis_a157655

def H1 : Prop :=
  ∀ d : ℕ, 9 ≤ d →
    let v := fun w : Fin d → Fin 8 => Nat.ofDigits 10 (List.ofFn fun i => (w i).val+2)
    let P := fun w : Fin d → Fin 8 => ∏ i, ((w i).val+2)
    let E := fun (w : Fin d → Fin 8) (j : ℕ) =>
      let L := P w / 3
      let I := Ioc (v w + j*L) (v w + (j+1)*L)
      (max 0 (1 - (∑ q ∈ I.filter Nat.Prime, Real.log q) / L))^2
    (∑ w, ((P w : ℝ)⁻¹)^2 * E w 0) ≤ (13:ℝ)*d * ∑ w, ((P w : ℝ)⁻¹)^3

def H2 : Prop :=
  ∀ d : ℕ, 9 ≤ d →
    let v := fun w : Fin d → Fin 8 => Nat.ofDigits 10 (List.ofFn fun i => (w i).val+2)
    let P := fun w : Fin d → Fin 8 => ∏ i, ((w i).val+2)
    let E := fun (w : Fin d → Fin 8) (j : ℕ) =>
      let L := P w / 3
      let I := Ioc (v w + j*L) (v w + (j+1)*L)
      (max 0 (1 - (∑ q ∈ I.filter Nat.Prime, Real.log q) / L))^2
    (∑ w, (P w : ℝ)⁻¹ * E w 0 * E w 1) ≤ (13:ℝ)*d * ∑ w, ((P w : ℝ)⁻¹)^2 * E w 0

def H3 : Prop :=
  ∀ d : ℕ, 9 ≤ d →
    let v := fun w : Fin d → Fin 8 => Nat.ofDigits 10 (List.ofFn fun i => (w i).val+2)
    let P := fun w : Fin d → Fin 8 => ∏ i, ((w i).val+2)
    let E := fun (w : Fin d → Fin 8) (j : ℕ) =>
      let L := P w / 3
      let I := Ioc (v w + j*L) (v w + (j+1)*L)
      (max 0 (1 - (∑ q ∈ I.filter Nat.Prime, Real.log q) / L))^2
    (∑ w, E w 0 * E w 1 * E w 2) ≤ (13:ℝ)*d * ∑ w, (P w : ℝ)⁻¹ * E w 0 * E w 1


-- The analytic estimates lose at most 13d per interval. Each additional
-- digit saves a factor exceeding five on the initial product measure.
theorem digit_factor : (∑ i : Fin 8, (((i.val:ℝ)+2)⁻¹)^3) ≤ 1/5 := by
  norm_num [Fin.sum_univ_succ]

private def word {d : ℕ} (w : Fin d → Fin 8) := List.ofFn fun i => (w i).val + 2
private def scale {d : ℕ} (w : Fin d → Fin 8) := ∏ i, ((w i).val + 2)
private noncomputable def mass {d : ℕ} (w : Fin d → Fin 8) := (scale w : ℝ)⁻¹

private noncomputable def deficit {d : ℕ} (w : Fin d → Fin 8) (j : ℕ) : ℝ :=
  let p := Nat.ofDigits 10 (word w)
  let L := scale w / 3
  let I := Ioc (p+j*L) (p+(j+1)*L)
  (max 0 (1 - (∑ q ∈ I.filter Nat.Prime, Real.log q) / L))^2

theorem digits_mass (d : ℕ) :
    (∑ w : Fin d → Fin 8, mass w ^ 3) ≤ ((1:ℝ)/5)^d := by
  have hw (w : Fin d → Fin 8) : mass w ^ 3 = ∏ i, ((((w i).val:ℝ)+2)⁻¹)^3 := by
    unfold mass scale
    rw [prod_pow,prod_inv_distrib]
    push_cast
    rfl
  simp_rw [hw]
  rw [← Fintype.prod_sum (fun (_ : Fin d) (x : Fin 8) => (((x.val:ℝ)+2)⁻¹)^3),
      prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (by positivity) digit_factor _

private lemma margin (d : ℕ) (hd : 9 ≤ d) : (13*(d:ℝ))^3 < 5^d := by
  induction d,hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have h : (9:ℝ) ≤ d := by exact_mod_cast hd
    push_cast
    have ht : 13*((d:ℝ)+1) ≤ 3/2 * (13*d) := by linarith
    calc
      _ ≤ (3/2 * (13*(d:ℝ)))^3 := pow_le_pow_left₀ (by positivity) ht 3
      _ < _ := by rw [mul_pow,pow_succ (5:ℝ) d]; linarith [show 0 < (5:ℝ)^d by positivity]

private lemma total (h1 : H1) (h2 : H2) (h3 : H3) (d : ℕ) (hd : 9 ≤ d) :
    (∑ w : Fin d → Fin 8, deficit w 0 * deficit w 1 * deficit w 2) < 1 := by
  have h0 : 0 ≤ 13*(d:ℝ) := by positivity
  calc
    _ ≤ 13*(d:ℝ) * ∑ w : Fin d → Fin 8, mass w * deficit w 0 * deficit w 1 := h3 d hd
    _ ≤ 13*(d:ℝ) * (13*d * ∑ w : Fin d → Fin 8, mass w^2 * deficit w 0) :=
      mul_le_mul_of_nonneg_left (h2 d hd) h0
    _ ≤ 13*(d:ℝ) * (13*d * (13*d * ∑ w : Fin d → Fin 8, mass w^3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1 d hd) h0) h0
    _ = (13*(d:ℝ))^3 * ∑ w : Fin d → Fin 8, mass w^3 := by ring
    _ ≤ (13*(d:ℝ))^3 * (1/5)^d := mul_le_mul_of_nonneg_left (digits_mass d) (by positivity)
    _ < 1 := by
      rw [div_pow,one_pow,← div_eq_mul_one_div,div_lt_iff₀ (by positivity),one_mul]
      exact margin d hd

-- One bit for each odd integer 2*i+1, starting at index o.
private def dots (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => let a := dots p d; a ||| (a <<< (p <<< d))

private lemma dots_hit (p d k : ℕ) (hk : k < 2^d) :
    (dots p d).testBit (p*k) = true := by
  induction d generalizing k with
  | zero => simp only [pow_zero] at hk; simp [dots, show k = 0 by omega]
  | succ d ih =>
    rw [dots, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : k < 2^d
    · exact Or.inl (ih k h)
    rw [pow_succ] at hk
    right
    rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Bool.and_eq_true, decide_eq_true_eq,
      ← Nat.mul_sub]
    exact ⟨Nat.mul_le_mul_left _ (by omega),ih _ (by omega)⟩

private def stripe (o w p : ℕ) : ℕ :=
  let z := p^2/2
  let start := if z ≤ o then (z + p - o%p) % p else z-o
  dots p ((w/p).log2+1) <<< start

private lemma stripe_hit {o w p j : ℕ} (hp : 0 < p) (hj : j < w)
    (hs : p^2/2 ≤ o+j) (hd : p ∣ o+j-p^2/2) : (stripe o w p).testBit j = true := by
  let z := p^2/2
  let start := if z ≤ o then (z+p-o%p)%p else z-o
  have he : ∃ k : ℕ, j = start+p*k := by
    change p ∣ o+j-z at hd
    have hv := Nat.mod_lt o hp
    unfold start
    split
    · rename_i hh
      have hm : j % p = (z+p-o%p)%p := by
        have hcon : z ≡ o+j [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr hd
        have hl : o%p + (z+p-o%p) = z+p := by omega
        have ht : o ≡ o%p [MOD p] := by simp [Nat.ModEq]
        have hu : o+j ≡ o%p+(z+p-o%p) [MOD p] := by
          rw [hl]
          exact hcon.symm.trans (by simp [Nat.ModEq])
        exact ht.add_left_cancel hu
      exact ⟨j/p, by rw [← hm]; exact (Nat.mod_add_div j p).symm⟩
    · obtain ⟨k,hk⟩ := hd
      change z ≤ o+j at hs
      exact ⟨k,by omega⟩
  obtain ⟨k,hk⟩ := he
  have hle : k ≤ w/p := (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; omega)
  change ((dots p ((w/p).log2+1)) <<< start).testBit j = true
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq, hk, Nat.add_sub_cancel_left]
  exact ⟨by omega,dots_hit _ _ _ (hle.trans_lt Nat.lt_log2_self)⟩

-- Depth 13 covers odd least divisors of every composite below 16384².
-- The gcd test skips composites with a small factor.
private def cross (o w : ℕ) : ℕ → ℕ → ℕ
  | 0, a =>
    let p := 2*a+1
    if p = 1 then (if o = 0 then 1 else 0) else
    if p ≤ 91 ∨ p.gcd (Nat.factorial 91) = 1 then stripe o w p else 0
  | d+1, a =>
    let p := 2*a+1
    if 2*(o+w) ≤ p*p then 0 else
    cross o w d a ||| cross o w d (a + (1 <<< d))

private theorem cross_hit {o w p j : ℕ} (hp : p.Prime) (ho : Odd p) (hj : j < w)
    (hs : p^2 ≤ 2*(o+j)+1) (hd : p ∣ 2*(o+j)+1)
    (d a : ℕ) (hlo : a ≤ p/2) (hhi : p/2 < a+2^d) :
    (cross o w d a).testBit j = true := by
  induction d generalizing a with
  | zero =>
    simp only [pow_zero] at hhi
    have he : 2*a+1 = p := by have := Nat.odd_iff.mp ho; omega
    have ht : p ≤ 91 ∨ p.gcd (Nat.factorial 91) = 1 := by
      by_cases h : p ≤ 91
      · exact .inl h
      · exact .inr (hp.coprime_iff_not_dvd.mpr (by rwa [hp.dvd_factorial])).gcd_eq_one
    rw [cross, he, if_neg hp.ne_one, if_pos ht]
    apply stripe_hit hp.pos hj (by omega)
    have hsq : Odd (p^2) := ho.pow
    have hmod := Nat.odd_iff.mp hsq
    apply ho.coprime_two_left.symm.dvd_of_dvd_mul_left
    rw [show 2*(o+j-p^2/2) = 2*(o+j)+1-p^2 by omega]
    exact Nat.dvd_sub hd (dvd_pow_self p (by decide))
  | succ d ih =>
    have hm := Nat.mul_self_le_mul_self (show 2*a+1 ≤ p by have := Nat.odd_iff.mp ho; omega)
    rw [sq] at hs
    rw [pow_succ] at hhi
    rw [cross, if_neg (by omega), Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul]
    by_cases hl : p/2 < a+2^d
    · exact Or.inl (ih a hlo hl)
    · exact Or.inr (ih _ (by omega) (by omega))

private theorem composite_hit {o w j : ℕ} (hj : j < w) (hl : 2*(o+j)+1 < 16384^2)
    (hc : ¬(2*(o+j)+1).Prime) : (cross o w 13 0).testBit j = true := by
  by_cases hz : o+j = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hz
    have at_zero (d : ℕ) : (cross 0 w d 0).testBit 0 = true := by
      induction d with
      | zero => simp [cross]
      | succ d ih => rw [cross, if_neg (by omega),Nat.testBit_or,ih]; rfl
    exact at_zero 13
  let x := 2*(o+j)+1
  have hp := Nat.minFac_prime (show x ≠ 1 by unfold x; omega)
  have hd := Nat.minFac_dvd x
  have hs := Nat.minFac_sq_le_self (show 0 < x by unfold x; omega) hc
  have ho := hp.odd_of_ne_two (by intro e; rw [e] at hd; unfold x at hd; omega)
  have ht : x.minFac < 16384 := by
    by_contra! h
    exact hl.not_ge ((Nat.pow_le_pow_left h 2).trans hs)
  exact cross_hit hp ho hj hs hd 13 0 (Nat.zero_le _) (by omega)

private def bad (p : ℕ) : Prop := IsTerm p ∧ 1 ∉ Nat.digits 10 p

private lemma allowed {p : ℕ} (hb : bad p) (x : ℕ) (hx : x ∈ Nat.digits 10 p) :
    2 ≤ x ∧ x < 10 := by
  refine ⟨?_,Nat.digits_lt_base (by decide) hx⟩
  have h0 : x ≠ 0 := fun e => hb.1.2.1 (e ▸ hx)
  have h1 : x ≠ 1 := fun e => hb.2 (e ▸ hx)
  omega

private lemma desert {p : ℕ} (hb : bad p) {q : ℕ} (lo : p < q)
    (hi : q < p + (Nat.digits 10 p).sum + (Nat.digits 10 p).prod) : ¬q.Prime := by
  intro hq
  rw [← hb.1.2.2] at hi
  exact hi.not_ge (Nat.sInf_le (s:={j : ℕ | p < j ∧ j.Prime}) ⟨lo,hq⟩)

private lemma weight_min (l : List ℕ) (hl : ∀ x ∈ l, 2 ≤ x) :
    2*l.length ≤ l.sum ∧ 2^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    obtain ⟨hs,hp⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
    rw [List.length_cons,List.sum_cons,List.prod_cons,pow_succ']
    exact ⟨by omega,Nat.mul_le_mul ha hp⟩

private lemma gap_min {p d : ℕ} (hb : bad p) (hp : 2 < p) (hd : 10^d ≤ p) :
    3*2^d+2*d+3 ≤ (Nat.digits 10 p).sum+(Nat.digits 10 p).prod := by
  have hx := Nat.lt_base_pow_length_digits (m:=p) (by decide : 1 < 10)
  have hl : d < (Nat.digits 10 p).length := by
    exact lt_of_not_ge (fun he => (hd.trans_lt hx).not_ge (Nat.pow_le_pow_right (by decide) he))
  have he := Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) (by omega : 0 < p)
  rw [he,List.length_cons] at hl
  have hu := allowed hb
  rw [he] at hu
  have ha := (hu _ List.mem_cons_self).1
  have ho := hb.1.1.eq_two_or_odd.resolve_left hp.ne'
  have ha' : 3 ≤ p%10 := by omega
  obtain ⟨hs,hm⟩ := weight_min (Nat.digits 10 (p/10))
    (fun x hx => (hu x (List.mem_cons_of_mem _ hx)).1)
  have hc := Nat.mul_le_mul ha' ((Nat.pow_le_pow_right (by decide : 0 < 2) (show d ≤ _ by omega)).trans hm)
  rw [he,List.sum_cons,List.prod_cons]
  omega

-- For the six prime witnesses, only test divisors up to the square root.
private lemma witness_prime {q : ℕ} (h : 1 < q ∧ q.gcd q.sqrt.factorial = 1) : q.Prime := by
  by_contra hq
  have hc := Nat.coprime_iff_gcd_eq_one.mpr h.2
  have hd := (Nat.coprime_factorial_iff h.1.ne').mp hc
  exact hd.not_ge (Nat.le_sqrt.mpr (by simpa only [sq] using Nat.minFac_sq_le_self (by omega) hq))

private def bypass (p q : ℕ) : Bool :=
  decide (0 ∈ Nat.digits 10 p ∨ 1 ∈ Nat.digits 10 p ∨
    (p < q ∧ q < p + (Nat.digits 10 p).sum + (Nat.digits 10 p).prod ∧
      1 < q ∧ q.gcd q.sqrt.factorial = 1))

private lemma bypass_ok {p q : ℕ} (h : bypass p q = true) : ¬bad p := by
  intro hb
  rcases of_decide_eq_true h with h0|h1|⟨lo,hi,hq⟩
  · exact hb.1.2.1 h0
  · exact hb.2 h1
  · exact desert hb lo hi (witness_prime hq)

set_option maxRecDepth 4000 in
private lemma two_digits {p : ℕ} (hp : p < 100) : ¬bad p := by
  have h : ∀ i : Fin 100, 2 ≤ i.val → ∃ j : Fin 20, bypass i.val (i.val+j.val) = true := by
    decide +kernel
  intro hb
  obtain ⟨j,hj⟩ := h ⟨p,hp⟩ hb.1.1.two_le
  exact bypass_ok hj hb

-- Keep the bits followed by k consecutive marked odd numbers.
private def run (z : ℕ) : ℕ → ℕ
  | 0 => z
  | k+1 => run z k &&& (z >>> (k+1))

private lemma run_hit (z k j : ℕ) (h : ∀ i ≤ k, z.testBit (j+i) = true) :
    (run z k).testBit j = true := by
  induction k with
  | zero => exact h 0 le_rfl
  | succ k ih =>
    rw [run,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight]
    exact ⟨ih (fun i hi => h i (by omega)),by rw [add_comm]; exact h _ le_rfl⟩

private def waived (o : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p,q)::s =>
    let z := waived o s
    if 2*(o+(p/2-o))+1 = p ∧ bypass p q = true then z ||| (1 <<< (p/2-o)) else z

private lemma waived_ok {o j : ℕ} (s : List (ℕ × ℕ)) (h : (waived o s).testBit j = true) :
    ¬bad (2*(o+j)+1) := by
  induction s with
  | nil => simp [waived] at h
  | cons u s ih =>
    obtain ⟨p,q⟩ := u
    simp only [waived] at h
    split at h
    · rename_i he
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h
      rcases h with h|h
      · exact ih h
      · have : j = p/2-o := by simpa [eq_comm] using h
        rw [this,he.1]
        exact bypass_ok he.2
    · exact ih h

private def clear (o w k : ℕ) (s : List (ℕ × ℕ)) : Bool :=
  let z := cross (o+1) (w+k) 13 0
  let u := run z k &&& ((1 <<< w)-1)
  decide (u &&& waived o s = u)

private def Zone (d a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → 10^d ≤ 2*i+1 → ¬bad (2*i+1)

private theorem check_zone {d a b k : ℕ} (s : List (ℕ × ℕ))
    (h : clear a (b-a) k s = true) (ha : 50 ≤ a := by decide)
    (hbound : 2*(b+k)+1 < 16384^2 := by decide)
    (hk : 2*(k+1) < 3*2^d+2*d+3 := by decide) : Zone d a b := by
  intro i hi hbi hd hb
  let j := i-a
  let z := cross (a+1) (b-a+k) 13 0
  have hg := gap_min hb (by omega) hd
  have hrun : (run z k).testBit j = true := by
    apply run_hit
    intro r hr
    have hq : 2*(a+1+(j+r))+1 = 2*i+1+2*(r+1) := by unfold j; omega
    exact composite_hit (by unfold j; omega) (by omega) (desert hb (by omega) (by omega))
  let u := run z k &&& ((1 <<< (b-a))-1)
  have hu : u.testBit j = true := by
    have hj : j < b-a := by unfold j; omega
    simp [u,hrun,Nat.shiftLeft_eq,hj]
  have he : u &&& waived a s = u := of_decide_eq_true h
  have hw := congrArg (fun v : ℕ => v.testBit j) he
  simp only [Nat.testBit_and,hu,Bool.true_and] at hw
  apply waived_ok s hw
  rwa [show a+j = i by unfold j; omega]

private theorem join_zone {d a b c : ℕ} (x : Zone d a b) (y : Zone d b c) : Zone d a c := by
  intro i hlo hhi
  rcases lt_or_ge i b with h|h
  · exact x _ hlo h
  · exact y _ h hhi
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem band2 : Zone 2 50 500 := by
  have z0 : Zone 2 50 500 := check_zone (k:=8) [(887, 907)] (by decide +kernel)
  exact z0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem band3 : Zone 3 500 5000 := by
  have z0 : Zone 3 500 5000 := check_zone (k:=15) [(1327, 0), (8467, 8501), (9551, 0), (9553, 9587), (9973, 10007)] (by decide +kernel)
  exact z0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem band4 : Zone 4 5000 50000 := by
  have z0 : Zone 4 5000 50000 := check_zone (k:=28) [(31397, 0), (31399, 0), (31401, 0), (31403, 0), (31405, 0), (31407, 0), (31409, 0), (34061, 0), (34063, 0), (43331, 0), (89689, 89753), (89691, 0), (89693, 89753)] (by decide +kernel)
  exact z0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem band5 : Zone 5 50000 500000 := by
  have z0 : Zone 5 50000 312144 := check_zone (k:=53) [(370261, 0), (370263, 0), (492113, 0), (492115, 0), (492117, 0)] (by decide +kernel)
  have z1 : Zone 5 312144 500000 := check_zone (k:=53) [] (by decide +kernel)
  exact (join_zone z0 z1)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem band6 : Zone 6 500000 5000000 := by
  have z0 : Zone 6 500000 762144 := check_zone (k:=102) [] (by decide +kernel)
  have z1 : Zone 6 762144 1024288 := check_zone (k:=102) [] (by decide +kernel)
  have z2 : Zone 6 1024288 1286432 := check_zone (k:=102) [] (by decide +kernel)
  have z3 : Zone 6 1286432 1548576 := check_zone (k:=102) [] (by decide +kernel)
  have z4 : Zone 6 1548576 1810720 := check_zone (k:=102) [] (by decide +kernel)
  have z5 : Zone 6 1810720 2072864 := check_zone (k:=102) [] (by decide +kernel)
  have z6 : Zone 6 2072864 2335008 := check_zone (k:=102) [] (by decide +kernel)
  have z7 : Zone 6 2335008 2597152 := check_zone (k:=102) [] (by decide +kernel)
  have z8 : Zone 6 2597152 2859296 := check_zone (k:=102) [] (by decide +kernel)
  have z9 : Zone 6 2859296 3121440 := check_zone (k:=102) [] (by decide +kernel)
  have z10 : Zone 6 3121440 3383584 := check_zone (k:=102) [] (by decide +kernel)
  have z11 : Zone 6 3383584 3645728 := check_zone (k:=102) [] (by decide +kernel)
  have z12 : Zone 6 3645728 3907872 := check_zone (k:=102) [] (by decide +kernel)
  have z13 : Zone 6 3907872 4170016 := check_zone (k:=102) [] (by decide +kernel)
  have z14 : Zone 6 4170016 4432160 := check_zone (k:=102) [] (by decide +kernel)
  have z15 : Zone 6 4432160 4694304 := check_zone (k:=102) [] (by decide +kernel)
  have z16 : Zone 6 4694304 4956448 := check_zone (k:=102) [] (by decide +kernel)
  have z17 : Zone 6 4956448 5000000 := check_zone (k:=102) [] (by decide +kernel)
  exact (join_zone (join_zone (join_zone (join_zone z0 z1) (join_zone z2 z3)) (join_zone (join_zone z4 z5) (join_zone z6 (join_zone z7 z8)))) (join_zone (join_zone (join_zone z9 z10) (join_zone z11 z12)) (join_zone (join_zone z13 z14) (join_zone z15 (join_zone z16 z17)))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem band7 : Zone 7 5000000 50000000 := by
  have z0 : Zone 7 5000000 5262144 := check_zone (k:=199) [] (by decide +kernel)
  have z1 : Zone 7 5262144 5524288 := check_zone (k:=199) [] (by decide +kernel)
  have z2 : Zone 7 5524288 5786432 := check_zone (k:=199) [] (by decide +kernel)
  have z3 : Zone 7 5786432 6048576 := check_zone (k:=199) [] (by decide +kernel)
  have z4 : Zone 7 6048576 6310720 := check_zone (k:=199) [] (by decide +kernel)
  have z5 : Zone 7 6310720 6572864 := check_zone (k:=199) [] (by decide +kernel)
  have z6 : Zone 7 6572864 6835008 := check_zone (k:=199) [] (by decide +kernel)
  have z7 : Zone 7 6835008 7097152 := check_zone (k:=199) [] (by decide +kernel)
  have z8 : Zone 7 7097152 7359296 := check_zone (k:=199) [] (by decide +kernel)
  have z9 : Zone 7 7359296 7621440 := check_zone (k:=199) [] (by decide +kernel)
  have z10 : Zone 7 7621440 7883584 := check_zone (k:=199) [] (by decide +kernel)
  have z11 : Zone 7 7883584 8145728 := check_zone (k:=199) [] (by decide +kernel)
  have z12 : Zone 7 8145728 8407872 := check_zone (k:=199) [] (by decide +kernel)
  have z13 : Zone 7 8407872 8670016 := check_zone (k:=199) [] (by decide +kernel)
  have z14 : Zone 7 8670016 8932160 := check_zone (k:=199) [] (by decide +kernel)
  have z15 : Zone 7 8932160 9194304 := check_zone (k:=199) [] (by decide +kernel)
  have z16 : Zone 7 9194304 9456448 := check_zone (k:=199) [] (by decide +kernel)
  have z17 : Zone 7 9456448 9718592 := check_zone (k:=199) [] (by decide +kernel)
  have z18 : Zone 7 9718592 9980736 := check_zone (k:=199) [] (by decide +kernel)
  have z19 : Zone 7 9980736 10242880 := check_zone (k:=199) [] (by decide +kernel)
  have z20 : Zone 7 10242880 10505024 := check_zone (k:=199) [] (by decide +kernel)
  have z21 : Zone 7 10505024 10767168 := check_zone (k:=199) [] (by decide +kernel)
  have z22 : Zone 7 10767168 11029312 := check_zone (k:=199) [] (by decide +kernel)
  have z23 : Zone 7 11029312 11291456 := check_zone (k:=199) [] (by decide +kernel)
  have z24 : Zone 7 11291456 11553600 := check_zone (k:=199) [] (by decide +kernel)
  have z25 : Zone 7 11553600 11815744 := check_zone (k:=199) [] (by decide +kernel)
  have z26 : Zone 7 11815744 12077888 := check_zone (k:=199) [] (by decide +kernel)
  have z27 : Zone 7 12077888 12340032 := check_zone (k:=199) [] (by decide +kernel)
  have z28 : Zone 7 12340032 12602176 := check_zone (k:=199) [] (by decide +kernel)
  have z29 : Zone 7 12602176 12864320 := check_zone (k:=199) [] (by decide +kernel)
  have z30 : Zone 7 12864320 13126464 := check_zone (k:=199) [] (by decide +kernel)
  have z31 : Zone 7 13126464 13388608 := check_zone (k:=199) [] (by decide +kernel)
  have z32 : Zone 7 13388608 13650752 := check_zone (k:=199) [] (by decide +kernel)
  have z33 : Zone 7 13650752 13912896 := check_zone (k:=199) [] (by decide +kernel)
  have z34 : Zone 7 13912896 14175040 := check_zone (k:=199) [] (by decide +kernel)
  have z35 : Zone 7 14175040 14437184 := check_zone (k:=199) [] (by decide +kernel)
  have z36 : Zone 7 14437184 14699328 := check_zone (k:=199) [] (by decide +kernel)
  have z37 : Zone 7 14699328 14961472 := check_zone (k:=199) [] (by decide +kernel)
  have z38 : Zone 7 14961472 15223616 := check_zone (k:=199) [] (by decide +kernel)
  have z39 : Zone 7 15223616 15485760 := check_zone (k:=199) [] (by decide +kernel)
  have z40 : Zone 7 15485760 15747904 := check_zone (k:=199) [] (by decide +kernel)
  have z41 : Zone 7 15747904 16010048 := check_zone (k:=199) [] (by decide +kernel)
  have z42 : Zone 7 16010048 16272192 := check_zone (k:=199) [] (by decide +kernel)
  have z43 : Zone 7 16272192 16534336 := check_zone (k:=199) [] (by decide +kernel)
  have z44 : Zone 7 16534336 16796480 := check_zone (k:=199) [] (by decide +kernel)
  have z45 : Zone 7 16796480 17058624 := check_zone (k:=199) [] (by decide +kernel)
  have z46 : Zone 7 17058624 17320768 := check_zone (k:=199) [] (by decide +kernel)
  have z47 : Zone 7 17320768 17582912 := check_zone (k:=199) [] (by decide +kernel)
  have z48 : Zone 7 17582912 17845056 := check_zone (k:=199) [] (by decide +kernel)
  have z49 : Zone 7 17845056 18107200 := check_zone (k:=199) [] (by decide +kernel)
  have z50 : Zone 7 18107200 18369344 := check_zone (k:=199) [] (by decide +kernel)
  have z51 : Zone 7 18369344 18631488 := check_zone (k:=199) [] (by decide +kernel)
  have z52 : Zone 7 18631488 18893632 := check_zone (k:=199) [] (by decide +kernel)
  have z53 : Zone 7 18893632 19155776 := check_zone (k:=199) [] (by decide +kernel)
  have z54 : Zone 7 19155776 19417920 := check_zone (k:=199) [] (by decide +kernel)
  have z55 : Zone 7 19417920 19680064 := check_zone (k:=199) [] (by decide +kernel)
  have z56 : Zone 7 19680064 19942208 := check_zone (k:=199) [] (by decide +kernel)
  have z57 : Zone 7 19942208 20204352 := check_zone (k:=199) [] (by decide +kernel)
  have z58 : Zone 7 20204352 20466496 := check_zone (k:=199) [] (by decide +kernel)
  have z59 : Zone 7 20466496 20728640 := check_zone (k:=199) [] (by decide +kernel)
  have z60 : Zone 7 20728640 20990784 := check_zone (k:=199) [] (by decide +kernel)
  have z61 : Zone 7 20990784 21252928 := check_zone (k:=199) [] (by decide +kernel)
  have z62 : Zone 7 21252928 21515072 := check_zone (k:=199) [] (by decide +kernel)
  have z63 : Zone 7 21515072 21777216 := check_zone (k:=199) [] (by decide +kernel)
  have z64 : Zone 7 21777216 22039360 := check_zone (k:=199) [] (by decide +kernel)
  have z65 : Zone 7 22039360 22301504 := check_zone (k:=199) [] (by decide +kernel)
  have z66 : Zone 7 22301504 22563648 := check_zone (k:=199) [] (by decide +kernel)
  have z67 : Zone 7 22563648 22825792 := check_zone (k:=199) [] (by decide +kernel)
  have z68 : Zone 7 22825792 23087936 := check_zone (k:=199) [] (by decide +kernel)
  have z69 : Zone 7 23087936 23350080 := check_zone (k:=199) [] (by decide +kernel)
  have z70 : Zone 7 23350080 23612224 := check_zone (k:=199) [] (by decide +kernel)
  have z71 : Zone 7 23612224 23874368 := check_zone (k:=199) [] (by decide +kernel)
  have z72 : Zone 7 23874368 24136512 := check_zone (k:=199) [] (by decide +kernel)
  have z73 : Zone 7 24136512 24398656 := check_zone (k:=199) [] (by decide +kernel)
  have z74 : Zone 7 24398656 24660800 := check_zone (k:=199) [] (by decide +kernel)
  have z75 : Zone 7 24660800 24922944 := check_zone (k:=199) [] (by decide +kernel)
  have z76 : Zone 7 24922944 25185088 := check_zone (k:=199) [] (by decide +kernel)
  have z77 : Zone 7 25185088 25447232 := check_zone (k:=199) [] (by decide +kernel)
  have z78 : Zone 7 25447232 25709376 := check_zone (k:=199) [] (by decide +kernel)
  have z79 : Zone 7 25709376 25971520 := check_zone (k:=199) [] (by decide +kernel)
  have z80 : Zone 7 25971520 26233664 := check_zone (k:=199) [] (by decide +kernel)
  have z81 : Zone 7 26233664 26495808 := check_zone (k:=199) [] (by decide +kernel)
  have z82 : Zone 7 26495808 26757952 := check_zone (k:=199) [] (by decide +kernel)
  have z83 : Zone 7 26757952 27020096 := check_zone (k:=199) [] (by decide +kernel)
  have z84 : Zone 7 27020096 27282240 := check_zone (k:=199) [] (by decide +kernel)
  have z85 : Zone 7 27282240 27544384 := check_zone (k:=199) [] (by decide +kernel)
  have z86 : Zone 7 27544384 27806528 := check_zone (k:=199) [] (by decide +kernel)
  have z87 : Zone 7 27806528 28068672 := check_zone (k:=199) [] (by decide +kernel)
  have z88 : Zone 7 28068672 28330816 := check_zone (k:=199) [] (by decide +kernel)
  have z89 : Zone 7 28330816 28592960 := check_zone (k:=199) [] (by decide +kernel)
  have z90 : Zone 7 28592960 28855104 := check_zone (k:=199) [] (by decide +kernel)
  have z91 : Zone 7 28855104 29117248 := check_zone (k:=199) [] (by decide +kernel)
  have z92 : Zone 7 29117248 29379392 := check_zone (k:=199) [] (by decide +kernel)
  have z93 : Zone 7 29379392 29641536 := check_zone (k:=199) [] (by decide +kernel)
  have z94 : Zone 7 29641536 29903680 := check_zone (k:=199) [] (by decide +kernel)
  have z95 : Zone 7 29903680 30165824 := check_zone (k:=199) [] (by decide +kernel)
  have z96 : Zone 7 30165824 30427968 := check_zone (k:=199) [] (by decide +kernel)
  have z97 : Zone 7 30427968 30690112 := check_zone (k:=199) [] (by decide +kernel)
  have z98 : Zone 7 30690112 30952256 := check_zone (k:=199) [] (by decide +kernel)
  have z99 : Zone 7 30952256 31214400 := check_zone (k:=199) [] (by decide +kernel)
  have z100 : Zone 7 31214400 31476544 := check_zone (k:=199) [] (by decide +kernel)
  have z101 : Zone 7 31476544 31738688 := check_zone (k:=199) [] (by decide +kernel)
  have z102 : Zone 7 31738688 32000832 := check_zone (k:=199) [] (by decide +kernel)
  have z103 : Zone 7 32000832 32262976 := check_zone (k:=199) [] (by decide +kernel)
  have z104 : Zone 7 32262976 32525120 := check_zone (k:=199) [] (by decide +kernel)
  have z105 : Zone 7 32525120 32787264 := check_zone (k:=199) [] (by decide +kernel)
  have z106 : Zone 7 32787264 33049408 := check_zone (k:=199) [] (by decide +kernel)
  have z107 : Zone 7 33049408 33311552 := check_zone (k:=199) [] (by decide +kernel)
  have z108 : Zone 7 33311552 33573696 := check_zone (k:=199) [] (by decide +kernel)
  have z109 : Zone 7 33573696 33835840 := check_zone (k:=199) [] (by decide +kernel)
  have z110 : Zone 7 33835840 34097984 := check_zone (k:=199) [] (by decide +kernel)
  have z111 : Zone 7 34097984 34360128 := check_zone (k:=199) [] (by decide +kernel)
  have z112 : Zone 7 34360128 34622272 := check_zone (k:=199) [] (by decide +kernel)
  have z113 : Zone 7 34622272 34884416 := check_zone (k:=199) [] (by decide +kernel)
  have z114 : Zone 7 34884416 35146560 := check_zone (k:=199) [] (by decide +kernel)
  have z115 : Zone 7 35146560 35408704 := check_zone (k:=199) [] (by decide +kernel)
  have z116 : Zone 7 35408704 35670848 := check_zone (k:=199) [] (by decide +kernel)
  have z117 : Zone 7 35670848 35932992 := check_zone (k:=199) [] (by decide +kernel)
  have z118 : Zone 7 35932992 36195136 := check_zone (k:=199) [] (by decide +kernel)
  have z119 : Zone 7 36195136 36457280 := check_zone (k:=199) [] (by decide +kernel)
  have z120 : Zone 7 36457280 36719424 := check_zone (k:=199) [] (by decide +kernel)
  have z121 : Zone 7 36719424 36981568 := check_zone (k:=199) [] (by decide +kernel)
  have z122 : Zone 7 36981568 37243712 := check_zone (k:=199) [] (by decide +kernel)
  have z123 : Zone 7 37243712 37505856 := check_zone (k:=199) [] (by decide +kernel)
  have z124 : Zone 7 37505856 37768000 := check_zone (k:=199) [] (by decide +kernel)
  have z125 : Zone 7 37768000 38030144 := check_zone (k:=199) [] (by decide +kernel)
  have z126 : Zone 7 38030144 38292288 := check_zone (k:=199) [] (by decide +kernel)
  have z127 : Zone 7 38292288 38554432 := check_zone (k:=199) [] (by decide +kernel)
  have z128 : Zone 7 38554432 38816576 := check_zone (k:=199) [] (by decide +kernel)
  have z129 : Zone 7 38816576 39078720 := check_zone (k:=199) [] (by decide +kernel)
  have z130 : Zone 7 39078720 39340864 := check_zone (k:=199) [] (by decide +kernel)
  have z131 : Zone 7 39340864 39603008 := check_zone (k:=199) [] (by decide +kernel)
  have z132 : Zone 7 39603008 39865152 := check_zone (k:=199) [] (by decide +kernel)
  have z133 : Zone 7 39865152 40127296 := check_zone (k:=199) [] (by decide +kernel)
  have z134 : Zone 7 40127296 40389440 := check_zone (k:=199) [] (by decide +kernel)
  have z135 : Zone 7 40389440 40651584 := check_zone (k:=199) [] (by decide +kernel)
  have z136 : Zone 7 40651584 40913728 := check_zone (k:=199) [] (by decide +kernel)
  have z137 : Zone 7 40913728 41175872 := check_zone (k:=199) [] (by decide +kernel)
  have z138 : Zone 7 41175872 41438016 := check_zone (k:=199) [] (by decide +kernel)
  have z139 : Zone 7 41438016 41700160 := check_zone (k:=199) [] (by decide +kernel)
  have z140 : Zone 7 41700160 41962304 := check_zone (k:=199) [] (by decide +kernel)
  have z141 : Zone 7 41962304 42224448 := check_zone (k:=199) [] (by decide +kernel)
  have z142 : Zone 7 42224448 42486592 := check_zone (k:=199) [] (by decide +kernel)
  have z143 : Zone 7 42486592 42748736 := check_zone (k:=199) [] (by decide +kernel)
  have z144 : Zone 7 42748736 43010880 := check_zone (k:=199) [] (by decide +kernel)
  have z145 : Zone 7 43010880 43273024 := check_zone (k:=199) [] (by decide +kernel)
  have z146 : Zone 7 43273024 43535168 := check_zone (k:=199) [] (by decide +kernel)
  have z147 : Zone 7 43535168 43797312 := check_zone (k:=199) [] (by decide +kernel)
  have z148 : Zone 7 43797312 44059456 := check_zone (k:=199) [] (by decide +kernel)
  have z149 : Zone 7 44059456 44321600 := check_zone (k:=199) [] (by decide +kernel)
  have z150 : Zone 7 44321600 44583744 := check_zone (k:=199) [] (by decide +kernel)
  have z151 : Zone 7 44583744 44845888 := check_zone (k:=199) [] (by decide +kernel)
  have z152 : Zone 7 44845888 45108032 := check_zone (k:=199) [] (by decide +kernel)
  have z153 : Zone 7 45108032 45370176 := check_zone (k:=199) [] (by decide +kernel)
  have z154 : Zone 7 45370176 45632320 := check_zone (k:=199) [] (by decide +kernel)
  have z155 : Zone 7 45632320 45894464 := check_zone (k:=199) [] (by decide +kernel)
  have z156 : Zone 7 45894464 46156608 := check_zone (k:=199) [] (by decide +kernel)
  have z157 : Zone 7 46156608 46418752 := check_zone (k:=199) [] (by decide +kernel)
  have z158 : Zone 7 46418752 46680896 := check_zone (k:=199) [] (by decide +kernel)
  have z159 : Zone 7 46680896 46943040 := check_zone (k:=199) [] (by decide +kernel)
  have z160 : Zone 7 46943040 47205184 := check_zone (k:=199) [] (by decide +kernel)
  have z161 : Zone 7 47205184 47467328 := check_zone (k:=199) [] (by decide +kernel)
  have z162 : Zone 7 47467328 47729472 := check_zone (k:=199) [] (by decide +kernel)
  have z163 : Zone 7 47729472 47991616 := check_zone (k:=199) [] (by decide +kernel)
  have z164 : Zone 7 47991616 48253760 := check_zone (k:=199) [] (by decide +kernel)
  have z165 : Zone 7 48253760 48515904 := check_zone (k:=199) [] (by decide +kernel)
  have z166 : Zone 7 48515904 48778048 := check_zone (k:=199) [] (by decide +kernel)
  have z167 : Zone 7 48778048 49040192 := check_zone (k:=199) [] (by decide +kernel)
  have z168 : Zone 7 49040192 49302336 := check_zone (k:=199) [] (by decide +kernel)
  have z169 : Zone 7 49302336 49564480 := check_zone (k:=199) [] (by decide +kernel)
  have z170 : Zone 7 49564480 49826624 := check_zone (k:=199) [] (by decide +kernel)
  have z171 : Zone 7 49826624 50000000 := check_zone (k:=199) [] (by decide +kernel)
  exact (join_zone (join_zone (join_zone (join_zone (join_zone (join_zone (join_zone z0 z1) (join_zone z2 (join_zone z3 z4))) (join_zone (join_zone z5 z6) (join_zone z7 (join_zone z8 z9)))) (join_zone (join_zone (join_zone z10 z11) (join_zone z12 (join_zone z13 z14))) (join_zone (join_zone z15 (join_zone z16 z17)) (join_zone z18 (join_zone z19 z20))))) (join_zone (join_zone (join_zone (join_zone z21 z22) (join_zone z23 (join_zone z24 z25))) (join_zone (join_zone z26 (join_zone z27 z28)) (join_zone z29 (join_zone z30 z31)))) (join_zone (join_zone (join_zone z32 z33) (join_zone z34 (join_zone z35 z36))) (join_zone (join_zone z37 (join_zone z38 z39)) (join_zone z40 (join_zone z41 z42)))))) (join_zone (join_zone (join_zone (join_zone (join_zone z43 z44) (join_zone z45 (join_zone z46 z47))) (join_zone (join_zone z48 z49) (join_zone z50 (join_zone z51 z52)))) (join_zone (join_zone (join_zone z53 z54) (join_zone z55 (join_zone z56 z57))) (join_zone (join_zone z58 (join_zone z59 z60)) (join_zone z61 (join_zone z62 z63))))) (join_zone (join_zone (join_zone (join_zone z64 z65) (join_zone z66 (join_zone z67 z68))) (join_zone (join_zone z69 (join_zone z70 z71)) (join_zone z72 (join_zone z73 z74)))) (join_zone (join_zone (join_zone z75 z76) (join_zone z77 (join_zone z78 z79))) (join_zone (join_zone z80 (join_zone z81 z82)) (join_zone z83 (join_zone z84 z85))))))) (join_zone (join_zone (join_zone (join_zone (join_zone (join_zone z86 z87) (join_zone z88 (join_zone z89 z90))) (join_zone (join_zone z91 z92) (join_zone z93 (join_zone z94 z95)))) (join_zone (join_zone (join_zone z96 z97) (join_zone z98 (join_zone z99 z100))) (join_zone (join_zone z101 (join_zone z102 z103)) (join_zone z104 (join_zone z105 z106))))) (join_zone (join_zone (join_zone (join_zone z107 z108) (join_zone z109 (join_zone z110 z111))) (join_zone (join_zone z112 (join_zone z113 z114)) (join_zone z115 (join_zone z116 z117)))) (join_zone (join_zone (join_zone z118 z119) (join_zone z120 (join_zone z121 z122))) (join_zone (join_zone z123 (join_zone z124 z125)) (join_zone z126 (join_zone z127 z128)))))) (join_zone (join_zone (join_zone (join_zone (join_zone z129 z130) (join_zone z131 (join_zone z132 z133))) (join_zone (join_zone z134 z135) (join_zone z136 (join_zone z137 z138)))) (join_zone (join_zone (join_zone z139 z140) (join_zone z141 (join_zone z142 z143))) (join_zone (join_zone z144 (join_zone z145 z146)) (join_zone z147 (join_zone z148 z149))))) (join_zone (join_zone (join_zone (join_zone z150 z151) (join_zone z152 (join_zone z153 z154))) (join_zone (join_zone z155 (join_zone z156 z157)) (join_zone z158 (join_zone z159 z160)))) (join_zone (join_zone (join_zone z161 z162) (join_zone z163 (join_zone z164 z165))) (join_zone (join_zone z166 (join_zone z167 z168)) (join_zone z169 (join_zone z170 z171))))))))

private theorem no_small {p : ℕ} (hp : p < 10^8) : ¬bad p := by
  intro hb
  by_cases ht : p < 100
  · exact two_digits ht hb
  obtain ⟨i,rfl⟩ := hb.1.1.odd_of_ne_two (by omega)
  by_cases h2 : i < 500
  · exact band2 i (by omega) (by omega) (by omega) hb
  by_cases h3 : i < 5000
  · exact band3 i (by omega) (by omega) (by omega) hb
  by_cases h4 : i < 50000
  · exact band4 i (by omega) (by omega) (by omega) hb
  by_cases h5 : i < 500000
  · exact band5 i (by omega) (by omega) (by omega) hb
  by_cases h6 : i < 5000000
  · exact band6 i (by omega) (by omega) (by omega) hb
  exact band7 i (by omega) (by omega) (by omega) hb

private lemma encode {p : ℕ} (hb : bad p) :
    ∃ w : Fin (Nat.digits 10 p).length → Fin 8, word w = Nat.digits 10 p := by
  let l := Nat.digits 10 p
  have hh (i : Fin l.length) := allowed hb _ (l.get_mem i)
  let w : Fin l.length → Fin 8 := fun i => ⟨l.get i - 2,by have := hh i; omega⟩
  refine ⟨w,?_⟩
  change List.ofFn (fun i => (w i).val+2) = l
  have he : (fun i => (w i).val+2) = l.get := by
    funext i
    exact Nat.sub_add_cancel (hh i).1
  rw [he,List.ofFn_get]

private lemma shortfall {d p : ℕ} {w : Fin d → Fin 8} (hb : bad p)
    (he : word w = Nat.digits 10 p) (j : ℕ) (hj : j < 3) : deficit w j = 1 := by
  have hv : Nat.ofDigits 10 (word w) = p := by rw [he,Nat.ofDigits_digits]
  have hs : scale w = (Nat.digits 10 p).prod := by rw [← he,word,List.prod_ofFn]; rfl
  have ht : 0 < (Nat.digits 10 p).sum := by
    rw [Nat.digits_of_two_le_of_pos (by decide) hb.1.1.pos,List.sum_cons]
    have hmem : p%10 ∈ Nat.digits 10 p := by
      rw [Nat.digits_of_two_le_of_pos (by decide) hb.1.1.pos]; exact List.mem_cons_self
    have := allowed hb _ hmem
    omega
  let L := scale w/3
  have hle : (j+1)*L ≤ (Nat.digits 10 p).prod := by
    rw [← hs]
    exact (Nat.mul_le_mul_right L hj).trans (Nat.mul_div_le _ _)
  have hnone : ((Ioc (p+j*L) (p+(j+1)*L)).filter Nat.Prime) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨hI,hpr⟩ := mem_filter.mp hq
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hI
    exact desert hb (by omega) (by omega) hpr
  unfold deficit
  rw [hv]
  change (max 0 (1 - (∑ q ∈ (Ioc (p+j*L) (p+(j+1)*L)).filter Nat.Prime, Real.log q) / L))^2 = 1
  simp [hnone]

private theorem no_large (h1 : H1) (h2 : H2) (h3 : H3) {p : ℕ} (hp : 10^8 ≤ p) : ¬bad p := by
  intro hb
  let d := (Nat.digits 10 p).length
  have hd : 9 ≤ d := by
    by_contra! h
    exact (Nat.lt_base_pow_length_digits (m:=p) (by decide : 1 < 10)).not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < 10) (show d ≤ 8 by omega)).trans hp)
  obtain ⟨w,he⟩ := encode hb
  let f := fun u : Fin d → Fin 8 => deficit u 0 * deficit u 1 * deficit u 2
  have hu : f w = 1 := by
    unfold f
    rw [shortfall hb he 0 (by decide),shortfall hb he 1 (by decide),shortfall hb he 2 (by decide)]
    norm_num
  have ht := single_le_sum (f:=f) (fun u _ => by unfold f deficit; positivity) (mem_univ w)
  rw [hu] at ht
  exact (total h1 h2 h3 d hd).not_ge ht

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a157655.main := by
  intro h1 h2 h3 p hp
  by_contra h
  rcases lt_or_ge p (10^8) with ht|ht
  · exact no_small ht ⟨hp,h⟩
  · exact no_large h1 h2 h3 ht ⟨hp,h⟩

end OMA.R_oeis_a157655_R1
