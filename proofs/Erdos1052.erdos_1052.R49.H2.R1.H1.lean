import OMAReductions.R_Erdos1052_erdos_1052_R49_H2_R1
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R49.H2.R1.H1` (Hargrave Theorem 5.7, Fermat step).
Any unitary perfect number `n` whose unique repeated odd prime `z` satisfies `z >= 1269`
must have `(z, v_2(v_2(n))) = (65537, 4)` or `(167772161, 23)`.
-/

-- ===== from lean/ThmAStatement.lean =====
section

/-

A *closed squarefree configuration* is a finite set `Q` of odd primes such that, writing
`m = ∏ p` and `σ*(m) = ∏ (p+1)` (the unitary divisor sum of the squarefree number `m`),
the odd part of `σ*(m)` divides `m`.  Equivalently: `σ*(m) ∣ 2^B * m` for some `B`.

`rho Q = ∏ (1 + 1/p) = σ*(m)/m`.

Theorem A: `rho Q` is never `2`, and stays away from `2` by explicit amounts on both sides.
(If `2^a * m` is unitary perfect with `m` odd squarefree, then the prime set of `m` is closed
and `rho = 2 - 2/(2^a+1)`.)
-/

namespace OMA.P_Erdos1052_erdos_1052_R49_H2_R1_H1.ThmA

open Finset

/- `Q` is a set of odd primes and the odd part of `∏ (p+1)` divides `∏ p`. -/
def Closed (Q : Finset ℕ) : Prop :=
  (∀ p ∈ Q, p.Prime ∧ p ≠ 2) ∧ ∃ B : ℕ, (∏ p ∈ Q, (p + 1)) ∣ 2 ^ B * ∏ p ∈ Q, p

/- `σ*(m)/m` for `m = ∏_{p ∈ Q} p`. -/
def rho (Q : Finset ℕ) : ℚ := ∏ p ∈ Q, (1 + 1 / (p : ℚ))

/- Theorem A. -/
def TheoremA : Prop :=
  ∀ Q : Finset ℕ, Closed Q →
    rho Q ≠ 2 ∧
    (rho Q < 2 → 2 - rho Q > 1 / 17645000000) ∧
    (rho Q > 2 → rho Q - 2 ≥
      3279440713572311808638054941250 / 10889035739830310474041831533497555295967)

end OMA.P_Erdos1052_erdos_1052_R49_H2_R1_H1.ThmA

end
-- ===== from lean/ThmAChecker.lean =====
section
/-

A certificate is a binary tree.  A node is checked against a state `(rts, n, d, L)`:
`rts` = roots of the truncated configuration `Q ∩ [1, L)`, `n = ∏ (p+1)`, `d = ∏ p` over it.

* `U`  : `n/d > 2` and `n/d - 2 ≥ UN/UD`.
* `T`  : the tail bound certifies `rho < 2 - 1/NN`.
* `A L' ws t` : every candidate prime `2^b * ∏ S - 1` (`S ⊆ rts`) in `[L, L')` has a nontrivial
  divisor listed in `ws`; continue with `t` at level `L'`.
* `K S b t1 t2` : `L = 2^b * ∏ S - 1` is a candidate; `t1` handles `L ∈ Q`, `t2` handles `L ∉ Q`.
-/

namespace OMA.P_Erdos1052_erdos_1052_R49_H2_R1_H1.ThmA

inductive Cert where
  | U : Cert
  | T : Cert
  | A (L' : Nat) (ws : List Nat) (t : Cert) : Cert
  | K (S : List Nat) (b : Nat) (t1 t2 : Cert) : Cert

def lprod : List Nat → Nat
  | [] => 1
  | a :: l => a * lprod l

def subl : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => subl l ++ (subl l).map (fun s => a :: s)

def NN : Nat := 17645000000
def UN : Nat := 3279440713572311808638054941250
def UD : Nat := 10889035739830310474041831533497555295967

def TnOf (rts : List Nat) (L : Nat) : Nat := lprod (rts.map (fun r => max L (2 * r - 1) + 1))
def TdOf (rts : List Nat) (L : Nat) : Nat := lprod (rts.map (fun r => max L (2 * r - 1) - 1))

def tailOk (rts : List Nat) (n d L : Nat) : Bool :=
  decide (4 ≤ L) &&
  decide (n * (2 ^ (Nat.log2 L + 1) * TnOf rts L) * NN
      < (2 * NN - 1) * d * ((2 ^ (Nat.log2 L + 1) - 4) * TdOf rts L))

def candTest (y L L' : Nat) (ws : List Nat) : Bool :=
  !(decide (L ≤ y) && decide (y < L')) ||
    ws.any fun f => decide (1 < f) && decide (f < y) && (y % f == 0)

/- tests the candidates `2^b * D - 1` for `b = B, B-1, …`, stopping once `2^b * D ≤ L`. -/
def candLoop (D L L' : Nat) (ws : List Nat) : Nat → Bool
  | 0 => candTest (2 ^ 0 * D - 1) L L' ws
  | b + 1 => decide (2 ^ (b + 1) * D ≤ L) ||
      (candTest (2 ^ (b + 1) * D - 1) L L' ws && candLoop D L L' ws b)

def candOk (rts : List Nat) (L L' : Nat) (ws : List Nat) : Bool :=
  (subl rts).all fun S => candLoop (lprod S) L L' ws (Nat.log2 (L' / lprod S) + 1)

def check : Cert → List Nat → Nat → Nat → Nat → Bool
  | .U, _, n, d, _ => decide (2 * d < n) && decide (UN * d ≤ (n - 2 * d) * UD)
  | .T, rts, n, d, L => tailOk rts n d L
  | .A L' ws t, rts, n, d, L => decide (L ≤ L') && candOk rts L L' ws && check t rts n d L'
  | .K S b t1 t2, rts, n, d, L =>
      (2 ^ b * lprod S == L + 1) && S.all (fun s => rts.contains s) &&
      check t1 (rts.filter (fun r => !S.contains r) ++ [L]) (n * (L + 1)) (d * L) (L + 1) &&
      check t2 rts n d (L + 1)

end OMA.P_Erdos1052_erdos_1052_R49_H2_R1_H1.ThmA

end
-- ===== from lean/ThmASound.lean =====
section

/-

`Closed Q`  : Q is a finite set of odd primes and the odd part of ∏(p+1) divides ∏ p
              (stated as: ∏(p+1) ∣ 2^B * ∏ p for some B).
`rho Q`     : ∏ (1 + 1/p) = σ*(m)/m for m = ∏ p.
`Good Q`    : the conclusion of Theorem A.
`check_sound` : a certificate accepted by `check` proves `Good Q` for every closed `Q`.
-/


namespace OMA.P_Erdos1052_erdos_1052_R49_H2_R1_H1.ThmA

open Finset

/- ## Conclusion of Theorem A for one configuration -/

def Good (Q : Finset ℕ) : Prop :=
  rho Q ≠ 2 ∧ (rho Q < 2 → 2 - rho Q > 1 / 17645000000) ∧
  (rho Q > 2 → rho Q - 2 ≥
    3279440713572311808638054941250 / 10889035739830310474041831533497555295967)

/- ## Structure of closed configurations (L1-type facts) -/

theorem not_sq_dvd_prod_primes {q : ℕ} (hq : q.Prime) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    ¬ q ^ 2 ∣ ∏ p ∈ Q, p := by
  induction Q using Finset.induction_on with
  | empty =>
    intro h
    rw [Finset.prod_empty, Nat.dvd_one] at h
    have h4 : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq.two_le 2
    omega
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro h
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hQ p (Finset.mem_insert_of_mem hp)
    have hap : a.Prime := hQ a (Finset.mem_insert_self a s)
    by_cases hqa : q ∣ a
    · have hqa' : q = a := (Nat.prime_dvd_prime_iff_eq hq hap).1 hqa
      subst hqa'
      rw [pow_two] at h
      have h2 : q ∣ ∏ p ∈ s, p := Nat.dvd_of_mul_dvd_mul_left hq.pos h
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h2
      have h3 : q = r := (Nat.prime_dvd_prime_iff_eq hq (hs r hr)).1 hqr
      exact ha (h3 ▸ hr)
    · have hc : Nat.Coprime (q ^ 2) a :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hqa)
      exact ih hs (hc.dvd_of_dvd_mul_left h)

variable {Q : Finset ℕ}

theorem Closed.prime (h : Closed Q) {p : ℕ} (hp : p ∈ Q) : p.Prime := (h.1 p hp).1

theorem Closed.ne_two (h : Closed Q) {p : ℕ} (hp : p ∈ Q) : p ≠ 2 := (h.1 p hp).2

theorem Closed.odd (h : Closed Q) {p : ℕ} (hp : p ∈ Q) : Odd p :=
  (h.prime hp).odd_of_ne_two (h.ne_two hp)

theorem Closed.not_sq_dvd (h : Closed Q) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ q ^ 2 ∣ ∏ p ∈ Q, (p + 1) := by
  obtain ⟨hpr, B, hB⟩ := h
  intro hd
  have h2 : q ^ 2 ∣ 2 ^ B * ∏ p ∈ Q, p := hd.trans hB
  have hc : Nat.Coprime (q ^ 2) (2 ^ B) :=
    Nat.Coprime.pow 2 B ((Nat.coprime_primes hq Nat.prime_two).2 hq2)
  exact not_sq_dvd_prod_primes hq Q (fun p hp => (hpr p hp).1) (hc.dvd_of_dvd_mul_left h2)

/- every odd prime factor of `p+1` (`p ∈ Q`) lies in `Q` -/
theorem Closed.mem (h : Closed Q) {p q : ℕ} (hp : p ∈ Q) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ p + 1) : q ∈ Q := by
  obtain ⟨hpr, B, hB⟩ := h
  have h1 : q ∣ ∏ p ∈ Q, (p + 1) := hd.trans (Finset.dvd_prod_of_mem _ hp)
  have h2 : q ∣ 2 ^ B * ∏ p ∈ Q, p := h1.trans hB
  rcases (Nat.Prime.dvd_mul hq).1 h2 with h3 | h3
  · have h4 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h3)
    exact absurd h4 hq2
  · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h3
    have h4 : q = r := (Nat.prime_dvd_prime_iff_eq hq (hpr r hr).1).1 hqr
    exact h4 ▸ hr

/- unique supply: an odd prime divides at most one `p+1` -/
theorem Closed.parent_unique (h : Closed Q) {q p p' : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : p ∈ Q) (hp' : p' ∈ Q) (hd : q ∣ p + 1) (hd' : q ∣ p' + 1) : p = p' := by
  by_contra hne
  apply h.not_sq_dvd hq hq2
  have hsub : ({p, p'} : Finset ℕ) ⊆ Q := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have h1 : ∏ y ∈ ({p, p'} : Finset ℕ), (y + 1) ∣ ∏ y ∈ Q, (y + 1) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [Finset.prod_pair hne] at h1
  have h2 : q ^ 2 ∣ (p + 1) * (p' + 1) := by rw [pow_two]; exact mul_dvd_mul hd hd'
  exact h2.trans h1

theorem Closed.not_sq_dvd_succ (h : Closed Q) {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : p ∈ Q) : ¬ q ^ 2 ∣ p + 1 :=
  fun hd => h.not_sq_dvd hq hq2 (hd.trans (Finset.dvd_prod_of_mem _ hp))

/- ## Truncations, roots, children (L3, L4) -/

def below (Q : Finset ℕ) (L : ℕ) : Finset ℕ := Q.filter (· < L)

def roots (Q : Finset ℕ) (L : ℕ) : Finset ℕ :=
  (below Q L).filter (fun r => ∀ p ∈ below Q L, ¬ r ∣ p + 1)

def kids (Q : Finset ℕ) (x : ℕ) : Finset ℕ := Q.filter (· ∣ x + 1)

theorem mem_below {L y : ℕ} : y ∈ below Q L ↔ y ∈ Q ∧ y < L := by
  simp [below]

theorem mem_roots {L r : ℕ} :
    r ∈ roots Q L ↔ (r ∈ Q ∧ r < L) ∧ ∀ p, p ∈ Q → p < L → ¬ r ∣ p + 1 := by
  unfold roots
  rw [Finset.mem_filter, mem_below]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp hpL => h2 p (mem_below.2 ⟨hp, hpL⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp => h2 p (mem_below.1 hp).1 (mem_below.1 hp).2⟩

theorem mem_kids {x q : ℕ} : q ∈ kids Q x ↔ q ∈ Q ∧ q ∣ x + 1 := by
  simp [kids]

section step
variable {L x : ℕ} (h : Closed Q) (hx : x ∈ Q) (hLx : L ≤ x) (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y)
include h hx hLx hmin

theorem kids_lt {q : ℕ} (hq : q ∈ kids Q x) : q < L := by
  rw [mem_kids] at hq
  by_contra hcon
  have h1 : x ≤ q := hmin q hq.1 (not_lt.1 hcon)
  have h2 : q ≤ x + 1 := Nat.le_of_dvd (Nat.succ_pos x) hq.2
  obtain ⟨a, ha⟩ := h.odd hx
  obtain ⟨b, hb⟩ := h.odd hq.1
  have hxq : q = x := by omega
  subst hxq
  have h3 : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).1 hq.2
  have h4 := (h.prime hx).two_le
  have h5 := Nat.le_of_dvd one_pos h3
  omega

theorem kids_sub_roots {q : ℕ} (hq : q ∈ kids Q x) : q ∈ roots Q L := by
  have hlt := kids_lt h hx hLx hmin hq
  rw [mem_kids] at hq
  rw [mem_roots]
  refine ⟨⟨hq.1, hlt⟩, fun p hp hpL hd => ?_⟩
  have h1 := h.parent_unique (h.prime hq.1) (h.ne_two hq.1) hp hx hd hq.2
  omega

theorem below_succ : below Q (x + 1) = insert x (below Q L) := by
  let _ := h
  ext y
  simp only [mem_below, Finset.mem_insert]
  constructor
  · rintro ⟨hy, hyx⟩
    by_cases hyL : y < L
    · exact Or.inr ⟨hy, hyL⟩
    · left
      have h1 := hmin y hy (not_lt.1 hyL)
      omega
  · rintro (hyx | ⟨hy, hyL⟩)
    · rw [hyx]; exact ⟨hx, Nat.lt_succ_self _⟩
    · exact ⟨hy, by omega⟩

theorem roots_succ : roots Q (x + 1) = insert x (roots Q L \ kids Q x) := by
  ext r
  simp only [mem_roots, Finset.mem_insert, Finset.mem_sdiff, mem_kids]
  constructor
  · rintro ⟨⟨hr, hrx⟩, hroot⟩
    by_cases hrL : r < L
    · right
      refine ⟨⟨⟨hr, hrL⟩, fun p hp hpL => hroot p hp (by omega)⟩, ?_⟩
      rintro ⟨_, hd⟩
      exact hroot x hx (Nat.lt_succ_self x) hd
    · left
      have h1 := hmin r hr (not_lt.1 hrL)
      omega
  · rintro (hrx | ⟨⟨⟨hr, hrL⟩, hroot⟩, hnk⟩)
    · rw [hrx]
      refine ⟨⟨hx, Nat.lt_succ_self _⟩, fun p hp hpx hd => ?_⟩
      have h1 : x ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hd
      obtain ⟨a, ha⟩ := h.odd hx
      obtain ⟨b, hb⟩ := h.odd hp
      have hpx' : p = x := by omega
      rw [hpx'] at hd
      have h3 : x ∣ 1 := (Nat.dvd_add_right (dvd_refl x)).1 hd
      have h4 := (h.prime hx).two_le
      have h5 := Nat.le_of_dvd one_pos h3
      omega
    · refine ⟨⟨hr, by omega⟩, fun p hp hpx hd => ?_⟩
      by_cases hpL : p < L
      · exact hroot p hp hpL hd
      · have h1 := hmin p hp (not_lt.1 hpL)
        have hpx' : p = x := by omega
        rw [hpx'] at hd
        exact hnk ⟨hr, hd⟩

end step

/- L4: `x+1 = 2^b * ∏ (children of x)` -/
theorem succ_eq (h : Closed Q) {x : ℕ} (hx : x ∈ Q) :
    ∃ b, x + 1 = 2 ^ b * ∏ q ∈ kids Q x, q := by
  obtain ⟨b, m, hm, hxm0⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero x)
  have hxm : x + 1 = 2 ^ b * m := hxm0
  refine ⟨b, ?_⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have hodd : ¬ 2 ∣ m := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.2 hm
  have hsq : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hodd ((dvd_mul_right 2 2).trans hqq)
    apply h.not_sq_dvd_succ hq hq2 hx
    rw [pow_two, hxm]
    exact hqq.trans (dvd_mul_left _ _)
  have hk : m.primeFactors = kids Q x := by
    ext q
    rw [Nat.mem_primeFactors, mem_kids]
    constructor
    · rintro ⟨hq, hqm, _⟩
      have hq2 : q ≠ 2 := by
        rintro rfl
        exact hodd hqm
      have hd : q ∣ x + 1 := by
        rw [hxm]
        exact hqm.trans (dvd_mul_left _ _)
      exact ⟨h.mem hx hq hq2 hd, hd⟩
    · rintro ⟨hqQ, hd⟩
      have hq := h.prime hqQ
      refine ⟨hq, ?_, hm0⟩
      have hd' : q ∣ 2 ^ b * m := by
        rw [← hxm]
        exact hd
      rcases (Nat.Prime.dvd_mul hq).1 hd' with h3 | h3
      · have h4 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h3)
        exact absurd h4 (h.ne_two hqQ)
      · exact h3
  rw [← hk, Nat.prod_primeFactors_of_squarefree hsq]
  exact hxm

/- ## The potential (L1, L2, L5 in potential-function form) -/

def hh (a : ℚ) : ℚ := (a + 1) / (a - 1)

def aa (L r : ℕ) : ℕ := max L (2 * r - 1)

def g (L r : ℕ) : ℚ := hh (aa L r)

def PP (L : ℕ) : ℕ := 2 ^ (Nat.log2 L + 1)

def mf (P : ℚ) : ℚ := P / (P - 4)

def mm (L : ℕ) : ℚ := mf (PP L)

theorem hh_anti {a a' : ℚ} (ha : 1 < a) (h : a ≤ a') : hh a' ≤ hh a := by
  unfold hh
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_le_hh {a : ℚ} (ha : 1 < a) : 1 ≤ hh a := by
  unfold hh
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem hh_step {x : ℚ} (hx : 1 < x) : (1 + 1 / x) * hh (2 * x - 1) = hh x := by
  unfold hh
  have h1 : x ≠ 0 := by linarith
  have h2 : x - 1 ≠ 0 := by linarith
  have h3 : 2 * x - 1 - 1 ≠ 0 := by linarith
  have e1 : (2 * x - 1 + 1) / (2 * x - 1 - 1) = x / (x - 1) := by
    rw [div_eq_div_iff h3 h2]
    ring
  rw [e1, ← mul_div_assoc, div_left_inj' h2, add_mul, one_mul, one_div, inv_mul_cancel₀ h1]

theorem mf_anti {P P' : ℚ} (hP : 4 < P) (h : P ≤ P') : mf P' ≤ mf P := by
  unfold mf
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_le_mf {P : ℚ} (hP : 4 < P) : 1 ≤ mf P := by
  unfold mf
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem mers_ineq {y : ℚ} (hy : 4 < y) : (y / (y - 2)) * mf (2 * y) ≤ mf y := by
  unfold mf
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith

theorem aa_cast_gt {L : ℕ} (hL : 4 ≤ L) (r : ℕ) : (1 : ℚ) < (aa L r : ℚ) := by
  have h1 : 4 ≤ aa L r := le_trans hL (le_max_left _ _)
  have h2 : (4 : ℚ) ≤ (aa L r : ℚ) := by exact_mod_cast h1
  linarith

theorem one_le_g {L : ℕ} (hL : 4 ≤ L) (r : ℕ) : 1 ≤ g L r := one_le_hh (aa_cast_gt hL r)

theorem g_anti {L L' : ℕ} (hL : 4 ≤ L) (hLL : L ≤ L') (r : ℕ) : g L' r ≤ g L r := by
  unfold g
  apply hh_anti (aa_cast_gt hL r)
  have h1 : aa L r ≤ aa L' r := max_le_max hLL le_rfl
  exact_mod_cast h1

theorem g_step_eq {x : ℕ} (hx : 2 ≤ x) : (1 + 1 / (x : ℚ)) * g (x + 1) x = hh x := by
  have h1 : aa (x + 1) x = 2 * x - 1 := by
    unfold aa
    exact max_eq_right (by omega)
  have h2 : ((2 * x - 1 : ℕ) : ℚ) = 2 * (x : ℚ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ 2 * x by omega)]
    norm_num
  unfold g
  rw [h1, h2]
  apply hh_step
  have h3 : (2 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
  linarith

theorem g_step {L x s : ℕ} (hL : 4 ≤ L) (hLx : L ≤ x) (hs : 2 * s - 1 ≤ x) :
    (1 + 1 / (x : ℚ)) * g (x + 1) x ≤ g L s := by
  rw [g_step_eq (show 2 ≤ x by omega)]
  unfold g
  apply hh_anti (aa_cast_gt hL s)
  have h1 : aa L s ≤ x := max_le hLx hs
  exact_mod_cast h1

theorem PP_gt (L : ℕ) : L < PP L := Nat.lt_log2_self

theorem PP_cast_gt {L : ℕ} (hL : 4 ≤ L) : (4 : ℚ) < (PP L : ℚ) := by
  have h1 := PP_gt L
  have h2 : 4 < PP L := by omega
  exact_mod_cast h2

theorem PP_mono {L L' : ℕ} (hL : L ≠ 0) (hLL : L ≤ L') : PP L ≤ PP L' := by
  unfold PP
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 : 2 ^ L.log2 ≤ L := Nat.log2_self_le hL
  have h2 : L' < 2 ^ (L'.log2 + 1) := Nat.lt_log2_self
  have h3 : 2 ^ L.log2 < 2 ^ (L'.log2 + 1) := by omega
  have h4 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h3
  omega

theorem one_le_mm {L : ℕ} (hL : 4 ≤ L) : 1 ≤ mm L := one_le_mf (PP_cast_gt hL)

theorem mm_anti {L L' : ℕ} (hL : 4 ≤ L) (hLL : L ≤ L') : mm L' ≤ mm L := by
  unfold mm
  apply mf_anti (PP_cast_gt hL)
  have h1 := PP_mono (by omega : L ≠ 0) hLL
  exact_mod_cast h1

theorem mm_step {L x b : ℕ} (hL : 4 ≤ L) (hLx : L ≤ x) (hb : x + 1 = 2 ^ b) :
    hh x * mm (x + 1) ≤ mm L := by
  have h1 : PP (x + 1) = 2 * 2 ^ b := by
    unfold PP
    rw [hb, Nat.log2_two_pow, pow_succ]
    ring
  have h2 : PP L ≤ 2 ^ b := by
    unfold PP
    apply Nat.pow_le_pow_right (by norm_num)
    have h3 : 2 ^ L.log2 ≤ L := Nat.log2_self_le (by omega)
    have h4 : 2 ^ L.log2 < 2 ^ b := by omega
    have h5 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h4
    omega
  have hy : ((2 ^ b : ℕ) : ℚ) = (x : ℚ) + 1 := by
    rw [← hb]
    norm_num
  have hx4 : (4 : ℚ) ≤ (x : ℚ) := by exact_mod_cast (le_trans hL hLx)
  have hy4 : (4 : ℚ) < ((2 ^ b : ℕ) : ℚ) := by rw [hy]; linarith
  have e1 : hh x = ((2 ^ b : ℕ) : ℚ) / (((2 ^ b : ℕ) : ℚ) - 2) := by
    unfold hh
    rw [hy]
    congr 1
    ring
  have e2 : mm (x + 1) = mf (2 * ((2 ^ b : ℕ) : ℚ)) := by
    unfold mm
    rw [h1, Nat.cast_mul, Nat.cast_ofNat]
  rw [e1, e2]
  refine le_trans (mers_ineq hy4) ?_
  show mf _ ≤ mf (PP L)
  apply mf_anti (PP_cast_gt hL)
  exact_mod_cast h2

/- ## rho and the tail bound (L5) -/

theorem one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  calc (1 : ℚ) = ∏ _i ∈ s, (1 : ℚ) := by simp
    _ ≤ ∏ i ∈ s, f i := Finset.prod_le_prod (fun _ _ => zero_le_one) h

theorem rho_nonneg (s : Finset ℕ) : 0 ≤ rho s :=
  Finset.prod_nonneg (fun p _ => by positivity)

theorem rho_mono {s t : Finset ℕ} (h : s ⊆ t) : rho s ≤ rho t := by
  have h1 : 1 ≤ ∏ p ∈ t \ s, (1 + 1 / (p : ℚ)) :=
    one_le_prod _ _ (fun p _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith)
  have h0 := rho_nonneg s
  have h2 : (∏ p ∈ t \ s, (1 + 1 / (p : ℚ))) * rho s = rho t := Finset.prod_sdiff h
  nlinarith [mul_nonneg (sub_nonneg.2 h1) h0]

theorem tail_base (_h : Closed Q) {L : ℕ} (hL : 4 ≤ L) (he : Q.filter (L ≤ ·) = ∅) :
    rho Q ≤ rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L := by
  have hb : below Q L = Q := by
    ext y
    rw [mem_below]
    constructor
    · exact fun hy => hy.1
    · intro hy
      refine ⟨hy, ?_⟩
      by_contra hc
      have : y ∈ Q.filter (L ≤ ·) := Finset.mem_filter.2 ⟨hy, not_lt.1 hc⟩
      rw [he] at this
      simp at this
  rw [hb]
  have h1 := one_le_prod (roots Q L) (g L) (fun r _ => one_le_g hL r)
  have h2 := one_le_mm hL
  have h0 := rho_nonneg Q
  have h3 : rho Q * 1 ≤ rho Q * ∏ r ∈ roots Q L, g L r := mul_le_mul_of_nonneg_left h1 h0
  have h4 : rho Q * (∏ r ∈ roots Q L, g L r) * 1 ≤ rho Q * (∏ r ∈ roots Q L, g L r) * mm L :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 (le_trans zero_le_one h1))
  linarith

theorem tail_key (h : Closed Q) {L x : ℕ} (hL : 4 ≤ L) (hx : x ∈ Q) (hLx : L ≤ x)
    (_hmin : ∀ y ∈ Q, L ≤ y → x ≤ y) :
    (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) ≤ (∏ r ∈ kids Q x, g L r) * mm L := by
  have hm0 : 0 ≤ mm (x + 1) := le_trans zero_le_one (one_le_mm (by omega))
  by_cases he : kids Q x = ∅
  · rw [he, Finset.prod_empty, one_mul, g_step_eq (show 2 ≤ x by omega)]
    obtain ⟨b, hb⟩ := succ_eq h hx
    rw [he, Finset.prod_empty, mul_one] at hb
    exact mm_step hL hLx hb
  · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 he
    have hs' := mem_kids.1 hs
    have h2s : 2 * s - 1 ≤ x := by
      obtain ⟨t, ht⟩ := hs'.2
      obtain ⟨a, ha⟩ := h.odd hx
      obtain ⟨c, hc⟩ := h.odd hs'.1
      have ht2 : 2 ≤ t := by
        by_contra hcon
        have ht' : t = 0 ∨ t = 1 := by omega
        rcases ht' with rfl | rfl
        · omega
        · omega
      have h3 : s * 2 ≤ s * t := Nat.mul_le_mul_left s ht2
      omega
    have h1 := g_step hL hLx h2s
    have h2 : g L s ≤ ∏ r ∈ kids Q x, g L r := by
      rw [← Finset.mul_prod_erase _ _ hs]
      have h3 := one_le_prod ((kids Q x).erase s) (g L) (fun r _ => one_le_g hL r)
      have h4 : 0 ≤ g L s := le_trans zero_le_one (one_le_g hL s)
      nlinarith [mul_nonneg h4 (sub_nonneg.2 h3)]
    have h5 := mm_anti hL (by omega : L ≤ x + 1)
    have h6 : 0 ≤ g L s := le_trans zero_le_one (one_le_g hL s)
    calc (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1)
        ≤ g L s * mm (x + 1) := mul_le_mul_of_nonneg_right h1 hm0
      _ ≤ g L s * mm L := mul_le_mul_of_nonneg_left h5 h6
      _ ≤ (∏ r ∈ kids Q x, g L r) * mm L :=
          mul_le_mul_of_nonneg_right h2 (le_trans zero_le_one (one_le_mm hL))

theorem tail_bound (h : Closed Q) : ∀ (k L : ℕ), 4 ≤ L → (Q.filter (L ≤ ·)).card ≤ k →
    rho Q ≤ rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L := by
  intro k
  induction k with
  | zero =>
    intro L hL hc
    exact tail_base h hL (Finset.card_eq_zero.1 (Nat.le_zero.1 hc))
  | succ k ih =>
    intro L hL hc
    by_cases he : Q.filter (L ≤ ·) = ∅
    · exact tail_base h hL he
    · have hne : (Q.filter (L ≤ ·)).Nonempty := Finset.nonempty_iff_ne_empty.2 he
      have hxF := Finset.min'_mem _ hne
      set x := (Q.filter (L ≤ ·)).min' hne with hxdef
      have hx : x ∈ Q := (Finset.mem_filter.1 hxF).1
      have hLx : L ≤ x := (Finset.mem_filter.1 hxF).2
      have hmin : ∀ y ∈ Q, L ≤ y → x ≤ y := fun y hy hLy =>
        Finset.min'_le _ y (Finset.mem_filter.2 ⟨hy, hLy⟩)
      have hcard : (Q.filter (x + 1 ≤ ·)).card ≤ k := by
        have hss : Q.filter (x + 1 ≤ ·) ⊂ Q.filter (L ≤ ·) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨x, hxF, ?_⟩
            intro hmem
            have := (Finset.mem_filter.1 hmem).2
            omega
          · intro y hy
            rw [Finset.mem_filter] at hy ⊢
            exact ⟨hy.1, by omega⟩
        have := Finset.card_lt_card hss
        omega
      have IH := ih (x + 1) (by omega) hcard
      have hxnb : x ∉ below Q L := fun hm => by
        have := (mem_below.1 hm).2
        omega
      have hxnr : x ∉ roots Q L \ kids Q x := fun hm => by
        have := (mem_roots.1 (Finset.mem_sdiff.1 hm).1).1.2
        omega
      have hksub : kids Q x ⊆ roots Q L := fun q hq => kids_sub_roots h hx hLx hmin hq
      rw [below_succ h hx hLx hmin, roots_succ h hx hLx hmin, Finset.prod_insert hxnr] at IH
      have hrho : rho (insert x (below Q L)) = (1 + 1 / (x : ℚ)) * rho (below Q L) := by
        unfold rho
        rw [Finset.prod_insert hxnb]
      rw [hrho] at IH
      have hsplit : (∏ r ∈ roots Q L \ kids Q x, g L r) * (∏ r ∈ kids Q x, g L r)
          = ∏ r ∈ roots Q L, g L r := Finset.prod_sdiff hksub
      have hC0 : 0 ≤ ∏ r ∈ roots Q L \ kids Q x, g (x + 1) r :=
        Finset.prod_nonneg (fun r _ => le_trans zero_le_one (one_le_g (by omega) r))
      have hCC : ∏ r ∈ roots Q L \ kids Q x, g (x + 1) r ≤ ∏ r ∈ roots Q L \ kids Q x, g L r :=
        Finset.prod_le_prod (fun r _ => le_trans zero_le_one (one_le_g (by omega) r))
          (fun r _ => g_anti hL (by omega) r)
      have key := tail_key h hL hx hLx hmin
      have hA := rho_nonneg (below Q L)
      have hx0 : (0 : ℚ) ≤ 1 + 1 / (x : ℚ) := by positivity
      have hg0 : 0 ≤ g (x + 1) x := le_trans zero_le_one (one_le_g (by omega) x)
      have hm0 : 0 ≤ mm (x + 1) := le_trans zero_le_one (one_le_mm (by omega))
      have hK0 : 0 ≤ (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) :=
        mul_nonneg (mul_nonneg hx0 hg0) hm0
      have hC0' : 0 ≤ ∏ r ∈ roots Q L \ kids Q x, g L r := le_trans hC0 hCC
      calc rho Q ≤ (1 + 1 / (x : ℚ)) * rho (below Q L) *
              (g (x + 1) x * ∏ r ∈ roots Q L \ kids Q x, g (x + 1) r) * mm (x + 1) := IH
        _ = rho (below Q L) * (∏ r ∈ roots Q L \ kids Q x, g (x + 1) r) *
              ((1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1)) := by ring
        _ ≤ rho (below Q L) * (∏ r ∈ roots Q L \ kids Q x, g L r) *
              ((∏ r ∈ kids Q x, g L r) * mm L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hCC hA) key hK0 (mul_nonneg hA hC0')
        _ = rho (below Q L) * ((∏ r ∈ roots Q L \ kids Q x, g L r) * (∏ r ∈ kids Q x, g L r)) *
              mm L := by ring
        _ = rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L := by rw [hsplit]

/- ## Link between the Mathlib-free checker and Mathlib -/

theorem lprod_eq (l : List ℕ) : lprod l = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [lprod, ih]

theorem mem_subl_filter (p : ℕ → Bool) (l : List ℕ) : l.filter p ∈ subl l := by
  induction l with
  | nil => simp [subl]
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · simp only [subl, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, ih, rfl⟩
    · simp only [subl, List.mem_append]
      exact Or.inl ih

theorem candLoop_sound {D L L' : ℕ} {ws : List ℕ} (hD : 0 < D) : ∀ (B : ℕ),
    candLoop D L L' ws B = true → ∀ b, b ≤ B → L ≤ 2 ^ b * D - 1 →
    candTest (2 ^ b * D - 1) L L' ws = true := by
  intro B
  induction B with
  | zero =>
    intro hl b hb _
    have hb0 : b = 0 := by omega
    rw [hb0]
    exact hl
  | succ B ih =>
    intro hl b hb hLb
    have hpos : 0 < 2 ^ b * D := Nat.mul_pos (by positivity) hD
    have hmono : 2 ^ b * D ≤ 2 ^ (B + 1) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by norm_num) hb)
    simp only [candLoop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    rcases hl with hl | ⟨ht, hl⟩
    · omega
    · by_cases hbB : b = B + 1
      · rw [hbB]
        exact ht
      · exact ih hl b (by omega) hLb

/- ## Invariant and soundness -/

structure Inv (Q : Finset ℕ) (L : ℕ) (rts : List ℕ) (n d : ℕ) : Prop where
  nodup : rts.Nodup
  mem : ∀ r, r ∈ rts ↔ r ∈ roots Q L
  hn : n = ∏ p ∈ below Q L, (p + 1)
  hd : d = ∏ p ∈ below Q L, p

theorem Inv.rho_eq (h : Closed Q) {L n d : ℕ} {rts : List ℕ} (i : Inv Q L rts n d) :
    rho (below Q L) = (n : ℚ) / d ∧ 0 < d := by
  have hpos : ∀ p ∈ below Q L, 0 < p := fun p hp => (h.prime (mem_below.1 hp).1).pos
  refine ⟨?_, ?_⟩
  · rw [i.hn, i.hd]
    push_cast
    unfold rho
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have h1 : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    rw [eq_div_iff h1, add_mul, one_mul, one_div, inv_mul_cancel₀ h1]
  · rw [i.hd]
    exact Finset.prod_pos hpos

theorem Inv.advance {L L' n d : ℕ} {rts : List ℕ} (i : Inv Q L rts n d) (hLL : L ≤ L')
    (hno : ∀ y ∈ Q, L ≤ y → L' ≤ y) : Inv Q L' rts n d := by
  have hb : below Q L' = below Q L := by
    ext y
    simp only [mem_below]
    constructor
    · rintro ⟨hy, hyL⟩
      refine ⟨hy, ?_⟩
      by_contra hc
      have := hno y hy (not_lt.1 hc)
      omega
    · rintro ⟨hy, hyL⟩
      exact ⟨hy, by omega⟩
  have hr : roots Q L' = roots Q L := by
    unfold roots
    rw [hb]
  exact ⟨i.nodup, by rw [hr]; exact i.mem, by rw [hb]; exact i.hn, by rw [hb]; exact i.hd⟩

theorem Inv.take (h : Closed Q) {L n d : ℕ} {rts : List ℕ} (i : Inv Q L rts n d) (hx : L ∈ Q)
    (S : List ℕ) (b : ℕ) (hS0 : 2 ^ b * lprod S = L + 1) (hsub : ∀ s ∈ S, s ∈ rts) :
    Inv Q (L + 1) (rts.filter (fun r => !S.contains r) ++ [L]) (n * (L + 1)) (d * L) := by
  have hS : 2 ^ b * S.prod = L + 1 := by rw [← lprod_eq]; exact hS0
  have hmin : ∀ y ∈ Q, L ≤ y → L ≤ y := fun _ _ hy => hy
  have hbs := below_succ h hx le_rfl hmin
  have hrs := roots_succ h hx le_rfl hmin
  have hnb : L ∉ below Q L := fun hm => by
    have := (mem_below.1 hm).2
    omega
  have hQ_of_rts : ∀ r, r ∈ rts → r ∈ Q := fun r hr => (mem_roots.1 ((i.mem r).1 hr)).1.1
  have hkS : ∀ r, r ∈ kids Q L ↔ r ∈ S := by
    intro r
    rw [mem_kids]
    constructor
    · rintro ⟨hrQ, hd⟩
      have hr := h.prime hrQ
      rw [← hS] at hd
      rcases (Nat.Prime.dvd_mul hr).1 hd with h3 | h3
      · have h4 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h3)
        exact absurd h4 (h.ne_two hrQ)
      · obtain ⟨a, haS, hra⟩ := (Prime.dvd_prod_iff hr.prime).1 h3
        have ha := h.prime (hQ_of_rts a (hsub a haS))
        have hra' : r = a := (Nat.prime_dvd_prime_iff_eq hr ha).1 hra
        exact hra' ▸ haS
    · intro hrS
      refine ⟨hQ_of_rts r (hsub r hrS), ?_⟩
      rw [← hS]
      exact (List.dvd_prod hrS).trans (dvd_mul_left _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← List.concat_eq_append]
    apply List.Nodup.concat
    · intro hmem
      have h1 := (List.mem_filter.1 hmem).1
      have h2 := (mem_roots.1 ((i.mem L).1 h1)).1.2
      omega
    · exact i.nodup.filter _
  · intro r
    rw [hrs, List.mem_append, List.mem_singleton, Finset.mem_insert, Finset.mem_sdiff,
      List.mem_filter, hkS r, ← i.mem r]
    simp; tauto
  · rw [hbs, Finset.prod_insert hnb, i.hn]
    ring
  · rw [hbs, Finset.prod_insert hnb, i.hd]
    ring

theorem list_g {L : ℕ} (hL : 4 ≤ L) (rts : List ℕ) :
    (rts.map (g L)).prod = (TnOf rts L : ℚ) / (TdOf rts L : ℚ) := by
  unfold TnOf TdOf
  induction rts with
  | nil => simp [lprod]
  | cons r t ih =>
    simp only [List.map_cons, List.prod_cons, lprod, Nat.cast_mul]
    rw [ih]
    have h1 : 1 ≤ max L (2 * r - 1) := le_trans (by omega) (le_max_left _ _)
    have h2 : g L r = ((max L (2 * r - 1) + 1 : ℕ) : ℚ) / ((max L (2 * r - 1) - 1 : ℕ) : ℚ) := by
      unfold g hh aa
      rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
    rw [h2, div_mul_div_comm]

theorem TdOf_pos {L : ℕ} (hL : 4 ≤ L) (rts : List ℕ) : 0 < TdOf rts L := by
  unfold TdOf
  rw [lprod_eq]
  apply List.prod_pos
  intro a ha
  rw [List.mem_map] at ha
  obtain ⟨r, _, rfl⟩ := ha
  have h1 : 4 ≤ max L (2 * r - 1) := le_trans hL (le_max_left _ _)
  omega

theorem final_ineq {n d A B P4 P N : ℚ} (hd : 0 < d) (hB : 0 < B) (hP : 0 < P4) (hN : 0 < N)
    (h : n * (P * A) * N < (2 * N - 1) * d * (P4 * B)) :
    n / d * (A / B) * (P / P4) < 2 - 1 / N := by
  have e2 : (2 : ℚ) - 1 / N = (2 * N - 1) / N := by
    rw [eq_div_iff hN.ne', sub_mul, one_div, inv_mul_cancel₀ hN.ne']
  rw [div_mul_div_comm, div_mul_div_comm, e2, div_lt_div_iff₀ (by positivity) hN]
  have e3 : n * A * P * N = n * (P * A) * N := by ring
  have e4 : (2 * N - 1) * (d * B * P4) = (2 * N - 1) * d * (P4 * B) := by ring
  rw [e3, e4]
  exact h

theorem check_sound : ∀ (c : Cert) (rts : List ℕ) (n d L : ℕ), check c rts n d L = true →
    ∀ Q : Finset ℕ, Closed Q → Inv Q L rts n d → Good Q := by
  intro c
  induction c with
  | U =>
    intro rts n d L hc Q h i
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨hre, hd⟩ := i.rho_eq h
    have hmono : rho (below Q L) ≤ rho Q := rho_mono (Finset.filter_subset _ _)
    have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    have h1q : (2 : ℚ) * d < n := by exact_mod_cast h1
    have h2q : (UN : ℚ) * d ≤ ((n : ℚ) - 2 * d) * UD := by
      have h3 := (Nat.cast_le (α := ℚ)).2 h2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1.le] at h3
      push_cast at h3
      exact h3
    have hUD : (0 : ℚ) < (UD : ℚ) := by norm_num [UD]
    have hgt : 2 < (n : ℚ) / d := by
      rw [lt_div_iff₀ hdq]
      linarith
    have hge : (UN : ℚ) / UD ≤ (n : ℚ) / d - 2 := by
      have e : (n : ℚ) / d - 2 = ((n : ℚ) - 2 * d) / d := by
        rw [sub_div, mul_div_assoc, div_self hdq.ne', mul_one]
      rw [e, div_le_div_iff₀ hUD hdq]
      exact h2q
    have hconst : (UN : ℚ) / UD =
        3279440713572311808638054941250 / 10889035739830310474041831533497555295967 := by
      norm_num [UN, UD]
    unfold Good
    refine ⟨?_, ?_, ?_⟩
    · rw [hre] at hmono
      intro heq
      linarith
    · intro hlt
      rw [hre] at hmono
      linarith
    · intro _
      rw [hre] at hmono
      rw [← hconst]
      linarith
  | T =>
    intro rts n d L hc Q h i
    simp only [check, tailOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hL, hlt⟩ := hc
    obtain ⟨hre, hd⟩ := i.rho_eq h
    have tb := tail_bound h _ L hL le_rfl
    have hroots : roots Q L = rts.toFinset := by
      ext r
      rw [List.mem_toFinset]
      exact (i.mem r).symm
    rw [hroots, List.prod_toFinset _ i.nodup, list_g hL, hre] at tb
    have hP4 : 4 ≤ 2 ^ (Nat.log2 L + 1) := by
      have := PP_gt L
      unfold PP at this
      omega
    have hNN : 1 ≤ 2 * NN := by norm_num [NN]
    have hltq := (Nat.cast_lt (α := ℚ)).2 hlt
    push_cast [Nat.cast_sub hNN, Nat.cast_sub hP4] at hltq
    have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    have hB : (0 : ℚ) < (TdOf rts L : ℚ) := by exact_mod_cast TdOf_pos hL rts
    have hP : (0 : ℚ) < (2 : ℚ) ^ (Nat.log2 L + 1) - 4 := by
      have h5 : 4 < 2 ^ (Nat.log2 L + 1) := by
        have := PP_gt L
        unfold PP at this
        omega
      have h6 : (4 : ℚ) < ((2 ^ (Nat.log2 L + 1) : ℕ) : ℚ) := by exact_mod_cast h5
      push_cast at h6
      linarith
    have hN : (0 : ℚ) < (NN : ℚ) := by norm_num [NN]
    have fin := final_ineq hdq hB hP hN hltq
    have hmm : mm L = (2 : ℚ) ^ (Nat.log2 L + 1) / ((2 : ℚ) ^ (Nat.log2 L + 1) - 4) := by
      unfold mm mf PP
      rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hmm] at tb
    have hlt2 : rho Q < 2 - 1 / (NN : ℚ) := lt_of_le_of_lt tb fin
    have hNc : (NN : ℚ) = 17645000000 := by norm_num [NN]
    rw [hNc] at hlt2
    have hpos : (0 : ℚ) < 1 / 17645000000 := by norm_num
    unfold Good
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      linarith
    · intro _
      linarith
    · intro hgt
      linarith
  | A L' ws t ih =>
    intro rts n d L hc Q h i
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hLL, hcand⟩, hrec⟩ := hc
    apply ih rts n d L' hrec Q h
    apply i.advance hLL
    intro y hy hLy
    by_contra hcon
    have hyL' : y < L' := not_le.1 hcon
    have hne : (Q.filter (L ≤ ·)).Nonempty := ⟨y, Finset.mem_filter.2 ⟨hy, hLy⟩⟩
    have hxF := Finset.min'_mem _ hne
    set x := (Q.filter (L ≤ ·)).min' hne with hxdef
    have hx : x ∈ Q := (Finset.mem_filter.1 hxF).1
    have hLx : L ≤ x := (Finset.mem_filter.1 hxF).2
    have hmin : ∀ z ∈ Q, L ≤ z → x ≤ z := fun z hz hLz =>
      Finset.min'_le _ z (Finset.mem_filter.2 ⟨hz, hLz⟩)
    have hxL' : x < L' := lt_of_le_of_lt (hmin y hy hLy) hyL'
    obtain ⟨b, hb⟩ := succ_eq h hx
    have hk : ∀ q ∈ kids Q x, q ∈ rts := fun q hq =>
      (i.mem q).2 (kids_sub_roots h hx hLx hmin hq)
    have hslf : (rts.filter (fun r => decide (r ∈ kids Q x))).toFinset = kids Q x := by
      ext q
      rw [List.mem_toFinset, List.mem_filter]
      simp only [decide_eq_true_eq]
      exact ⟨fun hq => hq.2, fun hq => ⟨hk q hq, hq⟩⟩
    have hprod : lprod (rts.filter (fun r => decide (r ∈ kids Q x))) = ∏ q ∈ kids Q x, q := by
      rw [lprod_eq]
      have e : ∏ q ∈ kids Q x, q
          = ∏ q ∈ (rts.filter (fun r => decide (r ∈ kids Q x))).toFinset, q := by rw [hslf]
      rw [e, List.prod_toFinset _ (i.nodup.filter _)]
      simp
    have hsl : rts.filter (fun r => decide (r ∈ kids Q x)) ∈ subl rts := mem_subl_filter _ _
    have hppos : 0 < ∏ q ∈ kids Q x, q := by
      rcases Nat.eq_zero_or_pos (∏ q ∈ kids Q x, q) with h0 | h0
      · rw [h0] at hb
        omega
      · exact h0
    have hb2 : 2 ^ b * (∏ q ∈ kids Q x, q) ≤ L' := by omega
    have hbr : b ≤ Nat.log2 (L' / ∏ q ∈ kids Q x, q) + 1 := by
      have h1 : 2 ^ b ≤ L' / ∏ q ∈ kids Q x, q := (Nat.le_div_iff_mul_le hppos).2 hb2
      have h3 := (Nat.le_log2 (by
        have : 0 < 2 ^ b := by positivity
        omega)).2 h1
      omega
    unfold candOk at hcand
    have h1 := List.all_eq_true.1 hcand _ hsl
    rw [hprod] at h1
    have hxe : 2 ^ b * (∏ q ∈ kids Q x, q) - 1 = x := by
      rw [← hb]
      rfl
    have h2 := candLoop_sound hppos _ h1 b hbr (by rw [hxe]; exact hLx)
    rw [hxe] at h2
    unfold candTest at h2
    have h3 : (ws.any fun f => decide (1 < f) && decide (f < x) && (x % f == 0)) = true := by
      simp only [Bool.or_eq_true] at h2
      rcases h2 with h4 | h4
      · exfalso
        simp at h4
        omega
      · exact h4
    obtain ⟨f, _, hf⟩ := List.any_eq_true.1 h3
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    obtain ⟨⟨hf1, hf2⟩, hf3⟩ := hf
    have hfd : f ∣ x := Nat.dvd_of_mod_eq_zero hf3
    rcases (Nat.dvd_prime (h.prime hx)).1 hfd with h5 | h5 <;> omega
  | K S b t1 t2 ih1 ih2 =>
    intro rts n d L hc Q h i
    simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨hS, hsub⟩, h1⟩, h2⟩ := hc
    have hsub' : ∀ s ∈ S, s ∈ rts := fun s hs => by simpa using hsub s hs
    by_cases hx : L ∈ Q
    · exact ih1 _ _ _ _ h1 Q h (i.take h hx S b hS hsub')
    · apply ih2 _ _ _ _ h2 Q h
      apply i.advance (Nat.le_succ L)
      intro y hy hLy
      have hne : y ≠ L := fun he => hx (he ▸ hy)
      omega

theorem inv0 (h : Closed Q) : Inv Q 3 [] 1 1 := by
  have hb : below Q 3 = ∅ := by
    ext y
    constructor
    · intro hm
      have h0 := mem_below.1 hm
      have h1 := (h.prime h0.1).two_le
      have h2 := h.ne_two h0.1
      omega
    · intro hm
      simp at hm
  have hr : roots Q 3 = ∅ := by
    unfold roots
    rw [hb]
    simp
  exact ⟨List.nodup_nil, by intro r; rw [hr]; simp, by rw [hb]; simp, by rw [hb]; simp⟩

end OMA.P_Erdos1052_erdos_1052_R49_H2_R1_H1.ThmA

end
-- ===== from lean/ThmACert.lean =====
section

/- # The certificate (generated by gen_cert.py) and its kernel-checked verification -/


namespace OMA.P_Erdos1052_erdos_1052_R49_H2_R1_H1.ThmA


private def thmAC_0 : Cert := (.K [79] 3 (.A 1264 [3,13] (.A 1663 [] (.K [13] 7 (.A 3328 [3,5,23] (.A 6656 [3,7] (.A 8191 [] (.K [] 13 (.A 16381 [3,53] (.K [8191] 1 .T (.A 16384 [3] .T))) (.A 13312 [3,53] .T))))) (.A 2528 [3,23] (.A 5056 [3,7] .T))))) (.A 640 [] (.A 1280 [2,3] (.A 1663 [] (.K [13] 7 (.A 3328 [5,7,23] .T) (.A 2053 [23] (.K [13,79] 1 .T (.A 2560 [7] .T))))))))
private def thmAC_1 : Cert := (.K [5] 8 (.A 2557 [5,23] (.K [1279] 1 .T (.A 2560 [] .T))) (.A 1648 [5] .T))
private def thmAC_2 : Cert := (.A 1279 [3] (.K [5] 8 .T (.A 1664 [3] .T)))
private def thmAC_3 : Cert := (.K [5,13] 4 .T (.A 1279 [3] (.K [5] 8 .T (.A 1663 [2] (.K [13] 7 .T (.A 2048 [3,23] .T))))))
private def thmAC_4 : Cert := (.A 56 [3] (.A 79 [2,3] (.K [5] 4 (.A 103 [] (.K [13] 3 .U (.A 127 [] (.K [] 7 .U (.A 157 [] (.K [79] 1 .U (.A 160 [] (.A 320 [3] (.A 631 [5,7] thmAC_0))))))))) (.A 103 [] (.K [13] 3 (.A 127 [] (.K [] 7 .U (.A 208 [3,5] (.A 416 [3,11] (.A 823 [2,3,7] (.K [103] 3 (.A 1279 [3] thmAC_1) (.A 832 [] thmAC_2))))))) (.A 112 [] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 512 [3,5,7,11] (.A 1024 [2,3,5] (.A 1039 [] thmAC_3)))) (.A 224 [3] (.A 448 [3,5,7,11] (.A 896 [3,7] .T)))))))))))
private def thmAC_5 : Cert := (.A 8388592 [2,3,7,17] .T)
private def thmAC_6 : Cert := (.A 4194304 [3,5,11] .T)
private def thmAC_7 : Cert := (.A 131071 [] (.K [] 17 .U (.A 155383 [] (.K [19423] 3 .U (.A 253856 [3] (.A 507712 [3,7,13] (.A 524287 [] (.K [] 19 (.A 1048573 [3,5] (.K [524287] 1 (.A 2097148 [3,5] (.A 4194296 [3,7,11] thmAC_5)) (.A 1048576 [3] (.A 2097152 [3,5,7] thmAC_6)))) (.A 1015424 [3,5] (.A 2030848 [3,5] (.A 4061696 [3,7,11] .T)))))))))))
private def thmAC_8 : Cert := (.A 4194271 [3,7] (.K [131071] 5 (.A 8123383 [3,5,17] (.K [1015423] 3 .T (.A 8388544 [7] .T))) (.A 4194296 [3] (.A 8123383 [3,5,17] (.K [1015423] 3 .T (.A 8388592 [3,7] .T))))))
private def thmAC_9 : Cert := (.A 4061696 [3,7] (.A 4194271 [] (.K [131071] 5 (.A 8123383 [3,5,17] (.K [1015423] 3 .T (.A 8388544 [7] .T))) (.A 8123383 [3,5,17] (.K [1015423] 3 .T (.A 8123392 [] .T))))))
private def thmAC_10 : Cert := (.A 4194271 [3,5,7,11] (.K [131071] 5 (.A 8388544 [3,5,7,17] .T) (.A 4194296 [3] (.A 8388592 [3,5,7,17] .T))))
private def thmAC_11 : Cert := (.A 2097152 [2,3,5,7,89] (.A 4194271 [3,5,11] (.K [131071] 5 .T (.A 4194304 [3,5] .T))))
private def thmAC_12 : Cert := (.A 2097152 [2,3,5,7] .T)
private def thmAC_13 : Cert := (.A 131071 [3,5] (.K [] 17 (.A 155383 [] (.K [19423] 3 (.A 310768 [3,5,11] (.A 524287 [3,13] (.K [] 19 (.A 1015423 [3] (.K [7933] 7 (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [3,5,89] thmAC_8) (.A 2030848 [3,5,89] thmAC_9))) (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [2,3,5,89] thmAC_10) (.A 1048576 [3] thmAC_11))))) (.A 621536 [3] (.A 1015423 [3] (.K [7933] 7 (.A 2030848 [3,5,13,89] (.A 4061696 [3,7] .T)) (.A 1243072 [3,13,89] (.A 2486144 [2,3,5,7] .T)))))))) (.A 262144 [3,5,11] (.A 524287 [3,13] (.K [] 19 (.A 1015423 [3,5] (.K [7933] 7 (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [3,5] .T) (.A 2030848 [3,5] .T))) (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [2,3,5] .T) (.A 1048576 [3] thmAC_12))))) (.A 524288 [] (.A 1015423 [3,5] (.K [7933] 7 .T (.A 1048576 [3,13] .T))))))))) (.A 155383 [] (.K [19423] 3 (.A 310768 [3,5] (.A 524287 [3,13] (.K [] 19 (.A 1015423 [3] (.K [7933] 7 .T (.A 1048573 [] (.K [524287] 1 .T (.A 1048576 [3] .T))))) (.A 621536 [3] .T)))) (.A 155392 [] (.A 310784 [3,5] (.A 524287 [3,13] (.K [] 19 .T (.A 621568 [5] .T)))))))))
private def thmAC_14 : Cert := (.A 131071 [] (.K [] 17 (.A 262144 [2,3,11] .T) (.A 253856 [2,3] .T)))
private def thmAC_15 : Cert := (.A 126944 [3,5] (.A 131071 [] (.K [] 17 (.A 262144 [2,3,5,11] .T) (.A 253888 [2,3,5] .T))))
private def thmAC_16 : Cert := (.A 4194304 [2,3,5] .T)
private def thmAC_17 : Cert := (.A 3538564 [3,5,7,13,233] (.A 4194271 [3] (.K [131071] 5 .T (.A 7077128 [3,29] .T))))
private def thmAC_18 : Cert := (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [2,3,5,7,233] (.A 4194271 [3] (.K [131071] 5 (.A 8388544 [3,5,7,17,29] .T) (.A 8124416 [3,5,7,17,29] .T)))) (.A 2097148 [3,5,233] (.A 4194271 [2,3,7] (.K [131071] 5 .T (.A 4194296 [3] .T))))))
private def thmAC_19 : Cert := (.K [223,3967] 1 (.A 3538564 [3,7,13,233] .T) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [2,3,5,7,233] .T) (.A 2097152 [3,7,233] (.A 4194271 [2,3] (.K [131071] 5 .T (.A 4194304 [3,5] .T)))))))
private def thmAC_20 : Cert := (.A 2031103 [5] (.K [3967] 9 .T (.A 2097152 [3,7,233] .T)))
private def thmAC_21 : Cert := (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [5,233] .T))))
private def thmAC_22 : Cert := (.A 126943 [3,5] (.K [3967] 5 (.A 131071 [7] (.K [] 17 .U (.A 253888 [2,3,5] (.A 507776 [3,11,13] (.A 524287 [19] (.K [] 19 (.A 1048573 [3,211] (.K [524287] 1 (.A 2097148 [3,5,13,233] (.A 4194296 [2,3,5,7] .T)) (.A 1048576 [3] (.A 2097152 [3,5,7,13,233] thmAC_16)))) (.A 1015552 [3,211] (.A 2031104 [3,5,13] .T)))))))) (.A 131056 [7] (.A 131071 [] (.K [] 17 (.A 262144 [2,3,11] (.A 524287 [3,5,11,13,19] (.K [] 19 (.A 1048573 [2,3,13] (.K [524287] 1 (.A 1769281 [3,5,13] (.K [223,3967] 1 thmAC_17 thmAC_18)) (.A 1048576 [3] (.A 1769281 [5,13] thmAC_19)))) (.A 524288 [] (.A 1048576 [2,3,13] (.A 1769281 [5,13] (.K [223,3967] 1 .T thmAC_20))))))) (.A 262112 [2,3] (.A 524224 [3,5,11,13,19] (.A 524287 [] (.K [] 19 (.A 1048573 [2,3] (.K [524287] 1 (.A 1769281 [3,5,13] thmAC_21) (.A 1048576 [3] .T))) (.A 1048448 [2,3] .T))))))))))
private def thmAC_23 : Cert := (.A 34359467008 [3,5,7] (.A 68718934016 [3,31] (.A 137437868032 [2,3,5,7,20897] (.A 274875736064 [3,7,223] (.A 478830393343 [3,5] (.K [233803903] 11 (.A 957660786688 [3,5,7,11,3697] .T) (.A 549751472128 [5,3697] (.A 1099502944256 [3,7,11] .T))))))))
private def thmAC_24 : Cert := (.A 17037999988736 [3,5,7,11,431] (.A 34075999977472 [2,3,5,11,17,67] (.A 68151999954944 [3,7,13,61,67,103] (.A 136303999909888 [3,5,73523] (.A 166840907614207 [3,137,257,2351] (.K [155383,524287] 11 (.A 333681815228416 [3,5,19,23] (.A 667363630456832 [3,7,127] (.A 1334727260913664 [3,5,17,23] .T))) (.A 272607999819776 [3,5] (.A 281474439839743 [3,5] (.K [524287] 29 (.A 562948879679488 [2,3,5,7,19] (.A 1125897759358976 [3,7,17,19,23,127] .T)) (.A 545215999639552 [2,3,7,19] (.A 1090431999279104 [3,7,19,23,127,193] .T)))))))))))
private def thmAC_25 : Cert := (.A 15322572587008 [3,5,7,11,431] (.A 30645145174016 [2,3,5,11,17,67] (.A 61290290348032 [3,7,13,61,67,103] .T)))
private def thmAC_26 : Cert := (.K [233803903] 15 .T (.A 8518999994368 [5] .T))
private def thmAC_27 : Cert := (.A 7661286293503 [2,3,5] (.K [233803903] 15 .T (.A 8796093022208 [3,431] .T)))
private def thmAC_28 : Cert := (.A 34359738368 [3,5,7,31] (.A 68719476736 [3,5,17,20897] (.A 137438953472 [2,3,5,7,223] (.A 274877906944 [3,5,7,13,79] (.A 478830393343 [3,5] (.K [233803903] 11 (.A 957660786688 [3,5,7,11] (.A 1915321573376 [3,5,7,47] (.A 3830643146752 [3,7,13367,1871621] (.A 4259499997183 [] (.K [2079833983] 11 (.A 8518999994368 [2,3,5,17] thmAC_24) (.A 7661286293504 [2,3,5,17] thmAC_25)))))) (.A 549755813888 [3,7] (.A 1099511627776 [3,5,7,11] (.A 2199023255552 [3,5,47,13367] (.A 4259499997183 [3,1392851] (.K [2079833983] 11 (.A 7661286293503 [2,3,5,17] thmAC_26) (.A 4398046511104 [3,5,17] thmAC_27))))))))))))
private def thmAC_29 : Cert := (.A 40732721152 [3,7,31,281] (.A 81465442304 [3,5,20897] .T))
private def thmAC_30 : Cert := (.A 33277343744 [3,5,7,17] .T)
private def thmAC_31 : Cert := (.A 40732721152 [3,7,31,281] (.A 81465442304 [3,5,17,20897] .T))
private def thmAC_32 : Cert := (.A 34359738368 [3,5,7,31] .T)
private def thmAC_33 : Cert := (.A 1073733343 [3] (.K [33554167] 5 (.A 2079833983 [3,5,47] (.K [16248703] 7 .U (.A 2147466688 [5] (.A 2147483647 [3] (.K [] 31 .U (.A 4294933376 [3] (.A 5091590143 [3,59] (.K [155383] 15 .U (.A 8589866752 [5,17] (.A 17179733504 [3,7] thmAC_23)))))))))) (.A 1870431232 [3,5,47] (.A 2079833983 [] (.K [16248703] 7 (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [3,5,59,9241] (.A 5091590143 [] (.K [155383] 15 .U (.A 8589934592 [3,5,7] (.A 17179869184 [3,5,11,17] thmAC_28))))) (.A 4159667968 [3,5] (.A 5091590143 [3,5,59] (.K [155383] 15 (.A 10183180288 [3,5,7] (.A 20366360576 [3,5,11,17] thmAC_29)) (.A 8319335936 [3,5] (.A 16638671872 [3,7,11] thmAC_30))))))) (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [3,5,59,9241] (.A 5091590143 [] (.K [155383] 15 (.A 10183180288 [3,5,7] (.A 20366360576 [3,5,17] thmAC_31)) (.A 8589934592 [3,5,7] (.A 17179869184 [3,5,17] thmAC_32))))) (.A 3740862464 [3] (.A 5091590143 [3,5,59] (.K [155383] 15 (.A 10183180288 [3,5,7] (.A 20366360576 [3,5,17] .T)) (.A 7481724928 [5] (.A 14963449856 [3,5,7] .T))))))))))))
private def thmAC_34 : Cert := (.A 1073733343 [3,5,19,113,233] (.K [33554167] 5 (.A 1108813087 [3,5] (.K [223,155383] 5 (.A 2079833983 [] (.K [16248703] 7 (.A 2147483647 [3,5] (.K [] 31 (.A 4294967296 [2,3,5,7,59,9241,33601] (.A 8589934592 [3,7,17,1447] .T)) (.A 4159667968 [5,7] (.A 8319335936 [2,3,59,33601] .T)))) (.A 2147483647 [3,5] (.K [] 31 (.A 4294967296 [2,3,7,59,9241,33601] (.A 8589934592 [3,5,7,17,1447] .T)) (.A 2217626176 [7] (.A 4435252352 [2,3,59,33601] .T)))))) (.A 2079833983 [2,3,5,13] (.K [16248703] 7 (.A 2147483647 [3,5] (.K [] 31 (.A 4294967296 [2,3,5,13,59,107,9241,33601] (.A 5091590143 [3,19379] (.K [155383] 15 .T (.A 8589934592 [3,5,7,17,1447] .T)))) (.A 4159667968 [3,5,13,107] (.A 5091590143 [2,3,59,19379,33601] (.K [155383] 15 .T (.A 8319335936 [3,5] .T)))))) (.A 2147466688 [3,5] (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,13,59,107,9241,33601] .T) (.A 4294933376 [2,3,5,13,107,33601] .T)))))))) (.A 1073733376 [] (.A 1108813087 [3,5] (.K [223,155383] 5 (.A 2079833983 [] (.K [16248703] 7 (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,7,59,9241,33601] .T) (.A 4159667968 [5,7] .T))) (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,7,59,9241,33601] .T) (.A 2217626176 [7] (.A 4435252352 [2,3,5,59,33601] .T)))))) (.A 2079833983 [2,3,5,13] (.K [16248703] 7 (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,13,59,107,9241,33601] .T) (.A 4159667968 [3,5,13,107] .T))) (.A 2147466752 [3] (.A 2147483647 [3] (.K [] 31 (.A 4294967296 [2,3,5,13,59,107,9241,33601] .T) (.A 4294933504 [2,3,5,13,107,33601] .T)))))))))))
private def thmAC_35 : Cert := (.K [524287] 5 .U (.A 32497408 [3,5,7] (.A 33554167 [3] (.K [4194271] 3 (.A 67108336 [2,3,5,11,17,31] (.A 116916223 [2,3,5,23] (.K [223] 19 .U (.A 134216672 [3,2239] (.A 233803903 [3,7] (.K [223,8191] 7 (.A 467607808 [3,5,7,37] (.A 935215616 [3,5,233] thmAC_33)) (.A 268433344 [3,5,7,13] (.A 536866688 [3,5,7,31,37] thmAC_34)))))))) (.A 64994816 [2,3,5,31] (.A 116916223 [2,3,5,11,23] (.K [223] 19 (.A 233832448 [3,5,7,229,2239] (.A 467664896 [3,7,37] (.A 935329792 [3,5,7,17,233] .T))) (.A 129989632 [2239] (.A 233803903 [3,7,229] (.K [223,8191] 7 (.A 467607808 [3,5,7,37] .T) (.A 259979264 [3,13] (.A 519958528 [3,5,7,31,37] .T))))))))))))
private def thmAC_36 : Cert := (.A 20366360576 [3,5] .T)
private def thmAC_37 : Cert := (.A 16638672896 [3,5,7,17] .T)
private def thmAC_38 : Cert := (.A 10183180288 [3,5,7,17] (.A 20366360576 [3,5] .T))
private def thmAC_39 : Cert := (.A 8589934592 [3,5,7,17] (.A 17179869184 [3,5] .T))
private def thmAC_40 : Cert := (.A 10183180288 [3,5,7,17] .T)
private def thmAC_41 : Cert := (.A 8589866752 [3,5,17] .T)
private def thmAC_42 : Cert := (.A 10183180288 [3,5,7] .T)
private def thmAC_43 : Cert := (.A 8589934592 [3,5,7] .T)
private def thmAC_44 : Cert := (.A 8319336448 [5] .T)
private def thmAC_45 : Cert := (.A 7481724928 [5] .T)
private def thmAC_46 : Cert := (.A 467607808 [3,5,37] (.A 935215616 [3,5,233] (.A 1073733343 [5] (.K [33554167] 5 (.A 2147466688 [3,5,47] (.A 2147483647 [17] (.K [] 31 (.A 4159668223 [3] (.K [126943] 15 (.A 5091590143 [3,9241] (.K [155383] 15 (.A 10183180288 [3,5,7,17] thmAC_36) (.A 8319336448 [5] thmAC_37))) (.A 4294967296 [3,9241] (.A 5091590143 [] (.K [155383] 15 thmAC_38 thmAC_39))))) (.A 4159668223 [3] (.K [126943] 15 (.A 5091590143 [3] (.K [155383] 15 (.A 10183180288 [5,7,17] .T) (.A 8319336448 [5] .T))) (.A 4294933376 [3] (.A 5091590143 [3] (.K [155383] 15 thmAC_40 thmAC_41)))))))) (.A 1870431232 [3,5,47] (.A 2147483647 [3,17] (.K [] 31 (.A 4159668223 [3] (.K [126943] 15 (.A 5091590143 [3,5,9241] (.K [155383] 15 (.A 10183180288 [3,5,7] .T) (.A 8319336448 [5] .T))) (.A 4294967296 [3,5,9241] (.A 5091590143 [] (.K [155383] 15 thmAC_42 thmAC_43))))) (.A 3740862464 [3] (.A 4159668223 [] (.K [126943] 15 (.A 5091590143 [3,5] (.K [155383] 15 .T thmAC_44)) (.A 5091590143 [3,5] (.K [155383] 15 .T thmAC_45))))))))))))
private def thmAC_47 : Cert := (.A 10183180288 [3,5,7,17] .T)
private def thmAC_48 : Cert := (.A 8589934592 [3,5,7,17] .T)
private def thmAC_49 : Cert := (.A 10183180288 [3,5,7,17] .T)
private def thmAC_50 : Cert := (.A 8589866752 [3,5,7,17] .T)
private def thmAC_51 : Cert := (.A 10183180288 [2,3,5,7] .T)
private def thmAC_52 : Cert := (.A 8589934592 [2,3,5,7] .T)
private def thmAC_53 : Cert := (.A 8319336448 [2,3,5,7] .T)
private def thmAC_54 : Cert := (.A 519958528 [3,5,7,31,37] (.A 1039917056 [3,5,233] (.A 1073733343 [19] (.K [33554167] 5 (.A 1108813087 [3] (.K [223,155383] 5 (.A 2147483647 [3,5,17,4021] (.K [] 31 (.A 4294967296 [3,7,9241,33601] (.A 8589934592 [3,5,7,17] (.A 17179869184 [3,5,7] .T))) (.A 2217626176 [7] (.A 4435252352 [3,33601] (.A 8870504704 [3,5,7,17] .T))))) (.A 2147466688 [2,3,5,13,4021] (.A 2147483647 [17] (.K [] 31 (.A 4294967296 [2,3,5,13,9241,33601] (.A 5091590143 [3,19379] (.K [155383] 15 thmAC_47 thmAC_48))) (.A 4294933376 [2,3,5,13,33601] (.A 5091590143 [3,19379] (.K [155383] 15 thmAC_49 thmAC_50)))))))) (.A 1108813087 [3] (.K [223,155383] 5 (.A 2147483647 [3,17,4021] (.K [] 31 (.A 4294967296 [3,5,7,9241,33601] (.A 8589934592 [3,5,7] .T)) (.A 2217626176 [7] (.A 4435252352 [3,5,33601] (.A 8870504704 [3,5,7] .T))))) (.A 2079834112 [2,3,5,13,4021] (.A 2147483647 [3,17] (.K [] 31 (.A 4294967296 [2,3,5,13,9241,33601] (.A 5091590143 [3,19379] (.K [155383] 15 thmAC_51 thmAC_52))) (.A 4159668224 [2,3,5,13] (.A 5091590143 [3,5,19379,33601] (.K [155383] 15 .T thmAC_53))))))))))))
private def thmAC_55 : Cert := (.A 4294967296 [3,5,9241,33601] .T)
private def thmAC_56 : Cert := (.A 4294933504 [5,33601] .T)
private def thmAC_57 : Cert := (.A 268433344 [5,7] (.A 536866688 [3,5,31,37] (.A 1073733343 [2,3,5,7,19,233] (.K [33554167] 5 (.A 1108813087 [3] (.K [223,155383] 5 (.A 2147483647 [3,5,17] (.K [] 31 (.A 4159668223 [3,7] (.K [126943] 15 .T (.A 4294967296 [3,9241,33601] .T))) (.A 2217626176 [7] (.A 4159668223 [3] (.K [126943] 15 .T (.A 4435252352 [3,33601] .T)))))) (.A 2147466688 [2,3,5,13] (.A 2147483647 [17] (.K [] 31 (.A 4159668223 [2,3,5,13,197] (.K [126943] 15 .T (.A 4294967296 [3,9241,33601] .T))) (.A 4159668223 [2,3,5,13,197] (.K [126943] 15 .T (.A 4294933376 [3,33601] .T)))))))) (.A 1073733376 [] (.A 1108813087 [3] (.K [223,155383] 5 (.A 2147483647 [3,5,17] (.K [] 31 (.A 4159668223 [3,7] (.K [126943] 15 .T (.A 4294967296 [3,5,9241,33601] .T))) (.A 2217626176 [7] .T))) (.A 2147466752 [2,3,5,13] (.A 2147483647 [17] (.K [] 31 (.A 4159668223 [2,3,5,13,197] (.K [126943] 15 .T thmAC_55)) (.A 4159668223 [2,3,5,13,197] (.K [126943] 15 .T thmAC_56))))))))))))
private def thmAC_58 : Cert := (.A 1039917056 [3,5,7,17,233] .T)
private def thmAC_59 : Cert := (.A 935329792 [3,5,7,17,233] .T)
private def thmAC_60 : Cert := (.K [126943] 11 (.A 519958528 [3,5,37] .T) (.A 467607808 [3,5,37] .T))
private def thmAC_61 : Cert := (.K [126943] 11 (.A 519958528 [3,5,7,31,37] .T) (.A 268434944 [3,7] (.A 536869888 [3,5,7,31,37] .T)))
private def thmAC_62 : Cert := (.A 268433344 [5,7] .T)
private def thmAC_63 : Cert := (.K [126943] 11 .T (.A 268433408 [3,7] .T))
private def thmAC_64 : Cert := (.A 16777183 [] (.K [524287] 5 (.A 33554167 [2,3,5,7] (.K [4194271] 3 (.A 67108336 [2,3,5,11,17,31,59] (.A 116916223 [3,5,23] (.K [223] 19 .U (.A 134216672 [3] (.A 233803903 [3,7,19,3041] (.K [223,8191] 7 (.A 259979263 [] (.K [126943] 11 .U thmAC_46)) (.A 259979263 [3] (.K [126943] 11 thmAC_54 thmAC_57)))))))) (.A 33554368 [5] (.A 67108736 [2,3,5,11,31,59] (.A 116916223 [3,5,23] (.K [223] 19 (.A 233832448 [3,5,7,19,229] (.A 259979263 [] (.K [126943] 11 (.A 519958528 [3,5,7,37] thmAC_58) (.A 467664896 [3,7,37] thmAC_59)))) (.A 134217472 [3,19,229] (.A 233803903 [3,7,3041] (.K [223,8191] 7 (.A 259979263 [] thmAC_60) (.A 259979263 [3] thmAC_61)))))))))) (.A 33554167 [2,3,5,7] (.K [4194271] 3 (.A 67108336 [2,3,5,11,17,31,59] (.A 116916223 [2,3,5,23] (.K [223] 19 (.A 233832448 [3,5,7] (.A 259979263 [] (.K [126943] 11 (.A 519958528 [3,5,7,37] .T) (.A 467664896 [3,5,7,37] .T)))) (.A 134216672 [3] (.A 233803903 [3,7,3041] (.K [223,8191] 7 .T (.A 259979263 [3,13] (.K [126943] 11 .T thmAC_62)))))))) (.A 33554176 [] (.A 67108352 [2,3,5,11,31,59] (.A 116916223 [2,3,5,23] (.K [223] 19 (.A 233832448 [3,5,7,229] .T) (.A 134216704 [3,229] (.A 233803903 [3,7,3041] (.K [223,8191] 7 .T (.A 259979263 [3,13] thmAC_63))))))))))))
private def thmAC_65 : Cert := (.A 16777183 [71,1531] (.K [524287] 5 (.A 33554368 [2,3,5,7] (.A 67108351 [2,3,5,11,31] (.K [131071] 9 (.A 116916223 [3,5,23] (.K [223] 19 .T (.A 134216704 [3,31,2239] .T))) (.A 67108736 [3] (.A 116916223 [3,5,23] (.K [223] 19 .T (.A 134217472 [3,19,2239] .T))))))) (.A 32497408 [2,3,5,7] (.A 64994816 [2,3,5,31] .T))))
private def thmAC_66 : Cert := (.A 16777183 [71,1531] (.K [524287] 5 (.A 33554368 [2,3,5,7] (.A 67108351 [2,3,5,11,31,59] (.K [131071] 9 .T (.A 67108736 [3] .T)))) (.A 16777216 [3] (.A 33554432 [2,3,5,7,31] (.A 67108351 [2,3,5,11,59] (.K [131071] 9 .T (.A 67108864 [3,5] .T)))))))
private def thmAC_67 : Cert := (.A 1048447 [3,211] (.K [8191] 7 .U (.A 1048573 [13] (.K [524287] 1 .U (.A 1048576 [3] (.A 2097152 [2,3,5,7,89] (.A 4194271 [3,5,7] (.K [131071] 5 (.A 8388544 [3,5,7,17] (.A 16248703 [3,37,47] (.K [126943] 7 (.A 16777183 [3,1531] thmAC_35) (.A 16777088 [3,1531] thmAC_64)))) (.A 4194304 [3,5] (.A 8388608 [3,5,17,47] (.A 16248703 [3,37] (.K [126943] 7 thmAC_65 thmAC_66))))))))))))
private def thmAC_68 : Cert := (.A 33554167 [2,3,5,7] (.K [4194271] 3 .T (.A 33554176 [] .T)))
private def thmAC_69 : Cert := (.A 33550304 [2,3,5,7,71] .T)
private def thmAC_70 : Cert := (.A 16777088 [3] .T)
private def thmAC_71 : Cert := (.A 16775168 [3] .T)
private def thmAC_72 : Cert := (.A 621536 [3] (.A 1048447 [3,211] (.K [8191] 7 (.A 2096893 [3,5,13,89] (.K [1048447] 1 (.A 4193788 [3,5,7] (.A 4194271 [] (.K [131071] 5 (.A 8388544 [3,5,7,17] (.A 16248703 [3,47] (.K [126943] 7 (.A 32497408 [3,5,7] .T) (.A 16777088 [3,7] thmAC_68)))) (.A 8387576 [3,5,17] (.A 16248703 [3,47] (.K [126943] 7 (.A 32497408 [2,3,5,7,71] .T) (.A 16775152 [7] thmAC_69))))))) (.A 2096896 [] (.A 4193792 [3,5,7] (.A 4194271 [] (.K [131071] 5 (.A 8388544 [3,5,7,17] (.A 16248703 [3,47] (.K [126943] 7 .T thmAC_70))) (.A 8387584 [3,5,17] (.A 16248703 [3,47] (.K [126943] 7 .T thmAC_71))))))))) (.A 1243072 [3,13,89] (.A 2486144 [2,3,5,7] (.A 4194271 [3,5,7] (.K [131071] 5 (.A 8388544 [3,5,7,17] .T) (.A 4972288 [3,5] (.A 9944576 [3,17,47] .T)))))))))
private def thmAC_73 : Cert := (.A 1272905728 [3,5,17,29,43] (.A 2079833983 [3] (.K [16248703] 7 (.A 2147477503 [3] (.K [1048573] 11 (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294955008 [3,5,37] .T))) (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4159667968 [3,5] .T))))) (.A 2147477503 [3] (.K [1048573] 11 (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294955008 [3,5,37] .T))) (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 2545811456 [3] .T))))))))
private def thmAC_74 : Cert := (.A 1073733616 [3,17,29,43] (.A 2079833983 [3] (.K [16248703] 7 (.A 2147477503 [3] (.K [1048573] 11 (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294955008 [5,37] .T))) (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4159667968 [5] .T))))) (.A 2147467232 [3] (.A 2147477503 [] (.K [1048573] 11 (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294955008 [3,5,37] .T))) (.A 2147483647 [] (.K [] 31 (.A 4294967296 [3,5,37,9241] .T) (.A 4294934464 [3,5,37] .T)))))))))
private def thmAC_75 : Cert := (.A 1272905728 [3,5,17,43] (.A 2079833983 [3] (.K [16248703] 7 .T (.A 2147477503 [3,7] (.K [1048573] 11 .T (.A 2147483647 [] (.K [] 31 .T (.A 2545811456 [3] .T))))))))
private def thmAC_76 : Cert := (.A 935329792 [17] (.A 1870659584 [3,43] .T))
private def thmAC_77 : Cert := (.A 1108820224 [3,19,29,43] .T)
private def thmAC_78 : Cert := (.A 636452863 [] (.K [19423] 15 (.A 1272905728 [3,5,13,29,43] .T) (.A 1073733616 [3,13,29,43] .T)))
private def thmAC_79 : Cert := (.K [223,19423] 7 (.A 1108820224 [3,19,43] .T) (.A 636452863 [] (.K [19423] 15 (.A 1272905728 [3,5,13,43] .T) (.A 1073733632 [3,13,43] .T))))
private def thmAC_80 : Cert := (.A 32497408 [2,3,5,71,1447] (.A 64994816 [3,5,31,97,2693] (.A 67108351 [29] (.K [131071] 9 (.A 116916223 [2,3] (.K [223] 19 (.A 233832448 [3,5,7,13,31,2239] (.A 467664896 [3,17] (.A 536866807 [3,5] (.K [67108351] 3 (.A 636452863 [5,233] (.K [19423] 15 thmAC_73 thmAC_74)) (.A 636452863 [5,233] (.K [19423] 15 thmAC_75 thmAC_76)))))) (.A 134216704 [3,31,2239] (.A 268433408 [2,3,5,7,13,17] (.A 536866807 [3,5,17] (.K [67108351] 3 (.A 554410111 [5,233] (.K [223,19423] 7 thmAC_77 thmAC_78)) (.A 536866816 [] (.A 554410111 [5,233] thmAC_79)))))))) (.A 116916223 [2,3] (.K [223] 19 (.A 233832448 [3,5,7,13,2239] (.A 467664896 [3,11,17] (.A 636452863 [3,5,233] (.K [19423] 15 .T (.A 935329792 [17] .T))))) (.A 129989632 [2239] (.A 259979264 [2,3,5,7,11,13] (.A 519958528 [3,5,11,17] .T)))))))))
private def thmAC_81 : Cert := (.A 16777184 [3,71,1447] (.A 33554368 [2,3,5] (.A 67108351 [3,5,29,31,59,97,2693] (.K [131071] 9 (.A 116916223 [2,3] (.K [223] 19 (.A 233832448 [3,5,7,13,31] .T) (.A 134216704 [3,31] (.A 259979263 [2,3,5,7,13,3041] (.K [126943] 11 .T (.A 268433408 [3,17] .T)))))) (.A 67108736 [3] (.A 116916223 [2,3] (.K [223] 19 (.A 233832448 [3,5,7,13] .T) (.A 134217472 [3,13] (.A 259979263 [2,3,5,7,11,3041] (.K [126943] 11 .T (.A 268434944 [3,11,17] .T)))))))))))
private def thmAC_82 : Cert := (.A 16777183 [3,1447] (.K [524287] 5 (.A 17325313 [3] (.K [8662657] 1 (.A 33554167 [3,5] (.K [4194271] 3 .T (.A 34650628 [5,31] .T))) (.A 33554167 [3,5] (.K [4194271] 3 .T (.A 33554368 [5] .T))))) (.A 17325313 [3] (.K [8662657] 1 (.A 33554167 [3,5] (.K [4194271] 3 .T (.A 34650628 [3,5,31] .T))) (.A 32497408 [5] .T)))))
private def thmAC_83 : Cert := (.A 16777183 [3,1447] (.K [524287] 5 (.A 17325313 [3] (.K [8662657] 1 (.A 33554167 [3] (.K [4194271] 3 .T (.A 34650628 [5,31] .T))) (.A 33554167 [3] (.K [4194271] 3 .T (.A 33554368 [5] .T))))) (.A 17325313 [3] (.K [8662657] 1 (.A 33554167 [3] (.K [4194271] 3 .T (.A 34650628 [3,5,31] .T))) (.A 17325316 [] (.A 33554167 [3] (.K [4194271] 3 .T (.A 34650632 [3,31] .T))))))))
private def thmAC_84 : Cert := (.A 16777183 [3,1447] (.K [524287] 5 (.A 33554167 [3,5] (.K [4194271] 3 .T (.A 33554368 [5] .T))) (.A 32497408 [3,5] .T)))
private def thmAC_85 : Cert := (.A 16777088 [3,1447] (.A 16777183 [] (.K [524287] 5 (.A 33554167 [2,3,5] (.K [4194271] 3 .T (.A 33554368 [5] .T))) (.A 33554167 [2,3,5] (.K [4194271] 3 .T (.A 33554176 [] .T))))))
private def thmAC_86 : Cert := (.K [126943] 7 .T (.A 16777183 [71,1447] (.K [524287] 5 .T (.A 17325313 [3] (.K [8662657] 1 .T (.A 17325316 [] .T))))))
private def thmAC_87 : Cert := (.K [126943] 7 .T (.A 16777183 [71,1447] (.K [524287] 5 .T (.A 16777216 [3] .T))))
private def thmAC_88 : Cert := (.K [] 19 (.A 1048573 [3,5,13,17,211] (.K [524287] 1 (.A 2097148 [3,5] (.A 4194271 [3,5,7,11,41] (.K [131071] 5 .U (.A 4194296 [3] (.A 8388592 [2,3,7,17] (.A 8662657 [47] (.K [223,19423] 1 .U (.A 16248703 [3,5] (.K [126943] 7 thmAC_80 thmAC_81))))))))) (.A 1048576 [3] (.A 2097152 [3,5,7] (.A 4194271 [3,5,11,41] (.K [131071] 5 (.A 8388544 [2,3,5,7,17] (.A 8662657 [3,47] (.K [223,19423] 1 (.A 16248703 [] (.K [126943] 7 thmAC_82 thmAC_83)) (.A 16248703 [3,5] (.K [126943] 7 thmAC_84 thmAC_85))))) (.A 4194304 [3,5] (.A 8388608 [2,3,17,47] (.A 8662657 [] (.K [223,19423] 1 (.A 16248703 [] thmAC_86) (.A 16248703 [3,5] thmAC_87))))))))))) (.A 1048444 [3,5,17,211] (.A 2096888 [3,5,13] (.A 4193776 [3,5,7,11,41] (.A 4194271 [] (.K [131071] 5 (.A 8388544 [2,3,7,17] .T) (.A 8387552 [2,3,17] .T)))))))
private def thmAC_89 : Cert := (.A 16777088 [3] .T)
private def thmAC_90 : Cert := (.A 524287 [3] (.K [] 19 (.A 1048573 [3,5,13,211] (.K [524287] 1 (.A 2097148 [3,5,13] (.A 4194271 [3,5,7,11] (.K [131071] 5 (.A 8388544 [2,3,7,17,137] (.A 8662657 [7,47] (.K [223,19423] 1 .T (.A 16248703 [3,5] (.K [126943] 7 .T thmAC_89))))) (.A 4194296 [3] (.A 8388592 [2,3,7,17,137] .T))))) (.A 1048576 [3] (.A 2097152 [3,5,7,13] (.A 4194271 [3,5,11] (.K [131071] 5 (.A 8388544 [2,3,5,7,17,137] .T) (.A 4194304 [3,5] (.A 8388608 [2,3,17,47,137] .T)))))))) (.A 1048448 [3,5,211] (.A 2096896 [3,5,13] (.A 4193792 [3,5,7,11] .T)))))
private def thmAC_91 : Cert := (.A 1048447 [3,5,211] (.K [8191] 7 (.A 1048573 [13] (.K [524287] 1 (.A 2096893 [3,5] (.K [1048447] 1 (.A 4193788 [3,5,7,11] .T) (.A 2097148 [3,5] (.A 4194271 [3,5,7,11] (.K [131071] 5 .T (.A 4194296 [3] .T)))))) (.A 2096893 [3,5] (.K [1048447] 1 (.A 4193788 [3,5,7,11] .T) (.A 2096896 [] (.A 4193792 [3,5,7,11] .T)))))) (.A 1048573 [13] (.K [524287] 1 (.A 2097148 [2,3,5] (.A 4194271 [3,5,7,11] (.K [131071] 5 .T (.A 4194296 [3] .T)))) (.A 1048576 [3] (.A 2097152 [2,3,5,7] .T))))))
private def thmAC_92 : Cert := (.A 524288 [] (.A 1048447 [3,5,211] (.K [8191] 7 (.A 2096893 [3,5,13] (.K [1048447] 1 .T (.A 2096896 [] .T))) (.A 1048576 [3,13] (.A 2097152 [2,3,5,7] .T)))))
private def thmAC_93 : Cert := (.K [] 19 (.A 1048573 [3,17,211] (.K [524287] 1 (.A 2097148 [3,5,89] (.A 4194296 [3,5,7,41] (.A 8388592 [3,5,7,17] (.A 16248703 [3,47] (.K [126943] 7 .T (.A 16777184 [3,1447] .T)))))) (.A 1048576 [3] (.A 2097152 [3,5,7,89] (.A 4194304 [3,5,41] (.A 8388608 [3,5,17,47] .T)))))) (.A 1048444 [3,17,211] (.A 2096888 [3,5,89] (.A 4193776 [3,5,7,41] .T))))
private def thmAC_94 : Cert := (.A 524287 [] (.K [] 19 (.A 1048573 [3,211] (.K [524287] 1 (.A 2097148 [3,5,13,89] (.A 4194296 [3,5,7] (.A 8388592 [3,5,7,17,137] .T))) (.A 1048576 [3] (.A 2097152 [3,5,7,13,89] (.A 4194304 [3,5] .T))))) (.A 1048448 [3,211] (.A 2096896 [3,5,13,89] .T))))
private def thmAC_95 : Cert := (.A 1048447 [3,211] (.K [8191] 7 (.A 1048573 [] (.K [524287] 1 (.A 2096893 [3,5,89] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 2097148 [5] (.A 4194296 [3,5,7] .T)))) (.A 2096893 [3,5,89] (.K [1048447] 1 .T (.A 2096896 [] .T))))) (.A 1048573 [] (.K [524287] 1 (.A 2097148 [2,3,5,89] .T) (.A 1048576 [3] (.A 2097152 [2,3,5,7,89] .T))))))
private def thmAC_96 : Cert := (.A 621536 [3] (.A 1048447 [3,211] (.K [8191] 7 (.A 2096893 [3,5,89] (.K [1048447] 1 .T (.A 2096896 [] .T))) (.A 1243072 [3,89] .T))))
private def thmAC_97 : Cert := (.A 524287 [] (.K [] 19 (.A 1048573 [3,5,17,211] (.K [524287] 1 (.A 2097148 [3,5] .T) (.A 1048576 [3] (.A 2097152 [3,5,7] .T)))) (.A 1048444 [3,5,17,211] (.A 2096888 [3,5] .T))))
private def thmAC_98 : Cert := (.A 524224 [] (.A 524287 [] (.K [] 19 (.A 1048573 [3,5,211] (.K [524287] 1 (.A 2097148 [3,5,13] .T) (.A 1048576 [3] (.A 2097152 [3,5,7,13] .T)))) (.A 1048448 [3,5,211] .T))))
private def thmAC_99 : Cert := (.K [] 19 (.A 1048447 [3,5,211] (.K [8191] 7 .T (.A 1048573 [] (.K [524287] 1 .T (.A 1048576 [3] .T))))) (.A 1015552 [3,5,211] .T))
private def thmAC_100 : Cert := (.K [14154247] 1 .T (.A 28308496 [] .T))
private def thmAC_101 : Cert := (.A 33554167 [3,7] (.K [4194271] 3 .T (.A 33554176 [] .T)))
private def thmAC_102 : Cert := (.K [2031103] 3 (.A 32497648 [3,5,7,1447] .T) (.A 16777088 [3,1447] (.A 33554167 [3,5,7] (.K [4194271] 3 .T (.A 33554176 [] .T)))))
private def thmAC_103 : Cert := (.K [2031103] 3 .T (.A 16248832 [] .T))
private def thmAC_104 : Cert := (.A 14154256 [3,7,47,197] .T)
private def thmAC_105 : Cert := (.A 8388544 [3,5,7,17] (.A 16777088 [3,7,47,1447] .T))
private def thmAC_106 : Cert := (.K [223,3967] 3 (.A 14154256 [3,7,47,197] .T) (.A 8388592 [3,5,7,17] (.A 16777184 [3,47,71,1447] .T)))
private def thmAC_107 : Cert := (.A 16248823 [3,47] (.K [2031103] 3 .T (.A 16777088 [3,1447] .T)))
private def thmAC_108 : Cert := (.K [223,3967] 3 .T (.A 8388544 [3,5,7,17] .T))
private def thmAC_109 : Cert := (.A 7077127 [5] (.K [223,3967] 3 .T (.A 8388608 [3,5,17,47] .T)))
private def thmAC_110 : Cert := (.K [] 19 (.A 1048573 [2,3,13,17] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 (.A 3538564 [3,5,7,13] (.A 4194271 [41] (.K [131071] 5 (.A 8388544 [3,5,7] (.A 14154247 [3,7,47] (.K [1769281] 3 (.A 28308493 [3,7,1447] thmAC_100) (.A 16777088 [3,1447] thmAC_101)))) (.A 7077128 [3,5] (.A 14154247 [3,7,47] (.K [1769281] 3 .T (.A 14154256 [] .T))))))) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7] (.A 4194271 [41] (.K [131071] 5 (.A 8388544 [3,5,7,17] (.A 16248823 [3,7,47] thmAC_102)) (.A 8124416 [3,5,17] (.A 16248823 [3,7,47] thmAC_103))))) (.A 2097148 [3,5] (.A 4194271 [3,7,41] (.K [131071] 5 (.A 7077127 [3,5] (.K [223,3967] 3 thmAC_104 thmAC_105)) (.A 4194296 [3] (.A 7077127 [3,5] thmAC_106))))))))) (.A 1048576 [3] (.A 1769281 [89] (.K [223,3967] 1 (.A 3538564 [3,7,13] (.A 4194271 [41] (.K [131071] 5 (.A 8388544 [3,5,7] .T) (.A 7077128 [3,5] .T)))) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7] (.A 4194271 [41] (.K [131071] 5 (.A 8388544 [3,5,7,17] thmAC_107) (.A 8124416 [3,5,17] .T)))) (.A 2097152 [3,7] (.A 4194271 [3,41] (.K [131071] 5 (.A 7077127 [3,5] thmAC_108) (.A 4194304 [3,5] thmAC_109))))))))))) (.A 1048444 [2,3,17] (.A 1769281 [3,13,89] (.K [223,3967] 1 (.A 3538564 [3,7,13] .T) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7] .T) (.A 2096888 [3] (.A 4193776 [3,7,41] .T))))))))
private def thmAC_111 : Cert := (.K [223,3967] 3 .T (.A 8388544 [5,7,17,137] .T))
private def thmAC_112 : Cert := (.A 7077127 [3,5] (.K [223,3967] 3 .T (.A 8388592 [3,5,7,17,137] .T)))
private def thmAC_113 : Cert := (.A 8124416 [3,5,17] .T)
private def thmAC_114 : Cert := (.A 4194304 [3,5] .T)
private def thmAC_115 : Cert := (.A 524287 [3] (.K [] 19 (.A 1048573 [2,3,13] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 (.A 3538564 [3,5,7,13] (.A 4194271 [3] (.K [131071] 5 (.A 8388544 [3,5,7,137] .T) (.A 7077128 [3,5] .T)))) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7,13] (.A 4194271 [3] (.K [131071] 5 (.A 8388544 [3,5,7,17,137] .T) (.A 8124416 [3,5,17] .T)))) (.A 2097148 [3,5,13] (.A 4194271 [3,7] (.K [131071] 5 (.A 7077127 [3,5] thmAC_111) (.A 4194296 [3] thmAC_112)))))))) (.A 1048576 [3] (.A 1769281 [89] (.K [223,3967] 1 (.A 3538564 [3,7,13] .T) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7,13] (.A 4194271 [3] (.K [131071] 5 .T thmAC_113))) (.A 2097152 [3,7,13] (.A 4194271 [3] (.K [131071] 5 .T thmAC_114)))))))))) (.A 1048448 [2,3] (.A 1769281 [3,13,89] (.K [223,3967] 1 (.A 3538564 [3,7,13] .T) (.A 2031103 [5] (.K [3967] 9 (.A 4062208 [3,5,7,13] .T) (.A 2096896 [13] (.A 4193792 [3,7] .T)))))))))
private def thmAC_116 : Cert := (.K [131071] 5 .T (.A 4194296 [3] .T))
private def thmAC_117 : Cert := (.A 1048447 [2,3] (.K [8191] 7 (.A 1048573 [13] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7,13] .T) (.A 3538564 [3,5,7,13] .T))) (.A 2031103 [5] (.K [3967] 9 (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 4062208 [3,5,7] .T))) (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 2097148 [3,5] (.A 4194271 [3,7] thmAC_116)))))))) (.A 1769281 [3,89] (.K [223,3967] 1 (.A 2096893 [] (.K [1048447] 1 .T (.A 3538564 [3,7,13] .T))) (.A 2031103 [5] (.K [3967] 9 (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 4062208 [3,5,7] .T))) (.A 2096893 [] (.K [1048447] 1 (.A 4193788 [3,5,7] .T) (.A 2096896 [] (.A 4193792 [3,7] .T)))))))))) (.A 1048573 [13] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 (.A 3538564 [3,5,7,13] .T) (.A 2031103 [2,5] (.K [3967] 9 (.A 4062208 [3,5,7] .T) (.A 2097148 [3,5] (.A 4194271 [3,5,7] (.K [131071] 5 .T (.A 4194296 [3] .T)))))))) (.A 1048576 [3] (.A 1769281 [89] (.K [223,3967] 1 .T (.A 2031103 [2,5] (.K [3967] 9 .T (.A 2097152 [3,7] .T))))))))))
private def thmAC_118 : Cert := (.A 621536 [3] (.A 1048447 [2,3] (.K [8191] 7 (.A 1769281 [3,13,89] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096893 [] (.K [1048447] 1 .T (.A 2096896 [] .T))))))) (.A 1243072 [3,13,89] .T))))
private def thmAC_119 : Cert := (.K [] 19 (.A 1048573 [2,3,5,13,17] (.K [524287] 1 (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [3,5] .T))))) (.A 1048576 [3] (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097152 [3,7] .T)))))))) (.A 1048444 [2,3,5,17] (.A 1769281 [3,13] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096888 [3] .T)))))))
private def thmAC_120 : Cert := (.A 524287 [3] (.K [] 19 (.A 1048573 [2,3,5,13] (.K [524287] 1 (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [3,5,13] .T))))) (.A 1048576 [3] (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097152 [3,7,13] .T)))))))) (.A 1048448 [2,3,5] (.A 1769281 [3,13] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096896 [13] .T))))))))
private def thmAC_121 : Cert := (.A 1048447 [2,3,5] (.K [8191] 7 (.A 1048573 [13] (.K [524287] 1 (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096893 [] (.K [1048447] 1 .T (.A 2097148 [3,5] .T))))))) (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2096893 [] (.K [1048447] 1 .T (.A 2096896 [] .T))))))))) (.A 1048573 [13] (.K [524287] 1 (.A 1769281 [3] (.K [223,3967] 1 .T (.A 2031103 [2,5] (.K [3967] 9 .T (.A 2097148 [3,5] .T))))) (.A 1048576 [3] .T)))))
private def thmAC_122 : Cert := (.A 524288 [] (.A 1048447 [2,3,5] (.K [8191] 7 .T (.A 1048576 [3,13] .T))))
private def thmAC_123 : Cert := (.K [] 19 (.A 1048573 [2,3,17] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [3,5] .T))))) (.A 1048576 [3] (.A 1769281 [89] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097152 [3,7] .T)))))))) (.A 1048444 [2,3,17] .T))
private def thmAC_124 : Cert := (.A 524287 [] (.K [] 19 (.A 1048573 [2,3] (.K [524287] 1 (.A 1769281 [3,89] (.K [223,3967] 1 .T (.A 2031103 [5] (.K [3967] 9 .T (.A 2097148 [5,13] .T))))) (.A 1048576 [3] .T))) (.A 1048448 [2,3] .T)))
private def thmAC_125 : Cert := (.A 1048447 [2,3] (.K [8191] 7 .T (.A 1048573 [] (.K [524287] 1 .T (.A 1048576 [3] .T)))))
private def thmAC_126 : Cert := (.A 621536 [3] .T)
private def thmAC_127 : Cert := (.A 524287 [] (.K [] 19 (.A 1048573 [2,3,5,17] (.K [524287] 1 .T (.A 1048576 [3] .T))) (.A 1048444 [2,3,5,17] .T)))
private def thmAC_128 : Cert := (.A 524224 [] (.A 524287 [] (.K [] 19 (.A 1048573 [2,3,5] (.K [524287] 1 .T (.A 1048576 [3] .T))) (.A 1048448 [2,3,5] .T))))
private def thmAC_129 : Cert := (.K [] 19 .T (.A 621568 [5] .T))
private def thmAC_130 : Cert := (.A 77696 [3,7] (.A 126943 [5] (.K [3967] 5 (.A 131071 [3] (.K [] 17 (.A 155383 [] (.K [19423] 3 (.A 262111 [3,5] (.K [8191] 5 .U (.A 310768 [3,5,11] (.A 524287 [3,13] (.K [] 19 thmAC_67 thmAC_72))))) (.A 262111 [3,5] (.K [8191] 5 (.A 524221 [3,11,13] (.K [262111] 1 (.A 524287 [3] thmAC_88) (.A 524224 [] thmAC_90))) (.A 262144 [3,11] (.A 524287 [3,13] (.K [] 19 thmAC_91 thmAC_92))))))) (.A 155383 [] (.K [19423] 3 (.A 262111 [3,5] (.K [8191] 5 (.A 524221 [3,5,13] (.K [262111] 1 (.A 524287 [] thmAC_93) (.A 524224 [] thmAC_94))) (.A 310768 [3,5] (.A 524287 [3,13] (.K [] 19 thmAC_95 thmAC_96))))) (.A 253888 [3,5] (.A 262111 [] (.K [8191] 5 (.A 524221 [3,13] (.K [262111] 1 thmAC_97 thmAC_98)) (.A 507776 [3,13] (.A 524287 [3] thmAC_99))))))))) (.A 131071 [3] (.K [] 17 (.A 155383 [] (.K [19423] 3 (.A 262111 [3] (.K [8191] 5 (.A 524221 [3,5,11,13] (.K [262111] 1 (.A 524287 [3] thmAC_110) (.A 524224 [] thmAC_115))) (.A 310768 [3,5,11] (.A 524287 [3,5,13] (.K [] 19 thmAC_117 thmAC_118))))) (.A 262111 [3] (.K [8191] 5 (.A 524221 [3,5,11,13] (.K [262111] 1 (.A 524287 [3] thmAC_119) (.A 524224 [] thmAC_120))) (.A 262144 [3,11] (.A 524287 [3,5,13] (.K [] 19 thmAC_121 thmAC_122))))))) (.A 155383 [] (.K [19423] 3 (.A 262111 [3] (.K [8191] 5 (.A 524221 [3,5,13] (.K [262111] 1 (.A 524287 [] thmAC_123) (.A 524224 [] thmAC_124))) (.A 310768 [3,5] (.A 524287 [3,5,13] (.K [] 19 thmAC_125 thmAC_126))))) (.A 155392 [] (.A 262111 [3] (.K [8191] 5 (.A 524221 [3,5,13] (.K [262111] 1 thmAC_127 thmAC_128)) (.A 310784 [3] (.A 524287 [3,5,13] thmAC_129))))))))))))
private def thmAC_131 : Cert := (.A 65536 [3,7] (.A 126943 [5] (.K [3967] 5 (.A 131071 [3] (.K [] 17 (.A 262111 [2,3,5] (.K [8191] 5 .T (.A 262144 [3,11] .T))) (.A 253888 [2,3,5] .T))) (.A 131071 [3] (.K [] 17 (.A 262111 [2,3] (.K [8191] 5 .T (.A 262144 [3,11] .T))) (.A 131072 [] (.A 262111 [2,3] (.K [8191] 5 .T (.A 262144 [3] .T)))))))))
private def thmAC_132 : Cert := (.K [31] 11 .T (.A 65528 [3] .T))
private def thmAC_133 : Cert := (.K [31] 7 (.A 7933 [3,5] (.K [3967] 1 (.A 8191 [] (.K [] 13 .U (.A 15868 [3,5] (.A 19423 [3] (.K [607] 5 (.A 38848 [3,5,7,17] (.A 63463 [3] (.K [7933] 3 (.A 126928 [3,5] thmAC_7) (.A 77696 [3] thmAC_13)))) (.A 31736 [3,17] (.A 63463 [3,7] (.K [7933] 3 (.A 126928 [3,5] thmAC_14) (.A 63472 [] thmAC_15))))))))) (.A 7936 [] (.A 8191 [] (.K [] 13 (.A 16381 [3] (.K [8191] 1 (.A 19423 [3] (.K [607] 5 .U (.A 32764 [5,17,181] (.A 65528 [3,7] thmAC_22)))) (.A 16384 [3] (.A 19423 [] (.K [607] 5 (.A 38848 [3,5,7,17] thmAC_130) (.A 32768 [3,5,7,17] thmAC_131)))))) (.A 15872 [3] (.A 19423 [3] (.K [607] 5 (.A 38848 [5,7,17] (.A 77696 [3] .T)) (.A 31744 [5,17] (.A 63488 [3,7] .T)))))))))) (.A 4864 [3,5] (.A 8191 [2,3,5] (.K [] 13 (.A 16381 [3,5,59] (.K [8191] 1 (.A 19423 [2,3] (.K [607] 5 (.A 38848 [3,5,7,17,181] (.A 63487 [3,29] (.K [31] 11 .T (.A 77696 [3] .T)))) (.A 32764 [3,17,181] (.A 37633 [7] (.K [31,607] 1 .T (.A 63487 [3,29] thmAC_132)))))) (.A 16384 [3] (.A 19423 [2] (.K [607] 5 (.A 38848 [3,5,7,17] .T) (.A 32768 [3,7,17] .T)))))) (.A 9728 [3] (.A 19423 [2,3,5,59] (.K [607] 5 .T (.A 19456 [] .T))))))))
private def thmAC_134 : Cert := (.A 8191 [] (.K [] 13 (.A 16381 [17,71,83] (.K [8191] 1 (.A 32764 [3,181] (.A 65528 [2,3,5,7,167] .T)) (.A 16384 [3] (.A 32768 [3,7] (.A 65536 [2,3,5,7,167] .T))))) (.A 15856 [17,71,83] (.A 31712 [3] .T))))
private def thmAC_135 : Cert := (.A 8191 [] (.K [] 13 (.A 16381 [3,17,71] (.K [8191] 1 (.A 32764 [2,3,19,181] (.A 37657 [2,7] (.K [19,991] 1 .T (.A 65528 [3,5,167] .T)))) (.A 16384 [3] (.A 32768 [2,3,7,19] .T)))) (.A 14272 [17,71] (.A 28544 [2,3] .T))))
private def thmAC_136 : Cert := (.A 8191 [] (.K [] 13 (.A 16381 [3,37,71,83] (.K [8191] 1 .T (.A 16384 [3] .T))) (.A 15856 [3,37,71,83] .T)))
private def thmAC_137 : Cert := (.A 7936 [] (.A 8191 [] (.K [] 13 (.A 16381 [3,37,71] (.K [8191] 1 .T (.A 16384 [3] .T))) (.A 15872 [3,37,71] .T))))
private def thmAC_138 : Cert := (.K [3967] 1 .T (.A 7936 [] .T))
private def thmAC_139 : Cert := (.A 7933 [2,3,5] (.K [3967] 1 .T (.A 7936 [] .T)))
private def thmAC_140 : Cert := (.A 7168 [2,3,5,7] .T)
private def thmAC_141 : Cert := (.A 448 [3,5,13] (.A 607 [2,3,7] (.K [19] 5 (.A 991 [3] (.K [31] 5 .U (.A 1213 [3] (.K [607] 1 .U (.A 1216 [] (.A 1783 [] (.K [223] 3 .U (.A 2432 [3,23] (.A 3967 [3] thmAC_133))))))))) (.A 896 [3] (.A 991 [] (.K [31] 5 (.A 1783 [3] (.K [223] 3 (.A 3568 [5,7,11,23] (.A 7136 [3] (.A 7927 [] (.K [991] 3 thmAC_134 thmAC_135)))) (.A 1984 [7] (.A 3968 [3,11,23] (.A 7927 [2,3,5] (.K [991] 3 thmAC_136 thmAC_137)))))) (.A 1783 [3,11] (.K [223] 3 (.A 3568 [3,5,11,23] (.A 3967 [] (.K [31] 7 (.A 7933 [3] thmAC_138) (.A 7136 [3,7] .T)))) (.A 1792 [] (.A 3584 [3,11,23] (.A 3967 [] (.K [31] 7 thmAC_139 thmAC_140))))))))))))
private def thmAC_142 : Cert := (.K [7] 9 .T (.A 4856 [3] .T))
private def thmAC_143 : Cert := (.K [7] 9 .T (.A 3968 [3] .T))
private def thmAC_144 : Cert := (.A 256 [3,13] (.A 433 [3,5] (.K [7,31] 1 (.A 607 [7] (.K [19] 5 (.A 1213 [3,5] (.K [607] 1 (.A 2428 [3,5,23] (.A 3463 [] (.K [433] 3 (.A 6928 [3,5] .T) (.A 4856 [3] .T)))) (.A 1216 [] (.A 2432 [3,23] (.A 3463 [] (.K [433] 3 .T (.A 4864 [3,5] .T))))))) (.A 868 [5] (.A 1736 [3] .T)))) (.A 512 [3,7] (.A 607 [2,3] (.K [19] 5 (.A 991 [3,5] (.K [31] 5 (.A 1213 [3] (.K [607] 1 (.A 2428 [3,5,7,23] (.A 3583 [] thmAC_142)) (.A 1984 [3,7] (.A 3583 [3,23] thmAC_143)))) (.A 1213 [3] (.K [607] 1 (.A 2428 [3,5,23] .T) (.A 1216 [] (.A 2432 [3,5,23] .T)))))) (.A 991 [3,5] (.K [31] 5 (.A 1063 [3] (.K [7,19] 3 .T (.A 1984 [3,7] .T))) (.A 1024 [3] (.A 1063 [] (.K [7,19] 3 .T (.A 2048 [3,5,11,23] .T))))))))))))
private def thmAC_145 : Cert := (.A 37 [] (.K [19] 1 .U (.A 61 [5] (.K [31] 1 .U (.A 64 [3] (.A 127 [3] (.K [] 7 .U (.A 128 [] (.A 151 [2] (.K [19] 3 .U (.A 223 [2] (.K [7] 5 thmAC_141 thmAC_144))))))))))))
private def thmAC_146 : Cert := (.A 1777 [3,7] (.K [7,127] 1 (.A 3556 [3,11,23] .T) (.A 2048 [3,23] (.A 3583 [3,19] (.K [7] 9 .T (.A 4096 [3,17] .T))))))
private def thmAC_147 : Cert := (.A 1783 [3,7] (.K [223] 3 .T (.A 1792 [] .T)))
private def thmAC_148 : Cert := (.A 37 [] (.K [19] 1 (.A 73 [3,5] (.K [37] 1 .U (.A 76 [] (.A 127 [3] (.K [] 7 (.A 223 [3] (.K [7] 5 .U (.A 256 [3,11] (.A 512 [2,3,5,7] (.A 1024 [2,3,5,11] thmAC_146))))) (.A 152 [3] (.A 223 [] (.K [7] 5 (.A 448 [3,5] (.A 896 [3,7] thmAC_147)) (.A 304 [2,3,5] (.A 608 [3,7,11] .T)))))))))) (.A 40 [] (.A 80 [3,5] (.A 127 [3] (.K [] 7 (.A 151 [2] (.K [19] 3 (.A 223 [] (.K [7] 5 (.A 448 [3,5,7,11] (.A 896 [3,7] .T)) (.A 304 [3,7,11] (.A 608 [3,7] .T)))) (.A 223 [] (.K [7] 5 (.A 448 [3,5,11] .T) (.A 256 [3,11] (.A 512 [3,5,7] .T)))))) (.A 151 [2] (.K [19] 3 (.A 223 [] (.K [7] 5 .T (.A 304 [3,7] .T))) (.A 160 [] (.A 223 [] (.K [7] 5 .T (.A 320 [3,5] .T))))))))))))
private def thmAC_149 : Cert := (.A 487 [5] (.K [61] 3 (.A 976 [3,5,7] (.A 1783 [3,5] (.K [223] 3 (.A 2503 [3,23] (.K [313] 3 .T (.A 3568 [5] .T))) (.A 1952 [3] (.A 2503 [3,23] (.K [313] 3 .T (.A 3904 [3,5] .T))))))) (.A 628 [3,5,7] (.A 1256 [3,5] (.A 1783 [] (.K [223] 3 .T (.A 1951 [] (.K [61] 5 .T (.A 2503 [3,23] (.K [313] 3 .T (.A 2512 [] .T)))))))))))
private def thmAC_150 : Cert := (.A 448 [5] (.A 487 [] (.K [61] 3 (.A 976 [3,7] (.A 1783 [3,5] (.K [223] 3 .T (.A 1952 [3] .T)))) (.A 896 [3,7] (.A 1783 [3,5] (.K [223] 3 .T (.A 1792 [] .T)))))))
private def thmAC_151 : Cert := (.A 487 [2,3] (.K [61] 3 (.A 976 [2,3,5,7] (.A 1777 [3,5] (.K [7,127] 1 .T (.A 1952 [3] .T)))) (.A 628 [3,5,7] (.A 853 [] (.K [7,61] 1 .T (.A 1256 [2,3,5] .T))))))
private def thmAC_152 : Cert := (.A 316 [] (.A 487 [2,3] (.K [61] 3 (.A 976 [2,3,5,7] .T) (.A 632 [3,7] (.A 853 [] (.K [7,61] 1 .T (.A 1264 [2,3,5] .T)))))))
private def thmAC_153 : Cert := (.K [61] 3 (.A 631 [3,7] (.K [79] 3 (.A 1264 [3,5,7,13] .T) (.A 976 [3,7] .T))) (.A 631 [3,7] (.K [79] 3 .T (.A 896 [3] .T))))
private def thmAC_154 : Cert := (.K [61] 3 (.A 631 [2,3,7] (.K [79] 3 .T (.A 976 [2,5,7] .T))) (.A 512 [3,7] .T))
private def thmAC_155 : Cert := (.A 487 [5] (.K [61] 3 (.A 976 [3,5,7] .T) (.A 628 [5,7] .T)))
private def thmAC_156 : Cert := (.A 448 [5] (.A 487 [] (.K [61] 3 (.A 976 [3,7] .T) (.A 896 [3,7] .T))))
private def thmAC_157 : Cert := (.A 487 [2,3] (.K [61] 3 .T (.A 628 [5,7] .T)))
private def thmAC_158 : Cert := (.A 316 [] (.A 487 [2,3] (.K [61] 3 .T (.A 632 [3,7] .T))))
private def thmAC_159 : Cert := (.K [61] 3 .T (.A 556 [3,7] .T))
private def thmAC_160 : Cert := (.A 487 [] (.K [61] 3 .T (.A 560 [3,7] .T)))
private def thmAC_161 : Cert := (.A 487 [2,3,11] (.K [61] 3 .T (.A 512 [3,7] .T)))
private def thmAC_162 : Cert := (.K [157] 1 (.A 628 [3,5,7] .T) (.A 448 [5] .T))
private def thmAC_163 : Cert := (.K [157] 1 (.A 433 [] (.K [7,31] 1 .T (.A 628 [3,5,7] .T))) (.A 316 [] (.A 433 [] (.K [7,31] 1 .T (.A 632 [3,7] .T)))))
private def thmAC_164 : Cert := (.A 433 [3] (.K [7,31] 1 .T (.A 512 [3,7] .T)))
private def thmAC_165 : Cert := (.K [157] 1 .T (.A 448 [5] .T))
private def thmAC_166 : Cert := (.K [157] 1 .T (.A 316 [] .T))
private def thmAC_167 : Cert := (.A 320 [3,13] .T)
private def thmAC_168 : Cert := (.A 256 [3,13] .T)
private def thmAC_169 : Cert := (.A 61 [2,3,5] (.K [31] 1 (.A 79 [3] (.K [5] 4 (.A 127 [3,11] (.K [] 7 (.A 157 [] (.K [79] 1 (.A 223 [] (.K [7] 5 (.A 313 [3,11] (.K [157] 1 thmAC_149 thmAC_150)) (.A 313 [3,11] (.K [157] 1 thmAC_151 thmAC_152)))) (.A 223 [] (.K [7] 5 (.A 448 [3,5,11] (.A 487 [] thmAC_153)) (.A 256 [3,11] (.A 487 [2,3] thmAC_154)))))) (.A 157 [] (.K [79] 1 (.A 223 [] (.K [7] 5 (.A 313 [3] (.K [157] 1 thmAC_155 thmAC_156)) (.A 313 [3] (.K [157] 1 thmAC_157 thmAC_158)))) (.A 160 [] (.A 223 [] (.K [7] 5 (.A 448 [3,5] .T) (.A 320 [3] .T)))))))) (.A 124 [3,11] (.A 127 [] (.K [] 7 (.A 139 [] (.K [5,7] 2 (.A 277 [3,11] (.K [139] 1 (.A 487 [] thmAC_159) (.A 280 [] thmAC_160))) (.A 223 [3] (.K [7] 5 (.A 448 [2,3,5,11] .T) (.A 256 [3,11] thmAC_161))))) (.A 139 [] (.K [5,7] 2 (.A 277 [3] (.K [139] 1 .T (.A 280 [] .T))) (.A 223 [3] (.K [7] 5 (.A 448 [2,3,5,11] .T) (.A 248 [3] .T)))))))))) (.A 64 [3] (.A 79 [3] (.K [5] 4 (.A 127 [3] (.K [] 7 (.A 157 [] (.K [79] 1 (.A 223 [2] (.K [7] 5 (.A 313 [3,11,13] thmAC_162) (.A 313 [3,11,13] thmAC_163))) (.A 223 [2] (.K [7] 5 (.A 448 [3,5,11,13] .T) (.A 256 [3,11,13] thmAC_164))))) (.A 157 [] (.K [79] 1 (.A 223 [2] (.K [7] 5 (.A 313 [3,13] thmAC_165) (.A 313 [3,13] thmAC_166))) (.A 160 [] (.A 223 [2] (.K [7] 5 .T thmAC_167))))))) (.A 127 [3] (.K [] 7 (.A 139 [] (.K [5,7] 2 (.A 277 [3,11,13] (.K [139] 1 .T (.A 280 [] .T))) (.A 223 [2,3] (.K [7] 5 (.A 448 [3,5,11,13] .T) (.A 256 [3,11,13] .T))))) (.A 128 [] (.A 139 [] (.K [5,7] 2 .T (.A 223 [2,3] (.K [7] 5 .T thmAC_168))))))))))))
private def thmAC_170 : Cert := (.A 32 [] (.A 64 [2,3,5] (.A 79 [3] (.K [5] 4 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))
private def thmAC_171 : Cert := (.A 61 [] (.K [31] 1 (.A 73 [3] (.K [37] 1 .T (.A 124 [11] .T))) (.A 73 [3] (.K [37] 1 .T (.A 76 [] .T)))))
private def thmAC_172 : Cert := (.A 61 [] (.K [31] 1 .T (.A 64 [3] .T)))
private def thmAC_173 : Cert := (.A 40 [] .T)
private def thmAC_174 : Cert := (.K [103] 3 .T (.A 976 [7] .T))
private def thmAC_175 : Cert := (.A 512 [3,7] .T)
private def thmAC_176 : Cert := (.A 496 [] .T)
private def thmAC_177 : Cert := (.A 43 [] (.K [11] 2 (.A 61 [3] (.K [31] 1 (.A 103 [3,5] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] (.A 487 [3,7] (.K [61] 3 (.A 823 [3,7] thmAC_174) (.A 512 [3,7] .T)))) (.A 208 [3,5] (.A 416 [3,7] .T)))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 487 [5,7] (.K [61] 3 .T thmAC_175))) (.A 248 [3] (.A 487 [3,5,7] (.K [61] 3 .T thmAC_176)))))))) (.A 88 [3,5] (.A 103 [] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] (.A 512 [3,7] .T)) (.A 208 [3,5] .T))) (.A 127 [3] (.K [] 7 (.A 256 [3,11,13] .T) (.A 176 [3] .T)))))))) (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] .T) (.A 208 [5] .T))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [2,3,5,11] .T) (.A 248 [2,3,5] .T)))))) (.A 64 [3] (.A 103 [3] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] .T) (.A 208 [5] .T))) (.A 127 [3] (.K [] 7 .T (.A 128 [] .T))))))))))
private def thmAC_178 : Cert := (.A 43 [] (.K [11] 2 (.A 88 [3,5] .T) (.A 56 [3] (.A 103 [3] (.K [13] 3 .T (.A 112 [] .T))))))
private def thmAC_179 : Cert := (.A 43 [] (.K [11] 2 (.A 61 [5] (.K [31] 1 (.A 124 [3,5,11] .T) (.A 88 [3,5] .T))) (.A 61 [5] (.K [31] 1 (.A 124 [2,3,11] .T) (.A 64 [3] .T)))))
private def thmAC_180 : Cert := (.A 43 [] (.K [11] 2 .T (.A 48 [] .T)))
private def thmAC_181 : Cert := (.K [] 5 (.A 61 [3] (.K [31] 1 (.A 103 [3,7] (.K [13] 3 .T (.A 124 [11] .T))) (.A 64 [3] (.A 103 [7] (.K [13] 3 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))) (.A 48 [3] .T))
private def thmAC_182 : Cert := (.A 31 [] (.K [] 5 (.A 47 [2] (.K [3] 4 (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 .T (.A 124 [11] .T))) (.A 96 [3] .T))) (.A 61 [3] (.K [31] 1 .T (.A 64 [3] .T))))) (.A 47 [2] (.K [3] 4 .T (.A 56 [3] .T)))))
private def thmAC_183 : Cert := (.A 31 [3] (.K [] 5 (.A 61 [3,5] (.K [31] 1 .T (.A 64 [3] .T))) (.A 48 [3] .T)))
private def thmAC_184 : Cert := (.A 31 [3] (.K [] 5 .T (.A 32 [] .T)))
private def cert : Cert := (.K [] 2 (.A 5 [] (.K [3] 1 (.A 7 [] (.K [] 3 (.A 13 [3] (.K [7] 1 (.A 19 [3] (.K [5] 2 .U (.A 28 [5] (.A 31 [] (.K [] 5 .U thmAC_4))))) (.A 16 [3] (.A 19 [] (.K [5] 2 (.A 31 [3] (.K [] 5 thmAC_145 thmAC_148)) (.A 31 [3] (.K [] 5 thmAC_169 thmAC_170))))))) (.A 12 [3] (.A 19 [3] (.K [5] 2 (.A 31 [] (.K [] 5 (.A 37 [] (.K [19] 1 thmAC_171 thmAC_172)) (.A 37 [] (.K [19] 1 .T thmAC_173)))) (.A 24 [] .T)))))) (.A 7 [] (.K [] 3 (.A 11 [] (.K [3] 2 (.A 13 [] (.K [7] 1 (.A 28 [3,5] (.A 31 [] (.K [] 5 thmAC_177 thmAC_178))) (.A 24 [3] (.A 31 [3] (.K [] 5 thmAC_179 thmAC_180))))) (.A 13 [] (.K [7] 1 (.A 23 [3] (.K [3] 3 (.A 31 [5] thmAC_181) (.A 28 [5] thmAC_182))) (.A 16 [3] (.A 23 [2] (.K [3] 3 thmAC_183 thmAC_184))))))) (.A 8 [] (.A 11 [] (.K [3] 2 (.A 24 [3] .T) (.A 16 [3] .T)))))))) (.A 6 [] (.A 7 [] (.K [] 3 .T (.A 12 [] .T)))))

private theorem cert_ok : check cert [] 1 1 3 = true := by decide +kernel
theorem theoremA : TheoremA := fun Q h => check_sound cert [] 1 1 3 cert_ok Q h (inv0 h)
end OMA.P_Erdos1052_erdos_1052_R49_H2_R1_H1.ThmA
end

namespace OMA.P_Erdos1052_erdos_1052_R49_H2_R1_H1

/- Section 2: Unitary perfect product identity, path/tail bounds, Bernoulli/binomial, Pratt, Fermat -/

private lemma prod_primeFactors_pow_self {m : ℕ} (hm : m ≠ 0) :
    ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Finsupp.prod, Nat.support_factorization]

private lemma coprime_two_of_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : Nat.Coprime 2 q :=
  (Nat.prime_two.coprime_iff_not_dvd).mpr fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm

private lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

private lemma factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

private lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

private lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

private lemma prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := hn
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hs]
    ring
  rw [← hsum, Finset.prod_one_add]
  symm
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hpos.ne'))
    (fun S hS => ppart_mem_udiv hpos.ne' (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

private lemma two_mem_primeFactors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  by_contra h2not
  have h2ndvd : ¬ 2 ∣ n := fun hd => h2not (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hpos.ne'⟩)
  have hne1 : n ≠ 1 := by
    intro h1; rw [h1] at hbal; simp at hbal
  have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun h => h2not (h ▸ hp)
    have hpo : Odd p := hpp.odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact hpo.pow.add_one
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hbal, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hcard_le1 : n.primeFactors.card ≤ 1 := by
    by_contra hge2
    have h4 : 2 ^ 2 ∣ 2 * n := (Nat.pow_dvd_pow 2 (by omega : 2 ≤ n.primeFactors.card)).trans hdvd
    have h2 : 2 ∣ n := by rcases h4 with ⟨k, hk⟩; exact ⟨k, by omega⟩
    exact h2ndvd h2
  have hcard1 : n.primeFactors.card = 1 := by
    have := Finset.card_pos.mpr hpf_ne; omega
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
  have hn_eq : n = p ^ n.factorization p := by
    have hself := prod_primeFactors_pow_self hpos.ne'
    rw [hp_eq, Finset.prod_singleton] at hself
    exact hself.symm
  rw [hp_eq, Finset.prod_singleton] at hbal
  have hpe : p ^ n.factorization p = 1 := by rw [← hn_eq] at hbal ⊢; omega
  exact hne1 (hn_eq.trans hpe)

private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private lemma B_pos {p : ℕ} (hp : 2 ≤ p) : 0 < B p := by
  dsimp only [B]
  have : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_pos (by linarith) (by linarith)

private lemma one_le_B {p : ℕ} (hp : 2 ≤ p) : 1 ≤ B p := by
  dsimp only [B]
  have : (2 : ℚ) ≤ p := by exact_mod_cast hp
  rw [one_le_div (by linarith)]
  linarith

private lemma one_add_le_B {p : ℕ} (hp : 2 ≤ p) : ((p : ℚ) + 1) / (p : ℚ) ≤ B p := by
  dsimp only [B]
  have : (2 : ℚ) ≤ p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma B_anti {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) : B q ≤ B p := by
  dsimp only [B]
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (((c : ℚ) + 1) / (c : ℚ)) * B p ≤ B c := by
  dsimp only [B]
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast hp
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private lemma one_le_prod_rat {α : Type*} (s : Finset α) (f : α → ℚ)
    (hf : ∀ x ∈ s, (1 : ℚ) ≤ f x) : (1 : ℚ) ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma path_bound (g : ℕ → ℕ) (S : Finset ℕ)
    (hge2 : ∀ p ∈ S, 2 ≤ p)
    (hstep : ∀ p ∈ S, g p ∈ S → 2 * g p ≤ p + 1)
    (hinj : ∀ p ∈ S, ∀ p' ∈ S, g p ∈ S → g p = g p' → p = p') :
    ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) ≤ ∏ q ∈ S.filter (fun q => g q ∉ S), B q := by
  classical
  let A := S.filter (fun p => g p ∈ S)
  let I := A.image g
  let W : ℕ → ℚ := fun p => ((p : ℚ) + 1) / (p : ℚ)
  have hI_sub : I ⊆ S := by
    rintro _ h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hp).2
  have hInjOn : Set.InjOn g (A : Set ℕ) := fun p hp q hq eq =>
    hinj p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hp).2 eq
  have hW_pos : ∀ p ∈ S, 0 ≤ W p := fun p hp => by
    dsimp only [W]
    have : (2 : ℚ) ≤ p := by exact_mod_cast hge2 p hp
    positivity
  have hB_pos : ∀ p ∈ S, 0 < B p := fun p hp => B_pos (hge2 p hp)
  have hedges : (∏ q ∈ I, W q) * (∏ p ∈ A, B p) ≤ ∏ q ∈ I, B q := by
    rw [show I = A.image g from rfl, Finset.prod_image hInjOn, Finset.prod_image hInjOn,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun p hp => mul_nonneg (hW_pos _ (Finset.mem_filter.mp hp).2)
      (hB_pos p (Finset.mem_filter.mp hp).1).le) ?_
    intro p hp
    exact B_step (hge2 (g p) (Finset.mem_filter.mp hp).2)
      (hstep p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
  have hends : ∏ p ∈ S \ I, W p ≤ ∏ p ∈ S \ I, B p :=
    Finset.prod_le_prod (fun p hp => hW_pos p (Finset.mem_sdiff.mp hp).1)
      (fun p hp => one_add_le_B (hge2 p (Finset.mem_sdiff.mp hp).1))
  have hE := mul_le_mul hends hedges
    (mul_nonneg (Finset.prod_nonneg fun p hp => hW_pos p (hI_sub hp))
      (Finset.prod_nonneg fun p hp => (hB_pos p (Finset.mem_filter.mp hp).1).le))
    (Finset.prod_nonneg fun p hp => (hB_pos p (Finset.mem_sdiff.mp hp).1).le)
  rw [← mul_assoc, Finset.prod_sdiff hI_sub, Finset.prod_sdiff hI_sub,
    ← Finset.prod_filter_mul_prod_filter_not S (fun p => g p ∈ S) B,
    mul_comm (∏ p ∈ A, B p)] at hE
  exact le_of_mul_le_mul_right hE (Finset.prod_pos fun p hp => hB_pos p (Finset.mem_filter.mp hp).1)

private lemma tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a →
    (∀ p ∈ Q, a ≤ p) →
    (∀ p ∈ Q, ∀ q ∈ Q, p < q → 2 * p + 1 ≤ q) →
    ∏ p ∈ Q, B p ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty]
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    let q : ℕ := Q.min' hne
    have hqQ : q ∈ Q := Finset.min'_mem Q hne
    have hqmin : ∀ p ∈ Q, q ≤ p := fun p hp => Finset.min'_le Q p hp
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1)
      (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl) (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    rw [← Finset.mul_prod_erase Q B hqQ]
    have hq' : (4 : ℚ) ≤ q := by exact_mod_cast (ha.trans haq)
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hstep : B q * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) ≤
        ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
      dsimp only [B]
      push_cast
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left ih' (B_pos (by omega : 2 ≤ q)).le).trans hstep

private lemma tail_bound_4 : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 5 ≤ a →
    (∀ p ∈ Q, a ≤ p) →
    (∀ p ∈ Q, ∀ q ∈ Q, p < q → 4 * (p + 1) ≤ q + 1) →
    ∏ p ∈ Q, B p ≤ (3 * (a : ℚ) + 3) / (3 * (a : ℚ) - 5) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty]
    have ha' : (5 : ℚ) ≤ a := by exact_mod_cast ha
    rw [le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hquad
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    let q : ℕ := Q.min' hne
    have hqQ : q ∈ Q := Finset.min'_mem Q hne
    have hqmin : ∀ p ∈ Q, q ≤ p := fun p hp => Finset.min'_le Q p hp
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (4 * q + 3)
      (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl) (by omega)
      (fun x hx => by
        have hlt := lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm
        have := hquad q hqQ x (Finset.mem_of_mem_erase hx) hlt
        omega)
      (fun x hx y hy => hquad x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    rw [← Finset.mul_prod_erase Q B hqQ]
    have hq' : (5 : ℚ) ≤ q := by exact_mod_cast (ha.trans haq)
    have ha' : (5 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hstep : B q * ((3 * ((4 * q + 3 : ℕ) : ℚ) + 3) / (3 * ((4 * q + 3 : ℕ) : ℚ) - 5)) ≤
        (3 * (a : ℚ) + 3) / (3 * (a : ℚ) - 5) := by
      dsimp only [B]
      push_cast
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left ih' (B_pos (by omega : 2 ≤ q)).le).trans hstep

private lemma tail_bound_z2 (z : ℕ) (hz4 : 4 ≤ z) :
    ∀ (n : ℕ) (J : Finset ℕ) (a : ℕ), J.card = n → 1 ≤ a →
    (∀ j ∈ J, a ≤ j) →
    ∏ j ∈ J, ((z ^ j : ℕ) : ℚ) / (((z ^ j : ℕ) : ℚ) - 2) ≤
      (((z ^ a : ℕ) : ℚ) + 2) / (((z ^ a : ℕ) : ℚ) - 2) := by
  have hz1 : 1 ≤ z := by omega
  intro n
  induction n with
  | zero =>
    intro J a hJ ha _
    rw [Finset.card_eq_zero.mp hJ, Finset.prod_empty]
    have hz : (4 : ℚ) ≤ ((z ^ a : ℕ) : ℚ) := by
      have : 4 ≤ z ^ a := hz4.trans (Nat.le_self_pow (by omega) z)
      exact_mod_cast this
    rw [le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro J a hcard ha hge
    have hne : J.Nonempty := Finset.card_pos.mp (by omega)
    let j : ℕ := J.min' hne
    have hjJ : j ∈ J := Finset.min'_mem J hne
    have haj : a ≤ j := hge j hjJ
    have ih' := ih (J.erase j) (j + 1)
      (by rw [Finset.card_erase_of_mem hjJ, hcard]; rfl) (by omega)
      (fun x hx => by
        have hxJ := Finset.mem_of_mem_erase hx
        have hle := Finset.min'_le J x hxJ
        have hne' := (Finset.ne_of_mem_erase hx).symm
        omega)
    rw [← Finset.mul_prod_erase J (fun i => ((z ^ i : ℕ) : ℚ) / (((z ^ i : ℕ) : ℚ) - 2)) hjJ]
    have hzj_ge : (4 : ℚ) ≤ ((z ^ j : ℕ) : ℚ) := by
      have : 4 ≤ z ^ j := hz4.trans (Nat.le_self_pow (by omega) z)
      exact_mod_cast this
    have hza_ge : (4 : ℚ) ≤ ((z ^ a : ℕ) : ℚ) := by
      have : 4 ≤ z ^ a := hz4.trans (Nat.le_self_pow (by omega) z)
      exact_mod_cast this
    have hza_le : ((z ^ a : ℕ) : ℚ) ≤ ((z ^ j : ℕ) : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right hz1 haj
    have hzq : (4 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz4
    have hstep1 : (((z ^ j : ℕ) : ℚ) / (((z ^ j : ℕ) : ℚ) - 2)) *
        ((((z ^ (j + 1) : ℕ) : ℚ) + 2) / (((z ^ (j + 1) : ℕ) : ℚ) - 2)) ≤
        (((z ^ j : ℕ) : ℚ) + 2) / (((z ^ j : ℕ) : ℚ) - 2) := by
      have hpow : ((z ^ (j + 1) : ℕ) : ℚ) = (z : ℚ) * ((z ^ j : ℕ) : ℚ) := by
        rw [pow_succ, Nat.cast_mul]; ring
      rw [hpow, div_mul_div_comm]
      rw [div_le_div_iff₀ (mul_pos (by linarith) (by nlinarith)) (by linarith)]
      have hcore : ((z ^ j : ℕ) : ℚ) * ((z : ℚ) * ((z ^ j : ℕ) : ℚ) + 2) ≤
          (((z ^ j : ℕ) : ℚ) + 2) * ((z : ℚ) * ((z ^ j : ℕ) : ℚ) - 2) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hcore (show (0 : ℚ) ≤ ((z ^ j : ℕ) : ℚ) - 2 by linarith)
      linarith
    have hstep2 : (((z ^ j : ℕ) : ℚ) + 2) / (((z ^ j : ℕ) : ℚ) - 2) ≤
        (((z ^ a : ℕ) : ℚ) + 2) / (((z ^ a : ℕ) : ℚ) - 2) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hpos : (0 : ℚ) ≤ ((z ^ j : ℕ) : ℚ) / (((z ^ j : ℕ) : ℚ) - 2) :=
      div_nonneg (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left ih' hpos).trans (hstep1.trans hstep2)

private lemma bernoulli_sub {x : ℚ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℚ) * x ≤ (1 - x) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1x : 0 ≤ 1 - x := by linarith
    have hmul := mul_le_mul_of_nonneg_right ih h1x
    have hkx : 0 ≤ (k : ℚ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
    linarith [show (1 - (k : ℚ) * x) * (1 - x) = 1 - ((k : ℚ) + 1) * x + (k : ℚ) * x ^ 2 by ring]

private lemma bernoulli_add {x : ℚ} (_hx0 : 0 ≤ x) :
    ∀ k : ℕ, 1 + (k : ℚ) * x ≤ (1 + x) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + x)
    have hkx : 0 ≤ (k : ℚ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
    linarith [show (1 + (k : ℚ) * x) * (1 + x) = 1 + ((k : ℚ) + 1) * x + (k : ℚ) * x ^ 2 by ring]

private lemma binom2_add {x : ℚ} (hx0 : 0 ≤ x) :
    ∀ k : ℕ, 1 + (k : ℚ) * x + ((k : ℚ) * ((k : ℚ) - 1) / 2) * x ^ 2 ≤ (1 + x) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (1 + x) k, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + x)
    have hnn : 0 ≤ ((k : ℚ) * ((k : ℚ) - 1) / 2) * x ^ 3 := by
      have hk1 : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) := by
        cases k with
        | zero => simp
        | succ m =>
          have : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
          push_cast; nlinarith
      exact mul_nonneg (div_nonneg hk1 (by norm_num)) (pow_nonneg hx0 3)
    have hid : (1 + (k : ℚ) * x + ((k : ℚ) * ((k : ℚ) - 1) / 2) * x ^ 2) * (1 + x) =
        1 + ((k : ℚ) + 1) * x + (((k : ℚ) + 1) * ((k : ℚ) + 1 - 1) / 2) * x ^ 2 +
          ((k : ℚ) * ((k : ℚ) - 1) / 2) * x ^ 3 := by ring
    linarith

private lemma pow_le_of_pow_le_rat {a b : ℚ} {k : ℕ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 1 ≤ k)
    (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have : b ^ k < a ^ k := pow_lt_pow_left₀ hlt hb (by omega)
  linarith

private lemma prod_mixed_pow_le {S Qsub : Finset ℕ} {f : ℕ → ℕ} {c z k : ℕ}
    (hc : 1 ≤ c) (hz : 4 ≤ z)
    (hQsub_ge2 : ∀ q ∈ Qsub, 2 ≤ q)
    (hf_mem : ∀ r ∈ S, f r ∈ Qsub)
    (hf_inj : Set.InjOn f (S : Set ℕ))
    (hge : ∀ r ∈ S, 2 * c * z * f r - 1 ≤ r)
    (hk : ∀ q ∈ Qsub, k * (q + 1) ≤ c * z * q) :
    (∏ r ∈ S, B r) ^ k ≤ ∏ q ∈ Qsub, (((q : ℚ) + 1) / (q : ℚ)) := by
  classical
  rw [← Finset.prod_pow]
  have hterm : ∀ r ∈ S, (B r) ^ k ≤ (((f r : ℚ) + 1) / (f r : ℚ)) := by
    intro r hr
    have hqQ := hf_mem r hr
    have hq2 : 2 ≤ f r := hQsub_ge2 (f r) hqQ
    have hczq_ge : 8 ≤ c * z * f r := by
      have h1 : 4 ≤ c * z := le_trans hz (Nat.le_mul_of_pos_left z (by omega))
      nlinarith
    have h2czq : 2 * c * z * f r = 2 * (c * z * f r) := by ring
    have hB_le : B r ≤ ((c * z * f r : ℕ) : ℚ) / (((c * z * f r : ℕ) : ℚ) - 1) := by
      have h1 : B r ≤ B (2 * c * z * f r - 1) := B_anti (by omega) (hge r hr)
      refine h1.trans_eq ?_
      dsimp only [B]
      have hge1 : 1 ≤ 2 * c * z * f r := by omega
      rw [Nat.cast_sub hge1, Nat.cast_one]
      have hczq_q : (8 : ℚ) ≤ ((c * z * f r : ℕ) : ℚ) := by exact_mod_cast hczq_ge
      have heq2 : ((2 * c * z * f r : ℕ) : ℚ) = 2 * ((c * z * f r : ℕ) : ℚ) := by push_cast; ring
      rw [heq2, div_eq_div_iff (by linarith) (by linarith)]
      ring
    set M : ℚ := ((c * z * f r : ℕ) : ℚ)
    have hM8 : (8 : ℚ) ≤ M := by dsimp only [M]; exact_mod_cast hczq_ge
    have hq2' : (2 : ℚ) ≤ (f r : ℚ) := by exact_mod_cast hq2
    have hB_pos : 0 ≤ B r := (B_pos (by have := hge r hr; omega)).le
    have hpow_le : (B r) ^ k ≤ (M / (M - 1)) ^ k := pow_le_pow_left₀ hB_pos hB_le k
    refine hpow_le.trans ?_
    have hrecip : (M / (M - 1)) ^ k = ((1 - 1 / M) ^ k)⁻¹ := by
      rw [← inv_pow]
      congr 1
      field_simp [show M ≠ 0 by linarith, show M - 1 ≠ 0 by linarith]
    rw [hrecip]
    have hbern := bernoulli_sub (show (0 : ℚ) ≤ 1 / M by positivity)
      (show 1 / M ≤ 1 by rw [div_le_one (by linarith)]; linarith) k
    have hk_q : (k : ℚ) * ((f r : ℚ) + 1) ≤ M := by
      have := hk (f r) hqQ
      dsimp only [M]
      exact_mod_cast this
    have hlow : (f r : ℚ) / ((f r : ℚ) + 1) ≤ 1 - (k : ℚ) * (1 / M) := by
      have h1 : (k : ℚ) * (1 / M) ≤ 1 / ((f r : ℚ) + 1) := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      have h2 : (f r : ℚ) / ((f r : ℚ) + 1) = 1 - 1 / ((f r : ℚ) + 1) := by
        field_simp [show (f r : ℚ) + 1 ≠ 0 by linarith]
        ring
      linarith
    have hpos_low : 0 < (f r : ℚ) / ((f r : ℚ) + 1) := div_pos (by linarith) (by linarith)
    have hinv := inv_anti₀ hpos_low (hlow.trans hbern)
    refine hinv.trans_eq ?_
    rw [inv_div]
  have h1 : ∏ r ∈ S, (B r) ^ k ≤ ∏ r ∈ S, (((f r : ℚ) + 1) / (f r : ℚ)) :=
    Finset.prod_le_prod (fun r hr => pow_nonneg (B_pos (by
      have := hge r hr
      have hq2 := hQsub_ge2 (f r) (hf_mem r hr)
      have h1 : 4 ≤ c * z := le_trans hz (Nat.le_mul_of_pos_left z (by omega))
      have h2 : 8 ≤ c * z * f r := by nlinarith
      have h3 : 2 * c * z * f r = 2 * (c * z * f r) := by ring
      omega)).le k) hterm
  rw [← Finset.prod_image (f := fun q : ℕ => ((q : ℚ) + 1) / (q : ℚ)) hf_inj] at h1
  have hsub : S.image f ⊆ Qsub := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact hf_mem r hr
  refine h1.trans ?_
  rw [← Finset.prod_sdiff hsub]
  have hge1 : 1 ≤ ∏ q ∈ Qsub \ S.image f, (((q : ℚ) + 1) / (q : ℚ)) :=
    one_le_prod_rat _ _ fun q hq => by
      have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hQsub_ge2 q (Finset.mem_sdiff.mp hq).1
      rw [one_le_div (by linarith)]; linarith
  have hnn : 0 ≤ ∏ q ∈ S.image f, (((q : ℚ) + 1) / (q : ℚ)) :=
    Finset.prod_nonneg fun q hq => by
      have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hQsub_ge2 q (hsub hq)
      positivity
  exact le_mul_of_one_le_left hnn hge1

/- Pratt primality verifier (flat topological table, 100% structural) -/

private def powMod (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e == 0 then 1 % m
    else
      let h := powMod a m fuel (e / 2)
      let sq := (h * h) % m
      if e % 2 == 1 then (sq * a) % m else sq

private lemma powMod_eq (a m : ℕ) : ∀ (fuel e : ℕ), e < 2 ^ fuel → powMod a m fuel e = a ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by simp at he; omega
    subst he0; simp [powMod]
  | succ fuel ih =>
    intro e he
    unfold powMod
    split_ifs with he0 hodd
    · have : e = 0 := by simpa using he0
      subst this; simp
    · have hne0 : e ≠ 0 := by simpa using he0
      have hmod : e % 2 = 1 := by simpa using hodd
      have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e / 2) hlt]
      dsimp only
      have hdiv : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [hdiv, pow_add, mul_comm 2 (e / 2), pow_mul, pow_one, Nat.mul_mod, sq]
      rw [Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2))]
      conv_lhs => rw [Nat.mul_mod, Nat.mod_mod]
    · have hne0 : e ≠ 0 := by simpa using he0
      have hmod : e % 2 = 0 := by simp at hodd; omega
      have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e / 2) hlt]
      dsimp only
      have hdiv : e = 2 * (e / 2) := by omega
      conv_rhs => rw [hdiv, mul_comm 2 (e / 2), pow_mul, sq]
      rw [Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2))]

private def checkSmallPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (p - 2)).all (fun i => p % (i + 2) != 0)

private lemma checkSmallPrime_sound {p : ℕ} (h : checkSmallPrime p = true) : p.Prime := by
  unfold checkSmallPrime at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rw [Nat.prime_def_lt]
  refine ⟨h.1, fun d hd_lt hd => ?_⟩
  by_contra hne1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hlt : d - 2 < p - 2 := by omega
  have hchk := h.2 (d - 2) (List.mem_range.mpr hlt)
  have heq : d - 2 + 2 = d := by omega
  rw [heq] at hchk
  have hmod : p % d = 0 := Nat.mod_eq_zero_of_dvd hd
  simp [hmod] at hchk

private def prodFacs : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (e, q) :: rest => q ^ e * prodFacs rest

private def checkPrattTableAux : List ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | ver, (p, g, facs) :: rest =>
    let ok :=
      if g == 0 then checkSmallPrime p
      else
        decide (3 ≤ p ∧ 0 < g ∧ g < p ∧ p < 2 ^ 60) &&
        (powMod g p 60 (p - 1) == 1) &&
        (prodFacs facs == p - 1) &&
        facs.all (fun (e, q) => decide (1 ≤ e) && ver.contains q && (powMod g p 60 ((p - 1) / q) != 1))
    ok && checkPrattTableAux (p :: ver) rest

private lemma pratt_facs_sound {ver : List ℕ} (hver : ∀ q ∈ ver, q.Prime) (p g : ℕ) :
    ∀ facs : List (ℕ × ℕ),
      (∀ x ∈ facs, 1 ≤ x.1 ∧ x.2 ∈ ver ∧ powMod g p 60 ((p - 1) / x.2) ≠ 1) →
      ∀ q : ℕ, q.Prime → q ∣ prodFacs facs → powMod g p 60 ((p - 1) / q) ≠ 1 := by
  intro facs
  induction facs with
  | nil => intro _ q hq hd; exact (hq.not_dvd_one hd).elim
  | cons hd_fac tl ihtl =>
    rcases hd_fac with ⟨e, r⟩
    intro hfacs q hq hd
    dsimp only [prodFacs] at hd
    rcases hq.dvd_mul.mp hd with hq1 | hq2
    · have hq_dvd_r : q ∣ r := hq.dvd_of_dvd_pow hq1
      have hspec := hfacs (e, r) List.mem_cons_self
      have hr_prime : r.Prime := hver r hspec.2.1
      have hq_eq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr_prime).mp hq_dvd_r
      exact hq_eq ▸ hspec.2.2
    · exact ihtl (fun x hx => hfacs x (List.mem_cons_of_mem _ hx)) q hq hq2

private lemma pratt_step_sound {ver : List ℕ} (hver : ∀ q ∈ ver, q.Prime)
    {p g : ℕ} {facs : List (ℕ × ℕ)}
    (hp3 : 3 ≤ p) (_hg0 : 0 < g) (_hgp : g < p) (hp60 : p < 2 ^ 60)
    (hpow1 : powMod g p 60 (p - 1) = 1)
    (hprod : prodFacs facs = p - 1)
    (hfacs : ∀ x ∈ facs, 1 ≤ x.1 ∧ x.2 ∈ ver ∧ powMod g p 60 ((p - 1) / x.2) ≠ 1) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have hgp_mod : g ^ (p - 1) % p = 1 := by
    rw [← powMod_eq g p 60 (p - 1) (by omega)]; exact hpow1
  have hgp_zmod : (g : ZMod p) ^ (p - 1) = 1 := by
    have h1 : ((g ^ (p - 1) : ℕ) : ZMod p) = ((g ^ (p - 1) % p : ℕ) : ZMod p) := by
      rw [ZMod.natCast_mod]
    rw [Nat.cast_pow] at h1
    rw [h1, hgp_mod, Nat.cast_one]
  let u : (ZMod p)ˣ := Units.mkOfMulEqOne (g : ZMod p) ((g : ZMod p) ^ (p - 2)) (by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, hgp_zmod])
  have hu_pow : u ^ (p - 1) = 1 := by
    ext; change (g : ZMod p) ^ (p - 1) = 1; exact hgp_zmod
  have hord_dvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_pos : 0 < orderOf u := orderOf_pos u
  have hord_le : orderOf u ≤ p - 1 := Nat.le_of_dvd (by omega) hord_dvd
  have hfac_sound := pratt_facs_sound hver p g facs hfacs
  have hord_eq : orderOf u = p - 1 := by
    by_contra hne
    have hlt : orderOf u < p - 1 := lt_of_le_of_ne hord_le hne
    have hquot_ge2 : 2 ≤ (p - 1) / orderOf u := by
      rcases hord_dvd with ⟨m, hm⟩
      have hm_eq : (p - 1) / orderOf u = m := by rw [hm, Nat.mul_div_cancel_left m hord_pos]
      rw [hm_eq]
      by_contra hm1
      have hm0 : m = 0 ∨ m = 1 := by omega
      rcases hm0 with rfl | rfl <;> omega
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : (p - 1) / orderOf u ≠ 1)
    have hq_dvd_pm1 : q ∣ p - 1 := hqd.trans (Nat.div_dvd_of_dvd hord_dvd)
    have hord_dvd_quot : orderOf u ∣ (p - 1) / q := by
      rcases hqd with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      have h1 : p - 1 = orderOf u * (q * r) := by rw [← hr, Nat.mul_div_cancel' hord_dvd]
      have h2 : p - 1 = q * (orderOf u * r) := by linarith
      rw [h2, Nat.mul_div_cancel_left _ hq.pos]
    have hu_q : u ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_quot
    have hg_q : (g : ZMod p) ^ ((p - 1) / q) = 1 := by
      have := congr_arg Units.val hu_q; simpa [u] using this
    have hmod1 : g ^ ((p - 1) / q) % p = 1 := by
      have : Fact (1 < p) := ⟨by omega⟩
      have h1 : ((g ^ ((p - 1) / q) % p : ℕ) : ZMod p) = (1 : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_pow, hg_q]
      have h2 := congr_arg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_one] at h2
      exact h2
    have hdiv_lt : (p - 1) / q < 2 ^ 60 := lt_of_le_of_lt (Nat.div_le_self (p - 1) q) (by omega)
    exact hfac_sound q hq (hprod.symm ▸ hq_dvd_pm1) (by rw [powMod_eq g p 60 _ hdiv_lt]; exact hmod1)
  have hcard_dvd : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, hord_eq] at hcard_dvd
  have htot_ge : p - 1 ≤ p.totient := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hcard_dvd
  rw [Nat.prime_def_lt]
  refine ⟨by omega, fun d hd_lt hd => ?_⟩
  by_contra hne1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hnot_cop : ¬ p.Coprime d := by
    intro hc
    have h1 := Nat.dvd_gcd hd dvd_rfl
    rw [hc.gcd_eq_one] at h1
    exact hne1 (Nat.dvd_one.mp h1)
  have hsub : (Finset.range p).filter p.Coprime ⊆ ((Finset.range p).erase 0).erase d := by
    intro x hx
    have hx1 := Finset.mem_filter.mp hx
    have hx0 : x ≠ 0 := by rintro rfl; have hcop0 := hx1.2; rw [Nat.coprime_zero_right] at hcop0; omega
    have hxd : x ≠ d := fun h => hnot_cop (h ▸ hx1.2)
    exact Finset.mem_erase.mpr ⟨hxd, Finset.mem_erase.mpr ⟨hx0, hx1.1⟩⟩
  have hcard_le : p.totient ≤ (((Finset.range p).erase 0).erase d).card := by
    rw [Nat.totient_eq_card_coprime]; exact Finset.card_le_card hsub
  have h0mem : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have hdmem : d ∈ (Finset.range p).erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hd_lt⟩
  rw [Finset.card_erase_of_mem hdmem, Finset.card_erase_of_mem h0mem, Finset.card_range] at hcard_le
  omega

private lemma checkPrattTableAux_sound :
    ∀ (tbl : List (ℕ × ℕ × List (ℕ × ℕ))) (ver : List ℕ),
      (∀ q ∈ ver, q.Prime) → checkPrattTableAux ver tbl = true →
      ∀ entry ∈ tbl, entry.1.Prime := by
  intro tbl
  induction tbl with
  | nil => intro _ _ _ _ h; simp at h
  | cons hd tl ih =>
    rcases hd with ⟨p, g, facs⟩
    intro ver hver hchk entry hentry
    dsimp only [checkPrattTableAux] at hchk
    rw [Bool.and_eq_true] at hchk
    have hp : p.Prime := by
      have hok := hchk.1
      split_ifs at hok with hg0
      · exact checkSmallPrime_sound hok
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
          List.contains_iff_mem, bne_iff_ne, ne_eq] at hok
        obtain ⟨⟨⟨⟨hp3, hgpos, hgp, hp60⟩, hpow1⟩, hprod⟩, hfacs⟩ := hok
        exact pratt_step_sound hver hp3 hgpos hgp hp60 hpow1 hprod
          (fun x hx => by
            have := hfacs x hx
            exact ⟨this.1.1, this.1.2, this.2⟩)
    rcases List.mem_cons.mp hentry with rfl | hmem
    · exact hp
    · exact ih (p :: ver) (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp
        · exact hver q hq') hchk.2 entry hmem

/- Fermat numbers and Euler-Lucas theorem -/

private def fermat (t : ℕ) : ℕ := 2 ^ (2 ^ t) + 1

private lemma pow_add_one_dvd_pow_mul_odd (x : ℕ) : ∀ k : ℕ, x + 1 ∣ x ^ (2 * k + 1) + 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Int.natCast_dvd_natCast] at ih ⊢
    push_cast at ih ⊢
    have hid : (x : ℤ) ^ (2 * (k + 1) + 1) + 1 =
        (x : ℤ) ^ 2 * ((x : ℤ) ^ (2 * k + 1) + 1) - ((x : ℤ) + 1) * ((x : ℤ) - 1) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

private lemma fermat_dvd_pow_add_one {a t m : ℕ} (ha : a = 2 ^ t * m) (hm : m % 2 = 1) :
    fermat t ∣ 2 ^ a + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
  rw [ha, hk, pow_mul]
  exact pow_add_one_dvd_pow_mul_odd (2 ^ (2 ^ t)) k

private lemma fermat_mod_three {t : ℕ} (ht : 1 ≤ t) : fermat t % 3 = 2 := by
  unfold fermat
  have h1 : 2 ^ t = 2 * 2 ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
    ring
  rw [h1, pow_mul, Nat.add_mod, Nat.pow_mod]
  norm_num

private lemma fermat_odd (t : ℕ) : fermat t % 2 = 1 := by
  unfold fermat
  have h2 : 2 ∣ 2 ^ (2 ^ t) := dvd_pow_self 2 (pow_ne_zero t (by decide))
  omega

private lemma exists_prime_dvd_mod3_eq2 {M : ℕ} (hM2 : M % 2 = 1) (hM3 : M % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q % 3 = 2 := by
  by_contra hall
  push Not at hall
  have hM0 : M ≠ 0 := by omega
  have hmod1 : ∀ q ∈ M.primeFactors, q % 3 = 1 := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hq_ne2 : q % 3 ≠ 2 := hall q hqp hqd
    have hq_ne0 : q % 3 ≠ 0 := by
      intro h0
      have h3d : 3 ∣ M := (Nat.dvd_of_mod_eq_zero h0).trans hqd
      omega
    omega
  have hprod_mod : (∏ q ∈ M.primeFactors, q ^ M.factorization q) % 3 = 1 := by
    have : ∀ (S : Finset ℕ), (∀ q ∈ S, q % 3 = 1) →
        (∏ q ∈ S, q ^ M.factorization q) % 3 = 1 := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Nat.mul_mod, Nat.pow_mod, hs a (Finset.mem_insert_self a s),
          ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))]
        norm_num
    exact this M.primeFactors hmod1
  rw [prod_primeFactors_pow_self hM0] at hprod_mod
  omega

private lemma euler_lucas_weak {t p : ℕ} (_ht : 1 ≤ t) (hp : p.Prime) (hd : p ∣ fermat t) :
    2 ^ (t + 1) ∣ p - 1 := by
  have hp2 : p ≠ 2 := by
    intro h2; subst h2
    have := fermat_odd t; omega
  have : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime 2 p := coprime_two_of_prime hp hp2
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime 2 hcop
  have hu_val : (u : ZMod p) = (2 : ZMod p) := ZMod.coe_unitOfCoprime 2 hcop
  have h2pow_neg1 : (2 : ZMod p) ^ (2 ^ t) = -1 := by
    have hz : ((2 ^ (2 ^ t) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hu_t : u ^ (2 ^ t) ≠ 1 := by
    intro heq
    have h1 : (2 : ZMod p) ^ (2 ^ t) = 1 := by
      have := congr_arg Units.val heq
      simpa [hu_val] using this
    rw [h2pow_neg1] at h1
    have h20 : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by linear_combination -h1
      simpa [one_add_one_eq_two] using this
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have := Nat.le_of_dvd (by decide) h2dvd
    have := hp.two_le
    omega
  have hu_t1 : u ^ (2 ^ (t + 1)) = 1 := by
    ext
    push_cast
    rw [hu_val, pow_succ, pow_mul, h2pow_neg1]
    ring
  have hord_dvd : orderOf u ∣ 2 ^ (t + 1) := orderOf_dvd_of_pow_eq_one hu_t1
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hk_eq' : k = t + 1 := by
    by_contra hne
    have hle : k ≤ t := by omega
    have hdvd_t : orderOf u ∣ 2 ^ t := hk_eq ▸ Nat.pow_dvd_pow 2 hle
    exact hu_t (orderOf_dvd_iff_pow_eq_one.mp hdvd_t)
  have hcard : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp, hk_eq, hk_eq'] at hcard
  exact hcard

private lemma euler_lucas {t p : ℕ} (ht : 2 ≤ t) (hp : p.Prime) (hd : p ∣ fermat t) :
    2 ^ (t + 2) ∣ p - 1 := by
  have hp2 : p ≠ 2 := by
    intro h2; subst h2
    have := fermat_odd t; omega
  have hweak : 2 ^ (t + 1) ∣ p - 1 := euler_lucas_weak (by omega) hp hd
  have h8 : 8 ∣ p - 1 := (Nat.pow_dvd_pow 2 (by omega : 3 ≤ t + 1)).trans hweak
  have hp8 : p % 8 = 1 := by
    have := hp.two_le; omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hp8)
  have hy_ne0 : y ≠ 0 := by
    intro h0; rw [h0] at hy
    have h20 : (2 : ZMod p) = 0 := by simpa using hy
    have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have := Nat.le_of_dvd (by decide) h2d
    have := hp.two_le; omega
  let v : (ZMod p)ˣ := Units.mk0 y hy_ne0
  have hv_sq : (v : ZMod p) ^ 2 = (2 : ZMod p) := by
    change y ^ 2 = 2
    rw [sq, ← hy]
  have h2pow_neg1 : (2 : ZMod p) ^ (2 ^ t) = -1 := by
    have hz : ((2 ^ (2 ^ t) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hv_t1_val : (v : ZMod p) ^ (2 ^ (t + 1)) = -1 := by
    rw [pow_succ', pow_mul, hv_sq, h2pow_neg1]
  have hv_t1 : v ^ (2 ^ (t + 1)) ≠ 1 := by
    intro heq
    have h1 : (v : ZMod p) ^ (2 ^ (t + 1)) = 1 := by
      have := congr_arg Units.val heq
      simpa using this
    rw [hv_t1_val] at h1
    have h20 : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by linear_combination -h1
      simpa [one_add_one_eq_two] using this
    have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have := Nat.le_of_dvd (by decide) h2d
    have := hp.two_le; omega
  have hv_t2 : v ^ (2 ^ (t + 2)) = 1 := by
    ext
    push_cast
    rw [show t + 2 = (t + 1) + 1 by omega, pow_succ, pow_mul, hv_t1_val]
    ring
  have hord_dvd : orderOf v ∣ 2 ^ (t + 2) := orderOf_dvd_of_pow_eq_one hv_t2
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hk_eq' : k = t + 2 := by
    by_contra hne
    have hle : k ≤ t + 1 := by omega
    exact hv_t1 (orderOf_dvd_iff_pow_eq_one.mp (hk_eq ▸ Nat.pow_dvd_pow 2 hle))
  have hcard : orderOf v ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp, hk_eq, hk_eq'] at hcard
  exact hcard

/- Fast squaring & Fermat range verifiers -/

private def sqPow : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | k + 1, x, p => sqPow k ((x * x) % p) p

private lemma sqPow_eq (p : ℕ) : ∀ (k x : ℕ), sqPow k (x % p) p = x ^ (2 ^ k) % p := by
  intro k
  induction k with
  | zero => intro x; simp [sqPow]
  | succ k ih =>
    intro x
    dsimp only [sqPow]
    have h1 : (x % p * (x % p)) % p = (x * x) % p := by rw [← Nat.mul_mod]
    rw [h1, ih (x * x)]
    congr 1
    rw [pow_succ', pow_mul, sq]

private lemma fermat_dvd_iff_sqPow {t p : ℕ} (ht : 6 ≤ t) (hp : 2 ≤ p) :
    p ∣ fermat t ↔ sqPow (t - 6) (18446744073709551616 % p) p = p - 1 := by
  have h64 : 18446744073709551616 = 2 ^ (2 ^ 6) := by decide
  rw [h64, sqPow_eq, ← pow_mul, ← pow_add, show 6 + (t - 6) = t by omega]
  unfold fermat
  constructor
  · intro hd
    have h0 : (2 ^ (2 ^ t) + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hd
    have hadd : (2 ^ (2 ^ t) + 1) % p = (2 ^ (2 ^ t) % p + 1 % p) % p := Nat.add_mod _ _ p
    have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    have hlt := Nat.mod_lt (2 ^ (2 ^ t)) (by omega : 0 < p)
    rw [h1] at hadd
    have hle : 2 ^ (2 ^ t) % p + 1 ≤ p := by omega
    rcases lt_or_eq_of_le hle with hlt' | heq
    · rw [Nat.mod_eq_of_lt hlt'] at hadd; omega
    · omega
  · intro hmod
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hmod]
    have hlt : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hlt, show p - 1 + 1 = p by omega, Nat.mod_self]

private def sq8 (x p : ℕ) : ℕ :=
  let x := (x * x) % p
  let x := (x * x) % p
  let x := (x * x) % p
  let x := (x * x) % p
  let x := (x * x) % p
  let x := (x * x) % p
  let x := (x * x) % p
  (x * x) % p

private lemma sq8_eq (x p : ℕ) : sq8 x p = sqPow 8 x p := rfl

private def checkBin14 : ℕ → ℕ → Bool
  | 0, p => p % 5 == 0 || p % 7 == 0 || sq8 (18446744073709551616 % p) p != p - 1
  | d + 1, p => checkBin14 d p && checkBin14 d (p + 196608 * 2 ^ d)

private lemma checkBin14_sound :
    ∀ (d lo : ℕ), checkBin14 d lo = true →
      ∀ j < 2 ^ d,
        let p := lo + j * 196608
        p % 5 = 0 ∨ p % 7 = 0 ∨ sqPow 8 (18446744073709551616 % p) p ≠ p - 1 := by
  intro d
  induction d with
  | zero =>
    intro lo h j hj
    have hj0 : j = 0 := by omega
    subst hj0
    dsimp only [checkBin14] at h
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, sq8_eq, or_assoc] at h
    simpa [Nat.zero_mul, Nat.add_zero] using h
  | succ d ih =>
    intro lo h j hj
    dsimp only [checkBin14] at h
    rw [Bool.and_eq_true] at h
    by_cases hlt : j < 2 ^ d
    · exact ih lo h.1 j hlt
    · have hj' : j - 2 ^ d < 2 ^ d := by rw [pow_succ] at hj; omega
      have hres := ih (lo + 196608 * 2 ^ d) h.2 (j - 2 ^ d) hj'
      have heq : lo + 196608 * 2 ^ d + (j - 2 ^ d) * 196608 = lo + j * 196608 := by
        have hle : 2 ^ d ≤ j := by omega
        calc lo + 196608 * 2 ^ d + (j - 2 ^ d) * 196608
            = lo + (2 ^ d + (j - 2 ^ d)) * 196608 := by ring
          _ = lo + j * 196608 := by rw [Nat.add_sub_of_le hle]
      simpa only [heq] using hres

private def checkArith (k step ex : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, p =>
    (p == ex || p % 5 == 0 || p % 7 == 0 || sqPow k (18446744073709551616 % p) p != p - 1) &&
    checkArith k step ex n (p + step)

private lemma checkArith_sound (k step ex : ℕ) :
    ∀ (n lo : ℕ), checkArith k step ex n lo = true →
      ∀ j < n,
        let p := lo + j * step
        p = ex ∨ p % 5 = 0 ∨ p % 7 = 0 ∨ sqPow k (18446744073709551616 % p) p ≠ p - 1 := by
  intro n
  induction n with
  | zero => intro _ _ j hj; omega
  | succ n ih =>
    intro lo h j hj
    dsimp only [checkArith] at h
    rw [Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, or_assoc] at h
      simpa [Nat.zero_mul, Nat.add_zero] using h.1
    | succ j' =>
      have hres := ih (lo + step) h.2 j' (by omega)
      have heq : lo + step + j' * step = lo + (j' + 1) * step := by ring
      simpa only [heq] using hres

/- Section 3: Unitary perfect data, closed core Q & z-dependent R, Theorem 5.6, and rho(R) bounds -/

private structure H1Data (n z : ℕ) where
  P : Finset ℕ
  a : ℕ
  e : ℕ
  t : ℕ
  m : ℕ
  hz_prime : z.Prime
  hz2 : z ≠ 2
  hz_ge : 1269 ≤ z
  ha_eq : a = padicValNat 2 n
  ha_pos : 0 < a
  ht_eq : t = padicValNat 2 a
  ha_tm : a = 2 ^ t * m
  hm_odd : m % 2 = 1
  he_ge2 : 2 ≤ e
  prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ z
  bal : (2 ^ a + 1) * (z ^ e + 1) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p
  dvd_rhs_mem : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ (2 ^ a + 1) * (z ^ e + 1) * ∏ p ∈ P, (p + 1) → q ∈ P
  not_sq_rhs : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q ^ 2 ∣ (2 ^ a + 1) * (z ^ e + 1) * ∏ p ∈ P, (p + 1)
  closed : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ p + 1 → q ∈ P
  sqfree : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q ^ 2 ∣ p + 1
  uniq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂
  mod3 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ % 3 = 2 → p₂ % 3 = 2 → p₁ = p₂
  prod_eq : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) =
    2 * (((2 ^ a : ℕ) : ℚ) / ((2 ^ a + 1 : ℕ) : ℚ)) * (((z ^ e : ℕ) : ℚ) / ((z ^ e + 1 : ℕ) : ℚ))
  v2_sum : (z ^ e + 1).factorization 2 + ∑ p ∈ P, (p + 1).factorization 2 = a + 1
  v2_ze1 : 1 ≤ (z ^ e + 1).factorization 2
  vz_sum : (2 ^ a + 1).factorization z + ∑ p ∈ P, (p + 1).factorization z = e

private noncomputable def extract_H1Data {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hz_ge : 1269 ≤ z) :
    H1Data n z := by
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have h2mem : 2 ∈ n.primeFactors := two_mem_primeFactors hn
  have hz_all : z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n := (hrep z).mpr rfl
  have hz_prime : z.Prime := hz_all.1
  have hz2 : z ≠ 2 := hz_all.2.1
  have hz_dvd : z ∣ n := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hz_all.2.2
  have hzmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz_prime, hz_dvd, hpos.ne'⟩
  have hzmem_e2 : z ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hz2, hzmem⟩
  let a := n.factorization 2
  let e := n.factorization z
  let P := (n.primeFactors.erase 2).erase z
  have ha_eq : a = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha_pos : 0 < a := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp
    (Nat.dvd_of_mem_primeFactors h2mem)
  let t := padicValNat 2 a
  have ht_fac : t = a.factorization 2 := (Nat.factorization_def a Nat.prime_two).symm
  have ha_dvd_2t : 2 ^ t ∣ a := by
    rw [ht_fac]
    exact Nat.ordProj_dvd a 2
  let m := a / 2 ^ t
  have hm_eq : a = 2 ^ t * m := (Nat.mul_div_cancel' ha_dvd_2t).symm
  have hm_odd : m % 2 = 1 := by
    by_contra hne
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h2m with ⟨k, hk⟩
    have h2t1 : 2 ^ (t + 1) ∣ a := ⟨k, by rw [hm_eq, hk, pow_succ]; ring⟩
    have hle : t + 1 ≤ a.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization ha_pos.ne').mp h2t1
    omega
  have he_ge2 : 2 ≤ e := (hz_prime.pow_dvd_iff_le_factorization hpos.ne').mp hz_all.2.2
  have hP_prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ z := by
    intro p hp
    have hp1 := Finset.mem_erase.mp hp
    have hp2 := Finset.mem_erase.mp hp1.2
    exact ⟨Nat.prime_of_mem_primeFactors hp2.2, hp2.1, hp1.1⟩
  have hP_fac1 : ∀ p ∈ P, n.factorization p = 1 := by
    intro p hp
    obtain ⟨hpp, hp2, hpz⟩ := hP_prime p hp
    have hpm : p ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
    have hge1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hpos.ne').mp
      (Nat.dvd_of_mem_primeFactors hpm)
    have hlt2 : ¬ 2 ≤ n.factorization p := fun h2 =>
      hpz ((hrep p).mp ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hpos.ne').mpr h2⟩)
    omega
  have hn_prod : n = 2 ^ a * z ^ e * ∏ p ∈ P, p := by
    have hself := (prod_primeFactors_pow_self hpos.ne').symm
    rw [← Finset.insert_erase h2mem, Finset.prod_insert (Finset.notMem_erase 2 _),
      ← Finset.insert_erase hzmem_e2, Finset.prod_insert (Finset.notMem_erase z _),
      ← mul_assoc] at hself
    have hPeq : ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ P, p :=
      Finset.prod_congr rfl fun p hp => by rw [hP_fac1 p hp, pow_one]
    rw [hPeq] at hself
    exact hself
  have hbal' : (2 ^ a + 1) * (z ^ e + 1) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p := by
    have hb := hbal
    rw [← Finset.insert_erase h2mem, Finset.prod_insert (Finset.notMem_erase 2 _),
      ← Finset.insert_erase hzmem_e2, Finset.prod_insert (Finset.notMem_erase z _),
      ← mul_assoc] at hb
    have hPeq : ∏ p ∈ P, (1 + p ^ n.factorization p) = ∏ p ∈ P, (p + 1) :=
      Finset.prod_congr rfl fun p hp => by rw [hP_fac1 p hp, pow_one, add_comm]
    rw [hPeq, add_comm 1 (2 ^ a), add_comm 1 (z ^ e)] at hb
    rw [hb, hn_prod]; ring
  have hdvd_rhs_mem : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z →
      q ∣ (2 ^ a + 1) * (z ^ e + 1) * ∏ p ∈ P, (p + 1) → q ∈ P := by
    intro q hq hq2 hqz hd
    rw [hbal'] at hd
    have h2n : q ∣ 2 * n := by rw [hn_prod]; convert hd using 1; ring
    have hqn : q ∣ n := by
      rcases hq.dvd_mul.mp h2n with hq_2 | hq_n
      · exact (hq2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hq_2) hq.two_le)).elim
      · exact hq_n
    exact Finset.mem_erase.mpr ⟨hqz, Finset.mem_erase.mpr ⟨hq2,
      Nat.mem_primeFactors.mpr ⟨hq, hqn, hpos.ne'⟩⟩⟩
  have hnot_sq_rhs : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z →
      ¬ q ^ 2 ∣ (2 ^ a + 1) * (z ^ e + 1) * ∏ p ∈ P, (p + 1) := by
    intro q hq hq2 hqz hq2d
    rw [hbal'] at hq2d
    have h2n : q ^ 2 ∣ 2 * n := by rw [hn_prod]; convert hq2d using 1; ring
    have hcop : Nat.Coprime (q ^ 2) 2 := (hq.coprime_iff_not_dvd.mpr fun h =>
      hq2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hq.two_le)).pow_left 2
    exact hqz ((hrep q).mp ⟨hq, hq2, hcop.dvd_of_dvd_mul_left h2n⟩)
  have hclosed : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ p + 1 → q ∈ P := by
    intro p hp q hq hq2 hqz hd
    exact hdvd_rhs_mem q hq hq2 hqz (hd.trans ((Finset.dvd_prod_of_mem (fun x => x + 1) hp).trans (dvd_mul_left _ _)))
  have hsqfree : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q ^ 2 ∣ p + 1 := by
    intro p hp q hq hq2 hqz hd
    exact hnot_sq_rhs q hq hq2 hqz (hd.trans ((Finset.dvd_prod_of_mem (fun x => x + 1) hp).trans (dvd_mul_left _ _)))
  have huniq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂ := by
    intro q hq hq2 hqz p₁ hp₁ p₂ hp₂ hd1 hd2
    by_contra hne
    refine hnot_sq_rhs q hq hq2 hqz ?_
    have hp₂' : p₂ ∈ P.erase p₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hp₂⟩
    have hprod_eq : ∏ p ∈ P, (p + 1) = (p₁ + 1) * ((p₂ + 1) * ∏ p ∈ (P.erase p₁).erase p₂, (p + 1)) := by
      rw [← Finset.mul_prod_erase P (fun x => x + 1) hp₁,
        ← Finset.mul_prod_erase (P.erase p₁) (fun x => x + 1) hp₂']
    have hq2d : q ^ 2 ∣ (p₁ + 1) * (p₂ + 1) := by rw [sq]; exact mul_dvd_mul hd1 hd2
    have hprod_dvd : (p₁ + 1) * (p₂ + 1) ∣ ∏ p ∈ P, (p + 1) := by
      rw [hprod_eq, ← mul_assoc]; exact dvd_mul_right _ _
    exact (hq2d.trans hprod_dvd).trans (dvd_mul_left _ _)
  have hmod3 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ % 3 = 2 → p₂ % 3 = 2 → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ h1 h2
    exact huniq 3 (by norm_num) (by decide) (by omega) p₁ hp₁ p₂ hp₂ (by omega) (by omega)
  have hP_ne0 : ∏ p ∈ P, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hP_prime p hp).1.ne_zero
  have hP1_ne0 : ∏ p ∈ P, (p + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.add_one_ne_zero p
  have hv2_sum : (z ^ e + 1).factorization 2 + ∑ p ∈ P, (p + 1).factorization 2 = a + 1 := by
    have hfac := congr_arg (fun x => x.factorization 2) hbal'
    rw [Nat.factorization_mul (mul_ne_zero (Nat.add_one_ne_zero _) (Nat.add_one_ne_zero _)) hP1_ne0,
      Nat.factorization_mul (Nat.add_one_ne_zero _) (Nat.add_one_ne_zero _),
      Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hz_prime.ne_zero)) hP_ne0,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ hz_prime.ne_zero),
      Nat.factorization_prod (fun p _ => Nat.add_one_ne_zero p),
      Nat.factorization_prod (fun p hp => (hP_prime p hp).1.ne_zero)] at hfac
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply] at hfac
    have h2a1 : (2 ^ a + 1).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have h2d : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      intro h; omega
    have hr1 : (2 ^ (a + 1)).factorization 2 = a + 1 := by
      rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    have hr2 : (z ^ e).factorization 2 = 0 := by
      rw [hz_prime.factorization_pow, Finsupp.single_eq_of_ne hz2.symm]
    have hr3 : ∑ p ∈ P, p.factorization 2 = 0 := Finset.sum_eq_zero fun p hp => by
      rw [(hP_prime p hp).1.factorization, Finsupp.single_eq_of_ne (hP_prime p hp).2.1.symm]
    omega
  have hv2_ze1 : 1 ≤ (z ^ e + 1).factorization 2 := by
    have h2d : 2 ∣ z ^ e + 1 := by
      have ho : Odd z := hz_prime.odd_of_ne_two hz2
      exact even_iff_two_dvd.mp ho.pow.add_one
    exact (Nat.prime_two.dvd_iff_one_le_factorization (Nat.add_one_ne_zero _)).mp h2d
  have hvz_sum : (2 ^ a + 1).factorization z + ∑ p ∈ P, (p + 1).factorization z = e := by
    have hfac := congr_arg (fun x => x.factorization z) hbal'
    rw [Nat.factorization_mul (mul_ne_zero (Nat.add_one_ne_zero _) (Nat.add_one_ne_zero _)) hP1_ne0,
      Nat.factorization_mul (Nat.add_one_ne_zero _) (Nat.add_one_ne_zero _),
      Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hz_prime.ne_zero)) hP_ne0,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ hz_prime.ne_zero),
      Nat.factorization_prod (fun p _ => Nat.add_one_ne_zero p),
      Nat.factorization_prod (fun p hp => (hP_prime p hp).1.ne_zero)] at hfac
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply] at hfac
    have hze1 : (z ^ e + 1).factorization z = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hz_dvd_ze : z ∣ z ^ e := dvd_pow_self z (by omega)
      have h1 : z ∣ 1 := (Nat.dvd_add_right hz_dvd_ze).mp hd
      exact hz_prime.not_dvd_one h1
    have hr1 : (2 ^ (a + 1)).factorization z = 0 := by
      rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hz2]
    have hr2 : (z ^ e).factorization z = e := by
      rw [hz_prime.factorization_pow, Finsupp.single_eq_same]
    have hr3 : ∑ p ∈ P, p.factorization z = 0 := Finset.sum_eq_zero fun p hp => by
      rw [(hP_prime p hp).1.factorization, Finsupp.single_eq_of_ne (hP_prime p hp).2.2.symm]
    omega
  have hprod_pos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hP_prime p hp).1.pos
  have hprod_eq_rat : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) =
      2 * (((2 ^ a : ℕ) : ℚ) / ((2 ^ a + 1 : ℕ) : ℚ)) * (((z ^ e : ℕ) : ℚ) / ((z ^ e + 1 : ℕ) : ℚ)) := by
    have hbal_q : ((2 ^ a + 1 : ℕ) : ℚ) * ((z ^ e + 1 : ℕ) : ℚ) * (∏ p ∈ P, ((p : ℚ) + 1)) =
        2 * ((2 ^ a : ℕ) : ℚ) * ((z ^ e : ℕ) : ℚ) * (∏ p ∈ P, (p : ℚ)) := by
      have hcast : (((2 ^ a + 1) * (z ^ e + 1) * ∏ p ∈ P, (p + 1) : ℕ) : ℚ) =
          (((2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p : ℕ) : ℚ)) := by exact_mod_cast hbal'
      push_cast at hcast ⊢
      rw [pow_succ] at hcast
      linarith
    rw [Finset.prod_div_distrib]
    have h1 : (0 : ℚ) < ((2 ^ a + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.add_one_pos _)
    have h2 : (0 : ℚ) < ((z ^ e + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.add_one_pos _)
    field_simp [hprod_pos.ne', h1.ne', h2.ne']
    linarith
  exact ⟨P, a, e, t, m, hz_prime, hz2, hz_ge, ha_eq, ha_pos, rfl, hm_eq, hm_odd, he_ge2,
    hP_prime, hbal', hdvd_rhs_mem, hnot_sq_rhs, hclosed, hsqfree, huniq, hmod3,
    hprod_eq_rat, hv2_sum, hv2_ze1, hvz_sum⟩

/- Section 3B: Partition P = Q ∪ R, Theorem 5.6, and weight bounds on rho(R) -/

private def rStep (P : Finset ℕ) (z : ℕ) (S : Finset ℕ) : Finset ℕ :=
  P.filter (fun p => z ∣ p + 1 ∨ ∃ r ∈ S, r ∣ p + 1)

private lemma rStep_sub (P : Finset ℕ) (z : ℕ) (S : Finset ℕ) : rStep P z S ⊆ P :=
  Finset.filter_subset _ P

private lemma rStep_mono (P : Finset ℕ) (z : ℕ) {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) :
    rStep P z S₁ ⊆ rStep P z S₂ := by
  classical
  intro p hp
  simp only [rStep, Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, ?_⟩
  rcases hp.2 with hz | ⟨r, hr, hrd⟩
  · exact Or.inl hz
  · exact Or.inr ⟨r, h hr, hrd⟩

private lemma rStep_iter_mono (P : Finset ℕ) (z : ℕ) :
    ∀ k : ℕ, (rStep P z)^[k] ∅ ⊆ (rStep P z)^[k + 1] ∅ := by
  intro k
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact rStep_mono P z ih

private lemma rStep_fixpoint (P : Finset ℕ) (z : ℕ) :
    rStep P z ((rStep P z)^[P.card] ∅) = (rStep P z)^[P.card] ∅ := by
  have hsub : ∀ k : ℕ, (rStep P z)^[k] ∅ ⊆ P := by
    intro k
    cases k with
    | zero => exact Finset.empty_subset P
    | succ k => rw [Function.iterate_succ_apply']; exact rStep_sub P z _
  have hfix : ∃ k ≤ P.card, (rStep P z)^[k + 1] ∅ = (rStep P z)^[k] ∅ := by
    by_contra hno
    push Not at hno
    have hcard : ∀ k ≤ P.card + 1, k ≤ ((rStep P z)^[k] ∅).card := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hlt : ((rStep P z)^[k] ∅).card < ((rStep P z)^[k + 1] ∅).card :=
          Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨rStep_iter_mono P z k, (hno k (by omega)).symm⟩)
        have := ih (by omega)
        omega
    have h1 := hcard (P.card + 1) le_rfl
    have h2 : ((rStep P z)^[P.card + 1] ∅).card ≤ P.card := Finset.card_le_card (hsub (P.card + 1))
    omega
  obtain ⟨k, hk_le, hk_eq⟩ := hfix
  have hconst : ∀ j : ℕ, (rStep P z)^[k + j] ∅ = (rStep P z)^[k] ∅ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show k + (j + 1) = (k + j) + 1 by omega, Function.iterate_succ_apply' (rStep P z), ih,
        ← Function.iterate_succ_apply' (rStep P z), hk_eq]
  have heq : (rStep P z)^[P.card] ∅ = (rStep P z)^[k] ∅ := by
    rw [show P.card = k + (P.card - k) by omega, hconst]
  rw [heq, ← Function.iterate_succ_apply' (rStep P z), hk_eq]

private noncomputable def RSet {n z : ℕ} (hD : H1Data n z) : Finset ℕ :=
  (rStep hD.P z)^[hD.P.card] ∅

private noncomputable def QSet {n z : ℕ} (hD : H1Data n z) : Finset ℕ :=
  hD.P \ RSet hD

private lemma RSet_sub {n z : ℕ} (hD : H1Data n z) : RSet hD ⊆ hD.P := by
  unfold RSet
  cases h : hD.P.card with
  | zero => exact Finset.empty_subset _
  | succ k => rw [Function.iterate_succ_apply']; exact rStep_sub hD.P z _

private lemma RSet_fix {n z : ℕ} (hD : H1Data n z) : rStep hD.P z (RSet hD) = RSet hD :=
  rStep_fixpoint hD.P z

private lemma RSet_ge {n z : ℕ} (hD : H1Data n z) : ∀ p ∈ RSet hD, 2 * z - 1 ≤ p := by
  have hiter : ∀ k : ℕ, ∀ p ∈ (rStep hD.P z)^[k] ∅, 2 * z - 1 ≤ p := by
    intro k
    induction k with
    | zero => intro p hp; simp at hp
    | succ k ih =>
      intro p hp
      rw [Function.iterate_succ_apply'] at hp
      classical
      simp only [rStep, Finset.mem_filter] at hp
      obtain ⟨hpP, hcase⟩ := hp
      obtain ⟨hpp, hp2, _⟩ := hD.prime p hpP
      have h2d : 2 ∣ p + 1 := by
        rcases hpp.eq_two_or_odd with h2 | hodd
        · exact (hp2 h2).elim
        · omega
      rcases hcase with hzd | ⟨r, hr, hrd⟩
      · have hcop : Nat.Coprime 2 z := coprime_two_of_prime hD.hz_prime hD.hz2
        have hle := Nat.le_of_dvd (Nat.add_one_pos p) (hcop.mul_dvd_of_dvd_of_dvd h2d hzd)
        omega
      · have hr_ge : 2 * z - 1 ≤ r := ih r hr
        have hrP : r ∈ hD.P := by
          have hsub : (rStep hD.P z)^[k] ∅ ⊆ hD.P := by
            cases k with
            | zero => exact Finset.empty_subset _
            | succ j => rw [Function.iterate_succ_apply']; exact rStep_sub hD.P z _
          exact hsub hr
        obtain ⟨hrp, hr2, _⟩ := hD.prime r hrP
        have hcop : Nat.Coprime 2 r := coprime_two_of_prime hrp hr2
        have hle := Nat.le_of_dvd (Nat.add_one_pos p) (hcop.mul_dvd_of_dvd_of_dvd h2d hrd)
        omega
  exact hiter hD.P.card

private lemma QSet_closed_elem {n z : ℕ} (hD : H1Data n z) :
    ∀ p ∈ QSet hD, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → q ∈ QSet hD := by
  intro p hp q hq hq2 hd
  have hpP : p ∈ hD.P := (Finset.mem_sdiff.mp hp).1
  have hpNotR : p ∉ RSet hD := (Finset.mem_sdiff.mp hp).2
  have hqz : q ≠ z := by
    intro heq
    apply hpNotR
    rw [← RSet_fix hD]
    classical
    simp only [rStep, Finset.mem_filter]
    exact ⟨hpP, Or.inl (heq ▸ hd)⟩
  have hqP : q ∈ hD.P := hD.closed p hpP q hq hq2 hqz hd
  refine Finset.mem_sdiff.mpr ⟨hqP, fun hqR => hpNotR ?_⟩
  rw [← RSet_fix hD]
  classical
  simp only [rStep, Finset.mem_filter]
  exact ⟨hpP, Or.inr ⟨q, hqR, hd⟩⟩

private lemma QSet_dvd_two_pow {n z : ℕ} (hD : H1Data n z) :
    (∏ p ∈ QSet hD, (p + 1)) ∣ 2 ^ (∑ p ∈ QSet hD, (p + 1).factorization 2) * ∏ p ∈ QSet hD, p := by
  have hQsub : QSet hD ⊆ hD.P := Finset.sdiff_subset
  have hL0 : ∏ p ∈ QSet hD, (p + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.add_one_ne_zero p
  have hQ0 : ∏ p ∈ QSet hD, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hD.prime p (hQsub hp)).1.ne_zero
  have hR0 : 2 ^ (∑ p ∈ QSet hD, (p + 1).factorization 2) * ∏ p ∈ QSet hD, p ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by decide)) hQ0
  rw [← Nat.factorization_le_iff_dvd hL0 hR0]
  intro q
  rw [Nat.factorization_prod (fun p _ => Nat.add_one_ne_zero p),
    Nat.factorization_mul (pow_ne_zero _ (by decide)) hQ0,
    Nat.factorization_prod (fun p hp => (hD.prime p (hQsub hp)).1.ne_zero)]
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply]
  by_cases hq2 : q = 2
  · subst hq2
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    omega
  · by_cases hqp : q.Prime
    · by_cases hdiv : ∃ p ∈ QSet hD, q ∣ p + 1
      · obtain ⟨p₀, hp₀, hd₀⟩ := hdiv
        have hqQ : q ∈ QSet hD := QSet_closed_elem hD p₀ hp₀ q hqp hq2 hd₀
        have hqz : q ≠ z := (hD.prime q (hQsub hqQ)).2.2
        have hsum_le1 : ∑ p ∈ QSet hD, (p + 1).factorization q ≤ 1 := by
          have hzero : ∀ p ∈ (QSet hD).erase p₀, (p + 1).factorization q = 0 := by
            intro p hp
            apply Nat.factorization_eq_zero_of_not_dvd
            intro hdp
            have := hD.uniq q hqp hq2 hqz p (hQsub (Finset.mem_of_mem_erase hp)) p₀ (hQsub hp₀) hdp hd₀
            exact Finset.ne_of_mem_erase hp this
          rw [← Finset.add_sum_erase (QSet hD) _ hp₀, Finset.sum_eq_zero hzero, add_zero]
          by_contra hge2
          exact hD.sqfree p₀ (hQsub hp₀) q hqp hq2 hqz
            ((hqp.pow_dvd_iff_le_factorization (Nat.add_one_ne_zero p₀)).mpr (by omega))
        have hrhs_ge1 : 1 ≤ ∑ p ∈ QSet hD, p.factorization q := by
          rw [← Finset.add_sum_erase (QSet hD) _ hqQ, hqp.factorization, Finsupp.single_eq_same]
          omega
        omega
      · push Not at hdiv
        have hzero : ∑ p ∈ QSet hD, (p + 1).factorization q = 0 := Finset.sum_eq_zero fun p hp =>
          Nat.factorization_eq_zero_of_not_dvd (hdiv p hp)
        omega
    · have hzero : ∑ p ∈ QSet hD, (p + 1).factorization q = 0 := Finset.sum_eq_zero fun p _ =>
        Nat.factorization_eq_zero_of_not_prime (p + 1) hqp
      omega

private lemma QSet_closed_ThmA {n z : ℕ} (hD : H1Data n z) : ThmA.Closed (QSet hD) := by
  refine ⟨fun p hp => ?_, ∑ p ∈ QSet hD, (p + 1).factorization 2, QSet_dvd_two_pow hD⟩
  have h := hD.prime p (Finset.sdiff_subset hp)
  exact ⟨h.1, h.2.1⟩

private lemma rho_eq_prod {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) :
    ThmA.rho S = ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) := by
  unfold ThmA.rho
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hS p hp
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  field_simp [hp0]

private lemma prod_P_eq_Q_mul_R {n z : ℕ} (hD : H1Data n z) :
    ∏ p ∈ hD.P, (((p : ℚ) + 1) / (p : ℚ)) =
      (∏ p ∈ QSet hD, (((p : ℚ) + 1) / (p : ℚ))) * (∏ p ∈ RSet hD, (((p : ℚ) + 1) / (p : ℚ))) := by
  unfold QSet
  exact (Finset.prod_sdiff (RSet_sub hD)).symm

private lemma rho_Q_lt_two {n z : ℕ} (hD : H1Data n z) : ThmA.rho (QSet hD) < 2 := by
  rw [rho_eq_prod (S := QSet hD) (fun p hp => (hD.prime p (Finset.sdiff_subset hp)).1.two_le)]
  have hR_ge1 : 1 ≤ ∏ p ∈ RSet hD, (((p : ℚ) + 1) / (p : ℚ)) :=
    one_le_prod_rat _ _ fun p hp => by
      have : (2 : ℚ) ≤ p := by exact_mod_cast (hD.prime p (RSet_sub hD hp)).1.two_le
      rw [one_le_div (by linarith)]; linarith
  have hQ_nn : 0 ≤ ∏ p ∈ QSet hD, (((p : ℚ) + 1) / (p : ℚ)) :=
    Finset.prod_nonneg fun p hp => by
      have : (2 : ℚ) ≤ p := by exact_mod_cast (hD.prime p (Finset.sdiff_subset hp)).1.two_le
      positivity
  have hP_lt2 : ∏ p ∈ hD.P, (((p : ℚ) + 1) / (p : ℚ)) < 2 := by
    rw [hD.prod_eq]
    have h1 : (((2 ^ hD.a : ℕ) : ℚ) / ((2 ^ hD.a + 1 : ℕ) : ℚ)) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr (Nat.add_one_pos _))]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
    have h2 : (((z ^ hD.e : ℕ) : ℚ) / ((z ^ hD.e + 1 : ℕ) : ℚ)) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr (Nat.add_one_pos _))]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
    have h1pos : (0 : ℚ) < (((2 ^ hD.a : ℕ) : ℚ) / ((2 ^ hD.a + 1 : ℕ) : ℚ)) :=
      div_pos (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (Nat.cast_pos.mpr (Nat.add_one_pos _))
    nlinarith
  have hle : ∏ p ∈ QSet hD, (((p : ℚ) + 1) / (p : ℚ)) ≤ ∏ p ∈ hD.P, (((p : ℚ) + 1) / (p : ℚ)) := by
    rw [prod_P_eq_Q_mul_R hD]
    exact le_mul_of_one_le_right hQ_nn hR_ge1
  linarith

/- Theorem 5.6: z <= 2^a + 1 -/

private lemma theorem_5_6 {n z : ℕ} (hD : H1Data n z) : z ≤ 2 ^ hD.a + 1 := by
  by_cases hzd : z ∣ 2 ^ hD.a + 1
  · exact Nat.le_of_dvd (Nat.add_one_pos _) hzd
  · by_cases hexR : ∃ q ∈ RSet hD, q ∣ 2 ^ hD.a + 1
    · obtain ⟨q, hqR, hqd⟩ := hexR
      have h1 := RSet_ge hD q hqR
      have h2 := Nat.le_of_dvd (Nat.add_one_pos _) hqd
      have := hD.hz_ge
      omega
    · push Not at hexR
      exfalso
      have hA_fac : ∀ q : ℕ, q.Prime → q ∣ 2 ^ hD.a + 1 → q ∈ QSet hD := by
        intro q hq hqd
        have hq2 : q ≠ 2 := by
          intro h2; subst h2
          have h2a : 2 ∣ 2 ^ hD.a := dvd_pow_self 2 hD.ha_pos.ne'
          omega
        have hqz : q ≠ z := fun heq => hzd (heq ▸ hqd)
        have hqP : q ∈ hD.P :=
          hD.dvd_rhs_mem q hq hq2 hqz (hqd.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
        exact Finset.mem_sdiff.mpr ⟨hqP, fun hqR => hexR q hqR hqd⟩
      have hQsub : QSet hD ⊆ hD.P := Finset.sdiff_subset
      have hA_dvd_prodQ : (2 ^ hD.a + 1) * (∏ p ∈ QSet hD, (p + 1)) ∣
          2 ^ (∑ p ∈ QSet hD, (p + 1).factorization 2) * ∏ p ∈ QSet hD, p := by
        have hL0 : (2 ^ hD.a + 1) * (∏ p ∈ QSet hD, (p + 1)) ≠ 0 :=
          mul_ne_zero (Nat.add_one_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun p _ => Nat.add_one_ne_zero p)
        have hQ0 : ∏ p ∈ QSet hD, p ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun p hp => (hD.prime p (hQsub hp)).1.ne_zero
        have hR0 : 2 ^ (∑ p ∈ QSet hD, (p + 1).factorization 2) * ∏ p ∈ QSet hD, p ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (by decide)) hQ0
        have hdvdQ := QSet_dvd_two_pow hD
        rw [← Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr fun p _ => Nat.add_one_ne_zero p) hR0] at hdvdQ
        rw [← Nat.factorization_le_iff_dvd hL0 hR0]
        intro q
        rw [Nat.factorization_mul (Nat.add_one_ne_zero _)
          (Finset.prod_ne_zero_iff.mpr fun p _ => Nat.add_one_ne_zero p), Finsupp.add_apply]
        by_cases hqA : q ∣ 2 ^ hD.a + 1
        · by_cases hqp : q.Prime
          · have hqQ : q ∈ QSet hD := hA_fac q hqp hqA
            have hq2 : q ≠ 2 := (hD.prime q (hQsub hqQ)).2.1
            have hqz : q ≠ z := (hD.prime q (hQsub hqQ)).2.2
            have hA_fac1 : (2 ^ hD.a + 1).factorization q ≤ 1 := by
              by_contra hge2
              exact hD.not_sq_rhs q hqp hq2 hqz
                (((hqp.pow_dvd_iff_le_factorization (Nat.add_one_ne_zero _)).mpr (by omega)).trans
                  ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
            have hP_fac0 : (∏ p ∈ QSet hD, (p + 1)).factorization q = 0 := by
              apply Nat.factorization_eq_zero_of_not_dvd
              intro hqP1
              have hq2d : q ^ 2 ∣ (2 ^ hD.a + 1) * (∏ p ∈ QSet hD, (p + 1)) := by
                rw [sq]; exact mul_dvd_mul hqA hqP1
              have hsub_dvd : ∏ p ∈ QSet hD, (p + 1) ∣ ∏ p ∈ hD.P, (p + 1) :=
                Finset.prod_dvd_prod_of_subset (QSet hD) hD.P (fun p => p + 1) hQsub
              have hfull : (2 ^ hD.a + 1) * (∏ p ∈ QSet hD, (p + 1)) ∣
                  (2 ^ hD.a + 1) * (z ^ hD.e + 1) * ∏ p ∈ hD.P, (p + 1) := by
                calc (2 ^ hD.a + 1) * (∏ p ∈ QSet hD, (p + 1))
                    ∣ (2 ^ hD.a + 1) * (∏ p ∈ hD.P, (p + 1)) := mul_dvd_mul_left _ hsub_dvd
                  _ ∣ (z ^ hD.e + 1) * ((2 ^ hD.a + 1) * (∏ p ∈ hD.P, (p + 1))) := dvd_mul_left _ _
                  _ = (2 ^ hD.a + 1) * (z ^ hD.e + 1) * ∏ p ∈ hD.P, (p + 1) := by ring
              exact hD.not_sq_rhs q hqp hq2 hqz (hq2d.trans hfull)
            have hrhs_ge1 : 1 ≤ (2 ^ (∑ p ∈ QSet hD, (p + 1).factorization 2) * ∏ p ∈ QSet hD, p).factorization q := by
              rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hQ0,
                Nat.factorization_prod (fun p hp => (hD.prime p (hQsub hp)).1.ne_zero),
                Finsupp.add_apply, Finsupp.finsetSum_apply]
              have hq1 : 1 ≤ ∑ p ∈ QSet hD, p.factorization q := by
                rw [← Finset.add_sum_erase (QSet hD) (fun p => p.factorization q) hqQ,
                  hqp.factorization, Finsupp.single_eq_same]
                omega
              omega
            omega
          · rw [Nat.factorization_eq_zero_of_not_prime _ hqp, zero_add]
            exact hdvdQ q
        · rw [Nat.factorization_eq_zero_of_not_dvd hqA, zero_add]
          exact hdvdQ q
      have hex_p0 : ∃ p₀ ∈ RSet hD, True := by
        have hvz0 : (2 ^ hD.a + 1).factorization z = 0 := Nat.factorization_eq_zero_of_not_dvd hzd
        have hsum_pos : 0 < ∑ p ∈ hD.P, (p + 1).factorization z := by
          have := hD.vz_sum; have := hD.he_ge2; omega
        obtain ⟨p₀, hp₀P, hp₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
        have hz_dvd_p0 : z ∣ p₀ + 1 :=
          (hD.hz_prime.dvd_iff_one_le_factorization (Nat.add_one_ne_zero p₀)).mpr (by omega)
        refine ⟨p₀, ?_, trivial⟩
        rw [← RSet_fix hD]
        classical
        simp only [rStep, Finset.mem_filter]
        exact ⟨hp₀P, Or.inl hz_dvd_p0⟩
      obtain ⟨p₀, hp₀R, _⟩ := hex_p0
      have hp₀_v2 : 1 ≤ (p₀ + 1).factorization 2 := by
        obtain ⟨hpp, hp2, _⟩ := hD.prime p₀ (RSet_sub hD hp₀R)
        have h2d : 2 ∣ p₀ + 1 := by
          rcases hpp.eq_two_or_odd with h2 | hodd
          · exact (hp2 h2).elim
          · omega
        exact (Nat.prime_two.dvd_iff_one_le_factorization (Nat.add_one_ne_zero p₀)).mp h2d
      have hC_le : ∑ p ∈ QSet hD, (p + 1).factorization 2 ≤ hD.a - 1 := by
        have hsplit : ∑ p ∈ QSet hD, (p + 1).factorization 2 + ∑ p ∈ RSet hD, (p + 1).factorization 2 =
            ∑ p ∈ hD.P, (p + 1).factorization 2 := Finset.sum_sdiff (RSet_sub hD)
        have hR_ge1 : 1 ≤ ∑ p ∈ RSet hD, (p + 1).factorization 2 := by
          rw [← Finset.add_sum_erase (RSet hD) _ hp₀R]
          omega
        have := hD.v2_sum; have := hD.v2_ze1
        omega
      have hle_prod : (2 ^ hD.a + 1) * (∏ p ∈ QSet hD, (p + 1)) ≤
          2 ^ (∑ p ∈ QSet hD, (p + 1).factorization 2) * ∏ p ∈ QSet hD, p :=
        Nat.le_of_dvd (mul_pos (Nat.pow_pos (by decide))
          (Finset.prod_pos fun p hp => (hD.prime p (hQsub hp)).1.pos)) hA_dvd_prodQ
      have hprod_le : ∏ p ∈ QSet hD, p ≤ ∏ p ∈ QSet hD, (p + 1) :=
        Finset.prod_le_prod' fun p _ => Nat.le_succ p
      have hpow_le : 2 ^ (∑ p ∈ QSet hD, (p + 1).factorization 2) ≤ 2 ^ (hD.a - 1) :=
        Nat.pow_le_pow_right (by decide) hC_le
      have hpow_lt : 2 ^ (hD.a - 1) < 2 ^ hD.a + 1 := by
        have : 2 ^ (hD.a - 1) ≤ 2 ^ hD.a := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hQpos : 0 < ∏ p ∈ QSet hD, p :=
        Finset.prod_pos fun p hp => (hD.prime p (hQsub hp)).1.pos
      have h1 : (2 ^ hD.a + 1) * (∏ p ∈ QSet hD, p) ≤ (2 ^ hD.a + 1) * (∏ p ∈ QSet hD, (p + 1)) :=
        Nat.mul_le_mul_left _ hprod_le
      have h2 : 2 ^ (∑ p ∈ QSet hD, (p + 1).factorization 2) * ∏ p ∈ QSet hD, p ≤
          2 ^ (hD.a - 1) * ∏ p ∈ QSet hD, p :=
        Nat.mul_le_mul_right _ hpow_le
      have h3 : 2 ^ (hD.a - 1) * ∏ p ∈ QSet hD, p < (2 ^ hD.a + 1) * ∏ p ∈ QSet hD, p :=
        Nat.mul_lt_mul_of_pos_right hpow_lt hQpos
      omega

/- Weight bounds on rho(R) -/

private noncomputable def gRSet {n z : ℕ} (hD : H1Data n z) (p : ℕ) : ℕ :=
  letI := Classical.decEq ℕ
  let s := (RSet hD).filter (fun r => r ∣ p + 1)
  if h : s.Nonempty then s.min' h else 0

private lemma gRSet_spec {n z : ℕ} (hD : H1Data n z) (p : ℕ) :
    (gRSet hD p ∈ RSet hD ∧ gRSet hD p ∣ p + 1) ∨
    (gRSet hD p = 0 ∧ ∀ r ∈ RSet hD, ¬ r ∣ p + 1) := by
  classical
  unfold gRSet
  dsimp only
  split_ifs with h
  · left
    have hm := Finset.mem_filter.mp (Finset.min'_mem _ h)
    exact hm
  · right
    refine ⟨rfl, fun r hr hrd => h ⟨r, Finset.mem_filter.mpr ⟨hr, hrd⟩⟩⟩

private lemma rho_R_le_roots {n z : ℕ} (hD : H1Data n z) :
    ∏ p ∈ RSet hD, (((p : ℚ) + 1) / (p : ℚ)) ≤
      ∏ r ∈ (RSet hD).filter (fun p => gRSet hD p ∉ RSet hD), B r := by
  refine path_bound (gRSet hD) (RSet hD) ?_ ?_ ?_
  · intro p hp; exact (hD.prime p (RSet_sub hD hp)).1.two_le
  · intro p hp hgp
    have hpP := RSet_sub hD hp
    have h2d : 2 ∣ p + 1 := by
      rcases (hD.prime p hpP).1.eq_two_or_odd with h2 | hodd
      · exact ((hD.prime p hpP).2.1 h2).elim
      · omega
    rcases gRSet_spec hD p with ⟨hgrR, hgrd⟩ | ⟨hg0, _⟩
    · have hcop := coprime_two_of_prime (hD.prime _ (RSet_sub hD hgrR)).1 (hD.prime _ (RSet_sub hD hgrR)).2.1
      exact Nat.le_of_dvd (Nat.add_one_pos p) (hcop.mul_dvd_of_dvd_of_dvd h2d hgrd)
    · rw [hg0] at hgp
      exact ((hD.prime 0 (RSet_sub hD hgp)).1.ne_zero rfl).elim
  · intro p hp p' hp' hgp heq
    rcases gRSet_spec hD p with ⟨hgrR, hgrd⟩ | ⟨hg0, _⟩
    · rcases gRSet_spec hD p' with ⟨_, hgrd'⟩ | ⟨hg0', _⟩
      · obtain ⟨hqp, hq2, hqz⟩ := hD.prime (gRSet hD p) (RSet_sub hD hgrR)
        exact hD.uniq (gRSet hD p) hqp hq2 hqz p (RSet_sub hD hp) p' (RSet_sub hD hp') hgrd (heq ▸ hgrd')
      · rw [hg0'] at heq
        rw [heq] at hgp
        exact ((hD.prime 0 (RSet_sub hD hgp)).1.ne_zero rfl).elim
    · rw [hg0] at hgp
      exact ((hD.prime 0 (RSet_sub hD hgp)).1.ne_zero rfl).elim

private lemma R0_root_props {n z : ℕ} (hD : H1Data n z) {r : ℕ}
    (hr : r ∈ (RSet hD).filter (fun p => gRSet hD p ∉ RSet hD)) :
    r ∈ RSet hD ∧ z ∣ r + 1 ∧ (∀ q ∈ RSet hD, ¬ q ∣ r + 1) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ r + 1 → q ∈ QSet hD) := by
  have hrR : r ∈ RSet hD := (Finset.mem_filter.mp hr).1
  have hnot : gRSet hD r ∉ RSet hD := (Finset.mem_filter.mp hr).2
  have hnoR : ∀ q ∈ RSet hD, ¬ q ∣ r + 1 := by
    rcases gRSet_spec hD r with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact (hnot h1).elim
    · exact h2
  have hzd : z ∣ r + 1 := by
    have hr' := hrR
    rw [← RSet_fix hD] at hr'
    classical
    simp only [rStep, Finset.mem_filter] at hr'
    rcases hr'.2 with hz | ⟨q, hqR, hqd⟩
    · exact hz
    · exact (hnoR q hqR hqd).elim
  refine ⟨hrR, hzd, hnoR, fun q hq hq2 hqz hqd => ?_⟩
  have hqP := hD.closed r (RSet_sub hD hrR) q hq hq2 hqz hqd
  exact Finset.mem_sdiff.mpr ⟨hqP, fun hqR => hnoR q hqR hqd⟩

private lemma pure_R0_form {n z : ℕ} (hD : H1Data n z) {r : ℕ}
    (hr : r ∈ (RSet hD).filter (fun p => gRSet hD p ∉ RSet hD))
    (hpure : ∀ q ∈ QSet hD, ¬ q ∣ r + 1) :
    r + 1 = 2 ^ (r + 1).factorization 2 * z ^ (r + 1).factorization z ∧
    1 ≤ (r + 1).factorization 2 ∧ 1 ≤ (r + 1).factorization z := by
  obtain ⟨hrR, hzd, _, hqQ⟩ := R0_root_props hD hr
  have hrP := RSet_sub hD hrR
  have h2d : 2 ∣ r + 1 := by
    rcases (hD.prime r hrP).1.eq_two_or_odd with h2 | hodd
    · exact ((hD.prime r hrP).2.1 h2).elim
    · omega
  have h2ge1 : 1 ≤ (r + 1).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.add_one_ne_zero r)).mp h2d
  have hzge1 : 1 ≤ (r + 1).factorization z :=
    (hD.hz_prime.dvd_iff_one_le_factorization (Nat.add_one_ne_zero r)).mp hzd
  have hpf : (r + 1).primeFactors = {2, z} := by
    ext q
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hqd, _⟩
      by_cases hq2 : q = 2; · exact Or.inl hq2
      by_cases hqz : q = z; · exact Or.inr hqz
      exact (hpure q (hqQ q hq hq2 hqz hqd) hqd).elim
    · rintro (rfl | rfl)
      · exact ⟨Nat.prime_two, h2d, Nat.add_one_ne_zero r⟩
      · exact ⟨hD.hz_prime, hzd, Nat.add_one_ne_zero r⟩
  have hself := (prod_primeFactors_pow_self (Nat.add_one_ne_zero r)).symm
  rw [hpf, Finset.prod_pair hD.hz2.symm] at hself
  exact ⟨hself, h2ge1, hzge1⟩

private lemma prod_pure_zpow_le {n z : ℕ} (hD : H1Data n z) {S : Finset ℕ} {a0 : ℕ}
    (ha0 : 1 ≤ a0)
    (hS : ∀ r ∈ S, r + 1 = 2 ^ (r + 1).factorization 2 * z ^ (r + 1).factorization z ∧
      1 ≤ (r + 1).factorization 2 ∧ a0 ≤ (r + 1).factorization z) :
    ∏ r ∈ S, B r ≤ (((z ^ a0 : ℕ) : ℚ) + 2) / (((z ^ a0 : ℕ) : ℚ) - 2) := by
  classical
  set J : Finset ℕ := S.image (fun r => (r + 1).factorization z)
  rw [← Finset.prod_fiberwise_of_maps_to (s := S) (t := J)
    (g := fun r => (r + 1).factorization z) (f := B) (fun r hr => Finset.mem_image_of_mem _ hr)]
  have hz4 : 4 ≤ z := by have := hD.hz_ge; omega
  have hfib : ∀ j ∈ J,
      ∏ r ∈ S.filter (fun r => (r + 1).factorization z = j), B r ≤
        ((z ^ j : ℕ) : ℚ) / (((z ^ j : ℕ) : ℚ) - 2) := by
    intro j hj
    obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hj
    have hj_ge : a0 ≤ (r₀ + 1).factorization z := (hS r₀ hr₀).2.2
    let Fj := S.filter (fun r => (r + 1).factorization z = (r₀ + 1).factorization z)
    set Z := z ^ (r₀ + 1).factorization z
    have hZ4 : 4 ≤ Z := hz4.trans (Nat.le_self_pow (by omega) z)
    have htb := tail_bound Fj.card Fj (2 * Z - 1) rfl (by omega)
      (fun r hr => by
        have hrS := (Finset.mem_filter.mp hr).1
        have hjeq := (Finset.mem_filter.mp hr).2
        have hform := hS r hrS
        have h2le : 2 ≤ 2 ^ (r + 1).factorization 2 := by
          calc 2 = 2 ^ 1 := by ring
            _ ≤ 2 ^ (r + 1).factorization 2 := Nat.pow_le_pow_right (by decide) hform.2.1
        have hmul := Nat.mul_le_mul_right Z h2le
        have hre : r + 1 = 2 ^ (r + 1).factorization 2 * Z := by
          dsimp only [Z]; rw [← hjeq]; exact hform.1
        omega)
      (fun r hr s hs hlt => by
        have hrS := (Finset.mem_filter.mp hr).1
        have hsS := (Finset.mem_filter.mp hs).1
        have hjeq_r := (Finset.mem_filter.mp hr).2
        have hjeq_s := (Finset.mem_filter.mp hs).2
        have hfr : r + 1 = 2 ^ (r + 1).factorization 2 * Z := by
          dsimp only [Z]; rw [← hjeq_r]; exact (hS r hrS).1
        have hfs : s + 1 = 2 ^ (s + 1).factorization 2 * Z := by
          dsimp only [Z]; rw [← hjeq_s]; exact (hS s hsS).1
        have hklt : (r + 1).factorization 2 < (s + 1).factorization 2 := by
          by_contra hge
          have := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : (s + 1).factorization 2 ≤ (r + 1).factorization 2))
          omega
        have hpow : 2 * 2 ^ (r + 1).factorization 2 ≤ 2 ^ (s + 1).factorization 2 := by
          calc 2 * 2 ^ (r + 1).factorization 2 = 2 ^ ((r + 1).factorization 2 + 1) := by ring
            _ ≤ 2 ^ (s + 1).factorization 2 := Nat.pow_le_pow_right (by decide) hklt
        have hmul := Nat.mul_le_mul_right Z hpow
        have hre : 2 * (2 ^ (r + 1).factorization 2 * Z) ≤ 2 ^ (s + 1).factorization 2 * Z := by
          simpa [mul_assoc] using hmul
        omega)
    refine htb.trans_eq ?_
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * Z), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hZq : (4 : ℚ) ≤ (Z : ℚ) := by exact_mod_cast hZ4
    rw [div_eq_div_iff (by linarith) (by linarith)]
    ring
  have htb2 := tail_bound_z2 z hz4 J.card J a0 rfl ha0 fun j hj => by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
    exact (hS r hr).2.2
  refine (Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun r hr => ?_) hfib).trans htb2
  have hform := hS r (Finset.mem_filter.mp hr).1
  have h1 : 2 ≤ 2 ^ (r + 1).factorization 2 := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ (r + 1).factorization 2 := Nat.pow_le_pow_right (by decide) hform.2.1
  have h2 : 4 ≤ z ^ (r + 1).factorization z := hz4.trans (Nat.le_self_pow (by omega) z)
  exact (B_pos (by nlinarith)).le

/- General rho(R) bound: valid for ALL z >= 1269 -/

private lemma rho_R_general_le {n z : ℕ} (hD : H1Data n z) :
    ∏ p ∈ RSet hD, (((p : ℚ) + 1) / (p : ℚ)) ≤
      (((z : ℚ) + 2) / ((z : ℚ) - 2)) * (((z : ℚ) + 2) / (z : ℚ)) := by
  classical
  refine (rho_R_le_roots hD).trans ?_
  let R0 := (RSet hD).filter (fun p => gRSet hD p ∉ RSet hD)
  let R0_pure := R0.filter (fun r => ∀ q ∈ QSet hD, ¬ q ∣ r + 1)
  let R0_mix := R0.filter (fun r => ¬ ∀ q ∈ QSet hD, ¬ q ∣ r + 1)
  have hsplit : ∏ r ∈ R0, B r = (∏ r ∈ R0_pure, B r) * (∏ r ∈ R0_mix, B r) :=
    (Finset.prod_filter_mul_prod_filter_not R0 (fun r => ∀ q ∈ QSet hD, ¬ q ∣ r + 1) B).symm
  rw [hsplit]
  have hpure_le : ∏ r ∈ R0_pure, B r ≤ ((z : ℚ) + 2) / ((z : ℚ) - 2) := by
    have h := prod_pure_zpow_le hD (a0 := 1) le_rfl (fun r hr =>
      pure_R0_form hD (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2)
    simpa only [pow_one] using h
  have hmix_le : ∏ r ∈ R0_mix, B r ≤ ((z : ℚ) + 2) / (z : ℚ) := by
    let f : ℕ → ℕ := fun r =>
      let s := (QSet hD).filter (fun q => q ∣ r + 1)
      if h : s.Nonempty then s.min' h else 0
    have hf_spec : ∀ r ∈ R0_mix, f r ∈ QSet hD ∧ f r ∣ r + 1 := by
      intro r hr
      have hne : ((QSet hD).filter (fun q => q ∣ r + 1)).Nonempty := by
        have hnot := (Finset.mem_filter.mp hr).2
        push Not at hnot
        obtain ⟨q, hqQ, hqd⟩ := hnot
        exact ⟨q, Finset.mem_filter.mpr ⟨hqQ, hqd⟩⟩
      dsimp only [f]
      rw [dif_pos hne]
      exact Finset.mem_filter.mp (Finset.min'_mem _ hne)
    have hf_inj : Set.InjOn f (R0_mix : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := hf_spec r₁ hr₁
      have h2 := hf_spec r₂ hr₂
      obtain ⟨hqp, hq2, hqz⟩ := hD.prime (f r₁) (Finset.sdiff_subset h1.1)
      have hr₁P := RSet_sub hD (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).1
      have hr₂P := RSet_sub hD (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).1
      exact hD.uniq (f r₁) hqp hq2 hqz r₁ hr₁P r₂ hr₂P h1.2 (heq ▸ h2.2)
    have hge : ∀ r ∈ R0_mix, 2 * 1 * z * f r - 1 ≤ r := by
      intro r hr
      have hf := hf_spec r hr
      obtain ⟨hrR, hzd, _, _⟩ := R0_root_props hD (Finset.mem_filter.mp hr).1
      have hrP := RSet_sub hD hrR
      have h2d : 2 ∣ r + 1 := by
        rcases (hD.prime r hrP).1.eq_two_or_odd with h2 | hodd
        · exact ((hD.prime r hrP).2.1 h2).elim
        · omega
      obtain ⟨hqp, hq2, hqz⟩ := hD.prime (f r) (Finset.sdiff_subset hf.1)
      have hcop1 : Nat.Coprime 2 z := coprime_two_of_prime hD.hz_prime hD.hz2
      have hcop2 : Nat.Coprime (2 * z) (f r) :=
        (coprime_two_of_prime hqp hq2).mul_left
          ((hD.hz_prime.coprime_iff_not_dvd).mpr fun hd =>
            hqz ((Nat.prime_dvd_prime_iff_eq hD.hz_prime hqp).mp hd).symm)
      have hd := hcop2.mul_dvd_of_dvd_of_dvd (hcop1.mul_dvd_of_dvd_of_dvd h2d hzd) hf.2
      have hle := Nat.le_of_dvd (Nat.add_one_pos r) hd
      have hre : 2 * 1 * z * f r = 2 * z * f r := by ring
      omega
    set k := (3 * z) / 4
    have hk_pos : 1 ≤ k := by have := hD.hz_ge; omega
    have hpow := prod_mixed_pow_le (S := R0_mix) (Qsub := QSet hD) (f := f) (c := 1) (z := z) (k := k)
      le_rfl (by have := hD.hz_ge; omega)
      (fun q hq => (hD.prime q (Finset.sdiff_subset hq)).1.two_le)
      (fun r hr => (hf_spec r hr).1) hf_inj hge
      (fun q hq => by
        obtain ⟨hqp, hq2, _⟩ := hD.prime q (Finset.sdiff_subset hq)
        have hq3 : 3 ≤ q := by have := hqp.two_le; omega
        have hk4 : 4 * k ≤ 3 * z := Nat.mul_div_le (3 * z) 4
        nlinarith)
    have hQlt2 : ∏ q ∈ QSet hD, (((q : ℚ) + 1) / (q : ℚ)) < 2 := by
      have := rho_Q_lt_two hD
      rwa [rho_eq_prod (S := QSet hD) (fun q hq => (hD.prime q (Finset.sdiff_subset hq)).1.two_le)] at this
    have h2le : (2 : ℚ) ≤ (((z : ℚ) + 2) / (z : ℚ)) ^ k := by
      have hz_q : (1269 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hD.hz_ge
      have h1 : ((z : ℚ) + 2) / (z : ℚ) = 1 + 2 / (z : ℚ) := by
        field_simp [show (z : ℚ) ≠ 0 by linarith]
      rw [h1]
      have hbern := bernoulli_add (show (0 : ℚ) ≤ 2 / (z : ℚ) by positivity) k
      have hk_ge : (3 * (z : ℚ) - 3) / 4 ≤ (k : ℚ) := by
        have : 3 * z - 3 ≤ 4 * k := by omega
        have hcast : ((3 * z - 3 : ℕ) : ℚ) ≤ (4 * k : ℕ) := by exact_mod_cast this
        rw [Nat.cast_sub (by have := hD.hz_ge; omega)] at hcast
        push_cast at hcast; linarith
      have hkx : 1 ≤ (k : ℚ) * (2 / (z : ℚ)) := by
        rw [mul_div_assoc', le_div_iff₀ (by linarith)]
        linarith
      linarith
    have hprod_nn : 0 ≤ ∏ r ∈ R0_mix, B r :=
      Finset.prod_nonneg fun r hr =>
        (B_pos (hD.prime r (RSet_sub hD (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)).1.two_le).le
    have hz_q : (1269 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hD.hz_ge
    exact pow_le_of_pow_le_rat hprod_nn (by positivity) hk_pos (hpow.trans (hQlt2.le.trans h2le))
  have hmix_nn : 0 ≤ ∏ r ∈ R0_mix, B r :=
    Finset.prod_nonneg fun r hr =>
      (B_pos (hD.prime r (RSet_sub hD (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)).1.two_le).le
  have hz_q : (1269 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hD.hz_ge
  exact mul_le_mul hpure_le hmix_le hmix_nn (div_nonneg (by linarith) (by linarith))

/- Helper for pure j = 1 step-4 tail bound -/

private lemma k_mod2_of_mod3 {r k z : ℕ} (hr : r % 3 = 1) (heq : r + 1 = 2 ^ k * z) :
    (z % 3 = 2 → k % 2 = 0) ∧ (z % 3 = 1 → k % 2 = 1) := by
  have h2e : ∀ m : ℕ, 2 ^ (2 * m) % 3 = 1 := fun m => by rw [pow_mul, Nat.pow_mod]; norm_num
  have h2o : ∀ m : ℕ, 2 ^ (2 * m + 1) % 3 = 2 := fun m => by
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  constructor
  · intro hz2
    by_contra hk
    obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have hmul : (2 ^ k * z) % 3 = 1 := by rw [hm, Nat.mul_mod, h2o, hz2]
    omega
  · intro hz1
    by_contra hk
    obtain ⟨m, hm⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    have hmul : (2 ^ k * z) % 3 = 1 := by rw [hm, Nat.mul_mod, h2e, hz1]
    omega

private lemma pure_j1_mod3_bound {z : ℕ} (hz4 : 4 ≤ z) {S : Finset ℕ}
    (hS : ∀ r ∈ S, r % 3 = 1 ∧ r + 1 = 2 ^ (r + 1).factorization 2 * z ∧ 1 ≤ (r + 1).factorization 2) :
    (z % 3 = 2 → ∏ r ∈ S, B r ≤ (3 * (z : ℚ)) / (3 * (z : ℚ) - 2)) ∧
    (z % 3 = 1 → ∏ r ∈ S, B r ≤ (3 * (z : ℚ)) / (3 * (z : ℚ) - 4)) := by
  have hquad : ∀ r ∈ S, ∀ s ∈ S, r < s → 4 * (r + 1) ≤ s + 1 := by
    intro r hr s hs hlt
    have hfr := hS r hr
    have hfs := hS s hs
    have hpar : (r + 1).factorization 2 % 2 = (s + 1).factorization 2 % 2 := by
      have hz_ne0 : z % 3 ≠ 0 := by
        intro h0
        have : (r + 1) % 3 = 0 := by rw [hfr.2.1, Nat.mul_mod, h0]; norm_num
        omega
      rcases (show z % 3 = 1 ∨ z % 3 = 2 by omega) with hz1 | hz2
      · rw [(k_mod2_of_mod3 hfr.1 hfr.2.1).2 hz1, (k_mod2_of_mod3 hfs.1 hfs.2.1).2 hz1]
      · rw [(k_mod2_of_mod3 hfr.1 hfr.2.1).1 hz2, (k_mod2_of_mod3 hfs.1 hfs.2.1).1 hz2]
    have hklt : (r + 1).factorization 2 < (s + 1).factorization 2 := by
      by_contra hge
      have := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 1 ≤ 2)
        (by omega : (s + 1).factorization 2 ≤ (r + 1).factorization 2))
      omega
    have hk2 : (r + 1).factorization 2 + 2 ≤ (s + 1).factorization 2 := by omega
    have hpow : 4 * 2 ^ (r + 1).factorization 2 ≤ 2 ^ (s + 1).factorization 2 := by
      calc 4 * 2 ^ (r + 1).factorization 2 = 2 ^ ((r + 1).factorization 2 + 2) := by ring
        _ ≤ 2 ^ (s + 1).factorization 2 := Nat.pow_le_pow_right (by decide) hk2
    have hmul := Nat.mul_le_mul_right z hpow
    have hre : 4 * (2 ^ (r + 1).factorization 2 * z) ≤ 2 ^ (s + 1).factorization 2 * z := by
      simpa [mul_assoc] using hmul
    omega
  constructor
  · intro hz2
    have htb := tail_bound_4 S.card S (4 * z - 1) rfl (by omega)
      (fun r hr => by
        have hfr := hS r hr
        have hke := (k_mod2_of_mod3 hfr.1 hfr.2.1).1 hz2
        have hk2 : 2 ≤ (r + 1).factorization 2 := by omega
        have h4 : 4 ≤ 2 ^ (r + 1).factorization 2 := by
          calc 4 = 2 ^ 2 := by ring
            _ ≤ 2 ^ (r + 1).factorization 2 := Nat.pow_le_pow_right (by decide) hk2
        have := Nat.mul_le_mul_right z h4
        omega) hquad
    refine htb.trans_eq ?_
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * z), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hzq : (4 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz4
    rw [div_eq_div_iff (by linarith) (by linarith)]
    ring
  · intro hz1
    have htb := tail_bound_4 S.card S (2 * z - 1) rfl (by omega)
      (fun r hr => by
        have hfr := hS r hr
        have h2 : 2 ≤ 2 ^ (r + 1).factorization 2 := by
          calc 2 = 2 ^ 1 := by ring
            _ ≤ 2 ^ (r + 1).factorization 2 := Nat.pow_le_pow_right (by decide) hfr.2.2
        have := Nat.mul_le_mul_right z h2
        omega) hquad
    refine htb.trans_eq ?_
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * z), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hzq : (4 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz4
    rw [div_eq_div_iff (by linarith) (by linarith)]
    ring

/- Sharp rho(R) bound for t = 1 (when 3, 5 in Q and 3, 5 do not divide r+1 for any r in R) -/

private lemma rho_R_t1_le {n z : ℕ} (hD : H1Data n z)
    (hno3 : ∀ r ∈ RSet hD, ¬ 3 ∣ r + 1)
    (hno5 : ∀ r ∈ RSet hD, ¬ 5 ∣ r + 1)
    (hQ1_lt : ∏ q ∈ (QSet hD \ {3, 5}), (((q : ℚ) + 1) / (q : ℚ)) < 5 / 4) :
    ∏ p ∈ RSet hD, (((p : ℚ) + 1) / (p : ℚ)) ≤
      ((3 * (z : ℚ)) / (3 * (z : ℚ) - 4)) *
      ((((z ^ 2 : ℕ) : ℚ) + 2) / (((z ^ 2 : ℕ) : ℚ) - 2)) *
      ((24 * (z : ℚ) + 7) / (24 * (z : ℚ))) := by
  classical
  refine (rho_R_le_roots hD).trans ?_
  let R0 := (RSet hD).filter (fun p => gRSet hD p ∉ RSet hD)
  let R0_pure := R0.filter (fun r => ∀ q ∈ QSet hD, ¬ q ∣ r + 1)
  let R0_mix := R0.filter (fun r => ¬ ∀ q ∈ QSet hD, ¬ q ∣ r + 1)
  let R0_j1 := R0_pure.filter (fun r => (r + 1).factorization z = 1)
  let R0_j2 := R0_pure.filter (fun r => (r + 1).factorization z ≠ 1)
  have hsplit1 : ∏ r ∈ R0, B r = (∏ r ∈ R0_pure, B r) * (∏ r ∈ R0_mix, B r) :=
    (Finset.prod_filter_mul_prod_filter_not R0 _ B).symm
  have hsplit2 : ∏ r ∈ R0_pure, B r = (∏ r ∈ R0_j1, B r) * (∏ r ∈ R0_j2, B r) :=
    (Finset.prod_filter_mul_prod_filter_not R0_pure _ B).symm
  rw [hsplit1, hsplit2]
  have hz4 : 4 ≤ z := by have := hD.hz_ge; omega
  have hzq : (1269 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hD.hz_ge
  have hj1_le : ∏ r ∈ R0_j1, B r ≤ (3 * (z : ℚ)) / (3 * (z : ℚ) - 4) := by
    have hS : ∀ r ∈ R0_j1, r % 3 = 1 ∧ r + 1 = 2 ^ (r + 1).factorization 2 * z ∧ 1 ≤ (r + 1).factorization 2 := by
      intro r hr
      have hrp := (Finset.mem_filter.mp hr).1
      have hj1 := (Finset.mem_filter.mp hr).2
      have hform := pure_R0_form hD (Finset.mem_filter.mp hrp).1 (Finset.mem_filter.mp hrp).2
      have hrR := (Finset.mem_filter.mp (Finset.mem_filter.mp hrp).1).1
      have hr_prime := (hD.prime r (RSet_sub hD hrR)).1
      have hr_gt3 : 3 < r := by have := RSet_ge hD r hrR; omega
      have h3nd : ¬ 3 ∣ r := fun hd => by rcases hr_prime.eq_one_or_self_of_dvd 3 hd with h1 | h2 <;> omega
      have h3nd1 : ¬ 3 ∣ r + 1 := hno3 r hrR
      refine ⟨by omega, ?_, hform.2.1⟩
      rw [hj1, pow_one] at hform
      exact hform.1
    have hmod := pure_j1_mod3_bound hz4 hS
    have hz_ne0 : z % 3 ≠ 0 := by
      intro h0
      have h3d : 3 ∣ z := Nat.dvd_of_mod_eq_zero h0
      rcases hD.hz_prime.eq_one_or_self_of_dvd 3 h3d with h1 | h2 <;> have := hD.hz_ge <;> omega
    rcases (show z % 3 = 1 ∨ z % 3 = 2 by omega) with hz1 | hz2
    · exact hmod.2 hz1
    · refine (hmod.1 hz2).trans ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  have hj2_le : ∏ r ∈ R0_j2, B r ≤ (((z ^ 2 : ℕ) : ℚ) + 2) / (((z ^ 2 : ℕ) : ℚ) - 2) := by
    refine prod_pure_zpow_le hD (a0 := 2) (by decide) fun r hr => ?_
    have hrp := (Finset.mem_filter.mp hr).1
    have hne1 := (Finset.mem_filter.mp hr).2
    have hform := pure_R0_form hD (Finset.mem_filter.mp hrp).1 (Finset.mem_filter.mp hrp).2
    exact ⟨hform.1, hform.2.1, by omega⟩
  have hmix_le : ∏ r ∈ R0_mix, B r ≤ (24 * (z : ℚ) + 7) / (24 * (z : ℚ)) := by
    let Q1 := QSet hD \ {3, 5}
    let f : ℕ → ℕ := fun r =>
      let s := (QSet hD).filter (fun q => q ∣ r + 1)
      if h : s.Nonempty then s.min' h else 0
    have hf_spec : ∀ r ∈ R0_mix, f r ∈ Q1 ∧ f r ∣ r + 1 := by
      intro r hr
      have hne : ((QSet hD).filter (fun q => q ∣ r + 1)).Nonempty := by
        have hnot := (Finset.mem_filter.mp hr).2
        push Not at hnot
        obtain ⟨q, hqQ, hqd⟩ := hnot
        exact ⟨q, Finset.mem_filter.mpr ⟨hqQ, hqd⟩⟩
      dsimp only [f]
      rw [dif_pos hne]
      have hm := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      have hrR := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
      refine ⟨Finset.mem_sdiff.mpr ⟨hm.1, ?_⟩, hm.2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h3 => hno3 r hrR (h3 ▸ hm.2), fun h5 => hno5 r hrR (h5 ▸ hm.2)⟩
    have hf_inj : Set.InjOn f (R0_mix : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := hf_spec r₁ hr₁
      have h2 := hf_spec r₂ hr₂
      obtain ⟨hqp, hq2, hqz⟩ := hD.prime (f r₁) (Finset.sdiff_subset (Finset.sdiff_subset h1.1))
      exact hD.uniq (f r₁) hqp hq2 hqz r₁ (RSet_sub hD (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).1)
        r₂ (RSet_sub hD (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).1) h1.2 (heq ▸ h2.2)
    have hge : ∀ r ∈ R0_mix, 2 * 1 * z * f r - 1 ≤ r := by
      intro r hr
      have hf := hf_spec r hr
      obtain ⟨hrR, hzd, _, _⟩ := R0_root_props hD (Finset.mem_filter.mp hr).1
      have hrP := RSet_sub hD hrR
      have h2d : 2 ∣ r + 1 := by
        rcases (hD.prime r hrP).1.eq_two_or_odd with h2 | hodd
        · exact ((hD.prime r hrP).2.1 h2).elim
        · omega
      obtain ⟨hqp, hq2, hqz⟩ := hD.prime (f r) (Finset.sdiff_subset (Finset.sdiff_subset hf.1))
      have hcop1 : Nat.Coprime 2 z := coprime_two_of_prime hD.hz_prime hD.hz2
      have hcop2 : Nat.Coprime (2 * z) (f r) :=
        (coprime_two_of_prime hqp hq2).mul_left
          ((hD.hz_prime.coprime_iff_not_dvd).mpr fun hd =>
            hqz ((Nat.prime_dvd_prime_iff_eq hD.hz_prime hqp).mp hd).symm)
      have hle := Nat.le_of_dvd (Nat.add_one_pos r) (hcop2.mul_dvd_of_dvd_of_dvd (hcop1.mul_dvd_of_dvd_of_dvd h2d hzd) hf.2)
      have hre : 2 * 1 * z * f r = 2 * z * f r := by ring
      omega
    set k := (7 * z) / 8
    have hk_pos : 1 ≤ k := by have := hD.hz_ge; omega
    have hpow := prod_mixed_pow_le (S := R0_mix) (Qsub := Q1) (f := f) (c := 1) (z := z) (k := k)
      le_rfl hz4
      (fun q hq => (hD.prime q (Finset.sdiff_subset (Finset.sdiff_subset hq))).1.two_le)
      (fun r hr => (hf_spec r hr).1) hf_inj hge
      (fun q hq => by
        obtain ⟨hqp, hq2, _⟩ := hD.prime q (Finset.sdiff_subset (Finset.sdiff_subset hq))
        have hnot35 := (Finset.mem_sdiff.mp hq).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot35
        have hq7 : 7 ≤ q := by
          have := hqp.two_le
          have h4 : q ≠ 4 := fun h => by subst h; norm_num at hqp
          have h6 : q ≠ 6 := fun h => by subst h; norm_num at hqp
          omega
        have hk8 : 8 * k ≤ 7 * z := Nat.mul_div_le (7 * z) 8
        nlinarith)
    have h54le : (5 / 4 : ℚ) ≤ ((24 * (z : ℚ) + 7) / (24 * (z : ℚ))) ^ k := by
      have h1 : (24 * (z : ℚ) + 7) / (24 * (z : ℚ)) = 1 + 7 / (24 * (z : ℚ)) := by
        field_simp [show (z : ℚ) ≠ 0 by linarith]
      rw [h1]
      have hbern := bernoulli_add (show (0 : ℚ) ≤ 7 / (24 * (z : ℚ)) by positivity) k
      have hk_ge : (7 * (z : ℚ) - 7) / 8 ≤ (k : ℚ) := by
        have : 7 * z - 7 ≤ 8 * k := by omega
        have hcast : ((7 * z - 7 : ℕ) : ℚ) ≤ (8 * k : ℕ) := by exact_mod_cast this
        rw [Nat.cast_sub (by have := hD.hz_ge; omega)] at hcast
        push_cast at hcast; linarith
      have hkx : (1 / 4 : ℚ) ≤ (k : ℚ) * (7 / (24 * (z : ℚ))) := by
        rw [mul_div_assoc', le_div_iff₀ (by linarith)]
        linarith
      linarith
    have hprod_nn : 0 ≤ ∏ r ∈ R0_mix, B r :=
      Finset.prod_nonneg fun r hr =>
        (B_pos (hD.prime r (RSet_sub hD (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)).1.two_le).le
    exact pow_le_of_pow_le_rat hprod_nn (by positivity) hk_pos (hpow.trans (hQ1_lt.le.trans h54le))
  have hj2_nn : 0 ≤ ∏ r ∈ R0_j2, B r :=
    Finset.prod_nonneg fun r hr =>
      (B_pos (hD.prime r (RSet_sub hD (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1)).1.two_le).le
  have hmix_nn : 0 ≤ ∏ r ∈ R0_mix, B r :=
    Finset.prod_nonneg fun r hr =>
      (B_pos (hD.prime r (RSet_sub hD (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)).1.two_le).le
  have hpure_le := mul_le_mul hj1_le hj2_le hj2_nn (div_nonneg (by linarith) (by linarith))
  have h12_nn : 0 ≤ ((3 * (z : ℚ)) / (3 * (z : ℚ) - 4)) * ((((z ^ 2 : ℕ) : ℚ) + 2) / (((z ^ 2 : ℕ) : ℚ) - 2)) := by
    have hz2 : (4 : ℚ) ≤ ((z ^ 2 : ℕ) : ℚ) := by
      have : 4 ≤ z ^ 2 := by nlinarith
      exact_mod_cast this
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
  exact mul_le_mul hpure_le hmix_le hmix_nn h12_nn

/- Sharp rho(R) bound for t >= 6, z = 2 (mod 3), 3 in Q, unique q2 in Q with 3 | q2 + 1 -/

private lemma rho_R_sharp_le {n z : ℕ} (hD : H1Data n z)
    (hz3 : z % 3 = 2)
    (h3Q : 3 ∈ QSet hD)
    (q₂ : ℕ) (hq₂Q : q₂ ∈ QSet hD) (hq₂_mod : q₂ % 3 = 2) :
    ∏ p ∈ RSet hD, (((p : ℚ) + 1) / (p : ℚ)) ≤
      ((3 * (z : ℚ)) / (3 * (z : ℚ) - 2)) *
      ((((z ^ 2 : ℕ) : ℚ) + 2) / (((z ^ 2 : ℕ) : ℚ) - 2)) *
      ((5 * (z : ℚ)) / (5 * (z : ℚ) - 1)) *
      ((25 * (z : ℚ) + 6) / (25 * (z : ℚ))) := by
  classical
  have hno3R : ∀ r ∈ RSet hD, ¬ 3 ∣ r + 1 := by
    intro r hr h3d
    have hq2_P : q₂ ∈ hD.P := Finset.sdiff_subset hq₂Q
    have hr_P : r ∈ hD.P := RSet_sub hD hr
    have heq := hD.uniq 3 (by norm_num) (by decide) (by have := hD.hz_ge; omega) r hr_P q₂ hq2_P h3d (by omega)
    exact (Finset.mem_sdiff.mp hq₂Q).2 (heq ▸ hr)
  have hr_mod1 : ∀ r ∈ RSet hD, r % 3 = 1 := by
    intro r hr
    have hr_prime := (hD.prime r (RSet_sub hD hr)).1
    have hr_gt3 : 3 < r := by have := RSet_ge hD r hr; have := hD.hz_ge; omega
    have h3nd : ¬ 3 ∣ r := fun hd => by rcases hr_prime.eq_one_or_self_of_dvd 3 hd with h1 | h2 <;> omega
    have h3nd1 := hno3R r hr
    omega
  refine (rho_R_le_roots hD).trans ?_
  let R0 := (RSet hD).filter (fun p => gRSet hD p ∉ RSet hD)
  let R0_pure := R0.filter (fun r => ∀ q ∈ QSet hD, ¬ q ∣ r + 1)
  let R0_mix := R0.filter (fun r => ¬ ∀ q ∈ QSet hD, ¬ q ∣ r + 1)
  let R0_j1 := R0_pure.filter (fun r => (r + 1).factorization z = 1)
  let R0_j2 := R0_pure.filter (fun r => (r + 1).factorization z ≠ 1)
  let R0_q2 := R0_mix.filter (fun r => q₂ ∣ r + 1)
  let R0_m1 := R0_mix.filter (fun r => ¬ q₂ ∣ r + 1)
  have hsplit1 : ∏ r ∈ R0, B r = (∏ r ∈ R0_pure, B r) * (∏ r ∈ R0_mix, B r) :=
    (Finset.prod_filter_mul_prod_filter_not R0 _ B).symm
  have hsplit2 : ∏ r ∈ R0_pure, B r = (∏ r ∈ R0_j1, B r) * (∏ r ∈ R0_j2, B r) :=
    (Finset.prod_filter_mul_prod_filter_not R0_pure _ B).symm
  have hsplit3 : ∏ r ∈ R0_mix, B r = (∏ r ∈ R0_q2, B r) * (∏ r ∈ R0_m1, B r) :=
    (Finset.prod_filter_mul_prod_filter_not R0_mix _ B).symm
  rw [hsplit1, hsplit2, hsplit3, ← mul_assoc]
  have hz4 : 4 ≤ z := by have := hD.hz_ge; omega
  have hzq : (1269 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hD.hz_ge
  have hj1_le : ∏ r ∈ R0_j1, B r ≤ (3 * (z : ℚ)) / (3 * (z : ℚ) - 2) := by
    have hS : ∀ r ∈ R0_j1, r % 3 = 1 ∧ r + 1 = 2 ^ (r + 1).factorization 2 * z ∧ 1 ≤ (r + 1).factorization 2 := by
      intro r hr
      have hrp := (Finset.mem_filter.mp hr).1
      have hj1 := (Finset.mem_filter.mp hr).2
      have hform := pure_R0_form hD (Finset.mem_filter.mp hrp).1 (Finset.mem_filter.mp hrp).2
      have hrR := (Finset.mem_filter.mp (Finset.mem_filter.mp hrp).1).1
      refine ⟨hr_mod1 r hrR, ?_, hform.2.1⟩
      rw [hj1, pow_one] at hform
      exact hform.1
    exact (pure_j1_mod3_bound hz4 hS).1 hz3
  have hj2_le : ∏ r ∈ R0_j2, B r ≤ (((z ^ 2 : ℕ) : ℚ) + 2) / (((z ^ 2 : ℕ) : ℚ) - 2) := by
    refine prod_pure_zpow_le hD (a0 := 2) (by decide) fun r hr => ?_
    have hrp := (Finset.mem_filter.mp hr).1
    have hne1 := (Finset.mem_filter.mp hr).2
    have hform := pure_R0_form hD (Finset.mem_filter.mp hrp).1 (Finset.mem_filter.mp hrp).2
    exact ⟨hform.1, hform.2.1, by omega⟩
  have hq2_ge5 : 5 ≤ q₂ := by
    obtain ⟨hq2p, hq2_ne2, _⟩ := hD.prime q₂ (Finset.sdiff_subset hq₂Q)
    have := hq2p.two_le; omega
  have hq2_le : ∏ r ∈ R0_q2, B r ≤ (5 * (z : ℚ)) / (5 * (z : ℚ) - 1) := by
    by_cases hne : R0_q2.Nonempty
    · obtain ⟨r₀, hr₀⟩ := hne
      have hcard1 : R0_q2 = {r₀} := by
        ext r
        simp only [Finset.mem_singleton]
        constructor
        · intro hr
          obtain ⟨hq2p, hq2_ne2, hq2_nez⟩ := hD.prime q₂ (Finset.sdiff_subset hq₂Q)
          exact hD.uniq q₂ hq2p hq2_ne2 hq2_nez r
            (RSet_sub hD (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1)
            r₀ (RSet_sub hD (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₀).1).1).1)
            (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hr₀).2
        · rintro rfl; exact hr₀
      rw [hcard1, Finset.prod_singleton]
      obtain ⟨hrR, hzd, _, _⟩ := R0_root_props hD (Finset.mem_filter.mp (Finset.mem_filter.mp hr₀).1).1
      have hrP := RSet_sub hD hrR
      have h2d : 2 ∣ r₀ + 1 := by
        rcases (hD.prime r₀ hrP).1.eq_two_or_odd with h2 | hodd
        · exact ((hD.prime r₀ hrP).2.1 h2).elim
        · omega
      obtain ⟨hq2p, hq2_ne2, hq2_nez⟩ := hD.prime q₂ (Finset.sdiff_subset hq₂Q)
      have hcop1 : Nat.Coprime 2 z := coprime_two_of_prime hD.hz_prime hD.hz2
      have hcop2 : Nat.Coprime (2 * z) q₂ :=
        (coprime_two_of_prime hq2p hq2_ne2).mul_left
          ((hD.hz_prime.coprime_iff_not_dvd).mpr fun hd =>
            hq2_nez ((Nat.prime_dvd_prime_iff_eq hD.hz_prime hq2p).mp hd).symm)
      have hle := Nat.le_of_dvd (Nat.add_one_pos r₀)
        (hcop2.mul_dvd_of_dvd_of_dvd (hcop1.mul_dvd_of_dvd_of_dvd h2d hzd) (Finset.mem_filter.mp hr₀).2)
      have h10 : 10 * z ≤ 2 * z * q₂ := by nlinarith
      have hr_ge : 10 * z - 1 ≤ r₀ := by omega
      refine (B_anti (by omega) hr_ge).trans_eq ?_
      dsimp only [B]
      rw [Nat.cast_sub (by omega : 1 ≤ 10 * z), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
      rw [le_div_iff₀ (by linarith)]
      linarith
  have hm1_le : ∏ r ∈ R0_m1, B r ≤ (25 * (z : ℚ) + 6) / (25 * (z : ℚ)) := by
    let Qsub := (QSet hD).erase 3
    let f : ℕ → ℕ := fun r =>
      let s := (QSet hD).filter (fun q => q ∣ r + 1)
      if h : s.Nonempty then s.min' h else 0
    have hf_spec : ∀ r ∈ R0_m1, f r ∈ Qsub ∧ f r ∣ r + 1 ∧ f r ≠ q₂ := by
      intro r hr
      have hrm := (Finset.mem_filter.mp hr).1
      have hnq2 := (Finset.mem_filter.mp hr).2
      have hne : ((QSet hD).filter (fun q => q ∣ r + 1)).Nonempty := by
        have hnot := (Finset.mem_filter.mp hrm).2
        push Not at hnot
        obtain ⟨q, hqQ, hqd⟩ := hnot
        exact ⟨q, Finset.mem_filter.mpr ⟨hqQ, hqd⟩⟩
      dsimp only [f]
      rw [dif_pos hne]
      have hm := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      have hrR := (Finset.mem_filter.mp (Finset.mem_filter.mp hrm).1).1
      have hne3 : f r ≠ 3 := by
        dsimp only [f]; rw [dif_pos hne]
        intro h3; exact hno3R r hrR (h3 ▸ hm.2)
      have hneq2 : f r ≠ q₂ := by
        dsimp only [f]; rw [dif_pos hne]
        intro hq; exact hnq2 (hq ▸ hm.2)
      exact ⟨Finset.mem_erase.mpr ⟨by dsimp only [f] at hne3; rw [dif_pos hne] at hne3; exact hne3, hm.1⟩,
        hm.2, by dsimp only [f] at hneq2; rw [dif_pos hne] at hneq2; exact hneq2⟩
    let Qsub' := Qsub.erase q₂
    have hf_mem' : ∀ r ∈ R0_m1, f r ∈ Qsub' := fun r hr =>
      Finset.mem_erase.mpr ⟨(hf_spec r hr).2.2, (hf_spec r hr).1⟩
    have hf_inj : Set.InjOn f (R0_m1 : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := hf_spec r₁ hr₁
      have h2 := hf_spec r₂ hr₂
      obtain ⟨hqp, hq2, hqz⟩ := hD.prime (f r₁) (Finset.sdiff_subset (Finset.mem_of_mem_erase h1.1))
      exact hD.uniq (f r₁) hqp hq2 hqz r₁
        (RSet_sub hD (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).1).1)
        r₂ (RSet_sub hD (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).1).1)
        h1.2.1 (heq ▸ h2.2.1)
    have hge : ∀ r ∈ R0_m1, 2 * 2 * z * f r - 1 ≤ r := by
      intro r hr
      have hf := hf_spec r hr
      have hrm := (Finset.mem_filter.mp hr).1
      have hnq2 := (Finset.mem_filter.mp hr).2
      obtain ⟨hrR, hzd, _, hqQ⟩ := R0_root_props hD (Finset.mem_filter.mp hrm).1
      have hrP := RSet_sub hD hrR
      obtain ⟨hqp, hq2, hqz⟩ := hD.prime (f r) (Finset.sdiff_subset (Finset.mem_of_mem_erase hf.1))
      by_cases hj2 : 2 ≤ (r + 1).factorization z
      · have hz2d : z ^ 2 ∣ r + 1 := (hD.hz_prime.pow_dvd_iff_le_factorization (Nat.add_one_ne_zero r)).mpr hj2
        have h2d : 2 ∣ r + 1 := by
          rcases (hD.prime r hrP).1.eq_two_or_odd with h2 | hodd
          · exact ((hD.prime r hrP).2.1 h2).elim
          · omega
        have hcop1 : Nat.Coprime 2 (z ^ 2) := (coprime_two_of_prime hD.hz_prime hD.hz2).pow_right 2
        have hcop2 : Nat.Coprime (2 * z ^ 2) (f r) :=
          (coprime_two_of_prime hqp hq2).mul_left
            (((hD.hz_prime.coprime_iff_not_dvd).mpr fun hd =>
              hqz ((Nat.prime_dvd_prime_iff_eq hD.hz_prime hqp).mp hd).symm).pow_left 2)
        have hle := Nat.le_of_dvd (Nat.add_one_pos r)
          (hcop2.mul_dvd_of_dvd_of_dvd (hcop1.mul_dvd_of_dvd_of_dvd h2d hz2d) hf.2.1)
        have h4le : 4 * z * f r ≤ 2 * z ^ 2 * f r :=
          Nat.mul_le_mul_right (f r) (by nlinarith : 4 * z ≤ 2 * z ^ 2)
        have hre : 2 * 2 * z * f r = 4 * z * f r := by ring
        omega
      · have hj1 : (r + 1).factorization z = 1 := by
          have hge1 := (hD.hz_prime.dvd_iff_one_le_factorization (Nat.add_one_ne_zero r)).mp hzd
          omega
        have hodd_mod1 : ∀ q ∈ ((r + 1).primeFactors.erase 2).erase z, q % 3 = 1 := by
          intro q hq
          have hq1 := Finset.mem_erase.mp hq
          have hq2' := Finset.mem_erase.mp hq1.2
          have hqp' := Nat.prime_of_mem_primeFactors hq2'.2
          have hqd' := Nat.dvd_of_mem_primeFactors hq2'.2
          have hqQ' := hqQ q hqp' hq2'.1 hq1.1 hqd'
          have hq_ne3 : q ≠ 3 := fun h3 => hno3R r hrR (h3 ▸ hqd')
          have hq_neq2 : q ≠ q₂ := fun h => hnq2 (h ▸ hqd')
          have hq_ne0 : q % 3 ≠ 0 := by
            intro h0
            rcases hqp'.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3 <;> omega
          have hq_ne2 : q % 3 ≠ 2 := fun h2 =>
            hq_neq2 (hD.mod3 q (Finset.sdiff_subset hqQ') q₂ (Finset.sdiff_subset hq₂Q) h2 hq₂_mod)
          omega
        set D := ∏ q ∈ ((r + 1).primeFactors.erase 2).erase z, q ^ (r + 1).factorization q
        have hD_mod1 : D % 3 = 1 := by
          have : ∀ (T : Finset ℕ), (∀ q ∈ T, q % 3 = 1) →
              (∏ q ∈ T, q ^ (r + 1).factorization q) % 3 = 1 := by
            intro T
            induction T using Finset.induction_on with
            | empty => intro _; simp
            | insert a s ha ih =>
              intro hs
              rw [Finset.prod_insert ha, Nat.mul_mod, Nat.pow_mod, hs a (Finset.mem_insert_self a s),
                ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))]
              norm_num
          exact this _ hodd_mod1
        have h2d : 2 ∣ r + 1 := by
          rcases (hD.prime r hrP).1.eq_two_or_odd with h2 | hodd
          · exact ((hD.prime r hrP).2.1 h2).elim
          · omega
        have h2m : 2 ∈ (r + 1).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, Nat.add_one_ne_zero r⟩
        have hzm : z ∈ (r + 1).primeFactors.erase 2 :=
          Finset.mem_erase.mpr ⟨hD.hz2, Nat.mem_primeFactors.mpr ⟨hD.hz_prime, hzd, Nat.add_one_ne_zero r⟩⟩
        have hr1_eq : r + 1 = 2 ^ (r + 1).factorization 2 * (z * D) := by
          have hself := (prod_primeFactors_pow_self (Nat.add_one_ne_zero r)).symm
          rw [← Finset.insert_erase h2m, Finset.prod_insert (Finset.notMem_erase 2 _),
            ← Finset.insert_erase hzm, Finset.prod_insert (Finset.notMem_erase z _), hj1, pow_one] at hself
          exact hself
        have hzD_mod2 : (z * D) % 3 = 2 := by rw [Nat.mul_mod, hz3, hD_mod1]
        have hke := (k_mod2_of_mod3 (hr_mod1 r hrR) hr1_eq).1 hzD_mod2
        have hkge1 : 1 ≤ (r + 1).factorization 2 :=
          (Nat.prime_two.dvd_iff_one_le_factorization (Nat.add_one_ne_zero r)).mp h2d
        have h4d : 4 ∣ r + 1 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.add_one_ne_zero r)).mpr (by omega : 2 ≤ (r + 1).factorization 2)
        have hcop1 : Nat.Coprime 4 z := (coprime_two_of_prime hD.hz_prime hD.hz2).pow_left 2
        have hcop2 : Nat.Coprime (4 * z) (f r) :=
          ((coprime_two_of_prime hqp hq2).pow_left 2).mul_left
            ((hD.hz_prime.coprime_iff_not_dvd).mpr fun hd =>
              hqz ((Nat.prime_dvd_prime_iff_eq hD.hz_prime hqp).mp hd).symm)
        have hle := Nat.le_of_dvd (Nat.add_one_pos r)
          (hcop2.mul_dvd_of_dvd_of_dvd (hcop1.mul_dvd_of_dvd_of_dvd h4d hzd) hf.2.1)
        have hre : 2 * 2 * z * f r = 4 * z * f r := by ring
        omega
    set k := (7 * z) / 4
    have hk_pos : 1 ≤ k := by have := hD.hz_ge; omega
    have hpow := prod_mixed_pow_le (S := R0_m1) (Qsub := Qsub') (f := f) (c := 2) (z := z) (k := k)
      (by decide) hz4
      (fun q hq => (hD.prime q (Finset.sdiff_subset (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)))).1.two_le)
      hf_mem' hf_inj hge
      (fun q hq => by
        have hqQ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
        obtain ⟨hqp, hq2, _⟩ := hD.prime q (Finset.sdiff_subset hqQ)
        have hq_ne3 : q ≠ 3 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
        have hq_neq2 : q ≠ q₂ := Finset.ne_of_mem_erase hq
        have hq_ne5 : q ≠ 5 := by
          intro h5; subst h5
          exact hq_neq2 (hD.mod3 5 (Finset.sdiff_subset hqQ) q₂ (Finset.sdiff_subset hq₂Q) (by decide) hq₂_mod)
        have hq7 : 7 ≤ q := by
          have := hqp.two_le
          have h4 : q ≠ 4 := fun h => by subst h; norm_num at hqp
          have h6 : q ≠ 6 := fun h => by subst h; norm_num at hqp
          omega
        have hk4 : 4 * k ≤ 7 * z := Nat.mul_div_le (7 * z) 4
        nlinarith)
    have hQsub'_lt : ∏ q ∈ Qsub', (((q : ℚ) + 1) / (q : ℚ)) < 3 / 2 := by
      have hQ_lt2 : ∏ q ∈ QSet hD, (((q : ℚ) + 1) / (q : ℚ)) < 2 := by
        have := rho_Q_lt_two hD
        rwa [rho_eq_prod (S := QSet hD) (fun q hq => (hD.prime q (Finset.sdiff_subset hq)).1.two_le)] at this
      have hsplit3 : ∏ q ∈ QSet hD, (((q : ℚ) + 1) / (q : ℚ)) =
          (4 / 3 : ℚ) * ∏ q ∈ Qsub, (((q : ℚ) + 1) / (q : ℚ)) := by
        dsimp only [Qsub]
        rw [← Finset.mul_prod_erase (QSet hD) (fun q => ((q : ℚ) + 1) / (q : ℚ)) h3Q]
        norm_num
      have hsub_le : ∏ q ∈ Qsub', (((q : ℚ) + 1) / (q : ℚ)) ≤ ∏ q ∈ Qsub, (((q : ℚ) + 1) / (q : ℚ)) := by
        have hq2_in : q₂ ∈ Qsub := Finset.mem_erase.mpr ⟨by omega, hq₂Q⟩
        dsimp only [Qsub']
        rw [← Finset.mul_prod_erase Qsub (fun q => ((q : ℚ) + 1) / (q : ℚ)) hq2_in]
        have hge1 : (1 : ℚ) ≤ ((q₂ : ℚ) + 1) / (q₂ : ℚ) := by
          have : (5 : ℚ) ≤ (q₂ : ℚ) := by exact_mod_cast hq2_ge5
          rw [one_le_div (by linarith)]; linarith
        have hnn : 0 ≤ ∏ q ∈ Qsub.erase q₂, (((q : ℚ) + 1) / (q : ℚ)) :=
          Finset.prod_nonneg fun q hq => by
            have : (2 : ℚ) ≤ (q : ℚ) := by
              exact_mod_cast (hD.prime q (Finset.sdiff_subset (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)))).1.two_le
            positivity
        exact le_mul_of_one_le_left hnn hge1
      linarith
    have h32le : (3 / 2 : ℚ) ≤ ((25 * (z : ℚ) + 6) / (25 * (z : ℚ))) ^ k := by
      have h1 : (25 * (z : ℚ) + 6) / (25 * (z : ℚ)) = 1 + 6 / (25 * (z : ℚ)) := by
        field_simp [show (z : ℚ) ≠ 0 by linarith]
      rw [h1]
      have hbin := binom2_add (show (0 : ℚ) ≤ 6 / (25 * (z : ℚ)) by positivity) k
      have hk_ge : (7 * (z : ℚ) - 3) / 4 ≤ (k : ℚ) := by
        have : 7 * z - 3 ≤ 4 * k := by omega
        have hcast : ((7 * z - 3 : ℕ) : ℚ) ≤ (4 * k : ℕ) := by exact_mod_cast this
        rw [Nat.cast_sub (by have := hD.hz_ge; omega)] at hcast
        push_cast at hcast; linarith
      set x : ℚ := 6 / (25 * (z : ℚ))
      have hkx : (419 / 1000 : ℚ) ≤ (k : ℚ) * x := by
        dsimp only [x]
        rw [mul_div_assoc', le_div_iff₀ (by linarith)]
        linarith
      have hkm1x : (418 / 1000 : ℚ) ≤ ((k : ℚ) - 1) * x := by
        dsimp only [x]
        rw [mul_div_assoc', le_div_iff₀ (by linarith)]
        linarith
      have hsq : (419 / 1000 : ℚ) * (418 / 1000 : ℚ) ≤ ((k : ℚ) * x) * (((k : ℚ) - 1) * x) :=
        mul_le_mul hkx hkm1x (by norm_num) (by linarith)
      have hsq' : ((k : ℚ) * ((k : ℚ) - 1) / 2) * x ^ 2 = ((k : ℚ) * x) * (((k : ℚ) - 1) * x) / 2 := by ring
      linarith
    have hprod_nn : 0 ≤ ∏ r ∈ R0_m1, B r :=
      Finset.prod_nonneg fun r hr =>
        (B_pos (hD.prime r (RSet_sub hD (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1)).1.two_le).le
    exact pow_le_of_pow_le_rat hprod_nn (by positivity) hk_pos (hpow.trans (hQsub'_lt.le.trans h32le))
  have hj2_nn : 0 ≤ ∏ r ∈ R0_j2, B r :=
    Finset.prod_nonneg fun r hr =>
      (B_pos (hD.prime r (RSet_sub hD (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1)).1.two_le).le
  have hq2_nn : 0 ≤ ∏ r ∈ R0_q2, B r :=
    Finset.prod_nonneg fun r hr =>
      (B_pos (hD.prime r (RSet_sub hD (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1)).1.two_le).le
  have hm1_nn : 0 ≤ ∏ r ∈ R0_m1, B r :=
    Finset.prod_nonneg fun r hr =>
      (B_pos (hD.prime r (RSet_sub hD (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1)).1.two_le).le
  have hz2_ge4 : (4 : ℚ) ≤ ((z ^ 2 : ℕ) : ℚ) := by
    have : 4 ≤ z ^ 2 := by nlinarith
    exact_mod_cast this
  have h12 := mul_le_mul hj1_le hj2_le hj2_nn (div_nonneg (by linarith) (by linarith))
  have h123 := mul_le_mul h12 hq2_le hq2_nn (mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith)))
  exact mul_le_mul h123 hm1_le hm1_nn
    (mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith)))
      (div_nonneg (by linarith) (by linarith)))

/- Upper bound z < 39,100,000,000 when t >= 6, z = 2 (mod 3), and 3, q2 in Q -/

private lemma z_lt_bound {n z : ℕ} (hD : H1Data n z)
    (ht6 : 6 ≤ hD.t) (hz3 : z % 3 = 2)
    (h3Q : 3 ∈ QSet hD) (q₂ : ℕ) (hq₂Q : q₂ ∈ QSet hD) (hq₂_mod : q₂ % 3 = 2) :
    z < 39100000000 := by
  by_contra hge
  push Not at hge
  have hThmA := (ThmA.theoremA (QSet hD) (QSet_closed_ThmA hD)).2.1 (rho_Q_lt_two hD)
  rw [rho_eq_prod (S := QSet hD) (fun p hp => (hD.prime p (Finset.sdiff_subset hp)).1.two_le)] at hThmA
  have hQ_lt : ∏ p ∈ QSet hD, (((p : ℚ) + 1) / (p : ℚ)) < 2 - 1 / 17645000000 := by linarith
  have hR_le := rho_R_sharp_le hD hz3 h3Q q₂ hq₂Q hq₂_mod
  have hR_nn : 0 ≤ ∏ p ∈ RSet hD, (((p : ℚ) + 1) / (p : ℚ)) :=
    Finset.prod_nonneg fun p hp => by
      have : (2 : ℚ) ≤ p := by exact_mod_cast (hD.prime p (RSet_sub hD hp)).1.two_le
      positivity
  have hP_lt : ∏ p ∈ hD.P, (((p : ℚ) + 1) / (p : ℚ)) <
      (2 - 1 / 17645000000) *
      (((3 * (z : ℚ)) / (3 * (z : ℚ) - 2)) *
       ((((z ^ 2 : ℕ) : ℚ) + 2) / (((z ^ 2 : ℕ) : ℚ) - 2)) *
       ((5 * (z : ℚ)) / (5 * (z : ℚ) - 1)) *
       ((25 * (z : ℚ) + 6) / (25 * (z : ℚ)))) := by
    rw [prod_P_eq_Q_mul_R hD]
    have hpos : (0 : ℚ) < 2 - 1 / 17645000000 := by norm_num
    have hR_pos : 0 < ∏ p ∈ RSet hD, (((p : ℚ) + 1) / (p : ℚ)) :=
      Finset.prod_pos fun p hp => by
        have : (2 : ℚ) ≤ p := by exact_mod_cast (hD.prime p (RSet_sub hD hp)).1.two_le
        positivity
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hQ_lt hR_pos) (mul_le_mul_of_nonneg_left hR_le hpos.le)
  have ha64 : 64 ≤ hD.a := by
    have h2t : 64 ≤ 2 ^ hD.t := by
      calc 64 = 2 ^ 6 := by decide
        _ ≤ 2 ^ hD.t := Nat.pow_le_pow_right (by decide) ht6
    have hm1 : 1 ≤ hD.m := by have := hD.hm_odd; omega
    have := hD.ha_tm
    nlinarith
  have h2a_ge : (((2 ^ 64 : ℕ) : ℚ) / ((2 ^ 64 + 1 : ℕ) : ℚ)) ≤
      (((2 ^ hD.a : ℕ) : ℚ) / ((2 ^ hD.a + 1 : ℕ) : ℚ)) := by
    have hpow : (2 ^ 64 : ℕ) ≤ 2 ^ hD.a := Nat.pow_le_pow_right (by decide) ha64
    have hq : ((2 ^ 64 : ℕ) : ℚ) ≤ ((2 ^ hD.a : ℕ) : ℚ) := by exact_mod_cast hpow
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hze_ge : (((z ^ 2 : ℕ) : ℚ) / ((z ^ 2 + 1 : ℕ) : ℚ)) ≤
      (((z ^ hD.e : ℕ) : ℚ) / ((z ^ hD.e + 1 : ℕ) : ℚ)) := by
    have hpow : z ^ 2 ≤ z ^ hD.e := Nat.pow_le_pow_right hD.hz_prime.pos hD.he_ge2
    have hq : ((z ^ 2 : ℕ) : ℚ) ≤ ((z ^ hD.e : ℕ) : ℚ) := by exact_mod_cast hpow
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hP_ge : 2 * (((2 ^ 64 : ℕ) : ℚ) / ((2 ^ 64 + 1 : ℕ) : ℚ)) *
      (((z ^ 2 : ℕ) : ℚ) / ((z ^ 2 + 1 : ℕ) : ℚ)) ≤
      ∏ p ∈ hD.P, (((p : ℚ) + 1) / (p : ℚ)) := by
    rw [hD.prod_eq]
    have h1 : (0 : ℚ) ≤ 2 * (((2 ^ 64 : ℕ) : ℚ) / ((2 ^ 64 + 1 : ℕ) : ℚ)) := by positivity
    have h2 : (0 : ℚ) ≤ ((z ^ hD.e : ℕ) : ℚ) / ((z ^ hD.e + 1 : ℕ) : ℚ) := by positivity
    exact (mul_le_mul_of_nonneg_left hze_ge h1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2a_ge (by norm_num)) h2)
  set Z0 : ℚ := 39100000000
  have hzq : Z0 ≤ (z : ℚ) := by dsimp only [Z0]; exact_mod_cast hge
  have hzsq_ge : Z0 ^ 2 ≤ ((z ^ 2 : ℕ) : ℚ) := by
    rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by dsimp only [Z0]; norm_num) hzq 2
  have h1 : (3 * (z : ℚ)) / (3 * (z : ℚ) - 2) ≤ (3 * Z0) / (3 * Z0 - 2) := by
    dsimp only [Z0] at hzq ⊢
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h2 : (((z ^ 2 : ℕ) : ℚ) + 2) / (((z ^ 2 : ℕ) : ℚ) - 2) ≤ (Z0 ^ 2 + 2) / (Z0 ^ 2 - 2) := by
    dsimp only [Z0] at hzsq_ge ⊢
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h3 : (5 * (z : ℚ)) / (5 * (z : ℚ) - 1) ≤ (5 * Z0) / (5 * Z0 - 1) := by
    dsimp only [Z0] at hzq ⊢
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h4 : (25 * (z : ℚ) + 6) / (25 * (z : ℚ)) ≤ (25 * Z0 + 6) / (25 * Z0) := by
    dsimp only [Z0] at hzq ⊢
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h5 : Z0 ^ 2 / (Z0 ^ 2 + 1) ≤ ((z ^ 2 : ℕ) : ℚ) / ((z ^ 2 + 1 : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_one]
    dsimp only [Z0] at hzsq_ge ⊢
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  have hRHS_le : ((3 * (z : ℚ)) / (3 * (z : ℚ) - 2)) *
      ((((z ^ 2 : ℕ) : ℚ) + 2) / (((z ^ 2 : ℕ) : ℚ) - 2)) *
      ((5 * (z : ℚ)) / (5 * (z : ℚ) - 1)) *
      ((25 * (z : ℚ) + 6) / (25 * (z : ℚ))) ≤
      ((3 * Z0) / (3 * Z0 - 2)) * ((Z0 ^ 2 + 2) / (Z0 ^ 2 - 2)) *
      ((5 * Z0) / (5 * Z0 - 1)) * ((25 * Z0 + 6) / (25 * Z0)) := by
    have ha : 0 ≤ (((z ^ 2 : ℕ) : ℚ) + 2) / (((z ^ 2 : ℕ) : ℚ) - 2) := by
      dsimp only [Z0] at hzsq_ge; exact div_nonneg (by linarith) (by linarith)
    have hb : 0 ≤ (5 * (z : ℚ)) / (5 * (z : ℚ) - 1) := by
      dsimp only [Z0] at hzq; exact div_nonneg (by linarith) (by linarith)
    have hc : 0 ≤ (25 * (z : ℚ) + 6) / (25 * (z : ℚ)) := by
      dsimp only [Z0] at hzq; exact div_nonneg (by linarith) (by linarith)
    have hp1 : 0 ≤ (3 * Z0) / (3 * Z0 - 2) := by dsimp only [Z0]; norm_num
    have hp2 : 0 ≤ (Z0 ^ 2 + 2) / (Z0 ^ 2 - 2) := by dsimp only [Z0]; norm_num
    have hp3 : 0 ≤ (5 * Z0) / (5 * Z0 - 1) := by dsimp only [Z0]; norm_num
    exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 ha hp1) h3 hb (mul_nonneg hp1 hp2)) h4 hc
      (mul_nonneg (mul_nonneg hp1 hp2) hp3)
  have hLHS_ge : 2 * (((2 ^ 64 : ℕ) : ℚ) / ((2 ^ 64 + 1 : ℕ) : ℚ)) * (Z0 ^ 2 / (Z0 ^ 2 + 1)) ≤
      2 * (((2 ^ 64 : ℕ) : ℚ) / ((2 ^ 64 + 1 : ℕ) : ℚ)) *
        (((z ^ 2 : ℕ) : ℚ) / ((z ^ 2 + 1 : ℕ) : ℚ)) :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  have hnum : (2 - 1 / 17645000000 : ℚ) *
      (((3 * Z0) / (3 * Z0 - 2)) * ((Z0 ^ 2 + 2) / (Z0 ^ 2 - 2)) *
       ((5 * Z0) / (5 * Z0 - 1)) * ((25 * Z0 + 6) / (25 * Z0))) <
      2 * (((2 ^ 64 : ℕ) : ℚ) / ((2 ^ 64 + 1 : ℕ) : ℚ)) * (Z0 ^ 2 / (Z0 ^ 2 + 1)) := by
    have h64 : ((2 ^ 64 : ℕ) : ℚ) = 18446744073709551616 := by norm_num
    have h64p : ((2 ^ 64 + 1 : ℕ) : ℚ) = 18446744073709551617 := by norm_num
    rw [h64, h64p]
    dsimp only [Z0]
    have hrew1 : (2 - 1 / 17645000000 : ℚ) = (35289999999 : ℚ) / 17645000000 := by norm_num
    have hrew2 : (3 * (39100000000 : ℚ)) / (3 * 39100000000 - 2) = 117300000000 / 117299999998 := by norm_num
    have hrew3 : ((39100000000 : ℚ) ^ 2 + 2) / ((39100000000 : ℚ) ^ 2 - 2) = 1528810000000000000002 / 1528809999999999999998 := by norm_num
    have hrew4 : (5 * (39100000000 : ℚ)) / (5 * 39100000000 - 1) = 195500000000 / 195499999999 := by norm_num
    have hrew5 : (25 * (39100000000 : ℚ) + 6) / (25 * 39100000000) = 977500000006 / 977500000000 := by norm_num
    have hrew6 : ((39100000000 : ℚ) ^ 2) / ((39100000000 : ℚ) ^ 2 + 1) = 1528810000000000000000 / 1528810000000000000001 := by norm_num
    rw [hrew1, hrew2, hrew3, hrew4, hrew5, hrew6]
    have hnat : (35289999999 * 117300000000 * 1528810000000000000002 * 195500000000 * 977500000006 *
        (18446744073709551617 * 1528810000000000000001) : ℕ) <
        (2 * 18446744073709551616 * 1528810000000000000000 *
        (17645000000 * 117299999998 * 1528809999999999999998 * 195499999999 * 977500000000) : ℕ) := by decide
    have hq : ((35289999999 * 117300000000 * 1528810000000000000002 * 195500000000 * 977500000006 *
        (18446744073709551617 * 1528810000000000000001) : ℕ) : ℚ) <
        ((2 * 18446744073709551616 * 1528810000000000000000 *
        (17645000000 * 117299999998 * 1528809999999999999998 * 195499999999 * 977500000000) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast at hq
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
      mul_div_assoc' (2 : ℚ), div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hfinal := lt_of_le_of_lt (hLHS_ge.trans hP_ge) (lt_of_lt_of_le hP_lt
    (mul_le_mul_of_nonneg_left hRHS_le (by norm_num)))
  linarith

/- Section 4: Closed 1 (mod 3) prime configurations and elimination of t = 0, 1, 2 and non-z factors -/

private structure Closed1Mod3 (S : Finset ℕ) : Prop where
  prime : ∀ p ∈ S, p.Prime ∧ p % 3 = 1
  closed : ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → q ∈ S
  sqfree : ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ^ 2 ∣ p + 1
  uniq : ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ p₁ ∈ S, ∀ p₂ ∈ S, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂

private lemma mersenne_lt_8191 {r : ℕ} (hrp : r.Prime) (hr3 : r % 3 = 1)
    (hpow : r + 1 = 2 ^ (r + 1).factorization 2) (hlt : r < 8191) :
    r = 7 ∨ r = 31 ∨ r = 127 := by
  have hk_lt : (r + 1).factorization 2 < 13 := by
    by_contra hge
    have : 2 ^ 13 ≤ 2 ^ (r + 1).factorization 2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set k := (r + 1).factorization 2
  have hr_eq : r = 2 ^ k - 1 := by omega
  have hr2 : 2 ≤ r := hrp.two_le
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 by omega) with
    h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h] at hr_eq; norm_num at hr_eq; omega
  · rw [h] at hr_eq; norm_num at hr_eq; omega
  · rw [h] at hr_eq; norm_num at hr_eq; omega
  · left; rw [h] at hr_eq; norm_num at hr_eq; exact hr_eq
  · rw [h] at hr_eq; norm_num at hr_eq; omega
  · right; left; rw [h] at hr_eq; norm_num at hr_eq; exact hr_eq
  · rw [h] at hr_eq; norm_num at hr_eq; omega
  · right; right; rw [h] at hr_eq; norm_num at hr_eq; exact hr_eq
  · rw [h] at hr_eq; norm_num at hr_eq; omega
  · rw [h] at hr_eq; norm_num at hr_eq; rw [hr_eq] at hrp
    rcases hrp.eq_one_or_self_of_dvd 7 (by decide) with h1 | h2 <;> omega
  · rw [h] at hr_eq; norm_num at hr_eq; omega
  · rw [h] at hr_eq; norm_num at hr_eq; rw [hr_eq] at hrp
    rcases hrp.eq_one_or_self_of_dvd 23 (by decide) with h1 | h2 <;> omega
  · rw [h] at hr_eq; norm_num at hr_eq; omega

private lemma closed1Mod3_split {S U Msmall : Finset ℕ} (hS : Closed1Mod3 S)
    (hU : U ⊆ S) (uList : List ℕ) (lb : ℕ → ℕ)
    (huSub : ∀ u ∈ uList, u ∈ U)
    (hUsed : ∀ u ∈ U, (∃ v ∈ U, u ∣ v + 1) ∨ u ∈ uList)
    (hM_ge2 : ∀ m ∈ Msmall, 2 ≤ m)
    (hM_ok : ∀ r ∈ S \ U, r = 7 ∨ r = 31 ∨ r = 127 → r ∈ Msmall)
    (hLB_ge2 : ∀ u ∈ uList, 2 ≤ lb u)
    (hLB_ok : ∀ u ∈ uList, ∀ r ∈ S \ U, (∀ q ∈ S \ U, ¬ q ∣ r + 1) → u ∣ r + 1 → lb u ≤ r) :
    ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) ≤
      (∏ u ∈ U, (((u : ℚ) + 1) / (u : ℚ))) *
      (∏ u ∈ uList.toFinset, B (lb u)) *
      (∏ m ∈ Msmall, B m) * (8192 / 8188 : ℚ) := by
  classical
  let S' := S \ U
  have hsplitU : ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) =
      (∏ u ∈ U, (((u : ℚ) + 1) / (u : ℚ))) * (∏ p ∈ S', (((p : ℚ) + 1) / (p : ℚ))) := by
    rw [mul_comm]; exact (Finset.prod_sdiff hU).symm
  rw [hsplitU, mul_assoc, mul_assoc]
  have hU_nn : 0 ≤ ∏ u ∈ U, (((u : ℚ) + 1) / (u : ℚ)) :=
    Finset.prod_nonneg fun u hu => by
      have : (2 : ℚ) ≤ u := by exact_mod_cast (hS.prime u (hU hu)).1.two_le
      positivity
  refine mul_le_mul_of_nonneg_left ?_ hU_nn
  let gS' : ℕ → ℕ := fun p =>
    let s := S'.filter (fun q => q ∣ p + 1)
    if h : s.Nonempty then s.min' h else 0
  have hgS'_spec : ∀ p : ℕ, (gS' p ∈ S' ∧ gS' p ∣ p + 1) ∨ (gS' p = 0 ∧ ∀ q ∈ S', ¬ q ∣ p + 1) := by
    intro p; dsimp only [gS']; split_ifs with h
    · exact Or.inl (Finset.mem_filter.mp (Finset.min'_mem _ h))
    · exact Or.inr ⟨rfl, fun q hq hqd => h ⟨q, Finset.mem_filter.mpr ⟨hq, hqd⟩⟩⟩
  have hpb : ∏ p ∈ S', (((p : ℚ) + 1) / (p : ℚ)) ≤ ∏ r ∈ S'.filter (fun r => gS' r ∉ S'), B r := by
    refine path_bound gS' S' ?_ ?_ ?_
    · intro p hp; exact (hS.prime p (Finset.mem_sdiff.mp hp).1).1.two_le
    · intro p hp hgp
      have hpS := (Finset.mem_sdiff.mp hp).1
      have h2d : 2 ∣ p + 1 := by
        rcases (hS.prime p hpS).1.eq_two_or_odd with h2 | hodd
        · have := (hS.prime p hpS).2; omega
        · omega
      rcases hgS'_spec p with ⟨h1, h2⟩ | ⟨h0, _⟩
      · have hqp := (hS.prime _ (Finset.mem_sdiff.mp h1).1).1
        have hq2 : gS' p ≠ 2 := by have := (hS.prime _ (Finset.mem_sdiff.mp h1).1).2; omega
        exact Nat.le_of_dvd (Nat.add_one_pos p) ((coprime_two_of_prime hqp hq2).mul_dvd_of_dvd_of_dvd h2d h2)
      · rw [h0] at hgp; exact ((hS.prime 0 (Finset.mem_sdiff.mp hgp).1).1.ne_zero rfl).elim
    · intro p hp p' hp' hgp heq
      rcases hgS'_spec p with ⟨h1, h2⟩ | ⟨h0, _⟩
      · rcases hgS'_spec p' with ⟨_, h2'⟩ | ⟨h0', _⟩
        · have hqp := (hS.prime _ (Finset.mem_sdiff.mp h1).1).1
          have hq2 : gS' p ≠ 2 := by have := (hS.prime _ (Finset.mem_sdiff.mp h1).1).2; omega
          exact hS.uniq (gS' p) hqp hq2 p (Finset.mem_sdiff.mp hp).1 p' (Finset.mem_sdiff.mp hp').1 h2 (heq ▸ h2')
        · rw [h0'] at heq; rw [heq] at hgp
          exact ((hS.prime 0 (Finset.mem_sdiff.mp hgp).1).1.ne_zero rfl).elim
      · rw [h0] at hgp; exact ((hS.prime 0 (Finset.mem_sdiff.mp hgp).1).1.ne_zero rfl).elim
  refine hpb.trans ?_
  let R' := S'.filter (fun r => gS' r ∉ S')
  have hR'_noS' : ∀ r ∈ R', ∀ q ∈ S', ¬ q ∣ r + 1 := by
    intro r hr
    rcases hgS'_spec r with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ((Finset.mem_filter.mp hr).2 h1).elim
    · exact h2
  let R'u := R'.filter (fun r => ∃ u ∈ uList.toFinset, u ∣ r + 1)
  let R'm := R'.filter (fun r => ¬ ∃ u ∈ uList.toFinset, u ∣ r + 1)
  have hsp1 : ∏ r ∈ R', B r = (∏ r ∈ R'u, B r) * (∏ r ∈ R'm, B r) :=
    (Finset.prod_filter_mul_prod_filter_not R' _ B).symm
  rw [hsp1]
  have hRu_le : ∏ r ∈ R'u, B r ≤ ∏ u ∈ uList.toFinset, B (lb u) := by
    let fu : ℕ → ℕ := fun r =>
      let s := uList.toFinset.filter (fun u => u ∣ r + 1)
      if h : s.Nonempty then s.min' h else 0
    have hfu_spec : ∀ r ∈ R'u, fu r ∈ uList.toFinset ∧ fu r ∣ r + 1 := by
      intro r hr
      have hne : (uList.toFinset.filter (fun u => u ∣ r + 1)).Nonempty := by
        obtain ⟨u, hu, hd⟩ := (Finset.mem_filter.mp hr).2
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, hd⟩⟩
      dsimp only [fu]; rw [dif_pos hne]
      exact Finset.mem_filter.mp (Finset.min'_mem _ hne)
    have hfu_inj : Set.InjOn fu (R'u : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := hfu_spec r₁ hr₁
      have h2 := hfu_spec r₂ hr₂
      have huS : fu r₁ ∈ S := hU (huSub _ (List.mem_toFinset.mp h1.1))
      have hup := (hS.prime _ huS).1
      have hu2 : fu r₁ ≠ 2 := by have := (hS.prime _ huS).2; omega
      exact hS.uniq (fu r₁) hup hu2 r₁ (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).1).1
        r₂ (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).1).1 h1.2 (heq ▸ h2.2)
    have h1 : ∏ r ∈ R'u, B r ≤ ∏ r ∈ R'u, B (lb (fu r)) := by
      refine Finset.prod_le_prod (fun r hr =>
        (B_pos (hS.prime r (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1).1.two_le).le) ?_
      intro r hr
      have hfs := hfu_spec r hr
      have hrR' := (Finset.mem_filter.mp hr).1
      have hge := hLB_ok (fu r) (List.mem_toFinset.mp hfs.1) r (Finset.mem_filter.mp hrR').1 (hR'_noS' r hrR') hfs.2
      exact B_anti (hLB_ge2 _ (List.mem_toFinset.mp hfs.1)) hge
    rw [← Finset.prod_image (f := fun u => B (lb u)) hfu_inj] at h1
    have himg_sub : R'u.image fu ⊆ uList.toFinset := by
      intro u hu; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu; exact (hfu_spec r hr).1
    refine h1.trans ?_
    rw [← Finset.prod_sdiff himg_sub]
    have hge1 : 1 ≤ ∏ u ∈ uList.toFinset \ R'u.image fu, B (lb u) :=
      one_le_prod_rat _ _ fun u hu => one_le_B (hLB_ge2 u (List.mem_toFinset.mp (Finset.mem_sdiff.mp hu).1))
    have hnn : 0 ≤ ∏ u ∈ R'u.image fu, B (lb u) :=
      Finset.prod_nonneg fun u hu => (B_pos (hLB_ge2 u (List.mem_toFinset.mp (himg_sub hu)))).le
    exact le_mul_of_one_le_left hnn hge1
  have hRm_pow : ∀ r ∈ R'm, r + 1 = 2 ^ (r + 1).factorization 2 := by
    intro r hr
    have hrR' := (Finset.mem_filter.mp hr).1
    have hrS' := (Finset.mem_filter.mp hrR').1
    have hrS := (Finset.mem_sdiff.mp hrS').1
    have hrNotU := (Finset.mem_sdiff.mp hrS').2
    have hno_u := (Finset.mem_filter.mp hr).2
    have h2d : 2 ∣ r + 1 := by
      rcases (hS.prime r hrS).1.eq_two_or_odd with h2 | hodd
      · have := (hS.prime r hrS).2; omega
      · omega
    have hpf : (r + 1).primeFactors = {2} := by
      ext q
      simp only [Nat.mem_primeFactors, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hqd, _⟩
        by_contra hq2
        have hqS := hS.closed r hrS q hq hq2 hqd
        by_cases hqU : q ∈ U
        · rcases hUsed q hqU with ⟨v, hvU, hqv⟩ | hqL
          · exact hrNotU ((hS.uniq q hq hq2 r hrS v (hU hvU) hqd hqv) ▸ hvU)
          · exact hno_u ⟨q, List.mem_toFinset.mpr hqL, hqd⟩
        · exact hR'_noS' r hrR' q (Finset.mem_sdiff.mpr ⟨hqS, hqU⟩) hqd
      · rintro rfl; exact ⟨Nat.prime_two, h2d, Nat.add_one_ne_zero r⟩
    have hself := (prod_primeFactors_pow_self (Nat.add_one_ne_zero r)).symm
    rw [hpf, Finset.prod_singleton] at hself
    exact hself
  let R'm_sm := R'm.filter (fun r => r < 8191)
  let R'm_lg := R'm.filter (fun r => ¬ r < 8191)
  have hsp2 : ∏ r ∈ R'm, B r = (∏ r ∈ R'm_sm, B r) * (∏ r ∈ R'm_lg, B r) :=
    (Finset.prod_filter_mul_prod_filter_not R'm _ B).symm
  have hRm_sm_le : ∏ r ∈ R'm_sm, B r ≤ ∏ m ∈ Msmall, B m := by
    have hsub : R'm_sm ⊆ Msmall := by
      intro r hr
      have hrRm := (Finset.mem_filter.mp hr).1
      have hlt := (Finset.mem_filter.mp hr).2
      have hrS' := (Finset.mem_filter.mp (Finset.mem_filter.mp hrRm).1).1
      have hrS := (Finset.mem_sdiff.mp hrS').1
      have h3 := mersenne_lt_8191 (hS.prime r hrS).1 (hS.prime r hrS).2 (hRm_pow r hrRm) hlt
      exact hM_ok r hrS' h3
    rw [← Finset.prod_sdiff hsub]
    have hge1 : 1 ≤ ∏ m ∈ Msmall \ R'm_sm, B m :=
      one_le_prod_rat _ _ fun m hm => one_le_B (hM_ge2 m (Finset.mem_sdiff.mp hm).1)
    have hnn : 0 ≤ ∏ r ∈ R'm_sm, B r :=
      Finset.prod_nonneg fun r hr => (B_pos (hM_ge2 r (hsub hr))).le
    exact le_mul_of_one_le_left hnn hge1
  have hRm_lg_le : ∏ r ∈ R'm_lg, B r ≤ (8192 / 8188 : ℚ) := by
    have htb := tail_bound R'm_lg.card R'm_lg 8191 rfl (by decide)
      (fun r hr => by have := (Finset.mem_filter.mp hr).2; omega)
      (fun r hr s hs hlt => by
        have hfr := hRm_pow r (Finset.mem_filter.mp hr).1
        have hfs := hRm_pow s (Finset.mem_filter.mp hs).1
        have hklt : (r + 1).factorization 2 < (s + 1).factorization 2 := by
          by_contra hge
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : (s + 1).factorization 2 ≤ (r + 1).factorization 2)
          omega
        have hpow : 2 * 2 ^ (r + 1).factorization 2 ≤ 2 ^ (s + 1).factorization 2 := by
          calc 2 * 2 ^ (r + 1).factorization 2 = 2 ^ ((r + 1).factorization 2 + 1) := by ring
            _ ≤ 2 ^ (s + 1).factorization 2 := Nat.pow_le_pow_right (by decide) hklt
        omega)
    refine htb.trans_eq (by norm_num)
  have hRm_le : ∏ r ∈ R'm, B r ≤ (∏ m ∈ Msmall, B m) * (8192 / 8188 : ℚ) := by
    rw [hsp2]
    have hlg_nn : 0 ≤ ∏ r ∈ R'm_lg, B r :=
      Finset.prod_nonneg fun r hr => (B_pos (by have := (Finset.mem_filter.mp hr).2; omega)).le
    have hsm_nn : 0 ≤ ∏ m ∈ Msmall, B m :=
      Finset.prod_nonneg fun m hm => (B_pos (hM_ge2 m hm)).le
    exact mul_le_mul hRm_sm_le hRm_lg_le hlg_nn hsm_nn
  have hRm_nn : 0 ≤ ∏ r ∈ R'm, B r :=
    Finset.prod_nonneg fun r hr =>
      (B_pos (hS.prime r (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1).1.two_le).le
  have hRu_nn : 0 ≤ ∏ u ∈ uList.toFinset, B (lb u) :=
    Finset.prod_nonneg fun u hu => (B_pos (hLB_ge2 u (List.mem_toFinset.mp hu))).le
  exact mul_le_mul hRu_le hRm_le hRm_nn hRu_nn

private lemma closed1Mod3_le_base {S : Finset ℕ} (hS : Closed1Mod3 S) :
    ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) ≤ (4 / 3) * (16 / 15) * (64 / 63) * (8192 / 8188) := by
  have h := closed1Mod3_split hS (U := ∅) (Msmall := {7, 31, 127}) (Finset.empty_subset S) [] (fun _ => 2)
    (by simp) (by simp) (by decide)
    (fun r _ hr => by rcases hr with rfl | rfl | rfl <;> decide)
    (by simp) (by simp)
  refine h.trans_eq ?_
  have hM : ∏ m ∈ ({7, 31, 127} : Finset ℕ), B m = (4 / 3) * (16 / 15) * (64 / 63) := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    unfold B; norm_num
  simp only [Finset.prod_empty, List.toFinset_nil, one_mul, hM]

/- Elementary lower bound helper for child of u in Closed1Mod3 -/

private lemma odd_part_div_subset {S U : Finset ℕ} (hS : Closed1Mod3 S) (hU : U ⊆ S)
    {r : ℕ} (hr : r ∈ S \ U) (hnoS' : ∀ q ∈ S \ U, ¬ q ∣ r + 1)
    (uList : List ℕ) (hUsed : ∀ u ∈ U, (∃ v ∈ U, u ∣ v + 1) ∨ u ∈ uList) :
    ∃ D : ℕ, D ∣ uList.prod ∧ r + 1 = 2 ^ (r + 1).factorization 2 * D := by
  classical
  have hrS := (Finset.mem_sdiff.mp hr).1
  have hrNotU := (Finset.mem_sdiff.mp hr).2
  set T := (r + 1).primeFactors.erase 2
  have hT_sub : T ⊆ uList.toFinset := by
    intro q hq
    have hq1 := Finset.mem_erase.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hq1.2
    have hqd := Nat.dvd_of_mem_primeFactors hq1.2
    have hqS := hS.closed r hrS q hqp hq1.1 hqd
    by_cases hqU : q ∈ U
    · rcases hUsed q hqU with ⟨v, hvU, hqv⟩ | hqL
      · exact (hrNotU ((hS.uniq q hqp hq1.1 r hrS v (hU hvU) hqd hqv) ▸ hvU)).elim
      · exact List.mem_toFinset.mpr hqL
    · exact (hnoS' q (Finset.mem_sdiff.mpr ⟨hqS, hqU⟩) hqd).elim
  have hT_fac1 : ∀ q ∈ T, (r + 1).factorization q = 1 := by
    intro q hq
    have hq1 := Finset.mem_erase.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hq1.2
    have hqd := Nat.dvd_of_mem_primeFactors hq1.2
    have h1 := (hqp.dvd_iff_one_le_factorization (Nat.add_one_ne_zero r)).mp hqd
    have h2 : ¬ 2 ≤ (r + 1).factorization q := fun h =>
      hS.sqfree r hrS q hqp hq1.1 ((hqp.pow_dvd_iff_le_factorization (Nat.add_one_ne_zero r)).mpr h)
    omega
  have h2d : 2 ∣ r + 1 := by
    rcases (hS.prime r hrS).1.eq_two_or_odd with h2 | hodd
    · have := (hS.prime r hrS).2; omega
    · omega
  have h2m : 2 ∈ (r + 1).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, Nat.add_one_ne_zero r⟩
  refine ⟨∏ q ∈ T, q, ?_, ?_⟩
  · have h1 : ∏ q ∈ T, q ∣ ∏ q ∈ uList.toFinset, q := Finset.prod_dvd_prod_of_subset T uList.toFinset id hT_sub
    have h2 : ∏ q ∈ uList.toFinset, q ∣ uList.prod := by
      clear h1 hT_sub hT_fac1 hUsed
      induction uList with
      | nil => simp
      | cons a l ih =>
        rw [List.toFinset_cons, List.prod_cons]
        by_cases ha : a ∈ l.toFinset
        · rw [Finset.insert_eq_of_mem ha]
          exact ih.trans (dvd_mul_left _ _)
        · rw [Finset.prod_insert ha]
          exact mul_dvd_mul_left a ih
    exact h1.trans h2
  · have hself := (prod_primeFactors_pow_self (Nat.add_one_ne_zero r)).symm
    rw [← Finset.insert_erase h2m, Finset.prod_insert (Finset.notMem_erase 2 _)] at hself
    have hTeq : ∏ q ∈ T, q ^ (r + 1).factorization q = ∏ q ∈ T, q :=
      Finset.prod_congr rfl fun q hq => by rw [hT_fac1 q hq, pow_one]
    rw [hTeq] at hself
    exact hself

private def checkNoChild (u prodU bound : ℕ) (excl : List ℕ) : Bool :=
  (List.range bound).all fun r =>
    if r < 7 || r % 3 != 1 || excl.contains r then true
    else if (r + 1) % u != 0 then true
    else
      let rec oddPart (n : ℕ) : ℕ → ℕ
        | 0 => n
        | fuel + 1 => if n % 2 == 0 then oddPart (n / 2) fuel else n
      let d := oddPart (r + 1) 20
      if prodU % d != 0 then true
      else !(checkSmallPrime r)

private lemma oddPart_eq : ∀ (fuel n : ℕ), n < 2 ^ fuel →
    (checkNoChild.oddPart n fuel) ∣ n ∧
    (∀ k D : ℕ, D % 2 = 1 → n = 2 ^ k * D → checkNoChild.oddPart n fuel = D) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    refine ⟨dvd_rfl, fun k D hD heq => ?_⟩
    have : 1 ≤ 2 ^ k * D := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    omega
  | succ fuel ih =>
    intro n hn
    unfold checkNoChild.oddPart
    split_ifs with hev
    · have h2 : n % 2 = 0 := by simpa using hev
      have hlt : n / 2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
      obtain ⟨hd1, hd2⟩ := ih (n / 2) hlt
      refine ⟨hd1.trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h2)), fun k D hD heq => ?_⟩
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this; simp at heq; omega
      have hdiv : n / 2 = 2 ^ (k - 1) * D := by
        have h1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        rw [h1, mul_assoc] at heq
        omega
      exact hd2 (k - 1) D hD hdiv
    · have hodd : n % 2 = 1 := by simp at hev; omega
      refine ⟨dvd_rfl, fun k D hD heq => ?_⟩
      have hk0 : k = 0 := by
        by_contra hk
        have h2d : 2 ∣ 2 ^ k := dvd_pow_self 2 hk
        have : 2 ∣ n := h2d.trans ⟨D, heq⟩
        omega
      subst hk0; simpa using heq

private lemma checkNoChild_sound {u prodU bound : ℕ} {excl : List ℕ}
    (hb : bound < 2 ^ 20) (hchk : checkNoChild u prodU bound excl = true)
    {r : ℕ} (hrp : r.Prime) (hr3 : r % 3 = 1) (hnotEx : r ∉ excl)
    (hu : u ∣ r + 1) {D : ℕ} (hDodd : D % 2 = 1) (hDdvd : D ∣ prodU)
    (heq : r + 1 = 2 ^ (r + 1).factorization 2 * D) : bound ≤ r := by
  by_contra hlt
  push Not at hlt
  have hall := List.all_eq_true.mp hchk r (List.mem_range.mpr hlt)
  have hr7 : 7 ≤ r := by
    have := hrp.two_le
    have h4 : r ≠ 4 := fun h => by subst h; norm_num at hrp
    omega
  have h1 : (r < 7 || r % 3 != 1 || excl.contains r) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
    refine ⟨⟨by omega, hr3⟩, ?_⟩
    rw [← Bool.not_eq_true, List.contains_iff_mem]
    exact hnotEx
  have h2 : ((r + 1) % u != 0) = false := by
    simp [Nat.mod_eq_zero_of_dvd hu]
  have hodd_eq : checkNoChild.oddPart (r + 1) 20 = D :=
    (oddPart_eq 20 (r + 1) (by omega)).2 ((r + 1).factorization 2) D hDodd heq
  have h3 : (prodU % D != 0) = false := by
    simp [Nat.mod_eq_zero_of_dvd hDdvd]
  dsimp only at hall
  rw [h1, if_neg (by decide), h2, if_neg (by decide), hodd_eq, h3, if_neg (by decide)] at hall
  have hsp : checkSmallPrime r = true := by
    unfold checkSmallPrime
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hrp.two_le, fun i hi => ?_⟩
    have hi' := List.mem_range.mp hi
    simp only [bne_iff_ne, ne_eq]
    intro h0
    rcases hrp.eq_one_or_self_of_dvd (i + 2) (Nat.dvd_of_mod_eq_zero h0) with h1' | h2' <;> omega
  simp [hsp] at hall

private lemma odd_prod_of_mem_S {S : Finset ℕ} (hS : Closed1Mod3 S) {l : List ℕ}
    (hl : ∀ u ∈ l, u ∈ S) : l.prod % 2 = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons, Nat.mul_mod]
    have ha : a % 2 = 1 := by
      have haS := hl a List.mem_cons_self
      rcases (hS.prime a haS).1.eq_two_or_odd with h2 | hodd
      · have := (hS.prime a haS).2; omega
      · exact hodd
    rw [ha, ih (fun u hu => hl u (List.mem_cons_of_mem a hu))]

private lemma closed1Mod3_child_lb {S U : Finset ℕ} (hS : Closed1Mod3 S) (hU : U ⊆ S)
    {uList excl : List ℕ} {u bound : ℕ}
    (huSub : ∀ x ∈ uList, x ∈ U)
    (hUsed : ∀ x ∈ U, (∃ v ∈ U, x ∣ v + 1) ∨ x ∈ uList)
    (hExcl : ∀ x ∈ excl, x ∉ S \ U)
    (hb : bound < 2 ^ 20)
    (hchk : checkNoChild u uList.prod bound excl = true) :
    ∀ r ∈ S \ U, (∀ q ∈ S \ U, ¬ q ∣ r + 1) → u ∣ r + 1 → bound ≤ r := by
  intro r hr hnoS' hur
  obtain ⟨D, hDdvd, heq⟩ := odd_part_div_subset hS hU hr hnoS' uList hUsed
  have hprod_odd : uList.prod % 2 = 1 := odd_prod_of_mem_S hS (fun x hx => hU (huSub x hx))
  have hDodd : D % 2 = 1 := by
    rcases hDdvd with ⟨k, hk⟩
    by_contra hDe
    have : 2 ∣ uList.prod := (Nat.dvd_of_mod_eq_zero (by omega)).trans ⟨k, hk⟩
    omega
  have hrS := (Finset.mem_sdiff.mp hr).1
  exact checkNoChild_sound hb hchk (hS.prime r hrS).1 (hS.prime r hrS).2
    (fun h => hExcl r h hr) hur hDodd hDdvd heq

private lemma closed1Mod3_le_14 {S : Finset ℕ} (hS : Closed1Mod3 S) :
    ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) < 14 / 10 := by
  classical
  by_cases h7 : 7 ∈ S
  · by_cases h13 : 13 ∈ S
    · have hU : ({7, 13} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hchk13 : checkNoChild 13 ([13] : List ℕ).prod 103 [] = true := by decide +kernel
      have h := closed1Mod3_split hS hU [13] (fun _ => 103)
        (by simp)
        (fun u hu => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · left; exact ⟨13, by simp, by decide⟩
          · right; simp)
        (by decide : ∀ m ∈ ({31, 127} : Finset ℕ), 2 ≤ m)
        (fun r hr h3 => by
          rcases h3 with rfl | rfl | rfl
          · exact ((Finset.mem_sdiff.mp hr).2 (by simp)).elim
          · decide
          · decide)
        (by simp)
        (fun u hu => by
          simp only [List.mem_singleton] at hu; subst hu
          exact closed1Mod3_child_lb hS hU (by simp)
            (fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · left; exact ⟨13, by simp, by decide⟩
              · right; simp)
            (by simp) (by decide) hchk13)
      refine lt_of_le_of_lt h ?_
      have h1 : ∏ u ∈ ({7, 13} : Finset ℕ), (((u : ℚ) + 1) / (u : ℚ)) = (8 / 7) * (14 / 13) := by
        rw [Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
      have h2 : ∏ m ∈ ({31, 127} : Finset ℕ), B m = (32 / 30) * (128 / 126) := by
        rw [Finset.prod_insert (by decide), Finset.prod_singleton]; unfold B; norm_num
      rw [h1, h2]
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.prod_singleton]
      unfold B; norm_num
    · have hU : ({7} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr h7
      have hchk7 : checkNoChild 7 ([7] : List ℕ).prod 223 [13] = true := by decide +kernel
      have h := closed1Mod3_split hS hU [7] (fun _ => 223)
        (by simp) (fun u hu => Or.inr (by simpa using hu))
        (by decide : ∀ m ∈ ({31, 127} : Finset ℕ), 2 ≤ m)
        (fun r hr h3 => by
          rcases h3 with rfl | rfl | rfl
          · exact ((Finset.mem_sdiff.mp hr).2 (by simp)).elim
          · decide
          · decide)
        (by simp)
        (fun u hu => by
          simp only [List.mem_singleton] at hu; subst hu
          exact closed1Mod3_child_lb hS hU (by simp) (fun x hx => Or.inr (by simpa using hx))
            (fun x hx hx' => by simp at hx; subst hx; exact h13 (Finset.mem_sdiff.mp hx').1)
            (by decide) hchk7)
      refine lt_of_le_of_lt h ?_
      have h2 : ∏ m ∈ ({31, 127} : Finset ℕ), B m = (32 / 30) * (128 / 126) := by
        rw [Finset.prod_insert (by decide), Finset.prod_singleton]; unfold B; norm_num
      rw [h2]
      simp only [Finset.prod_singleton, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      unfold B; norm_num
  · have h := closed1Mod3_split hS (U := ∅) (Msmall := {31, 127}) (Finset.empty_subset S) [] (fun _ => 2)
      (by simp) (by simp) (by decide)
      (fun r hr h3 => by
        rcases h3 with rfl | rfl | rfl
        · exact (h7 (Finset.mem_sdiff.mp hr).1).elim
        · decide
        · decide)
      (by simp) (by simp)
    refine lt_of_le_of_lt h ?_
    have h2 : ∏ m ∈ ({31, 127} : Finset ℕ), B m = (32 / 30) * (128 / 126) := by
      rw [Finset.prod_insert (by decide), Finset.prod_singleton]; unfold B; norm_num
    rw [h2]
    simp only [Finset.prod_empty, List.toFinset_nil, one_mul]
    norm_num

private lemma prod_subset_le {S T : Finset ℕ} (hS : Closed1Mod3 S) (hT : T ⊆ S) :
    ∏ p ∈ T, (((p : ℚ) + 1) / (p : ℚ)) ≤ ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) := by
  rw [← Finset.prod_sdiff hT]
  have hge1 : 1 ≤ ∏ p ∈ S \ T, (((p : ℚ) + 1) / (p : ℚ)) :=
    one_le_prod_rat _ _ fun p hp => by
      have : (2 : ℚ) ≤ p := by exact_mod_cast (hS.prime p (Finset.mem_sdiff.mp hp).1).1.two_le
      rw [one_le_div (by linarith)]; linarith
  have hnn : 0 ≤ ∏ p ∈ T, (((p : ℚ) + 1) / (p : ℚ)) :=
    Finset.prod_nonneg fun p hp => by
      have : (2 : ℚ) ≤ p := by exact_mod_cast (hS.prime p (hT hp)).1.two_le
      positivity
  exact le_mul_of_one_le_left hnn hge1

private lemma closed1Mod3_gap_t1 {S : Finset ℕ} (hS : Closed1Mod3 S)
    (hlt : ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) < 5 / 4) :
    ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) < 1247 / 1000 := by
  classical
  by_cases h7 : 7 ∈ S
  · by_cases h13 : 13 ∈ S
    · by_cases h31 : 31 ∈ S
      · exfalso
        have hsub : ({7, 13, 31} : Finset ℕ) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hge := prod_subset_le hS hsub
        have hval : ∏ p ∈ ({7, 13, 31} : Finset ℕ), (((p : ℚ) + 1) / (p : ℚ)) = (8 / 7) * (14 / 13) * (32 / 31) := by
          rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
        linarith
      · by_cases h103 : 103 ∈ S
        · by_cases h127 : 127 ∈ S
          · exfalso
            have hsub : ({7, 13, 103, 127} : Finset ℕ) ⊆ S := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl <;> assumption
            have hge := prod_subset_le hS hsub
            have hval : ∏ p ∈ ({7, 13, 103, 127} : Finset ℕ), (((p : ℚ) + 1) / (p : ℚ)) =
                (8 / 7) * (14 / 13) * (104 / 103) * (128 / 127) := by
              rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
            linarith
          · have hU : ({7, 13, 103} : Finset ℕ) ⊆ S := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have hchk103 : checkNoChild 103 ([103] : List ℕ).prod 823 [] = true := by decide +kernel
            have h := closed1Mod3_split hS hU [103] (fun _ => 823)
              (by simp)
              (fun u hu => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl | rfl
                · left; exact ⟨13, by simp, by decide⟩
                · left; exact ⟨103, by simp, by decide⟩
                · right; simp)
              (by simp : ∀ m ∈ (∅ : Finset ℕ), 2 ≤ m)
              (fun r hr h3 => by
                rcases h3 with rfl | rfl | rfl
                · exact ((Finset.mem_sdiff.mp hr).2 (by simp)).elim
                · exact (h31 (Finset.mem_sdiff.mp hr).1).elim
                · exact (h127 (Finset.mem_sdiff.mp hr).1).elim)
              (by simp)
              (fun u hu => by
                simp only [List.mem_singleton] at hu; subst hu
                exact closed1Mod3_child_lb hS hU (by simp)
                  (fun x hx => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl
                    · left; exact ⟨13, by simp, by decide⟩
                    · left; exact ⟨103, by simp, by decide⟩
                    · right; simp)
                  (by simp) (by decide) hchk103)
            refine lt_of_le_of_lt h ?_
            have h1 : ∏ u ∈ ({7, 13, 103} : Finset ℕ), (((u : ℚ) + 1) / (u : ℚ)) =
                (8 / 7) * (14 / 13) * (104 / 103) := by
              rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
            rw [h1]
            simp only [Finset.prod_empty, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              Finset.prod_singleton, mul_one]
            unfold B; norm_num
        · by_cases h127 : 127 ∈ S
          · have hU : ({7, 13, 127} : Finset ℕ) ⊆ S := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have hchk13 : checkNoChild 13 ([13, 127] : List ℕ).prod 1663 [103] = true := by decide +kernel
            have hchk127 : checkNoChild 127 ([13, 127] : List ℕ).prod 3301 [103] = true := by decide +kernel
            have h := closed1Mod3_split hS hU [13, 127] (fun u => if u = 13 then 1663 else 3301)
              (by simp)
              (fun u hu => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl | rfl
                · left; exact ⟨13, by simp, by decide⟩
                · right; simp
                · right; simp)
              (by simp : ∀ m ∈ (∅ : Finset ℕ), 2 ≤ m)
              (fun r hr h3 => by
                rcases h3 with rfl | rfl | rfl
                · exact ((Finset.mem_sdiff.mp hr).2 (by simp)).elim
                · exact (h31 (Finset.mem_sdiff.mp hr).1).elim
                · exact ((Finset.mem_sdiff.mp hr).2 (by simp)).elim)
              (fun u hu => by simp at hu; rcases hu with rfl | rfl <;> decide)
              (fun u hu => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                have hUsed' : ∀ x ∈ ({7, 13, 127} : Finset ℕ), (∃ v ∈ ({7, 13, 127} : Finset ℕ), x ∣ v + 1) ∨ x ∈ [13, 127] := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl
                  · left; exact ⟨13, by simp, by decide⟩
                  · right; simp
                  · right; simp
                have hExcl' : ∀ x ∈ ([103] : List ℕ), x ∉ S \ {7, 13, 127} := fun x hx hx' => by
                  simp at hx; subst hx; exact h103 (Finset.mem_sdiff.mp hx').1
                rcases hu with rfl | rfl
                · simpa using closed1Mod3_child_lb hS hU (by simp) hUsed' hExcl' (by decide) hchk13
                · simpa using closed1Mod3_child_lb hS hU (by simp) hUsed' hExcl' (by decide) hchk127)
            refine lt_of_le_of_lt h ?_
            have h1 : ∏ u ∈ ({7, 13, 127} : Finset ℕ), (((u : ℚ) + 1) / (u : ℚ)) =
                (8 / 7) * (14 / 13) * (128 / 127) := by
              rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
            have h2 : ∏ u ∈ ([13, 127] : List ℕ).toFinset, B (if u = 13 then 1663 else 3301) =
                B 1663 * B 3301 := by
              simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
              rw [Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
            rw [h1, h2]
            simp only [Finset.prod_empty, mul_one]
            unfold B; norm_num
          · have hU : ({7, 13} : Finset ℕ) ⊆ S := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hchk13 : checkNoChild 13 ([13] : List ℕ).prod 1663 [103] = true := by decide +kernel
            have h := closed1Mod3_split hS hU [13] (fun _ => 1663)
              (by simp)
              (fun u hu => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl
                · left; exact ⟨13, by simp, by decide⟩
                · right; simp)
              (by simp : ∀ m ∈ (∅ : Finset ℕ), 2 ≤ m)
              (fun r hr h3 => by
                rcases h3 with rfl | rfl | rfl
                · exact ((Finset.mem_sdiff.mp hr).2 (by simp)).elim
                · exact (h31 (Finset.mem_sdiff.mp hr).1).elim
                · exact (h127 (Finset.mem_sdiff.mp hr).1).elim)
              (by simp)
              (fun u hu => by
                simp only [List.mem_singleton] at hu; subst hu
                exact closed1Mod3_child_lb hS hU (by simp)
                  (fun x hx => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · left; exact ⟨13, by simp, by decide⟩
                    · right; simp)
                  (fun x hx hx' => by simp at hx; subst hx; exact h103 (Finset.mem_sdiff.mp hx').1)
                  (by decide) hchk13)
            refine lt_of_le_of_lt h ?_
            have h1 : ∏ u ∈ ({7, 13} : Finset ℕ), (((u : ℚ) + 1) / (u : ℚ)) = (8 / 7) * (14 / 13) := by
              rw [Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
            rw [h1]
            simp only [Finset.prod_empty, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              Finset.prod_singleton, mul_one]
            unfold B; norm_num
    · by_cases h31 : 31 ∈ S
      · by_cases h61 : 61 ∈ S
        · have hU : ({7, 31, 61} : Finset ℕ) ⊆ S := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hchk7 : checkNoChild 7 ([7, 61] : List ℕ).prod 223 [13] = true := by decide +kernel
          have hchk61 : checkNoChild 61 ([7, 61] : List ℕ).prod 487 [13] = true := by decide +kernel
          have h := closed1Mod3_split hS hU [7, 61] (fun u => if u = 7 then 223 else 487)
            (by simp)
            (fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl
              · right; simp
              · left; exact ⟨61, by simp, by decide⟩
              · right; simp)
            (by decide : ∀ m ∈ ({127} : Finset ℕ), 2 ≤ m)
            (fun r hr h3 => by
              rcases h3 with rfl | rfl | rfl
              · exact ((Finset.mem_sdiff.mp hr).2 (by simp)).elim
              · exact ((Finset.mem_sdiff.mp hr).2 (by simp)).elim
              · decide)
            (fun u hu => by simp at hu; rcases hu with rfl | rfl <;> decide)
            (fun u hu => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              have hUsed' : ∀ x ∈ ({7, 31, 61} : Finset ℕ), (∃ v ∈ ({7, 31, 61} : Finset ℕ), x ∣ v + 1) ∨ x ∈ [7, 61] := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl
                · right; simp
                · left; exact ⟨61, by simp, by decide⟩
                · right; simp
              have hExcl' : ∀ x ∈ ([13] : List ℕ), x ∉ S \ {7, 31, 61} := fun x hx hx' => by
                simp at hx; subst hx; exact h13 (Finset.mem_sdiff.mp hx').1
              rcases hu with rfl | rfl
              · simpa using closed1Mod3_child_lb hS hU (by simp) hUsed' hExcl' (by decide) hchk7
              · simpa using closed1Mod3_child_lb hS hU (by simp) hUsed' hExcl' (by decide) hchk61)
          refine lt_of_le_of_lt h ?_
          have h1 : ∏ u ∈ ({7, 31, 61} : Finset ℕ), (((u : ℚ) + 1) / (u : ℚ)) =
              (8 / 7) * (32 / 31) * (62 / 61) := by
            rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
          have h2 : ∏ u ∈ ([7, 61] : List ℕ).toFinset, B (if u = 7 then 223 else 487) =
              B 223 * B 487 := by
            simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
            rw [Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
          rw [h1, h2]
          simp only [Finset.prod_singleton]
          unfold B; norm_num
        · have hU : ({7, 31} : Finset ℕ) ⊆ S := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hchk7 : checkNoChild 7 ([7, 31] : List ℕ).prod 223 [13, 61] = true := by decide +kernel
          have hchk31 : checkNoChild 31 ([7, 31] : List ℕ).prod 433 [13, 61] = true := by decide +kernel
          have h := closed1Mod3_split hS hU [7, 31] (fun u => if u = 7 then 223 else 433)
            (by simp)
            (fun u hu => Or.inr (by simp at hu ⊢; exact hu))
            (by decide : ∀ m ∈ ({127} : Finset ℕ), 2 ≤ m)
            (fun r hr h3 => by
              rcases h3 with rfl | rfl | rfl
              · exact ((Finset.mem_sdiff.mp hr).2 (by simp)).elim
              · exact ((Finset.mem_sdiff.mp hr).2 (by simp)).elim
              · decide)
            (fun u hu => by simp at hu; rcases hu with rfl | rfl <;> decide)
            (fun u hu => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              have hUsed' : ∀ x ∈ ({7, 31} : Finset ℕ), (∃ v ∈ ({7, 31} : Finset ℕ), x ∣ v + 1) ∨ x ∈ [7, 31] :=
                fun x hx => Or.inr (by simp at hx ⊢; exact hx)
              have hExcl' : ∀ x ∈ ([13, 61] : List ℕ), x ∉ S \ {7, 31} := fun x hx hx' => by
                simp at hx; rcases hx with rfl | rfl
                · exact h13 (Finset.mem_sdiff.mp hx').1
                · exact h61 (Finset.mem_sdiff.mp hx').1
              rcases hu with rfl | rfl
              · simpa using closed1Mod3_child_lb hS hU (by simp) hUsed' hExcl' (by decide) hchk7
              · simpa using closed1Mod3_child_lb hS hU (by simp) hUsed' hExcl' (by decide) hchk31)
          refine lt_of_le_of_lt h ?_
          have h1 : ∏ u ∈ ({7, 31} : Finset ℕ), (((u : ℚ) + 1) / (u : ℚ)) = (8 / 7) * (32 / 31) := by
            rw [Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
          have h2 : ∏ u ∈ ([7, 31] : List ℕ).toFinset, B (if u = 7 then 223 else 433) =
              B 223 * B 433 := by
            simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
            rw [Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num
          rw [h1, h2]
          simp only [Finset.prod_singleton]
          unfold B; norm_num
      · have hU : ({7} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr h7
        have hchk7 : checkNoChild 7 ([7] : List ℕ).prod 223 [13] = true := by decide +kernel
        have h := closed1Mod3_split hS hU [7] (fun _ => 223)
          (by simp) (fun u hu => Or.inr (by simpa using hu))
          (by decide : ∀ m ∈ ({127} : Finset ℕ), 2 ≤ m)
          (fun r hr h3 => by
            rcases h3 with rfl | rfl | rfl
            · exact ((Finset.mem_sdiff.mp hr).2 (by simp)).elim
            · exact (h31 (Finset.mem_sdiff.mp hr).1).elim
            · decide)
          (by simp)
          (fun u hu => by
            simp only [List.mem_singleton] at hu; subst hu
            exact closed1Mod3_child_lb hS hU (by simp) (fun x hx => Or.inr (by simpa using hx))
              (fun x hx hx' => by simp at hx; subst hx; exact h13 (Finset.mem_sdiff.mp hx').1)
              (by decide) hchk7)
        refine lt_of_le_of_lt h ?_
        simp only [Finset.prod_singleton, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
        unfold B; norm_num
  · have h := closed1Mod3_split hS (U := ∅) (Msmall := {31, 127}) (Finset.empty_subset S) [] (fun _ => 2)
      (by simp) (by simp) (by decide)
      (fun r hr h3 => by
        rcases h3 with rfl | rfl | rfl
        · exact (h7 (Finset.mem_sdiff.mp hr).1).elim
        · decide
        · decide)
      (by simp) (by simp)
    refine lt_of_le_of_lt h ?_
    have h2 : ∏ m ∈ ({31, 127} : Finset ℕ), B m = (32 / 30) * (128 / 126) := by
      rw [Finset.prod_insert (by decide), Finset.prod_singleton]; unfold B; norm_num
    rw [h2]
    simp only [Finset.prod_empty, List.toFinset_nil, one_mul]
    norm_num

/- Consequences: lower bound on prod P, elimination of t=0,1,2, and unique 2-mod-3 factor of F_t -/

private lemma prod_P_ge_at_1269 {n z : ℕ} (hD : H1Data n z) :
    2 * (1268 / 1269 : ℚ) * ((1269 ^ 2 : ℚ) / (1269 ^ 2 + 1)) ≤
      ∏ p ∈ hD.P, (((p : ℚ) + 1) / (p : ℚ)) := by
  rw [hD.prod_eq]
  have h56 : z ≤ 2 ^ hD.a + 1 := theorem_5_6 hD
  have h2a_ge : (1268 : ℚ) ≤ ((2 ^ hD.a : ℕ) : ℚ) := by
    have : 1268 ≤ 2 ^ hD.a := by have := hD.hz_ge; omega
    exact_mod_cast this
  have h1 : (1268 / 1269 : ℚ) ≤ ((2 ^ hD.a : ℕ) : ℚ) / ((2 ^ hD.a + 1 : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hze_ge : (1269 ^ 2 : ℚ) ≤ ((z ^ hD.e : ℕ) : ℚ) := by
    have h1' : 1269 ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left hD.hz_ge 2
    have h2' : z ^ 2 ≤ z ^ hD.e := Nat.pow_le_pow_right hD.hz_prime.pos hD.he_ge2
    have h3' : 1269 ^ 2 ≤ z ^ hD.e := h1'.trans h2'
    exact_mod_cast h3'
  have h2 : ((1269 ^ 2 : ℚ) / (1269 ^ 2 + 1)) ≤ ((z ^ hD.e : ℕ) : ℚ) / ((z ^ hD.e + 1 : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hpos1 : (0 : ℚ) ≤ 2 * (1268 / 1269 : ℚ) := by norm_num
  have hpos2 : (0 : ℚ) ≤ ((z ^ hD.e : ℕ) : ℚ) / ((z ^ hD.e + 1 : ℕ) : ℚ) := by positivity
  exact (mul_le_mul_of_nonneg_left h2 hpos1).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hpos2)

private lemma rho_R_general_num {n z : ℕ} (hD : H1Data n z) :
    ∏ p ∈ RSet hD, (((p : ℚ) + 1) / (p : ℚ)) ≤ (1271 / 1267 : ℚ) * (1271 / 1269 : ℚ) := by
  refine (rho_R_general_le hD).trans ?_
  have hzq : (1269 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hD.hz_ge
  have h1 : ((z : ℚ) + 2) / ((z : ℚ) - 2) ≤ (1271 / 1267 : ℚ) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h2 : ((z : ℚ) + 2) / (z : ℚ) ≤ (1271 / 1269 : ℚ) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  exact mul_le_mul h1 h2 (div_nonneg (by linarith) (by linarith)) (by norm_num)

private lemma Q_erase3_closed1Mod3 {n z : ℕ} (hD : H1Data n z)
    (hno2 : ∀ p ∈ QSet hD, p % 3 ≠ 2) :
    Closed1Mod3 ((QSet hD).erase 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    have hpQ := Finset.mem_of_mem_erase hp
    have hp3 := Finset.ne_of_mem_erase hp
    obtain ⟨hpp, _, _⟩ := hD.prime p (Finset.sdiff_subset hpQ)
    have hne0 : p % 3 ≠ 0 := fun h0 => by
      rcases hpp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3 <;> omega
    have hne2 := hno2 p hpQ
    exact ⟨hpp, by omega⟩
  · intro p hp q hq hq2 hqd
    have hpQ := Finset.mem_of_mem_erase hp
    have hqQ := QSet_closed_elem hD p hpQ q hq hq2 hqd
    refine Finset.mem_erase.mpr ⟨?_, hqQ⟩
    intro hq3; subst hq3
    have hne2 := hno2 p hpQ
    omega
  · intro p hp q hq hq2 hq2d
    have hpQ := Finset.mem_of_mem_erase hp
    have hqQ := QSet_closed_elem hD p hpQ q hq hq2 ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2d)
    exact hD.sqfree p (Finset.sdiff_subset hpQ) q hq hq2 (hD.prime q (Finset.sdiff_subset hqQ)).2.2 hq2d
  · intro q hq hq2 p₁ hp₁ p₂ hp₂ hd1 hd2
    have hqQ := QSet_closed_elem hD p₁ (Finset.mem_of_mem_erase hp₁) q hq hq2 hd1
    exact hD.uniq q hq hq2 (hD.prime q (Finset.sdiff_subset hqQ)).2.2
      p₁ (Finset.sdiff_subset (Finset.mem_of_mem_erase hp₁))
      p₂ (Finset.sdiff_subset (Finset.mem_of_mem_erase hp₂)) hd1 hd2

private lemma exists_mod3_eq2_in_Q {n z : ℕ} (hD : H1Data n z) :
    ∃ q₂ ∈ QSet hD, q₂ % 3 = 2 := by
  by_contra hno
  push Not at hno
  have hC := Q_erase3_closed1Mod3 hD hno
  have hbase := closed1Mod3_le_base hC
  have hQ_le : ∏ p ∈ QSet hD, (((p : ℚ) + 1) / (p : ℚ)) ≤
      (4 / 3 : ℚ) * ∏ p ∈ (QSet hD).erase 3, (((p : ℚ) + 1) / (p : ℚ)) := by
    by_cases h3 : 3 ∈ QSet hD
    · rw [← Finset.mul_prod_erase (QSet hD) (fun p => ((p : ℚ) + 1) / (p : ℚ)) h3]
      have : (((3 : ℕ) : ℚ) + 1) / (3 : ℕ) = 4 / 3 := by norm_num
      rw [this]
    · rw [Finset.erase_eq_of_notMem h3]
      have hnn : 0 ≤ ∏ p ∈ QSet hD, (((p : ℚ) + 1) / (p : ℚ)) :=
        Finset.prod_nonneg fun p hp => by
          have : (2 : ℚ) ≤ p := by exact_mod_cast (hD.prime p (Finset.sdiff_subset hp)).1.two_le
          positivity
      linarith
  have hR_le := rho_R_general_num hD
  have hP_ge := prod_P_ge_at_1269 hD
  have hR_nn : 0 ≤ ∏ p ∈ RSet hD, (((p : ℚ) + 1) / (p : ℚ)) :=
    Finset.prod_nonneg fun p hp => by
      have : (2 : ℚ) ≤ p := by exact_mod_cast (hD.prime p (RSet_sub hD hp)).1.two_le
      positivity
  have hQ_ub : ∏ p ∈ QSet hD, (((p : ℚ) + 1) / (p : ℚ)) ≤
      (4 / 3) * ((4 / 3) * (16 / 15) * (64 / 63) * (8192 / 8188)) :=
    hQ_le.trans (mul_le_mul_of_nonneg_left hbase (by norm_num))
  have hP_ub : ∏ p ∈ hD.P, (((p : ℚ) + 1) / (p : ℚ)) ≤
      ((4 / 3) * ((4 / 3) * (16 / 15) * (64 / 63) * (8192 / 8188))) * ((1271 / 1267) * (1271 / 1269)) := by
    rw [prod_P_eq_Q_mul_R hD]
    exact mul_le_mul hQ_ub hR_le hR_nn (by norm_num)
  linarith

private lemma leaf_mod3_Q_sub {n z q₀ : ℕ} (hD : H1Data n z)
    (hq₀P : q₀ ∈ hD.P) (hq₀_mod : q₀ % 3 = 2) (hq₀_leaf : q₀ ∣ 2 ^ hD.a + 1) :
    Closed1Mod3 (((QSet hD).erase 3).erase q₀) := by
  have hq₀_ndvd : ∀ p ∈ hD.P, ¬ q₀ ∣ p + 1 := by
    intro p hp hd
    obtain ⟨hq0p, hq02, hq0z⟩ := hD.prime q₀ hq₀P
    refine hD.not_sq_rhs q₀ hq0p hq02 hq0z ?_
    have h1 : q₀ ^ 2 ∣ (2 ^ hD.a + 1) * (p + 1) := by rw [sq]; exact mul_dvd_mul hq₀_leaf hd
    have h2 : (2 ^ hD.a + 1) * (p + 1) ∣ (2 ^ hD.a + 1) * (z ^ hD.e + 1) * ∏ x ∈ hD.P, (x + 1) := by
      have hpd : p + 1 ∣ ∏ x ∈ hD.P, (x + 1) := Finset.dvd_prod_of_mem (fun x => x + 1) hp
      calc (2 ^ hD.a + 1) * (p + 1) ∣ (2 ^ hD.a + 1) * ∏ x ∈ hD.P, (x + 1) := mul_dvd_mul_left _ hpd
        _ ∣ (z ^ hD.e + 1) * ((2 ^ hD.a + 1) * ∏ x ∈ hD.P, (x + 1)) := dvd_mul_left _ _
        _ = (2 ^ hD.a + 1) * (z ^ hD.e + 1) * ∏ x ∈ hD.P, (x + 1) := by ring
    exact h1.trans h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp_neq0 := Finset.ne_of_mem_erase hp
    have hp1 := Finset.mem_of_mem_erase hp
    have hp_ne3 := Finset.ne_of_mem_erase hp1
    have hpQ := Finset.mem_of_mem_erase hp1
    have hpP : p ∈ hD.P := Finset.sdiff_subset hpQ
    obtain ⟨hpp, _, _⟩ := hD.prime p hpP
    have hne0 : p % 3 ≠ 0 := fun h0 => by
      rcases hpp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3 <;> omega
    have hne2 : p % 3 ≠ 2 := fun h2 => hp_neq0 (hD.mod3 p hpP q₀ hq₀P h2 hq₀_mod)
    exact ⟨hpp, by omega⟩
  · intro p hp q hq hq2 hqd
    have hp_neq0 := Finset.ne_of_mem_erase hp
    have hpQ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    have hpP : p ∈ hD.P := Finset.sdiff_subset hpQ
    have hqQ := QSet_closed_elem hD p hpQ q hq hq2 hqd
    have hq_neq0 : q ≠ q₀ := fun heq => hq₀_ndvd p hpP (heq ▸ hqd)
    have hq_ne3 : q ≠ 3 := fun heq => by
      subst heq
      exact hp_neq0 (hD.mod3 p hpP q₀ hq₀P (by omega) hq₀_mod)
    exact Finset.mem_erase.mpr ⟨hq_neq0, Finset.mem_erase.mpr ⟨hq_ne3, hqQ⟩⟩
  · intro p hp q hq hq2 hq2d
    have hpQ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    have hqQ := QSet_closed_elem hD p hpQ q hq hq2 ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2d)
    exact hD.sqfree p (Finset.sdiff_subset hpQ) q hq hq2 (hD.prime q (Finset.sdiff_subset hqQ)).2.2 hq2d
  · intro q hq hq2 p₁ hp₁ p₂ hp₂ hd1 hd2
    have hp₁Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₁)
    have hp₂Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₂)
    have hqQ := QSet_closed_elem hD p₁ hp₁Q q hq hq2 hd1
    exact hD.uniq q hq hq2 (hD.prime q (Finset.sdiff_subset hqQ)).2.2
      p₁ (Finset.sdiff_subset hp₁Q) p₂ (Finset.sdiff_subset hp₂Q) hd1 hd2

private lemma Q_le_split_3_q0 {n z q₀ : ℕ} (hD : H1Data n z) (hq₀_ge2 : 2 ≤ q₀) :
    ∏ p ∈ QSet hD, (((p : ℚ) + 1) / (p : ℚ)) ≤
      (4 / 3 : ℚ) * (((q₀ : ℚ) + 1) / (q₀ : ℚ)) *
        ∏ p ∈ ((QSet hD).erase 3).erase q₀, (((p : ℚ) + 1) / (p : ℚ)) := by
  have h1 : ∏ p ∈ QSet hD, (((p : ℚ) + 1) / (p : ℚ)) ≤
      (4 / 3 : ℚ) * ∏ p ∈ (QSet hD).erase 3, (((p : ℚ) + 1) / (p : ℚ)) := by
    by_cases h3 : 3 ∈ QSet hD
    · rw [← Finset.mul_prod_erase (QSet hD) (fun p => ((p : ℚ) + 1) / (p : ℚ)) h3]
      have : (((3 : ℕ) : ℚ) + 1) / (3 : ℕ) = 4 / 3 := by norm_num
      rw [this]
    · rw [Finset.erase_eq_of_notMem h3]
      have hnn : 0 ≤ ∏ p ∈ QSet hD, (((p : ℚ) + 1) / (p : ℚ)) :=
        Finset.prod_nonneg fun p hp => by
          have : (2 : ℚ) ≤ p := by exact_mod_cast (hD.prime p (Finset.sdiff_subset hp)).1.two_le
          positivity
      linarith
  have h2 : ∏ p ∈ (QSet hD).erase 3, (((p : ℚ) + 1) / (p : ℚ)) ≤
      (((q₀ : ℚ) + 1) / (q₀ : ℚ)) * ∏ p ∈ ((QSet hD).erase 3).erase q₀, (((p : ℚ) + 1) / (p : ℚ)) := by
    by_cases hq : q₀ ∈ (QSet hD).erase 3
    · rw [← Finset.mul_prod_erase ((QSet hD).erase 3) (fun p => ((p : ℚ) + 1) / (p : ℚ)) hq]
    · rw [Finset.erase_eq_of_notMem hq]
      have hge1 : (1 : ℚ) ≤ ((q₀ : ℚ) + 1) / (q₀ : ℚ) := by
        have : (2 : ℚ) ≤ q₀ := by exact_mod_cast hq₀_ge2
        rw [one_le_div (by linarith)]; linarith
      have hnn : 0 ≤ ∏ p ∈ (QSet hD).erase 3, (((p : ℚ) + 1) / (p : ℚ)) :=
        Finset.prod_nonneg fun p hp => by
          have : (2 : ℚ) ≤ p := by exact_mod_cast (hD.prime p (Finset.sdiff_subset (Finset.mem_of_mem_erase hp))).1.two_le
          positivity
      exact le_mul_of_one_le_left hnn hge1
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))

private lemma t_ne_zero {n z : ℕ} (hD : H1Data n z) : hD.t ≠ 0 := by
  intro ht0
  have h3d : 3 ∣ 2 ^ hD.a + 1 := by
    have := fermat_dvd_pow_add_one hD.ha_tm hD.hm_odd
    rw [ht0] at this; exact this
  obtain ⟨q₂, hq₂Q, hq₂_mod⟩ := exists_mod3_eq2_in_Q hD
  refine hD.not_sq_rhs 3 (by norm_num) (by decide) (by have := hD.hz_ge; omega) ?_
  have h1 : 3 ^ 2 ∣ (2 ^ hD.a + 1) * (q₂ + 1) := by rw [sq]; exact mul_dvd_mul h3d (by omega)
  have hq₂P : q₂ ∈ hD.P := Finset.sdiff_subset hq₂Q
  have h2 : (2 ^ hD.a + 1) * (q₂ + 1) ∣ (2 ^ hD.a + 1) * (z ^ hD.e + 1) * ∏ p ∈ hD.P, (p + 1) := by
    have hpd : q₂ + 1 ∣ ∏ p ∈ hD.P, (p + 1) := Finset.dvd_prod_of_mem (fun x => x + 1) hq₂P
    calc (2 ^ hD.a + 1) * (q₂ + 1) ∣ (2 ^ hD.a + 1) * ∏ p ∈ hD.P, (p + 1) := mul_dvd_mul_left _ hpd
      _ ∣ (z ^ hD.e + 1) * ((2 ^ hD.a + 1) * ∏ p ∈ hD.P, (p + 1)) := dvd_mul_left _ _
      _ = (2 ^ hD.a + 1) * (z ^ hD.e + 1) * ∏ p ∈ hD.P, (p + 1) := by ring
  exact h1.trans h2

private lemma t_ne_one {n z : ℕ} (hD : H1Data n z) : hD.t ≠ 1 := by
  intro ht1
  have h5d : 5 ∣ 2 ^ hD.a + 1 := by
    have := fermat_dvd_pow_add_one hD.ha_tm hD.hm_odd
    rw [ht1] at this; exact this
  have h5P : 5 ∈ hD.P :=
    hD.dvd_rhs_mem 5 (by norm_num) (by decide) (by have := hD.hz_ge; omega)
      (h5d.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have h5NotR : 5 ∉ RSet hD := fun h5R => by
    have := RSet_ge hD 5 h5R; have := hD.hz_ge; omega
  have h5Q : 5 ∈ QSet hD := Finset.mem_sdiff.mpr ⟨h5P, h5NotR⟩
  have h3Q : 3 ∈ QSet hD := QSet_closed_elem hD 5 h5Q 3 (by norm_num) (by decide) (by decide)
  have hC := leaf_mod3_Q_sub hD h5P (by decide) h5d
  have hQ1_eq : ((QSet hD).erase 3).erase 5 = QSet hD \ {3, 5} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]; tauto
  have hQ_split : ∏ p ∈ QSet hD, (((p : ℚ) + 1) / (p : ℚ)) =
      (8 / 5 : ℚ) * ∏ p ∈ ((QSet hD).erase 3).erase 5, (((p : ℚ) + 1) / (p : ℚ)) := by
    rw [← Finset.mul_prod_erase (QSet hD) (fun p => ((p : ℚ) + 1) / (p : ℚ)) h3Q,
      ← Finset.mul_prod_erase ((QSet hD).erase 3) (fun p => ((p : ℚ) + 1) / (p : ℚ))
        (Finset.mem_erase.mpr ⟨by decide, h5Q⟩)]
    have h85 : ((((3 : ℕ) : ℚ) + 1) / (3 : ℕ)) * ((((5 : ℕ) : ℚ) + 1) / (5 : ℕ)) = 8 / 5 := by norm_num
    rw [← mul_assoc, h85]
  have hQ_lt2 : ∏ p ∈ QSet hD, (((p : ℚ) + 1) / (p : ℚ)) < 2 := by
    have := rho_Q_lt_two hD
    rwa [rho_eq_prod (S := QSet hD) (fun p hp => (hD.prime p (Finset.sdiff_subset hp)).1.two_le)] at this
  have hQ1_lt54 : ∏ p ∈ ((QSet hD).erase 3).erase 5, (((p : ℚ) + 1) / (p : ℚ)) < 5 / 4 := by linarith
  have hQ1_gap := closed1Mod3_gap_t1 hC hQ1_lt54
  have hno3 : ∀ r ∈ RSet hD, ¬ 3 ∣ r + 1 := fun r hr h3d => by
    have heq := hD.uniq 3 (by norm_num) (by decide) (by have := hD.hz_ge; omega)
      r (RSet_sub hD hr) 5 h5P h3d (by decide)
    exact h5NotR (heq ▸ hr)
  have hno5 : ∀ r ∈ RSet hD, ¬ 5 ∣ r + 1 := fun r hr h5r => by
    refine hD.not_sq_rhs 5 (by norm_num) (by decide) (by have := hD.hz_ge; omega) ?_
    have h1 : 5 ^ 2 ∣ (2 ^ hD.a + 1) * (r + 1) := by rw [sq]; exact mul_dvd_mul h5d h5r
    have hpd : r + 1 ∣ ∏ x ∈ hD.P, (x + 1) := Finset.dvd_prod_of_mem (fun x => x + 1) (RSet_sub hD hr)
    have h2 : (2 ^ hD.a + 1) * (r + 1) ∣ (2 ^ hD.a + 1) * (z ^ hD.e + 1) * ∏ x ∈ hD.P, (x + 1) := by
      calc (2 ^ hD.a + 1) * (r + 1) ∣ (2 ^ hD.a + 1) * ∏ x ∈ hD.P, (x + 1) := mul_dvd_mul_left _ hpd
        _ ∣ (z ^ hD.e + 1) * ((2 ^ hD.a + 1) * ∏ x ∈ hD.P, (x + 1)) := dvd_mul_left _ _
        _ = (2 ^ hD.a + 1) * (z ^ hD.e + 1) * ∏ x ∈ hD.P, (x + 1) := by ring
    exact h1.trans h2
  have hR_le := rho_R_t1_le hD hno3 hno5 (hQ1_eq ▸ hQ1_lt54)
  have hzq : (1269 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hD.hz_ge
  have hzsq : (1269 ^ 2 : ℚ) ≤ ((z ^ 2 : ℕ) : ℚ) := by
    have : 1269 ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left hD.hz_ge 2
    exact_mod_cast this
  have hr1 : (3 * (z : ℚ)) / (3 * (z : ℚ) - 4) ≤ (3 * 1269) / (3 * 1269 - 4) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hr2 : (((z ^ 2 : ℕ) : ℚ) + 2) / (((z ^ 2 : ℕ) : ℚ) - 2) ≤ (1269 ^ 2 + 2) / (1269 ^ 2 - 2) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hr3 : (24 * (z : ℚ) + 7) / (24 * (z : ℚ)) ≤ (24 * 1269 + 7) / (24 * 1269) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hR_num : ∏ p ∈ RSet hD, (((p : ℚ) + 1) / (p : ℚ)) ≤
      ((3 * 1269) / (3 * 1269 - 4)) * ((1269 ^ 2 + 2) / (1269 ^ 2 - 2)) * ((24 * 1269 + 7) / (24 * 1269)) := by
    refine hR_le.trans ?_
    have ha : 0 ≤ (((z ^ 2 : ℕ) : ℚ) + 2) / (((z ^ 2 : ℕ) : ℚ) - 2) := div_nonneg (by linarith) (by linarith)
    have hb : 0 ≤ (24 * (z : ℚ) + 7) / (24 * (z : ℚ)) := div_nonneg (by linarith) (by linarith)
    exact mul_le_mul (mul_le_mul hr1 hr2 ha (by norm_num)) hr3 hb (by norm_num)
  have hR_nn : 0 ≤ ∏ p ∈ RSet hD, (((p : ℚ) + 1) / (p : ℚ)) :=
    Finset.prod_nonneg fun p hp => by
      have : (2 : ℚ) ≤ p := by exact_mod_cast (hD.prime p (RSet_sub hD hp)).1.two_le
      positivity
  have hP_ub : ∏ p ∈ hD.P, (((p : ℚ) + 1) / (p : ℚ)) ≤
      ((8 / 5) * (1247 / 1000)) *
      (((3 * 1269) / (3 * 1269 - 4)) * ((1269 ^ 2 + 2) / (1269 ^ 2 - 2)) * ((24 * 1269 + 7) / (24 * 1269))) := by
    rw [prod_P_eq_Q_mul_R hD]
    exact mul_le_mul (by linarith) hR_num hR_nn (by norm_num)
  have hP_ge := prod_P_ge_at_1269 hD
  linarith

private lemma t_ne_two {n z : ℕ} (hD : H1Data n z) : hD.t ≠ 2 := by
  intro ht2
  have h17d : 17 ∣ 2 ^ hD.a + 1 := by
    have := fermat_dvd_pow_add_one hD.ha_tm hD.hm_odd
    rw [ht2] at this; exact this
  have h17P : 17 ∈ hD.P :=
    hD.dvd_rhs_mem 17 (by norm_num) (by decide) (by have := hD.hz_ge; omega)
      (h17d.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have hC := leaf_mod3_Q_sub hD h17P (by decide) h17d
  have h14 := closed1Mod3_le_14 hC
  have hQ_le := Q_le_split_3_q0 hD (q₀ := 17) (by decide)
  have hR_le := rho_R_general_num hD
  have hR_nn : 0 ≤ ∏ p ∈ RSet hD, (((p : ℚ) + 1) / (p : ℚ)) :=
    Finset.prod_nonneg fun p hp => by
      have : (2 : ℚ) ≤ p := by exact_mod_cast (hD.prime p (RSet_sub hD hp)).1.two_le
      positivity
  have hQ_ub : ∏ p ∈ QSet hD, (((p : ℚ) + 1) / (p : ℚ)) ≤ (4 / 3) * (18 / 17) * (14 / 10) := by
    have : (((17 : ℕ) : ℚ) + 1) / (17 : ℕ) = 18 / 17 := by norm_num
    rw [this] at hQ_le
    nlinarith
  have hP_ub : ∏ p ∈ hD.P, (((p : ℚ) + 1) / (p : ℚ)) ≤
      ((4 / 3) * (18 / 17) * (14 / 10)) * ((1271 / 1267) * (1271 / 1269)) := by
    rw [prod_P_eq_Q_mul_R hD]
    exact mul_le_mul hQ_ub hR_le hR_nn (by norm_num)
  have hP_ge := prod_P_ge_at_1269 hD
  linarith

private lemma fermat_mod3_eq2_eq_z {n z q₀ : ℕ} (hD : H1Data n z) (ht3 : 3 ≤ hD.t)
    (hq₀p : q₀.Prime) (hq₀_dvd : q₀ ∣ fermat hD.t) (hq₀_mod : q₀ % 3 = 2) :
    q₀ = z := by
  by_contra hne
  have hq₀2 : q₀ ≠ 2 := by
    intro h2; subst h2; have := fermat_odd hD.t; omega
  have hq₀_dvd_A : q₀ ∣ 2 ^ hD.a + 1 := hq₀_dvd.trans (fermat_dvd_pow_add_one hD.ha_tm hD.hm_odd)
  have hq₀P : q₀ ∈ hD.P :=
    hD.dvd_rhs_mem q₀ hq₀p hq₀2 hne (hq₀_dvd_A.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have hEL : 2 ^ (hD.t + 2) ∣ q₀ - 1 := euler_lucas (by omega) hq₀p hq₀_dvd
  have h32 : 32 ∣ q₀ - 1 := (Nat.pow_dvd_pow 2 (by omega : 5 ≤ hD.t + 2)).trans hEL
  have hq₀_ge33 : 33 ≤ q₀ := by
    have := Nat.le_of_dvd (by have := hq₀p.two_le; omega) h32
    omega
  have hC := leaf_mod3_Q_sub hD hq₀P hq₀_mod hq₀_dvd_A
  have hbase := closed1Mod3_le_base hC
  have hQ_le := Q_le_split_3_q0 hD (q₀ := q₀) hq₀p.two_le
  have hfrac : ((q₀ : ℚ) + 1) / (q₀ : ℚ) ≤ 34 / 33 := by
    have : (33 : ℚ) ≤ (q₀ : ℚ) := by exact_mod_cast hq₀_ge33
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hQ_ub : ∏ p ∈ QSet hD, (((p : ℚ) + 1) / (p : ℚ)) ≤
      (4 / 3) * (34 / 33) * ((4 / 3) * (16 / 15) * (64 / 63) * (8192 / 8188)) := by
    have hnn : 0 ≤ ∏ p ∈ ((QSet hD).erase 3).erase q₀, (((p : ℚ) + 1) / (p : ℚ)) :=
      Finset.prod_nonneg fun p hp => by
        have : (2 : ℚ) ≤ p := by exact_mod_cast (hC.prime p hp).1.two_le
        positivity
    refine hQ_le.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by norm_num)) hbase hnn (by norm_num)
  have hR_le := rho_R_general_num hD
  have hR_nn : 0 ≤ ∏ p ∈ RSet hD, (((p : ℚ) + 1) / (p : ℚ)) :=
    Finset.prod_nonneg fun p hp => by
      have : (2 : ℚ) ≤ p := by exact_mod_cast (hD.prime p (RSet_sub hD hp)).1.two_le
      positivity
  have hP_ub : ∏ p ∈ hD.P, (((p : ℚ) + 1) / (p : ℚ)) ≤
      ((4 / 3) * (34 / 33) * ((4 / 3) * (16 / 15) * (64 / 63) * (8192 / 8188))) *
      ((1271 / 1267) * (1271 / 1269)) := by
    rw [prod_P_eq_Q_mul_R hD]
    exact mul_le_mul hQ_ub hR_le hR_nn (by norm_num)
  have hP_ge := prod_P_ge_at_1269 hD
  linarith

private lemma z_dvd_fermat_and_mod3 {n z : ℕ} (hD : H1Data n z) (ht3 : 3 ≤ hD.t) :
    z ∣ fermat hD.t ∧ z % 3 = 2 := by
  obtain ⟨q₀, hq₀p, hq₀d, hq₀3⟩ := exists_prime_dvd_mod3_eq2 (fermat_odd hD.t) (fermat_mod_three (by omega))
  have heq := fermat_mod3_eq2_eq_z hD ht3 hq₀p hq₀d hq₀3
  subst heq
  exact ⟨hq₀d, hq₀3⟩

private lemma z_lt_bound_of_t6 {n z : ℕ} (hD : H1Data n z) (ht6 : 6 ≤ hD.t) :
    z < 39100000000 := by
  obtain ⟨_, hz3⟩ := z_dvd_fermat_and_mod3 hD (by omega)
  obtain ⟨q₂, hq₂Q, hq₂_mod⟩ := exists_mod3_eq2_in_Q hD
  have h3Q : 3 ∈ QSet hD := QSet_closed_elem hD q₂ hq₂Q 3 (by norm_num) (by decide) (by omega)
  exact z_lt_bound hD ht6 hz3 h3Q q₂ hq₂Q hq₂_mod

/- Section 5: Elimination of every Fermat index t != 4, 23 -/

private lemma kill_by_large_prime {n z : ℕ} (hD : H1Data n z) (ht6 : 6 ≤ hD.t)
    (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 2)
    (hgt : 39100000000 ≤ p)
    (hdvd : sqPow (hD.t - 6) (18446744073709551616 % p) p = p - 1) : False := by
  have hd : p ∣ fermat hD.t := (fermat_dvd_iff_sqPow ht6 hp.two_le).mpr hdvd
  have heq := fermat_mod3_eq2_eq_z hD (by omega) hp hd hmod
  have hlt := z_lt_bound_of_t6 hD ht6
  omega

private lemma kill_by_coprime_mod3 {n z M₁ M₂ : ℕ} (hD : H1Data n z) (ht6 : 6 ≤ hD.t)
    (hM1_ge2 : 2 ≤ M₁) (hM2_ge2 : 2 ≤ M₂)
    (hM1_odd : M₁ % 2 = 1) (hM2_odd : M₂ % 2 = 1)
    (hM1_3 : M₁ % 3 = 2) (hM2_3 : M₂ % 3 = 2)
    (hcop : Nat.Coprime M₁ M₂)
    (hd1 : sqPow (hD.t - 6) (18446744073709551616 % M₁) M₁ = M₁ - 1)
    (hd2 : sqPow (hD.t - 6) (18446744073709551616 % M₂) M₂ = M₂ - 1) : False := by
  obtain ⟨q₁, hq1p, hq1d, hq13⟩ := exists_prime_dvd_mod3_eq2 hM1_odd hM1_3
  obtain ⟨q₂, hq2p, hq2d, hq23⟩ := exists_prime_dvd_mod3_eq2 hM2_odd hM2_3
  have hF1 : M₁ ∣ fermat hD.t := (fermat_dvd_iff_sqPow ht6 hM1_ge2).mpr hd1
  have hF2 : M₂ ∣ fermat hD.t := (fermat_dvd_iff_sqPow ht6 hM2_ge2).mpr hd2
  have heq1 := fermat_mod3_eq2_eq_z hD (by omega) hq1p (hq1d.trans hF1) hq13
  have heq2 := fermat_mod3_eq2_eq_z hD (by omega) hq2p (hq2d.trans hF2) hq23
  have hzd : z ∣ Nat.gcd M₁ M₂ := Nat.dvd_gcd (heq1 ▸ hq1d) (heq2 ▸ hq2d)
  rw [hcop.gcd_eq_one] at hzd
  exact hD.hz_prime.not_dvd_one hzd

private lemma kill_by_arith {n z : ℕ} (hD : H1Data n z) (ht6 : 6 ≤ hD.t)
    (lo step cnt ex : ℕ)
    (hlo_ge8 : 8 ≤ lo)
    (hstep_eq : step = 3 * 2 ^ (hD.t + 2))
    (hlo_form : 2 ^ (hD.t + 2) ∣ lo - 1 ∧ lo % 3 = 2 ∧ lo < step + 1)
    (hcov : 39100000000 ≤ lo + cnt * step)
    (hchk : checkArith (hD.t - 6) step ex cnt lo = true) :
    z = ex := by
  obtain ⟨hzF, hz3⟩ := z_dvd_fermat_and_mod3 hD (by omega)
  have hlt := z_lt_bound_of_t6 hD ht6
  have hEL : 2 ^ (hD.t + 2) ∣ z - 1 := euler_lucas (by omega) hD.hz_prime hzF
  obtain ⟨k, hk⟩ := hEL
  obtain ⟨k0, hk0⟩ := hlo_form.1
  have hz_eq : z = 2 ^ (hD.t + 2) * k + 1 := by have := hD.hz_ge; omega
  have hlo_eq : lo = 2 ^ (hD.t + 2) * k0 + 1 := by omega
  have hmod_step : z % step = lo % step := by
    have h2mod : (2 ^ (hD.t + 2)) % 3 = 1 ∨ (2 ^ (hD.t + 2)) % 3 = 2 := by
      have hnd : ¬ 3 ∣ 2 ^ (hD.t + 2) := fun hd => by
        have := (Nat.prime_three.dvd_of_dvd_pow hd)
        omega
      omega
    have hk_mod : k % 3 = k0 % 3 := by
      have h1 : (2 ^ (hD.t + 2) * k + 1) % 3 = 2 := by rw [← hz_eq]; exact hz3
      have h2 : (2 ^ (hD.t + 2) * k0 + 1) % 3 = 2 := by rw [← hlo_eq]; exact hlo_form.2.1
      rw [Nat.add_mod, Nat.mul_mod] at h1 h2
      rcases h2mod with hm | hm <;> rw [hm] at h1 h2 <;> omega
    have h1 : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
    have h2 : k0 = 3 * (k0 / 3) + k0 % 3 := (Nat.div_add_mod k0 3).symm
    have hz_rew : z = (2 ^ (hD.t + 2) * (k % 3) + 1) + step * (k / 3) := by
      conv_lhs => rw [hz_eq, h1]
      rw [hstep_eq]; ring
    have hlo_rew : lo = (2 ^ (hD.t + 2) * (k0 % 3) + 1) + step * (k0 / 3) := by
      conv_lhs => rw [hlo_eq, h2]
      rw [hstep_eq]; ring
    rw [hz_rew, hlo_rew, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, hk_mod]
  have hlo_lt_step : lo < step := by
    by_contra hge
    have hlo_eq_step : lo = step := by omega
    have : lo % 3 = 0 := by rw [hlo_eq_step, hstep_eq]; omega
    omega
  have hz_ge_lo : lo ≤ z := by
    have : lo % step = lo := Nat.mod_eq_of_lt hlo_lt_step
    have hle := Nat.mod_le z step
    omega
  have hstep_pos : 0 < step := by rw [hstep_eq]; positivity
  have hdiv : step ∣ z - lo := by
    apply Nat.dvd_of_mod_eq_zero
    have : z % step = lo := by rw [hmod_step, Nat.mod_eq_of_lt hlo_lt_step]
    have hz1 := (Nat.div_add_mod z step).symm
    rw [this] at hz1
    have hsub : z - lo = step * (z / step) := by omega
    rw [hsub, Nat.mul_mod_right]
  obtain ⟨j, hj_eq⟩ := hdiv
  have hz_j : z = lo + j * step := by rw [mul_comm j step]; omega
  have hj_lt : j < cnt := by
    by_contra hge
    have h1 : cnt * step ≤ j * step := Nat.mul_le_mul_right step (by omega)
    have h2 : lo + cnt * step ≤ lo + j * step := Nat.add_le_add_left h1 lo
    rw [← hz_j] at h2
    omega
  have hres := checkArith_sound (hD.t - 6) step ex cnt lo hchk j hj_lt
  dsimp only at hres
  rw [← hz_j] at hres
  have hsq := (fermat_dvd_iff_sqPow ht6 hD.hz_prime.two_le).mp hzF
  have hnd5 : z % 5 ≠ 0 := fun h0 => by
    rcases hD.hz_prime.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h1 | h5 <;>
      have := hD.hz_ge <;> omega
  have hnd7 : z % 7 ≠ 0 := fun h0 => by
    rcases hD.hz_prime.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h0) with h1 | h7 <;>
      have := hD.hz_ge <;> omega
  rcases hres with heq | h5 | h7 | hneq
  · exact heq
  · exact (hnd5 h5).elim
  · exact (hnd7 h7).elim
  · exact (hneq hsq).elim

/- Pratt certificates & kernel-checked Fermat computations -/

private def prattTable : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (2, 0, []),
  (65537, 3, [(16, 2)]),
  (5, 0, []),
  (47, 0, []),
  (373, 0, []),
  (3, 0, []),
  (347, 0, []),
  (16657, 5, [(1, 3), (1, 347), (4, 2)]),
  (166571, 2, [(1, 2), (1, 5), (1, 16657)]),
  (2998279, 3, [(1, 2), (1, 166571), (2, 3)]),
  (67280421310721, 3, [(1, 5), (1, 47), (1, 373), (1, 2998279), (8, 2)]),
  (7, 0, []),
  (449, 0, []),
  (181, 0, []),
  (823, 0, []),
  (52673, 3, [(1, 823), (6, 2)]),
  (1896229, 2, [(1, 52673), (2, 2), (2, 3)]),
  (18533742247, 6, [(1, 2), (1, 181), (1, 1896229), (3, 3)]),
  (116503103764643, 2, [(1, 2), (1, 7), (1, 449), (1, 18533742247)]),
  (59649589127497217, 3, [(1, 116503103764643), (9, 2)]),
  (157, 0, []),
  (719, 0, []),
  (31, 0, []),
  (2791, 6, [(1, 2), (1, 5), (1, 31), (2, 3)]),
  (16747, 2, [(1, 2), (1, 3), (1, 2791)]),
  (3853149761, 6, [(1, 5), (1, 719), (1, 16747), (6, 2)]),
  (1238926361552897, 3, [(1, 157), (1, 3853149761), (11, 2)]),
  (29, 0, []),
  (37, 0, []),
  (41, 0, []),
  (6487031809, 7, [(1, 29), (1, 37), (1, 41), (2, 3), (14, 2)]),
  (43, 0, []),
  (179, 0, []),
  (46335941, 2, [(1, 5), (1, 7), (1, 179), (2, 2), (2, 43)]),
  (92671883, 2, [(1, 2), (1, 46335941)]),
  (11, 0, []),
  (103, 0, []),
  (19, 0, []),
  (1217, 3, [(1, 19), (6, 2)]),
  (752107, 2, [(1, 2), (1, 3), (1, 103), (1, 1217)]),
  (2710954639361, 3, [(1, 5), (1, 11), (1, 752107), (16, 2)]),
  (193, 0, []),
  (1214251009, 7, [(1, 3), (1, 193), (21, 2)]),
  (825753601, 23, [(1, 7), (2, 3), (2, 5), (19, 2)]),
  (17, 0, []),
  (101, 0, []),
  (3653777, 3, [(1, 7), (1, 17), (1, 19), (1, 101), (4, 2)]),
  (1571, 2, [(1, 2), (1, 5), (1, 157)]),
  (2821517, 2, [(1, 449), (1, 1571), (2, 2)]),
  (31065037602817, 5, [(1, 3), (1, 7), (1, 2821517), (19, 2)]),
  (139, 0, []),
  (71, 0, []),
  (2273, 3, [(1, 71), (5, 2)]),
  (4217, 3, [(1, 17), (1, 31), (3, 2)]),
  (231828638827, 3, [(1, 2), (1, 3), (1, 29), (1, 139), (1, 2273), (1, 4217)]),
  (1201, 11, [(1, 3), (2, 5), (4, 2)]),
  (33629, 2, [(1, 7), (1, 1201), (2, 2)]),
  (70525124609, 3, [(1, 33629), (21, 2)])
]

private theorem prattTable_ok : checkPrattTableAux [] prattTable = true := by decide +kernel

private lemma prime_of_mem_prattTable {p : ℕ} (h : (prattTable.any (fun e => e.1 == p)) = true) : p.Prime := by
  rw [List.any_eq_true] at h
  obtain ⟨entry, hmem, heq⟩ := h
  have hp : entry.1 = p := by simpa using heq
  exact hp ▸ checkPrattTableAux_sound prattTable [] (by simp) prattTable_ok entry hmem

private theorem f14_c0 : checkBin14 14 65537 = true := by decide +kernel
private theorem f14_c1 : checkBin14 14 3221291009 = true := by decide +kernel
private theorem f14_c2 : checkBin14 14 6442516481 = true := by decide +kernel
private theorem f14_c3 : checkBin14 14 9663741953 = true := by decide +kernel
private theorem f14_c4 : checkBin14 14 12884967425 = true := by decide +kernel
private theorem f14_c5 : checkBin14 14 16106192897 = true := by decide +kernel
private theorem f14_c6 : checkBin14 14 19327418369 = true := by decide +kernel
private theorem f14_c7 : checkBin14 14 22548643841 = true := by decide +kernel
private theorem f14_c8 : checkBin14 14 25769869313 = true := by decide +kernel
private theorem f14_c9 : checkBin14 14 28991094785 = true := by decide +kernel
private theorem f14_c10 : checkBin14 14 32212320257 = true := by decide +kernel
private theorem f14_c11 : checkBin14 14 35433545729 = true := by decide +kernel
private theorem f14_c12 : checkBin14 14 38654771201 = true := by decide +kernel
private theorem f20_ok : checkArith 14 12582912 0 3108 4194305 = true := by decide +kernel
private theorem f21_ok : checkArith 15 25165824 0 1554 16777217 = true := by decide +kernel
private theorem f22_ok : checkArith 16 50331648 0 777 16777217 = true := by decide +kernel
private theorem f23_ok : checkArith 17 100663296 167772161 389 67108865 = true := by decide +kernel
private theorem f24_ok : checkArith 18 201326592 0 194 67108865 = true := by decide +kernel
private theorem f25_ok : checkArith 19 402653184 0 97 268435457 = true := by decide +kernel
private theorem f26_ok : checkArith 20 805306368 0 49 268435457 = true := by decide +kernel
private theorem f27_ok : checkArith 21 1610612736 0 24 1073741825 = true := by decide +kernel
private theorem f28_ok : checkArith 22 3221225472 0 12 1073741825 = true := by decide +kernel
private theorem f29_ok : checkArith 23 6442450944 0 6 4294967297 = true := by decide +kernel
private theorem f30_ok : checkArith 24 12884901888 0 3 4294967297 = true := by decide +kernel
private theorem f31_ok : checkArith 25 25769803776 0 1 17179869185 = true := by decide +kernel
private theorem f32_ok : checkArith 26 51539607552 0 1 17179869185 = true := by decide +kernel

private lemma kill_t14 {n z : ℕ} (hD : H1Data n z) (ht : hD.t = 14) : False := by
  obtain ⟨hzF, hz3⟩ := z_dvd_fermat_and_mod3 hD (by omega)
  have hlt := z_lt_bound_of_t6 hD (by omega)
  have hEL : 65536 ∣ z - 1 := by
    have h1 := euler_lucas (by omega) hD.hz_prime hzF
    rw [ht] at h1
    have h2 : 2 ^ (14 + 2) = 65536 := by norm_num
    rwa [h2] at h1
  have hsq : sqPow 8 (18446744073709551616 % z) z = z - 1 := by
    have := (fermat_dvd_iff_sqPow (by omega : 6 ≤ hD.t) hD.hz_prime.two_le).mp hzF
    rwa [ht] at this
  have hnd5 : z % 5 ≠ 0 := fun h0 => by
    rcases hD.hz_prime.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h1 | h5 <;>
      have := hD.hz_ge <;> omega
  have hnd7 : z % 7 ≠ 0 := fun h0 => by
    rcases hD.hz_prime.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h0) with h1 | h7 <;>
      have := hD.hz_ge <;> omega
  have hz_ge := hD.hz_ge
  clear hzF ht
  obtain ⟨k, hk⟩ := hEL
  have hz_eq : z = 65536 * k + 1 := by clear hsq hnd5 hnd7 hz3 hlt; omega
  have hk_mod : k % 3 = 1 := by
    have h1 : (65536 * k + 1) % 3 = 2 := by rw [← hz_eq]; exact hz3
    rw [Nat.add_mod, Nat.mul_mod] at h1
    have h2 : 65536 % 3 = 1 := by decide
    rw [h2] at h1
    clear hz_eq hk hsq hnd5 hnd7 hlt hz_ge hz3
    omega
  set m := k / 3
  have hk_m : k = 3 * m + 1 := by
    have := (Nat.div_add_mod k 3).symm
    rw [hk_mod] at this
    exact this
  have hz_m : z = 65537 + m * 196608 := by
    rw [hz_eq, hk_m]; ring
  have hm_lt : m < 13 * 16384 := by
    by_contra hge
    have h1 : 13 * 16384 * 196608 ≤ m * 196608 := Nat.mul_le_mul_right 196608 (by omega)
    have h2 : 65537 + 13 * 16384 * 196608 = 41875996673 := by norm_num
    clear hz_eq hk_m hk hk_mod hsq hnd5 hnd7 hz_ge hz3
    omega
  have huse : ∀ (c lo : ℕ), lo = 65537 + c * 16384 * 196608 → checkBin14 14 lo = true →
      m / 16384 = c → False := by
    intro c lo hlo_eq hc hdiv
    have hlo : c * 16384 ≤ m := by
      have := Nat.div_mul_le_self m 16384
      rw [hdiv] at this; exact this
    have hrem : m - c * 16384 < 2 ^ 14 := by
      have h1 := (Nat.div_add_mod m 16384).symm
      rw [hdiv] at h1
      have h2 := Nat.mod_lt m (by decide : 0 < 16384)
      have h3 : 2 ^ 14 = 16384 := by norm_num
      have h4 : m - c * 16384 = m % 16384 := by
        clear hlo_eq hc hdiv hz_m hz_eq hk hk_m hk_mod hm_lt hsq hnd5 hnd7 hz_ge hz3 hlt hlo h2 h3
        omega
      rw [h4, h3]; exact h2
    have hres := checkBin14_sound 14 lo hc (m - c * 16384) hrem
    have heq : lo + (m - c * 16384) * 196608 = z := by
      rw [hlo_eq, hz_m]
      have : c * 16384 + (m - c * 16384) = m := Nat.add_sub_of_le hlo
      calc 65537 + c * 16384 * 196608 + (m - c * 16384) * 196608
          = 65537 + (c * 16384 + (m - c * 16384)) * 196608 := by ring
        _ = 65537 + m * 196608 := by rw [this]
    dsimp only at hres
    rw [heq] at hres
    rcases hres with h5 | h7 | hne
    · exact hnd5 h5
    · exact hnd7 h7
    · exact hne hsq
  have hcases : m / 16384 = 0 ∨ m / 16384 = 1 ∨ m / 16384 = 2 ∨ m / 16384 = 3 ∨
      m / 16384 = 4 ∨ m / 16384 = 5 ∨ m / 16384 = 6 ∨ m / 16384 = 7 ∨
      m / 16384 = 8 ∨ m / 16384 = 9 ∨ m / 16384 = 10 ∨ m / 16384 = 11 ∨
      m / 16384 = 12 := by
    have hc_lt : m / 16384 < 13 := by
      clear hz_m hz_eq hk_m hk hk_mod hsq hnd5 hnd7 hz_ge hz3 hlt huse
      omega
    clear hz_m hz_eq hk_m hk hk_mod hsq hnd5 hnd7 hz_ge hz3 hlt huse hm_lt
    omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact huse 0 65537 (by norm_num) f14_c0 h
  · exact huse 1 3221291009 (by norm_num) f14_c1 h
  · exact huse 2 6442516481 (by norm_num) f14_c2 h
  · exact huse 3 9663741953 (by norm_num) f14_c3 h
  · exact huse 4 12884967425 (by norm_num) f14_c4 h
  · exact huse 5 16106192897 (by norm_num) f14_c5 h
  · exact huse 6 19327418369 (by norm_num) f14_c6 h
  · exact huse 7 22548643841 (by norm_num) f14_c7 h
  · exact huse 8 25769869313 (by norm_num) f14_c8 h
  · exact huse 9 28991094785 (by norm_num) f14_c9 h
  · exact huse 10 32212320257 (by norm_num) f14_c10 h
  · exact huse 11 35433545729 (by norm_num) f14_c11 h
  · exact huse 12 38654771201 (by norm_num) f14_c12 h

private lemma kill_t10 {n z : ℕ} (hD : H1Data n z) (ht : hD.t = 10) : False := by
  have hp2 : Nat.Prime 6487031809 := prime_of_mem_prattTable (by decide)
  have hr : Nat.Prime 92671883 := prime_of_mem_prattTable (by decide)
  have hd2 : 6487031809 ∣ fermat hD.t := by
    rw [fermat_dvd_iff_sqPow (by omega) (by decide), ht]; decide +kernel
  have h2_nez : 6487031809 ≠ z := by
    obtain ⟨_, hz3⟩ := z_dvd_fermat_and_mod3 hD (by omega)
    intro h; subst h; omega
  have hp2P : 6487031809 ∈ hD.P :=
    hD.dvd_rhs_mem 6487031809 hp2 (by decide) h2_nez
      ((hd2.trans (fermat_dvd_pow_add_one hD.ha_tm hD.hm_odd)).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have h5P : 5 ∈ hD.P := hD.closed 6487031809 hp2P 5 (by norm_num) (by decide) (by have := hD.hz_ge; omega) (by decide)
  have hr_nez : 92671883 ≠ z := by
    intro h; subst h
    obtain ⟨hzF, _⟩ := z_dvd_fermat_and_mod3 hD (by omega)
    have hEL := euler_lucas (by omega) hD.hz_prime hzF
    rw [ht] at hEL
    have h1 : 92671882 % 4096 = 0 := Nat.mod_eq_zero_of_dvd hEL
    norm_num at h1
  have hrP : 92671883 ∈ hD.P := hD.closed 6487031809 hp2P 92671883 hr (by decide) hr_nez (by decide)
  have heq := hD.mod3 5 h5P 92671883 hrP (by decide) (by decide)
  omega

private lemma kill_t15 {n z : ℕ} (hD : H1Data n z) (ht : hD.t = 15) : False := by
  have hp : Nat.Prime 1214251009 := prime_of_mem_prattTable (by decide)
  have hd : 1214251009 ∣ fermat hD.t := by
    rw [fermat_dvd_iff_sqPow (by omega) (by decide), ht]; decide +kernel
  have hnez : 1214251009 ≠ z := by
    obtain ⟨_, hz3⟩ := z_dvd_fermat_and_mod3 hD (by omega)
    intro h; subst h; omega
  have hpP : 1214251009 ∈ hD.P :=
    hD.dvd_rhs_mem 1214251009 hp (by decide) hnez
      ((hd.trans (fermat_dvd_pow_add_one hD.ha_tm hD.hm_odd)).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have h5P : 5 ∈ hD.P := hD.closed 1214251009 hpP 5 (by norm_num) (by decide) (by have := hD.hz_ge; omega) (by decide)
  have h17P : 17 ∈ hD.P := hD.closed 1214251009 hpP 17 (by norm_num) (by decide) (by have := hD.hz_ge; omega) (by decide)
  have heq := hD.mod3 5 h5P 17 h17P (by decide) (by decide)
  omega

private lemma kill_t16 {n z : ℕ} (hD : H1Data n z) (ht : hD.t = 16) : False := by
  have hp : Nat.Prime 825753601 := prime_of_mem_prattTable (by decide)
  have hr : Nat.Prime 3653777 := prime_of_mem_prattTable (by decide)
  have hd : 825753601 ∣ fermat hD.t := by
    rw [fermat_dvd_iff_sqPow (by omega) (by decide), ht]; decide +kernel
  have hnez : 825753601 ≠ z := by
    obtain ⟨_, hz3⟩ := z_dvd_fermat_and_mod3 hD (by omega)
    intro h; subst h; omega
  have hpP : 825753601 ∈ hD.P :=
    hD.dvd_rhs_mem 825753601 hp (by decide) hnez
      ((hd.trans (fermat_dvd_pow_add_one hD.ha_tm hD.hm_odd)).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have h113P : 113 ∈ hD.P := hD.closed 825753601 hpP 113 (by norm_num) (by decide) (by have := hD.hz_ge; omega) (by decide)
  have hr_nez : 3653777 ≠ z := by
    intro h; subst h
    obtain ⟨hzF, _⟩ := z_dvd_fermat_and_mod3 hD (by omega)
    have hEL := euler_lucas (by omega) hD.hz_prime hzF
    rw [ht] at hEL
    have h1 : 3653776 % 262144 = 0 := Nat.mod_eq_zero_of_dvd hEL
    norm_num at h1
  have hrP : 3653777 ∈ hD.P := hD.closed 825753601 hpP 3653777 hr (by decide) hr_nez (by decide)
  have heq := hD.mod3 113 h113P 3653777 hrP (by decide) (by decide)
  omega

private lemma kill_t17 {n z : ℕ} (hD : H1Data n z) (ht : hD.t = 17) : False := by
  have hp : Nat.Prime 31065037602817 := prime_of_mem_prattTable (by decide)
  have hr : Nat.Prime 231828638827 := prime_of_mem_prattTable (by decide)
  have hd : 31065037602817 ∣ fermat hD.t := by
    rw [fermat_dvd_iff_sqPow (by omega) (by decide), ht]; decide +kernel
  have hlt := z_lt_bound_of_t6 hD (by omega)
  have hpP : 31065037602817 ∈ hD.P :=
    hD.dvd_rhs_mem 31065037602817 hp (by decide) (by omega)
      ((hd.trans (fermat_dvd_pow_add_one hD.ha_tm hD.hm_odd)).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have h67P : 67 ∈ hD.P := hD.closed 31065037602817 hpP 67 (by norm_num) (by decide) (by have := hD.hz_ge; omega) (by decide)
  have h17P : 17 ∈ hD.P := hD.closed 67 h67P 17 (by norm_num) (by decide) (by have := hD.hz_ge; omega) (by decide)
  have hrP : 231828638827 ∈ hD.P := hD.closed 31065037602817 hpP 231828638827 hr (by decide) (by omega) (by decide)
  have h23P : 23 ∈ hD.P := hD.closed 231828638827 hrP 23 (by norm_num) (by decide) (by have := hD.hz_ge; omega) (by decide)
  have heq := hD.mod3 17 h17P 23 h23P (by decide) (by decide)
  omega

private lemma kill_t_ge33 {n z : ℕ} (hD : H1Data n z) (ht33 : 33 ≤ hD.t) : False := by
  obtain ⟨hzF, hz3⟩ := z_dvd_fermat_and_mod3 hD (by omega)
  have hlt := z_lt_bound_of_t6 hD (by omega)
  have hEL : 2 ^ (hD.t + 2) ∣ z - 1 := euler_lucas (by omega) hD.hz_prime hzF
  by_cases h33 : hD.t = 33
  · rw [h33] at hEL
    have h235 : 2 ^ (33 + 2) = 34359738368 := by norm_num
    rw [h235] at hEL
    obtain ⟨k, hk⟩ := hEL
    have hz_eq : z = 34359738368 * k + 1 := by
      have := hD.hz_ge
      clear hzF hlt h33 ht33 hz3 h235
      omega
    have hk_ne0 : k ≠ 0 := by
      intro h0; subst h0; have := hD.hz_ge
      clear hzF hlt h33 ht33 hz3 h235 hk
      omega
    have hk_ne1 : k ≠ 1 := by
      intro h1; rw [h1, mul_one] at hz_eq
      clear hzF hlt h33 ht33 h235 hk
      omega
    have hk2 : 2 ≤ k := by clear hz_eq hz3 hlt hk hzF h33 ht33 h235; omega
    have hge2 : 68719476737 ≤ z := by
      have : 34359738368 * 2 ≤ 34359738368 * k := Nat.mul_le_mul_left 34359738368 hk2
      clear hz3 hlt hk hzF h33 ht33 h235 hk_ne0 hk_ne1 hk2
      omega
    clear hz_eq hz3 hk hzF h33 ht33 h235 hk_ne0 hk_ne1 hk2
    omega
  · have ht34 : 34 ≤ hD.t := by clear hzF hz3 hlt hEL; omega
    have hpow : 68719476736 ≤ 2 ^ (hD.t + 2) := by
      calc 68719476736 = 2 ^ 36 := by norm_num
        _ ≤ 2 ^ (hD.t + 2) := Nat.pow_le_pow_right (by decide) (by clear hzF hz3 hlt hEL; omega)
    have hle := Nat.le_of_dvd (by have := hD.hz_ge; clear hzF hz3 hlt hEL hpow; omega) hEL
    clear hzF hz3 hEL h33 ht33 ht34
    omega

private lemma main_cases_ge20 {n z : ℕ} (hD : H1Data n z) (ht20 : 20 ≤ hD.t) :
    z = 167772161 ∧ hD.t = 23 := by
  have ht6 : 6 ≤ hD.t := by omega
  by_cases h20 : hD.t = 20
  · exfalso
    have hz0 := kill_by_arith hD ht6 4194305 12582912 3108 0 (by decide) (by rw [h20]; decide)
      ⟨by rw [h20]; decide, by decide, by decide⟩ (by decide) (by rw [h20]; exact f20_ok)
    have := hD.hz_ge; omega
  by_cases h21 : hD.t = 21
  · exfalso
    have hz0 := kill_by_arith hD ht6 16777217 25165824 1554 0 (by decide) (by rw [h21]; decide)
      ⟨by rw [h21]; decide, by decide, by decide⟩ (by decide) (by rw [h21]; exact f21_ok)
    have := hD.hz_ge; omega
  by_cases h22 : hD.t = 22
  · exfalso
    have hz0 := kill_by_arith hD ht6 16777217 50331648 777 0 (by decide) (by rw [h22]; decide)
      ⟨by rw [h22]; decide, by decide, by decide⟩ (by decide) (by rw [h22]; exact f22_ok)
    have := hD.hz_ge; omega
  by_cases h23 : hD.t = 23
  · have hz_eq := kill_by_arith hD ht6 67108865 100663296 389 167772161 (by decide) (by rw [h23]; decide)
      ⟨by rw [h23]; decide, by decide, by decide⟩ (by decide) (by rw [h23]; exact f23_ok)
    exact ⟨hz_eq, h23⟩
  by_cases h24 : hD.t = 24
  · exfalso
    have hz0 := kill_by_arith hD ht6 67108865 201326592 194 0 (by decide) (by rw [h24]; decide)
      ⟨by rw [h24]; decide, by decide, by decide⟩ (by decide) (by rw [h24]; exact f24_ok)
    have := hD.hz_ge; omega
  by_cases h25 : hD.t = 25
  · exfalso
    have hz0 := kill_by_arith hD ht6 268435457 402653184 97 0 (by decide) (by rw [h25]; decide)
      ⟨by rw [h25]; decide, by decide, by decide⟩ (by decide) (by rw [h25]; exact f25_ok)
    have := hD.hz_ge; omega
  by_cases h26 : hD.t = 26
  · exfalso
    have hz0 := kill_by_arith hD ht6 268435457 805306368 49 0 (by decide) (by rw [h26]; decide)
      ⟨by rw [h26]; decide, by decide, by decide⟩ (by decide) (by rw [h26]; exact f26_ok)
    have := hD.hz_ge; omega
  by_cases h27 : hD.t = 27
  · exfalso
    have hz0 := kill_by_arith hD ht6 1073741825 1610612736 24 0 (by decide) (by rw [h27]; decide)
      ⟨by rw [h27]; decide, by decide, by decide⟩ (by decide) (by rw [h27]; exact f27_ok)
    have := hD.hz_ge; omega
  by_cases h28 : hD.t = 28
  · exfalso
    have hz0 := kill_by_arith hD ht6 1073741825 3221225472 12 0 (by decide) (by rw [h28]; decide)
      ⟨by rw [h28]; decide, by decide, by decide⟩ (by decide) (by rw [h28]; exact f28_ok)
    have := hD.hz_ge; omega
  by_cases h29 : hD.t = 29
  · exfalso
    have hz0 := kill_by_arith hD ht6 4294967297 6442450944 6 0 (by decide) (by rw [h29]; decide)
      ⟨by rw [h29]; decide, by decide, by decide⟩ (by decide) (by rw [h29]; exact f29_ok)
    have := hD.hz_ge; omega
  by_cases h30 : hD.t = 30
  · exfalso
    have hz0 := kill_by_arith hD ht6 4294967297 12884901888 3 0 (by decide) (by rw [h30]; decide)
      ⟨by rw [h30]; decide, by decide, by decide⟩ (by decide) (by rw [h30]; exact f30_ok)
    have := hD.hz_ge; omega
  by_cases h31 : hD.t = 31
  · exfalso
    have hz0 := kill_by_arith hD ht6 17179869185 25769803776 1 0 (by decide) (by rw [h31]; decide)
      ⟨by rw [h31]; decide, by decide, by decide⟩ (by decide) (by rw [h31]; exact f31_ok)
    have := hD.hz_ge; omega
  by_cases h32 : hD.t = 32
  · exfalso
    have hz0 := kill_by_arith hD ht6 17179869185 51539607552 1 0 (by decide) (by rw [h32]; decide)
      ⟨by rw [h32]; decide, by decide, by decide⟩ (by decide) (by rw [h32]; exact f32_ok)
    have := hD.hz_ge; omega
  exact (kill_t_ge33 hD (by omega)).elim

private lemma main_cases {n z : ℕ} (hD : H1Data n z) :
    (z = 65537 ∧ hD.t = 4) ∨ (z = 167772161 ∧ hD.t = 23) := by
  have ht0 := t_ne_zero hD
  have ht1 := t_ne_one hD
  have ht2 := t_ne_two hD
  have ht3 : 3 ≤ hD.t := by omega
  by_cases h3 : hD.t = 3
  · exfalso
    have h257 := fermat_mod3_eq2_eq_z hD ht3 (by norm_num : Nat.Prime 257) (by rw [h3]; decide) (by decide)
    have := hD.hz_ge; omega
  by_cases h4 : hD.t = 4
  · left
    have h65537 : Nat.Prime 65537 := prime_of_mem_prattTable (by decide)
    have hz_eq := fermat_mod3_eq2_eq_z hD ht3 h65537 (by rw [h4]; decide) (by decide)
    exact ⟨hz_eq.symm, h4⟩
  by_cases h5 : hD.t = 5
  · exfalso
    have h641 := fermat_mod3_eq2_eq_z hD ht3 (by norm_num : Nat.Prime 641) (by rw [h5]; decide) (by decide)
    have := hD.hz_ge; omega
  have ht6 : 6 ≤ hD.t := by omega
  by_cases h6 : hD.t = 6
  · exfalso; exact kill_by_large_prime hD ht6 67280421310721 (prime_of_mem_prattTable (by decide)) (by decide) (by decide) (by rw [h6]; decide +kernel)
  by_cases h7 : hD.t = 7
  · exfalso; exact kill_by_large_prime hD ht6 59649589127497217 (prime_of_mem_prattTable (by decide)) (by decide) (by decide) (by rw [h7]; decide +kernel)
  by_cases h8 : hD.t = 8
  · exfalso; exact kill_by_large_prime hD ht6 1238926361552897 (prime_of_mem_prattTable (by decide)) (by decide) (by decide) (by rw [h8]; decide +kernel)
  by_cases h9 : hD.t = 9
  · exfalso
    exact kill_by_coprime_mod3 hD ht6 (M₁ := 2424833)
      (M₂ := 7455602825647884208337395736200454918783366342657)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [h9]; decide +kernel) (by rw [h9]; decide +kernel)
  by_cases h10 : hD.t = 10; · exfalso; exact kill_t10 hD h10
  by_cases h11 : hD.t = 11
  · exfalso
    exact kill_by_coprime_mod3 hD ht6 (M₁ := 974849) (M₂ := 3560841906445833920513)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [h11]; decide +kernel) (by rw [h11]; decide +kernel)
  by_cases h12 : hD.t = 12
  · exfalso
    exact kill_by_coprime_mod3 hD ht6 (M₁ := 114689) (M₂ := 26017793)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [h12]; decide +kernel) (by rw [h12]; decide +kernel)
  by_cases h13 : hD.t = 13
  · exfalso; exact kill_by_large_prime hD ht6 2710954639361 (prime_of_mem_prattTable (by decide)) (by decide) (by decide) (by rw [h13]; decide +kernel)
  by_cases h14 : hD.t = 14; · exfalso; exact kill_t14 hD h14
  by_cases h15 : hD.t = 15; · exfalso; exact kill_t15 hD h15
  by_cases h16 : hD.t = 16; · exfalso; exact kill_t16 hD h16
  by_cases h17 : hD.t = 17; · exfalso; exact kill_t17 hD h17
  by_cases h18 : hD.t = 18
  · exfalso
    exact kill_by_coprime_mod3 hD ht6 (M₁ := 13631489) (M₂ := 81274690703860512587777)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [h18]; decide +kernel) (by rw [h18]; decide +kernel)
  by_cases h19 : hD.t = 19
  · exfalso; exact kill_by_large_prime hD ht6 70525124609 (prime_of_mem_prattTable (by decide)) (by decide) (by decide) (by rw [h19]; decide +kernel)
  exact Or.inr (main_cases_ge20 hD (by omega))

end OMA.P_Erdos1052_erdos_1052_R49_H2_R1_H1

open OMA.P_Erdos1052_erdos_1052_R49_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R49_H2_R1.H1 := by
  intro n z hn hrep hz_ge
  let hD := extract_H1Data hn hrep hz_ge
  have h := main_cases hD
  rw [hD.ht_eq, hD.ha_eq] at h
  exact h
