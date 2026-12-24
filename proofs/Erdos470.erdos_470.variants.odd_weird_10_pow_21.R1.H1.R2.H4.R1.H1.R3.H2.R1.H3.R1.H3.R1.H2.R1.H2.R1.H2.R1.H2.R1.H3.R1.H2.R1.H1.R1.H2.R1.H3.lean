import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @AllInStride
/- A finite branch of Fang's odd weird number bound (https://arxiv.org/abs/2207.12906).
The prime 3 occurs twice, followed by 7, 19, 29 and 31 with positive exponents.
A scaled set of proper divisors covers the needed excess except at four
small even values. Arithmetic constraints exclude those four values. -/

namespace W470

def Bad (n s : ℕ) : Prop :=
  s = 2 * n + 2 ∨ s = 2 * n + 6 ∨ s = 2 * n + 14 ∨ s = 2 * n + 18

def geo (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => geo p j * p + 1

def number (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun x => x.1 ^ x.2).prod

def total (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun x => geo x.1 x.2).prod

private theorem geo_pos (p e : ℕ) : 0 < geo p e := by
  cases e <;> simp [geo]

private theorem pow_pos_of {p e : ℕ} (hp : 0 < p) : 0 < p ^ e := by
  positivity

private theorem geo_ge_pow {p e : ℕ} (_hp : 0 < p) : p ^ e ≤ geo p e := by
  induction e with
  | zero => simp [geo]
  | succ e ih =>
      rw [geo, pow_succ]
      exact Nat.mul_le_mul_right p ih |>.trans (Nat.le_add_right _ _)

private theorem geo_gt_pow {p e : ℕ} (hp : 0 < p) (he : 0 < e) :
    p ^ e < geo p e := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  rw [geo, pow_succ]
  have h := geo_ge_pow (p := p) (e := j) hp
  nlinarith

private theorem geo_tel {p e : ℕ} (hp : 0 < p) :
    geo p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [geo, Nat.sub_add_cancel hp]
  | succ e ih =>
      rw [geo, pow_succ]
      have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp
      nlinarith

private theorem geo_ratio {p e lo : ℕ} (hl : 2 ≤ lo) (hp : lo ≤ p) (_he : 0 < e) :
    geo p e * (lo - 1) < p ^ e * lo := by
  have hp0 : 0 < p := by omega
  have hlo0 : 0 < lo := by omega
  have hbasic : geo p e * (p - 1) < p ^ e * p := by
    have ht := geo_tel (p := p) (e := e) hp0
    rw [pow_succ] at ht
    omega
  have hcross : p * (lo - 1) ≤ lo * (p - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_comm lo p]
    omega
  have h1 := Nat.mul_le_mul_left (geo p e) hcross
  have h2 := Nat.mul_lt_mul_of_pos_left hbasic hlo0
  have h3 : geo p e * (p * (lo - 1)) < p ^ e * (p * lo) := by
    nlinarith
  have h3' : p * (geo p e * (lo - 1)) < p * (p ^ e * lo) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using h3
  exact (Nat.mul_lt_mul_left hp0).mp h3'

private theorem total_pos (fs : List (ℕ × ℕ)) : 0 < total fs := by
  induction fs with
  | nil => simp [total]
  | cons x fs ih =>
      simp only [total, List.map_cons, List.prod_cons]
      exact Nat.mul_pos (geo_pos _ _) ih

private theorem number_pos (fs : List (ℕ × ℕ))
    (hp : ∀ x ∈ fs, 0 < x.1) : 0 < number fs := by
  induction fs with
  | nil => simp [number]
  | cons x fs ih =>
      simp only [number, List.map_cons, List.prod_cons]
      exact Nat.mul_pos (pow_pos_of (hp x (by simp)))
        (ih (fun y hy => hp y (by simp [hy])))

private theorem total_ge_number (fs : List (ℕ × ℕ))
    (hp : ∀ x ∈ fs, 0 < x.1) : number fs ≤ total fs := by
  induction fs with
  | nil => simp [number, total]
  | cons x fs ih =>
      simp only [number, total, List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul (geo_ge_pow (hp x (by simp)))
        (ih (fun y hy => hp y (by simp [hy])))

private theorem total_gt_number (fs : List (ℕ × ℕ)) (hne : fs ≠ [])
    (hp : ∀ x ∈ fs, 0 < x.1 ∧ 0 < x.2) : number fs < total fs := by
  cases fs with
  | nil => contradiction
  | cons x fs =>
      simp only [number, total, List.map_cons, List.prod_cons]
      have hx := hp x (by simp)
      have htailp : ∀ y ∈ fs, 0 < y.1 := fun y hy => (hp y (by simp [hy])).1
      have htail := total_ge_number fs htailp
      have hpos := number_pos fs htailp
      have hfirst := Nat.mul_lt_mul_of_pos_right (geo_gt_pow hx.1 hx.2) hpos
      have hsecond := Nat.mul_le_mul_left (geo x.1 x.2) htail
      exact hfirst.trans_le hsecond

private theorem ratio_list (fs : List (ℕ × ℕ)) {lo : ℕ} (hl : 2 ≤ lo)
    (hp : ∀ x ∈ fs, lo ≤ x.1 ∧ 0 < x.2) (hne : fs ≠ []) :
    total fs * (lo - 1) ^ fs.length < number fs * lo ^ fs.length := by
  cases fs with
  | nil => contradiction
  | cons x fs =>
      have hx := hp x (by simp)
      have hf := geo_ratio hl hx.1 hx.2
      have htail : total fs * (lo - 1) ^ fs.length ≤
          number fs * lo ^ fs.length := by
        by_cases hempty : fs = []
        · subst fs
          simp [number, total]
        · exact (ratio_list fs hl (fun y hy => hp y (by simp [hy])) hempty).le
      have htpos : 0 < total fs * (lo - 1) ^ fs.length := by
        exact Nat.mul_pos (total_pos fs) (pow_pos (by omega) _)
      have hfirst := Nat.mul_lt_mul_of_pos_right hf htpos
      have hsecond := Nat.mul_le_mul_left (x.1 ^ x.2 * lo) htail
      have hstep := hfirst.trans_le hsecond
      simpa [number, total, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hstep

private theorem lo_pow_le_number (fs : List (ℕ × ℕ)) {lo : ℕ} (hl : 1 ≤ lo)
    (hp : ∀ x ∈ fs, lo ≤ x.1 ∧ 0 < x.2) :
    lo ^ fs.length ≤ number fs := by
  induction fs with
  | nil => simp [number]
  | cons x fs ih =>
      rcases x with ⟨p, e⟩
      have hx := hp (p, e) (by simp)
      cases e with
      | zero => omega
      | succ j =>
          have hpow : lo ≤ p ^ (j + 1) := by
            rw [pow_succ]
            have hj : 1 ≤ p ^ j := one_le_pow₀ (by omega)
            nlinarith
          have htail := ih (fun y hy => hp y (by simp [hy]))
          have hm : lo ^ fs.length * lo ≤ number fs * p ^ (j + 1) :=
            Nat.mul_le_mul htail hpow
          simpa [number, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hm

theorem prune {N S lo : ℕ} (fs : List (ℕ × ℕ)) (hn : 10 ≤ N) (hs : 20 ≤ S)
    (hl : 33 ≤ lo) (hne : fs ≠ [])
    (hp : ∀ x ∈ fs, lo ≤ x.1 ∧ 0 < x.2)
    (hb : Bad (N * number fs) (S * total fs)) :
    S < 2 * N ∧
      2 * N * (lo - 1) ^ fs.length < S * lo ^ fs.length ∧
      N * lo ^ fs.length ≤ N * number fs := by
  have hp0 : ∀ x ∈ fs, 0 < x.1 := fun x hx => by have := (hp x hx).1; omega
  have hPpos := number_pos fs hp0
  have hTP := total_gt_number fs hne (fun x hx => ⟨hp0 x hx, (hp x hx).2⟩)
  have hratio := ratio_list fs (by omega) hp hne
  have hloP := lo_pow_le_number fs (by omega) hp
  simp only [Bad] at hb
  have hbadgt : 2 * N * number fs < S * total fs := by
    rcases hb with h | h | h | h <;> rw [h] <;> simp [mul_assoc]
  have hSN : S < 2 * N := by
    by_contra h
    have hmul := Nat.mul_le_mul_right (total fs) (show 2 * N ≤ S by omega)
    have hone : number fs + 1 ≤ total fs := by omega
    have hgap := Nat.mul_le_mul_left (2 * N) hone
    have hlarge := hgap.trans (hmul)
    simp only [mul_add, mul_one] at hlarge
    rcases hb with h | h | h | h <;> nlinarith
  have hmain : 2 * N * (lo - 1) ^ fs.length < S * lo ^ fs.length := by
    have hpowpos : 0 < (lo - 1) ^ fs.length := pow_pos (by omega) _
    have h1 := Nat.mul_lt_mul_of_pos_right hbadgt hpowpos
    have h2 := Nat.mul_lt_mul_of_pos_left hratio (by omega : 0 < S)
    have h2' : S * total fs * (lo - 1) ^ fs.length <
        S * number fs * lo ^ fs.length := by
      simpa [mul_assoc] using h2
    have h3raw := h1.trans h2'
    have h3 : (2 * N * (lo - 1) ^ fs.length) * number fs <
        (S * lo ^ fs.length) * number fs := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using h3raw
    exact (Nat.mul_lt_mul_right hPpos).mp h3
  exact ⟨hSN, hmain, Nat.mul_le_mul_left N hloP⟩

private def bound : ℕ := 10^21

/-- Unit-step scan for exponents.  Exhaustion fails. -/
def scanTo (stop accept : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, i => stop i || (accept i && scanTo stop accept fuel (i+1))

theorem scanTo_hit {stop accept : ℕ → Bool} {fuel lo x : ℕ}
    (ok : scanTo stop accept fuel lo = true) (hx : lo ≤ x)
    (hn : ∀ i, lo ≤ i → i ≤ x → stop i = false) : accept x = true := by
  induction fuel generalizing lo with
  | zero => simp [scanTo] at ok
  | succ fuel ih =>
    simp only [scanTo, hn lo le_rfl hx, Bool.false_or, Bool.and_eq_true] at ok
    rcases hx.eq_or_lt with rfl | hx
    · exact ok.1
    · exact ih ok.2 hx (fun i hi => hn i (by omega))

/-- Prime scan specialized to odd positions.  The free-prime cutoff is odd. -/
def scanOddTo (stop accept : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, i => stop i || (accept i && scanOddTo stop accept fuel (i+2))

theorem scanOddTo_hit {stop accept : ℕ → Bool} {fuel lo x : ℕ}
    (ok : scanOddTo stop accept fuel lo = true) (hx : lo ≤ x)
    (hlo : Odd lo) (hxo : Odd x)
    (hn : ∀ i, lo ≤ i → i ≤ x → stop i = false) : accept x = true := by
  induction fuel generalizing lo with
  | zero => simp [scanOddTo] at ok
  | succ fuel ih =>
    simp only [scanOddTo, hn lo le_rfl hx, Bool.false_or, Bool.and_eq_true] at ok
    rcases hx.eq_or_lt with rfl | hx
    · exact ok.1
    · have hx2 : lo + 2 ≤ x := by
        rcases hlo with ⟨a, ha⟩
        rcases hxo with ⟨b, hb⟩
        omega
      have hlo2 : Odd (lo + 2) := by
        rcases hlo with ⟨a, ha⟩
        use a + 1
        omega
      exact ih ok.2 hx2 hlo2 (fun i hi => hn i (by omega))

def skip (p : ℕ) : Bool :=
  p%3 == 0 || p%5 == 0 || p%7 == 0 || p%11 == 0 || p%13 == 0 ||
    p%17 == 0 || p%19 == 0 || p%23 == 0 || p%29 == 0 || p%31 == 0

lemma skip_prime {p : ℕ} (hp : p.Prime) (h : 33 ≤ p) : skip p = false := by
  have q (j : ℕ) (h1 : 2 ≤ j) (h2 : j < 33) : p%j ≠ 0 := by
    intro hd
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h|h <;> omega
  simp [skip,q 3 (by decide) (by decide),q 5 (by decide) (by decide),
        q 7 (by decide) (by decide),q 11 (by decide) (by decide),
        q 13 (by decide) (by decide),q 17 (by decide) (by decide),
        q 19 (by decide) (by decide),q 23 (by decide) (by decide),
        q 29 (by decide) (by decide),q 31 (by decide) (by decide)]

def doneBox (t N S lo : ℕ) : Bool :=
  decide (10^21 ≤ N * lo^t) || decide (S * lo^t ≤ 2*N*(lo-1)^t)

/-- A bounded Euclidean witness. The certificate is sound for every coefficient,
including the zero returned when the fuel runs out. -/
private def coefficient (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, x, b, y =>
    if b == 0 then x
    else coefficient m fuel b y (a%b) ((x + m - ((a/b)*y)%m)%m)

/-- For S ∣ m*k + C, the gcd must divide C. After scaling by u, a positive
sum of remainders strictly below S is impossible. -/
private def emptyOddClass (S d u span C : ℕ) : Bool :=
  let r := u*C % S
  decide (¬d ∣ C ∨ (0 < r ∧ span + r < S))

/-- With odd lower bound A, write the odd cofactor as A + 2*k.
Each possible excess forces S ∣ (4*N)*k + (2*N*A + E). -/
private def impossibleOdd (N S A : ℕ) : Bool :=
  let m := 4*N
  let d := Nat.gcd m S
  let u := coefficient S 96 S 0 (m%S) 1
  let span := (u*m % S) * (((bound-1)/N - A)/2)
  let c := 2*N*A
  (emptyOddClass S d u span (c+2) && emptyOddClass S d u span (c+6)) &&
    (emptyOddClass S d u span (c+14) && emptyOddClass S d u span (c+18))

/-- A search with no fallback for a surviving terminal branch.
Exhausting any fuel budget also fails the certificate. -/
def walk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | t+1, N, S, lo =>
      doneBox (t+1) N S lo || decide (2*N ≤ S) || impossibleOdd N S (lo^(t+1)) ||
      scanOddTo (doneBox (t+1) N S) (fun p => skip p ||
        scanTo (fun j => decide (10^21 ≤ N * p^j * (p+2)^t))
          (fun j => walk t (N*p^j) (S*geo p j) (p+2)) 10 1) 128 lo

def fixed : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], N, S => walk 5 N S 33
  | (p,m)::xs, N,S =>
      scanTo (fun j => decide (10^21 ≤ N*p^j * number xs * 33^5))
        (fun j => fixed xs (N*p^j) (S*geo p j)) 18 m

def slots : List (ℕ × ℕ) := [(7,1),(19,1),(29,1),(31,1)]

def Ready : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | lo, (p,j)::xs => lo ≤ p ∧ p.Prime ∧ Odd p ∧ 0 < j ∧ Ready (p+2) xs

lemma ready_all {lo z : ℕ} {fs : List (ℕ × ℕ)} (hr : Ready lo fs) (hz : z ≤ lo) :
    ∀ x ∈ fs, z ≤ x.1 ∧ 0 < x.2 := by
  induction fs generalizing lo with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨p,j⟩
    obtain ⟨hp,_,_,hj,ht⟩ := hr
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨hz.trans hp,hj⟩
    · exact ih ht (by omega) x hx

lemma n_cons (p j : ℕ) (fs : List (ℕ × ℕ)) :
    number ((p,j)::fs) = p^j * number fs := by simp [number]

lemma s_cons (p j : ℕ) (fs : List (ℕ × ℕ)) :
    total ((p,j)::fs) = geo p j * total fs := by simp [total]

lemma not_done {N S lo : ℕ} {fs : List (ℕ × ℕ)} (hn : 10 ≤ N) (hs : 20 ≤ S)
    (hl : 33 ≤ lo) (hne : fs ≠ [])
    (hp : ∀ x ∈ fs, lo ≤ x.1 ∧ 0 < x.2)
    (hlt : N * number fs < 10^21) (hb : Bad (N * number fs) (S * total fs)) :
    doneBox fs.length N S lo = false := by
  obtain ⟨_,hj,hv⟩ := prune fs hn hs (by omega) hne hp hb
  rw [doneBox, decide_eq_false (Nat.not_le.mpr (hv.trans_lt hlt)),
    decide_eq_false (Nat.not_le.mpr hj)]
  rfl

private theorem oddClass_possible {m S C k cap : ℕ} (u : ℕ)
    (hk : k ≤ cap) (hd : S ∣ m*k + C) :
    emptyOddClass S (Nat.gcd m S) u ((u*m % S) * cap) C = false := by
  have hg : Nat.gcd m S ∣ C :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left m S) k)).mp
      ((Nat.gcd_dvd_right m S).trans hd)
  unfold emptyOddClass
  apply decide_eq_false
  rintro (h | ⟨hr, hs⟩)
  · exact h hg
  have hdiv : S ∣ (u*m % S)*k + u*C % S := by
    apply Nat.modEq_zero_iff_dvd.mp
    refine (((Nat.mod_modEq (u*m) S).mul_right k).add (Nat.mod_modEq (u*C) S)).trans ?_
    rw [Nat.mul_assoc, ← Nat.mul_add]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd u)
  have hlt : (u*m % S)*k + u*C % S < S :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _).trans_lt hs
  exact Nat.not_le.mpr hlt (Nat.le_of_dvd (by omega) hdiv)

private theorem possibleOdd {N S R T A : ℕ} (hn : 0 < N)
    (ha : Odd A) (hr : Odd R) (hl : A ≤ R)
    (hlt : N * R < bound) (hb : Bad (N * R) (S * T)) :
    impossibleOdd N S A = false := by
  have hcap : R ≤ (bound-1)/N := by
    apply (Nat.le_div_iff_mul_le hn).2
    rw [Nat.mul_comm]
    omega
  obtain ⟨a, ha⟩ := ha
  obtain ⟨r, hr⟩ := hr
  let k := r - a
  have he : R = A + 2*k := by dsimp [k]; omega
  have hk : k ≤ ((bound-1)/N - A)/2 := by omega
  let u := coefficient S 96 S 0 ((4*N)%S) 1
  have gap {E : ℕ} (heq : S*T = 2*(N*R)+E) :
      S ∣ (4*N)*k + (2*N*A + E) := by
    refine ⟨T, ?_⟩
    rw [heq, he]
    ring
  apply Bool.eq_false_iff.mpr
  intro hg
  simp only [impossibleOdd, Bool.and_eq_true] at hg
  rcases hb with h | h | h | h
  · exact Bool.eq_false_iff.mp (oddClass_possible u hk (gap h)) hg.1.1
  · exact Bool.eq_false_iff.mp (oddClass_possible u hk (gap h)) hg.1.2
  · exact Bool.eq_false_iff.mp (oddClass_possible u hk (gap h)) hg.2.1
  · exact Bool.eq_false_iff.mp (oddClass_possible u hk (gap h)) hg.2.2

private theorem ready_odd {lo : ℕ} {fs : List (ℕ × ℕ)}
    (hr : Ready lo fs) : Odd (number fs) := by
  induction fs generalizing lo with
  | nil => exact odd_one
  | cons x xs ih =>
    rcases x with ⟨p,j⟩
    obtain ⟨_,_,hop,_,ht⟩ := hr
    rw [n_cons]
    exact hop.pow.mul (ih ht)

theorem walk_ok {N S lo : ℕ} (fs : List (ℕ × ℕ))
    (hn : 10 ≤ N) (hs : 20 ≤ S) (hl : 33 ≤ lo)
    (ho : Odd lo) (hr : Ready lo fs) (hlt : N * number fs < 10^21)
    (ok : walk fs.length N S lo = true) : ¬ Bad (N * number fs) (S * total fs) := by
  intro hb
  induction fs generalizing N S lo with
  | nil => simp [walk] at ok
  | cons x xs ih =>
    rcases x with ⟨p,j⟩
    have hne : (p,j)::xs ≠ [] := List.cons_ne_nil _ _
    have hA := ready_all hr le_rfl
    have hOdd := ready_odd hr
    obtain ⟨hsn,_,_⟩ := prune _ hn hs hl hne hA hb
    obtain ⟨hlo,hp,hop,hj,hrest⟩ := hr
    have hcut (i : ℕ) (hi : lo ≤ i) (hpi : i ≤ p) :
        doneBox ((p,j)::xs).length N S i = false := by
      apply not_done hn hs (hl.trans hi) hne _ hlt hb
      exact ready_all
        (show Ready i ((p,j)::xs) from ⟨hpi,hp,hop,hj,hrest⟩) le_rfl
    have hL := lo_pow_le_number _ (show 1 ≤ lo by omega) hA
    have hg := possibleOdd (show 0 < N by omega) ho.pow hOdd hL hlt hb
    have hzero := hcut lo le_rfl hlo
    rw [List.length_cons] at hzero
    rw [List.length_cons, walk, hzero, Bool.false_or] at ok
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ok
    rcases ok with (h|h)|ok
    · exact Nat.not_le.mpr hsn h
    · exact Bool.eq_false_iff.mp hg h
    have step := scanOddTo_hit ok hlo ho hop hcut
    rw [skip_prime hp (hl.trans hlo), Bool.false_or] at step
    rw [n_cons, ← Nat.mul_assoc] at hlt hb
    rw [s_cons, ← Nat.mul_assoc] at hb
    have hpow := lo_pow_le_number xs (show 1 ≤ p+2 by omega) (ready_all hrest le_rfl)
    have hjcut := (Nat.mul_le_mul_left (N*p^j) hpow).trans_lt hlt
    have step2 := scanTo_hit step hj (by
      intro i _ hi
      have hi' := Nat.mul_le_mul_left N (Nat.pow_le_pow_right hp.pos hi)
      have hi'' := (Nat.mul_le_mul_right ((p+2)^xs.length) hi').trans_lt hjcut
      exact decide_eq_false (Nat.not_le.mpr hi''))
    have hnn : 10 ≤ N * p^j :=
      hn.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
    have hss : 20 ≤ S * geo p j :=
      hs.trans (Nat.le_mul_of_pos_right _ (geo_pos p j))
    have hop2 : Odd (p+2) := by
      rcases hop with ⟨a, ha⟩
      use a+1
      omega
    exact ih hnn hss (by omega) hop2 hrest hlt step2 hb

def Fits (s x : ℕ × ℕ) : Prop := s.1 = x.1 ∧ 1 ≤ x.1 ∧ s.2 ≤ x.2

lemma fits_bound {ds xs : List (ℕ × ℕ)} (h : List.Forall₂ Fits ds xs) :
    number ds ≤ number xs := by
  induction h with
  | nil => exact le_rfl
  | @cons x y ds xs hf _ ih =>
    rcases x with ⟨p,m⟩
    rcases y with ⟨q,e⟩
    obtain ⟨hp,hq,he⟩ := hf
    change p = q at hp
    subst q
    rw [n_cons,n_cons]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hq he) ih

theorem fixed_ok {N S : ℕ} {ds xs ys : List (ℕ × ℕ)}
    (hfit : List.Forall₂ Fits ds xs) (hr : Ready 33 ys) (hy : ys.length = 5)
    (hn : 10 ≤ N * number xs) (hs : 20 ≤ S * total xs)
    (hlt : N * number xs * number ys < 10^21)
    (ok : fixed ds N S = true) :
    ¬ Bad (N * number xs * number ys) (S * total xs * total ys) := by
  intro hb
  have hne : ys ≠ [] := by rintro rfl; simp at hy
  have hbound :=
    (prune ys hn hs (show 33 ≤ 33 by decide) hne
      (ready_all hr le_rfl) hb).2.2
  rw [hy] at hbound
  have hsize := hbound.trans_lt hlt
  clear hbound
  induction hfit generalizing N S with
  | nil =>
    simp only [show number [] = 1 by rfl, show total [] = 1 by rfl,
      Nat.mul_one] at *
    rw [fixed, ← hy] at ok
    exact walk_ok ys hn hs le_rfl (by decide) hr hlt ok hb
  | @cons x y ds xs hf ht ih =>
    rcases x with ⟨p,m⟩
    rcases y with ⟨q,e⟩
    obtain ⟨hp,hq,he⟩ := hf
    change p = q at hp
    subst q
    change m ≤ e at he
    simp only [n_cons,s_cons,← Nat.mul_assoc] at hn hs hlt hb hsize
    rw [fixed] at ok
    have step := scanTo_hit ok he (by
      intro i _ hi
      have hstep := Nat.mul_le_mul
        (Nat.mul_le_mul_left N (Nat.pow_le_pow_right hq hi)) (fits_bound ht)
      exact decide_eq_false
        (Nat.not_le.mpr ((Nat.mul_le_mul_right (33^5) hstep).trans_lt hsize)))
    exact ih hn hs hlt step hb hsize

private theorem geo_eq_sum (p e : ℕ) :
    geo p e = ∑ i ∈ Finset.range (e+1), p^i := by
  induction e with
  | zero => simp [geo]
  | succ e ih =>
      rw [geo, geom_sum_succ, ← ih]
      ac_rfl

private theorem coprime_tail {p e : ℕ} (hp : p.Prime) :
    ∀ (fs : List (ℕ × ℕ)),
      (∀ x ∈ fs, x.1.Prime ∧ p < x.1) →
      Nat.Coprime (p^e) (number fs) := by
  intro fs
  induction fs with
  | nil => simp [number]
  | cons x fs ih =>
      intro h
      have hx := h x (List.mem_cons_self ..)
      have htail : ∀ y ∈ fs, y.1.Prime ∧ p < y.1 :=
        fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [number, List.map_cons, List.prod_cons]
      exact ((Nat.coprime_primes hp hx.1).mpr (by omega)).pow e x.2 |>.mul_right (ih htail)

theorem sigma_list (fs : List (ℕ × ℕ))
    (h : ∀ x ∈ fs, x.1.Prime)
    (hp : fs.Pairwise (fun x y => x.1 < y.1)) :
    ArithmeticFunction.sigma 1 (number fs) = total fs := by
  induction fs with
  | nil => simp [number, total]
  | cons x fs ih =>
      have hx : x.1.Prime := h x (List.mem_cons_self ..)
      have hpair := List.pairwise_cons.mp hp
      have htail : ∀ y ∈ fs, y.1.Prime :=
        fun y hy => h y (List.mem_cons_of_mem _ hy)
      have hcop : Nat.Coprime (x.1^x.2) (number fs) :=
        coprime_tail hx fs (fun y hy => ⟨htail y hy, hpair.1 y hy⟩)
      change ArithmeticFunction.sigma 1 (x.1^x.2 * number fs) =
        geo x.1 x.2 * total fs
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
        ih htail hpair.2, ArithmeticFunction.sigma_one_apply_prime_pow hx,
        geo_eq_sum]

private def fixedScan (p : ℕ) (xs : List (ℕ × ℕ)) (N S : ℕ) :
    ℕ → ℕ → Bool :=
  scanTo (fun j => decide (10^21 ≤ N*p^j * number xs * 33^5))
    (fun j => fixed xs (N*p^j) (S*geo p j))

private theorem fixedStep (p : ℕ) (xs : List (ℕ × ℕ))
    (N S fuel nextFuel j nextJ : ℕ)
    (hfuel : nextFuel + 1 = fuel) (hj : j + 1 = nextJ)
    (h : fixed xs (N*p^j) (S*geo p j) = true)
    (ht : fixedScan p xs N S nextFuel nextJ = true) :
    fixedScan p xs N S fuel j = true := by
  rw [← hfuel]
  rw [← hj] at ht
  change scanTo (fun j => decide (10^21 ≤ N*p^j * number xs * 33^5))
    (fun j => fixed xs (N*p^j) (S*geo p j)) nextFuel (j+1) = true at ht
  simp only [fixedScan, scanTo, h, ht, Bool.true_and, Bool.or_true]

/-- The two pieces have 1,978 and 1,735 odd positions respectively. -/
private def remaining : List (ℕ × ℕ) := [(19,1),(29,1),(31,1)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem seven_once : fixed remaining 63 104 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem seven_more : fixedScan 7 remaining 9 13 17 2 = true := by decide +kernel

theorem exact_two_certificate : fixed slots 9 13 = true := by
  change fixed ((7,1)::remaining) 9 13 = true
  rw [fixed]
  exact fixedStep 7 remaining 9 13 18 17 1 2 rfl rfl seven_once seven_more

set_option maxHeartbeats 850000 in
/-- Eliminate all four small even excesses with exact exponent two at 3.
The other four prefix exponents are unrestricted positive integers. -/
theorem exact_two_clear {z b c d p q r t u i j k l m : ℕ}
    (hz : 1 ≤ z) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hp : 33 ≤ p) (hpq : p < q) (hqr : q < r) (hrt : r < t) (htu : t < u)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (pt : t.Prime) (pu : u.Prime) :
    let fs : List (ℕ × ℕ) :=
      [(3,2),(7,z),(19,b),(29,c),(31,d),(p,i),(q,j),(r,k),(t,l),(u,m)]
    let n := number fs
    (∀ x ∈ fs, x.1.Prime) ∧ fs.Pairwise (fun x y => x.1 < y.1) →
    n < 10^21 → ¬ Bad n (ArithmeticFunction.sigma 1 n) := by
  intro fs n hpw hlt
  have hsig : ArithmeticFunction.sigma 1 n = total fs := sigma_list fs hpw.1 hpw.2
  have op := pp.odd_of_ne_two (by omega)
  have oq := pq.odd_of_ne_two (by omega)
  have orr := pr.odd_of_ne_two (by omega)
  have ot := pt.odd_of_ne_two (by omega)
  have ou := pu.odd_of_ne_two (by omega)
  have gap {x y : ℕ} (hx : Odd x) (hy : Odd y) (hlt : x < y) : x+2 ≤ y := by
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    omega
  let xs : List (ℕ × ℕ) := [(7,z),(19,b),(29,c),(31,d)]
  let ys : List (ℕ × ℕ) := [(p,i),(q,j),(r,k),(t,l),(u,m)]
  have hfit : List.Forall₂ Fits slots xs :=
    .cons ⟨rfl,by norm_num,hz⟩ (.cons ⟨rfl,by norm_num,hb⟩
      (.cons ⟨rfl,by norm_num,hc⟩ (.cons ⟨rfl,by norm_num,hd⟩ .nil)))
  have hready : Ready 33 ys :=
    ⟨hp,pp,op,hi,gap op oq hpq,pq,oq,hj,gap oq orr hqr,pr,orr,hk,
      gap orr ot hrt,pt,ot,hl,gap ot ou htu,pu,ou,hm,trivial⟩
  have nn : n = 9 * number xs * number ys := by
    norm_num [n,fs,number,xs,ys,mul_assoc]
  have ss : ArithmeticFunction.sigma 1 n = 13 * total xs * total ys := by
    rw [hsig]
    simp [total,fs,xs,ys,mul_assoc,show geo 3 2 = 13 by decide]
  have hlow := fits_bound hfit
  have hval : number slots = 119567 := by decide
  have hsum := total_ge_number xs (by simp [xs])
  have nlo : 10 ≤ 9 * number xs := by omega
  have slo : 20 ≤ 13 * total xs := by omega
  rw [ss,nn]
  rw [nn] at hlt
  exact fixed_ok hfit hready rfl nlo slo hlt exact_two_certificate

end W470

namespace W470

open ArithmeticFunction

lemma even_total_of_one {fs : List (ℕ × ℕ)} {p : ℕ}
    (hmem : (p, 1) ∈ fs) (hp : Odd p) : Even (total fs) := by
  induction fs with
  | nil => simp at hmem
  | cons x fs ih =>
      rw [List.mem_cons] at hmem
      simp only [total, List.map_cons, List.prod_cons]
      rcases hmem with rfl | hmem
      · have he : Even (geo p 1) := by simpa [geo] using hp.add_one
        exact he.mul_right _
      · exact (ih hmem).mul_left _

/-- Under the size cap, at least one of five primes at least 33 occurs to the
first power.  The proof uses no primality fact, only positivity and the size
lower bound. -/
theorem five_tail_has_exponent_one
    {n p q r t u i j k l m : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hp : 33 ≤ p) (hpq : p < q) (hqr : q < r) (hrt : r < t) (htu : t < u)
    (hbase : 1076103 * p^i * q^j * r^k * t^l * u^m ≤ n)
    (hlt : n < 10^21) :
    i = 1 ∨ j = 1 ∨ k = 1 ∨ l = 1 ∨ m = 1 := by
  by_contra hnone
  have hi2 : 2 ≤ i := by omega
  have hj2 : 2 ≤ j := by omega
  have hk2 : 2 ≤ k := by omega
  have hl2 : 2 ≤ l := by omega
  have hm2 : 2 ≤ m := by omega
  have hlarge : 1076103 * 33^10 ≤ n := by
    apply le_trans _ hbase
    have step : 1076103 * 33^2 * 33^2 * 33^2 * 33^2 * 33^2 ≤
          1076103 * p^i * q^j * r^k * t^l * u^m := by
      gcongr <;> omega
    norm_num [pow_succ] at step ⊢
    exact step
  norm_num at hlarge hlt
  omega

private theorem deficient_sigma_lt {d : ℕ} (h : d.Deficient) :
    sigma 1 d < 2*d := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  simpa [two_mul] using Nat.add_lt_add_right h d

private theorem sigma_prime_pow_succ {p k : ℕ} (hp : p.Prime) :
    sigma 1 (p^(k+1)) = p * sigma 1 (p^k) + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, geom_sum_succ]

/-- Removing one factor of any prime divisor `p ≥ 31` gives a proper divisor.
If every proper divisor is deficient, the divisor-sum excess is less than
`n/15`.  No exponent-one assumption is used here. -/
theorem excess_lt_one_fifteenth {n E p : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hp31 : 31 ≤ p)
    (hd : p ∣ n) (hmin : ∀ d ∈ n.properDivisors, d.Deficient)
    (he : sigma 1 n = 2*n + E) : 15 * E < n := by
  let e := n.factorization p
  let m := ordCompl[p] n
  have hepos : 0 < e := hp.factorization_pos_of_dvd hn.ne' hd
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hepos.ne'
  have hsplit : p^(k+1) * m = n := by
    simpa [e, hk, m] using Nat.ordProj_mul_ordCompl_eq_self n p
  have hmpos : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hm
    have hz : n = 0 := by rw [← hsplit, hm, mul_zero]
    omega
  let d := p^k * m
  have hdpos : 0 < d := Nat.mul_pos (pow_pos hp.pos k) hmpos
  have hnform : p*d = n := by
    rw [← hsplit]
    simp only [d, pow_succ]
    ring
  have hdn : d ∣ n := ⟨p, by rw [← hnform, mul_comm]⟩
  have hdlt : d < n := by
    have hh := Nat.mul_lt_mul_of_pos_right hp.one_lt hdpos
    simpa [hnform] using hh
  have hdef : d.Deficient := hmin d (Nat.mem_properDivisors.mpr ⟨hdn, hdlt⟩)
  have hsigDlt : sigma 1 d < 2*d := deficient_sigma_lt hdef
  have hcop : p.Coprime m := Nat.coprime_ordCompl hp hn.ne'
  have hsigN : sigma 1 n = sigma 1 (p^(k+1)) * sigma 1 m := by
    rw [← hsplit]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (k+1))
  have hsigD : sigma 1 d = sigma 1 (p^k) * sigma 1 m := by
    dsimp only [d]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left k)
  have hsigpk : 1 ≤ sigma 1 (p^k) :=
    sigma_pos 1 _ (pow_ne_zero k hp.ne_zero)
  have hlocal : sigma 1 (p^(k+1)) ≤ (p+1) * sigma 1 (p^k) := by
    rw [sigma_prime_pow_succ hp]
    nlinarith
  have hsigle : sigma 1 n ≤ (p+1) * sigma 1 d := by
    rw [hsigN, hsigD]
    calc
      _ ≤ ((p+1) * sigma 1 (p^k)) * sigma 1 m :=
        Nat.mul_le_mul_right _ hlocal
      _ = _ := by ring
  have hE : E < 2*d := by
    rw [he] at hsigle
    have hstrict := hsigle.trans_lt (Nat.mul_lt_mul_of_pos_left hsigDlt (by omega))
    rw [← hnform] at hstrict
    nlinarith
  calc
    15*E < 15*(2*d) := Nat.mul_lt_mul_of_pos_left hE (by omega)
    _ = 30*d := by ring
    _ < p*d := Nat.mul_lt_mul_of_pos_right (by omega) hdpos
    _ = n := hnform

/-- The exact interface needed downstream.  It packages the parity and size
facts but does not assert that the remaining four excesses are impossible. -/
theorem exact_two_parity_and_bound
    {n E p q r t u z b c d i j k l m : ℕ}
    (hz : 1 ≤ z) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd31 : 1 ≤ d)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hp : 33 ≤ p) (hpq : p < q) (hqr : q < r) (hrt : r < t) (htu : t < u)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (pt : t.Prime) (pu : u.Prime)
    (hn : n = 3^2 * 7^z * 19^b * 29^c * 31^d * p^i * q^j * r^k * t^l * u^m)
    (hlt : n < 10^21)
    (hmin : ∀ v ∈ n.properDivisors, v.Deficient)
    (hsig : sigma 1 n = total [(3,2),(7,z),(19,b),(29,c),(31,d),
      (p,i),(q,j),(r,k),(t,l),(u,m)])
    (he : sigma 1 n = 2*n + E) :
    Even E ∧ 15 * E < n := by
  have hbase : 1076103 * p^i * q^j * r^k * t^l * u^m ≤ n := by
    rw [hn]
    have h7 : 7 ≤ 7^z := Nat.le_pow hz
    have h19 : 19 ≤ 19^b := Nat.le_pow hb
    have h29 : 29 ≤ 29^c := Nat.le_pow hc
    have h31 : 31 ≤ 31^d := Nat.le_pow hd31
    calc
      1076103 * p^i * q^j * r^k * t^l * u^m =
          (3^2 * 7 * 19 * 29 * 31) * p^i * q^j * r^k * t^l * u^m := by
            norm_num
      _ ≤ 3^2 * 7^z * 19^b * 29^c * 31^d * p^i * q^j * r^k * t^l * u^m := by
            gcongr
  have hone : i = 1 ∨ j = 1 ∨ k = 1 ∨ l = 1 ∨ m = 1 := by
    apply five_tail_has_exponent_one hi hj hk hl hm hp hpq hqr hrt htu
      (n := n)
    · exact hbase
    · exact hlt
  let fs : List (ℕ × ℕ) :=
    [(3,2),(7,z),(19,b),(29,c),(31,d),(p,i),(q,j),(r,k),(t,l),(u,m)]
  have htot : Even (total fs) := by
    rcases hone with hi1 | hj1 | hk1 | hl1 | hm1
    · apply even_total_of_one (p := p) (by simp [fs, hi1])
      exact pp.odd_of_ne_two (by omega)
    · apply even_total_of_one (p := q) (by simp [fs, hj1])
      exact pq.odd_of_ne_two (by omega)
    · apply even_total_of_one (p := r) (by simp [fs, hk1])
      exact pr.odd_of_ne_two (by omega)
    · apply even_total_of_one (p := t) (by simp [fs, hl1])
      exact pt.odd_of_ne_two (by omega)
    · apply even_total_of_one (p := u) (by simp [fs, hm1])
      exact pu.odd_of_ne_two (by omega)
  have hEv : Even E := by
    dsimp only [fs] at htot
    obtain ⟨w, hw⟩ := htot
    rw [hsig] at he
    have hwn : n ≤ w := by omega
    exact ⟨w-n, by omega⟩
  have hnpos : 0 < n := by
    have hp0 : 0 < p := pp.pos
    have hq0 : 0 < q := pq.pos
    have hr0 : 0 < r := pr.pos
    have ht0 : 0 < t := pt.pos
    have hu0 : 0 < u := pu.pos
    have hpositive : 0 < 1076103 * p^i * q^j * r^k * t^l * u^m := by
      positivity
    exact hpositive.trans_le hbase
  have hudiv : u ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_right (dvd_pow_self u (by omega)) _
  refine ⟨hEv, excess_lt_one_fifteenth hnpos pu (by omega) hudiv hmin he⟩

end W470

namespace W470

open Finset ArithmeticFunction

def Represented (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ s ⊆ S, ∑ d ∈ s, d = x

private lemma represented_mono {S T : Finset ℕ} {x : ℕ}
    (hST : S ⊆ T) (hx : Represented S x) : Represented T x := by
  obtain ⟨s, hs, hsum⟩ := hx
  exact ⟨s, hs.trans hST, hsum⟩

def baseList : List ℕ := [1, 3, 7, 9, 19, 21, 29, 31]
def baseSet : Finset ℕ := baseList.toFinset

private def reachable (cap : ℕ) : List ℕ → Finset ℕ
  | [] => {0}
  | d :: ds =>
      let old := reachable cap ds
      old ∪ (old.image (d + ·)).filter (· ≤ cap)

private lemma mem_reachable_is_represented {cap x : ℕ} {ds : List ℕ}
    (hnd : ds.Nodup) (hx : x ∈ reachable cap ds) :
    Represented ds.toFinset x := by
  induction ds generalizing x with
  | nil =>
      simp only [reachable, mem_singleton] at hx
      subst x
      exact ⟨∅, empty_subset _, by simp⟩
  | cons d ds ih =>
      have hdmem : d ∉ ds := (List.nodup_cons.mp hnd).1
      have hnd' : ds.Nodup := (List.nodup_cons.mp hnd).2
      simp only [reachable, mem_union, mem_filter, mem_image] at hx
      rcases hx with hx | ⟨⟨y, hy, rfl⟩, _⟩
      · obtain ⟨s, hs, hsum⟩ := ih hnd' hx
        exact ⟨s, hs.trans (by simp), hsum⟩
      · obtain ⟨s, hs, hsum⟩ := ih hnd' hy
        have hdnot : d ∉ s := fun h => hdmem (List.mem_toFinset.mp (hs h))
        refine ⟨insert d s, ?_, ?_⟩
        · simpa only [List.toFinset_cons] using insert_subset_insert d hs
        · rw [sum_insert hdnot, hsum]

private lemma base_interval_check :
    ∀ x ∈ Finset.Icc 19 101, x ∈ reachable 101 baseList := by
  decide +kernel

theorem base_interval (x : ℕ) (hlo : 19 ≤ x) (hhi : x ≤ 101) :
    Represented baseSet x := by
  exact mem_reachable_is_represented (by decide : baseList.Nodup)
    (base_interval_check x (Finset.mem_Icc.mpr ⟨hlo, hhi⟩))

private def coinSum (s : Finset ℕ) := ∑ d ∈ s, d

inductive CoinReach : Finset ℕ → Prop
  | seed : CoinReach baseSet
  | step {s : Finset ℕ} {d : ℕ} (hs : CoinReach s)
      (hd : d + 37 ≤ coinSum s) : CoinReach (insert d s)

private lemma seed_subset {s : Finset ℕ} (hs : CoinReach s) : baseSet ⊆ s := by
  induction hs with
  | seed => exact Subset.rfl
  | @step s d _ _ ih => exact ih.trans (subset_insert d s)

private lemma coinSum_mono {s t : Finset ℕ} (h : s ⊆ t) :
    coinSum s ≤ coinSum t := Finset.sum_le_sum_of_subset h

private lemma coinSum_lower {s : Finset ℕ} (hs : CoinReach s) :
    120 ≤ coinSum s := by
  have hb : coinSum baseSet = 120 := by decide +kernel
  rw [← hb]
  exact coinSum_mono (seed_subset hs)

private lemma represented_insert_interval {S : Finset ℕ} {L U a : ℕ}
    (hcov : ∀ x, L ≤ x → x ≤ U → Represented S x)
    (hLpos : 0 < L) (hLU : L ≤ U) (ha : a ∉ S) (haU : a ≤ U - L + 1) :
    ∀ x, L ≤ x → x ≤ U + a → Represented (insert a S) x := by
  intro x hxL hxU
  by_cases hxold : x ≤ U
  · exact represented_mono (subset_insert a S) (hcov x hxL hxold)
  · have hale : a ≤ x := by omega
    have hxaL : L ≤ x - a := by omega
    have hxaU : x - a ≤ U := by omega
    obtain ⟨s, hs, hsum⟩ := hcov (x - a) hxaL hxaU
    have hanot : a ∉ s := fun h => ha (hs h)
    refine ⟨insert a s, insert_subset_insert a hs, ?_⟩
    rw [sum_insert hanot, hsum]
    omega

theorem coin_cover {s : Finset ℕ} (hs : CoinReach s) :
    ∀ x, 19 ≤ x → x + 19 ≤ coinSum s → Represented s x := by
  induction hs with
  | seed =>
      intro x hx hu
      exact base_interval x hx (by
        have hsum : coinSum baseSet = 120 := by decide +kernel
        omega)
  | @step s d hs hd ih =>
      intro x hx hu
      by_cases hmem : d ∈ s
      · rw [insert_eq_of_mem hmem] at hu ⊢
        exact ih x hx hu
      have hm : coinSum (insert d s) = d + coinSum s := by
        simp only [coinSum, sum_insert hmem]
      have hlo := coinSum_lower hs
      have hcov : ∀ y, 19 ≤ y → y ≤ coinSum s - 19 → Represented s y := by
        intro y hy hyu
        exact ih y hy (by omega)
      apply represented_insert_interval hcov (by omega) (by omega) hmem
        (by omega) x hx
      omega

def extraList : List ℕ :=
  [57, 63, 87, 93, 133, 171, 203, 217, 261, 279, 399, 551, 589,
   609, 651, 899, 1197, 1653, 1767, 1827, 1953, 2697, 3857, 4123,
   4959, 5301, 6293, 8091, 11571, 12369, 17081, 18879, 34713, 37107,
   51243, 56637, 119567, 153729, 358701]

private def schedule (s : Finset ℕ) : List ℕ → Prop
  | [] => True
  | d :: ds => d + 37 ≤ coinSum s ∧ schedule (insert d s) ds

private lemma schedule_reach {s : Finset ℕ} (hs : CoinReach s) :
    ∀ ds, schedule s ds → CoinReach (ds.foldl (fun t d => insert d t) s) := by
  intro ds
  induction ds generalizing s with
  | nil => simpa [schedule]
  | cons d ds ih =>
      intro h
      exact ih (CoinReach.step hs h.1) h.2

def actualSet : Finset ℕ :=
  extraList.foldl (fun s d => insert d s) baseSet

private lemma actual_schedule : schedule baseSet extraList := by
  norm_num [schedule, extraList, baseSet, baseList, coinSum]

theorem actual_reach : CoinReach actualSet :=
  schedule_reach CoinReach.seed extraList actual_schedule

theorem actual_subset : actualSet ⊆ (1076103 : ℕ).properDivisors := by
  have h : ∀ d ∈ actualSet, d ∣ 1076103 ∧ d < 1076103 := by decide +kernel
  intro d hd
  exact Nat.mem_properDivisors.mpr (h d hd)

theorem actual_sum : coinSum actualSet = 920697 := by decide +kernel

def Good (m S : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ m.properDivisors ∧ CoinReach s ∧ S ≤ coinSum s

theorem base_good : Good 1076103 920697 := by
  exact ⟨actualSet, actual_subset, actual_reach, actual_sum.ge⟩

private def scaledCoins (v : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.image (v * ·)

private lemma scaled_sum {v : ℕ} (hv : 0 < v) (s : Finset ℕ) :
    coinSum (scaledCoins v s) = v * coinSum s := by
  unfold coinSum scaledCoins
  rw [Finset.sum_image, Finset.mul_sum]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left hv h

private lemma scaled_insert (t s : Finset ℕ) (v d : ℕ) :
    t ∪ scaledCoins v (insert d s) = insert (v * d) (t ∪ scaledCoins v s) := by
  unfold scaledCoins
  rw [Finset.image_insert, Finset.union_insert]

private lemma copy_coins {t s : Finset ℕ} {v : ℕ} (hv : 0 < v)
    (hseed : CoinReach (t ∪ scaledCoins v baseSet)) (hs : CoinReach s) :
    CoinReach (t ∪ scaledCoins v s) := by
  induction hs with
  | seed => exact hseed
  | @step s d _ hd ih =>
      rw [scaled_insert]
      apply CoinReach.step ih
      have hsub : coinSum (scaledCoins v s) ≤ coinSum (t ∪ scaledCoins v s) :=
        coinSum_mono subset_union_right
      rw [scaled_sum hv] at hsub
      have hmul := Nat.mul_le_mul_left v hd
      rw [Nat.mul_add] at hmul
      omega

private lemma bounded_copy {t : Finset ℕ} {v : ℕ} (ht : CoinReach t)
    (hsmall : 31 * v + 37 ≤ coinSum t) (s : Finset ℕ) :
    (∀ d ∈ s, d ≤ 31) → CoinReach (t ∪ scaledCoins v s) := by
  induction s using Finset.induction_on with
  | empty => intro _; simpa [scaledCoins] using ht
  | @insert d s _ ih =>
      intro hbound
      rw [scaled_insert]
      apply CoinReach.step (ih (fun x hx => hbound x (mem_insert_of_mem hx)))
      have hm : coinSum t ≤ coinSum (t ∪ scaledCoins v s) :=
        coinSum_mono subset_union_left
      have hd := Nat.mul_le_mul_left v (hbound d (mem_insert_self d s))
      rw [Nat.mul_comm v 31] at hd
      omega

private lemma good_combine {m S v : ℕ} {s : Finset ℕ}
    (hsub : s ⊆ m.properDivisors) (hs : CoinReach s) (hm : S ≤ coinSum s)
    (hv : 0 < v) (hseed : CoinReach (s ∪ scaledCoins v baseSet)) :
    Good (m * v) (S * v) := by
  refine ⟨s ∪ scaledCoins v s, ?_, copy_coins hv hseed hs, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp (hsub hx)
      exact Nat.mem_properDivisors.mpr
        ⟨hd.trans (dvd_mul_right m v), hlt.trans_le (Nat.le_mul_of_pos_right _ hv)⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp (hsub hy)
      rw [Nat.mul_comm v y]
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_right hd v, Nat.mul_lt_mul_of_pos_right hlt hv⟩
  · have hsub' : coinSum (scaledCoins v s) ≤ coinSum (s ∪ scaledCoins v s) :=
      coinSum_mono subset_union_right
    rw [scaled_sum hv] at hsub'
    rw [Nat.mul_comm S v]
    exact (Nat.mul_le_mul_left v hm).trans hsub'

theorem grow_good {m S v : ℕ} (h : Good m S) (hv : 0 < v)
    (hsmall : 31 * v + 37 ≤ S) : Good (m * v) (S * v) := by
  obtain ⟨s, hsub, hs, hm⟩ := h
  apply good_combine hsub hs hm hv
  apply bounded_copy hs (hsmall.trans hm) baseSet
  decide +kernel

private lemma pseudoperfect_of_excess_subset {n E : ℕ}
    (hn : 0 < n) (hproper : (∑ d ∈ n.properDivisors, d) = n + E)
    {s : Finset ℕ} (hsub : s ⊆ n.properDivisors) (hsum : ∑ d ∈ s, d = E) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ s, sdiff_subset, ?_⟩
  have hsplit := sum_sdiff (f := fun d : ℕ => d) hsub
  omega

private lemma small_even_check :
    ∀ k ∈ Finset.Icc 1 9,
      k + k = 2 ∨ k + k = 6 ∨ k + k = 14 ∨ k + k = 18 ∨
      k + k ∈ reachable 18 baseList := by
  decide +kernel

theorem excess_mem_four {n E S : ℕ}
    (hw : n.Weird) (hsigma : sigma 1 n = 2 * n + E)
    (hpos : 0 < E) (heven : Even E) (hgood : Good n S)
    (hroom : E + 19 ≤ S) :
    E = 2 ∨ E = 6 ∨ E = 14 ∨ E = 18 := by
  obtain ⟨coins, hproperCoins, hreach, hsumLower⟩ := hgood
  have hproper : (∑ d ∈ n.properDivisors, d) = n + E := by
    have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [← sigma_one_apply, hsigma] at hdiv
    omega
  by_cases hlarge : 19 ≤ E
  · obtain ⟨s, hs, hsum⟩ := coin_cover hreach E hlarge (hroom.trans hsumLower)
    exact (hw.2 (pseudoperfect_of_excess_subset hw.1.pos hproper
      (hs.trans hproperCoins) hsum)).elim
  · obtain ⟨k, rfl⟩ := heven
    have hk : k ∈ Finset.Icc 1 9 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rcases small_even_check k hk with h | h | h | h | hrep
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · obtain ⟨s, hs, hsum⟩ :=
        mem_reachable_is_represented (by decide : baseList.Nodup) hrep
      have hscoins : s ⊆ coins := hs.trans (seed_subset hreach)
      exact (hw.2 (pseudoperfect_of_excess_subset hw.1.pos hproper
        (hscoins.trans hproperCoins) hsum)).elim

theorem bad_of_good {n E S : ℕ}
    (hw : n.Weird) (hsigma : sigma 1 n = 2 * n + E)
    (hpos : 0 < E) (heven : Even E) (hgood : Good n S)
    (hroom : E + 19 ≤ S) : Bad n (sigma 1 n) := by
  have hgap := excess_mem_four hw hsigma hpos heven hgood hroom
  rw [hsigma]
  rcases hgap with h | h | h | h <;> simp_all [Bad]


end W470

namespace W470

open ArithmeticFunction

/-- Once the largest prime is affordable, so are all its powers and
all repetitions of the earlier primes. The sum bound scales with the index. -/
private def ReadyFor (u v : ℕ) : Prop :=
  Good (1076103 * v) (920697 * v) ∧ 31 * u + 37 ≤ 920697 * v

private lemma grow_ready {u w v : ℕ} (h : ReadyFor u w)
    (hv : 0 < v) (hvu : v ≤ u) (j : ℕ) : ReadyFor u (w * v^j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have hr := ih.2
    have step := grow_good (v := v) ih.1 hv (by omega)
    have mult : 920697 * (w * v^j) ≤ 920697 * (w * v^j) * v :=
      Nat.le_mul_of_pos_right _ hv
    rw [pow_succ, ← mul_assoc]
    constructor
    · simpa only [mul_assoc] using step
    · rw [← mul_assoc]
      exact hr.trans mult

set_option maxHeartbeats 900000 in
theorem five_tail_coverage {n E p q r t u z b c d i j k l m : ℕ}
    (hz : 1 ≤ z) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hp : 33 ≤ p) (hpq : p < q) (hqr : q < r) (hrt : r < t) (htu : t < u)
    (hn : n = 3^2 * 7^z * 19^b * 29^c * 31^d * p^i * q^j * r^k * t^l * u^m)
    (hlt : n < 10^21) (he : 15 * E < n) :
    ∃ S, Good n S ∧ E + 19 ≤ S := by
  have hl0 : 7 ≤ 7^z := Nat.le_pow hz
  have hl1 : 19 ≤ 19^b := Nat.le_pow hb
  have hl2 : 29 ≤ 29^c := Nat.le_pow hc
  have hl3 : 31 ≤ 31^d := Nat.le_pow hd
  have hl4 : p ≤ p^i := Nat.le_pow hi
  have hl5 : q ≤ q^j := Nat.le_pow hj
  have hl6 : r ≤ r^k := Nat.le_pow hk
  have hl7 : t ≤ t^l := Nat.le_pow hl
  have hl8 : u ≤ u^m := Nat.le_pow hm
  have cut : 1076103 * p * q * r * t * u < 10^21 := by
    refine lt_of_le_of_lt ?_ hlt
    rw [hn, show 1076103 = 3^2 * 7 * 19 * 29 * 31 from by decide]
    gcongr
  have up_p : p < 1000 := by
    by_contra! hl
    have h : 1076103 * 1000 * 1000 * 1000 * 1000 * 1000 ≤ 1076103 * p * q * r * t * u := by
      gcongr <;> omega
    omega
  have up_q : q < 3000 := by
    by_contra! hl
    have h : 1076103 * 33 * 3000 * 3000 * 3000 * 3000 ≤ 1076103 * p * q * r * t * u := by
      gcongr <;> omega
    omega
  have up_r : r < 10000 := by
    by_contra! hl
    have h : 1076103 * 33 * 33 * 10000 * 10000 * 10000 ≤ 1076103 * p * q * r * t * u := by
      gcongr <;> omega
    omega
  have up_t : t < 200000 := by
    by_contra! hl
    have h : 1076103 * 33 * 33 * 33 * 200000 * 200000 ≤ 1076103 * p * q * r * t * u := by
      gcongr <;> omega
    omega
  have up_u : u < 900000000 := by
    by_contra! hl
    have h : 1076103 * 33 * 33 * 33 * 33 * 900000000 ≤ 1076103 * p * q * r * t * u := by
      gcongr <;> omega
    omega
  have a1 := grow_good (v := p) base_good (by omega) (by omega)
  have a2 := grow_good (v := q) a1 (by omega) (by omega)
  have a3 := grow_good (v := r) a2 (by omega) (by
    have lower : 920697 * 33 * 33 ≤ 920697 * p * q := by gcongr; omega
    omega)
  have a4 := grow_good (v := t) a3 (by omega) (by
    have lower : 920697 * 33 * 33 * 33 ≤ 920697 * p * q * r := by gcongr <;> omega
    omega)
  have a5 := grow_good (v := u) a4 (by omega) (by
    have lower : 920697 * 33 * 33 * 33 * 33 ≤ 920697 * p * q * r * t := by gcongr <;> omega
    omega)
  have more0 : ReadyFor u (p * q * r * t * u) := by
    constructor
    · simpa only [mul_assoc] using a5
    · have lower : 920697 * (33 * 33 * 33 * 33 * 33) ≤ 920697 * (p * q * r * t * u) := by
        gcongr <;> omega
      omega
  obtain ⟨z0, rfl⟩ := Nat.exists_eq_add_of_le hz
  obtain ⟨b0, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c0, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨d0, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨i0, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨j0, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨k0, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨l0, rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨m0, rfl⟩ := Nat.exists_eq_add_of_le hm
  have more1 := grow_ready (v := 7) more0 (by omega) (by omega) z0
  have more2 := grow_ready (v := 19) more1 (by omega) (by omega) b0
  have more3 := grow_ready (v := 29) more2 (by omega) (by omega) c0
  have more4 := grow_ready (v := 31) more3 (by omega) (by omega) d0
  have more5 := grow_ready (v := p) more4 (by omega) (by omega) i0
  have more6 := grow_ready (v := q) more5 (by omega) (by omega) j0
  have more7 := grow_ready (v := r) more6 (by omega) (by omega) k0
  have more8 := grow_ready (v := t) more7 (by omega) (by omega) l0
  have more9 := grow_ready (v := u) more8 (by omega) (by omega) m0
  let V := p * q * r * t * u * 7^z0 * 19^b0 * 29^c0 * 31^d0 * p^i0 * q^j0 * r^k0 * t^l0 * u^m0
  have exact_index : n = 1076103 * V := by
    rw [hn]
    dsimp [V]
    simp only [pow_add, pow_one]
    ring
  rw [exact_index] at he ⊢
  exact ⟨920697 * V, more9.1, by omega⟩

end W470

namespace W470

open ArithmeticFunction

/-- Glue the coverage argument and the finite exclusions together. -/
theorem exact_two_exclude {z b c d p q r t u i j k l m : ℕ}
    (hz : 1 ≤ z) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hp : 33 ≤ p) (hpq : p < q) (hqr : q < r) (hrt : r < t) (htu : t < u)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (pt : t.Prime) (pu : u.Prime) :
    let fs : List (ℕ × ℕ) :=
      [(3,2),(7,z),(19,b),(29,c),(31,d),(p,i),(q,j),(r,k),(t,l),(u,m)]
    let n := number fs
    (∀ x ∈ fs, x.1.Prime) ∧ fs.Pairwise (fun x y => x.1 < y.1) →
    n < 10^21 → n.Weird → (∀ v ∈ n.properDivisors, v.Deficient) → False := by
  intro fs n hpw hlt hw hmin
  have hn : n = 3^2 * 7^z * 19^b * 29^c * 31^d * p^i * q^j * r^k * t^l * u^m := by
    simp [n,fs,number,mul_assoc]
  have hsig : sigma 1 n = total fs := sigma_list fs hpw.1 hpw.2
  have hav : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hw.1
  obtain ⟨E,he⟩ := Nat.exists_eq_add_of_le hav.le
  have hE : 0 < E := by omega
  obtain ⟨hev,hsmall⟩ := exact_two_parity_and_bound hz hb hc hd hi hj hk hl hm
    hp hpq hqr hrt htu pp pq pr pt pu hn hlt hmin hsig he
  obtain ⟨S,hgood,hr⟩ := five_tail_coverage hz hb hc hd hi hj hk hl hm
    hp hpq hqr hrt htu hn hlt hsmall
  exact exact_two_clear hz hb hc hd hi hj hk hl hm hp hpq hqr hrt htu pp pq pr pt pu
    hpw hlt (bad_of_good hw he hE hev hgood hr)

end W470

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro xs ys h hpw
  obtain ⟨hs,ht,hL⟩ := h
  rcases xs with _ | ⟨⟨p0,a⟩, _ | ⟨⟨p1,z⟩, _ | ⟨⟨p2,b⟩, _ |
    ⟨⟨p3,c⟩, _ | ⟨⟨p4,d⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨p3p,rfl,_,rfl⟩,⟨p7p,rfl,hz⟩,⟨p19p,rfl,hb⟩,
    ⟨p29p,rfl,hc⟩,⟨p31p,rfl,hd⟩⟩ := hs
  rcases ys with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ |
    ⟨⟨t,l⟩, _ | ⟨⟨u,m⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩ <;> simp at hL
  simp only [List.foldr_cons,List.foldr_nil] at ht
  obtain ⟨hp,_,pp,_,hi,hq,_,pq,_,hj,hr,_,pr,_,hk,
    htt,_,pt,_,hl,hu,_,pu,_,hm,_⟩ := ht
  exact W470.exact_two_exclude hz hb hc hd hi hj hk hl hm hp (by omega)
    (by omega) (by omega) (by omega) pp pq pr pt pu hpw
