import OMAStatements.S_oeis_a308394
import Mathlib

-- Builds on reductions/oeis-a308394.R1.lean (lefttosolve main).

/-
  A308394, case H2 with s = 1:  no solutions.

  Statement: for odd primes `2 < p < q`, `h > 1` even, `r ≥ 1`,
    `p^r = q*h + 1`  and  `q = p*h + 1`   is impossible.

  Mathematical content (all steps verified by hand and numerically):

  Substituting `q = p*h + 1` gives the single equation
    (E)  p^r = p*h^2 + h + 1 .

  1. `r = 1` is impossible outright: `p = p*h^2 + h + 1 ≥ 4p + 3`.
  2. For `r ≥ 2`: reducing (E) mod `p` gives `p ∣ h + 1`; write `h + 1 = p*a`.
     Then (E) becomes  `p^(r-1) = h^2 + a`,  and `a < h`.
  3. Hence  `h^2 < p^(r-1) < (h+1)^2`.  If `r - 1` were even, `p^(r-1)` would be a
     square strictly between two consecutive squares, so `r - 1` is odd and `r = 2*u`
     with `u ≥ 1`.
  4. Bounds:  `p^(u-1) ≤ h < p^u`,  hence  `p^u < q < p^(u+1)`.
  5. `q ∣ p^(2u) - 1 = (p^u - 1)*(p^u + 1)` and `q` prime.  As `p^u < q` the case
     `q ∣ p^u - 1` is impossible; so `q ∣ p^u + 1`, and since `q > p^u` this forces
     `q = p^u + 1`.  Then `p*h = p^u`, i.e. `h = p^(u-1)`, which contradicts `p ∣ h+1`
     (for `u ≥ 2`) or `1 < h` (for `u = 1`).

  NOTE on the seeded "p-adic descent": the naive claim "one power of p per step, hence
  `p^(r+1) ∣ h+1`" is FALSE.  Iterating the substitution shows the congruence constants
  drift: with `S_1 = 1`, `S_2 = 1+p`, `S_3 = 1+p+2p^2`, ... one gets `p^k ∣ h + S_k` and
  `S_{k+1} = S_k + p^k*C_k` with `C_k = (p*S_k^2 - S_k + 1)/p^k`, and already `S_4 > p^4`,
  so the size bound `p^k ≤ h + S_k` is vacuous for large `k`.  The argument below uses the
  square-sandwich (step 3) instead and needs no unbounded descent.  The first two
  descent steps are kept as reusable lemmas.
-/

namespace A308394

/-- Substituting `q = p*h + 1` into `p^r = q*h + 1`. -/
theorem s_one_elim {p q r h : ℕ} (hpr : p ^ r = q * h + 1) (hq : q = p * h + 1) :
    p ^ r = p * h ^ 2 + h + 1 := by
  rw [hq] at hpr
  have e : (p * h + 1) * h + 1 = p * h ^ 2 + h + 1 := by ring
  rwa [e] at hpr

/-- Step 1: `r = 1` is impossible (`p = p*h^2 + h + 1 ≥ 4p + 3` for `h ≥ 2`). -/
theorem s_one_r_eq_one_false {p h : ℕ} (hh : 2 ≤ h)
    (hm : p = p * h ^ 2 + h + 1) : False := by
  have h4 : 4 ≤ h ^ 2 := by nlinarith
  nlinarith

/-- Step 2: reducing `p^r = p*h^2 + h + 1` mod `p` (with `1 ≤ r`) gives `p ∣ h + 1`. -/
theorem s_one_p_dvd_h_add_one {p r h : ℕ} (_hp : p.Prime) (hr : 1 ≤ r)
    (hm : p ^ r = p * h ^ 2 + h + 1) : p ∣ h + 1 := by
  have hpv : p ∣ p ^ r := ⟨p ^ (r - 1), by rw [← pow_succ']; congr 1; omega⟩
  have hb : p ∣ p * h ^ 2 := ⟨h ^ 2, by ring⟩
  have ha : p ∣ p * h ^ 2 + (h + 1) := by
    have e : p ^ r = p * h ^ 2 + (h + 1) := by rw [hm]; ring
    rw [e] at hpv
    exact hpv
  exact (Nat.dvd_add_iff_right hb).mpr ha

/-- Step 3 (second descent step): with `h + 1 = p*a` and `p^(r-1) = h^2 + a`, `r ≥ 2`,
one gets `p ∣ a + 1` (the "drift" starts after this step). -/
theorem s_one_next_step {p r h a : ℕ} (_hp : p.Prime) (hr : 2 ≤ r) (ha : p * a = h + 1)
    (he : p ^ (r - 1) = h ^ 2 + a) : p ∣ a + 1 := by
  -- p^(r-1) + 2*p*a = p^2*a^2 + a + 1, with no subtraction
  have key : p ^ (r - 1) + p * (2 * a) = p ^ 2 * a ^ 2 + a + 1 := by
    have ha' : p * a = h + 1 := ha
    have e1 : h ^ 2 + 2 * (h + 1) = (h + 1) ^ 2 + 1 := by ring
    have e2 : h ^ 2 + 2 * (p * a) = (p * a) ^ 2 + 1 := by rw [ha']; ring
    have h1 : p ^ (r - 1) = h ^ 2 + a := he
    calc p ^ (r - 1) + p * (2 * a)
        = h ^ 2 + a + p * (2 * a) := by rw [h1]
      _ = h ^ 2 + 2 * (p * a) + a := by ring
      _ = (p * a) ^ 2 + 1 + a := by rw [e2]
      _ = p ^ 2 * a ^ 2 + a + 1 := by ring
  have hpleft : p ∣ p ^ (r - 1) + p * (2 * a) := by
    have h1 : p ∣ p ^ (r - 1) := ⟨p ^ (r - 2), by rw [← pow_succ']; congr 1; omega⟩
    have h2 : p ∣ p * (2 * a) := ⟨2 * a, rfl⟩
    exact Nat.dvd_add h1 h2
  rw [key] at hpleft
  have hb : p ∣ p ^ 2 * a ^ 2 := ⟨p * a ^ 2, by ring⟩
  exact (Nat.dvd_add_iff_right hb).mpr hpleft

/-- `(x)^2 - 1 = (x+1)*(x-1)` in `ℕ`, specialised form used below. -/
theorem sq_sub_one (x : ℕ) : x ^ 2 - 1 = (x + 1) * (x - 1) := by
  have := Nat.sq_sub_sq x 1
  simpa using this

/-- **Main lemma**: A308394 H2 in the case `s = 1` has no solutions. -/
theorem s_eq_one : ∀ p q r h : ℕ, p.Prime → q.Prime → 2 < p → p < q → 1 < h → Even h → 0 < r →
    p ^ r = q * h + 1 → q = p * h + 1 → False := by
  intro p q r h hp hq hp2 _hpq hh _heven hr hpr hqeq
  have hh2 : 2 ≤ h := hh
  have hp3 : 3 ≤ p := hp2
  -- (E)
  have hmain : p ^ r = p * h ^ 2 + h + 1 := s_one_elim hpr hqeq
  -- r ≠ 1
  have hrne1 : r ≠ 1 := by
    intro h1
    refine s_one_r_eq_one_false (p := p) hh2 ?_
    rw [h1] at hmain
    simpa using hmain
  have hr2 : 2 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  -- (2) p ∣ h + 1
  have hpdvd : p ∣ h + 1 := s_one_p_dvd_h_add_one hp hr1 hmain
  obtain ⟨a, ha⟩ : ∃ a, h + 1 = p * a := hpdvd
  have hpdvd' : p ∣ h + 1 := ⟨a, ha⟩
  have ha' : p * a = h + 1 := ha.symm
  have ha1 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · rw [h0, mul_zero] at ha'
      omega
    · exact hpos
  have h3a : 3 * a ≤ h + 1 := by nlinarith [ha', hp3]
  have ha_lt : a < h := by omega
  -- (3) p^(r-1) = h^2 + a
  have hpoweq : p ^ (r - 1) = h ^ 2 + a := by
    refine Nat.mul_left_cancel hp.pos ?_
    calc p * p ^ (r - 1) = p ^ r := by rw [← pow_succ']; congr 1; omega
      _ = p * h ^ 2 + h + 1 := hmain
      _ = p * (h ^ 2 + a) := by rw [mul_add, ha']; ring
  have hs1 : h ^ 2 < p ^ (r - 1) := by rw [hpoweq]; omega
  have hs2 : p ^ (r - 1) < (h + 1) ^ 2 := by rw [hpoweq]; nlinarith [ha_lt]
  -- (4) r - 1 is odd
  have hrodd : Odd (r - 1) := by
    rcases Nat.even_or_odd (r - 1) with he | ho
    · exfalso
      obtain ⟨v, hv⟩ := he
      have hv2 : p ^ (r - 1) = (p ^ v) ^ 2 := by rw [hv, pow_add, pow_two]
      rw [hv2] at hs1 hs2
      have e1 : h < p ^ v := by
        rcases Nat.lt_or_ge h (p ^ v) with hlt | hge
        · exact hlt
        · exfalso
          have hs : (p ^ v) ^ 2 ≤ h ^ 2 := Nat.pow_le_pow_left hge 2
          omega
      have e2 : p ^ v < h + 1 := by
        rcases Nat.lt_or_ge (p ^ v) (h + 1) with hlt | hge
        · exact hlt
        · exfalso
          have hs : (h + 1) ^ 2 ≤ (p ^ v) ^ 2 := Nat.pow_le_pow_left hge 2
          omega
      omega
    · exact ho
  obtain ⟨w, hw⟩ := hrodd
  have hru : r = 2 * (w + 1) := by omega
  set u := w + 1 with hu
  have hu1 : 1 ≤ u := by omega
  have h2u : r = 2 * u := by rw [hu]; exact hru
  -- (5i) h < p^u
  have hlt_pu : h < p ^ u := by
    have e2 : (p ^ u) ^ 2 = p ^ (2 * u) := (pow_mul' p 2 u).symm
    have e1 : h ^ 2 < (p ^ u) ^ 2 := by
      rw [e2]
      have hlt : r - 1 < 2 * u := by omega
      have h1 : p ^ (r - 1) < p ^ (2 * u) := Nat.pow_lt_pow_right hp.one_lt hlt
      omega
    exact (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp e1
  -- (5ii) p^(u-1) ≤ h
  set m := p ^ (u - 1) with hm
  have hmp : m * p = p ^ u := by
    rw [hm]
    rw [← pow_succ, show u - 1 + 1 = u by omega]
  have hm_eq : m ^ 2 * p = p ^ (2 * u - 1) := by
    have e : 2 * u - 1 = 2 * (u - 1) + 1 := by omega
    have hR : p ^ (2 * u - 1) = p ^ (2 * (u - 1)) * p := by rw [e, pow_succ]
    have hL : m ^ 2 = p ^ (2 * (u - 1)) := by
      rw [hm]
      exact (pow_mul' p 2 (u - 1)).symm
    rw [hR, hL]
  have hle_m : m ≤ h := by
    by_contra hcon
    push Not at hcon
    have h1 : (h + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega : h + 1 ≤ m) 2
    have h2 : m ^ 2 * 3 ≤ m ^ 2 * p := Nat.mul_le_mul_left _ hp3
    have h3 : m ^ 2 * 3 ≤ p ^ (2 * u - 1) := by rw [← hm_eq]; exact h2
    have h4 : p ^ (2 * u - 1) < (h + 1) ^ 2 := by
      have e : 2 * u - 1 = r - 1 := by omega
      rw [e]; exact hs2
    omega
  -- (6) p^u < q < p^(u+1)
  have hq_gt : p ^ u < q := by
    rw [hqeq]
    have hpu : p ^ u = p * m := by rw [← hmp, mul_comm]
    rw [hpu]
    have := Nat.mul_le_mul_left p hle_m
    omega
  have hq_lt : q < p ^ (u + 1) := by
    rw [hqeq]
    have h1 : p * (h + 1) ≤ p * p ^ u := Nat.mul_le_mul_left p (by omega)
    rw [← pow_succ'] at h1
    have h2 : p * (h + 1) = p * h + p := by ring
    omega
  -- (7) q ∣ p^(2u) - 1
  have hpu_eq : p ^ (2 * u) = q * h + 1 := by rw [← h2u]; exact hpr
  have hq_dvd : q ∣ p ^ (2 * u) - 1 := ⟨h, by omega⟩
  have hfactor : p ^ (2 * u) - 1 = (p ^ u - 1) * (p ^ u + 1) := by
    have e : p ^ (2 * u) = (p ^ u) ^ 2 := pow_mul' p 2 u
    rw [e, sq_sub_one, mul_comm]
  have hcases : q ∣ p ^ u - 1 ∨ q ∣ p ^ u + 1 := by
    have h : q ∣ (p ^ u - 1) * (p ^ u + 1) := hfactor ▸ hq_dvd
    exact (Nat.Prime.dvd_mul hq).mp h
  rcases hcases with hA | hB
  · -- q ∣ p^u - 1 is impossible: 0 < p^u - 1 < q
    have hpos : 0 < p ^ u - 1 := by
      have h1 : 1 < p ^ u := by
        calc 1 < p := hp.one_lt
          _ = p ^ 1 := by ring
          _ ≤ p ^ u := Nat.pow_le_pow_right hp.pos hu1
      omega
    have hle := Nat.le_of_dvd hpos hA
    omega
  · -- q ∣ p^u + 1 forces q = p^u + 1
    obtain ⟨s, hs⟩ : ∃ s, p ^ u + 1 = q * s := hB
    have hpu_ge : 1 ≤ p ^ u := Nat.one_le_pow _ _ hp.pos
    have hs1 : s = 1 := by
      rcases Nat.lt_or_ge s 2 with hlt | hge
      · have hspos : 0 < s := by
          rcases Nat.eq_zero_or_pos s with h0 | hpos
          · rw [h0, mul_zero] at hs
            omega
          · exact hpos
        omega
      · exfalso
        have h2q : 2 * q ≤ q * s := by
          calc 2 * q = q * 2 := by ring
            _ ≤ q * s := Nat.mul_le_mul_left q hge
        omega
    rw [hs1, mul_one] at hs
    -- q = p^u + 1, so p*h = p^u, hence h = p^(u-1)
    have hph : p * h = p ^ u := by omega
    have hhp : h = p ^ (u - 1) := by
      have hsu : (u - 1) + 1 = u := by omega
      have e : p ^ u = p * p ^ (u - 1) := by
        calc p ^ u = p ^ ((u - 1) + 1) := by rw [hsu]
          _ = p ^ (u - 1) * p := by rw [pow_succ]
          _ = p * p ^ (u - 1) := by rw [mul_comm]
      rw [e] at hph
      exact Nat.mul_left_cancel hp.pos hph
    rcases Nat.lt_or_ge u 2 with hu | hu
    · -- u = 1 gives h = 1
      have : p ^ (u - 1) = 1 := by rw [show u - 1 = 0 by omega, pow_zero]
      omega
    · -- u ≥ 2: p ∣ h and p ∣ h + 1, so p ∣ 1
      have hpdvdh : p ∣ h := by
        rw [hhp]
        exact ⟨p ^ (u - 2), by rw [← pow_succ']; congr 1; omega⟩
      have hone : p ∣ h + 1 - h := Nat.dvd_sub hpdvd' hpdvdh
      have he1 : h + 1 - h = 1 := by omega
      rw [he1] at hone
      exact hp.not_dvd_one hone

end A308394

namespace OMA.R_oeis_a308394_R2
open OMA.S_oeis_a308394

/-- Exclude nonunit cofactors in the remaining residue class for base two. -/
def H1 : Prop := ∀ q r s h : ℕ, q.Prime → q % 8 = 3 → 1 < h →
    0 < r → 0 < s → 2^r = q*h+1 → q^s = 2*h+1 → False

/-- The `s ≥ 2` slice of the odd-prime core: Bennett's open content. -/
def H2 : Prop := ∀ p q r s h : ℕ, p.Prime → q.Prime → 2 < p → p < q →
    1 < h → Even h → 0 < r → 2 ≤ s → p^r = q*h+1 → q^s = p*h+1 →
    p*q*h = 2184

lemma factor_rep {p a N : ℕ} (ha : 0 < a) (hN : 0 < N)
    (e : N = p^a-p) : ∃ r : ℕ, 0 < r ∧ N = p*(p^r-1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  refine ⟨r,?_,?_⟩
  · by_contra! h
    have : r=0 := by omega
    simp [this] at e
    omega
  · simpa [pow_succ, Nat.mul_sub, Nat.mul_comm] using e

lemma two_base_residue {q r s h : ℕ} (hq : q.Prime) (lt : 2 < q) (hh : 0 < h)
    (e : 2^r = q*h+1) (e' : q^s = 2*h+1) : q % 8 = 3 := by
  have big : 2 ≤ r := by
    by_contra! small
    have hqh := Nat.le_mul_of_pos_right q hh
    interval_cases r <;> norm_num at e <;> omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le big
  have hm : (2^(r+1))%8=0 := by
    rw [show r+1=3+d by omega, pow_add]
    simp
  have sum : q^(s+1)+2 = 2^(r+1)+q := by
    rw [pow_succ, pow_succ, e, e']
    ring
  have oddq := hq.eq_two_or_odd.resolve_left (by omega)
  have sq : q^2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have hz : q%8=1 ∨ q%8=3 ∨ q%8=5 ∨ q%8=7 := by
      omega
    rcases hz with hz|hz|hz|hz <;> rw [hz] <;> decide
  have evenpow (k : ℕ) : q^(2*k)%8 = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih, sq]
  have hmod := congrArg (· % 8) sum
  change (q^(s+1)+2)%8=(2^(r+1)+q)%8 at hmod
  rw [Nat.add_mod (2^(r+1)), hm, zero_add, Nat.mod_mod] at hmod
  by_cases hs : (s+1)%2=0
  · rw [show s+1=2*((s+1)/2) by omega, Nat.add_mod, evenpow] at hmod
    omega
  · have hodd : q^(s+1)%8=q%8 := by
      rw [show s+1=2*((s+1)/2)+1 by omega, pow_succ, Nat.mul_mod, evenpow]
      simp
    rw [Nat.add_mod, hodd] at hmod
    omega

lemma ordered (one : H1) (two : H2) {p q a b N : ℕ}
    (hp : p.Prime) (hq : q.Prime) (lt : p<q) (ha : 0<a) (hb : 0<b)
    (pos : 0<N) (ea : N=p^a-p) (eb : N=q^b-q) : N=6 ∨ N=2184 := by
  obtain ⟨r,hr,er⟩ := factor_rep ha pos ea
  obtain ⟨s,hs,es⟩ := factor_rep hb pos eb
  have hd : q ∣ p*(p^r-1) := er ▸ (es ▸ dvd_mul_right q (q^s-1) : q ∣ N)
  have hnd : ¬ q ∣ p := fun h => lt.not_ge (Nat.le_of_dvd hp.pos h)
  obtain ⟨h,eh⟩ := (hq.dvd_mul.mp hd).resolve_left hnd
  have ep := Nat.one_le_pow r p hp.pos
  have eq := Nat.one_le_pow s q hq.pos
  have left : p^r=q*h+1 := by omega
  have val : N=p*q*h := by rw [er,eh]; ring
  have ee : q*(q^s-1)=q*(p*h) := by rw [← es,val]; ring
  have right : q^s=p*h+1 := by
    have := Nat.eq_of_mul_eq_mul_left hq.pos ee
    omega
  have hh : 0<h := by
    by_contra! small
    simp [show h=0 by omega] at val
    omega
  by_cases hu : h=1
  · subst h
    simp only [Nat.mul_one] at val right left
    have qb : q ≤ q^s := by
      simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ s by omega)
    have succ : q=p+1 := by omega
    have pe := hp.eq_two_or_odd
    have qe := hq.eq_two_or_odd
    obtain h | hi := pe
    · subst p
      have : q=3 := by omega
      simp [val,this]
    · have := hp.two_le
      omega
  · by_cases p2 : p=2
    · subst p
      exact (one q r s h hq (two_base_residue hq lt hh left right) (by omega)
        hr hs left right).elim
    · right
      have op := hp.eq_two_or_odd.resolve_left p2
      have oq := hq.eq_two_or_odd.resolve_left (by have := hp.two_le; omega)
      have even : Even h := by
        have hi : p^r%2=1 := by rw [Nat.pow_mod, op]; simp
        have e := congrArg (·%2) left
        change p^r%2=(q*h+1)%2 at e
        rw [Nat.add_mod, Nat.mul_mod, oq, one_mul] at e
        exact ⟨h/2, by omega⟩
      rcases Nat.lt_or_ge s 2 with hlt2 | hge
      · have hs1 : s = 1 := by omega
        subst hs1
        exact (A308394.s_eq_one p q r h hp hq (by have := hp.two_le; omega) lt (by omega)
          even hr left (by simpa using right)).elim
      · exact val.trans (two p q r s h hp hq (by have := hp.two_le; omega) lt (by omega)
          even hr hge left right)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308394.main := by
  intro one two N pos
  constructor
  · rintro ⟨p,a,q,b,hp,hq,ha,hb,ne,ea,eb⟩
    rcases lt_trichotomy p q with lt|h|lt
    · exact ordered one two hp hq lt ha hb pos ea eb
    · subst q
      have pa : p ≤ p^a := by simpa using Nat.pow_le_pow_right hp.pos ha
      have pb : p ≤ p^b := by simpa using Nat.pow_le_pow_right hp.pos hb
      have e := Nat.pow_right_injective hp.two_le (show p^a=p^b by omega)
      exact (ne (by rw [e])).elim
    · exact ordered one two hq hp lt hb ha pos eb ea
  · rintro (rfl|rfl)
    · exact ⟨2,3,3,2,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
    · exact ⟨3,7,13,3,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

end OMA.R_oeis_a308394_R2
