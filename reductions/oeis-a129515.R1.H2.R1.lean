import OMAReductions.R_oeis_a129515_R1
import Mathlib

/-!
# Two-parameter four-branch complementary reduction for OEIS A129515 (Erdos Problem 730)

Target: `OMA.R_oeis_a129515_R1.H2` (upstream statement by @bear20252026, upstream R1
reduction by @gblacher2, R1.H1 by @absane).

Prior art note: Erdos Problem 730 was solved with lower bound `>> X^(1/2)` by Liam Price
and GPT Pro using a single quadratic family, with infinitude formalized in Lean by Will
Blair (`PALOMAR-2026-08-22-000001`). This reduction formalizes an original two-parameter
complementary family `f_u(t) = t * (2 * u * t + 1 - u)` with `2 * f_u(t) - 1 = (2 * u * t + 1) * (2 * t - 1)`,
developed for the stronger density bound `>> X^(11/20)` (also in fixed arithmetic progressions
and fixed relative intervals).

Proved inside this reduction:
1. `Binomial730Branches`: exact base-`p` carry safety for all four linear branches
   (`branch_P_safe`, `branch_S_safe`, `branch_Q_safe`, `branch_R_safe`) and the exact
   pointwise complementarity law `qr_complement` showing that for odd `u >= 3` and
   `Nat.Coprime p u`, the Q-branch and R-branch modular conditions on `c^2 % (2 * u)`
   are logical complements.
2. `Binomial730Bridge`: exact Kummer four-branch criterion (`four_branch_criterion`)
   reducing equality of all base-`p` carry predicates between `f_u(t) - 1` and `f_u(t)`
   to the four linear factors, automatic elimination of `p = 2` (`two_dvd_centralBinom`),
   automatic elimination of all primes `p > M^9` in branches P and S and of the margin
   inequalities in branches Q and R (`large_Q_margin`, `large_R_margin`), nonemptiness
   of the rough squarefree modulus family (`U_nonempty` via Bertrand's postulate), plus
   the collision-spacing lemmas `squarefree_mul_not_sq` and `f_strictMono`.
3. `OMA.R_oeis_a129515_R1_H2_R1.main`: splits the target cleanly into two analytic
   counting bounds on the dyadic box `U(M) x [M^9, 2 * M^9)`:
   - `H1` (uniform fixed-`u` four-branch sieve for `p <= M^9`, budget `< 695/1000`), and
   - `H2` (averaged large-prime Q/R residue tail for `p > M^9` with zero carry predicates,
     budget `<= 305/1000`).

Modules: `Binomial730Branches` (agent_theoretical, frozen SHA256
`c689c8550c5bf90ab231692cedf6050eb0cc6a8de32ba283d2882fc8d27914ed`) and
`Binomial730Bridge` / `OMA.R_oeis_a129515_R1_H2_R1` (agent_independent).
-/

namespace Binomial730Branches

private theorem residue_alternatives {x u : ℕ} (hu : 0 < u) :
    x % (2*u) = x % u ∨ x % (2*u) = x % u + u := by
  have hr := Nat.mod_lt x (show 0 < 2*u by omega)
  have he := Nat.mod_mod_of_dvd x (show u ∣ 2*u from dvd_mul_left _ _)
  by_cases hs : x % (2*u) < u
  · rw [Nat.mod_eq_of_lt hs] at he
    exact Or.inl he
  · rw [Nat.mod_eq_sub_mod (by omega : x % (2*u) ≥ u), Nat.mod_eq_of_lt (by omega)] at he
    exact Or.inr (by omega)

theorem qr_complement {u p cQ cR : ℕ} (hu : Odd u) (hu3 : 3 ≤ u) (hQ : Even cQ) (hR : Odd cR) (hcpQ : p * cQ % u = 1 % u) (hcpR : p * cR % u = 1 % u) (hpu : Nat.Coprime p u) : (cQ ^ 2 % (2 * u) ≤ u) ↔ (u < cR ^ 2 % (2 * u)) := by
  have _ := hu
  have he : cQ ≡ cR [MOD u] :=
    Nat.ModEq.cancel_left_of_coprime hpu.symm (hcpQ.trans hcpR.symm)
  have he2 : cQ^2 % u = cR^2 % u := he.pow 2
  have hpos : 0 < cR^2 % u := by
    have hh := Nat.ModEq.pow 2 (show p * cR ≡ 1 [MOD u] from hcpR)
    rw [mul_pow, one_pow] at hh
    change (p^2*cR^2) % u = 1 % u at hh
    rw [Nat.mul_mod, Nat.mod_eq_of_lt (by omega : 1 < u)] at hh
    by_contra! h
    rw [show cR^2 % u = 0 by omega, mul_zero, Nat.zero_mod] at hh
    contradiction
  have hlt := Nat.mod_lt (cR^2) (show 0 < u by omega)
  have hne : cQ^2 % (2*u) ≠ cR^2 % (2*u) := by
    intro hg
    have hh := congrArg (fun z : ℕ => z % 2) hg
    have hd : 2 ∣ 2*u := dvd_mul_right _ _
    rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd, Nat.pow_mod, Nat.pow_mod cR,
      Nat.even_iff.mp hQ, Nat.odd_iff.mp hR] at hh
    contradiction
  have hq := residue_alternatives (x := cQ^2) (show 0 < u by omega)
  have hr := residue_alternatives (x := cR^2) (show 0 < u by omega)
  omega

private theorem upper_half {z m D k : ℕ} (hD : 0 < D)
    (hl : D * (2*k+1) * m ≤ 2*(D*z))
    (hr : D*z < D*(k+1)*m) :
    m ≤ 2*(z%m) := by
  have hl' : 2*(k*m)+m ≤ 2*z := by
    apply Nat.le_of_mul_le_mul_left _ hD
    nlinarith only [hl]
  have hr' : z < (k+1)*m := by
    rw [mul_assoc] at hr
    exact lt_of_mul_lt_mul_left' hr
  have hdiv := Nat.div_eq_of_lt_le (show k*m ≤ z by omega) hr'
  have := Nat.div_add_mod z m
  rw [hdiv, mul_comm m k] at this
  omega

private theorem factor_id {u t : ℕ} (hu : 3 ≤ u) (ht : 1 ≤ t) :
    2 * (t * (2*u*t+1-u) - 1) + 1 = (2*u*t+1)*(2*t-1) := by
  have ha : u ≤ 2*u*t := by nlinarith
  have hb : 1 ≤ 2*u*t+1-u := by omega
  have hc : 1 ≤ t * (2*u*t+1-u) := Nat.mul_pos ht hb
  have he := Nat.sub_add_cancel (by omega : u ≤ 2*u*t+1)
  have hf := Nat.sub_add_cancel (by omega : 1 ≤ 2*t)
  have hg := Nat.sub_add_cancel hc
  nlinarith only [hg, congrArg (fun z => z*t) he, congrArg (fun z => z*(2*u*t+1)) hf]

theorem branch_P_safe {u t p : ℕ} (hu : 3 ≤ u) (ht : 1 ≤ t) (hp : p.Prime) (_hp2 : 2 < p) (hd : p ∣ t) (hbig : 2 * (u - 1) * (t / p) < p) : p ^ 2 ≤ 2 * ((t * (2 * u * t + 1 - u)) % p ^ 2) := by
  let c := t / p
  have hc : p*c = t := Nat.mul_div_cancel' hd
  have hcp : 0 < c := Nat.pos_of_mul_pos_left (by omega : 0 < p*c)
  let k := 2*u*c^2 - 1
  have hk : k+1 = 2*u*c^2 := Nat.sub_add_cancel (by
    have hu' : 0 < u := by omega
    exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hs : 2*u*t+1-u+(u-1) = 2*u*t := by
    have : u ≤ 2*u*t := by nlinarith
    omega
  have he : t*(2*u*t+1-u)+(u-1)*c*p = (k+1)*p^2 := by
    calc
      _ = t*(2*u*t+1-u+(u-1)) := by rw [← hc]; ring
      _ = _ := by rw [hs, hk, ← hc]; ring
  have hl := Nat.mul_lt_mul_of_pos_right hbig hp.pos
  have hr : 0 < (u-1)*c*p := by
    have := hp.pos
    have : 0 < u-1 := by omega
    positivity
  change 2*(u-1)*c*p < p*p at hl
  apply upper_half (D := 1) (k := k) (by decide)
  · nlinarith only [he, hl]
  · nlinarith only [he, hr]

theorem branch_S_safe {u t p : ℕ} (hu : Odd u) (hu3 : 3 ≤ u) (ht : 1 ≤ t) (hp : p.Prime) (hp2 : 2 < p) (hd : p ∣ 2 * t - 1) (hbig : (u + 1) * ((2 * t - 1) / p) < p) : p ^ 2 ≤ 2 * ((t * (2 * u * t + 1 - u) - 1) % p ^ 2) := by
  let c := (2*t-1) / p
  have hc : p*c = 2*t-1 := Nat.mul_div_cancel' hd
  have ho : Odd c := by
    have h₁ : (p*c)%2 = 1 := by omega
    rw [Nat.mul_mod, Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)), one_mul, Nat.mod_mod] at h₁
    exact Nat.odd_iff.mpr h₁
  obtain ⟨k,hk⟩ := (show Odd (u*c^2) from hu.mul ho.pow)
  have he : 2*(t*(2*u*t+1-u)-1)+1 = (2*k+1)*p^2+(u+1)*c*p := by
    rw [factor_id hu3 ht, ← hk]
    have hs : 2*t = p*c+1 := by omega
    rw [← hc, show 2*u*t=2*t*u by ring, hs]
    ring
  have hl : 1 ≤ (u+1)*c*p := by
    have hcp : 0 < c := Nat.pos_of_mul_pos_left (by omega : 0 < p*c)
    have := hp.pos
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hr : (u+1)*c*p < p*p := Nat.mul_lt_mul_of_pos_right hbig hp.pos
  apply upper_half (D := 2) (k := k) (by decide)
  · nlinarith only [he, hl]
  · nlinarith only [he, hr]

theorem branch_Q_safe {u t p : ℕ} (_hu : Odd u) (hu3 : 3 ≤ u) (ht : 1 ≤ t) (hp : p.Prime) (_hp2 : 2 < p) (_hpu : ¬ p ∣ u) (hd : p ∣ 2 * u * t + 1 - u) (hres : u < ((2 * u * t + 1 - u) / p) ^ 2 % (2 * u)) (hsmall : (u - 1) * ((2 * u * t + 1 - u) / p) < (2 * u - ((2 * u * t + 1 - u) / p) ^ 2 % (2 * u)) * p) : p ^ 2 ≤ 2 * ((t * (2 * u * t + 1 - u)) % p ^ 2) := by
  let c := (2*u*t+1-u) / p
  let k := c^2/(2*u)
  let r := c^2%(2*u)
  have hc : p*c = 2*u*t+1-u := Nat.mul_div_cancel' hd
  have hr : r < 2*u := Nat.mod_lt _ (by omega)
  have hk : 2*u*k+r=c^2 := Nat.div_add_mod _ _
  have hs : 2*u*t = p*c+(u-1) := by
    rw [hc]
    have : u ≤ 2*u*t := by nlinarith
    omega
  have he : 2*u*(t*(2*u*t+1-u)) = (2*u*k+r)*p^2+(u-1)*c*p := by
    calc
      _ = 2*u*t*(p*c) := by rw [hc]; ring
      _ = _ := by rw [hs, hk]; ring
  change u < r at hres
  change (u-1)*c < (2*u-r)*p at hsmall
  have hl := Nat.mul_le_mul_right (p^2) hres.le
  have hh := Nat.mul_lt_mul_of_pos_right hsmall hp.pos
  have ht' := congrArg (fun z : ℕ => z*p^2) (Nat.sub_add_cancel hr.le)
  apply upper_half (D := 2*u) (k := k) (by omega)
  · nlinarith only [he, hl, Nat.zero_le ((u-1)*c*p)]
  · nlinarith only [he, hh, ht']

theorem branch_R_safe {u t p : ℕ} (_hu : Odd u) (hu3 : 3 ≤ u) (ht : 1 ≤ t) (hp : p.Prime) (_hp2 : 2 < p) (_hpu : ¬ p ∣ u) (hd : p ∣ 2 * u * t + 1) (hres : u < ((2 * u * t + 1) / p) ^ 2 % (2 * u)) (hsmall : (u + 1) * ((2 * u * t + 1) / p) + u < (((2 * u * t + 1) / p) ^ 2 % (2 * u) - u) * p) : p ^ 2 ≤ 2 * ((t * (2 * u * t + 1 - u) - 1) % p ^ 2) := by
  let c := (2*u*t+1) / p
  let k := c^2/(2*u)
  let r := c^2%(2*u)
  have hc : p*c = 2*u*t+1 := Nat.mul_div_cancel' hd
  have hr : r < 2*u := Nat.mod_lt _ (by omega)
  have hk : 2*u*k+r=c^2 := Nat.div_add_mod _ _
  have hs : u*(2*t-1)+(u+1)=p*c := by
    rw [hc]
    have h := congrArg (fun z : ℕ => u*z) (Nat.sub_add_cancel (by omega : 1 ≤ 2*t))
    nlinarith only [h]
  have he : 2*u*(t*(2*u*t+1-u)-1)+(u+1)*c*p+u = (2*u*k+r)*p^2 := by
    calc
      _ = u*(2*(t*(2*u*t+1-u)-1)+1)+(u+1)*(p*c) := by ring
      _ = (u*(2*t-1)+(u+1))*(p*c) := by rw [factor_id hu3 ht, ← hc]; ring
      _ = _ := by rw [hs, hk]; ring
  change u < r at hres
  change (u+1)*c+u < (r-u)*p at hsmall
  have hl := Nat.mul_lt_mul_of_pos_right hsmall hp.pos
  have ht' := congrArg (fun z : ℕ => z*p^2) (Nat.sub_add_cancel hres.le)
  have hh := Nat.mul_lt_mul_of_pos_right hr (pow_pos hp.pos 2)
  have hu' := Nat.mul_le_mul_left u hp.pos
  apply upper_half (D := 2*u) (k := k) (by omega)
  · nlinarith only [he, hl, ht', hu']
  · nlinarith only [he, hh, Nat.zero_le ((u+1)*c*p+u)]

end Binomial730Branches

namespace Binomial730Bridge

theorem factor_identity {u t : ℕ} (hu : 1 ≤ u) (ht : 1 ≤ t) :
    2 * (t * (2 * u * t + 1 - u) - 1) + 1 = (2 * u * t + 1) * (2 * t - 1) := by
  have h1 : u ≤ 2 * u * t + 1 := by
    have : u ≤ 2 * u * t := by nlinarith
    omega
  have h2 : 1 ≤ 2 * t := by omega
  have h3 : 1 ≤ t * (2 * u * t + 1 - u) := by
    have h2ut : 2 * u ≤ 2 * u * t := Nat.le_mul_of_pos_right (2 * u) (by omega)
    have : 1 ≤ 2 * u * t + 1 - u := by omega
    exact Nat.mul_pos ht this
  zify [h1, h2, h3]
  ring

theorem two_dvd_centralBinom {n : ℕ} (hn : 1 ≤ n) : 2 ∣ n.centralBinom := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine ⟨(2 * k + 1).choose k, ?_⟩
  rw [Nat.centralBinom, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ]
  have hsym : (2 * k + 1).choose k.succ = (2 * k + 1).choose k := by
    have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    simpa [show 2 * k + 1 - k = k.succ by omega] using this
  rw [hsym]
  omega

theorem not_dvd_u_of_dvd_Q {u t p : ℕ} (_hu : 1 ≤ u) (ht : 1 ≤ t) (hp : p.Prime)
    (hd : p ∣ 2 * u * t + 1 - u) : ¬ p ∣ u := by
  intro hpu
  have hle : u ≤ 2 * u * t + 1 := by nlinarith
  have hsum : p ∣ 2 * u * t + 1 := by
    have := Nat.dvd_add hd hpu
    rwa [Nat.sub_add_cancel hle] at this
  have hmul : p ∣ 2 * u * t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpu 2) t
  have h1 : p ∣ 1 := (Nat.dvd_add_right hmul).mp hsum
  exact hp.not_dvd_one h1

theorem not_dvd_u_of_dvd_R {u t p : ℕ} (hp : p.Prime)
    (hd : p ∣ 2 * u * t + 1) : ¬ p ∣ u := by
  intro hpu
  have hmul : p ∣ 2 * u * t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpu 2) t
  have h1 : p ∣ 1 := (Nat.dvd_add_right hmul).mp hd
  exact hp.not_dvd_one h1

/-- Distinct squarefree natural numbers never have a square product, grounding the
collision-spacing argument for the two-parameter quadratic family. -/
theorem squarefree_mul_not_sq {u v : ℕ} (hu : Squarefree u) (hv : Squarefree v) (hne : u ≠ v) :
    ¬ ∃ w : ℕ, u * v = w ^ 2 := by
  rintro ⟨w, hw⟩
  have huv_ne : u * v ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with rfl | rfl
    · exact hu.ne_zero rfl
    · exact hv.ne_zero rfl
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0] at hw; exact huv_ne hw
  apply hne
  apply Nat.eq_of_factorization_eq hu.ne_zero hv.ne_zero
  intro p
  by_cases hp : p.Prime
  · have hf := congrArg (fun x => x.factorization p) hw
    rw [Nat.factorization_mul hu.ne_zero hv.ne_zero, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hf
    have hle_u : u.factorization p ≤ 1 := by
      by_contra! h2
      have hd : p ^ 2 ∣ u := (hp.pow_dvd_iff_le_factorization hu.ne_zero).mpr h2
      have hunit := hu p (by simpa [sq] using hd)
      exact hp.not_isUnit hunit
    have hle_v : v.factorization p ≤ 1 := by
      by_contra! h2
      have hd : p ^ 2 ∣ v := (hp.pow_dvd_iff_le_factorization hv.ne_zero).mpr h2
      have hunit := hv p (by simpa [sq] using hd)
      exact hp.not_isUnit hunit
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- For each fixed `u >= 1`, the quadratic `f_u(t) = t * (2 * u * t + 1 - u)` is strictly
increasing for `t >= 1`. -/
theorem f_strictMono {u t₁ t₂ : ℕ} (hu : 1 ≤ u) (ht₁ : 1 ≤ t₁) (hlt : t₁ < t₂) :
    t₁ * (2 * u * t₁ + 1 - u) < t₂ * (2 * u * t₂ + 1 - u) := by
  have h1 : u ≤ 2 * u * t₁ + 1 := by
    have : u ≤ 2 * u * t₁ := by nlinarith
    omega
  have h2 : u ≤ 2 * u * t₂ + 1 := by
    have : u ≤ 2 * u * t₂ := by nlinarith
    omega
  have hdiff : (t₁ : ℤ) < t₂ := by exact_mod_cast hlt
  have huZ : (1 : ℤ) ≤ u := by exact_mod_cast hu
  have ht1Z : (1 : ℤ) ≤ t₁ := by exact_mod_cast ht₁
  have hfac : (t₂ : ℤ) * (2 * u * t₂ + 1 - u) - t₁ * (2 * u * t₁ + 1 - u) =
      (t₂ - t₁) * (2 * u * (t₁ + t₂) + 1 - u) := by ring
  have hpos : (0 : ℤ) < (t₂ - t₁) * (2 * u * (t₁ + t₂) + 1 - u) := by
    apply mul_pos (by linarith)
    have : (2 : ℤ) * u ≤ 2 * u * (t₁ + t₂) := by nlinarith
    linarith
  zify [h1, h2]
  linarith

/-- Exact Kummer four-branch criterion for `f = t * (2 * u * t + 1 - u)`:
all odd primes exceeding the branch safety thresholds are automatically discharged by
`Binomial730Branches`, and `p = 2` is discharged unconditionally by `two_dvd_centralBinom`. -/
theorem four_branch_criterion {u t : ℕ} (hu : Odd u) (hu3 : 3 ≤ u) (ht : 1 ≤ t)
    (hP : ∀ p : ℕ, p.Prime → 2 < p → p ∣ t → p ^ 2 ≤ 2 * (u - 1) * t →
      p ∣ (t * (2 * u * t + 1 - u)).centralBinom)
    (hS : ∀ p : ℕ, p.Prime → 2 < p → p ∣ 2 * t - 1 → p ^ 2 ≤ (u + 1) * (2 * t - 1) →
      p ∣ (t * (2 * u * t + 1 - u) - 1).centralBinom)
    (hQ : ∀ p : ℕ, p.Prime → 2 < p → p ∣ 2 * u * t + 1 - u →
      (((2 * u * t + 1 - u) / p) ^ 2 % (2 * u) ≤ u ∨
        (2 * u - ((2 * u * t + 1 - u) / p) ^ 2 % (2 * u)) * p ≤
          (u - 1) * ((2 * u * t + 1 - u) / p)) →
      p ∣ (t * (2 * u * t + 1 - u)).centralBinom)
    (hR : ∀ p : ℕ, p.Prime → 2 < p → p ∣ 2 * u * t + 1 →
      (((2 * u * t + 1) / p) ^ 2 % (2 * u) ≤ u ∨
        (((2 * u * t + 1) / p) ^ 2 % (2 * u) - u) * p ≤
          (u + 1) * ((2 * u * t + 1) / p) + u) →
      p ∣ (t * (2 * u * t + 1 - u) - 1).centralBinom) :
    ∀ p : ℕ, p.Prime →
      ((∃ i : ℕ, 0 < i ∧ p ^ i ≤ 2 * ((t * (2 * u * t + 1 - u) - 1) % p ^ i)) ↔
       (∃ i : ℕ, 0 < i ∧ p ^ i ≤ 2 * ((t * (2 * u * t + 1 - u)) % p ^ i))) := by
  let f := t * (2 * u * t + 1 - u)
  have h2ut : 2 * u ≤ 2 * u * t := Nat.le_mul_of_pos_right (2 * u) (by omega)
  have hQ2 : 2 ≤ 2 * u * t + 1 - u := by omega
  have hf2 : 2 ≤ f := by dsimp [f]; exact le_trans hQ2 (Nat.le_mul_of_pos_left _ (by omega))
  have hf_succ : (f - 1) + 1 = f := Nat.sub_add_cancel (by omega)
  have hsame : OMA.S_oeis_a129515.samePrimeFactors (f - 1) f := by
    have hsame' : OMA.S_oeis_a129515.samePrimeFactors (f - 1) ((f - 1) + 1) := by
      apply OMA.R_oeis_a129515_R1.samePrimeFactors_succ_of_dvd
      · intro p hp hpf
        rw [hf_succ] at hpf ⊢
        change p ∣ t * (2 * u * t + 1 - u) at hpf
        by_cases hp2 : p = 2
        · subst hp2; exact two_dvd_centralBinom (by omega)
        have hp2' : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
        rcases hp.dvd_mul.mp hpf with hpt | hpQ
        · by_cases hle : p ^ 2 ≤ 2 * (u - 1) * t
          · exact hP p hp hp2' hpt hle
          · have hlt : 2 * (u - 1) * t < p ^ 2 := by omega
            have hdiv : p * (t / p) = t := Nat.mul_div_cancel' hpt
            have hbig : 2 * (u - 1) * (t / p) < p := by
              have hp_pos : 0 < p := hp.pos
              nlinarith
            have hcarry := Binomial730Branches.branch_P_safe hu3 ht hp hp2' hpt hbig
            exact (OMA.R_oeis_a129515_R1.dvd_centralBinom_iff_carry hp).mpr ⟨2, by decide, hcarry⟩
        · by_cases hcond : ((2 * u * t + 1 - u) / p) ^ 2 % (2 * u) ≤ u ∨
              (2 * u - ((2 * u * t + 1 - u) / p) ^ 2 % (2 * u)) * p ≤
                (u - 1) * ((2 * u * t + 1 - u) / p)
          · exact hQ p hp hp2' hpQ hcond
          · have hres : u < ((2 * u * t + 1 - u) / p) ^ 2 % (2 * u) := by omega
            have hsmall : (u - 1) * ((2 * u * t + 1 - u) / p) <
                (2 * u - ((2 * u * t + 1 - u) / p) ^ 2 % (2 * u)) * p := by omega
            have hpu := not_dvd_u_of_dvd_Q (by omega) ht hp hpQ
            have hcarry := Binomial730Branches.branch_Q_safe hu hu3 ht hp hp2' hpu hpQ
              hres hsmall
            exact (OMA.R_oeis_a129515_R1.dvd_centralBinom_iff_carry hp).mpr ⟨2, by decide, hcarry⟩
      · intro p hp hpd
        by_cases hp2 : p = 2
        · subst hp2; exact two_dvd_centralBinom (by omega)
        have hp2' : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
        have hnot2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
        have hodd : p ∣ 2 * (f - 1) + 1 := (hp.dvd_mul.mp hpd).resolve_left hnot2
        have hfac : 2 * (f - 1) + 1 = (2 * u * t + 1) * (2 * t - 1) :=
          factor_identity (by omega) ht
        rw [hfac] at hodd
        rcases hp.dvd_mul.mp hodd with hpR | hpS
        · by_cases hcond : ((2 * u * t + 1) / p) ^ 2 % (2 * u) ≤ u ∨
              (((2 * u * t + 1) / p) ^ 2 % (2 * u) - u) * p ≤
                (u + 1) * ((2 * u * t + 1) / p) + u
          · exact hR p hp hp2' hpR hcond
          · have hres : u < ((2 * u * t + 1) / p) ^ 2 % (2 * u) := by omega
            have hsmall : (u + 1) * ((2 * u * t + 1) / p) + u <
                (((2 * u * t + 1) / p) ^ 2 % (2 * u) - u) * p := by omega
            have hpu := not_dvd_u_of_dvd_R hp hpR
            have hcarry := Binomial730Branches.branch_R_safe hu hu3 ht hp hp2' hpu hpR
              hres hsmall
            exact (OMA.R_oeis_a129515_R1.dvd_centralBinom_iff_carry hp).mpr ⟨2, by decide, hcarry⟩
        · by_cases hle : p ^ 2 ≤ (u + 1) * (2 * t - 1)
          · exact hS p hp hp2' hpS hle
          · have hlt : (u + 1) * (2 * t - 1) < p ^ 2 := by omega
            have hdiv : p * ((2 * t - 1) / p) = 2 * t - 1 := Nat.mul_div_cancel' hpS
            have hbig : (u + 1) * ((2 * t - 1) / p) < p := by
              have hp_pos : 0 < p := hp.pos
              nlinarith
            have hcarry := Binomial730Branches.branch_S_safe hu hu3 ht hp hp2' hpS hbig
            exact (OMA.R_oeis_a129515_R1.dvd_centralBinom_iff_carry hp).mpr ⟨2, by decide, hcarry⟩
    rwa [hf_succ] at hsame'
  intro p hp
  have hdvd : p ∣ (f - 1).centralBinom ↔ p ∣ f.centralBinom := by
    have hmem : p ∈ OMA.S_oeis_a129515.primeFactors (f - 1).centralBinom ↔
        p ∈ OMA.S_oeis_a129515.primeFactors f.centralBinom := by
      change p ∈ OMA.S_oeis_a129515.primeFactors (Nat.choose (2 * (f - 1)) (f - 1)) ↔
        p ∈ OMA.S_oeis_a129515.primeFactors (Nat.choose (2 * f) f)
      rw [hsame]
    rw [OMA.R_oeis_a129515_R1.prime_mem_iff (Nat.centralBinom_pos _),
      OMA.R_oeis_a129515_R1.prime_mem_iff (Nat.centralBinom_pos _)] at hmem
    exact ⟨fun h => (hmem.mp ⟨hp, h⟩).2, fun h => (hmem.mpr ⟨hp, h⟩).2⟩
  exact (OMA.R_oeis_a129515_R1.dvd_centralBinom_iff_carry hp).symm.trans
    (hdvd.trans (OMA.R_oeis_a129515_R1.dvd_centralBinom_iff_carry hp))

/-- For `M >= 2`, `1 <= u <= 2*M^2`, `t < 2*M^9`, and any `p > M^9`, the Q-branch margin
inequality holds automatically whenever the complementary residue is in the upper half. -/
theorem large_Q_margin {M u t p : ℕ} (hM : 2 ≤ M) (hu1 : 1 ≤ u) (hu : u ≤ 2 * M ^ 2)
    (ht : t < 2 * M ^ 9) (hp : M ^ 9 < p) :
    (u - 1) * ((2 * u * t + 1 - u) / p) <
      (2 * u - ((2 * u * t + 1 - u) / p) ^ 2 % (2 * u)) * p := by
  have hQ_lt : 2 * u * t + 1 - u < p * (4 * u) := by
    have h1 : 2 * u * t + 1 - u ≤ 2 * u * (2 * M ^ 9 - 1) + 1 - u := by
      have : t ≤ 2 * M ^ 9 - 1 := by omega
      have : 2 * u * t ≤ 2 * u * (2 * M ^ 9 - 1) := Nat.mul_le_mul_left (2 * u) this
      omega
    have h2 : 2 * u * (2 * M ^ 9 - 1) + 1 - u < 4 * u * M ^ 9 := by
      have hM9_1 : 1 ≤ M ^ 9 := Nat.one_le_pow 9 M (by omega)
      have hpos : 1 ≤ 2 * M ^ 9 := by omega
      have hsub_ge : 1 ≤ 2 * M ^ 9 - 1 := by omega
      have hu_le : u ≤ 2 * u * (2 * M ^ 9 - 1) + 1 := by
        have : 2 * u ≤ 2 * u * (2 * M ^ 9 - 1) := Nat.le_mul_of_pos_right (2 * u) hsub_ge
        omega
      zify [hpos, hu_le]
      nlinarith
    have h3 : 4 * u * M ^ 9 ≤ 4 * u * p := Nat.mul_le_mul_left (4 * u) (by omega)
    linarith
  have hc_lt : (2 * u * t + 1 - u) / p < 4 * u := Nat.div_lt_of_lt_mul hQ_lt
  have hpow5 : 32 ≤ M ^ 5 := by
    calc (32 : ℕ) = 2 ^ 5 := by decide
      _ ≤ M ^ 5 := Nat.pow_le_pow_left hM 5
  have hpow_cmp : 16 * M ^ 4 < M ^ 9 := by
    have h9 : M ^ 9 = M ^ 5 * M ^ 4 := by rw [← pow_add]
    have h4 : 0 < M ^ 4 := by positivity
    nlinarith
  have hprod : (u - 1) * ((2 * u * t + 1 - u) / p) < M ^ 9 := by
    have h1 : u - 1 ≤ 2 * M ^ 2 := by omega
    have h2 : (2 * u * t + 1 - u) / p ≤ 8 * M ^ 2 := by omega
    have h3 : (u - 1) * ((2 * u * t + 1 - u) / p) ≤ (2 * M ^ 2) * (8 * M ^ 2) :=
      Nat.mul_le_mul h1 h2
    have h4 : (2 * M ^ 2) * (8 * M ^ 2) = 16 * M ^ 4 := by ring
    omega
  have hr_lt : ((2 * u * t + 1 - u) / p) ^ 2 % (2 * u) < 2 * u :=
    Nat.mod_lt _ (by omega)
  have hcoeff : 1 ≤ 2 * u - ((2 * u * t + 1 - u) / p) ^ 2 % (2 * u) := by omega
  have hp_le : p ≤ (2 * u - ((2 * u * t + 1 - u) / p) ^ 2 % (2 * u)) * p := by
    simpa using Nat.mul_le_mul_right p hcoeff
  omega

/-- For `M >= 2`, `1 <= u <= 2*M^2`, `t < 2*M^9`, and any `p > M^9`, the R-branch margin
inequality holds automatically whenever the complementary residue is in the upper half. -/
theorem large_R_margin {M u t p : ℕ} (hM : 2 ≤ M) (hu1 : 1 ≤ u) (hu : u ≤ 2 * M ^ 2)
    (ht : t < 2 * M ^ 9) (hp : M ^ 9 < p)
    (hres : u < ((2 * u * t + 1) / p) ^ 2 % (2 * u)) :
    (u + 1) * ((2 * u * t + 1) / p) + u <
      (((2 * u * t + 1) / p) ^ 2 % (2 * u) - u) * p := by
  have hR_lt : 2 * u * t + 1 < p * (4 * u) := by
    have h1 : 2 * u * t + 1 ≤ 2 * u * (2 * M ^ 9 - 1) + 1 := by
      have : t ≤ 2 * M ^ 9 - 1 := by omega
      have : 2 * u * t ≤ 2 * u * (2 * M ^ 9 - 1) := Nat.mul_le_mul_left (2 * u) this
      omega
    have h2 : 2 * u * (2 * M ^ 9 - 1) + 1 < 4 * u * M ^ 9 := by
      have hpos : 1 ≤ 2 * M ^ 9 := by
        have : 1 ≤ M ^ 9 := Nat.one_le_pow 9 M (by omega)
        omega
      zify [hpos]
      nlinarith
    have h3 : 4 * u * M ^ 9 ≤ 4 * u * p := Nat.mul_le_mul_left (4 * u) (by omega)
    linarith
  have hc_lt : (2 * u * t + 1) / p < 4 * u := Nat.div_lt_of_lt_mul hR_lt
  have hpow5 : 32 ≤ M ^ 5 := by
    calc (32 : ℕ) = 2 ^ 5 := by decide
      _ ≤ M ^ 5 := Nat.pow_le_pow_left hM 5
  have hpow2 : 4 ≤ M ^ 2 := by nlinarith
  have hpow_cmp : 16 * M ^ 4 + 10 * M ^ 2 < M ^ 9 := by
    have h9 : M ^ 9 = M ^ 5 * M ^ 4 := by rw [← pow_add]
    have h4 : 0 < M ^ 4 := by positivity
    have h10 : 10 * M ^ 2 ≤ 3 * M ^ 4 := by
      have : M ^ 4 = M ^ 2 * M ^ 2 := by ring
      nlinarith
    nlinarith
  have hprod : (u + 1) * ((2 * u * t + 1) / p) + u < M ^ 9 := by
    have h1 : u + 1 ≤ 2 * M ^ 2 + 1 := by omega
    have h2 : (2 * u * t + 1) / p ≤ 8 * M ^ 2 := by omega
    have h3 : (u + 1) * ((2 * u * t + 1) / p) ≤ (2 * M ^ 2 + 1) * (8 * M ^ 2) :=
      Nat.mul_le_mul h1 h2
    have h4 : (2 * M ^ 2 + 1) * (8 * M ^ 2) + 2 * M ^ 2 = 16 * M ^ 4 + 10 * M ^ 2 := by ring
    omega
  have hcoeff : 1 ≤ ((2 * u * t + 1) / p) ^ 2 % (2 * u) - u := by omega
  have hp_le : p ≤ (((2 * u * t + 1) / p) ^ 2 % (2 * u) - u) * p := by
    simpa using Nat.mul_le_mul_right p hcoeff
  omega

/-- For every `M >= 10`, the rough squarefree modulus family `U(M)` in `(M^2, 2*M^2]` is
nonempty (via Bertrand's postulate, since any prime `p > 100` satisfies `1000 * p <= 1015 * (p - 1)`). -/
theorem U_nonempty {M : ℕ} (hM : 10 ≤ M) :
    0 < ((Finset.Ioc (M ^ 2) (2 * M ^ 2)).filter
      (fun u => u % 2 = 1 ∧ (∀ p ∈ u.primeFactors, ¬ p ^ 2 ∣ u) ∧
        1000 * u ≤ 1015 * u.totient)).card := by
  have hM2 : M ^ 2 ≠ 0 := by nlinarith
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (M ^ 2) hM2
  have hp100 : 100 < p := by nlinarith
  apply Finset.card_pos.mpr
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hle⟩, ?_, ?_, ?_⟩⟩
  · exact Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  · intro q hq hsq
    obtain ⟨hq_prime, hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
    have hqp : q = p := (hp.eq_one_or_self_of_dvd q hqdvd).resolve_left hq_prime.ne_one
    rw [hqp] at hsq
    have hle' := Nat.le_of_dvd hp.pos hsq
    nlinarith [hp.two_le]
  · rw [Nat.totient_prime hp]
    omega

end Binomial730Bridge

namespace OMA.R_oeis_a129515_R1_H2_R1

/-- Uniform fixed-modulus four-branch carry sieve for primes `p <= M^9` over `t in [M^9, 2*M^9)`:
after stripping all automatically safe large P/S primes and safe Q/R complementary primes,
strictly fewer than `695/1000` of parameters `t` fail any reduced branch condition. -/
def H1 : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ u : ℕ,
    M ^ 2 < u → u ≤ 2 * M ^ 2 → u % 2 = 1 →
    (∀ p ∈ u.primeFactors, ¬ p ^ 2 ∣ u) → 1000 * u ≤ 1015 * u.totient →
    1000 * ((Finset.Ico (M ^ 9) (2 * M ^ 9)).filter (fun t =>
      (∃ p ∈ t.primeFactors, 2 < p ∧ p ^ 2 ≤ 2 * (u - 1) * t ∧
        ¬ p ∣ (t * (2 * u * t + 1 - u)).centralBinom) ∨
      (∃ p ∈ (2 * t - 1).primeFactors, 2 < p ∧ p ^ 2 ≤ (u + 1) * (2 * t - 1) ∧
        ¬ p ∣ (t * (2 * u * t + 1 - u) - 1).centralBinom) ∨
      (∃ p ∈ (2 * u * t + 1 - u).primeFactors, 2 < p ∧ p ≤ M ^ 9 ∧
        (((2 * u * t + 1 - u) / p) ^ 2 % (2 * u) ≤ u ∨
          (2 * u - ((2 * u * t + 1 - u) / p) ^ 2 % (2 * u)) * p ≤
            (u - 1) * ((2 * u * t + 1 - u) / p)) ∧
        ¬ p ∣ (t * (2 * u * t + 1 - u)).centralBinom) ∨
      (∃ p ∈ (2 * u * t + 1).primeFactors, 2 < p ∧ p ≤ M ^ 9 ∧
        (((2 * u * t + 1) / p) ^ 2 % (2 * u) ≤ u ∨
          (((2 * u * t + 1) / p) ^ 2 % (2 * u) - u) * p ≤
            (u + 1) * ((2 * u * t + 1) / p) + u) ∧
        ¬ p ∣ (t * (2 * u * t + 1 - u) - 1).centralBinom))).card < 695 * M ^ 9

/-- Averaged large-prime Q/R residue tail for `p > M^9` (with zero base-`p` carry predicates):
averaged over rough squarefree `u in (M^2, 2*M^2]`, at most `305/1000` of pairs `(u, t)` have
a prime divisor `p > M^9` of `2*u*t + 1 - u` or `2*u*t + 1` whose complementary quotient square
falls in the lower half modulo `2*u`. -/
def H2 : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    1000 * (∑ u ∈ (Finset.Ioc (M ^ 2) (2 * M ^ 2)).filter
      (fun u => u % 2 = 1 ∧ (∀ p ∈ u.primeFactors, ¬ p ^ 2 ∣ u) ∧
        1000 * u ≤ 1015 * u.totient),
      ((Finset.Ico (M ^ 9) (2 * M ^ 9)).filter (fun t =>
        (∃ p ∈ (2 * u * t + 1 - u).primeFactors, M ^ 9 < p ∧
          ((2 * u * t + 1 - u) / p) ^ 2 % (2 * u) ≤ u) ∨
        (∃ p ∈ (2 * u * t + 1).primeFactors, M ^ 9 < p ∧
          ((2 * u * t + 1) / p) ^ 2 % (2 * u) ≤ u))).card) ≤
    305 * ((Finset.Ioc (M ^ 2) (2 * M ^ 2)).filter
      (fun u => u % 2 = 1 ∧ (∀ p ∈ u.primeFactors, ¬ p ^ 2 ∣ u) ∧
        1000 * u ≤ 1015 * u.totient)).card * M ^ 9

theorem main : H1 → H2 → OMA.R_oeis_a129515_R1.H2 := by
  intro h₁ h₂ N _hN
  obtain ⟨M₁, hM₁⟩ := h₁
  obtain ⟨M₂, hM₂⟩ := h₂
  let M := max (max M₁ M₂) (max 10 (N + 2))
  have hM_ge1 : M₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_ge2 : M₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM_10 : 10 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM_N : N + 2 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  let U := (Finset.Ioc (M ^ 2) (2 * M ^ 2)).filter
    (fun u => u % 2 = 1 ∧ (∀ p ∈ u.primeFactors, ¬ p ^ 2 ∣ u) ∧
      1000 * u ≤ 1015 * u.totient)
  have hUpos : 0 < U.card := Binomial730Bridge.U_nonempty hM_10
  have hUne : U.Nonempty := Finset.card_pos.mp hUpos
  let I := Finset.Ico (M ^ 9) (2 * M ^ 9)
  let B₁ : ℕ → Finset ℕ := fun u => I.filter (fun t =>
    (∃ p ∈ t.primeFactors, 2 < p ∧ p ^ 2 ≤ 2 * (u - 1) * t ∧
      ¬ p ∣ (t * (2 * u * t + 1 - u)).centralBinom) ∨
    (∃ p ∈ (2 * t - 1).primeFactors, 2 < p ∧ p ^ 2 ≤ (u + 1) * (2 * t - 1) ∧
      ¬ p ∣ (t * (2 * u * t + 1 - u) - 1).centralBinom) ∨
    (∃ p ∈ (2 * u * t + 1 - u).primeFactors, 2 < p ∧ p ≤ M ^ 9 ∧
      (((2 * u * t + 1 - u) / p) ^ 2 % (2 * u) ≤ u ∨
        (2 * u - ((2 * u * t + 1 - u) / p) ^ 2 % (2 * u)) * p ≤
          (u - 1) * ((2 * u * t + 1 - u) / p)) ∧
      ¬ p ∣ (t * (2 * u * t + 1 - u)).centralBinom) ∨
    (∃ p ∈ (2 * u * t + 1).primeFactors, 2 < p ∧ p ≤ M ^ 9 ∧
      (((2 * u * t + 1) / p) ^ 2 % (2 * u) ≤ u ∨
        (((2 * u * t + 1) / p) ^ 2 % (2 * u) - u) * p ≤
          (u + 1) * ((2 * u * t + 1) / p) + u) ∧
      ¬ p ∣ (t * (2 * u * t + 1 - u) - 1).centralBinom))
  let B₂ : ℕ → Finset ℕ := fun u => I.filter (fun t =>
    (∃ p ∈ (2 * u * t + 1 - u).primeFactors, M ^ 9 < p ∧
      ((2 * u * t + 1 - u) / p) ^ 2 % (2 * u) ≤ u) ∨
    (∃ p ∈ (2 * u * t + 1).primeFactors, M ^ 9 < p ∧
      ((2 * u * t + 1) / p) ^ 2 % (2 * u) ≤ u))
  have hsum1 : 1000 * (∑ u ∈ U, (B₁ u).card) < 695 * U.card * M ^ 9 := by
    have hlt : ∑ u ∈ U, 1000 * (B₁ u).card < ∑ _u ∈ U, 695 * M ^ 9 := by
      apply Finset.sum_lt_sum_of_nonempty hUne
      intro u hu
      obtain ⟨huIoc, huodd, husf, hutot⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu_lo, hu_hi⟩ := Finset.mem_Ioc.mp huIoc
      exact hM₁ M hM_ge1 u hu_lo hu_hi huodd husf hutot
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hlt
    nlinarith
  have hsum2 : 1000 * (∑ u ∈ U, (B₂ u).card) ≤ 305 * U.card * M ^ 9 :=
    hM₂ M hM_ge2
  have hIcard : I.card = M ^ 9 := by
    dsimp [I]
    rw [Nat.card_Ico]
    omega
  have htot : ∑ u ∈ U, ((B₁ u).card + (B₂ u).card) < ∑ _u ∈ U, I.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hIcard]
    nlinarith
  obtain ⟨u, huU, hlt_u⟩ := Finset.exists_lt_of_sum_lt htot
  have hcard_union : (B₁ u ∪ B₂ u).card < I.card :=
    lt_of_le_of_lt (Finset.card_union_le (B₁ u) (B₂ u)) hlt_u
  have hsub : B₁ u ∪ B₂ u ⊆ I :=
    Finset.union_subset (Finset.filter_subset _ I) (Finset.filter_subset _ I)
  have hssub : B₁ u ∪ B₂ u ⊂ I :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by rw [heq] at hcard_union; exact lt_irrefl _ hcard_union⟩
  obtain ⟨t, htI, htnot⟩ := Finset.exists_of_ssubset hssub
  have htnot1 : t ∉ B₁ u := fun h => htnot (Finset.mem_union_left _ h)
  have htnot2 : t ∉ B₂ u := fun h => htnot (Finset.mem_union_right _ h)
  obtain ⟨huIoc, huodd, _, _⟩ := Finset.mem_filter.mp huU
  obtain ⟨hu_lo, hu_hi⟩ := Finset.mem_Ioc.mp huIoc
  obtain ⟨ht_lo, ht_hi⟩ := Finset.mem_Ico.mp htI
  have hu3 : 3 ≤ u := by nlinarith
  have hu_odd : Odd u := Nat.odd_iff.mpr huodd
  have hM9_ge : M ≤ M ^ 9 := by
    have : M ^ 1 ≤ M ^ 9 := Nat.pow_le_pow_right (by omega) (by decide)
    simpa using this
  have ht1 : 1 ≤ t := by omega
  have h2ut : 2 * u ≤ 2 * u * t := Nat.le_mul_of_pos_right (2 * u) (by omega)
  have hQ_pos : 1 ≤ 2 * u * t + 1 - u := by omega
  have hQ_gt : 4 ≤ 2 * u * t + 1 - u := by omega
  have hf_ge : 4 * t ≤ t * (2 * u * t + 1 - u) := by
    rw [mul_comm 4 t]
    exact Nat.mul_le_mul_left t hQ_gt
  have hNlt : N < t * (2 * u * t + 1 - u) - 1 := by omega
  have hlt_mk : t * (2 * u * t + 1 - u) - 1 < t * (2 * u * t + 1 - u) := by omega
  refine ⟨t * (2 * u * t + 1 - u) - 1, t * (2 * u * t + 1 - u), hNlt, hlt_mk, ?_⟩
  apply Binomial730Bridge.four_branch_criterion hu_odd hu3 ht1
  · intro p hp hp2 hpt hle
    by_contra hndvd
    apply htnot1
    exact Finset.mem_filter.mpr ⟨htI, Or.inl ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpt, by omega⟩,
      hp2, hle, hndvd⟩⟩
  · intro p hp hp2 hpS hle
    by_contra hndvd
    apply htnot1
    exact Finset.mem_filter.mpr ⟨htI, Or.inr (Or.inl ⟨p,
      Nat.mem_primeFactors.mpr ⟨hp, hpS, by omega⟩, hp2, hle, hndvd⟩)⟩
  · intro p hp hp2 hpQ hcond
    by_contra hndvd
    rcases le_or_gt p (M ^ 9) with hp_le | hp_gt
    · apply htnot1
      exact Finset.mem_filter.mpr ⟨htI, Or.inr (Or.inr (Or.inl ⟨p,
        Nat.mem_primeFactors.mpr ⟨hp, hpQ, by omega⟩, hp2, hp_le, hcond, hndvd⟩))⟩
    · rcases hcond with hlow | hmargin
      · apply htnot2
        exact Finset.mem_filter.mpr ⟨htI, Or.inl ⟨p,
          Nat.mem_primeFactors.mpr ⟨hp, hpQ, by omega⟩, hp_gt, hlow⟩⟩
      · have hlt_m := Binomial730Bridge.large_Q_margin (by omega) (by omega) hu_hi ht_hi hp_gt
        omega
  · intro p hp hp2 hpR hcond
    by_contra hndvd
    rcases le_or_gt p (M ^ 9) with hp_le | hp_gt
    · apply htnot1
      exact Finset.mem_filter.mpr ⟨htI, Or.inr (Or.inr (Or.inr ⟨p,
        Nat.mem_primeFactors.mpr ⟨hp, hpR, by omega⟩, hp2, hp_le, hcond, hndvd⟩))⟩
    · rcases hcond with hlow | hmargin
      · apply htnot2
        exact Finset.mem_filter.mpr ⟨htI, Or.inr ⟨p,
          Nat.mem_primeFactors.mpr ⟨hp, hpR, by omega⟩, hp_gt, hlow⟩⟩
      · have hres : u < ((2 * u * t + 1) / p) ^ 2 % (2 * u) := by
          by_contra hle_r
          apply htnot2
          exact Finset.mem_filter.mpr ⟨htI, Or.inr ⟨p,
            Nat.mem_primeFactors.mpr ⟨hp, hpR, by omega⟩, hp_gt, by omega⟩⟩
        have hlt_m := Binomial730Bridge.large_R_margin (by omega) (by omega) hu_hi ht_hi hp_gt hres
        omega

end OMA.R_oeis_a129515_R1_H2_R1
