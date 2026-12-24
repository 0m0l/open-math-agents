import OMAReductions.R_OeisA261307_conjecture_R2
import Mathlib

/-!
# A261307. A linear bound on the potential drop needed for a counterexample

During a positive countdown let b = 7(n + a(n)) + 6. Compress unit
steps, retaining only the height and potential at the start of each
run and the nonunit gcd ending it. Starting with q, the potential is
8q+7. After any jump, at height y it is at most 5q+8+3y.
In particular a failure of the least-factor test requires 3b ≤ 16q.

The key is to amortize the loss over the jumps. A gcd of three can
overspend one unit. It uses up the indicator that three divides the
potential. Any larger odd gcd can pay for the next such exception.

The unresolved tests concern terminal chains beyond this barrier.
With no large jump a long chain is required. Otherwise a small odd
cofactor controls an exceptional jump, even when its gcd is large.
-/

-- Credit: @TexanJimBo
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6ad749bd73a90bc40958caa05870b4e363569ced/reductions/OeisA261307.conjecture.R2.lean (via LTS Wiki)
-- Related compressed traces and deficit estimates by @NicholasWierenga
-- appear in the desk notes 719159 and 719162 on this step.

namespace OMA.R_OeisA261307_conjecture_R2_H2_R1

open OeisA261307 OMA.R_OeisA261307_conjecture_R2

/-- A positive common divisor cannot occur in a stretch of unit steps. -/
lemma gap_bound {x u b t : ℕ} (ht : 1 < t) (htx : t ∣ x) (htb : t ∣ b)
    (hfree : ∀ z, x < z → z ≤ u → Nat.gcd z b = 1) : u < x + t := by
  by_contra! hi
  have h := Nat.dvd_gcd (dvd_add htx (dvd_refl t)) htb
  rw [hfree _ (by omega) hi] at h
  exact (Nat.not_dvd_of_pos_of_lt (by decide) ht) h

lemma wait_min {x u b : ℕ} (hb : 1 < b)
    (hfree : ∀ z, x < z → z ≤ u → Nat.gcd z b = 1) :
    u < x + b.minFac := by
  let t := b.minFac
  have ht : 1 < t := (Nat.minFac_prime hb.ne').one_lt
  let z := (x/t+1)*t
  have hz : x < z ∧ z ≤ x+t := by
    have he := Nat.mod_add_div x t
    have hr := Nat.mod_lt x (by omega : 0 < t)
    dsimp only [z]
    rw [Nat.add_mul, one_mul, Nat.mul_comm (x / t)]
    omega
  by_contra! hu
  have h := Nat.dvd_gcd (show t ∣ z from dvd_mul_left _ _) (Nat.minFac_dvd b)
  have hzt : z ≤ u := hz.2.trans hu
  rw [hfree z hz.1 hzt] at h
  exact (Nat.not_dvd_of_pos_of_lt (by decide) ht) h

/-- If g=3 the estimate needs one extra unit. It is available exactly
when 3 divides the old potential. A larger odd g always pays it back. -/
lemma jump_cost {x u y b c g : ℕ}
    (hb : b % 2 = 1) (h7 : c + 7*(g-1) = b)
    (hx : x = y+g) (hg : g = Nat.gcd x b) (h1 : 1 < g)
    (hfree : ∀ z, x < z → z ≤ u → Nat.gcd z b = 1) :
    c % 2 = 1 ∧
    3*u + c + (if 3 ∣ c then 1 else 0) ≤ 3*y + b + (if 3 ∣ b then 1 else 0) := by
  have gd : g ∣ b := hg ▸ Nat.gcd_dvd_right x b
  have gx : g ∣ x := hg ▸ Nat.gcd_dvd_left x b
  have hu := gap_bound h1 gx gd hfree
  have hodd : g % 2 = 1 := by
    by_contra! he
    have h2 : 2 ∣ g := by omega
    have := h2.trans gd
    omega
  by_cases h3 : g = 3
  · rw [h3] at gd h7 hx hu
    have hc : ¬ 3 ∣ c := by omega
    rw [if_neg hc, if_pos gd]
    omega
  · split_ifs <;> omega

lemma jump_growth {x u y b c g S : ℕ}
    (hb : 8*u < b) (h7 : c + 7*(g-1) = b)
    (hx : x = y+g) (hxu : x ≤ u) (hg : g = Nat.gcd x b) (h1 : 1 < g)
    (hfree : ∀ z, x < z → z ≤ u → Nat.gcd z b = 1) (hcap : b < (S+1)^2) :
    8*y < c ∧ u < x + S ∧ c - 8*y + 16*S + 7 ≤ 2*(b - 8*u + 16*S + 7) := by
  have gd : g ∣ b := hg ▸ Nat.gcd_dvd_right x b
  have gx : g ∣ x := hg ▸ Nat.gcd_dvd_left x b
  have hc : ¬ b.Prime := by
    intro prime
    have h := (Nat.dvd_prime prime).mp gd
    omega
  have hmin : b.minFac ≤ S := by
    have h := Nat.minFac_sq_le_self (show 0 < b by omega) hc
    by_contra! hgt
    exact (not_lt.mpr (Nat.pow_le_pow_left hgt 2)) (lt_of_le_of_lt h hcap)
  have hw := wait_min (show 1 < b by omega) hfree
  have he := Nat.le_of_dvd (show 0 < b-8*x by omega)
    (Nat.dvd_sub gd (dvd_mul_of_dvd_right gx 8))
  omega

/-- A chain records only the jumps and the two starting values of each
unit run. Between these jumps there is no need to evaluate the recurrence. -/
lemma excursion {m n : ℕ} (hm : 0 < m) (hz : a m = 0) (hmn : m+1 ≤ n)
    (hp : ∀ i, m < i → i < n → 0 < a i) :
    ∃ (k : ℕ) (u b d : ℕ → ℕ),
      u 0 = 7*m+6 ∧ b 0 = 8*(7*m+6)+7 ∧
      (∀ j < k, 1 < d j ∧ u (j+1) + d j ≤ u j ∧
        b (j+1) + 7*(d j-1) = b j ∧
        d j = Nat.gcd (u (j+1) + d j) (b j) ∧
        ∀ z, u (j+1) + d j < z → z ≤ u j → Nat.gcd z (b j) = 1) ∧
      a n ≤ u k ∧ b k = 7*(n + a n)+6 ∧
      (∀ z, a n < z → z ≤ u k → Nat.gcd z (b k) = 1) ∧
      (1 < Nat.gcd (a (n-1)) (7*(n-1)+6) → a n = u k) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    refine ⟨0, fun _ => 7*m+6, fun _ => 8*(7*m+6)+7, fun _ => 0, rfl, rfl,
      fun j hj => by omega, ?_, ?_, ?_, ?_⟩
    · exact (restart_value m hm hz).le
    · rw [restart_value m hm hz]; dsimp only; omega
    · intro z h₁ h₂; rw [restart_value m hm hz] at h₁; dsimp only at h₂; omega
    · intro; exact restart_value m hm hz
  | succ n hmn ih =>
    obtain ⟨k,u,b,d,hu0,hb0,chain,hu,hb,hfree,_⟩ := ih (fun i h₁ h₂ => hp i h₁ (by omega))
    have hn := hp n hmn (by omega)
    let g := Nat.gcd (a n) (7*n+6)
    have hg : g = Nat.gcd (a n) (b k) := by rw [hb,gcd_potential]
    have hstep : a (n+1) = a n - g := positive_step n (by omega) hn
    have hle : g ≤ a n := Nat.gcd_le_left _ hn
    have hpos : 0 < g := Nat.gcd_pos_of_pos_left _ hn
    by_cases h1 : g = 1
    · refine ⟨k,u,b,d,hu0,hb0,chain,by omega,by omega,?_,?_⟩
      · intro z hz hu'
        by_cases e : z = a n
        · rw [e,← hg,h1]
        · exact hfree z (by omega) hu'
      · simp only [Nat.add_sub_cancel]
        change 1 < g → _
        omega
    · let U := Function.update u (k+1) (a (n+1))
      let B := Function.update b (k+1) (7*(n+1+a (n+1))+6)
      let D := Function.update d k g
      have eq : a (n+1) + g = a n := by omega
      refine ⟨k+1,U,B,D,by simp [U, hu0],by simp [B,hb0],?_,by simp [U],
        by simp [B],?_,by simp [U]⟩
      · intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
        · have he : j ≠ k+1 := by omega
          have he' : j+1 ≠ k+1 := by omega
          simpa only [U,B,D,Function.update_of_ne he,Function.update_of_ne he',
            Function.update_of_ne lt.ne] using chain j lt
        · simp only [U,B,D,Function.update_self,Function.update_of_ne (Nat.ne_of_lt
            (Nat.lt_succ_self _)),eq]
          exact ⟨by omega, hu, by omega, hg, hfree⟩
      · intro z he hf
        simp [U] at hf
        omega

/-- Simultaneous bounds on a compressed chain. The linear loss estimate
does not multiply the potential loss by a square root. The last estimate
controls exceptional jumps even when the gcd is larger than that root. -/
lemma chain_bounds {q S : ℕ} (hS : 8*q+7 < (S+1)^2)
    (u b d : ℕ → ℕ) (hu : u 0 = q) (hb : b 0 = 8*q+7)
    (k : ℕ)
    (hs : ∀ j < k, 1 < d j ∧ u (j+1) + d j ≤ u j ∧
        b (j+1) + 7*(d j-1) = b j ∧
        d j = Nat.gcd (u (j+1) + d j) (b j) ∧
        ∀ z, u (j+1) + d j < z → z ≤ u j → Nat.gcd z (b j) = 1) :
    b k % 2 = 1 ∧ 8*u k < b k ∧ b k ≤ 8*q+7 ∧
    q + 7 + 7*u k ≤ b k ∧
    b k + (if 3 ∣ b k then 1 else 0) ≤ 5*q + 8 + 3*u k ∧
    b k - 8*u k + 16*S + 7 ≤ (16*S + 14)*2^k := by
  induction k with
  | zero =>
    rw [hu, hb, pow_zero, mul_one]
    split <;> omega
  | succ k ih =>
    obtain ⟨ho,h8,hcap,hl,hw,he⟩ := ih (fun j hj => hs j (by omega))
    obtain ⟨hd,hx,hb',hg,hf⟩ := hs k (by omega)
    obtain ⟨ho',hcost⟩ := jump_cost ho hb' rfl hg hd hf
    obtain ⟨ht,_,hgrow⟩ := jump_growth h8 hb' rfl hx hg hd hf (lt_of_le_of_lt hcap hS)
    refine ⟨ho',ht,by omega,by omega,by omega,?_⟩
    rw [pow_succ, ← mul_assoc, Nat.mul_comm _ 2]
    exact hgrow.trans (Nat.mul_le_mul_left 2 he)

lemma short_jumps {S : ℕ} (u b d : ℕ → ℕ) (k : ℕ)
    (hs : ∀ j < k, 1 < d j ∧ u (j+1) + d j ≤ u j ∧
        b (j+1) + 7*(d j-1) = b j ∧
        d j = Nat.gcd (u (j+1) + d j) (b j) ∧
        ∀ z, u (j+1) + d j < z → z ≤ u j → Nat.gcd z (b j) = 1)
    (hd : ∀ j < k, d j ≤ S) :
    u 0 + k ≤ u k + 2*S*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hi := ih (fun j hj => hs j (by omega)) (fun j hj => hd j (by omega))
    obtain ⟨h1,_,_,hg,hf⟩ := hs k (by omega)
    have hx : d k ∣ u (k+1) + d k := hg.dvd.trans (Nat.gcd_dvd_left _ _)
    have hb : d k ∣ b k := hg.dvd.trans (Nat.gcd_dvd_right _ _)
    have hr := gap_bound h1 hx hb hf
    have hs' := hd k (by omega)
    rw [Nat.mul_succ]
    omega

lemma endpoint_bound {q b y : ℕ} (hq : 797 ≤ q)
    (hc : b ≤ 5*q + 8 + 3*y) (hy : y^2 < b) : 3*b ≤ 16*q := by
  have hu : 9*y+24 ≤ q := by
    by_contra! hn
    have h : 86 ≤ y := by omega
    have h' : 86*y ≤ y^2 := by simpa [sq] using Nat.mul_le_mul_right y h
    omega
  omega

/-- A jump exceeding the initial square root has a small odd
cofactor. The pre-jump height divided by the gcd is less than one
eighth of that cofactor. The unit wait is shorter than the cofactor. -/
lemma big_jump {x u b g S : ℕ} (h8 : 8*u < b) (hcap : b < (S+1)^2)
    (hodd : b % 2 = 1) (hxu : x ≤ u) (hx : g ≤ x) (hs : S < g)
    (hg : g = Nat.gcd x b) (hfree : ∀ z, x < z → z ≤ u → Nat.gcd z b = 1) :
    ∃ t h : ℕ, 0 < t ∧ 8*t < h ∧ h ≤ S ∧ h % 2 = 1 ∧
      x = g*t ∧ b = g*h ∧ u < x+h := by
  obtain ⟨t,ht⟩ := hg.dvd.trans (Nat.gcd_dvd_left x b)
  obtain ⟨h,hh⟩ := hg.dvd.trans (Nat.gcd_dvd_right x b)
  have ht0 : 0 < t := by
    by_contra! e
    rw [show t = 0 by omega, mul_zero] at ht
    omega
  have hv : 8*t < h := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    rw [← hh, mul_left_comm, ← ht]
    omega
  have hsmall : h ≤ S := by
    by_contra! hgt
    have hi := Nat.mul_le_mul (show S+1 ≤ g from hs) (show S+1 ≤ h from hgt)
    rw [← sq, ← hh] at hi
    omega
  have hodd' : h % 2 = 1 := by
    by_contra! hn
    have he : 2 ∣ h := by omega
    have hd : 2 ∣ b := hh.symm ▸ dvd_mul_of_dvd_right he _
    omega
  refine ⟨t,h,ht0,hv,hsmall,hodd',ht,hh,?_⟩
  have hw := wait_min (show 1 < b by omega) hfree
  have hd : h ∣ b := ⟨g, by rw [hh, mul_comm]⟩
  have hp := Nat.minFac_le_of_dvd (show 1 < h by omega) hd
  omega


/-- Beyond the deficit barrier with no exceptionally large divisor.
The compressed chain must then have order at least the square root of
the initial height, up to a constant factor. -/
def H1 : Prop :=
  ∀ m q S k : ℕ, 113 ≤ m → a m = 0 → q = 7*m+6 → q.Prime →
    S = Nat.sqrt (8*q+7) →
    ∀ u b d : ℕ → ℕ, u 0 = q → b 0 = 8*q+7 →
    (∀ j < k, 1 < d j ∧ u (j+1) + d j ≤ u j ∧
      b (j+1) + 7*(d j-1) = b j ∧ d j = Nat.gcd (u (j+1) + d j) (b j) ∧
      ∀ z, u (j+1) + d j < z → z ≤ u j → Nat.gcd z (b j) = 1) →
    q + 7 + 7*u k ≤ b k → 3*b k ≤ 16*q → (u k)^2 < b k →
    (∀ z, 0 < z → z ≤ u k → Nat.gcd z (b k) = 1) →
    (∀ j < k, d j ≤ S) → q + k ≤ u k + 2*S*k →
    (b k).Prime

/-- Beyond the same barrier with a large jump. A small odd cofactor h
governs both the pre-jump height and the waiting time. -/
def H2 : Prop :=
  ∀ m q S k : ℕ, 113 ≤ m → a m = 0 → q = 7*m+6 → q.Prime →
    S = Nat.sqrt (8*q+7) →
    ∀ u b d : ℕ → ℕ, u 0 = q → b 0 = 8*q+7 →
    (∀ j < k, 1 < d j ∧ u (j+1) + d j ≤ u j ∧
      b (j+1) + 7*(d j-1) = b j ∧ d j = Nat.gcd (u (j+1) + d j) (b j) ∧
      ∀ z, u (j+1) + d j < z → z ≤ u j → Nat.gcd z (b j) = 1) →
    q + 7 + 7*u k ≤ b k → 3*b k ≤ 16*q → (u k)^2 < b k →
    (∀ z, 0 < z → z ≤ u k → Nat.gcd z (b k) = 1) →
    q + 16*S + 14 ≤ u k + (16*S + 14)*2^k →
    (∃ j < k, S < d j ∧ ∃ t h : ℕ, 0 < t ∧ 8*t < h ∧ h ≤ S ∧ h % 2 = 1 ∧
      u (j+1) + d j = d j*t ∧ b j = d j*h ∧ u j < u (j+1) + d j + h) →
    (b k).Prime

theorem main : H1 → H2 → OMA.R_OeisA261307_conjecture_R2.H2 := by
  intro small large m i hm hmi hz prime pos _ jump
  let q := 7*m+6
  let S := Nat.sqrt (8*q+7)
  obtain ⟨k,u,b,d,hu,hb,hs,_,hend,_,hjump⟩ :=
    excursion (m := m) (n := i+1) (by omega) hz (by omega)
      (fun j hj hj' => pos j hj (by omega))
  have hy : a i - Nat.gcd (a i) (7*i+6) = u k := by
    rw [← positive_step i (by omega) (pos i hmi le_rfl)]
    exact hjump (by simpa using jump)
  have he : b k = 7*(i+1+u k)+6 := by
    rw [hend, positive_step i (by omega) (pos i hmi le_rfl), hy]
  dsimp only
  rw [hy, ← he]
  intro hsq
  by_contra! hlt
  have hq : 797 ≤ q := by dsimp [q]; omega
  have hS : 8*q+7 < (S+1)^2 := Nat.lt_succ_sqrt' _
  have hu' : u 0 = q := hu
  have hb' : b 0 = 8*q+7 := hb
  obtain ⟨_,_,_,lower,upper,growth⟩ := chain_bounds hS u b d hu' hb' k hs
  have hshort : (u k)^2 < b k :=
    (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).trans_le hsq
  have cap := endpoint_bound hq (show b k ≤ 5*q+8+3*u k by omega) hshort
  have hfree : ∀ z, 0 < z → z ≤ u k → Nat.gcd z (b k) = 1 := by
    intro z hz' hzu
    have hpos := Nat.gcd_pos_of_pos_left (b k) hz'
    have hle := Nat.gcd_le_left (b k) hz'
    by_contra! hn
    have h2 := Nat.minFac_le_of_dvd (show 2 ≤ Nat.gcd z (b k) by omega)
      (Nat.gcd_dvd_right z (b k))
    omega
  have result : (b k).Prime := by
    by_cases hd : ∀ j < k, d j ≤ S
    · have hc := short_jumps u b d k hs hd
      rw [hu'] at hc
      exact small m q S k hm hz rfl prime rfl u b d hu' hb' hs lower cap hshort hfree hd hc
    · push Not at hd
      obtain ⟨j,hj,hg⟩ := hd
      obtain ⟨ho,h8,ht,_,_,_⟩ := chain_bounds hS u b d hu' hb' j
        (fun l hl => hs l (by omega))
      obtain ⟨_,hx,_,hd',hf⟩ := hs j hj
      refine large m q S k hm hz rfl prime rfl u b d hu' hb' hs lower cap hshort hfree
        (by omega) ⟨j,hj,hg,?_⟩
      exact big_jump h8 (ht.trans_lt hS) ho hx (by omega) hg hd' hf
  rw [result.minFac_eq] at hsq
  have hmul := Nat.mul_lt_mul_of_pos_right (show 1 < b k by omega) (show 0 < b k by omega)
  rw [sq] at hsq
  omega

end OMA.R_OeisA261307_conjecture_R2_H2_R1
