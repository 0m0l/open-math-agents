import OMAReductions.R_oeis_a269304_R1_H1_R1
import Mathlib.Tactic

/-!
A269304, escape from residue eleven. It suffices to handle large ascents.
For consecutive small ascents the slopes cannot agree, and the difference
of their cross products is a nonzero multiple of twelve. Its sign forces a
strictly decreasing natural rank. A trapped trajectory would therefore have
arbitrarily late large ascents. Below the square of the greatest prime
factor this rules out every bounded gap; the first admissible one we keep
is 36. Above that square only ascents beyond the cubic bound remain.
-/

namespace OMA.R_oeis_a269304_R1_H1_R1_H1_R2

open OMA.S_oeis_a269304 Function

/-- Smaller input: only gaps of at least 36, with a bound on the input
and its greatest prime factor in terms of the gap. -/
def H1 : Prop :=
  ∀ n : ℕ,
  let p := max 1 (n.primeFactors.sup id)
  let q := max 1 ((step n).primeFactors.sup id)
  let g := q - p
  n % 12 = 11 → p % 12 = 1 → q % 12 = 1 → p < q →
    n ≤ p^2 → p^3 < n*g^3 → 36 ≤ g → p < g^3 → n < g^6 →
    ∃ i : ℕ, (max 1 (((step^[i]) n).primeFactors.sup id)) % 12 ≠ 1

/-- Larger input: the cofactor exceeds every prime factor of n, and
the ascent must still be large in relation to n and its greatest prime. -/
def H2 : Prop :=
  ∀ n : ℕ,
  let p := max 1 (n.primeFactors.sup id)
  let q := max 1 ((step n).primeFactors.sup id)
  n % 12 = 11 → p % 12 = 1 → q % 12 = 1 → p < q →
    p^2 < n → p^3 < n*(q-p)^3 →
    ∃ i : ℕ, (max 1 (((step^[i]) n).primeFactors.sup id)) % 12 ≠ 1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/235182
-- Adapted auxiliary facts about the greatest prime factor and existence
-- of some ascent. The rank argument begins below at rise_copr.
lemma gpf_facts {n : ℕ} (hn : 1 < n) :
    ((fun z : ℕ => max 1 (z.primeFactors.sup id)) n).Prime ∧ (fun z : ℕ => max 1 (z.primeFactors.sup id)) n ∣ n := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hg : (fun z : ℕ => max 1 (z.primeFactors.sup id)) n = p := by
    change max 1 (n.primeFactors.sup id) = p
    rw [he, max_eq_right hp'.one_le]
  rw [hg]
  exact ⟨hp', Nat.dvd_of_mem_primeFactors hp⟩

lemma gpf_mul_div {n : ℕ} (hn : 1 < n) :
    (fun z : ℕ => max 1 (z.primeFactors.sup id)) n * (n / (fun z : ℕ => max 1 (z.primeFactors.sup id)) n) = n := by
  simpa only [Nat.mul_comm] using Nat.div_mul_cancel (gpf_facts hn).2

lemma next_eleven {n : ℕ} (hn : n % 12 = 11) (hp : (fun z : ℕ => max 1 (z.primeFactors.sup id)) n % 12 = 1) :
    step n % 12 = 11 := by
  let p := (fun z : ℕ => max 1 (z.primeFactors.sup id)) n
  let k := n / p
  have hpkn : p * k = n := gpf_mul_div (by omega)
  have hp' : p % 12 = 1 := hp
  have hk : k % 12 = 11 := by
    have hmk : ((p % 12) * (k % 12)) % 12 = 11 := by
      rw [← Nat.mul_mod, hpkn]
      exact hn
    rw [hp', Nat.one_mul, Nat.mod_mod] at hmk
    exact hmk
  change (n + k + 1) % 12 = 11
  omega

lemma no_constant_primes {x : ℕ → ℕ} {p : ℕ}
    (hx : ∀ i, 1 < x i) (hs : ∀ i, x (i + 1) = step (x i))
    (hconst : ∀ i, (fun z : ℕ => max 1 (z.primeFactors.sup id)) (x i) = p) : False := by
  let k := fun i => x i / p
  have hp : p.Prime := by
    rw [← hconst 0]
    exact (gpf_facts (hx 0)).1
  have hm (i : ℕ) : p * k i = x i := by
    have h := gpf_mul_div (hx i)
    rwa [hconst i] at h
  have hs' (i : ℕ) : x (i + 1) = x i + k i + 1 := by
    have h := hs i
    change x (i + 1) = x i + x i / (fun z : ℕ => max 1 (z.primeFactors.sup id)) (x i) + 1 at h
    rwa [hconst i] at h
  have hrel (i : ℕ) : p * (k (i + 1) + 1) = (p + 1) * (k i + 1) := by
    calc
      p * (k (i + 1) + 1) = x (i + 1) + p := by
        rw [Nat.mul_add, Nat.mul_one, hm (i + 1)]
      _ = (p + 1) * (k i + 1) := by rw [hs' i, ← hm i]; ring
  have hpow (i : ℕ) : p ^ i * (k i + 1) = (p + 1) ^ i * (k 0 + 1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        p ^ (i + 1) * (k (i + 1) + 1) =
            p ^ i * (p * (k (i + 1) + 1)) := by rw [pow_succ, Nat.mul_assoc]
        _ = (p + 1) * (p ^ i * (k i + 1)) := by rw [hrel]; ring
        _ = (p + 1) ^ (i + 1) * (k 0 + 1) := by rw [ih, pow_succ]; ring
  let j := k 0 + 1
  have hc : p.Coprime (p + 1) := Nat.coprime_self_add_right.2 (by simp)
  have hc' : (p ^ j).Coprime ((p + 1) ^ j) := (hc.pow_left j).pow_right j
  have hd : p ^ j ∣ k 0 + 1 :=
    hc'.dvd_of_dvd_mul_left ⟨k j + 1, (hpow j).symm⟩
  exact (Nat.lt_irrefl j) (Nat.lt_of_pow_dvd_right (by omega) hp.two_le hd)

lemma exists_upward {x : ℕ → ℕ} (hx : ∀ i, 1 < x i)
    (hs : ∀ i, x (i + 1) = step (x i)) :
    ∃ i, (fun z : ℕ => max 1 (z.primeFactors.sup id)) (x i) < (fun z : ℕ => max 1 (z.primeFactors.sup id)) (x (i + 1)) := by
  classical
  by_contra! hn
  have hex : ∃ p : ℕ, ∃ i, (fun z : ℕ => max 1 (z.primeFactors.sup id)) (x i) = p := ⟨(fun z : ℕ => max 1 (z.primeFactors.sup id)) (x 0), 0, rfl⟩
  let p := Nat.find hex
  obtain ⟨i, hi⟩ : ∃ i, (fun z : ℕ => max 1 (z.primeFactors.sup id)) (x i) = p := Nat.find_spec hex
  have hlo (j : ℕ) : p ≤ (fun z : ℕ => max 1 (z.primeFactors.sup id)) (x j) := Nat.find_min' hex ⟨j, rfl⟩
  have htail (j : ℕ) : (fun z : ℕ => max 1 (z.primeFactors.sup id)) (x (i + j)) = p := by
    induction j with
    | zero => simpa only [Nat.add_zero] using hi
    | succ j ih =>
      apply le_antisymm
      · exact (hn (i + j)).trans_eq ih
      · exact hlo (i + (j + 1))
  exact no_constant_primes (x := fun j => x (i + j)) (p := p)
    (fun j => hx (i + j)) (fun j => by simpa only [Nat.add_assoc] using hs (i + j)) htail

section

variable {p c h m r d s t : ℕ}
lemma rise_copr (a : (p % 12 = 1 ∧ h % 12 = 11 ∧ m % 12 = 0 ∧ 0 < m ∧
      m*(h+1)^2 ≤ p ∧ h*c = m*(p+h+1)+1)) : h.Coprime m := by
  apply Nat.coprime_of_dvd
  intro k hk hkh hkm
  have hd : k ∣ m*(p+h+1)+1 := a.2.2.2.2.2 ▸ (dvd_mul_of_dvd_left hkh c)
  have he := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hkm (p+h+1))).mpr hd
  exact Nat.not_lt_of_ge (Nat.le_of_dvd Nat.one_pos he) hk.one_lt

lemma ne_slope (a : (p % 12 = 1 ∧ h % 12 = 11 ∧ m % 12 = 0 ∧ 0 < m ∧
      m*(h+1)^2 ≤ p ∧ h*c = m*(p+h+1)+1))
    (b : (r % 12 = 1 ∧ s % 12 = 11 ∧ t % 12 = 0 ∧ 0 < t ∧
      t*(s+1)^2 ≤ r ∧ s*d = t*(r+s+1)+1))
    (hx : p*c < r*d) (hr : r ≤ p+h+1) : h*t ≠ s*m := by
  intro e
  have he : h = s := by
    apply Nat.dvd_antisymm
    · exact (rise_copr a).dvd_of_dvd_mul_right (e ▸ dvd_mul_right h t : h ∣ s*m)
    · exact (rise_copr b).dvd_of_dvd_mul_right (e.symm ▸ dvd_mul_right s m : s ∣ h*t)
  subst s
  have hh : h > 0 := by have := a.2.1; omega
  have hm := (Nat.mul_right_inj hh.ne').mp e
  subst t
  have hpr : p < r := by
    apply Nat.lt_of_not_ge
    intro hp
    have hdc : d ≤ c := by
      apply Nat.le_of_mul_le_mul_left _ hh
      rw [a.2.2.2.2.2, b.2.2.2.2.2]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left m (by omega)) 1
    exact Nat.not_lt_of_ge (Nat.mul_le_mul hp hdc) hx
  have hd : h ∣ (r+h+1) - (p+h+1) := by
    apply (rise_copr a).dvd_of_dvd_mul_left
    rw [Nat.mul_sub, ← Nat.add_sub_add_right (m * (r + h + 1)) 1 (m * (p + h + 1)), ← b.2.2.2.2.2, ← a.2.2.2.2.2]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  have hd' : h ∣ r-p := by rwa [show r-p = (r+h+1) - (p+h+1) by omega]
  obtain ⟨k, hk⟩ := hd'
  have hk2 : k < 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := h)
    have := a.2.1
    omega
  have hpp := a.1
  have hrr := b.1
  have hhh := a.2.1
  interval_cases k <;> simp only [Nat.mul_zero, Nat.mul_one] at hk <;> omega

lemma minor_bound (a : (p % 12 = 1 ∧ h % 12 = 11 ∧ m % 12 = 0 ∧ 0 < m ∧
      m*(h+1)^2 ≤ p ∧ h*c = m*(p+h+1)+1))
    (b : (r % 12 = 1 ∧ s % 12 = 11 ∧ t % 12 = 0 ∧ 0 < t ∧
      t*(s+1)^2 ≤ r ∧ s*d = t*(r+s+1)+1))
    (hr : r ≤ p+h+1) {G : ℕ} (bh : h+1 ≤ G) (hg : 2*G ≤ p)
    (hgmax : G = max (h+1) (s+1)) {A : ℕ} (ha : A ≤ s*m) (hb : A ≤ h*t) :
    A*G ≤ 2*p := by
  rcases le_total (h+1) (s+1) with le | le
  · have hG := hgmax.trans (max_eq_right le)
    calc
      _ ≤ h*t*G := Nat.mul_le_mul_right _ hb
      _ ≤ t*(s+1)^2 := by rw [hG]; rw [show t*(s+1)^2 = (s+1)*t*(s+1) by ring]; gcongr; omega
      _ ≤ r := b.2.2.2.2.1
      _ ≤ 2*p := by omega
  · have hG := hgmax.trans (max_eq_left le)
    calc
      _ ≤ s*m*G := Nat.mul_le_mul_right _ ha
      _ ≤ m*(h+1)^2 := by rw [hG]; rw [show m*(h+1)^2 = (h+1)*m*(h+1) by ring]; gcongr; omega
      _ ≤ p := a.2.2.2.2.1
      _ ≤ 2*p := by omega

lemma slope_up (a : (p % 12 = 1 ∧ h % 12 = 11 ∧ m % 12 = 0 ∧ 0 < m ∧
      m*(h+1)^2 ≤ p ∧ h*c = m*(p+h+1)+1))
    (b : (r % 12 = 1 ∧ s % 12 = 11 ∧ t % 12 = 0 ∧ 0 < t ∧
      t*(s+1)^2 ≤ r ∧ s*d = t*(r+s+1)+1))
    (hx : p*c < r*d) (hr : r ≤ p+h+1)
    {G : ℕ} (bh : h+1 ≤ G) (bs : s+1 ≤ G) (hg : 2*G ≤ p)
    (hgmax : G = max (h+1) (s+1)) :
    s*m+12 ≤ h*t := by
  have ha := a.2.2.2.1
  have hb := b.2.2.2.1
  have ah := a.2.1
  have bt := b.2.1
  have h1 : h*t % 12 = 0 := by rw [Nat.mul_mod, b.2.2.1]; simp
  have h2 : s*m % 12 = 0 := by rw [Nat.mul_mod, a.2.2.1]; simp
  by_contra! hbad
  have hne := ne_slope a b hx hr
  have h3 : h*t+12 ≤ s*m := by omega
  have h4 : m*p^2 ≤ h*(p*c) := by
    calc
      _ ≤ p*(m*(p+h+1)+1) := by nlinarith [Nat.zero_le (p*m*h)]
      _ = _ := by rw [← a.2.2.2.2.2]; ring
  have h5 : s*(r*d) ≤ t*(p^2+6*p*G) := by
    calc
      _ = r*(t*(r+s+1)+1) := by rw [← b.2.2.2.2.2]; ring
      _ ≤ r*(t*(r+s+2)) := by gcongr; nlinarith
      _ = t*(r*(r+s+2)) := by ring
      _ ≤ t*((p+G)*(p+3*G)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ _ := by gcongr; nlinarith
  have h6 : (h*t+12)*p^2 < h*t*(p^2+6*p*G) := by
    calc
      _ ≤ s*m*p^2 := Nat.mul_le_mul_right _ h3
      _ = s*(m*p^2) := by ring
      _ ≤ s*(h*(p*c)) := Nat.mul_le_mul_left _ h4
      _ < s*(h*(r*d)) := by gcongr <;> omega
      _ = h*(s*(r*d)) := by ring
      _ ≤ h*(t*(p^2+6*p*G)) := Nat.mul_le_mul_left _ h5
      _ = _ := by ring
  have h7 : h*t*G ≤ 2*p := minor_bound a b hr bh hg hgmax (by omega) (le_refl _)
  have h8 := Nat.mul_le_mul_left (6*p) h7
  nlinarith only [h8,h6]

lemma rank_drop (a : (p % 12 = 1 ∧ h % 12 = 11 ∧ m % 12 = 0 ∧ 0 < m ∧
      m*(h+1)^2 ≤ p ∧ h*c = m*(p+h+1)+1))
    (b : (r % 12 = 1 ∧ s % 12 = 11 ∧ t % 12 = 0 ∧ 0 < t ∧
      t*(s+1)^2 ≤ r ∧ s*d = t*(r+s+1)+1))
    (hx : p*c < r*d) (hr : r ≤ p+h+1) :
    r^2*s/t < p^2*h/m := by
  let G := max (h+1) (s+1)
  have bh : h+1 ≤ G := le_max_left _ _
  have bs : s+1 ≤ G := le_max_right _ _
  have ah := a.2.1
  have bt := b.2.1
  have ha := a.2.2.2.1
  have hb := b.2.2.2.1
  have am := a.2.2.2.2.1
  have bm := b.2.2.2.2.1
  have hl : (h+1)^2 ≤ p := le_trans (Nat.le_mul_of_pos_left _ ha) am
  have hl' : (s+1)^2 ≤ r := le_trans (Nat.le_mul_of_pos_left _ hb) bm
  have hg : 2*G ≤ p := by
    have hh : 3*(h+1) ≤ p := by nlinarith [show 11 ≤ h by omega]
    have hs : 3*(s+1) ≤ r := by nlinarith [show 11 ≤ s by omega]
    dsimp [G]; omega
  have slope := slope_up a b hx hr bh bs hg rfl
  have h1 : s*m*G ≤ 2*p := minor_bound a b hr bh hg rfl (le_refl _) (by omega)
  have h2 : t*m ≤ 2*p^2 := by
    have hmp : m ≤ p := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) am
    have htr : t ≤ r := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) bm
    rw [show 2*p^2 = (2*p)*p by ring]
    exact Nat.mul_le_mul (by omega) hmp
  have h3 : (r^2*s+t)*m ≤ p^2*h*t := by
    have ht := Nat.mul_le_mul_left (p^2) slope
    have hrp := Nat.mul_le_mul_right (s*m) (show r^2 ≤ p^2+3*p*G by
      have hpr : r ≤ p+G := by omega
      nlinarith)
    have h4 := Nat.mul_le_mul_left (3*p) h1
    nlinarith only [h2,ht,hrp,h4]
  have h4 := Nat.mul_le_mul_right m (Nat.div_mul_le_self (r^2*s) t)
  apply Nat.lt_of_succ_le
  apply (Nat.le_div_iff_mul_le ha).mpr
  apply Nat.le_of_mul_le_mul_right _ hb
  nlinarith only [h3,h4]


lemma rise_of_small {p q c d : ℕ} (hp : p % 12 = 1) (hq : q % 12 = 1)
    (hc : c % 12 = 11) (hd : d % 12 = 11)
    (hup : p < q) (he : q*d=p*c+c+1)
    (hsmall : (p*c)*(q-p)^3 ≤ p^3) :
    (p % 12 = 1 ∧ (q-p-1) % 12 = 11 ∧ (c-d) % 12 = 0 ∧ 0 < (c-d) ∧
      (c-d)*((q-p-1)+1)^2 ≤ p ∧ (q-p-1)*c = (c-d)*(p+(q-p-1)+1)+1) := by
  let h := q-p-1
  let m := c-d
  have hh : h % 12 = 11 := by dsimp [h]; omega
  have hq' : q = p+h+1 := by dsimp [h]; omega
  have hcd : d < c := by
    by_contra! hbad
    have h1 := Nat.mul_le_mul_left q hbad
    have h2 := Nat.mul_le_mul_right c (show p+12 ≤ q by omega)
    rw [add_mul] at h2
    omega
  have hm : m % 12 = 0 := by dsimp [m]; omega
  have hm' : m > 0 := by dsimp [m]; omega
  have hmc : m + d = c := by dsimp [m]; omega
  have heq : h*c = m*(p+h+1)+1 := by
    rw [← hq']
    have hv : q*c = q*(m+d) := by rw [hmc]
    rw [mul_add, he, mul_comm q m, hq', add_mul, add_mul, one_mul] at hv
    rw [hq']
    omega
  refine ⟨hp, hh, hm, hm', ?_, heq⟩
  have hpos : 0 < p := by omega
  have hs : c * (h+1)^3 ≤ p^2 := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [← mul_assoc, ← show q-p = h+1 by omega, show p*p^2=p^3 by ring]
    exact hsmall
  have ht : p*m ≤ (h+1)*c := by
    have hr := Nat.mul_le_mul_left m (show p ≤ p+h+1 by omega)
    rw [add_mul, one_mul, mul_comm p m]
    omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ = p*m*(h+1)^2 := by ring
    _ ≤ (h+1)*c*(h+1)^2 := Nat.mul_le_mul_right _ ht
    _ = c*(h+1)^3 := by ring
    _ ≤ p*p := by simpa only [sq] using hs

lemma next_rise {P : ℕ → ℕ} (hex : ∀ i, ∃ j, i ≤ j ∧ P j < P (j+1))
    (i : ℕ) : ∃ j, i < j ∧ P j < P (j+1) ∧ P j ≤ P (i+1) := by
  classical
  have ex := hex (i+1)
  let j := Nat.find ex
  obtain ⟨hij,hj⟩ : i+1 ≤ j ∧ P j < P (j+1) := Nat.find_spec ex
  refine ⟨j, hij, hj, ?_⟩
  suffices ∀ k, i+1 ≤ k → k ≤ j → P k ≤ P (i+1) from this j hij (le_refl _)
  intro k hk
  induction hk with
  | refl => exact fun _ => le_refl _
  | @step k hk ih =>
    intro hkj
    have hnk : P (k+1) ≤ P k := by
      by_contra! h
      have hh : j ≤ k := Nat.find_min' ex ⟨hk,h⟩
      omega
    exact hnk.trans (ih (by omega))

theorem large_abstract {x P C : ℕ → ℕ} (hx : StrictMono x)
    (hp : ∀ i, P i % 12 = 1) (hc : ∀ i, C i % 12 = 11)
    (hb : ∀ i, P i * C i = x i) (hs : ∀ i, x (i+1) = x i+C i+1)
    (hex : ∀ i, ∃ j, i ≤ j ∧ P j < P (j+1)) (B : ℕ) :
    ∃ i, B ≤ i ∧ P i < P (i+1) ∧ P i ^ 3 < x i * (P (i+1)-P i)^3 := by
  classical
  by_contra hno
  let rank := fun i => P i ^ 2 * (P (i+1)-P i-1) / (C i-C (i+1))
  have small (i : ℕ) (hib : B ≤ i) (hi : P i < P (i+1)) :
      ((P i) % 12 = 1 ∧ (P (i+1)-P i-1) % 12 = 11 ∧ (C i-C (i+1)) % 12 = 0 ∧ 0 < (C i-C (i+1)) ∧
      (C i-C (i+1))*((P (i+1)-P i-1)+1)^2 ≤ (P i) ∧ (P (i+1)-P i-1)*(C i) = (C i-C (i+1))*((P i)+(P (i+1)-P i-1)+1)+1) := by
    apply rise_of_small (hp i) (hp (i+1)) (hc i) (hc (i+1)) hi
    · rw [hb, hb, hs]
    · rw [hb]
      exact le_of_not_gt (fun h => hno ⟨i,hib,hi,h⟩)
  have he : ∃ k : ℕ, ∃ i, B ≤ i ∧ P i < P (i+1) ∧ rank i = k := by
    obtain ⟨i, hbi, hi⟩ := hex B
    exact ⟨rank i, i, hbi, hi, rfl⟩
  obtain ⟨i, hbi, hi, hmin⟩ := Nat.find_spec he
  obtain ⟨j, hij, hj, hj'⟩ := next_rise hex i
  have hbj : B ≤ j := by omega
  have hlow : Nat.find he ≤ rank j := Nat.find_min' he ⟨j, hbj, hj, rfl⟩
  have hdrop : rank j < rank i := rank_drop (small i hbi hi) (small j hbj hj)
    (by rw [hb, hb]; exact hx hij) (by omega)
  omega

end

theorem main : H1 → H2 → OMA.R_oeis_a269304_R1_H1_R1.H1 := by
  intro small_input large_input n hn
  by_contra hno
  let x := fun i : ℕ => (step^[i]) n
  let P := fun i : ℕ => max 1 ((x i).primeFactors.sup id)
  let C := fun i : ℕ => x i / P i
  have hs (i : ℕ) : x (i + 1) = step (x i) := by
    simp only [x, Function.iterate_succ_apply']
  have hg (i : ℕ) : P i % 12 = 1 := by
    by_contra h
    exact hno ⟨i, h⟩
  have hres (i : ℕ) : x i % 12 = 11 := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [hs]; exact next_eleven ih (hg i)
  have hx (i : ℕ) : 1 < x i := by
    have := hres i
    omega
  have hmono : StrictMono x := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [hs]
    unfold step
    exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
  have hb (i : ℕ) : P i * C i = x i := gpf_mul_div (hx i)
  have hc (i : ℕ) : C i % 12 = 11 := by
    have h := hres i
    rw [← hb i, Nat.mul_mod, hg i, one_mul, Nat.mod_mod] at h
    exact h
  have he (i : ℕ) : ∃ j, i ≤ j ∧ P j < P (j+1) := by
    obtain ⟨k, hk⟩ := exists_upward (x := fun a => x (i+a))
      (fun a => hx (i+a)) (fun a => by simpa only [Nat.add_assoc] using hs (i+a))
    refine ⟨i+k, Nat.le_add_right _ _, ?_⟩
    rw [Nat.add_assoc]
    exact hk
  have htime (i : ℕ) : i ≤ x i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [hs]
      unfold step
      exact Nat.succ_le_succ (ih.trans (Nat.le_add_right _ _))
  obtain ⟨i, hbi, hi, hlarge⟩ := large_abstract hmono hg hc hb hs he (35^6)
  have he' : ∃ k : ℕ, (max 1 (((step^[k]) (x i)).primeFactors.sup id)) % 12 ≠ 1 := by
    let p := P i
    let q := P (i+1)
    let g := q-p
    have hq : max 1 ((step (x i)).primeFactors.sup id) = q := by
      rw [← hs]
    by_cases hsq : x i ≤ p^2
    · have hpg : p < g^3 := by
        by_contra! h
        have hu : x i * g^3 ≤ p^3 := by
          rw [show p^3 = p^2*p by ring]
          exact Nat.mul_le_mul hsq h
        exact Nat.not_lt_of_ge hu hlarge
      have hng : x i < g^6 := by
        rw [show g^6 = (g^3)^2 by ring]
        exact lt_of_le_of_lt hsq (by gcongr)
      have hg36 : 36 ≤ g := by
        by_contra! hbad
        have hle := Nat.pow_le_pow_left (show g ≤ 35 by omega) 6
        exact Nat.not_lt_of_ge (hle.trans (hbi.trans (htime i))) hng
      have hh := small_input (x i)
      dsimp only at hh
      rw [hq] at hh
      exact hh (hres i) (hg i) (hg (i+1)) hi hsq hlarge hg36 hpg hng
    · have hh := large_input (x i)
      dsimp only at hh
      rw [hq] at hh
      exact hh (hres i) (hg i) (hg (i+1)) hi (Nat.lt_of_not_ge hsq) hlarge
  obtain ⟨k,hk⟩ := he'
  apply hno
  refine ⟨k+i, ?_⟩
  rw [Function.iterate_add_apply]
  exact hk

end OMA.R_oeis_a269304_R1_H1_R1_H1_R2
