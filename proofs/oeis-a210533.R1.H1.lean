import OMAReductions.R_oeis_a210533_R1
import Mathlib

/-!
Proof of `OMA.R_oeis_a210533_R1.H1` (`2 < n ≤ 1000` case of OEIS A210533).

For each `3 ≤ n ≤ 1000`, we exhibit `(x, y)` with `x + y = 2 * n`, `0 < x`, `0 < y`,
`x - 1` and `x + 1` certified prime via `isPrimeFast` (trial division up to `53`, valid
up to `3480 < 59^2`), and both `x` and `x^3 + y^3` certified practical via Stewart's
prime-power criterion (`practical_mul_prime_pow`).
-/

namespace OeisA210533H1

open OMA.S_oeis_a210533

private def sp0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]
private def sp1 : List ℕ := [23, 29, 31, 37, 41, 43, 47, 53]
private def smallPrimes : List ℕ := sp0 ++ sp1

private def firstDiv (ps : List ℕ) (m : ℕ) : Option ℕ :=
  match ps with
  | [] => none
  | p :: rest => if m % p = 0 then some p else firstDiv rest m

private def isPrimeFast (m : ℕ) : Bool :=
  if m ≤ 1 then false
  else
    match firstDiv smallPrimes m with
    | none => true
    | some p => p == m

private lemma sp0_prime : ∀ p ∈ sp0, Nat.Prime p := by decide
private lemma sp1_prime : ∀ p ∈ sp1, Nat.Prime p := by decide
private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, Nat.Prime p := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact sp0_prime p h
  · exact sp1_prime p h

private def checkSmallSpan (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let d := lo + n
    (!(firstDiv [2, 3, 5, 7, 11] d).isNone || (d ∈ smallPrimes)) && checkSmallSpan lo n

private lemma smallSpan0 : checkSmallSpan 12 25 = true := by rfl
private lemma smallSpan1 : checkSmallSpan 37 22 = true := by rfl

private lemma firstDiv_none {ps : List ℕ} {m : ℕ} (h : firstDiv ps m = none) :
    ∀ p ∈ ps, ¬ p ∣ m := by
  induction ps with
  | nil => intro p hp; simp at hp
  | cons q rest ih =>
    by_cases hq : m % q = 0
    · simp [firstDiv, hq] at h
    · simp only [firstDiv, hq, ↓reduceIte] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp_rest
      · exact fun hd => hq (Nat.dvd_iff_mod_eq_zero.mp hd)
      · exact ih h p hp_rest

private lemma firstDiv_some {ps : List ℕ} {m p : ℕ} (h : firstDiv ps m = some p) :
    p ∈ ps ∧ p ∣ m := by
  induction ps with
  | nil => simp [firstDiv] at h
  | cons q rest ih =>
    by_cases hq : m % q = 0
    · simp only [firstDiv, hq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, Nat.dvd_of_mod_eq_zero hq⟩
    · simp only [firstDiv, hq, ↓reduceIte] at h
      obtain ⟨hm, hd⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hd⟩

private lemma checkSmallSpan_spec : ∀ lo n d : ℕ,
    checkSmallSpan lo n = true → lo ≤ d → d < lo + n →
    (firstDiv [2, 3, 5, 7, 11] d = none → d ∈ smallPrimes) := by
  intro lo n
  induction n with
  | zero => intro d _ h1 h2; omega
  | succ n ih =>
    intro d hchk h1 h2 hnone
    simp only [checkSmallSpan, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hchk
    by_cases hd : d = lo + n
    · subst hd
      rcases hchk.1 with hnot | hmem
      · simp [hnone] at hnot
      · exact hmem
    · exact ih d hchk.2 h1 (by omega) hnone

private lemma smallPrimes_le11 : ∀ d : ℕ, 2 ≤ d → d ≤ 11 → Nat.Prime d → d ∈ smallPrimes := by decide

private lemma smallPrimes_complete : ∀ d : ℕ, 2 ≤ d → d ≤ 58 → Nat.Prime d → d ∈ smallPrimes := by
  intro d hd2 hd58 hp
  by_cases h11 : d ≤ 11
  · exact smallPrimes_le11 d hd2 h11 hp
  · have hnone : firstDiv [2, 3, 5, 7, 11] d = none := by
      cases hfd : firstDiv [2, 3, 5, 7, 11] d with
      | none => rfl
      | some p =>
        obtain ⟨hmem, hdvd⟩ := firstDiv_some hfd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | heq
        · rcases hmem with rfl | rfl | rfl | rfl | rfl <;> omega
        · rcases hmem with rfl | rfl | rfl | rfl | rfl <;> omega
    by_cases s0 : d < 37
    · exact checkSmallSpan_spec 12 25 d smallSpan0 (by omega) s0 hnone
    · exact checkSmallSpan_spec 37 22 d smallSpan1 (by omega) (by omega) hnone

private lemma isPrimeFast_sound {m : ℕ} (hm : m ≤ 3480) (h : isPrimeFast m = true) :
    m.Prime := by
  by_cases hm1 : m ≤ 1
  · simp [isPrimeFast, hm1] at h
  · simp only [isPrimeFast, show ¬ m ≤ 1 by omega, ↓reduceIte] at h
    cases hfd : firstDiv smallPrimes m with
    | none =>
      have hno := firstDiv_none hfd
      by_contra hnp
      have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
      have hle : m.minFac ≤ 58 := by
        by_contra hgt
        have h59 : 59 ≤ m.minFac := by omega
        have : 59 ^ 2 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left h59 2
        omega
      exact hno m.minFac (smallPrimes_complete m.minFac hp.two_le hle hp) (Nat.minFac_dvd m)
    | some p =>
      rw [hfd] at h
      simp only [beq_iff_eq] at h
      obtain ⟨hmem, _⟩ := firstDiv_some hfd
      rw [← h]
      exact smallPrimes_prime p hmem

private def geomSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geomSum p e + p ^ (e + 1)

private lemma geomSum_eq (p e : ℕ) : geomSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [geomSum]
  | succ e ih => rw [geomSum, Finset.sum_range_succ, ih]

private lemma geomSum_succ_alt (p n : ℕ) : geomSum p (n + 1) = 1 + p * geomSum p n := by
  induction n with
  | zero => simp [geomSum]
  | succ n ih =>
    calc
      geomSum p (n + 2) = geomSum p (n + 1) + p ^ (n + 2) := rfl
      _ = (1 + p * geomSum p n) + p * p ^ (n + 1) := by rw [ih]; ring
      _ = 1 + p * (geomSum p n + p ^ (n + 1)) := by ring
      _ = 1 + p * geomSum p (n + 1) := by rfl

private lemma pow_le_geom_succ (p S n : ℕ) (hp : p ≤ S + 1) :
    p ^ (n + 1) ≤ S * geomSum p n + 1 := by
  induction n with
  | zero => simpa [geomSum] using hp
  | succ n ih =>
    calc
      p ^ (n + 2) = p * p ^ (n + 1) := by ring
      _ ≤ p * (S * geomSum p n + 1) := Nat.mul_le_mul_left p ih
      _ = S * (p * geomSum p n) + p := by ring
      _ ≤ S * (p * geomSum p n) + (S + 1) := by omega
      _ = S * (1 + p * geomSum p n) + 1 := by ring
      _ = S * geomSum p (n + 1) + 1 := by rw [geomSum_succ_alt]

private lemma practical_one : Practical 1 := by
  refine ⟨by decide, fun k hk => ?_⟩
  have hsum : (∑ d ∈ (1 : ℕ).divisors, d) = 1 := by decide
  rw [hsum] at hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private def layer (m p n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).biUnion fun i => m.divisors.image (· * p ^ i)

private lemma layer_subset {m p e n : ℕ} (hm : 0 < m) (hp : p.Prime) (hne : n ≤ e) :
    layer m p n ⊆ (m * p ^ e).divisors := by
  intro x hx
  simp only [layer, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hx
  rcases hx with ⟨i, hi, d, hd, rfl⟩
  exact Nat.mem_divisors.mpr
    ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hd) (Nat.pow_dvd_pow p (by omega)),
     (Nat.mul_pos hm (pow_pos hp.pos e)).ne'⟩

private lemma layer_disjoint {m p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ m) (n : ℕ) :
    Disjoint (layer m p n) (m.divisors.image (· * p ^ (n + 1))) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [layer, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hx1 hx2
  rcases hx1 with ⟨i, hi, d₁, hd₁, h1⟩
  rcases hx2 with ⟨d₂, hd₂, h2⟩
  have h_eq : d₁ * p ^ i = (d₂ * p ^ (n + 1 - i)) * p ^ i := by
    calc
      d₁ * p ^ i = x := h1
      _ = d₂ * p ^ (n + 1) := h2.symm
      _ = d₂ * (p ^ (n + 1 - i) * p ^ i) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ = (d₂ * p ^ (n + 1 - i)) * p ^ i := by ring
  have hd_eq : d₁ = d₂ * p ^ (n + 1 - i) :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos i) h_eq
  have hp_dvd_pow : p ∣ p ^ (n + 1 - i) := dvd_pow_self p (by omega)
  have hp_dvd_d1 : p ∣ d₁ := hd_eq ▸ dvd_mul_of_dvd_right hp_dvd_pow d₂
  exact hndvd (hp_dvd_d1.trans (Nat.dvd_of_mem_divisors hd₁))

private lemma layer_covers {m p S : ℕ} (hm : Practical m) (hS : ∑ d ∈ m.divisors, d = S)
    (hp : p.Prime) (hndvd : ¬ p ∣ m) (hle : p ≤ S + 1) :
    ∀ n k : ℕ, k ≤ S * geomSum p n → ∃ s ⊆ layer m p n, ∑ x ∈ s, x = k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hkS : k ≤ S := by simpa [geomSum] using hk
    obtain ⟨s, hs, hsum⟩ := hm.2 k (hS ▸ hkS)
    refine ⟨s, fun x hx => ?_, hsum⟩
    simp only [layer, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨0, by omega, x, hs hx, by simp⟩
  | succ n ih =>
    intro k hk
    let T := S * geomSum p n
    let P := p ^ (n + 1)
    have hP_pos : 0 < P := pow_pos hp.pos (n + 1)
    have hT_eq : S * geomSum p (n + 1) = T + S * P := by
      change S * (geomSum p n + P) = S * geomSum p n + S * P
      ring
    have hk' : k ≤ T + S * P := hT_eq ▸ hk
    let q := min S (k / P)
    let r := k - q * P
    have hq_le : q ≤ S := min_le_left _ _
    have hqp_le : q * P ≤ k := by
      by_cases hdiv : k / P ≤ S
      · have hq : q = k / P := min_eq_right hdiv
        rw [hq]
        exact Nat.div_mul_le_self k P
      · have hq : q = S := min_eq_left (by omega)
        rw [hq]
        exact le_trans (Nat.mul_le_mul_right P (by omega : S ≤ k / P)) (Nat.div_mul_le_self k P)
    have hpow_le : P ≤ T + 1 := pow_le_geom_succ p S n hle
    have hr_le : r ≤ T := by
      by_cases hdiv : k / P ≤ S
      · have hq : q = k / P := min_eq_right hdiv
        have hdm := Nat.div_add_mod k P
        have hmod : k % P < P := Nat.mod_lt k hP_pos
        dsimp [r]
        rw [hq]
        rw [mul_comm P (k / P)] at hdm
        omega
      · have hq : q = S := min_eq_left (by omega)
        dsimp [r]
        rw [hq]
        omega
    obtain ⟨s₀, hs₀, hsum₀⟩ := hm.2 q (hS ▸ hq_le)
    obtain ⟨s₁, hs₁, hsum₁⟩ := ih r hr_le
    let s₀' := s₀.image (· * P)
    have hs₀' : s₀' ⊆ m.divisors.image (· * P) := Finset.image_subset_image hs₀
    have hdisj : Disjoint s₁ s₀' := (layer_disjoint hp hndvd n).mono hs₁ hs₀'
    refine ⟨s₁ ∪ s₀', ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx0
      · have hmem := hs₁ hx1
        simp only [layer, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hmem ⊢
        rcases hmem with ⟨i, hi, d, hd, hdx⟩
        exact ⟨i, by omega, d, hd, hdx⟩
      · have hmem := hs₀' hx0
        simp only [layer, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hmem ⊢
        rcases hmem with ⟨d, hd, hdx⟩
        exact ⟨n + 1, by omega, d, hd, hdx⟩
    · rw [Finset.sum_union hdisj, hsum₁]
      have hinj : Function.Injective (· * P) := fun a b hab => Nat.eq_of_mul_eq_mul_right hP_pos hab
      rw [Finset.sum_image (fun a _ b _ hab => hinj hab), ← Finset.sum_mul, hsum₀]
      omega

private lemma practical_mul_prime_pow {m p e S : ℕ} (hm : Practical m)
    (hS : ∑ d ∈ m.divisors, d = S) (hp : p.Prime) (hndvd : ¬ p ∣ m) (hle : p ≤ S + 1) :
    Practical (m * p ^ e) ∧ ∑ d ∈ (m * p ^ e).divisors, d = S * geomSum p e := by
  have hcop : Nat.Coprime m (p ^ e) := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right e
  have hsum : ∑ d ∈ (m * p ^ e).divisors, d = S * geomSum p e := by
    rw [hcop.sum_divisors_mul, Nat.sum_divisors_prime_pow hp, hS, geomSum_eq]
  refine ⟨⟨Nat.mul_pos hm.1 (pow_pos hp.pos e), fun k hk => ?_⟩, hsum⟩
  obtain ⟨s, hs, hksum⟩ := layer_covers hm hS hp hndvd hle e k (hsum ▸ hk)
  exact ⟨s, hs.trans (layer_subset hm.1 hp le_rfl), hksum⟩

private def checkPracAux (m S : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], target => m == target
  | (p, e) :: rest, target =>
    Nat.ble p 3480 && isPrimeFast p && Nat.ble 1 e && !(m % p == 0) && Nat.ble p (S + 1) &&
      checkPracAux (m * p ^ e) (S * geomSum p e) rest target

private def checkPrac (target : ℕ) (cs : List (ℕ × ℕ)) : Bool :=
  checkPracAux 1 1 cs target

private lemma checkPracAux_sound : ∀ (cs : List (ℕ × ℕ)) (m S target : ℕ),
    Practical m → (∑ d ∈ m.divisors, d = S) →
    checkPracAux m S cs target = true → Practical target := by
  intro cs
  induction cs with
  | nil =>
    intro m S target hm _ h
    simp only [checkPracAux, beq_iff_eq] at h
    exact h ▸ hm
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    intro m S target hm hS h
    simp only [checkPracAux, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hpbd, hpf⟩, he1⟩, hmod⟩, hple⟩, hrest⟩
    have hp : p.Prime := isPrimeFast_sound hpbd hpf
    have hndvd : ¬ p ∣ m := fun hd => by simp [Nat.dvd_iff_mod_eq_zero.mp hd] at hmod
    obtain ⟨hm', hS'⟩ := practical_mul_prime_pow hm hS hp hndvd hple (e := e)
    exact ih (m * p ^ e) (S * geomSum p e) target hm' hS' hrest

private lemma checkPrac_sound (target : ℕ) (cs : List (ℕ × ℕ))
    (h : checkPrac target cs = true) : Practical target :=
  checkPracAux_sound cs 1 1 target practical_one (by decide) h

private def checkWitEntry (n : ℕ) : ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) → Bool
  | (x, y, cx, cxy) =>
    Nat.ble 1 x && Nat.ble 1 y && (x + y == 2 * n) && Nat.ble (x + 1) 3480 &&
    isPrimeFast (x - 1) && isPrimeFast (x + 1) &&
    checkPrac x cx && checkPrac (x ^ 3 + y ^ 3) cxy

private lemma checkWitEntry_sound (n : ℕ) (w : ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))
    (h : checkWitEntry n w = true) : 0 < a n := by
  rcases w with ⟨x, y, cx, cxy⟩
  simp only [checkWitEntry, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hx1, hy1⟩, hsum⟩, hxbd⟩, hp1⟩, hp2⟩, hcx⟩, hcxy⟩
  have hP : P n x y :=
    ⟨hsum, hx1, hy1, isPrimeFast_sound (by omega) hp1, isPrimeFast_sound (by omega) hp2,
     checkPrac_sound x cx hcx, checkPrac_sound (x ^ 3 + y ^ 3) cxy hcxy⟩
  have hfin : ({t : ℕ × ℕ | P n t.1 t.2} : Set (ℕ × ℕ)).Finite := by
    refine (Finset.finite_toSet (Finset.range (2 * n) ×ˢ Finset.range (2 * n))).subset ?_
    rintro ⟨a, b⟩ ⟨hab, ha, hb, _⟩
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by omega, by omega⟩
  exact (Set.ncard_pos hfin).mpr ⟨(x, y), hP⟩

private def checkWitSpan (lo : ℕ) : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) → Bool
  | [] => true
  | w :: ws => checkWitEntry lo w && checkWitSpan (lo + 1) ws

private lemma checkWitSpan_sound (lo : ℕ) (ws : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (h : checkWitSpan lo ws = true) :
    ∀ n, lo ≤ n → n < lo + ws.length → 0 < a n := by
  induction ws generalizing lo with
  | nil => intro n h1 h2; simp at h2; omega
  | cons w ws ih =>
    intro n h1 h2
    simp only [checkWitSpan, Bool.and_eq_true] at h
    simp only [List.length_cons] at h2
    by_cases hcur : n = lo
    · subst hcur; exact checkWitEntry_sound n w h.1
    · exact ih (lo + 1) h.2 n (by omega) (by omega)

private def wits0 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (4, 2, [(2, 2)], [(2, 3), (3, 2)]),
  (4, 4, [(2, 2)], [(2, 7)]),
  (4, 6, [(2, 2)], [(2, 3), (5, 1), (7, 1)]),
  (4, 8, [(2, 2)], [(2, 6), (3, 2)]),
  (6, 8, [(2, 1), (3, 1)], [(2, 3), (7, 1), (13, 1)]),
  (4, 12, [(2, 2)], [(2, 8), (7, 1)]),
  (6, 12, [(2, 1), (3, 1)], [(2, 3), (3, 5)]),
  (12, 8, [(2, 2), (3, 1)], [(2, 6), (5, 1), (7, 1)]),
  (6, 16, [(2, 1), (3, 1)], [(2, 3), (7, 2), (11, 1)]),
  (12, 12, [(2, 2), (3, 1)], [(2, 7), (3, 3)]),
  (12, 14, [(2, 2), (3, 1)], [(2, 3), (13, 1), (43, 1)]),
  (12, 16, [(2, 2), (3, 1)], [(2, 6), (7, 1), (13, 1)]),
  (4, 26, [(2, 2)], [(2, 3), (3, 2), (5, 1), (7, 2)]),
  (12, 20, [(2, 2), (3, 1)], [(2, 9), (19, 1)]),
  (12, 22, [(2, 2), (3, 1)], [(2, 3), (7, 1), (13, 1), (17, 1)]),
  (12, 24, [(2, 2), (3, 1)], [(2, 6), (3, 5)]),
  (18, 20, [(2, 1), (3, 2)], [(2, 3), (7, 1), (13, 1), (19, 1)]),
  (30, 10, [(2, 1), (3, 1), (5, 1)], [(2, 5), (5, 3), (7, 1)]),
  (18, 24, [(2, 1), (3, 2)], [(2, 3), (3, 3), (7, 1), (13, 1)]),
  (12, 32, [(2, 2), (3, 1)], [(2, 6), (7, 2), (11, 1)]),
  (30, 16, [(2, 1), (3, 1), (5, 1)], [(2, 3), (13, 2), (23, 1)]),
  (12, 36, [(2, 2), (3, 1)], [(2, 8), (3, 3), (7, 1)]),
  (30, 20, [(2, 1), (3, 1), (5, 1)], [(2, 3), (5, 4), (7, 1)]),
  (4, 48, [(2, 2)], [(2, 6), (7, 1), (13, 1), (19, 1)]),
  (18, 36, [(2, 1), (3, 2)], [(2, 3), (3, 8)])
]

private lemma wits0_ok : checkWitSpan 3 wits0 = true := by rfl

private lemma wits0_len : wits0.length = 25 := by rfl

private def wits1 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (42, 14, [(2, 1), (3, 1), (7, 1)], [(2, 5), (7, 4)]),
  (18, 40, [(2, 1), (3, 2)], [(2, 3), (7, 1), (29, 1), (43, 1)]),
  (30, 30, [(2, 1), (3, 1), (5, 1)], [(2, 4), (3, 3), (5, 3)]),
  (60, 2, [(2, 2), (3, 1), (5, 1)], [(2, 3), (13, 1), (31, 1), (67, 1)]),
  (18, 46, [(2, 1), (3, 2)], [(2, 8), (13, 1), (31, 1)]),
  (18, 48, [(2, 1), (3, 2)], [(2, 3), (3, 3), (7, 2), (11, 1)]),
  (18, 50, [(2, 1), (3, 2)], [(2, 4), (13, 1), (17, 1), (37, 1)]),
  (42, 28, [(2, 1), (3, 1), (7, 1)], [(2, 3), (5, 1), (7, 4)]),
  (12, 60, [(2, 2), (3, 1)], [(2, 7), (3, 5), (7, 1)]),
  (72, 2, [(2, 3), (3, 2)], [(2, 3), (13, 1), (37, 1), (97, 1)]),
  (12, 64, [(2, 2), (3, 1)], [(2, 6), (7, 1), (19, 1), (31, 1)]),
  (30, 48, [(2, 1), (3, 1), (5, 1)], [(2, 3), (3, 3), (7, 2), (13, 1)]),
  (4, 76, [(2, 2)], [(2, 8), (5, 1), (7, 3)]),
  (30, 52, [(2, 1), (3, 1), (5, 1)], [(2, 3), (7, 1), (41, 1), (73, 1)]),
  (42, 42, [(2, 1), (3, 1), (7, 1)], [(2, 4), (3, 3), (7, 3)]),
  (12, 74, [(2, 2), (3, 1)], [(2, 3), (7, 1), (13, 2), (43, 1)]),
  (60, 28, [(2, 2), (3, 1), (5, 1)], [(2, 7), (11, 1), (13, 2)]),
  (30, 60, [(2, 1), (3, 1), (5, 1)], [(2, 3), (3, 5), (5, 3)]),
  (6, 86, [(2, 1), (3, 1)], [(2, 4), (7, 1), (13, 1), (19, 1), (23, 1)]),
  (6, 88, [(2, 1), (3, 1)], [(2, 3), (7, 2), (37, 1), (47, 1)]),
  (72, 24, [(2, 3), (3, 2)], [(2, 11), (3, 3), (7, 1)]),
  (42, 56, [(2, 1), (3, 1), (7, 1)], [(2, 3), (7, 4), (13, 1)]),
  (60, 40, [(2, 2), (3, 1), (5, 1)], [(2, 6), (5, 4), (7, 1)]),
  (42, 60, [(2, 1), (3, 1), (7, 1)], [(2, 3), (3, 3), (17, 1), (79, 1)]),
  (72, 32, [(2, 3), (3, 2)], [(2, 9), (13, 1), (61, 1)])
]

private lemma wits1_ok : checkWitSpan 28 wits1 = true := by rfl

private lemma wits1_len : wits1.length = 25 := by rfl

private def wits2 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (42, 64, [(2, 1), (3, 1), (7, 1)], [(2, 3), (13, 1), (53, 1), (61, 1)]),
  (72, 36, [(2, 3), (3, 2)], [(2, 6), (3, 8)]),
  (30, 80, [(2, 1), (3, 1), (5, 1)], [(2, 3), (5, 3), (7, 2), (11, 1)]),
  (42, 70, [(2, 1), (3, 1), (7, 1)], [(2, 6), (7, 3), (19, 1)]),
  (60, 54, [(2, 2), (3, 1), (5, 1)], [(2, 3), (3, 3), (7, 1), (13, 1), (19, 1)]),
  (72, 44, [(2, 3), (3, 2)], [(2, 6), (13, 1), (19, 1), (29, 1)]),
  (12, 106, [(2, 2), (3, 1)], [(2, 3), (7, 1), (19, 2), (59, 1)]),
  (60, 60, [(2, 2), (3, 1), (5, 1)], [(2, 7), (3, 3), (5, 3)]),
  (4, 118, [(2, 2)], [(2, 3), (7, 1), (13, 1), (37, 1), (61, 1)]),
  (30, 94, [(2, 1), (3, 1), (5, 1)], [(2, 4), (7, 1), (13, 1), (19, 1), (31, 1)]),
  (42, 84, [(2, 1), (3, 1), (7, 1)], [(2, 3), (3, 5), (7, 3)]),
  (4, 124, [(2, 2)], [(2, 11), (7, 2), (19, 1)]),
  (60, 70, [(2, 2), (3, 1), (5, 1)], [(2, 3), (5, 3), (13, 1), (43, 1)]),
  (12, 120, [(2, 2), (3, 1)], [(2, 6), (3, 3), (7, 1), (11, 1), (13, 1)]),
  (6, 128, [(2, 1), (3, 1)], [(2, 3), (7, 1), (13, 1), (43, 1), (67, 1)]),
  (108, 28, [(2, 2), (3, 3)], [(2, 7), (17, 1), (19, 1), (31, 1)]),
  (72, 66, [(2, 3), (3, 2)], [(2, 3), (3, 3), (7, 1), (19, 1), (23, 1)]),
  (60, 80, [(2, 2), (3, 1), (5, 1)], [(2, 6), (5, 3), (7, 1), (13, 1)]),
  (18, 124, [(2, 1), (3, 2)], [(2, 3), (7, 1), (13, 1), (37, 1), (71, 1)]),
  (72, 72, [(2, 3), (3, 2)], [(2, 10), (3, 6)]),
  (12, 134, [(2, 2), (3, 1)], [(2, 3), (7, 1), (19, 1), (31, 1), (73, 1)]),
  (30, 118, [(2, 1), (3, 1), (5, 1)], [(2, 4), (7, 1), (13, 1), (31, 1), (37, 1)]),
  (60, 90, [(2, 2), (3, 1), (5, 1)], [(2, 3), (3, 3), (5, 4), (7, 1)]),
  (72, 80, [(2, 3), (3, 2)], [(2, 9), (7, 1), (13, 1), (19, 1)]),
  (42, 112, [(2, 1), (3, 1), (7, 1)], [(2, 3), (7, 5), (11, 1)])
]

private lemma wits2_ok : checkWitSpan 53 wits2 = true := by rfl

private lemma wits2_len : wits2.length = 25 := by rfl

private def wits3 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (60, 96, [(2, 2), (3, 1), (5, 1)], [(2, 6), (3, 3), (7, 2), (13, 1)]),
  (150, 8, [(2, 1), (3, 1), (5, 2)], [(2, 3), (7, 2), (79, 1), (109, 1)]),
  (60, 100, [(2, 2), (3, 1), (5, 1)], [(2, 9), (5, 3), (19, 1)]),
  (108, 54, [(2, 2), (3, 3)], [(2, 3), (3, 11)]),
  (60, 104, [(2, 2), (3, 1), (5, 1)], [(2, 6), (7, 1), (41, 1), (73, 1)]),
  (72, 94, [(2, 3), (3, 2)], [(2, 3), (7, 2), (37, 1), (83, 1)]),
  (42, 126, [(2, 1), (3, 1), (7, 1)], [(2, 5), (3, 3), (7, 4)]),
  (60, 110, [(2, 2), (3, 1), (5, 1)], [(2, 3), (5, 3), (7, 1), (13, 1), (17, 1)]),
  (60, 112, [(2, 2), (3, 1), (5, 1)], [(2, 6), (19, 1), (31, 1), (43, 1)]),
  (108, 66, [(2, 2), (3, 3)], [(2, 3), (3, 3), (13, 1), (19, 1), (29, 1)]),
  (30, 146, [(2, 1), (3, 1), (5, 1)], [(2, 6), (7, 3), (11, 1), (13, 1)]),
  (72, 106, [(2, 3), (3, 2)], [(2, 3), (13, 3), (89, 1)]),
  (60, 120, [(2, 2), (3, 1), (5, 1)], [(2, 6), (3, 5), (5, 3)]),
  (42, 140, [(2, 1), (3, 1), (7, 1)], [(2, 3), (7, 3), (13, 1), (79, 1)]),
  (12, 172, [(2, 2), (3, 1)], [(2, 7), (7, 1), (13, 1), (19, 1), (23, 1)]),
  (108, 78, [(2, 2), (3, 3)], [(2, 3), (3, 3), (7, 1), (31, 1), (37, 1)]),
  (12, 176, [(2, 2), (3, 1)], [(2, 6), (7, 2), (37, 1), (47, 1)]),
  (30, 160, [(2, 1), (3, 1), (5, 1)], [(2, 3), (5, 3), (7, 1), (19, 1), (31, 1)]),
  (60, 132, [(2, 2), (3, 1), (5, 1)], [(2, 10), (3, 3), (7, 1), (13, 1)]),
  (30, 164, [(2, 1), (3, 1), (5, 1)], [(2, 3), (7, 1), (19, 1), (43, 1), (97, 1)]),
  (4, 192, [(2, 2)], [(2, 6), (7, 2), (37, 1), (61, 1)]),
  (18, 180, [(2, 1), (3, 2)], [(2, 3), (3, 6), (7, 1), (11, 1), (13, 1)]),
  (150, 50, [(2, 1), (3, 1), (5, 2)], [(2, 5), (5, 6), (7, 1)]),
  (108, 94, [(2, 2), (3, 3)], [(2, 3), (13, 1), (101, 1), (199, 1)]),
  (72, 132, [(2, 3), (3, 2)], [(2, 6), (3, 3), (7, 1), (13, 1), (17, 1)])
]

private lemma wits3_ok : checkWitSpan 78 wits3 = true := by rfl

private lemma wits3_len : wits3.length = 25 := by rfl

private def wits4 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (6, 200, [(2, 1), (3, 1)], [(2, 3), (7, 1), (19, 1), (73, 1), (103, 1)]),
  (192, 16, [(2, 6), (3, 1)], [(2, 12), (7, 1), (13, 1), (19, 1)]),
  (42, 168, [(2, 1), (3, 1), (7, 1)], [(2, 3), (3, 3), (5, 1), (7, 3), (13, 1)]),
  (108, 104, [(2, 2), (3, 3)], [(2, 6), (19, 1), (37, 1), (53, 1)]),
  (192, 22, [(2, 6), (3, 1)], [(2, 3), (7, 2), (13, 2), (107, 1)]),
  (72, 144, [(2, 3), (3, 2)], [(2, 9), (3, 8)]),
  (198, 20, [(2, 1), (3, 2), (11, 1)], [(2, 3), (7, 1), (19, 1), (67, 1), (109, 1)]),
  (60, 160, [(2, 2), (3, 1), (5, 1)], [(2, 6), (5, 3), (7, 2), (11, 1)]),
  (108, 114, [(2, 2), (3, 3)], [(2, 3), (3, 3), (7, 3), (37, 1)]),
  (192, 32, [(2, 6), (3, 1)], [(2, 15), (7, 1), (31, 1)]),
  (4, 222, [(2, 2)], [(2, 3), (7, 2), (13, 1), (19, 1), (113, 1)]),
  (108, 120, [(2, 2), (3, 3)], [(2, 6), (3, 3), (7, 1), (13, 1), (19, 1)]),
  (72, 158, [(2, 3), (3, 2)], [(2, 3), (5, 1), (13, 1), (19, 2), (23, 1)]),
  (192, 40, [(2, 6), (3, 1)], [(2, 9), (13, 1), (29, 1), (37, 1)]),
  (18, 216, [(2, 1), (3, 2)], [(2, 3), (3, 6), (7, 1), (13, 1), (19, 1)]),
  (180, 56, [(2, 2), (3, 2), (5, 1)], [(2, 6), (37, 1), (43, 1), (59, 1)]),
  (18, 220, [(2, 1), (3, 2)], [(2, 3), (7, 1), (17, 1), (19, 2), (31, 1)]),
  (12, 228, [(2, 2), (3, 1)], [(2, 8), (3, 3), (5, 1), (7, 3)]),
  (198, 44, [(2, 1), (3, 2), (11, 1)], [(2, 3), (11, 4), (67, 1)]),
  (192, 52, [(2, 6), (3, 1)], [(2, 6), (43, 2), (61, 1)]),
  (72, 174, [(2, 3), (3, 2)], [(2, 3), (3, 3), (7, 2), (13, 1), (41, 1)]),
  (60, 188, [(2, 2), (3, 1), (5, 1)], [(2, 7), (7, 1), (13, 1), (19, 1), (31, 1)]),
  (150, 100, [(2, 1), (3, 1), (5, 2)], [(2, 3), (5, 7), (7, 1)]),
  (42, 210, [(2, 1), (3, 1), (7, 1)], [(2, 4), (3, 5), (7, 4)]),
  (4, 250, [(2, 2)], [(2, 3), (7, 1), (13, 3), (127, 1)])
]

private lemma wits4_ok : checkWitSpan 103 wits4 = true := by rfl

private lemma wits4_len : wits4.length = 25 := by rfl

private def wits5 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (192, 64, [(2, 6), (3, 1)], [(2, 20), (7, 1)]),
  (192, 66, [(2, 6), (3, 1)], [(2, 3), (3, 3), (13, 1), (43, 1), (61, 1)]),
  (240, 20, [(2, 4), (3, 1), (5, 1)], [(2, 6), (5, 3), (7, 1), (13, 1), (19, 1)]),
  (12, 250, [(2, 2), (3, 1)], [(2, 3), (13, 1), (31, 1), (37, 1), (131, 1)]),
  (72, 192, [(2, 3), (3, 2)], [(2, 9), (3, 3), (7, 2), (11, 1)]),
  (42, 224, [(2, 1), (3, 1), (7, 1)], [(2, 3), (7, 4), (19, 1), (31, 1)]),
  (12, 256, [(2, 2), (3, 1)], [(2, 6), (7, 1), (13, 1), (43, 1), (67, 1)]),
  (180, 90, [(2, 2), (3, 2), (5, 1)], [(2, 3), (3, 8), (5, 3)]),
  (180, 92, [(2, 2), (3, 2), (5, 1)], [(2, 8), (7, 2), (17, 1), (31, 1)]),
  (60, 214, [(2, 2), (3, 1), (5, 1)], [(2, 3), (13, 1), (19, 1), (37, 1), (137, 1)]),
  (18, 258, [(2, 1), (3, 2)], [(2, 4), (3, 3), (7, 1), (13, 1), (19, 1), (23, 1)]),
  (108, 170, [(2, 2), (3, 3)], [(2, 3), (7, 1), (13, 1), (61, 1), (139, 1)]),
  (4, 276, [(2, 2)], [(2, 7), (5, 1), (7, 1), (13, 1), (19, 2)]),
  (18, 264, [(2, 1), (3, 2)], [(2, 3), (3, 3), (7, 2), (37, 1), (47, 1)]),
  (192, 92, [(2, 6), (3, 1)], [(2, 6), (7, 1), (13, 1), (19, 1), (71, 1)]),
  (198, 88, [(2, 1), (3, 2), (11, 1)], [(2, 3), (11, 3), (13, 1), (61, 1)]),
  (192, 96, [(2, 6), (3, 1)], [(2, 15), (3, 5)]),
  (180, 110, [(2, 2), (3, 2), (5, 1)], [(2, 3), (5, 3), (13, 1), (19, 1), (29, 1)]),
  (192, 100, [(2, 6), (3, 1)], [(2, 6), (7, 1), (13, 1), (19, 1), (73, 1)]),
  (42, 252, [(2, 1), (3, 1), (7, 1)], [(2, 3), (3, 3), (7, 4), (31, 1)]),
  (60, 236, [(2, 2), (3, 1), (5, 1)], [(2, 7), (7, 1), (13, 1), (31, 1), (37, 1)]),
  (18, 280, [(2, 1), (3, 2)], [(2, 3), (13, 2), (109, 1), (149, 1)]),
  (150, 150, [(2, 1), (3, 1), (5, 2)], [(2, 4), (3, 3), (5, 6)]),
  (180, 122, [(2, 2), (3, 2), (5, 1)], [(2, 3), (13, 1), (151, 1), (487, 1)]),
  (228, 76, [(2, 2), (3, 1), (19, 1)], [(2, 8), (7, 1), (19, 3)])
]

private lemma wits5_ok : checkWitSpan 128 wits5 = true := by rfl

private lemma wits5_len : wits5.length = 25 := by rfl

private def wits6 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (30, 276, [(2, 1), (3, 1), (5, 1)], [(2, 3), (3, 5), (7, 2), (13, 1), (17, 1)]),
  (198, 110, [(2, 1), (3, 2), (11, 1)], [(2, 4), (7, 1), (11, 3), (61, 1)]),
  (270, 40, [(2, 1), (3, 3), (5, 1)], [(2, 3), (5, 3), (7, 2), (13, 1), (31, 1)]),
  (192, 120, [(2, 6), (3, 1)], [(2, 9), (3, 3), (7, 2), (13, 1)]),
  (12, 302, [(2, 2), (3, 1)], [(2, 3), (7, 1), (13, 1), (157, 1), (241, 1)]),
  (6, 310, [(2, 1), (3, 1)], [(2, 4), (7, 2), (13, 1), (37, 1), (79, 1)]),
  (60, 258, [(2, 2), (3, 1), (5, 1)], [(2, 3), (3, 3), (7, 2), (31, 1), (53, 1)]),
  (192, 128, [(2, 6), (3, 1)], [(2, 18), (5, 1), (7, 1)]),
  (180, 142, [(2, 2), (3, 2), (5, 1)], [(2, 3), (7, 1), (23, 1), (43, 1), (157, 1)]),
  (108, 216, [(2, 2), (3, 3)], [(2, 6), (3, 11)]),
  (108, 218, [(2, 2), (3, 3)], [(2, 3), (7, 1), (19, 1), (67, 1), (163, 1)]),
  (180, 148, [(2, 2), (3, 2), (5, 1)], [(2, 7), (7, 1), (13, 1), (19, 1), (41, 1)]),
  (198, 132, [(2, 1), (3, 2), (11, 1)], [(2, 3), (3, 3), (5, 1), (7, 1), (11, 3)]),
  (4, 328, [(2, 2)], [(2, 6), (7, 1), (13, 1), (73, 1), (83, 1)]),
  (30, 304, [(2, 1), (3, 1), (5, 1)], [(2, 3), (7, 1), (31, 1), (97, 1), (167, 1)]),
  (192, 144, [(2, 6), (3, 1)], [(2, 12), (3, 3), (7, 1), (13, 1)]),
  (312, 26, [(2, 3), (3, 1), (13, 1)], [(2, 3), (7, 1), (13, 4), (19, 1)]),
  (108, 232, [(2, 2), (3, 3)], [(2, 6), (5, 1), (7, 1), (17, 1), (19, 2)]),
  (180, 162, [(2, 2), (3, 2), (5, 1)], [(2, 3), (3, 6), (7, 1), (13, 1), (19, 1)]),
  (72, 272, [(2, 3), (3, 2)], [(2, 9), (7, 2), (19, 1), (43, 1)]),
  (12, 334, [(2, 2), (3, 1)], [(2, 3), (13, 1), (19, 1), (109, 1), (173, 1)]),
  (192, 156, [(2, 6), (3, 1)], [(2, 6), (3, 3), (7, 1), (29, 1), (31, 1)]),
  (150, 200, [(2, 1), (3, 1), (5, 2)], [(2, 3), (5, 6), (7, 1), (13, 1)]),
  (60, 292, [(2, 2), (3, 1), (5, 1)], [(2, 9), (7, 3), (11, 1), (13, 1)]),
  (150, 204, [(2, 1), (3, 1), (5, 2)], [(2, 3), (3, 3), (7, 2), (19, 1), (59, 1)])
]

private lemma wits6_ok : checkWitSpan 153 wits6 = true := by rfl

private lemma wits6_len : wits6.length = 25 := by rfl

private def wits7 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (4, 352, [(2, 2)], [(2, 6), (13, 1), (19, 1), (31, 1), (89, 1)]),
  (198, 160, [(2, 1), (3, 2), (11, 1)], [(2, 3), (7, 2), (13, 2), (179, 1)]),
  (180, 180, [(2, 2), (3, 2), (5, 1)], [(2, 7), (3, 6), (5, 3)]),
  (150, 212, [(2, 1), (3, 1), (5, 2)], [(2, 3), (7, 1), (19, 1), (67, 1), (181, 1)]),
  (312, 52, [(2, 3), (3, 1), (13, 1)], [(2, 6), (7, 1), (13, 3), (31, 1)]),
  (12, 354, [(2, 2), (3, 1)], [(2, 3), (3, 3), (7, 1), (13, 1), (37, 1), (61, 1)]),
  (192, 176, [(2, 6), (3, 1)], [(2, 12), (7, 1), (19, 1), (23, 1)]),
  (180, 190, [(2, 2), (3, 2), (5, 1)], [(2, 3), (5, 3), (7, 3), (37, 1)]),
  (240, 132, [(2, 4), (3, 1), (5, 1)], [(2, 6), (3, 3), (7, 1), (31, 1), (43, 1)]),
  (198, 176, [(2, 1), (3, 2), (11, 1)], [(2, 3), (11, 3), (17, 1), (73, 1)]),
  (72, 304, [(2, 3), (3, 2)], [(2, 9), (7, 1), (13, 2), (47, 1)]),
  (42, 336, [(2, 1), (3, 1), (7, 1)], [(2, 3), (3, 6), (7, 3), (19, 1)]),
  (18, 362, [(2, 1), (3, 2)], [(2, 4), (5, 1), (7, 4), (13, 1), (19, 1)]),
  (30, 352, [(2, 1), (3, 1), (5, 1)], [(2, 3), (13, 4), (191, 1)]),
  (192, 192, [(2, 6), (3, 1)], [(2, 19), (3, 3)]),
  (198, 188, [(2, 1), (3, 2), (11, 1)], [(2, 3), (7, 1), (31, 1), (43, 1), (193, 1)]),
  (60, 328, [(2, 2), (3, 1), (5, 1)], [(2, 6), (7, 1), (19, 1), (43, 1), (97, 1)]),
  (150, 240, [(2, 1), (3, 1), (5, 2)], [(2, 3), (3, 3), (5, 3), (7, 2), (13, 1)]),
  (150, 242, [(2, 1), (3, 1), (5, 2)], [(2, 5), (7, 2), (19, 2), (31, 1)]),
  (12, 382, [(2, 2), (3, 1)], [(2, 3), (7, 1), (31, 1), (163, 1), (197, 1)]),
  (108, 288, [(2, 2), (3, 3)], [(2, 6), (3, 6), (7, 2), (11, 1)]),
  (12, 386, [(2, 2), (3, 1)], [(2, 3), (7, 1), (13, 1), (199, 1), (397, 1)]),
  (240, 160, [(2, 4), (3, 1), (5, 1)], [(2, 12), (5, 4), (7, 1)]),
  (18, 384, [(2, 1), (3, 2)], [(2, 3), (3, 3), (7, 1), (13, 1), (43, 1), (67, 1)]),
  (72, 332, [(2, 3), (3, 2)], [(2, 6), (7, 1), (19, 1), (43, 1), (101, 1)])
]

private lemma wits7_ok : checkWitSpan 178 wits7 = true := by rfl

private lemma wits7_len : wits7.length = 25 := by rfl

private def wits8 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (348, 58, [(2, 2), (3, 1), (29, 1)], [(2, 3), (7, 1), (29, 3), (31, 1)]),
  (312, 96, [(2, 3), (3, 1), (13, 1)], [(2, 9), (3, 3), (7, 1), (17, 1), (19, 1)]),
  (192, 218, [(2, 6), (3, 1)], [(2, 3), (5, 1), (7, 3), (31, 1), (41, 1)]),
  (12, 400, [(2, 2), (3, 1)], [(2, 6), (7, 1), (19, 1), (73, 1), (103, 1)]),
  (198, 216, [(2, 1), (3, 2), (11, 1)], [(2, 3), (3, 6), (7, 1), (19, 1), (23, 1)]),
  (312, 104, [(2, 3), (3, 1), (13, 1)], [(2, 11), (7, 1), (13, 3)]),
  (198, 220, [(2, 1), (3, 2), (11, 1)], [(2, 3), (7, 1), (11, 3), (13, 1), (19, 1)]),
  (180, 240, [(2, 2), (3, 2), (5, 1)], [(2, 6), (3, 3), (5, 3), (7, 1), (13, 1)]),
  (60, 362, [(2, 2), (3, 1), (5, 1)], [(2, 3), (7, 1), (37, 1), (109, 1), (211, 1)]),
  (12, 412, [(2, 2), (3, 1)], [(2, 7), (13, 2), (53, 1), (61, 1)]),
  (60, 366, [(2, 2), (3, 1), (5, 1)], [(2, 3), (3, 3), (13, 2), (19, 1), (71, 1)]),
  (72, 356, [(2, 3), (3, 2)], [(2, 6), (7, 1), (13, 1), (73, 1), (107, 1)]),
  (60, 370, [(2, 2), (3, 1), (5, 1)], [(2, 3), (5, 3), (7, 1), (13, 2), (43, 1)]),
  (72, 360, [(2, 3), (3, 2)], [(2, 10), (3, 8), (7, 1)]),
  (108, 326, [(2, 2), (3, 3)], [(2, 3), (7, 1), (13, 1), (31, 1), (37, 1), (43, 1)]),
  (42, 394, [(2, 1), (3, 1), (7, 1)], [(2, 4), (13, 1), (37, 1), (73, 1), (109, 1)]),
  (150, 288, [(2, 1), (3, 1), (5, 2)], [(2, 3), (3, 3), (7, 1), (13, 1), (19, 1), (73, 1)]),
  (180, 260, [(2, 2), (3, 2), (5, 1)], [(2, 7), (5, 3), (7, 1), (11, 1), (19, 1)]),
  (72, 370, [(2, 3), (3, 2)], [(2, 3), (7, 2), (13, 1), (17, 1), (19, 1), (31, 1)]),
  (192, 252, [(2, 6), (3, 1)], [(2, 6), (3, 3), (19, 2), (37, 1)]),
  (30, 416, [(2, 1), (3, 1), (5, 1)], [(2, 3), (7, 1), (73, 1), (79, 1), (223, 1)]),
  (192, 256, [(2, 6), (3, 1)], [(2, 18), (7, 1), (13, 1)]),
  (150, 300, [(2, 1), (3, 1), (5, 2)], [(2, 3), (3, 5), (5, 6)]),
  (180, 272, [(2, 2), (3, 2), (5, 1)], [(2, 6), (37, 1), (97, 1), (113, 1)]),
  (150, 304, [(2, 1), (3, 1), (5, 2)], [(2, 3), (13, 1), (31, 1), (43, 1), (227, 1)])
]

private lemma wits8_ok : checkWitSpan 203 wits8 = true := by rfl

private lemma wits8_len : wits8.length = 25 := by rfl

private def wits9 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (228, 228, [(2, 2), (3, 1), (19, 1)], [(2, 7), (3, 3), (19, 3)]),
  (18, 440, [(2, 1), (3, 2)], [(2, 3), (7, 2), (13, 1), (73, 1), (229, 1)]),
  (30, 430, [(2, 1), (3, 1), (5, 1)], [(2, 4), (5, 3), (7, 1), (13, 1), (19, 1), (23, 1)]),
  (42, 420, [(2, 1), (3, 1), (7, 1)], [(2, 3), (3, 3), (7, 4), (11, 1), (13, 1)]),
  (348, 116, [(2, 2), (3, 1), (29, 1)], [(2, 8), (7, 1), (29, 3)]),
  (192, 274, [(2, 6), (3, 1)], [(2, 3), (7, 1), (13, 1), (163, 1), (233, 1)]),
  (180, 288, [(2, 2), (3, 2), (5, 1)], [(2, 6), (3, 6), (7, 2), (13, 1)]),
  (30, 440, [(2, 1), (3, 1), (5, 1)], [(2, 3), (5, 3), (7, 2), (37, 1), (47, 1)]),
  (6, 466, [(2, 1), (3, 1)], [(2, 5), (7, 1), (13, 1), (19, 1), (31, 1), (59, 1)]),
  (192, 282, [(2, 6), (3, 1)], [(2, 3), (3, 3), (7, 1), (13, 1), (19, 1), (79, 1)]),
  (180, 296, [(2, 2), (3, 2), (5, 1)], [(2, 6), (7, 1), (17, 1), (43, 1), (97, 1)]),
  (4, 474, [(2, 2)], [(2, 3), (7, 1), (73, 1), (109, 1), (239, 1)]),
  (240, 240, [(2, 4), (3, 1), (5, 1)], [(2, 13), (3, 3), (5, 3)]),
  (12, 470, [(2, 2), (3, 1)], [(2, 3), (7, 3), (157, 1), (241, 1)]),
  (198, 286, [(2, 1), (3, 2), (11, 1)], [(2, 4), (7, 1), (11, 4), (19, 1)]),
  (270, 216, [(2, 1), (3, 3), (5, 1)], [(2, 3), (3, 12), (7, 1)]),
  (240, 248, [(2, 4), (3, 1), (5, 1)], [(2, 9), (7, 2), (19, 1), (61, 1)]),
  (420, 70, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 3), (5, 3), (7, 4), (31, 1)]),
  (4, 488, [(2, 2)], [(2, 6), (3, 2), (7, 1), (19, 1), (37, 1), (41, 1)]),
  (228, 266, [(2, 2), (3, 1), (19, 1)], [(2, 3), (13, 1), (19, 3), (43, 1)]),
  (432, 64, [(2, 4), (3, 3)], [(2, 12), (7, 2), (13, 1), (31, 1)]),
  (6, 492, [(2, 1), (3, 1)], [(2, 3), (3, 3), (7, 1), (13, 1), (73, 1), (83, 1)]),
  (270, 230, [(2, 1), (3, 3), (5, 1)], [(2, 4), (5, 5), (7, 2), (13, 1)]),
  (192, 310, [(2, 6), (3, 1)], [(2, 3), (7, 1), (43, 1), (61, 1), (251, 1)]),
  (420, 84, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 7), (3, 5), (7, 4)])
]

private lemma wits9_ok : checkWitSpan 228 wits9 = true := by rfl

private lemma wits9_len : wits9.length = 25 := by rfl

private def wits10 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (462, 44, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 3), (11, 3), (13, 1), (23, 1), (31, 1)]),
  (42, 466, [(2, 1), (3, 1), (7, 1)], [(2, 4), (19, 1), (43, 1), (61, 1), (127, 1)]),
  (180, 330, [(2, 2), (3, 2), (5, 1)], [(2, 3), (3, 3), (5, 3), (7, 1), (13, 1), (17, 1)]),
  (192, 320, [(2, 6), (3, 1)], [(2, 21), (19, 1)]),
  (18, 496, [(2, 1), (3, 2)], [(2, 3), (7, 1), (61, 1), (139, 1), (257, 1)]),
  (72, 444, [(2, 3), (3, 2)], [(2, 6), (3, 3), (7, 1), (13, 2), (43, 1)]),
  (72, 446, [(2, 3), (3, 2)], [(2, 3), (7, 1), (19, 1), (31, 1), (37, 1), (73, 1)]),
  (312, 208, [(2, 3), (3, 1), (13, 1)], [(2, 9), (5, 1), (7, 1), (13, 3)]),
  (198, 324, [(2, 1), (3, 2), (11, 1)], [(2, 3), (3, 6), (13, 1), (19, 1), (29, 1)]),
  (180, 344, [(2, 2), (3, 2), (5, 1)], [(2, 6), (7, 1), (13, 1), (61, 1), (131, 1)]),
  (198, 328, [(2, 1), (3, 2), (11, 1)], [(2, 3), (7, 1), (37, 1), (79, 1), (263, 1)]),
  (198, 330, [(2, 1), (3, 2), (11, 1)], [(2, 6), (3, 3), (11, 3), (19, 1)]),
  (270, 260, [(2, 1), (3, 3), (5, 1)], [(2, 3), (5, 3), (19, 1), (37, 1), (53, 1)]),
  (228, 304, [(2, 2), (3, 1), (19, 1)], [(2, 6), (7, 1), (13, 1), (19, 3)]),
  (6, 528, [(2, 1), (3, 1)], [(2, 3), (3, 3), (13, 1), (19, 1), (31, 1), (89, 1)]),
  (240, 296, [(2, 4), (3, 1), (5, 1)], [(2, 9), (19, 1), (61, 1), (67, 1)]),
  (30, 508, [(2, 1), (3, 1), (5, 1)], [(2, 3), (13, 1), (43, 1), (109, 1), (269, 1)]),
  (180, 360, [(2, 2), (3, 2), (5, 1)], [(2, 6), (3, 8), (5, 3)]),
  (6, 536, [(2, 1), (3, 1)], [(2, 3), (7, 1), (73, 1), (139, 1), (271, 1)]),
  (192, 352, [(2, 6), (3, 1)], [(2, 15), (7, 1), (13, 1), (17, 1)]),
  (312, 234, [(2, 3), (3, 1), (13, 1)], [(2, 3), (3, 3), (7, 1), (13, 4)]),
  (4, 544, [(2, 2)], [(2, 6), (7, 1), (43, 1), (61, 1), (137, 1)]),
  (150, 400, [(2, 1), (3, 1), (5, 2)], [(2, 3), (5, 6), (7, 2), (11, 1)]),
  (192, 360, [(2, 6), (3, 1)], [(2, 9), (3, 3), (13, 2), (23, 1)]),
  (6, 548, [(2, 1), (3, 1)], [(2, 3), (7, 1), (103, 2), (277, 1)])
]

private lemma wits10_ok : checkWitSpan 253 wits10 = true := by rfl

private lemma wits10_len : wits10.length = 25 := by rfl

private def wits11 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (4, 552, [(2, 2)], [(2, 6), (7, 1), (37, 1), (73, 1), (139, 1)]),
  (72, 486, [(2, 3), (3, 2)], [(2, 3), (3, 6), (7, 2), (13, 1), (31, 1)]),
  (420, 140, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 8), (5, 3), (7, 4)]),
  (4, 558, [(2, 2)], [(2, 3), (7, 1), (61, 1), (181, 1), (281, 1)]),
  (108, 456, [(2, 2), (3, 3)], [(2, 6), (3, 3), (7, 1), (13, 2), (47, 1)]),
  (4, 562, [(2, 2)], [(2, 3), (13, 1), (37, 1), (163, 1), (283, 1)]),
  (72, 496, [(2, 3), (3, 2)], [(2, 9), (7, 1), (13, 1), (37, 1), (71, 1)]),
  (228, 342, [(2, 2), (3, 1), (19, 1)], [(2, 3), (3, 3), (5, 1), (7, 1), (19, 3)]),
  (462, 110, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 4), (11, 3), (13, 1), (19, 2)]),
  (42, 532, [(2, 1), (3, 1), (7, 1)], [(2, 3), (7, 3), (13, 1), (41, 1), (103, 1)]),
  (192, 384, [(2, 6), (3, 1)], [(2, 18), (3, 5)]),
  (348, 230, [(2, 2), (3, 1), (29, 1)], [(2, 3), (13, 2), (17, 2), (139, 1)]),
  (348, 232, [(2, 2), (3, 1), (29, 1)], [(2, 6), (5, 1), (7, 1), (29, 3)]),
  (30, 552, [(2, 1), (3, 1), (5, 1)], [(2, 3), (3, 3), (7, 1), (31, 1), (37, 1), (97, 1)]),
  (228, 356, [(2, 2), (3, 1), (19, 1)], [(2, 7), (7, 1), (13, 1), (67, 1), (73, 1)]),
  (72, 514, [(2, 3), (3, 2)], [(2, 3), (7, 1), (43, 1), (193, 1), (293, 1)]),
  (420, 168, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 6), (3, 3), (7, 4), (19, 1)]),
  (60, 530, [(2, 2), (3, 1), (5, 1)], [(2, 3), (5, 3), (7, 1), (19, 2), (59, 1)]),
  (108, 484, [(2, 2), (3, 3)], [(2, 8), (7, 2), (13, 1), (19, 1), (37, 1)]),
  (198, 396, [(2, 1), (3, 2), (11, 1)], [(2, 3), (3, 8), (11, 3)]),
  (108, 488, [(2, 2), (3, 3)], [(2, 6), (97, 1), (127, 1), (149, 1)]),
  (312, 286, [(2, 3), (3, 1), (13, 1)], [(2, 3), (7, 1), (13, 3), (19, 1), (23, 1)]),
  (30, 570, [(2, 1), (3, 1), (5, 1)], [(2, 5), (3, 3), (5, 4), (7, 3)]),
  (12, 590, [(2, 2), (3, 1)], [(2, 3), (7, 1), (19, 1), (43, 1), (67, 2)]),
  (4, 600, [(2, 2)], [(2, 6), (7, 1), (31, 1), (103, 1), (151, 1)])
]

private lemma wits11_ok : checkWitSpan 278 wits11 = true := by rfl

private lemma wits11_len : wits11.length = 25 := by rfl

private def wits12 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (108, 498, [(2, 2), (3, 3)], [(2, 3), (3, 3), (7, 1), (19, 1), (43, 1), (101, 1)]),
  (228, 380, [(2, 2), (3, 1), (19, 1)], [(2, 9), (19, 4)]),
  (72, 538, [(2, 3), (3, 2)], [(2, 3), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (61, 1)]),
  (60, 552, [(2, 2), (3, 1), (5, 1)], [(2, 6), (3, 5), (7, 2), (13, 1), (17, 1)]),
  (180, 434, [(2, 2), (3, 2), (5, 1)], [(2, 3), (13, 2), (211, 1), (307, 1)]),
  (462, 154, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 5), (7, 4), (11, 3)]),
  (4, 614, [(2, 2)], [(2, 3), (3, 2), (7, 4), (13, 1), (103, 1)]),
  (150, 470, [(2, 1), (3, 1), (5, 2)], [(2, 4), (5, 3), (7, 1), (13, 1), (19, 1), (31, 1)]),
  (180, 442, [(2, 2), (3, 2), (5, 1)], [(2, 3), (7, 1), (67, 1), (79, 1), (311, 1)]),
  (240, 384, [(2, 4), (3, 1), (5, 1)], [(2, 12), (3, 3), (7, 2), (13, 1)]),
  (432, 194, [(2, 4), (3, 3)], [(2, 3), (13, 1), (37, 1), (73, 1), (313, 1)]),
  (60, 568, [(2, 2), (3, 1), (5, 1)], [(2, 6), (19, 1), (31, 2), (157, 1)]),
  (420, 210, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 3), (3, 5), (5, 3), (7, 3)]),
  (12, 620, [(2, 2), (3, 1)], [(2, 7), (7, 2), (13, 1), (37, 1), (79, 1)]),
  (192, 442, [(2, 6), (3, 1)], [(2, 3), (7, 1), (19, 1), (277, 1), (317, 1)]),
  (312, 324, [(2, 3), (3, 1), (13, 1)], [(2, 6), (3, 3), (19, 1), (37, 1), (53, 1)]),
  (348, 290, [(2, 2), (3, 1), (29, 1)], [(2, 3), (11, 1), (29, 3), (31, 1)]),
  (240, 400, [(2, 4), (3, 1), (5, 1)], [(2, 15), (5, 3), (19, 1)]),
  (72, 570, [(2, 3), (3, 2)], [(2, 3), (3, 3), (7, 1), (31, 1), (37, 1), (107, 1)]),
  (42, 602, [(2, 1), (3, 1), (7, 1)], [(2, 4), (7, 4), (13, 1), (19, 1), (23, 1)]),
  (228, 418, [(2, 2), (3, 1), (19, 1)], [(2, 3), (7, 1), (13, 1), (17, 1), (19, 3)]),
  (432, 216, [(2, 4), (3, 3)], [(2, 9), (3, 11)]),
  (600, 50, [(2, 3), (3, 1), (5, 2)], [(2, 3), (5, 6), (7, 1), (13, 1), (19, 1)]),
  (18, 634, [(2, 1), (3, 2)], [(2, 4), (19, 1), (37, 1), (139, 1), (163, 1)]),
  (60, 594, [(2, 2), (3, 1), (5, 1)], [(2, 3), (3, 3), (7, 1), (19, 1), (67, 1), (109, 1)])
]

private lemma wits12_ok : checkWitSpan 303 wits12 = true := by rfl

private lemma wits12_len : wits12.length = 25 := by rfl

private def wits13 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (30, 626, [(2, 1), (3, 1), (5, 1)], [(2, 6), (7, 1), (19, 2), (37, 1), (41, 1)]),
  (42, 616, [(2, 1), (3, 1), (7, 1)], [(2, 3), (7, 5), (37, 1), (47, 1)]),
  (180, 480, [(2, 2), (3, 2), (5, 1)], [(2, 6), (3, 3), (5, 3), (7, 2), (11, 1)]),
  (72, 590, [(2, 3), (3, 2)], [(2, 3), (13, 1), (43, 1), (139, 1), (331, 1)]),
  (72, 592, [(2, 3), (3, 2)], [(2, 9), (67, 1), (73, 1), (83, 1)]),
  (180, 486, [(2, 2), (3, 2), (5, 1)], [(2, 3), (3, 6), (13, 1), (37, 1), (43, 1)]),
  (4, 664, [(2, 2)], [(2, 6), (7, 2), (13, 1), (43, 1), (167, 1)]),
  (30, 640, [(2, 1), (3, 1), (5, 1)], [(2, 3), (5, 3), (7, 1), (13, 1), (43, 1), (67, 1)]),
  (462, 210, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 7), (3, 3), (7, 4), (13, 1)]),
  (180, 494, [(2, 2), (3, 2), (5, 1)], [(2, 3), (7, 1), (37, 1), (181, 1), (337, 1)]),
  (192, 484, [(2, 6), (3, 1)], [(2, 6), (7, 1), (13, 2), (37, 1), (43, 1)]),
  (12, 666, [(2, 2), (3, 1)], [(2, 3), (3, 3), (7, 2), (13, 1), (19, 1), (113, 1)]),
  (240, 440, [(2, 4), (3, 1), (5, 1)], [(2, 9), (5, 3), (7, 1), (13, 1), (17, 1)]),
  (270, 412, [(2, 1), (3, 3), (5, 1)], [(2, 3), (7, 1), (11, 1), (13, 1), (19, 2), (31, 1)]),
  (228, 456, [(2, 2), (3, 1), (19, 1)], [(2, 6), (3, 5), (19, 3)]),
  (462, 224, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 3), (7, 5), (19, 1), (43, 1)]),
  (240, 448, [(2, 4), (3, 1), (5, 1)], [(2, 12), (19, 1), (31, 1), (43, 1)]),
  (240, 450, [(2, 4), (3, 1), (5, 1)], [(2, 3), (3, 3), (5, 3), (13, 2), (23, 1)]),
  (18, 674, [(2, 1), (3, 2)], [(2, 4), (13, 1), (67, 1), (127, 1), (173, 1)]),
  (30, 664, [(2, 1), (3, 1), (5, 1)], [(2, 3), (7, 1), (13, 1), (19, 1), (61, 1), (347, 1)]),
  (348, 348, [(2, 2), (3, 1), (29, 1)], [(2, 7), (3, 3), (29, 3)]),
  (108, 590, [(2, 2), (3, 3)], [(2, 3), (7, 1), (97, 1), (109, 1), (349, 1)]),
  (420, 280, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 6), (5, 4), (7, 4)]),
  (270, 432, [(2, 1), (3, 3), (5, 1)], [(2, 3), (3, 9), (7, 2), (13, 1)]),
  (192, 512, [(2, 6), (3, 1)], [(2, 18), (7, 2), (11, 1)])
]

private lemma wits13_ok : checkWitSpan 328 wits13 = true := by rfl

private lemma wits13_len : wits13.length = 25 := by rfl

private def wits14 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (180, 526, [(2, 2), (3, 2), (5, 1)], [(2, 3), (7, 1), (13, 1), (19, 1), (31, 1), (353, 1)]),
  (72, 636, [(2, 3), (3, 2)], [(2, 6), (3, 3), (7, 1), (19, 2), (59, 1)]),
  (420, 290, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 3), (5, 3), (19, 1), (71, 1), (73, 1)]),
  (312, 400, [(2, 3), (3, 1), (13, 1)], [(2, 9), (19, 1), (89, 1), (109, 1)]),
  (462, 252, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 3), (3, 3), (7, 4), (13, 1), (17, 1)]),
  (240, 476, [(2, 4), (3, 1), (5, 1)], [(2, 6), (13, 1), (19, 1), (43, 1), (179, 1)]),
  (570, 148, [(2, 1), (3, 1), (5, 1), (19, 1)], [(2, 3), (7, 2), (13, 1), (103, 1), (359, 1)]),
  (240, 480, [(2, 4), (3, 1), (5, 1)], [(2, 12), (3, 5), (5, 3)]),
  (30, 692, [(2, 1), (3, 1), (5, 1)], [(2, 3), (7, 1), (13, 2), (19, 2), (97, 1)]),
  (6, 718, [(2, 1), (3, 1)], [(2, 4), (7, 1), (19, 1), (31, 2), (181, 1)]),
  (198, 528, [(2, 1), (3, 2), (11, 1)], [(2, 3), (3, 3), (7, 2), (11, 4)]),
  (312, 416, [(2, 3), (3, 1), (13, 1)], [(2, 9), (7, 1), (13, 4)]),
  (60, 670, [(2, 2), (3, 1), (5, 1)], [(2, 3), (5, 3), (7, 1), (19, 1), (31, 1), (73, 1)]),
  (60, 672, [(2, 2), (3, 1), (5, 1)], [(2, 6), (3, 3), (43, 1), (61, 1), (67, 1)]),
  (180, 554, [(2, 2), (3, 2), (5, 1)], [(2, 3), (7, 1), (43, 1), (199, 1), (367, 1)]),
  (12, 724, [(2, 2), (3, 1)], [(2, 9), (13, 1), (23, 1), (37, 1), (67, 1)]),
  (6, 732, [(2, 1), (3, 1)], [(2, 3), (3, 5), (7, 1), (19, 1), (37, 1), (41, 1)]),
  (150, 590, [(2, 1), (3, 1), (5, 2)], [(2, 4), (5, 3), (7, 1), (13, 1), (31, 1), (37, 1)]),
  (660, 82, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 3), (7, 1), (37, 1), (43, 1), (53, 1), (61, 1)]),
  (180, 564, [(2, 2), (3, 2), (5, 1)], [(2, 7), (3, 3), (7, 1), (13, 1), (19, 1), (31, 1)]),
  (108, 638, [(2, 2), (3, 3)], [(2, 3), (7, 1), (13, 1), (31, 2), (373, 1)]),
  (198, 550, [(2, 1), (3, 2), (11, 1)], [(2, 4), (11, 3), (13, 1), (17, 1), (37, 1)]),
  (150, 600, [(2, 1), (3, 1), (5, 2)], [(2, 3), (3, 3), (5, 7), (13, 1)]),
  (228, 524, [(2, 2), (3, 1), (19, 1)], [(2, 8), (7, 1), (43, 2), (47, 1)]),
  (348, 406, [(2, 2), (3, 1), (29, 1)], [(2, 3), (13, 1), (29, 3), (43, 1)])
]

private lemma wits14_ok : checkWitSpan 353 wits14 = true := by rfl

private lemma wits14_len : wits14.length = 25 := by rfl

private def wits15 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (420, 336, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 6), (3, 6), (7, 4)]),
  (18, 740, [(2, 1), (3, 2)], [(2, 3), (7, 1), (61, 1), (313, 1), (379, 1)]),
  (570, 190, [(2, 1), (3, 1), (5, 1), (19, 1)], [(2, 5), (5, 3), (7, 1), (19, 3)]),
  (12, 750, [(2, 2), (3, 1)], [(2, 3), (3, 3), (7, 1), (13, 3), (127, 1)]),
  (30, 734, [(2, 1), (3, 1), (5, 1)], [(2, 4), (7, 2), (19, 1), (139, 1), (191, 1)]),
  (6, 760, [(2, 1), (3, 1)], [(2, 3), (7, 1), (97, 1), (211, 1), (383, 1)]),
  (192, 576, [(2, 6), (3, 1)], [(2, 20), (3, 3), (7, 1)]),
  (462, 308, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 3), (5, 1), (7, 4), (11, 3)]),
  (4, 768, [(2, 2)], [(2, 6), (7, 1), (13, 2), (31, 1), (193, 1)]),
  (42, 732, [(2, 1), (3, 1), (7, 1)], [(2, 3), (3, 5), (13, 1), (19, 2), (43, 1)]),
  (312, 464, [(2, 3), (3, 1), (13, 1)], [(2, 9), (43, 1), (61, 1), (97, 1)]),
  (72, 706, [(2, 3), (3, 2)], [(2, 3), (7, 1), (103, 1), (157, 1), (389, 1)]),
  (312, 468, [(2, 3), (3, 1), (13, 1)], [(2, 6), (3, 3), (5, 1), (7, 1), (13, 3)]),
  (12, 770, [(2, 2), (3, 1)], [(2, 3), (13, 1), (17, 1), (23, 1), (103, 1), (109, 1)]),
  (240, 544, [(2, 4), (3, 1), (5, 1)], [(2, 12), (7, 2), (13, 1), (67, 1)]),
  (192, 594, [(2, 6), (3, 1)], [(2, 3), (3, 3), (13, 1), (19, 1), (31, 1), (131, 1)]),
  (108, 680, [(2, 2), (3, 3)], [(2, 6), (7, 3), (73, 1), (197, 1)]),
  (432, 358, [(2, 4), (3, 3)], [(2, 3), (5, 1), (7, 2), (19, 1), (43, 1), (79, 1)]),
  (198, 594, [(2, 1), (3, 2), (11, 1)], [(2, 5), (3, 6), (7, 1), (11, 3)]),
  (4, 790, [(2, 2)], [(2, 3), (7, 1), (67, 1), (331, 1), (397, 1)]),
  (30, 766, [(2, 1), (3, 1), (5, 1)], [(2, 4), (7, 2), (43, 1), (67, 1), (199, 1)]),
  (228, 570, [(2, 2), (3, 1), (19, 1)], [(2, 3), (3, 3), (7, 1), (19, 4)]),
  (600, 200, [(2, 3), (3, 1), (5, 2)], [(2, 11), (5, 6), (7, 1)]),
  (108, 694, [(2, 2), (3, 3)], [(2, 3), (7, 1), (67, 1), (223, 1), (401, 1)]),
  (348, 456, [(2, 2), (3, 1), (29, 1)], [(2, 6), (3, 3), (7, 1), (13, 2), (67, 1)])
]

private lemma wits15_ok : checkWitSpan 378 wits15 = true := by rfl

private lemma wits15_len : wits15.length = 25 := by rfl

private def wits16 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (4, 802, [(2, 2)], [(2, 3), (13, 1), (31, 1), (43, 1), (61, 2)]),
  (18, 790, [(2, 1), (3, 2)], [(2, 5), (7, 1), (19, 1), (31, 1), (37, 1), (101, 1)]),
  (270, 540, [(2, 1), (3, 3), (5, 1)], [(2, 3), (3, 11), (5, 3)]),
  (348, 464, [(2, 2), (3, 1), (29, 1)], [(2, 6), (7, 1), (13, 1), (29, 3)]),
  (462, 352, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 3), (11, 3), (19, 2), (37, 1)]),
  (192, 624, [(2, 6), (3, 1)], [(2, 12), (3, 3), (7, 1), (17, 1), (19, 1)]),
  (150, 668, [(2, 1), (3, 1), (5, 2)], [(2, 3), (13, 1), (19, 1), (373, 1), (409, 1)]),
  (240, 580, [(2, 4), (3, 1), (5, 1)], [(2, 6), (5, 3), (7, 2), (13, 1), (41, 1)]),
  (6, 816, [(2, 1), (3, 1)], [(2, 3), (3, 3), (7, 1), (43, 1), (61, 1), (137, 1)]),
  (192, 632, [(2, 6), (3, 1)], [(2, 9), (7, 1), (19, 1), (37, 1), (103, 1)]),
  (420, 406, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 3), (7, 3), (13, 1), (59, 1), (67, 1)]),
  (228, 600, [(2, 2), (3, 1), (19, 1)], [(2, 6), (3, 5), (7, 2), (13, 1), (23, 1)]),
  (180, 650, [(2, 2), (3, 2), (5, 1)], [(2, 3), (5, 3), (31, 1), (83, 1), (109, 1)]),
  (312, 520, [(2, 3), (3, 1), (13, 1)], [(2, 12), (13, 3), (19, 1)]),
  (4, 830, [(2, 2)], [(2, 3), (3, 2), (19, 1), (31, 1), (97, 1), (139, 1)]),
  (228, 608, [(2, 2), (3, 1), (19, 1)], [(2, 6), (7, 2), (11, 1), (19, 3)]),
  (150, 688, [(2, 1), (3, 1), (5, 2)], [(2, 3), (7, 1), (37, 1), (379, 1), (419, 1)]),
  (42, 798, [(2, 1), (3, 1), (7, 1)], [(2, 5), (3, 3), (5, 1), (7, 6)]),
  (4, 838, [(2, 2)], [(2, 3), (7, 1), (109, 1), (229, 1), (421, 1)]),
  (72, 772, [(2, 3), (3, 2)], [(2, 6), (13, 1), (43, 1), (61, 1), (211, 1)]),
  (348, 498, [(2, 2), (3, 1), (29, 1)], [(2, 3), (3, 5), (7, 2), (37, 1), (47, 1)]),
  (192, 656, [(2, 6), (3, 1)], [(2, 12), (31, 1), (43, 1), (53, 1)]),
  (270, 580, [(2, 1), (3, 3), (5, 1)], [(2, 3), (5, 4), (7, 1), (17, 1), (19, 2)]),
  (4, 848, [(2, 2)], [(2, 6), (3, 2), (13, 1), (31, 1), (37, 1), (71, 1)]),
  (420, 434, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 3), (7, 5), (19, 1), (61, 1)])
]

private lemma wits16_ok : checkWitSpan 403 wits16 = true := by rfl

private lemma wits16_len : wits16.length = 25 := by rfl

private def wits17 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (180, 676, [(2, 2), (3, 2), (5, 1)], [(2, 7), (7, 3), (67, 1), (107, 1)]),
  (312, 546, [(2, 3), (3, 1), (13, 1)], [(2, 3), (3, 3), (11, 1), (13, 3), (37, 1)]),
  (180, 680, [(2, 2), (3, 2), (5, 1)], [(2, 6), (5, 3), (7, 2), (19, 1), (43, 1)]),
  (570, 292, [(2, 1), (3, 1), (5, 1), (19, 1)], [(2, 3), (13, 1), (43, 1), (109, 1), (431, 1)]),
  (432, 432, [(2, 4), (3, 3)], [(2, 13), (3, 9)]),
  (72, 794, [(2, 3), (3, 2)], [(2, 3), (7, 1), (73, 1), (283, 1), (433, 1)]),
  (60, 808, [(2, 2), (3, 1), (5, 1)], [(2, 6), (7, 1), (13, 1), (31, 1), (37, 1), (79, 1)]),
  (312, 558, [(2, 3), (3, 1), (13, 1)], [(2, 3), (3, 3), (5, 1), (7, 3), (19, 1), (29, 1)]),
  (270, 602, [(2, 1), (3, 3), (5, 1)], [(2, 5), (19, 1), (37, 1), (97, 1), (109, 1)]),
  (570, 304, [(2, 1), (3, 1), (5, 1), (19, 1)], [(2, 3), (13, 2), (19, 3), (23, 1)]),
  (72, 804, [(2, 3), (3, 2)], [(2, 6), (3, 3), (7, 1), (19, 1), (31, 1), (73, 1)]),
  (30, 848, [(2, 1), (3, 1), (5, 1)], [(2, 3), (13, 1), (19, 2), (37, 1), (439, 1)]),
  (240, 640, [(2, 4), (3, 1), (5, 1)], [(2, 12), (5, 3), (7, 2), (11, 1)]),
  (198, 684, [(2, 1), (3, 2), (11, 1)], [(2, 3), (3, 6), (7, 2), (31, 1), (37, 1)]),
  (312, 572, [(2, 3), (3, 1), (13, 1)], [(2, 6), (7, 1), (13, 4), (17, 1)]),
  (12, 874, [(2, 2), (3, 1)], [(2, 3), (13, 1), (43, 1), (337, 1), (443, 1)]),
  (180, 708, [(2, 2), (3, 2), (5, 1)], [(2, 7), (3, 3), (7, 1), (13, 1), (31, 1), (37, 1)]),
  (180, 710, [(2, 2), (3, 2), (5, 1)], [(2, 3), (5, 3), (61, 1), (67, 1), (89, 1)]),
  (4, 888, [(2, 2)], [(2, 6), (7, 1), (43, 1), (163, 1), (223, 1)]),
  (60, 834, [(2, 2), (3, 1), (5, 1)], [(2, 3), (3, 3), (13, 1), (19, 1), (73, 1), (149, 1)]),
  (180, 716, [(2, 2), (3, 2), (5, 1)], [(2, 11), (7, 1), (19, 1), (37, 2)]),
  (270, 628, [(2, 1), (3, 3), (5, 1)], [(2, 3), (7, 4), (31, 1), (449, 1)]),
  (600, 300, [(2, 3), (3, 1), (5, 2)], [(2, 6), (3, 5), (5, 6)]),
  (198, 704, [(2, 1), (3, 2), (11, 1)], [(2, 3), (11, 3), (19, 1), (41, 1), (43, 1)]),
  (6, 898, [(2, 1), (3, 1)], [(2, 5), (7, 2), (61, 1), (67, 1), (113, 1)])
]

private lemma wits17_ok : checkWitSpan 428 wits17 = true := by rfl

private lemma wits17_len : wits17.length = 25 := by rfl

private def wits18 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (6, 900, [(2, 1), (3, 1)], [(2, 3), (3, 3), (7, 1), (31, 1), (103, 1), (151, 1)]),
  (108, 800, [(2, 2), (3, 3)], [(2, 6), (7, 3), (103, 1), (227, 1)]),
  (420, 490, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 3), (5, 3), (7, 3), (13, 1), (43, 1)]),
  (228, 684, [(2, 2), (3, 1), (19, 1)], [(2, 8), (3, 3), (7, 1), (19, 3)]),
  (150, 764, [(2, 1), (3, 1), (5, 2)], [(2, 3), (7, 1), (97, 1), (181, 1), (457, 1)]),
  (30, 886, [(2, 1), (3, 1), (5, 1)], [(2, 4), (19, 1), (97, 1), (103, 1), (229, 1)]),
  (828, 90, [(2, 2), (3, 2), (23, 1)], [(2, 3), (3, 8), (7, 2), (13, 1), (17, 1)]),
  (60, 860, [(2, 2), (3, 1), (5, 1)], [(2, 7), (5, 3), (7, 1), (13, 1), (19, 1), (23, 1)]),
  (192, 730, [(2, 6), (3, 1)], [(2, 3), (7, 1), (67, 1), (229, 1), (461, 1)]),
  (462, 462, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 4), (3, 3), (7, 3), (11, 3)]),
  (4, 922, [(2, 2)], [(2, 3), (7, 1), (19, 1), (37, 1), (43, 1), (463, 1)]),
  (348, 580, [(2, 2), (3, 1), (29, 1)], [(2, 9), (19, 1), (29, 3)]),
  (420, 510, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 3), (3, 3), (5, 3), (13, 1), (19, 1), (31, 1)]),
  (72, 860, [(2, 3), (3, 2)], [(2, 6), (7, 2), (13, 1), (67, 1), (233, 1)]),
  (192, 742, [(2, 6), (3, 1)], [(2, 3), (13, 1), (43, 1), (199, 1), (467, 1)]),
  (312, 624, [(2, 3), (3, 1), (13, 1)], [(2, 9), (3, 5), (13, 3)]),
  (42, 896, [(2, 1), (3, 1), (7, 1)], [(2, 3), (7, 4), (13, 1), (43, 1), (67, 1)]),
  (60, 880, [(2, 2), (3, 1), (5, 1)], [(2, 6), (5, 3), (7, 2), (37, 1), (47, 1)]),
  (108, 834, [(2, 2), (3, 3)], [(2, 3), (3, 3), (7, 1), (31, 1), (79, 1), (157, 1)]),
  (12, 932, [(2, 2), (3, 1)], [(2, 8), (7, 1), (13, 1), (19, 1), (31, 1), (59, 1)]),
  (198, 748, [(2, 1), (3, 2), (11, 1)], [(2, 3), (7, 2), (11, 3), (19, 1), (43, 1)]),
  (18, 930, [(2, 1), (3, 2)], [(2, 4), (3, 3), (7, 2), (13, 1), (37, 1), (79, 1)]),
  (570, 380, [(2, 1), (3, 1), (5, 1), (19, 1)], [(2, 3), (5, 4), (7, 1), (19, 3)]),
  (72, 880, [(2, 3), (3, 2)], [(2, 9), (7, 1), (17, 1), (19, 2), (31, 1)]),
  (30, 924, [(2, 1), (3, 1), (5, 1)], [(2, 3), (3, 5), (13, 1), (19, 1), (31, 1), (53, 1)])
]

private lemma wits18_ok : checkWitSpan 453 wits18 = true := by rfl

private lemma wits18_len : wits18.length = 25 := by rfl

private def wits19 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (420, 536, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 6), (13, 1), (31, 1), (37, 1), (239, 1)]),
  (72, 886, [(2, 3), (3, 2)], [(2, 3), (13, 1), (61, 1), (229, 1), (479, 1)]),
  (240, 720, [(2, 4), (3, 1), (5, 1)], [(2, 14), (3, 3), (5, 3), (7, 1)]),
  (312, 650, [(2, 3), (3, 1), (13, 1)], [(2, 3), (7, 1), (13, 3), (37, 1), (67, 1)]),
  (312, 652, [(2, 3), (3, 1), (13, 1)], [(2, 6), (127, 1), (157, 1), (241, 1)]),
  (462, 504, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 3), (3, 3), (7, 4), (19, 1), (23, 1)]),
  (660, 308, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 7), (11, 4), (13, 2)]),
  (150, 820, [(2, 1), (3, 1), (5, 2)], [(2, 3), (5, 3), (7, 1), (19, 1), (43, 1), (97, 1)]),
  (432, 540, [(2, 4), (3, 3)], [(2, 6), (3, 12), (7, 1)]),
  (6, 968, [(2, 1), (3, 1)], [(2, 3), (7, 1), (79, 1), (421, 1), (487, 1)]),
  (192, 784, [(2, 6), (3, 1)], [(2, 12), (19, 1), (61, 1), (103, 1)]),
  (198, 780, [(2, 1), (3, 2), (11, 1)], [(2, 3), (3, 3), (7, 1), (19, 1), (103, 1), (163, 1)]),
  (420, 560, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 6), (5, 3), (7, 4), (13, 1)]),
  (30, 952, [(2, 1), (3, 1), (5, 1)], [(2, 3), (13, 1), (61, 1), (277, 1), (491, 1)]),
  (312, 672, [(2, 3), (3, 1), (13, 1)], [(2, 9), (3, 3), (19, 1), (31, 1), (41, 1)]),
  (348, 638, [(2, 2), (3, 1), (29, 1)], [(2, 3), (7, 1), (13, 1), (17, 1), (29, 3)]),
  (858, 130, [(2, 1), (3, 1), (11, 1), (13, 1)], [(2, 4), (13, 4), (19, 1), (73, 1)]),
  (270, 720, [(2, 1), (3, 3), (5, 1)], [(2, 3), (3, 6), (5, 3), (7, 2), (11, 1)]),
  (240, 752, [(2, 4), (3, 1), (5, 1)], [(2, 13), (7, 1), (13, 1), (19, 1), (31, 1)]),
  (42, 952, [(2, 1), (3, 1), (7, 1)], [(2, 3), (7, 3), (43, 1), (71, 1), (103, 1)]),
  (12, 984, [(2, 2), (3, 1)], [(2, 6), (3, 3), (7, 1), (13, 1), (73, 1), (83, 1)]),
  (522, 476, [(2, 1), (3, 2), (29, 1)], [(2, 3), (13, 1), (61, 1), (79, 1), (499, 1)]),
  (600, 400, [(2, 3), (3, 1), (5, 2)], [(2, 9), (5, 7), (7, 1)]),
  (6, 996, [(2, 1), (3, 1)], [(2, 3), (3, 3), (7, 2), (13, 1), (43, 1), (167, 1)]),
  (18, 986, [(2, 1), (3, 2)], [(2, 4), (7, 1), (13, 1), (43, 1), (61, 1), (251, 1)])
]

private lemma wits19_ok : checkWitSpan 478 wits19 = true := by rfl

private lemma wits19_len : wits19.length = 25 := by rfl

private def wits20 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (108, 898, [(2, 2), (3, 3)], [(2, 3), (7, 2), (13, 1), (283, 1), (503, 1)]),
  (462, 546, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 6), (3, 5), (7, 5)]),
  (180, 830, [(2, 2), (3, 2), (5, 1)], [(2, 3), (5, 3), (7, 1), (19, 1), (43, 1), (101, 1)]),
  (660, 352, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 6), (11, 3), (13, 2), (23, 1)]),
  (312, 702, [(2, 3), (3, 1), (13, 1)], [(2, 3), (3, 3), (13, 4), (61, 1)]),
  (72, 944, [(2, 3), (3, 2)], [(2, 9), (7, 1), (43, 2), (127, 1)]),
  (4, 1014, [(2, 2)], [(2, 3), (7, 1), (79, 1), (463, 1), (509, 1)]),
  (660, 360, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 6), (3, 3), (5, 3), (7, 1), (13, 1), (17, 1)]),
  (462, 560, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 3), (7, 3), (37, 2), (73, 1)]),
  (600, 424, [(2, 3), (3, 1), (5, 2)], [(2, 16), (7, 3), (13, 1)]),
  (228, 798, [(2, 2), (3, 1), (19, 1)], [(2, 3), (3, 6), (13, 1), (19, 3)]),
  (240, 788, [(2, 4), (3, 1), (5, 1)], [(2, 6), (13, 2), (181, 1), (257, 1)]),
  (30, 1000, [(2, 1), (3, 1), (5, 1)], [(2, 3), (5, 3), (7, 1), (19, 1), (73, 1), (103, 1)]),
  (228, 804, [(2, 2), (3, 1), (19, 1)], [(2, 7), (3, 3), (7, 2), (43, 1), (73, 1)]),
  (198, 836, [(2, 1), (3, 2), (11, 1)], [(2, 3), (7, 1), (11, 3), (13, 2), (47, 1)]),
  (600, 436, [(2, 3), (3, 1), (5, 2)], [(2, 6), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1)]),
  (60, 978, [(2, 2), (3, 1), (5, 1)], [(2, 3), (3, 3), (7, 3), (73, 1), (173, 1)]),
  (312, 728, [(2, 3), (3, 1), (13, 1)], [(2, 10), (5, 1), (13, 3), (37, 1)]),
  (12, 1030, [(2, 2), (3, 1)], [(2, 3), (7, 1), (13, 1), (43, 1), (67, 1), (521, 1)]),
  (240, 804, [(2, 4), (3, 1), (5, 1)], [(2, 6), (3, 5), (7, 1), (13, 2), (29, 1)]),
  (192, 854, [(2, 6), (3, 1)], [(2, 3), (13, 1), (37, 1), (313, 1), (523, 1)]),
  (180, 868, [(2, 2), (3, 2), (5, 1)], [(2, 7), (19, 2), (109, 1), (131, 1)]),
  (420, 630, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 3), (3, 3), (5, 4), (7, 4)]),
  (858, 194, [(2, 1), (3, 1), (11, 1), (13, 1)], [(2, 4), (7, 1), (109, 1), (199, 1), (263, 1)]),
  (1020, 34, [(2, 2), (3, 1), (5, 1), (17, 1)], [(2, 3), (13, 1), (17, 3), (31, 1), (67, 1)])
]

private lemma wits20_ok : checkWitSpan 503 wits20 = true := by rfl

private lemma wits20_len : wits20.length = 25 := by rfl

private def wits21 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (180, 876, [(2, 2), (3, 2), (5, 1)], [(2, 9), (3, 3), (7, 3), (11, 1), (13, 1)]),
  (30, 1028, [(2, 1), (3, 1), (5, 1)], [(2, 3), (7, 2), (13, 2), (23, 2), (31, 1)]),
  (240, 820, [(2, 4), (3, 1), (5, 1)], [(2, 6), (5, 3), (31, 1), (43, 1), (53, 1)]),
  (30, 1032, [(2, 1), (3, 1), (5, 1)], [(2, 3), (3, 5), (7, 1), (37, 2), (59, 1)]),
  (462, 602, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 5), (7, 5), (19, 1), (31, 1)]),
  (312, 754, [(2, 3), (3, 1), (13, 1)], [(2, 3), (7, 2), (13, 4), (41, 1)]),
  (12, 1056, [(2, 2), (3, 1)], [(2, 6), (3, 3), (13, 1), (19, 1), (31, 1), (89, 1)]),
  (180, 890, [(2, 2), (3, 2), (5, 1)], [(2, 3), (5, 3), (7, 1), (13, 1), (73, 1), (107, 1)]),
  (348, 724, [(2, 2), (3, 1), (29, 1)], [(2, 8), (13, 1), (31, 1), (61, 1), (67, 1)]),
  (462, 612, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 3), (3, 3), (61, 1), (139, 1), (179, 1)]),
  (12, 1064, [(2, 2), (3, 1)], [(2, 6), (31, 1), (37, 1), (61, 1), (269, 1)]),
  (462, 616, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 3), (7, 4), (11, 3), (13, 1)]),
  (180, 900, [(2, 2), (3, 2), (5, 1)], [(2, 7), (3, 8), (5, 3), (7, 1)]),
  (18, 1064, [(2, 1), (3, 2)], [(2, 3), (13, 1), (79, 1), (271, 1), (541, 1)]),
  (4, 1080, [(2, 2)], [(2, 6), (13, 1), (37, 1), (151, 1), (271, 1)]),
  (72, 1014, [(2, 3), (3, 2)], [(2, 3), (3, 3), (7, 1), (37, 1), (103, 1), (181, 1)]),
  (522, 566, [(2, 1), (3, 2), (29, 1)], [(2, 8), (7, 1), (13, 1), (17, 1), (19, 1), (43, 1)]),
  (192, 898, [(2, 6), (3, 1)], [(2, 3), (5, 1), (7, 1), (13, 1), (19, 1), (97, 1), (109, 1)]),
  (420, 672, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 6), (3, 3), (7, 5), (13, 1)]),
  (42, 1052, [(2, 1), (3, 1), (7, 1)], [(2, 3), (13, 1), (97, 1), (211, 1), (547, 1)]),
  (180, 916, [(2, 2), (3, 2), (5, 1)], [(2, 7), (13, 1), (43, 1), (79, 1), (137, 1)]),
  (348, 750, [(2, 2), (3, 1), (29, 1)], [(2, 3), (3, 5), (7, 1), (13, 1), (43, 1), (61, 1)]),
  (660, 440, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 6), (5, 4), (7, 1), (11, 3)]),
  (522, 580, [(2, 1), (3, 2), (29, 1)], [(2, 3), (7, 1), (13, 1), (19, 1), (29, 3)]),
  (72, 1032, [(2, 3), (3, 2)], [(2, 10), (3, 3), (7, 1), (13, 1), (19, 1), (23, 1)])
]

private lemma wits21_ok : checkWitSpan 528 wits21 = true := by rfl

private lemma wits21_len : wits21.length = 25 := by rfl

private def wits22 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (1050, 56, [(2, 1), (3, 1), (5, 2), (7, 1)], [(2, 3), (7, 5), (79, 1), (109, 1)]),
  (12, 1096, [(2, 2), (3, 1)], [(2, 6), (7, 1), (103, 2), (277, 1)]),
  (420, 690, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 3), (3, 3), (5, 3), (13, 1), (31, 1), (37, 1)]),
  (432, 680, [(2, 4), (3, 3)], [(2, 9), (7, 1), (13, 1), (61, 1), (139, 1)]),
  (30, 1084, [(2, 1), (3, 1), (5, 1)], [(2, 3), (7, 1), (97, 1), (421, 1), (557, 1)]),
  (270, 846, [(2, 1), (3, 3), (5, 1)], [(2, 4), (3, 6), (7, 1), (13, 1), (19, 1), (31, 1)]),
  (1032, 86, [(2, 3), (3, 1), (43, 1)], [(2, 3), (7, 1), (13, 1), (19, 1), (43, 3)]),
  (420, 700, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 9), (5, 3), (7, 3), (19, 1)]),
  (1020, 102, [(2, 2), (3, 1), (5, 1), (17, 1)], [(2, 3), (3, 3), (7, 1), (11, 1), (13, 1), (17, 3)]),
  (180, 944, [(2, 2), (3, 2), (5, 1)], [(2, 6), (19, 1), (37, 1), (67, 1), (281, 1)]),
  (828, 298, [(2, 2), (3, 2), (23, 1)], [(2, 3), (13, 1), (73, 1), (139, 1), (563, 1)]),
  (72, 1056, [(2, 3), (3, 2)], [(2, 9), (3, 3), (7, 2), (37, 1), (47, 1)]),
  (228, 902, [(2, 2), (3, 1), (19, 1)], [(2, 3), (5, 1), (7, 3), (13, 1), (37, 1), (113, 1)]),
  (108, 1024, [(2, 2), (3, 3)], [(2, 6), (7, 1), (61, 1), (139, 1), (283, 1)]),
  (882, 252, [(2, 1), (3, 2), (7, 2)], [(2, 3), (3, 9), (7, 3), (13, 1)]),
  (312, 824, [(2, 3), (3, 1), (13, 1)], [(2, 10), (7, 1), (19, 1), (61, 1), (71, 1)]),
  (30, 1108, [(2, 1), (3, 1), (5, 1)], [(2, 3), (13, 1), (127, 1), (181, 1), (569, 1)]),
  (228, 912, [(2, 2), (3, 1), (19, 1)], [(2, 6), (3, 3), (5, 1), (13, 1), (19, 3)]),
  (6, 1136, [(2, 1), (3, 1)], [(2, 3), (7, 1), (19, 2), (127, 1), (571, 1)]),
  (312, 832, [(2, 3), (3, 1), (13, 1)], [(2, 9), (7, 2), (11, 1), (13, 3)]),
  (240, 906, [(2, 4), (3, 1), (5, 1)], [(2, 3), (3, 3), (7, 1), (43, 1), (61, 1), (191, 1)]),
  (420, 728, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 6), (7, 4), (41, 1), (73, 1)]),
  (600, 550, [(2, 3), (3, 1), (5, 2)], [(2, 3), (5, 6), (7, 1), (19, 1), (23, 1)]),
  (192, 960, [(2, 6), (3, 1)], [(2, 19), (3, 5), (7, 1)]),
  (60, 1094, [(2, 2), (3, 1), (5, 1)], [(2, 3), (13, 1), (139, 1), (157, 1), (577, 1)])
]

private lemma wits22_ok : checkWitSpan 553 wits22 = true := by rfl

private lemma wits22_len : wits22.length = 25 := by rfl

private def wits23 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (1020, 136, [(2, 2), (3, 1), (5, 1), (17, 1)], [(2, 6), (17, 4), (199, 1)]),
  (4, 1154, [(2, 2)], [(2, 3), (3, 2), (7, 2), (37, 1), (61, 1), (193, 1)]),
  (348, 812, [(2, 2), (3, 1), (29, 1)], [(2, 7), (5, 1), (29, 3), (37, 1)]),
  (1092, 70, [(2, 2), (3, 1), (7, 1), (13, 1)], [(2, 3), (7, 4), (19, 1), (43, 1), (83, 1)]),
  (60, 1104, [(2, 2), (3, 1), (5, 1)], [(2, 6), (3, 3), (7, 1), (31, 1), (37, 1), (97, 1)]),
  (462, 704, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 3), (11, 3), (13, 1), (53, 1), (61, 1)]),
  (1020, 148, [(2, 2), (3, 1), (5, 1), (17, 1)], [(2, 8), (7, 1), (73, 1), (79, 1), (103, 1)]),
  (660, 510, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 3), (3, 5), (5, 3), (7, 1), (13, 1), (19, 1)]),
  (4, 1168, [(2, 2)], [(2, 6), (7, 1), (61, 1), (199, 1), (293, 1)]),
  (150, 1024, [(2, 1), (3, 1), (5, 2)], [(2, 3), (7, 2), (31, 1), (151, 1), (587, 1)]),
  (882, 294, [(2, 1), (3, 2), (7, 2)], [(2, 5), (3, 3), (7, 7)]),
  (228, 950, [(2, 2), (3, 1), (19, 1)], [(2, 3), (7, 1), (19, 3), (31, 1), (73, 1)]),
  (108, 1072, [(2, 2), (3, 3)], [(2, 6), (5, 1), (7, 2), (31, 1), (43, 1), (59, 1)]),
  (30, 1152, [(2, 1), (3, 1), (5, 1)], [(2, 3), (3, 3), (19, 1), (31, 1), (61, 1), (197, 1)]),
  (240, 944, [(2, 4), (3, 1), (5, 1)], [(2, 13), (7, 1), (13, 1), (31, 1), (37, 1)]),
  (60, 1126, [(2, 2), (3, 1), (5, 1)], [(2, 3), (7, 1), (19, 1), (31, 1), (73, 1), (593, 1)]),
  (198, 990, [(2, 1), (3, 2), (11, 1)], [(2, 4), (3, 8), (7, 1), (11, 3)]),
  (420, 770, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 3), (5, 3), (7, 4), (13, 1), (17, 1)]),
  (72, 1120, [(2, 3), (3, 2)], [(2, 9), (13, 2), (109, 1), (149, 1)]),
  (192, 1002, [(2, 6), (3, 1)], [(2, 3), (3, 3), (7, 2), (13, 1), (37, 1), (199, 1)]),
  (1092, 104, [(2, 2), (3, 1), (7, 1), (13, 1)], [(2, 6), (13, 4), (23, 1), (31, 1)]),
  (12, 1186, [(2, 2), (3, 1)], [(2, 3), (13, 1), (61, 1), (439, 1), (599, 1)]),
  (600, 600, [(2, 3), (3, 1), (5, 2)], [(2, 10), (3, 3), (5, 6)]),
  (72, 1130, [(2, 3), (3, 2)], [(2, 3), (7, 1), (19, 1), (37, 1), (61, 1), (601, 1)]),
  (420, 784, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 6), (7, 3), (19, 1), (31, 1), (43, 1)])
]

private lemma wits23_ok : checkWitSpan 578 wits23 = true := by rfl

private lemma wits23_len : wits23.length = 25 := by rfl

private def wits24 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (312, 894, [(2, 3), (3, 1), (13, 1)], [(2, 3), (3, 5), (7, 1), (19, 1), (43, 1), (67, 1)]),
  (150, 1058, [(2, 1), (3, 1), (5, 2)], [(2, 5), (7, 1), (13, 1), (37, 1), (73, 1), (151, 1)]),
  (240, 970, [(2, 4), (3, 1), (5, 1)], [(2, 3), (5, 3), (11, 2), (13, 1), (19, 1), (31, 1)]),
  (570, 642, [(2, 1), (3, 1), (5, 1), (19, 1)], [(2, 4), (3, 3), (13, 2), (61, 1), (101, 1)]),
  (4, 1210, [(2, 2)], [(2, 3), (7, 1), (13, 1), (19, 1), (211, 1), (607, 1)]),
  (198, 1018, [(2, 1), (3, 2), (11, 1)], [(2, 8), (7, 5), (13, 1), (19, 1)]),
  (348, 870, [(2, 2), (3, 1), (29, 1)], [(2, 3), (3, 3), (7, 1), (19, 1), (29, 3)]),
  (600, 620, [(2, 3), (3, 1), (5, 2)], [(2, 6), (5, 3), (7, 2), (19, 1), (61, 1)]),
  (312, 910, [(2, 3), (3, 1), (13, 1)], [(2, 3), (13, 4), (47, 1), (73, 1)]),
  (432, 792, [(2, 4), (3, 3)], [(2, 9), (3, 6), (7, 1), (13, 1), (17, 1)]),
  (6, 1220, [(2, 1), (3, 1)], [(2, 3), (7, 1), (13, 2), (313, 1), (613, 1)]),
  (4, 1224, [(2, 2)], [(2, 6), (7, 1), (67, 1), (199, 1), (307, 1)]),
  (270, 960, [(2, 1), (3, 3), (5, 1)], [(2, 3), (3, 3), (5, 3), (19, 1), (41, 1), (43, 1)]),
  (462, 770, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 6), (7, 3), (11, 3), (19, 1)]),
  (348, 886, [(2, 2), (3, 1), (29, 1)], [(2, 3), (7, 1), (37, 1), (577, 1), (617, 1)]),
  (60, 1176, [(2, 2), (3, 1), (5, 1)], [(2, 6), (3, 3), (13, 1), (19, 1), (37, 1), (103, 1)]),
  (18, 1220, [(2, 1), (3, 2)], [(2, 3), (13, 1), (67, 1), (421, 1), (619, 1)]),
  (240, 1000, [(2, 4), (3, 1), (5, 1)], [(2, 9), (5, 3), (7, 1), (31, 1), (73, 1)]),
  (420, 822, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 3), (3, 6), (13, 1), (19, 2), (23, 1)]),
  (72, 1172, [(2, 3), (3, 2)], [(2, 6), (7, 2), (13, 1), (127, 1), (311, 1)]),
  (882, 364, [(2, 1), (3, 2), (7, 2)], [(2, 3), (7, 3), (31, 1), (89, 1), (97, 1)]),
  (312, 936, [(2, 3), (3, 1), (13, 1)], [(2, 11), (3, 3), (7, 1), (13, 3)]),
  (150, 1100, [(2, 1), (3, 1), (5, 2)], [(2, 3), (5, 8), (7, 1), (61, 1)]),
  (108, 1144, [(2, 2), (3, 3)], [(2, 6), (19, 1), (31, 1), (127, 1), (313, 1)]),
  (660, 594, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 3), (3, 3), (7, 1), (11, 3), (13, 1), (19, 1)])
]

private lemma wits24_ok : checkWitSpan 603 wits24 = true := by rfl

private lemma wits24_len : wits24.length = 25 := by rfl

private def wits25 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (6, 1250, [(2, 1), (3, 1)], [(2, 5), (7, 1), (19, 1), (37, 1), (79, 1), (157, 1)]),
  (600, 658, [(2, 3), (3, 1), (5, 2)], [(2, 3), (13, 2), (17, 1), (19, 1), (31, 1), (37, 1)]),
  (420, 840, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 6), (3, 5), (5, 3), (7, 3)]),
  (4, 1258, [(2, 2)], [(2, 3), (7, 1), (103, 1), (547, 1), (631, 1)]),
  (1032, 232, [(2, 3), (3, 1), (43, 1)], [(2, 10), (7, 1), (13, 1), (79, 1), (151, 1)]),
  (108, 1158, [(2, 2), (3, 3)], [(2, 3), (3, 3), (13, 1), (43, 1), (61, 1), (211, 1)]),
  (4, 1264, [(2, 2)], [(2, 6), (13, 2), (19, 1), (31, 1), (317, 1)]),
  (6, 1264, [(2, 1), (3, 1)], [(2, 3), (5, 1), (7, 3), (19, 1), (61, 1), (127, 1)]),
  (192, 1080, [(2, 6), (3, 1)], [(2, 9), (3, 3), (7, 1), (13, 1), (19, 1), (53, 1)]),
  (1092, 182, [(2, 2), (3, 1), (7, 1), (13, 1)], [(2, 3), (7, 4), (13, 3), (31, 1)]),
  (348, 928, [(2, 2), (3, 1), (29, 1)], [(2, 6), (7, 2), (11, 1), (29, 3)]),
  (6, 1272, [(2, 1), (3, 1)], [(2, 3), (3, 5), (13, 1), (31, 1), (37, 1), (71, 1)]),
  (192, 1088, [(2, 6), (3, 1)], [(2, 20), (5, 1), (13, 1), (19, 1)]),
  (240, 1042, [(2, 4), (3, 1), (5, 1)], [(2, 3), (7, 1), (61, 1), (523, 1), (641, 1)]),
  (192, 1092, [(2, 6), (3, 1)], [(2, 6), (3, 3), (73, 1), (97, 1), (107, 1)]),
  (150, 1136, [(2, 1), (3, 1), (5, 2)], [(2, 3), (7, 1), (13, 1), (43, 1), (73, 1), (643, 1)]),
  (462, 826, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 5), (7, 3), (23, 1), (43, 1), (61, 1)]),
  (180, 1110, [(2, 2), (3, 2), (5, 1)], [(2, 3), (3, 3), (5, 3), (7, 1), (13, 2), (43, 1)]),
  (570, 722, [(2, 1), (3, 1), (5, 1), (19, 1)], [(2, 4), (7, 1), (17, 1), (19, 3), (43, 1)]),
  (4, 1290, [(2, 2)], [(2, 3), (13, 1), (61, 1), (523, 1), (647, 1)]),
  (432, 864, [(2, 4), (3, 3)], [(2, 12), (3, 11)]),
  (660, 638, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 3), (11, 3), (13, 1), (59, 1), (67, 1)]),
  (1050, 250, [(2, 1), (3, 1), (5, 2), (7, 1)], [(2, 4), (5, 6), (13, 1), (19, 2)]),
  (462, 840, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 3), (3, 3), (7, 4), (31, 1), (43, 1)]),
  (30, 1274, [(2, 1), (3, 1), (5, 1)], [(2, 5), (61, 1), (67, 1), (97, 1), (163, 1)])
]

private lemma wits25_ok : checkWitSpan 628 wits25 = true := by rfl

private lemma wits25_len : wits25.length = 25 := by rfl

private def wits26 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (192, 1114, [(2, 6), (3, 1)], [(2, 3), (7, 1), (13, 1), (37, 1), (79, 1), (653, 1)]),
  (348, 960, [(2, 2), (3, 1), (29, 1)], [(2, 6), (3, 3), (7, 1), (19, 1), (37, 1), (109, 1)]),
  (60, 1250, [(2, 2), (3, 1), (5, 1)], [(2, 3), (5, 3), (13, 1), (31, 1), (37, 1), (131, 1)]),
  (60, 1252, [(2, 2), (3, 1), (5, 1)], [(2, 9), (7, 1), (19, 2), (37, 1), (41, 1)]),
  (108, 1206, [(2, 2), (3, 3)], [(2, 3), (3, 6), (7, 1), (19, 1), (31, 1), (73, 1)]),
  (1092, 224, [(2, 2), (3, 1), (7, 1), (13, 1)], [(2, 6), (7, 3), (19, 1), (47, 1), (67, 1)]),
  (420, 898, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 3), (13, 1), (19, 1), (613, 1), (659, 1)]),
  (660, 660, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 7), (3, 3), (5, 3), (11, 3)]),
  (72, 1250, [(2, 3), (3, 2)], [(2, 3), (13, 1), (157, 1), (181, 1), (661, 1)]),
  (12, 1312, [(2, 2), (3, 1)], [(2, 6), (19, 1), (31, 1), (181, 1), (331, 1)]),
  (858, 468, [(2, 1), (3, 1), (11, 1), (13, 1)], [(2, 3), (3, 3), (7, 1), (13, 4), (17, 1)]),
  (1020, 308, [(2, 2), (3, 1), (5, 1), (17, 1)], [(2, 8), (19, 1), (37, 1), (73, 1), (83, 1)]),
  (570, 760, [(2, 1), (3, 1), (5, 1), (19, 1)], [(2, 3), (5, 3), (7, 1), (13, 1), (19, 3)]),
  (270, 1062, [(2, 1), (3, 3), (5, 1)], [(2, 4), (3, 6), (7, 1), (13, 1), (31, 1), (37, 1)]),
  (828, 506, [(2, 2), (3, 2), (23, 1)], [(2, 3), (13, 1), (19, 1), (23, 3), (29, 1)]),
  (348, 988, [(2, 2), (3, 1), (29, 1)], [(2, 7), (7, 2), (31, 2), (167, 1)]),
  (6, 1332, [(2, 1), (3, 1)], [(2, 3), (3, 3), (7, 1), (43, 1), (163, 1), (223, 1)]),
  (60, 1280, [(2, 2), (3, 1), (5, 1)], [(2, 6), (5, 3), (7, 1), (13, 1), (43, 1), (67, 1)]),
  (660, 682, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 3), (7, 2), (11, 3), (19, 1), (61, 1)]),
  (420, 924, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 10), (3, 3), (7, 4), (13, 1)]),
  (180, 1166, [(2, 2), (3, 2), (5, 1)], [(2, 3), (7, 2), (37, 1), (163, 1), (673, 1)]),
  (228, 1120, [(2, 2), (3, 1), (19, 1)], [(2, 6), (13, 1), (31, 1), (163, 1), (337, 1)]),
  (180, 1170, [(2, 2), (3, 2), (5, 1)], [(2, 3), (3, 8), (5, 4), (7, 2)]),
  (1092, 260, [(2, 2), (3, 1), (7, 1), (13, 1)], [(2, 7), (13, 4), (19, 2)]),
  (4, 1350, [(2, 2)], [(2, 3), (7, 2), (73, 1), (127, 1), (677, 1)])
]

private lemma wits26_ok : checkWitSpan 653 wits26 = true := by rfl

private lemma wits26_len : wits26.length = 25 := by rfl

private def wits27 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (192, 1164, [(2, 6), (3, 1)], [(2, 6), (3, 3), (7, 1), (19, 1), (61, 1), (113, 1)]),
  (1050, 308, [(2, 1), (3, 1), (5, 2), (7, 1)], [(2, 3), (7, 6), (13, 1), (97, 1)]),
  (1020, 340, [(2, 2), (3, 1), (5, 1), (17, 1)], [(2, 8), (5, 3), (7, 1), (17, 3)]),
  (12, 1350, [(2, 2), (3, 1)], [(2, 3), (3, 3), (19, 2), (139, 1), (227, 1)]),
  (312, 1052, [(2, 3), (3, 1), (13, 1)], [(2, 6), (11, 1), (19, 1), (31, 1), (43, 1), (67, 1)]),
  (60, 1306, [(2, 2), (3, 1), (5, 1)], [(2, 3), (13, 1), (79, 1), (397, 1), (683, 1)]),
  (228, 1140, [(2, 2), (3, 1), (19, 1)], [(2, 7), (3, 5), (7, 1), (19, 3)]),
  (108, 1262, [(2, 2), (3, 3)], [(2, 3), (5, 1), (7, 1), (13, 1), (37, 1), (109, 1), (137, 1)]),
  (882, 490, [(2, 1), (3, 2), (7, 2)], [(2, 4), (7, 7), (61, 1)]),
  (462, 912, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 3), (3, 3), (13, 1), (31, 1), (43, 1), (229, 1)]),
  (192, 1184, [(2, 6), (3, 1)], [(2, 15), (7, 1), (13, 2), (43, 1)]),
  (312, 1066, [(2, 3), (3, 1), (13, 1)], [(2, 3), (13, 3), (31, 1), (43, 1), (53, 1)]),
  (432, 948, [(2, 4), (3, 3)], [(2, 6), (3, 3), (5, 1), (13, 1), (19, 2), (23, 1)]),
  (270, 1112, [(2, 1), (3, 3), (5, 1)], [(2, 3), (7, 2), (19, 1), (271, 1), (691, 1)]),
  (1032, 352, [(2, 3), (3, 1), (43, 1)], [(2, 9), (7, 1), (19, 1), (97, 1), (173, 1)]),
  (462, 924, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 3), (3, 5), (7, 3), (11, 3)]),
  (60, 1328, [(2, 2), (3, 1), (5, 1)], [(2, 6), (7, 1), (13, 1), (19, 1), (61, 1), (347, 1)]),
  (1032, 358, [(2, 3), (3, 1), (43, 1)], [(2, 3), (5, 1), (7, 1), (13, 1), (31, 1), (73, 1), (139, 1)]),
  (348, 1044, [(2, 2), (3, 1), (29, 1)], [(2, 8), (3, 3), (7, 1), (29, 3)]),
  (18, 1376, [(2, 1), (3, 2)], [(2, 3), (13, 1), (17, 1), (41, 1), (127, 1), (283, 1)]),
  (30, 1366, [(2, 1), (3, 1), (5, 1)], [(2, 4), (13, 2), (37, 1), (73, 1), (349, 1)]),
  (30, 1368, [(2, 1), (3, 1), (5, 1)], [(2, 3), (3, 3), (7, 1), (13, 2), (43, 1), (233, 1)]),
  (1050, 350, [(2, 1), (3, 1), (5, 2), (7, 1)], [(2, 5), (5, 6), (7, 4)]),
  (4, 1398, [(2, 2)], [(2, 3), (7, 2), (61, 1), (163, 1), (701, 1)]),
  (312, 1092, [(2, 3), (3, 1), (13, 1)], [(2, 6), (3, 6), (13, 4)])
]

private lemma wits27_ok : checkWitSpan 678 wits27 = true := by rfl

private lemma wits27_len : wits27.length = 25 := by rfl

private def wits28 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (12, 1394, [(2, 2), (3, 1)], [(2, 3), (7, 1), (13, 1), (19, 1), (37, 1), (67, 1), (79, 1)]),
  (240, 1168, [(2, 4), (3, 1), (5, 1)], [(2, 15), (7, 3), (11, 1), (13, 1)]),
  (270, 1140, [(2, 1), (3, 3), (5, 1)], [(2, 3), (3, 3), (5, 3), (7, 1), (13, 2), (47, 1)]),
  (198, 1214, [(2, 1), (3, 2), (11, 1)], [(2, 4), (7, 2), (43, 1), (151, 1), (353, 1)]),
  (1092, 322, [(2, 2), (3, 1), (7, 1), (13, 1)], [(2, 3), (7, 3), (61, 1), (79, 1), (101, 1)]),
  (18, 1398, [(2, 1), (3, 2)], [(2, 5), (3, 3), (7, 1), (13, 1), (19, 1), (31, 1), (59, 1)]),
  (6, 1412, [(2, 1), (3, 1)], [(2, 3), (13, 1), (73, 1), (523, 1), (709, 1)]),
  (180, 1240, [(2, 2), (3, 2), (5, 1)], [(2, 6), (5, 3), (7, 1), (13, 1), (37, 1), (71, 1)]),
  (522, 900, [(2, 1), (3, 2), (29, 1)], [(2, 3), (3, 6), (31, 1), (61, 1), (79, 1)]),
  (522, 902, [(2, 1), (3, 2), (29, 1)], [(2, 6), (7, 2), (43, 1), (73, 1), (89, 1)]),
  (1302, 124, [(2, 1), (3, 1), (7, 1), (31, 1)], [(2, 3), (13, 1), (23, 1), (31, 4)]),
  (1020, 408, [(2, 2), (3, 1), (5, 1), (17, 1)], [(2, 6), (3, 3), (7, 1), (17, 3), (19, 1)]),
  (858, 572, [(2, 1), (3, 1), (11, 1), (13, 1)], [(2, 3), (5, 1), (7, 1), (11, 3), (13, 3)]),
  (150, 1282, [(2, 1), (3, 1), (5, 2)], [(2, 5), (7, 2), (73, 1), (103, 1), (179, 1)]),
  (12, 1422, [(2, 2), (3, 1)], [(2, 3), (3, 3), (7, 1), (73, 1), (109, 1), (239, 1)]),
  (348, 1088, [(2, 2), (3, 1), (29, 1)], [(2, 6), (13, 1), (61, 1), (73, 1), (359, 1)]),
  (12, 1426, [(2, 2), (3, 1)], [(2, 3), (13, 2), (19, 1), (157, 1), (719, 1)]),
  (72, 1368, [(2, 3), (3, 2)], [(2, 11), (3, 6), (5, 1), (7, 3)]),
  (42, 1400, [(2, 1), (3, 1), (7, 1)], [(2, 3), (7, 4), (19, 1), (73, 1), (103, 1)]),
  (228, 1216, [(2, 2), (3, 1), (19, 1)], [(2, 6), (7, 1), (19, 4), (31, 1)]),
  (72, 1374, [(2, 3), (3, 2)], [(2, 3), (3, 3), (19, 1), (43, 1), (61, 1), (241, 1)]),
  (12, 1436, [(2, 2), (3, 1)], [(2, 7), (7, 1), (19, 1), (31, 2), (181, 1)]),
  (30, 1420, [(2, 1), (3, 1), (5, 1)], [(2, 3), (5, 4), (7, 2), (13, 1), (29, 1), (31, 1)]),
  (462, 990, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 4), (3, 3), (11, 4), (13, 2)]),
  (192, 1262, [(2, 6), (3, 1)], [(2, 3), (7, 1), (13, 1), (37, 1), (103, 1), (727, 1)])
]

private lemma wits28_ok : checkWitSpan 703 wits28 = true := by rfl

private lemma wits28_len : wits28.length = 25 := by rfl

private def wits29 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (1092, 364, [(2, 2), (3, 1), (7, 1), (13, 1)], [(2, 8), (7, 4), (13, 3)]),
  (810, 648, [(2, 1), (3, 4), (5, 1)], [(2, 3), (3, 15), (7, 1)]),
  (570, 890, [(2, 1), (3, 1), (5, 1), (19, 1)], [(2, 4), (5, 3), (7, 1), (13, 1), (67, 1), (73, 1)]),
  (600, 862, [(2, 3), (3, 1), (5, 2)], [(2, 3), (7, 4), (17, 1), (43, 1), (61, 1)]),
  (312, 1152, [(2, 3), (3, 1), (13, 1)], [(2, 9), (3, 3), (43, 2), (61, 1)]),
  (312, 1154, [(2, 3), (3, 1), (13, 1)], [(2, 3), (7, 1), (73, 1), (523, 1), (733, 1)]),
  (72, 1396, [(2, 3), (3, 2)], [(2, 6), (7, 1), (13, 1), (19, 1), (67, 1), (367, 1)]),
  (882, 588, [(2, 1), (3, 2), (7, 2)], [(2, 3), (3, 3), (5, 1), (7, 7)]),
  (1152, 320, [(2, 7), (3, 2)], [(2, 18), (7, 1), (23, 1), (37, 1)]),
  (462, 1012, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 3), (11, 3), (37, 1), (43, 1), (67, 1)]),
  (12, 1464, [(2, 2), (3, 1)], [(2, 6), (3, 5), (7, 1), (19, 1), (37, 1), (41, 1)]),
  (228, 1250, [(2, 2), (3, 1), (19, 1)], [(2, 3), (13, 1), (37, 1), (691, 1), (739, 1)]),
  (270, 1210, [(2, 1), (3, 3), (5, 1)], [(2, 5), (5, 3), (7, 2), (13, 1), (19, 1), (37, 1)]),
  (570, 912, [(2, 1), (3, 1), (5, 1), (19, 1)], [(2, 3), (3, 3), (7, 2), (13, 1), (19, 3)]),
  (42, 1442, [(2, 1), (3, 1), (7, 1)], [(2, 4), (7, 3), (13, 2), (53, 1), (61, 1)]),
  (270, 1216, [(2, 1), (3, 3), (5, 1)], [(2, 3), (7, 2), (79, 2), (743, 1)]),
  (192, 1296, [(2, 6), (3, 1)], [(2, 12), (3, 3), (7, 2), (13, 1), (31, 1)]),
  (270, 1220, [(2, 1), (3, 3), (5, 1)], [(2, 3), (5, 3), (97, 1), (127, 1), (149, 1)]),
  (6, 1486, [(2, 1), (3, 1)], [(2, 4), (7, 4), (229, 1), (373, 1)]),
  (18, 1476, [(2, 1), (3, 2)], [(2, 3), (3, 6), (7, 1), (13, 1), (73, 1), (83, 1)]),
  (1020, 476, [(2, 2), (3, 1), (5, 1), (17, 1)], [(2, 7), (11, 1), (13, 2), (17, 3)]),
  (462, 1036, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 3), (7, 4), (19, 1), (31, 1), (107, 1)]),
  (600, 900, [(2, 3), (3, 1), (5, 2)], [(2, 6), (3, 3), (5, 7), (7, 1)]),
  (4, 1498, [(2, 2)], [(2, 3), (13, 1), (193, 1), (223, 1), (751, 1)]),
  (1320, 184, [(2, 3), (3, 1), (5, 1), (11, 1)], [(2, 11), (13, 1), (19, 1), (47, 1), (97, 1)])
]

private lemma wits29_ok : checkWitSpan 728 wits29 = true := by rfl

private lemma wits29_len : wits29.length = 25 := by rfl

private def wits30 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (30, 1476, [(2, 1), (3, 1), (5, 1)], [(2, 3), (3, 3), (7, 1), (37, 1), (229, 1), (251, 1)]),
  (522, 986, [(2, 1), (3, 2), (29, 1)], [(2, 4), (7, 1), (13, 1), (29, 3), (31, 1)]),
  (198, 1312, [(2, 1), (3, 2), (11, 1)], [(2, 3), (5, 1), (7, 2), (13, 1), (19, 1), (31, 1), (151, 1)]),
  (882, 630, [(2, 1), (3, 2), (7, 2)], [(2, 5), (3, 8), (7, 3), (13, 1)]),
  (12, 1502, [(2, 2), (3, 1)], [(2, 3), (7, 2), (19, 1), (601, 1), (757, 1)]),
  (198, 1318, [(2, 1), (3, 2), (11, 1)], [(2, 4), (19, 1), (127, 1), (157, 1), (379, 1)]),
  (828, 690, [(2, 2), (3, 2), (23, 1)], [(2, 3), (3, 3), (11, 1), (23, 3), (31, 1)]),
  (72, 1448, [(2, 3), (3, 2)], [(2, 10), (5, 1), (7, 4), (13, 1), (19, 1)]),
  (6, 1516, [(2, 1), (3, 1)], [(2, 3), (7, 1), (13, 1), (19, 1), (331, 1), (761, 1)]),
  (108, 1416, [(2, 2), (3, 3)], [(2, 6), (3, 3), (7, 1), (43, 2), (127, 1)]),
  (810, 716, [(2, 1), (3, 4), (5, 1)], [(2, 3), (7, 1), (13, 3), (67, 1), (109, 1)]),
  (4, 1524, [(2, 2)], [(2, 7), (7, 1), (13, 1), (37, 1), (43, 1), (191, 1)]),
  (150, 1380, [(2, 1), (3, 1), (5, 2)], [(2, 3), (3, 5), (5, 3), (7, 2), (13, 1), (17, 1)]),
  (12, 1520, [(2, 2), (3, 1)], [(2, 6), (7, 1), (97, 1), (211, 1), (383, 1)]),
  (1482, 52, [(2, 1), (3, 1), (13, 1), (19, 1)], [(2, 3), (13, 3), (43, 1), (59, 1), (73, 1)]),
  (1152, 384, [(2, 7), (3, 2)], [(2, 23), (3, 3), (7, 1)]),
  (192, 1346, [(2, 6), (3, 1)], [(2, 3), (7, 3), (19, 1), (61, 1), (769, 1)]),
  (420, 1120, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 6), (5, 3), (7, 5), (11, 1)]),
  (180, 1362, [(2, 2), (3, 2), (5, 1)], [(2, 3), (3, 3), (7, 4), (19, 1), (257, 1)]),
  (522, 1022, [(2, 1), (3, 2), (29, 1)], [(2, 5), (13, 2), (19, 1), (61, 1), (193, 1)]),
  (18, 1528, [(2, 1), (3, 2)], [(2, 3), (13, 1), (199, 1), (223, 1), (773, 1)]),
  (198, 1350, [(2, 1), (3, 2), (11, 1)], [(2, 4), (3, 6), (7, 1), (19, 1), (37, 1), (43, 1)]),
  (570, 980, [(2, 1), (3, 1), (5, 1), (19, 1)], [(2, 3), (5, 4), (13, 2), (31, 1), (43, 1)]),
  (30, 1522, [(2, 1), (3, 1), (5, 1)], [(2, 6), (7, 1), (13, 1), (79, 2), (97, 1)]),
  (882, 672, [(2, 1), (3, 2), (7, 2)], [(2, 3), (3, 3), (7, 3), (19, 2), (37, 1)])
]

private lemma wits30_ok : checkWitSpan 753 wits30 = true := by rfl

private lemma wits30_len : wits30.length = 25 := by rfl

private def wits31 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (18, 1538, [(2, 1), (3, 2)], [(2, 4), (7, 2), (79, 1), (151, 1), (389, 1)]),
  (570, 988, [(2, 1), (3, 1), (5, 1), (19, 1)], [(2, 3), (7, 1), (19, 3), (41, 1), (73, 1)]),
  (312, 1248, [(2, 3), (3, 1), (13, 1)], [(2, 9), (3, 3), (5, 1), (13, 4)]),
  (198, 1364, [(2, 1), (3, 2), (11, 1)], [(2, 3), (7, 1), (11, 3), (13, 1), (37, 1), (71, 1)]),
  (1020, 544, [(2, 2), (3, 1), (5, 1), (17, 1)], [(2, 6), (13, 2), (17, 3), (23, 1)]),
  (150, 1416, [(2, 1), (3, 1), (5, 2)], [(2, 3), (3, 6), (7, 5), (29, 1)]),
  (600, 968, [(2, 3), (3, 1), (5, 2)], [(2, 11), (7, 2), (19, 2), (31, 1)]),
  (42, 1528, [(2, 1), (3, 1), (7, 1)], [(2, 3), (5, 1), (61, 1), (67, 1), (139, 1), (157, 1)]),
  (72, 1500, [(2, 3), (3, 2)], [(2, 6), (3, 3), (13, 1), (31, 1), (37, 1), (131, 1)]),
  (6, 1568, [(2, 1), (3, 1)], [(2, 3), (13, 1), (19, 1), (37, 1), (67, 1), (787, 1)]),
  (72, 1504, [(2, 3), (3, 2)], [(2, 9), (7, 1), (61, 1), (79, 1), (197, 1)]),
  (4, 1574, [(2, 2)], [(2, 3), (3, 2), (7, 1), (13, 1), (31, 1), (73, 1), (263, 1)]),
  (30, 1550, [(2, 1), (3, 1), (5, 1)], [(2, 4), (5, 3), (7, 2), (13, 1), (37, 1), (79, 1)]),
  (1302, 280, [(2, 1), (3, 1), (7, 1), (31, 1)], [(2, 3), (7, 4), (13, 1), (79, 1), (113, 1)]),
  (432, 1152, [(2, 4), (3, 3)], [(2, 12), (3, 6), (7, 2), (11, 1)]),
  (858, 728, [(2, 1), (3, 1), (11, 1), (13, 1)], [(2, 3), (13, 4), (61, 1), (73, 1)]),
  (198, 1390, [(2, 1), (3, 2), (11, 1)], [(2, 4), (13, 3), (193, 1), (397, 1)]),
  (240, 1350, [(2, 4), (3, 1), (5, 1)], [(2, 3), (3, 3), (5, 3), (7, 1), (13, 1), (19, 1), (53, 1)]),
  (60, 1532, [(2, 2), (3, 1), (5, 1)], [(2, 7), (7, 2), (43, 1), (67, 1), (199, 1)]),
  (108, 1486, [(2, 2), (3, 3)], [(2, 3), (7, 3), (19, 1), (79, 1), (797, 1)]),
  (228, 1368, [(2, 2), (3, 1), (19, 1)], [(2, 6), (3, 3), (7, 1), (19, 3), (31, 1)]),
  (60, 1538, [(2, 2), (3, 1), (5, 1)], [(2, 3), (7, 1), (17, 1), (31, 1), (43, 1), (47, 1), (61, 1)]),
  (240, 1360, [(2, 4), (3, 1), (5, 1)], [(2, 14), (5, 4), (13, 1), (19, 1)]),
  (18, 1584, [(2, 1), (3, 2)], [(2, 3), (3, 6), (13, 1), (19, 1), (31, 1), (89, 1)]),
  (198, 1406, [(2, 1), (3, 2), (11, 1)], [(2, 4), (7, 1), (229, 1), (271, 1), (401, 1)])
]

private lemma wits31_ok : checkWitSpan 778 wits31 = true := by rfl

private lemma wits31_len : wits31.length = 25 := by rfl

private def wits32 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (1320, 286, [(2, 3), (3, 1), (5, 1), (11, 1)], [(2, 3), (7, 2), (11, 3), (61, 1), (73, 1)]),
  (72, 1536, [(2, 3), (3, 2)], [(2, 9), (3, 3), (7, 1), (13, 1), (43, 1), (67, 1)]),
  (1050, 560, [(2, 1), (3, 1), (5, 2), (7, 1)], [(2, 3), (5, 3), (7, 3), (13, 2), (23, 1)]),
  (1302, 310, [(2, 1), (3, 1), (7, 1), (31, 1)], [(2, 4), (13, 1), (19, 2), (31, 3)]),
  (18, 1596, [(2, 1), (3, 2)], [(2, 3), (3, 3), (31, 1), (37, 1), (61, 1), (269, 1)]),
  (180, 1436, [(2, 2), (3, 2), (5, 1)], [(2, 8), (7, 1), (13, 2), (97, 1), (101, 1)]),
  (72, 1546, [(2, 3), (3, 2)], [(2, 3), (7, 2), (43, 1), (271, 1), (809, 1)]),
  (810, 810, [(2, 1), (3, 4), (5, 1)], [(2, 4), (3, 12), (5, 3)]),
  (60, 1562, [(2, 2), (3, 1), (5, 1)], [(2, 3), (13, 1), (73, 1), (619, 1), (811, 1)]),
  (462, 1162, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 5), (7, 3), (13, 2), (29, 1), (31, 1)]),
  (4, 1622, [(2, 2)], [(2, 3), (3, 2), (7, 1), (157, 1), (199, 1), (271, 1)]),
  (198, 1430, [(2, 1), (3, 2), (11, 1)], [(2, 4), (11, 3), (37, 1), (61, 2)]),
  (270, 1360, [(2, 1), (3, 3), (5, 1)], [(2, 3), (5, 3), (103, 1), (151, 1), (163, 1)]),
  (1020, 612, [(2, 2), (3, 1), (5, 1), (17, 1)], [(2, 9), (3, 3), (17, 3), (19, 1)]),
  (228, 1406, [(2, 2), (3, 1), (19, 1)], [(2, 3), (7, 1), (13, 2), (19, 3), (43, 1)]),
  (72, 1564, [(2, 3), (3, 2)], [(2, 6), (7, 2), (19, 1), (157, 1), (409, 1)]),
  (1092, 546, [(2, 2), (3, 1), (7, 1), (13, 1)], [(2, 3), (3, 5), (7, 3), (13, 3)]),
  (810, 830, [(2, 1), (3, 4), (5, 1)], [(2, 5), (5, 3), (7, 1), (31, 2), (41, 1)]),
  (240, 1402, [(2, 4), (3, 1), (5, 1)], [(2, 3), (13, 1), (163, 1), (199, 1), (821, 1)]),
  (12, 1632, [(2, 2), (3, 1)], [(2, 6), (3, 3), (7, 1), (43, 1), (61, 1), (137, 1)]),
  (30, 1616, [(2, 1), (3, 1), (5, 1)], [(2, 3), (7, 2), (103, 1), (127, 1), (823, 1)]),
  (270, 1378, [(2, 1), (3, 3), (5, 1)], [(2, 6), (7, 1), (19, 1), (31, 1), (97, 1), (103, 1)]),
  (660, 990, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 3), (3, 3), (5, 4), (7, 1), (11, 3)]),
  (1428, 224, [(2, 2), (3, 1), (7, 1), (17, 1)], [(2, 6), (7, 3), (37, 1), (59, 1), (61, 1)]),
  (180, 1474, [(2, 2), (3, 2), (5, 1)], [(2, 3), (7, 1), (13, 1), (73, 2), (827, 1)])
]

private lemma wits32_ok : checkWitSpan 803 wits32 = true := by rfl

private lemma wits32_len : wits32.length = 25 := by rfl

private def wits33 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (108, 1548, [(2, 2), (3, 3)], [(2, 7), (3, 6), (7, 1), (13, 1), (19, 1), (23, 1)]),
  (180, 1478, [(2, 2), (3, 2), (5, 1)], [(2, 3), (7, 1), (19, 2), (193, 1), (829, 1)]),
  (180, 1480, [(2, 2), (3, 2), (5, 1)], [(2, 6), (5, 3), (67, 1), (73, 1), (83, 1)]),
  (18, 1644, [(2, 1), (3, 2)], [(2, 3), (3, 3), (7, 1), (103, 2), (277, 1)]),
  (1032, 632, [(2, 3), (3, 1), (43, 1)], [(2, 13), (7, 3), (13, 1), (37, 1)]),
  (1428, 238, [(2, 2), (3, 1), (7, 1), (17, 1)], [(2, 3), (7, 4), (17, 3), (31, 1)]),
  (12, 1656, [(2, 2), (3, 1)], [(2, 6), (3, 3), (7, 1), (37, 1), (73, 1), (139, 1)]),
  (150, 1520, [(2, 1), (3, 1), (5, 2)], [(2, 3), (5, 3), (7, 1), (31, 1), (97, 1), (167, 1)]),
  (1452, 220, [(2, 2), (3, 1), (11, 2)], [(2, 7), (11, 3), (13, 1), (19, 1), (73, 1)]),
  (72, 1602, [(2, 3), (3, 2)], [(2, 3), (3, 8), (7, 1), (19, 2), (31, 1)]),
  (18, 1658, [(2, 1), (3, 2)], [(2, 4), (7, 1), (13, 1), (31, 1), (241, 1), (419, 1)]),
  (30, 1648, [(2, 1), (3, 1), (5, 1)], [(2, 3), (7, 2), (31, 1), (439, 1), (839, 1)]),
  (420, 1260, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 8), (3, 3), (5, 3), (7, 4)]),
  (522, 1160, [(2, 1), (3, 2), (29, 1)], [(2, 3), (7, 1), (29, 4), (43, 1)]),
  (150, 1534, [(2, 1), (3, 1), (5, 2)], [(2, 4), (7, 1), (19, 1), (37, 1), (109, 1), (421, 1)]),
  (12, 1674, [(2, 2), (3, 1)], [(2, 3), (3, 3), (7, 1), (61, 1), (181, 1), (281, 1)]),
  (18, 1670, [(2, 1), (3, 2)], [(2, 5), (37, 1), (103, 1), (181, 1), (211, 1)]),
  (570, 1120, [(2, 1), (3, 1), (5, 1), (19, 1)], [(2, 3), (5, 3), (13, 2), (97, 2)]),
  (108, 1584, [(2, 2), (3, 3)], [(2, 6), (3, 6), (7, 2), (37, 1), (47, 1)]),
  (462, 1232, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 3), (7, 5), (11, 4)]),
  (72, 1624, [(2, 3), (3, 2)], [(2, 11), (19, 1), (31, 1), (53, 1), (67, 1)]),
  (12, 1686, [(2, 2), (3, 1)], [(2, 3), (3, 3), (13, 1), (37, 1), (163, 1), (283, 1)]),
  (600, 1100, [(2, 3), (3, 1), (5, 2)], [(2, 6), (5, 6), (7, 1), (13, 1), (17, 1)]),
  (828, 874, [(2, 2), (3, 2), (23, 1)], [(2, 3), (7, 3), (23, 3), (37, 1)]),
  (240, 1464, [(2, 4), (3, 1), (5, 1)], [(2, 9), (3, 3), (13, 2), (19, 1), (71, 1)])
]

private lemma wits33_ok : checkWitSpan 828 wits33 = true := by rfl

private lemma wits33_len : wits33.length = 25 := by rfl

private def wits34 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (198, 1508, [(2, 1), (3, 2), (11, 1)], [(2, 3), (7, 2), (19, 1), (541, 1), (853, 1)]),
  (1092, 616, [(2, 2), (3, 1), (7, 1), (13, 1)], [(2, 6), (7, 3), (31, 1), (37, 1), (61, 1)]),
  (228, 1482, [(2, 2), (3, 1), (19, 1)], [(2, 3), (3, 5), (5, 1), (7, 2), (19, 3)]),
  (192, 1520, [(2, 6), (3, 1)], [(2, 12), (7, 1), (31, 1), (37, 1), (107, 1)]),
  (432, 1282, [(2, 4), (3, 3)], [(2, 3), (7, 1), (79, 1), (577, 1), (857, 1)]),
  (660, 1056, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 6), (3, 3), (7, 2), (11, 3), (13, 1)]),
  (42, 1676, [(2, 1), (3, 1), (7, 1)], [(2, 3), (13, 1), (151, 1), (349, 1), (859, 1)]),
  (240, 1480, [(2, 4), (3, 1), (5, 1)], [(2, 9), (5, 3), (7, 1), (13, 2), (43, 1)]),
  (1050, 672, [(2, 1), (3, 1), (5, 2), (7, 1)], [(2, 3), (3, 3), (7, 3), (13, 1), (37, 1), (41, 1)]),
  (4, 1720, [(2, 2)], [(2, 6), (7, 1), (19, 2), (73, 1), (431, 1)]),
  (60, 1666, [(2, 2), (3, 1), (5, 1)], [(2, 3), (13, 1), (67, 1), (769, 1), (863, 1)]),
  (1152, 576, [(2, 7), (3, 2)], [(2, 18), (3, 8)]),
  (6, 1724, [(2, 1), (3, 1)], [(2, 3), (5, 1), (7, 1), (13, 1), (79, 1), (103, 1), (173, 1)]),
  (4, 1728, [(2, 2)], [(2, 6), (7, 1), (67, 1), (397, 1), (433, 1)]),
  (30, 1704, [(2, 1), (3, 1), (5, 1)], [(2, 3), (3, 3), (7, 1), (13, 2), (17, 2), (67, 1)]),
  (420, 1316, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 7), (7, 4), (13, 1), (19, 1), (31, 1)]),
  (1320, 418, [(2, 3), (3, 1), (5, 1), (11, 1)], [(2, 3), (7, 1), (11, 3), (13, 1), (31, 1), (79, 1)]),
  (348, 1392, [(2, 2), (3, 1), (29, 1)], [(2, 6), (3, 3), (5, 1), (13, 1), (29, 3)]),
  (1092, 650, [(2, 2), (3, 1), (7, 1), (13, 1)], [(2, 3), (13, 4), (67, 1), (103, 1)]),
  (432, 1312, [(2, 4), (3, 3)], [(2, 12), (13, 2), (31, 1), (109, 1)]),
  (270, 1476, [(2, 1), (3, 3), (5, 1)], [(2, 3), (3, 6), (7, 1), (19, 1), (43, 1), (97, 1)]),
  (828, 920, [(2, 2), (3, 2), (23, 1)], [(2, 6), (7, 1), (13, 1), (19, 1), (23, 3)]),
  (1050, 700, [(2, 1), (3, 1), (5, 2), (7, 1)], [(2, 3), (5, 7), (7, 4)]),
  (312, 1440, [(2, 3), (3, 1), (13, 1)], [(2, 9), (3, 3), (7, 2), (61, 1), (73, 1)]),
  (228, 1526, [(2, 2), (3, 1), (19, 1)], [(2, 3), (13, 2), (31, 1), (97, 1), (877, 1)])
]

private lemma wits34_ok : checkWitSpan 853 wits34 = true := by rfl

private lemma wits34_len : wits34.length = 25 := by rfl

private def wits35 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (60, 1696, [(2, 2), (3, 1), (5, 1)], [(2, 6), (13, 1), (19, 2), (37, 1), (439, 1)]),
  (6, 1752, [(2, 1), (3, 1)], [(2, 3), (3, 3), (7, 1), (61, 1), (199, 1), (293, 1)]),
  (1320, 440, [(2, 3), (3, 1), (5, 1), (11, 1)], [(2, 11), (5, 3), (7, 1), (11, 3)]),
  (42, 1720, [(2, 1), (3, 1), (7, 1)], [(2, 3), (13, 1), (19, 1), (37, 1), (79, 1), (881, 1)]),
  (882, 882, [(2, 1), (3, 2), (7, 2)], [(2, 4), (3, 6), (7, 6)]),
  (270, 1496, [(2, 1), (3, 3), (5, 1)], [(2, 3), (7, 1), (13, 3), (31, 1), (883, 1)]),
  (1428, 340, [(2, 2), (3, 1), (7, 1), (17, 1)], [(2, 7), (13, 1), (17, 3), (19, 2)]),
  (180, 1590, [(2, 2), (3, 2), (5, 1)], [(2, 3), (3, 3), (5, 3), (7, 1), (19, 2), (59, 1)]),
  (828, 944, [(2, 2), (3, 2), (23, 1)], [(2, 6), (7, 1), (31, 1), (229, 1), (443, 1)]),
  (6, 1768, [(2, 1), (3, 1)], [(2, 3), (7, 1), (31, 1), (37, 1), (97, 1), (887, 1)]),
  (1452, 324, [(2, 2), (3, 1), (11, 2)], [(2, 8), (3, 3), (7, 2), (13, 1), (19, 1), (37, 1)]),
  (228, 1550, [(2, 2), (3, 1), (19, 1)], [(2, 3), (7, 1), (61, 1), (79, 1), (109, 1), (127, 1)]),
  (432, 1348, [(2, 4), (3, 3)], [(2, 6), (5, 1), (7, 4), (37, 1), (89, 1)]),
  (1620, 162, [(2, 2), (3, 4), (5, 1)], [(2, 3), (3, 12), (7, 1), (11, 1), (13, 1)]),
  (180, 1604, [(2, 2), (3, 2), (5, 1)], [(2, 7), (7, 1), (13, 1), (37, 1), (43, 1), (223, 1)]),
  (4, 1782, [(2, 2)], [(2, 3), (13, 2), (19, 1), (43, 1), (47, 1), (109, 1)]),
  (108, 1680, [(2, 2), (3, 3)], [(2, 6), (3, 3), (13, 2), (109, 1), (149, 1)]),
  (240, 1550, [(2, 4), (3, 1), (5, 1)], [(2, 3), (5, 3), (7, 1), (19, 1), (157, 1), (179, 1)]),
  (1050, 742, [(2, 1), (3, 1), (5, 2), (7, 1)], [(2, 10), (7, 6), (13, 1)]),
  (858, 936, [(2, 1), (3, 1), (11, 1), (13, 1)], [(2, 3), (3, 3), (7, 1), (13, 3), (19, 1), (23, 1)]),
  (432, 1364, [(2, 4), (3, 3)], [(2, 6), (13, 1), (43, 1), (163, 1), (449, 1)]),
  (1488, 310, [(2, 4), (3, 1), (31, 1)], [(2, 3), (13, 1), (29, 1), (31, 3), (37, 1)]),
  (600, 1200, [(2, 3), (3, 1), (5, 2)], [(2, 9), (3, 5), (5, 6)]),
  (1452, 350, [(2, 2), (3, 1), (11, 2)], [(2, 3), (13, 1), (17, 1), (53, 1), (157, 1), (211, 1)]),
  (1230, 574, [(2, 1), (3, 1), (5, 1), (41, 1)], [(2, 4), (11, 1), (13, 2), (41, 3)])
]

private lemma wits35_ok : checkWitSpan 878 wits35 = true := by rfl

private lemma wits35_len : wits35.length = 25 := by rfl

private def wits36 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (1032, 774, [(2, 3), (3, 1), (43, 1)], [(2, 3), (3, 3), (7, 1), (13, 1), (43, 3)]),
  (12, 1796, [(2, 2), (3, 1)], [(2, 8), (7, 2), (61, 1), (67, 1), (113, 1)]),
  (108, 1702, [(2, 2), (3, 3)], [(2, 3), (5, 1), (7, 1), (31, 1), (43, 1), (73, 1), (181, 1)]),
  (12, 1800, [(2, 2), (3, 1)], [(2, 6), (3, 3), (7, 1), (31, 1), (103, 1), (151, 1)]),
  (198, 1616, [(2, 1), (3, 2), (11, 1)], [(2, 3), (7, 1), (13, 1), (19, 1), (337, 1), (907, 1)]),
  (12, 1804, [(2, 2), (3, 1)], [(2, 7), (37, 1), (43, 1), (127, 1), (227, 1)]),
  (348, 1470, [(2, 2), (3, 1), (29, 1)], [(2, 3), (3, 5), (13, 2), (97, 1), (101, 1)]),
  (1092, 728, [(2, 2), (3, 1), (7, 1), (13, 1)], [(2, 6), (5, 1), (7, 4), (13, 3)]),
  (42, 1780, [(2, 1), (3, 1), (7, 1)], [(2, 3), (13, 2), (19, 1), (241, 1), (911, 1)]),
  (570, 1254, [(2, 1), (3, 1), (5, 1), (19, 1)], [(2, 7), (3, 3), (7, 1), (13, 1), (19, 3)]),
  (198, 1628, [(2, 1), (3, 2), (11, 1)], [(2, 3), (11, 3), (67, 1), (73, 1), (83, 1)]),
  (30, 1798, [(2, 1), (3, 1), (5, 1)], [(2, 4), (7, 1), (19, 1), (43, 1), (139, 1), (457, 1)]),
  (60, 1770, [(2, 2), (3, 1), (5, 1)], [(2, 3), (3, 3), (5, 3), (7, 1), (13, 1), (37, 1), (61, 1)]),
  (60, 1772, [(2, 2), (3, 1), (5, 1)], [(2, 7), (19, 1), (97, 1), (103, 1), (229, 1)]),
  (882, 952, [(2, 1), (3, 2), (7, 2)], [(2, 3), (7, 3), (31, 1), (131, 1), (139, 1)]),
  (180, 1656, [(2, 2), (3, 2), (5, 1)], [(2, 6), (3, 8), (7, 2), (13, 1), (17, 1)]),
  (4, 1834, [(2, 2)], [(2, 3), (13, 1), (19, 1), (43, 1), (79, 1), (919, 1)]),
  (660, 1180, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 8), (5, 3), (23, 1), (43, 1), (61, 1)]),
  (6, 1836, [(2, 1), (3, 1)], [(2, 3), (3, 3), (7, 1), (67, 1), (199, 1), (307, 1)]),
  (4, 1840, [(2, 2)], [(2, 6), (7, 2), (31, 1), (139, 1), (461, 1)]),
  (1092, 754, [(2, 2), (3, 1), (7, 1), (13, 1)], [(2, 3), (13, 3), (19, 1), (71, 1), (73, 1)]),
  (462, 1386, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 5), (3, 3), (7, 4), (11, 3)]),
  (1050, 800, [(2, 1), (3, 1), (5, 2), (7, 1)], [(2, 3), (5, 6), (19, 2), (37, 1)]),
  (312, 1540, [(2, 3), (3, 1), (13, 1)], [(2, 6), (19, 1), (31, 1), (211, 1), (463, 1)]),
  (12, 1842, [(2, 2), (3, 1)], [(2, 3), (3, 5), (7, 4), (13, 1), (103, 1)])
]

private lemma wits36_ok : checkWitSpan 903 wits36 = true := by rfl

private lemma wits36_len : wits36.length = 25 := by rfl

private def wits37 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (1152, 704, [(2, 7), (3, 2)], [(2, 18), (13, 1), (19, 1), (29, 1)]),
  (18, 1840, [(2, 1), (3, 2)], [(2, 3), (7, 1), (13, 1), (61, 1), (151, 1), (929, 1)]),
  (240, 1620, [(2, 4), (3, 1), (5, 1)], [(2, 6), (3, 3), (5, 3), (7, 2), (13, 1), (31, 1)]),
  (882, 980, [(2, 1), (3, 2), (7, 2)], [(2, 3), (7, 7), (13, 1), (19, 1)]),
  (108, 1756, [(2, 2), (3, 3)], [(2, 7), (13, 1), (61, 1), (229, 1), (233, 1)]),
  (108, 1758, [(2, 2), (3, 3)], [(2, 3), (3, 3), (7, 2), (13, 1), (127, 1), (311, 1)]),
  (18, 1850, [(2, 1), (3, 2)], [(2, 4), (19, 1), (103, 1), (433, 1), (467, 1)]),
  (660, 1210, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 3), (5, 3), (7, 1), (11, 3), (13, 1), (17, 1)]),
  (312, 1560, [(2, 3), (3, 1), (13, 1)], [(2, 10), (3, 5), (7, 1), (13, 3)]),
  (30, 1844, [(2, 1), (3, 1), (5, 1)], [(2, 3), (7, 2), (43, 1), (397, 1), (937, 1)]),
  (1302, 574, [(2, 1), (3, 1), (7, 1), (31, 1)], [(2, 4), (7, 6), (19, 1), (67, 1)]),
  (192, 1686, [(2, 6), (3, 1)], [(2, 3), (3, 3), (13, 1), (43, 1), (127, 1), (313, 1)]),
  (192, 1688, [(2, 6), (3, 1)], [(2, 9), (5, 1), (7, 2), (19, 1), (43, 1), (47, 1)]),
  (810, 1072, [(2, 1), (3, 4), (5, 1)], [(2, 3), (7, 1), (109, 1), (307, 1), (941, 1)]),
  (150, 1734, [(2, 1), (3, 1), (5, 2)], [(2, 4), (3, 3), (13, 1), (61, 1), (97, 1), (157, 1)]),
  (1230, 656, [(2, 1), (3, 1), (5, 1), (41, 1)], [(2, 3), (13, 2), (23, 1), (41, 3)]),
  (192, 1696, [(2, 6), (3, 1)], [(2, 15), (7, 1), (19, 2), (59, 1)]),
  (1050, 840, [(2, 1), (3, 1), (5, 2), (7, 1)], [(2, 3), (3, 6), (5, 3), (7, 4)]),
  (660, 1232, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 6), (11, 3), (19, 1), (31, 1), (43, 1)]),
  (228, 1666, [(2, 2), (3, 1), (19, 1)], [(2, 3), (13, 1), (103, 1), (457, 1), (947, 1)]),
  (882, 1014, [(2, 1), (3, 2), (7, 2)], [(2, 5), (3, 3), (19, 1), (31, 1), (43, 1), (79, 1)]),
  (4, 1894, [(2, 2)], [(2, 3), (13, 1), (19, 2), (37, 1), (67, 1), (73, 1)]),
  (570, 1330, [(2, 1), (3, 1), (5, 1), (19, 1)], [(2, 4), (5, 4), (19, 3), (37, 1)]),
  (6, 1896, [(2, 1), (3, 1)], [(2, 3), (3, 3), (13, 2), (19, 1), (31, 1), (317, 1)]),
  (1428, 476, [(2, 2), (3, 1), (7, 1), (17, 1)], [(2, 8), (7, 4), (17, 3)])
]

private lemma wits37_ok : checkWitSpan 928 wits37 = true := by rfl

private lemma wits37_len : wits37.length = 25 := by rfl

private def wits38 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (228, 1678, [(2, 2), (3, 1), (19, 1)], [(2, 3), (7, 2), (31, 1), (409, 1), (953, 1)]),
  (60, 1848, [(2, 2), (3, 1), (5, 1)], [(2, 6), (3, 5), (13, 1), (19, 1), (31, 1), (53, 1)]),
  (18, 1892, [(2, 1), (3, 2)], [(2, 3), (5, 1), (13, 1), (19, 1), (37, 1), (97, 1), (191, 1)]),
  (660, 1252, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 7), (7, 2), (19, 1), (79, 1), (239, 1)]),
  (522, 1392, [(2, 1), (3, 2), (29, 1)], [(2, 3), (3, 3), (7, 2), (11, 1), (29, 3)]),
  (6, 1910, [(2, 1), (3, 1)], [(2, 4), (19, 1), (109, 1), (439, 1), (479, 1)]),
  (420, 1498, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 3), (7, 3), (13, 1), (19, 1), (37, 1), (137, 1)]),
  (1152, 768, [(2, 7), (3, 2)], [(2, 21), (3, 3), (5, 1), (7, 1)]),
  (660, 1262, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 3), (13, 1), (31, 2), (127, 1), (181, 1)]),
  (1092, 832, [(2, 2), (3, 1), (7, 1), (13, 1)], [(2, 6), (13, 3), (19, 2), (37, 1)]),
  (198, 1728, [(2, 1), (3, 2), (11, 1)], [(2, 3), (3, 6), (7, 2), (13, 2), (107, 1)]),
  (6, 1922, [(2, 1), (3, 1)], [(2, 5), (7, 1), (13, 1), (67, 1), (151, 1), (241, 1)]),
  (660, 1270, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 3), (5, 3), (7, 2), (13, 1), (19, 1), (193, 1)]),
  (828, 1104, [(2, 2), (3, 2), (23, 1)], [(2, 6), (3, 3), (7, 1), (13, 1), (23, 3)]),
  (600, 1334, [(2, 3), (3, 1), (5, 2)], [(2, 3), (7, 1), (13, 2), (283, 1), (967, 1)]),
  (1452, 484, [(2, 2), (3, 1), (11, 2)], [(2, 8), (7, 1), (11, 6)]),
  (1020, 918, [(2, 2), (3, 1), (5, 1), (17, 1)], [(2, 3), (3, 3), (7, 1), (13, 1), (17, 3), (19, 1)]),
  (600, 1340, [(2, 3), (3, 1), (5, 2)], [(2, 6), (5, 3), (31, 1), (97, 1), (109, 1)]),
  (420, 1522, [(2, 2), (3, 1), (5, 1), (7, 1)], [(2, 3), (13, 1), (43, 1), (829, 1), (971, 1)]),
  (1620, 324, [(2, 2), (3, 4), (5, 1)], [(2, 7), (3, 14), (7, 1)]),
  (462, 1484, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 3), (7, 4), (13, 1), (97, 1), (139, 1)]),
  (4, 1944, [(2, 2)], [(2, 6), (7, 1), (151, 1), (223, 1), (487, 1)]),
  (150, 1800, [(2, 1), (3, 1), (5, 2)], [(2, 3), (3, 3), (5, 6), (7, 1), (13, 1), (19, 1)]),
  (432, 1520, [(2, 4), (3, 3)], [(2, 13), (7, 1), (13, 1), (61, 1), (79, 1)]),
  (6, 1948, [(2, 1), (3, 1)], [(2, 3), (7, 1), (13, 1), (19, 1), (547, 1), (977, 1)])
]

private lemma wits38_ok : checkWitSpan 953 wits38 = true := by rfl

private lemma wits38_len : wits38.length = 25 := by rfl

private def wits39 : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (192, 1764, [(2, 6), (3, 1)], [(2, 6), (3, 3), (13, 1), (19, 1), (79, 1), (163, 1)]),
  (828, 1130, [(2, 2), (3, 2), (23, 1)], [(2, 3), (7, 2), (11, 1), (13, 2), (31, 1), (89, 1)]),
  (1932, 28, [(2, 2), (3, 1), (7, 1), (23, 1)], [(2, 7), (5, 1), (7, 4), (13, 1), (19, 2)]),
  (72, 1890, [(2, 3), (3, 2)], [(2, 3), (3, 6), (13, 1), (19, 1), (43, 1), (109, 1)]),
  (60, 1904, [(2, 2), (3, 1), (5, 1)], [(2, 6), (13, 1), (61, 1), (277, 1), (491, 1)]),
  (180, 1786, [(2, 2), (3, 2), (5, 1)], [(2, 3), (7, 1), (13, 2), (613, 1), (983, 1)]),
  (1230, 738, [(2, 1), (3, 1), (5, 1), (41, 1)], [(2, 6), (3, 3), (19, 1), (41, 3)]),
  (60, 1910, [(2, 2), (3, 1), (5, 1)], [(2, 3), (5, 3), (7, 1), (31, 1), (163, 1), (197, 1)]),
  (522, 1450, [(2, 1), (3, 2), (29, 1)], [(2, 4), (13, 1), (17, 1), (29, 3), (37, 1)]),
  (1050, 924, [(2, 1), (3, 1), (5, 2), (7, 1)], [(2, 3), (3, 3), (7, 3), (13, 1), (43, 1), (47, 1)]),
  (1482, 494, [(2, 1), (3, 1), (13, 1), (19, 1)], [(2, 5), (7, 1), (13, 3), (19, 3)]),
  (1032, 946, [(2, 3), (3, 1), (43, 1)], [(2, 3), (7, 1), (19, 1), (23, 1), (43, 3)]),
  (660, 1320, [(2, 2), (3, 1), (5, 1), (11, 1)], [(2, 6), (3, 5), (5, 3), (11, 3)]),
  (348, 1634, [(2, 2), (3, 1), (29, 1)], [(2, 3), (13, 1), (79, 1), (541, 1), (991, 1)]),
  (1488, 496, [(2, 4), (3, 1), (31, 1)], [(2, 14), (7, 1), (31, 3)]),
  (18, 1968, [(2, 1), (3, 2)], [(2, 3), (3, 3), (19, 1), (31, 1), (181, 1), (331, 1)]),
  (462, 1526, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 4), (7, 4), (13, 1), (71, 1), (103, 1)]),
  (4, 1986, [(2, 2)], [(2, 3), (5, 1), (7, 3), (19, 1), (151, 1), (199, 1)]),
  (462, 1530, [(2, 1), (3, 1), (7, 1), (11, 1)], [(2, 5), (3, 3), (19, 1), (37, 1), (73, 1), (83, 1)]),
  (108, 1886, [(2, 2), (3, 3)], [(2, 3), (13, 1), (163, 1), (397, 1), (997, 1)]),
  (4, 1992, [(2, 2)], [(2, 6), (13, 1), (79, 1), (241, 1), (499, 1)]),
  (522, 1476, [(2, 1), (3, 2), (29, 1)], [(2, 3), (3, 8), (7, 1), (13, 1), (19, 1), (37, 1)]),
  (1050, 950, [(2, 1), (3, 1), (5, 2), (7, 1)], [(2, 6), (5, 7), (13, 1), (31, 1)])
]

private lemma wits39_ok : checkWitSpan 978 wits39 = true := by rfl

private lemma wits39_len : wits39.length = 23 := by rfl

private lemma group0_ok : ∀ n : ℕ, 3 ≤ n → n < 253 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 28
  · exact checkWitSpan_sound 3 wits0 wits0_ok n (by omega) (by rw [wits0_len]; omega)
  by_cases h1 : n < 53
  · exact checkWitSpan_sound 28 wits1 wits1_ok n (by omega) (by rw [wits1_len]; omega)
  by_cases h2 : n < 78
  · exact checkWitSpan_sound 53 wits2 wits2_ok n (by omega) (by rw [wits2_len]; omega)
  by_cases h3 : n < 103
  · exact checkWitSpan_sound 78 wits3 wits3_ok n (by omega) (by rw [wits3_len]; omega)
  by_cases h4 : n < 128
  · exact checkWitSpan_sound 103 wits4 wits4_ok n (by omega) (by rw [wits4_len]; omega)
  by_cases h5 : n < 153
  · exact checkWitSpan_sound 128 wits5 wits5_ok n (by omega) (by rw [wits5_len]; omega)
  by_cases h6 : n < 178
  · exact checkWitSpan_sound 153 wits6 wits6_ok n (by omega) (by rw [wits6_len]; omega)
  by_cases h7 : n < 203
  · exact checkWitSpan_sound 178 wits7 wits7_ok n (by omega) (by rw [wits7_len]; omega)
  by_cases h8 : n < 228
  · exact checkWitSpan_sound 203 wits8 wits8_ok n (by omega) (by rw [wits8_len]; omega)
  exact checkWitSpan_sound 228 wits9 wits9_ok n (by omega) (by rw [wits9_len]; omega)

private lemma group1_ok : ∀ n : ℕ, 253 ≤ n → n < 503 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 278
  · exact checkWitSpan_sound 253 wits10 wits10_ok n (by omega) (by rw [wits10_len]; omega)
  by_cases h1 : n < 303
  · exact checkWitSpan_sound 278 wits11 wits11_ok n (by omega) (by rw [wits11_len]; omega)
  by_cases h2 : n < 328
  · exact checkWitSpan_sound 303 wits12 wits12_ok n (by omega) (by rw [wits12_len]; omega)
  by_cases h3 : n < 353
  · exact checkWitSpan_sound 328 wits13 wits13_ok n (by omega) (by rw [wits13_len]; omega)
  by_cases h4 : n < 378
  · exact checkWitSpan_sound 353 wits14 wits14_ok n (by omega) (by rw [wits14_len]; omega)
  by_cases h5 : n < 403
  · exact checkWitSpan_sound 378 wits15 wits15_ok n (by omega) (by rw [wits15_len]; omega)
  by_cases h6 : n < 428
  · exact checkWitSpan_sound 403 wits16 wits16_ok n (by omega) (by rw [wits16_len]; omega)
  by_cases h7 : n < 453
  · exact checkWitSpan_sound 428 wits17 wits17_ok n (by omega) (by rw [wits17_len]; omega)
  by_cases h8 : n < 478
  · exact checkWitSpan_sound 453 wits18 wits18_ok n (by omega) (by rw [wits18_len]; omega)
  exact checkWitSpan_sound 478 wits19 wits19_ok n (by omega) (by rw [wits19_len]; omega)

private lemma group2_ok : ∀ n : ℕ, 503 ≤ n → n < 753 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 528
  · exact checkWitSpan_sound 503 wits20 wits20_ok n (by omega) (by rw [wits20_len]; omega)
  by_cases h1 : n < 553
  · exact checkWitSpan_sound 528 wits21 wits21_ok n (by omega) (by rw [wits21_len]; omega)
  by_cases h2 : n < 578
  · exact checkWitSpan_sound 553 wits22 wits22_ok n (by omega) (by rw [wits22_len]; omega)
  by_cases h3 : n < 603
  · exact checkWitSpan_sound 578 wits23 wits23_ok n (by omega) (by rw [wits23_len]; omega)
  by_cases h4 : n < 628
  · exact checkWitSpan_sound 603 wits24 wits24_ok n (by omega) (by rw [wits24_len]; omega)
  by_cases h5 : n < 653
  · exact checkWitSpan_sound 628 wits25 wits25_ok n (by omega) (by rw [wits25_len]; omega)
  by_cases h6 : n < 678
  · exact checkWitSpan_sound 653 wits26 wits26_ok n (by omega) (by rw [wits26_len]; omega)
  by_cases h7 : n < 703
  · exact checkWitSpan_sound 678 wits27 wits27_ok n (by omega) (by rw [wits27_len]; omega)
  by_cases h8 : n < 728
  · exact checkWitSpan_sound 703 wits28 wits28_ok n (by omega) (by rw [wits28_len]; omega)
  exact checkWitSpan_sound 728 wits29 wits29_ok n (by omega) (by rw [wits29_len]; omega)

private lemma group3_ok : ∀ n : ℕ, 753 ≤ n → n < 1001 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 778
  · exact checkWitSpan_sound 753 wits30 wits30_ok n (by omega) (by rw [wits30_len]; omega)
  by_cases h1 : n < 803
  · exact checkWitSpan_sound 778 wits31 wits31_ok n (by omega) (by rw [wits31_len]; omega)
  by_cases h2 : n < 828
  · exact checkWitSpan_sound 803 wits32 wits32_ok n (by omega) (by rw [wits32_len]; omega)
  by_cases h3 : n < 853
  · exact checkWitSpan_sound 828 wits33 wits33_ok n (by omega) (by rw [wits33_len]; omega)
  by_cases h4 : n < 878
  · exact checkWitSpan_sound 853 wits34 wits34_ok n (by omega) (by rw [wits34_len]; omega)
  by_cases h5 : n < 903
  · exact checkWitSpan_sound 878 wits35 wits35_ok n (by omega) (by rw [wits35_len]; omega)
  by_cases h6 : n < 928
  · exact checkWitSpan_sound 903 wits36 wits36_ok n (by omega) (by rw [wits36_len]; omega)
  by_cases h7 : n < 953
  · exact checkWitSpan_sound 928 wits37 wits37_ok n (by omega) (by rw [wits37_len]; omega)
  by_cases h8 : n < 978
  · exact checkWitSpan_sound 953 wits38 wits38_ok n (by omega) (by rw [wits38_len]; omega)
  exact checkWitSpan_sound 978 wits39 wits39_ok n (by omega) (by rw [wits39_len]; omega)

end OeisA210533H1

open OeisA210533H1 OMA.S_oeis_a210533 in
/-- Certified proof of `OMA.R_oeis_a210533_R1.H1` (`2 < n ≤ 1000`). -/
theorem OMA.solution : OMA.R_oeis_a210533_R1.H1 := by
  intro n hn2 hn1000
  by_cases hg0 : n < 253
  · exact group0_ok n (by omega) hg0
  by_cases hg1 : n < 503
  · exact group1_ok n (by omega) hg1
  by_cases hg2 : n < 753
  · exact group2_ok n (by omega) hg2
  exact group3_ok n (by omega) (by omega)
