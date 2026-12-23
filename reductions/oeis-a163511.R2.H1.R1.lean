import OMAReductions.R_oeis_a163511_R2
import Mathlib

/-!
Elimination of the 2-adic shift `j` and derivation of the cyclic `mod (2^p - 1)` residue
obstruction for `oeis-a163511.R2.H1`.

1. **Shift elimination**: For every `m > 0` and `k ≥ 0`, `a (2^k * m) = 2^k * a m`. Hence
   `a ((2^j * u)^p) = y^p` forces `2^j ∣ y` and reduces unconditionally to `a (u^p) = y'^p`.
2. **Cyclic `mod (2^p - 1)` obstruction**: In the binary walk defining `a(n)`, the prime
   strictly increases at every `1`-bit (by Bertrand's postulate). If `a(n) = y^p`, every
   internal `0`-run length `z` is divisible by `p` (so `2^z ≡ 1 (mod 2^p - 1)`), while the
   final `0`-run length `z` satisfies `p ∣ z + 1` (so `2^z ≡ 2^(p-1) (mod 2^p - 1)`).
   Consequently, `n` lies in the `p`-cycle generated from `2^(p-1)` by `x ↦ 1 + 2x` modulo
   `2^p - 1`, i.e. `u^p ≡ cRes p r (mod 2^p - 1)` for some `r < p`, where
   `cRes p 0 = 2^(p-1)` and `cRes p r = 3 * 2^(r-1) - 1` for `1 ≤ r < p`.
3. **Branch split**: For `p = 5`, `2^5 - 1 = 31` forces `r = 2` and
   `u % 31 ∈ {7, 14, 19, 25, 28}`. This splits `oeis-a163511.R2.H1` into:
   - `H1`: the quintic case `p = 5` with `j` eliminated and `u % 31 ∈ {7, 14, 19, 25, 28}`.
   - `H2`: odd primes `p ≥ 7` with `j` eliminated and `∃ r < p, u^p % (2^p - 1) = cRes p r % (2^p - 1)`.
-/

namespace OMA.R_oeis_a163511_R2_H1_R1

open OMA.S_oeis_a163511

/-- The `r`-th residue class modulo `2^p - 1` in the `x ↦ 1 + 2x` orbit of `2^(p-1)`. -/
private def cRes (p r : ℕ) : ℕ :=
  if r = 0 then 2 ^ (p - 1) else 3 * 2 ^ (r - 1) - 1

private lemma foldl_step_mul (ds : List ℕ) (p t c : ℕ) :
    (ds.foldl step (p, c * t)).1 = (ds.foldl step (p, t)).1 ∧
    (ds.foldl step (p, c * t)).2 = c * (ds.foldl step (p, t)).2 := by
  induction ds generalizing p t with
  | nil => exact ⟨rfl, rfl⟩
  | cons b ds ih =>
    simp only [List.foldl_cons, step]
    split_ifs
    · have h : c * t * p = c * (t * p) := by ring
      rw [h]
      exact ih p (t * p)
    · exact ih (nextP p) t

private lemma foldl_step_zeros (k p t : ℕ) :
    (List.replicate k 0).foldl step (p, t) = (p, t * p ^ k) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    simp only [step, ite_true]
    rw [ih (t * p)]
    congr 1
    ring

private lemma digits_two_pow_mul (k m : ℕ) (hm : 0 < m) :
    Nat.digits 2 (2 ^ k * m) = List.replicate k 0 ++ Nat.digits 2 m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    have hpos : 0 < 2 ^ (k + 1) * m := by positivity
    rw [Nat.digits_def' (by omega : 1 < 2) hpos]
    have hmul : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
    rw [hmul, Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2), ih]

private lemma dropLast_append_nonempty {α : Type*} (l₁ l₂ : List α) (h : l₂ ≠ []) :
    (l₁ ++ l₂).dropLast = l₁ ++ l₂.dropLast := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl h
      | cons b l₂' => simp
    | cons a' l₁' =>
      simp only [List.cons_append, List.dropLast_cons_cons]
      simpa only [List.cons_append] using congrArg (List.cons a) ih

private lemma a_two_pow_mul (k m : ℕ) (hm : 0 < m) :
    a (2 ^ k * m) = 2 ^ k * a m := by
  have hpos : 0 < 2 ^ k * m := by positivity
  unfold a
  rw [if_neg (by omega), if_neg (by omega), digits_two_pow_mul k m hm]
  have hne : Nat.digits 2 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  rw [dropLast_append_nonempty _ _ hne, List.foldl_append, foldl_step_zeros, one_mul]
  have hmul := foldl_step_mul (Nat.digits 2 m).dropLast 2 1 (2 ^ k)
  rw [mul_one] at hmul
  dsimp only
  rw [hmul.1, hmul.2]
  ring

private lemma nextP_spec {q : ℕ} (hq : q.Prime) : q < nextP q ∧ (nextP q).Prime := by
  obtain ⟨r, hr, hqr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
  have hex : ∃ x ∈ List.range (2 * q + 2), decide (q < x ∧ Nat.Prime x) = true := by
    refine ⟨r, List.mem_range.mpr (by omega), ?_⟩
    simp [hqr, hr]
  cases hfind : (List.range (2 * q + 2)).find? (fun x => decide (q < x ∧ Nat.Prime x)) with
  | none =>
    obtain ⟨x, hx, hpx⟩ := hex
    have := List.find?_eq_none.mp hfind x hx
    exact absurd hpx this
  | some p' =>
    have hp' := List.find?_some hfind
    simp only [decide_eq_true_eq] at hp'
    unfold nextP
    rw [hfind]
    exact hp'

private lemma foldl_step_preserves_lt (ds : List ℕ) (q t r : ℕ)
    (hq : q.Prime) (ht : 0 < t) (_hr : r.Prime) (hrq : r < q) :
    ((ds.foldl step (q, t)).2 * (ds.foldl step (q, t)).1).factorization r = t.factorization r := by
  induction ds generalizing q t with
  | nil =>
    simp only [List.foldl_nil]
    rw [Nat.factorization_mul ht.ne' hq.ne_zero, Finsupp.add_apply, hq.factorization,
      Finsupp.single_eq_of_ne (by omega : r ≠ q), add_zero]
  | cons b ds ih =>
    simp only [List.foldl_cons, step]
    split_ifs
    · have h := ih q (t * q) hq (Nat.mul_pos ht hq.pos) hrq
      rw [Nat.factorization_mul ht.ne' hq.ne_zero, Finsupp.add_apply, hq.factorization,
        Finsupp.single_eq_of_ne (by omega : r ≠ q), add_zero] at h
      exact h
    · obtain ⟨hlt, hnp⟩ := nextP_spec hq
      exact ih (nextP q) t hnp ht (lt_trans hrq hlt)

private lemma cRes_step {p r : ℕ} (hp : 2 ≤ p) (hr : r < p) :
    (1 + 2 * cRes p r) % (2 ^ p - 1) = cRes p ((r + 1) % p) % (2 ^ p - 1) := by
  by_cases hr0 : r = 0
  · subst hr0
    have h1lt : 1 < p := by omega
    rw [Nat.mod_eq_of_lt h1lt]
    simp only [cRes, ite_true, Nat.one_ne_zero, ite_false, Nat.sub_self, pow_zero, mul_one]
    have h2p : 1 + 2 * 2 ^ (p - 1) = (2 ^ p - 1) + 2 := by
      have : 2 * 2 ^ (p - 1) = 2 ^ p := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hge : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by omega)
      omega
    rw [h2p, Nat.add_mod_left]
  · by_cases hlast : r + 1 = p
    · rw [hlast, Nat.mod_self]
      simp only [cRes, hr0, ite_false, ite_true]
      have hge1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
      have hgep : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by omega)
      have heq : 1 + 2 * (3 * 2 ^ (r - 1) - 1) = (2 ^ p - 1) + 2 ^ (p - 1) := by
        have h1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have h2 : 2 ^ p = 2 * 2 ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have h3 : r = p - 1 := by omega
        have h4 : 2 ^ (p - 1) = 2 * 2 ^ (r - 1) := by rw [← h3, h1]
        have h5 : 2 ^ p = 4 * 2 ^ (r - 1) := by rw [h2, h4]; ring
        omega
      rw [heq, Nat.add_mod_left]
    · have hlt : r + 1 < p := by omega
      rw [Nat.mod_eq_of_lt hlt]
      simp only [cRes, hr0, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have hge1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
      have h1 : 2 * 2 ^ (r - 1) = 2 ^ r := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have heq : 1 + 2 * (3 * 2 ^ (r - 1) - 1) = 3 * 2 ^ r - 1 := by omega
      rw [heq]

private lemma two_pow_mod_mersenne {p z : ℕ} (_hp : 2 ≤ p) :
    2 ^ z % (2 ^ p - 1) = 2 ^ (z % p) % (2 ^ p - 1) := by
  have h2p : 2 ^ p % (2 ^ p - 1) = 1 % (2 ^ p - 1) := by
    have hge : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by omega)
    have h1 : 2 ^ p = (2 ^ p - 1) + 1 := by omega
    conv_lhs => rw [h1]
    exact Nat.add_mod_left (2 ^ p - 1) 1
  have hdiv := Nat.div_add_mod z p
  conv_lhs => rw [← hdiv, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, h2p, ← Nat.pow_mod, one_pow, ← Nat.mul_mod, one_mul]

private lemma list_split_zeros (ds : List ℕ) (hbin : ∀ b ∈ ds, b = 0 ∨ b = 1) :
    (∃ z, ds = List.replicate z 0) ∨
    (∃ z rest, ds = List.replicate z 0 ++ 1 :: rest ∧ (∀ b ∈ rest, b = 0 ∨ b = 1)) := by
  induction ds with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons b ds ih =>
    have hb := hbin b (by simp)
    have hrest : ∀ x ∈ ds, x = 0 ∨ x = 1 := fun x hx => hbin x (by simp [hx])
    rcases hb with rfl | rfl
    · rcases ih hrest with ⟨z, rfl⟩ | ⟨z, rest, rfl, hr⟩
      · exact Or.inl ⟨z + 1, by simp [List.replicate_succ]⟩
      · exact Or.inr ⟨z + 1, rest, by simp [List.replicate_succ], hr⟩
    · exact Or.inr ⟨0, ds, by simp, hrest⟩

private lemma ofDigits_zeros_append (z : ℕ) (l : List ℕ) :
    Nat.ofDigits 2 (List.replicate z 0 ++ l) = 2 ^ z * Nat.ofDigits 2 l := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons, ih]
    ring

private lemma walk_mod_mersenne (p : ℕ) (hp : p.Prime) :
    ∀ (N : ℕ) (ds : List ℕ), ds.length ≤ N →
      (∀ b ∈ ds, b = 0 ∨ b = 1) →
      ∀ (q t : ℕ), q.Prime → 0 < t →
        (∀ r, r.Prime → r ∣ t → r < q) →
        (∀ r, r.Prime → p ∣ ((ds.foldl step (q, t)).2 * (ds.foldl step (q, t)).1).factorization r) →
        ∃ r < p, Nat.ofDigits 2 (ds ++ [1]) % (2 ^ p - 1) = cRes p r % (2 ^ p - 1) := by
  intro N
  induction N with
  | zero =>
    intro ds hlen _ q t hq ht hdom hdiv
    have hnil : ds = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have hq_not_dvd : ¬ q ∣ t := by
      intro hd
      exact lt_irrefl q (hdom q hq hd)
    have htf : t.factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hq_not_dvd
    have h1 : ((List.foldl step (q, t) []).2 * (List.foldl step (q, t) []).1).factorization q = 1 := by
      simp only [List.foldl_nil]
      rw [Nat.factorization_mul ht.ne' hq.ne_zero, Finsupp.add_apply, htf,
        hq.factorization_self, zero_add]
    have hp1 := hdiv q hq
    rw [h1] at hp1
    exact absurd (Nat.le_of_dvd (by omega) hp1) (by have := hp.two_le; omega)
  | succ N ih =>
    intro ds hlen hbin q t hq ht hdom hdiv
    have hq_not_dvd : ¬ q ∣ t := fun hd => lt_irrefl q (hdom q hq hd)
    have htf : t.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_not_dvd
    rcases list_split_zeros ds hbin with ⟨z, rfl⟩ | ⟨z, rest, rfl, hrest⟩
    · have hfold : (List.replicate z 0).foldl step (q, t) = (q, t * q ^ z) :=
        foldl_step_zeros z q t
      have hfac : ((t * q ^ z) * q).factorization q = z + 1 := by
        have hpos : t * q ^ z ≠ 0 := (Nat.mul_pos ht (pow_pos hq.pos z)).ne'
        rw [Nat.factorization_mul hpos hq.ne_zero, Nat.factorization_mul ht.ne' (pow_ne_zero z hq.ne_zero),
          Nat.factorization_pow, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
          smul_eq_mul, htf, hq.factorization_self]
        omega
      have hpz : p ∣ z + 1 := by
        have := hdiv q hq
        rw [hfold] at this
        simpa [hfac] using this
      have hmod : z % p = p - 1 := by
        obtain ⟨k, hk⟩ := hpz
        have hkpos : 1 ≤ k := by
          by_contra! h0
          have : k = 0 := by omega
          rw [this, mul_zero] at hk; omega
        have hz : z = p * (k - 1) + (p - 1) := by
          have hp2 := hp.two_le
          have hpk : p * k = p * (k - 1) + p := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.mul_succ]
          omega
        rw [hz, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := hp.two_le; omega)]
      refine ⟨0, hp.pos, ?_⟩
      rw [ofDigits_zeros_append, Nat.ofDigits_singleton, mul_one, two_pow_mod_mersenne hp.two_le, hmod]
      simp [cRes]
    · have hfold : (List.replicate z 0 ++ 1 :: rest).foldl step (q, t) =
          rest.foldl step (nextP q, t * q ^ z) := by
        rw [List.foldl_append, foldl_step_zeros, List.foldl_cons]
        simp [step]
      obtain ⟨hlt, hnp⟩ := nextP_spec hq
      have htz_pos : 0 < t * q ^ z := Nat.mul_pos ht (pow_pos hq.pos z)
      have hpres := foldl_step_preserves_lt rest (nextP q) (t * q ^ z) q hnp htz_pos hq hlt
      have hfac_tz : (t * q ^ z).factorization q = z := by
        rw [Nat.factorization_mul ht.ne' (pow_ne_zero z hq.ne_zero), Nat.factorization_pow,
          Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, htf, hq.factorization_self, zero_add, mul_one]
      have hpz : p ∣ z := by
        have := hdiv q hq
        rw [hfold, hpres, hfac_tz] at this
        exact this
      have hdom' : ∀ r, r.Prime → r ∣ t * q ^ z → r < nextP q := by
        intro r hr hrd
        rcases hr.dvd_mul.mp hrd with h1 | h2
        · exact lt_trans (hdom r hr h1) hlt
        · have hreq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h2)
          rw [hreq]; exact hlt
      have hdiv' : ∀ r, r.Prime → p ∣
          ((rest.foldl step (nextP q, t * q ^ z)).2 *
           (rest.foldl step (nextP q, t * q ^ z)).1).factorization r := by
        intro r hr
        have := hdiv r hr
        rwa [hfold] at this
      have hrest_len : rest.length ≤ N := by
        simp only [List.length_append, List.length_replicate, List.length_cons] at hlen
        omega
      obtain ⟨r, hrp, hrmod⟩ := ih rest hrest_len hrest (nextP q) (t * q ^ z) hnp htz_pos hdom' hdiv'
      refine ⟨(r + 1) % p, Nat.mod_lt _ hp.pos, ?_⟩
      rw [List.append_assoc, ofDigits_zeros_append, List.cons_append, Nat.ofDigits_cons]
      have h2z : 2 ^ z % (2 ^ p - 1) = 1 % (2 ^ p - 1) := by
        rw [two_pow_mod_mersenne hp.two_le, Nat.mod_eq_zero_of_dvd hpz, pow_zero]
      rw [Nat.mul_mod, h2z, ← Nat.mul_mod, one_mul, Nat.add_mod, Nat.mul_mod 2, hrmod,
        ← Nat.mul_mod 2, ← Nat.add_mod, cRes_step hp.two_le hrp]

private lemma a_pow_mod_mersenne {p n y : ℕ} (hp : p.Prime) (hn : 0 < n) (heq : a n = y ^ p) :
    ∃ r < p, n % (2 ^ p - 1) = cRes p r % (2 ^ p - 1) := by
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at heq
    unfold a at heq
    rw [if_neg (by omega)] at heq
    have hpos : 0 < ((Nat.digits 2 n).dropLast.foldl step (2, 1)).2 *
        ((Nat.digits 2 n).dropLast.foldl step (2, 1)).1 := by
      have hstep : ∀ (l : List ℕ) (q t : ℕ), q.Prime → 0 < t →
          (l.foldl step (q, t)).1.Prime ∧ 0 < (l.foldl step (q, t)).2 := by
        intro l
        induction l with
        | nil => intro q t hq ht; exact ⟨hq, ht⟩
        | cons b l ih =>
          intro q t hq ht
          simp only [List.foldl_cons, step]
          split_ifs
          · exact ih q (t * q) hq (Nat.mul_pos ht hq.pos)
          · exact ih (nextP q) t (nextP_spec hq).2 ht
      have hs := hstep (Nat.digits 2 n).dropLast 2 1 Nat.prime_two (by omega)
      exact Nat.mul_pos hs.2 hs.1.pos
    exact absurd heq (Nat.ne_of_gt hpos)
  have ha_eq : ((Nat.digits 2 n).dropLast.foldl step (2, 1)).2 *
      ((Nat.digits 2 n).dropLast.foldl step (2, 1)).1 = y ^ p := by
    unfold a at heq
    rwa [if_neg (by omega)] at heq
  have hdiv : ∀ r, r.Prime → p ∣
      (((Nat.digits 2 n).dropLast.foldl step (2, 1)).2 *
       ((Nat.digits 2 n).dropLast.foldl step (2, 1)).1).factorization r := by
    intro r _
    rw [ha_eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right p _
  have hbin : ∀ b ∈ (Nat.digits 2 n).dropLast, b = 0 ∨ b = 1 := by
    intro b hb
    have hmem : b ∈ Nat.digits 2 n := List.dropLast_subset _ hb
    have hlt := Nat.digits_lt_base (by omega : 1 < 2) hmem
    omega
  have hdom : ∀ r, r.Prime → r ∣ 1 → r < 2 := by
    intro r hr hd
    exact absurd (Nat.dvd_one.mp hd) hr.ne_one
  obtain ⟨r, hrp, hmod⟩ := walk_mod_mersenne p hp (Nat.digits 2 n).dropLast.length
    (Nat.digits 2 n).dropLast (le_refl _) hbin 2 1 Nat.prime_two (by omega) hdom hdiv
  have hne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast : (Nat.digits 2 n).getLast hne = 1 := by
    have hlt := Nat.digits_lt_base (by omega : 1 < 2) (List.getLast_mem hne)
    have hnz := Nat.getLast_digit_ne_zero 2 (by omega : n ≠ 0)
    omega
  have hrecon : (Nat.digits 2 n).dropLast ++ [1] = Nat.digits 2 n := by
    rw [← hlast]
    exact List.dropLast_append_getLast hne
  rw [hrecon, Nat.ofDigits_digits] at hmod
  exact ⟨r, hrp, hmod⟩

private lemma mod31_quintic (u : ℕ)
    (h : ∃ r < 5, u ^ 5 % 31 = cRes 5 r % 31) :
    u % 31 = 7 ∨ u % 31 = 14 ∨ u % 31 = 19 ∨ u % 31 = 25 ∨ u % 31 = 28 := by
  have hfin : ∀ a : Fin 31, (∃ r : Fin 5, a.val ^ 5 % 31 = cRes 5 r.val % 31) →
      a.val = 7 ∨ a.val = 14 ∨ a.val = 19 ∨ a.val = 25 ∨ a.val = 28 := by
    decide
  obtain ⟨r, hr5, hmod⟩ := h
  have hpow : (u % 31) ^ 5 % 31 = u ^ 5 % 31 := (Nat.pow_mod u 5 31).symm
  exact hfin ⟨u % 31, Nat.mod_lt u (by omega)⟩ ⟨⟨r, hr5⟩, hpow.trans hmod⟩

/-- Quintic branch (`p = 5`) with `j` eliminated and `u mod 31` restricted to the five
surviving residue classes. -/
def H1 : Prop :=
  ∀ u y : ℕ, 3 ≤ u → Odd u →
    (u % 31 = 7 ∨ u % 31 = 14 ∨ u % 31 = 19 ∨ u % 31 = 25 ∨ u % 31 = 28) →
    (∀ s w : ℕ, 2 ≤ s → u + 1 ≠ 2 ^ s * (16 * w + 1)) →
    (∀ s : ℕ, 2 ≤ s → u ≠ 2 ^ s + 1) →
    (∀ s v : ℕ, 1 ≤ s → Odd v → u = 2 ^ s * v + 1 → 5 ∣ s - 1) →
    a (u ^ 5) ≠ y ^ 5

/-- Higher odd prime branch (`p ≥ 7`) with `j` eliminated and the `mod (2^p - 1)` `p`-th power
residue obstruction attached. -/
def H2 : Prop :=
  ∀ p u y : ℕ, p.Prime → 7 ≤ p → 3 ≤ u → Odd u →
    (∃ r < p, u ^ p % (2 ^ p - 1) = (if r = 0 then 2 ^ (p - 1) else 3 * 2 ^ (r - 1) - 1) % (2 ^ p - 1)) →
    (∀ s w : ℕ, 2 ≤ s → u + 1 ≠ 2 ^ s * (2 ^ (p - 1) * w + 1)) →
    (∀ s : ℕ, 2 ≤ s → u ≠ 2 ^ s + 1) →
    (∀ s v : ℕ, 1 ≤ s → Odd v → u = 2 ^ s * v + 1 → p ∣ s - 1) →
    a (u ^ p) ≠ y ^ p

theorem main : H1 → H2 → OMA.R_oeis_a163511_R2.H1 := by
  intro h1 h2 p u j y hp hp5 hu3 huodd hm hf hg heq
  have hup_pos : 0 < u ^ p := pow_pos (by omega) p
  have hmul_eq : (2 ^ j * u) ^ p = 2 ^ (j * p) * u ^ p := by
    rw [mul_pow, ← pow_mul]
  rw [hmul_eq, a_two_pow_mul (j * p) (u ^ p) hup_pos] at heq
  have hdvd_pow : (2 ^ j) ^ p ∣ y ^ p := by
    rw [← pow_mul]
    exact ⟨a (u ^ p), heq.symm⟩
  have hdvd : 2 ^ j ∣ y := (Nat.pow_dvd_pow_iff hp.ne_zero).mp hdvd_pow
  obtain ⟨y', rfl⟩ := hdvd
  rw [mul_pow, ← pow_mul] at heq
  have ha_eq : a (u ^ p) = y' ^ p :=
    Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < 2) (j * p)) heq
  have hmod := a_pow_mod_mersenne hp hup_pos ha_eq
  by_cases hp_eq5 : p = 5
  · subst hp_eq5
    have h31 : ∃ r < 5, u ^ 5 % 31 = cRes 5 r % 31 := by
      simpa using hmod
    exact h1 u y' hu3 huodd (mod31_quintic u h31) hm hf hg ha_eq
  · have hp7 : 7 ≤ p := by
      have hodd := hp.odd_of_ne_two (by omega)
      obtain ⟨t, ht⟩ := hodd
      omega
    exact h2 p u y' hp hp7 hu3 huodd hmod hm hf hg ha_eq

end OMA.R_oeis_a163511_R2_H1_R1
