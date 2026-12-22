import OMAReductions.R_oeis_a393131_R1
import Mathlib

/-!
# Step `oeis-a393131.R1.H3`: Euler liar index of `p * q`

For distinct odd primes `p < q` with `g = gcd (p - 1) (q - 1) = 2h`, write `p - 1 = 2hu`,
`q - 1 = 2hv` (`u, v` coprime). Via CRT and generators `γ` of `(ZMod p)ˣ`, `η` of `(ZMod q)ˣ`,
a unit `r ↔ (γ^i, η^j)` passes `r ^ n ≡ J(r)` iff `2u ∣ vi - uj` and `2v ∣ vi - uj`, i.e.
`i = u(2a+c)`, `j = v(2b+c)` with `a, b < h`, `c < 2`. So `2h²` liars out of `(p-1)(q-1)`,
and the index is `2uv = 2(p-1)(q-1)/g²`.
-/

namespace A393131H3

lemma gen (p : ℕ) [Fact p.Prime] : ∃ γ : (ZMod p)ˣ, orderOf γ = p - 1 ∧
    ∀ x : (ZMod p)ˣ, ∃ i < p - 1, γ ^ i = x := by
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have ho : orderOf γ = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card, ZMod.card_units]
  refine ⟨γ, ho, fun x => ?_⟩
  obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.mpr (hγ x) : x ∈ Submonoid.powers γ)
  refine ⟨k % orderOf γ, ?_, ?_⟩
  · rw [← ho]; exact Nat.mod_lt _ (orderOf_pos γ)
  · rw [pow_mod_orderOf]; exact hk

lemma neg_one (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (γ : (ZMod p)ˣ) (hγ : orderOf γ = p - 1) :
    ((γ ^ (p / 2) : (ZMod p)ˣ) : ZMod p) = -1 := by
  have h2 := hp.out.two_le
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have hsq : ((γ ^ (p / 2) : (ZMod p)ˣ) : ZMod p) * ((γ ^ (p / 2) : (ZMod p)ˣ) : ZMod p) = 1 := by
    rw [← Units.val_mul, ← pow_add, show p / 2 + p / 2 = orderOf γ by omega, pow_orderOf_eq_one]
    rfl
  rcases mul_self_eq_one_iff.mp hsq with h | h
  · exfalso
    have : γ ^ (p / 2) = 1 := Units.ext h
    exact pow_ne_one_of_lt_orderOf (by omega) (by omega) this
  · exact h

lemma factor (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (γ : (ZMod p)ˣ) (hγ : orderOf γ = p - 1)
    (i r : ℕ) (hr : (r : ZMod p) = ((γ ^ i : (ZMod p)ˣ) : ZMod p)) :
    (if (List.range p).any (fun x => (x * x) % p == r % p) then (1 : ℤ) else -1) = (-1) ^ i := by
  have hpm : p - 1 = 2 * (p / 2) := by
    have h2 := hp.out.two_le
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
    omega
  have h2 := hp.out.two_le
  have hsq : (List.range p).any (fun x => (x * x) % p == r % p) = true ↔ Even i := by
    rw [List.any_eq_true]
    simp only [List.mem_range, beq_iff_eq]
    have hne : (r : ZMod p) ≠ 0 := by rw [hr]; exact Units.ne_zero _
    have e1 : (∃ x, x < p ∧ x * x % p = r % p) ↔ IsSquare (r : ZMod p) := by
      constructor
      · rintro ⟨x, -, hx⟩
        refine ⟨x, ?_⟩
        rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
        exact hx.symm
      · rintro ⟨c, hc⟩
        refine ⟨c.val, ZMod.val_lt c, ?_⟩
        have : ((c.val * c.val : ℕ) : ZMod p) = r := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, hc]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp this
    rw [e1, ZMod.euler_criterion p hne, hr, ← Units.val_pow_eq_pow_val, ← pow_mul,
      Units.val_eq_one, ← orderOf_dvd_iff_pow_eq_one, hγ]
    rw [hpm, Nat.mul_dvd_mul_iff_right (by omega),
      even_iff_two_dvd]
  by_cases hi : Even i
  · rw [if_pos (hsq.mpr hi), hi.neg_one_pow]
  · rw [if_neg (fun h => hi (hsq.mp h)), (Nat.not_even_iff_odd.mp hi).neg_one_pow]


lemma cond_iff (h u v i j : ℕ) (hh : 0 < h) :
    (i * (2 * h * h * u * v + h * u + h * v) ≡ (h * u) * (i + j) [MOD 2 * h * u] ∧
      j * (2 * h * h * u * v + h * u + h * v) ≡ (h * v) * (i + j) [MOD 2 * h * v]) ↔
    ((2 * u : ℤ) ∣ v * i - u * j ∧ (2 * v : ℤ) ∣ v * i - u * j) := by
  rw [Nat.modEq_iff_dvd, Nat.modEq_iff_dvd]
  push_cast
  have hh' : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  have e1 : (h : ℤ) * u * (i + j) - i * (2 * h * h * u * v + h * u + h * v) =
      h * (-((v : ℤ) * i - u * j)) + (2 * h * u) * (-(h * v * i)) := by ring
  have e2 : (h : ℤ) * v * (i + j) - j * (2 * h * h * u * v + h * u + h * v) =
      h * ((v : ℤ) * i - u * j) + (2 * h * v) * (-(h * u * j)) := by ring
  rw [e1, e2, dvd_add_left (dvd_mul_right _ _), dvd_add_left (dvd_mul_right _ _),
    show (2 * h * u : ℤ) = h * (2 * u) by ring, show (2 * h * v : ℤ) = h * (2 * v) by ring,
    mul_dvd_mul_iff_left hh', mul_dvd_mul_iff_left hh', dvd_neg]

lemma count (h u v : ℕ) (hh : 0 < h) (hu : 0 < u) (hv : 0 < v) (cop : u.Coprime v) :
    ((Finset.range (2 * h * u) ×ˢ Finset.range (2 * h * v)).filter (fun ij : ℕ × ℕ =>
      ij.1 * (2 * h * h * u * v + h * u + h * v) ≡ (h * u) * (ij.1 + ij.2) [MOD 2 * h * u] ∧
      ij.2 * (2 * h * h * u * v + h * u + h * v) ≡ (h * v) * (ij.1 + ij.2) [MOD 2 * h * v])).card
      = 2 * (h * h) := by
  have hsrc : (Finset.range h ×ˢ Finset.range h ×ˢ Finset.range 2).card = 2 * (h * h) := by
    simp only [Finset.card_product, Finset.card_range]; ring
  rw [← hsrc]
  symm
  apply Finset.card_bij (fun (x : ℕ × ℕ × ℕ) _ => (u * (2 * x.1 + x.2.2), v * (2 * x.2.1 + x.2.2)))
  · rintro ⟨a, b, c⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    rw [cond_iff _ _ _ _ _ hh]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have : 2 * a + c < 2 * h := by omega
      calc u * (2 * a + c) < u * (2 * h) := Nat.mul_lt_mul_of_pos_left this hu
        _ = 2 * h * u := by ring
    · have : 2 * b + c < 2 * h := by omega
      calc v * (2 * b + c) < v * (2 * h) := Nat.mul_lt_mul_of_pos_left this hv
        _ = 2 * h * v := by ring
    · exact ⟨v * ((a : ℤ) - b), by push_cast; ring⟩
    · exact ⟨u * ((a : ℤ) - b), by push_cast; ring⟩
  · rintro ⟨a, b, c⟩ hx ⟨a', b', c'⟩ hx' he
    simp only [Finset.mem_product, Finset.mem_range] at hx hx'
    simp only [Prod.mk.injEq] at he
    have h1 := Nat.eq_of_mul_eq_mul_left hu he.1
    have h2 := Nat.eq_of_mul_eq_mul_left hv he.2
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
    obtain ⟨⟨hi, hj⟩, hc⟩ := hij
    rw [cond_iff _ _ _ _ _ hh] at hc
    obtain ⟨hc1, hc2⟩ := hc
    have hui : u ∣ i := by
      have : (u : ℤ) ∣ v * i := by
        have h1 : (u : ℤ) ∣ v * i - u * j := (Dvd.intro_left 2 rfl).trans hc1
        have h2 : (u : ℤ) ∣ u * j := dvd_mul_right _ _
        simpa using dvd_add h1 h2
      exact cop.dvd_of_dvd_mul_left (by exact_mod_cast this)
    have hvj : v ∣ j := by
      have : (v : ℤ) ∣ u * j := by
        have h1 : (v : ℤ) ∣ v * i - u * j := (Dvd.intro_left 2 rfl).trans hc2
        have h2 : (v : ℤ) ∣ v * i := dvd_mul_right _ _
        have := dvd_sub h2 h1
        simpa using this
      exact cop.symm.dvd_of_dvd_mul_left (by exact_mod_cast this)
    obtain ⟨i', rfl⟩ := hui
    obtain ⟨j', rfl⟩ := hvj
    have hu' : (u : ℤ) ≠ 0 := by exact_mod_cast hu.ne'
    have hv' : (v : ℤ) ≠ 0 := by exact_mod_cast hv.ne'
    have e : (v : ℤ) * ((u * i' : ℕ) : ℤ) - u * ((v * j' : ℕ) : ℤ) = u * (v * ((i' : ℤ) - j')) := by
      push_cast; ring
    have e' : (u : ℤ) * (v * ((i' : ℤ) - j')) = v * (u * ((i' : ℤ) - j')) := by ring
    rw [e, show (2 * u : ℤ) = u * 2 by ring, mul_dvd_mul_iff_left hu'] at hc1
    rw [e, e', show (2 * v : ℤ) = v * 2 by ring, mul_dvd_mul_iff_left hv'] at hc2
    have hpar : (2 : ℤ) ∣ (i' : ℤ) - j' := by
      rcases Nat.even_or_odd u with heu | hou
      · rcases Nat.even_or_odd v with hev | hov
        · exfalso
          have h2 : 2 ∣ Nat.gcd u v := Nat.dvd_gcd (even_iff_two_dvd.mp heu) (even_iff_two_dvd.mp hev)
          rw [cop] at h2; omega
        · have hov' : Odd (v : ℤ) := by exact_mod_cast hov
          rcases Int.even_mul.mp (even_iff_two_dvd.mpr hc1) with h | h
          · exact absurd h (Int.not_even_iff_odd.mpr hov')
          · exact even_iff_two_dvd.mp h
      · have hou' : Odd (u : ℤ) := by exact_mod_cast hou
        rcases Int.even_mul.mp (even_iff_two_dvd.mpr hc2) with h | h
        · exact absurd h (Int.not_even_iff_odd.mpr hou')
        · exact even_iff_two_dvd.mp h
    have hi' : i' < 2 * h := by
      have : u * i' < u * (2 * h) := by rw [show u * (2 * h) = 2 * h * u by ring]; exact hi
      exact Nat.lt_of_mul_lt_mul_left this
    have hj' : j' < 2 * h := by
      have : v * j' < v * (2 * h) := by rw [show v * (2 * h) = 2 * h * v by ring]; exact hj
      exact Nat.lt_of_mul_lt_mul_left this
    refine ⟨(i' / 2, j' / 2, i' % 2), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]; omega
    · simp only [Prod.mk.injEq]
      constructor
      · congr 1; omega
      · congr 1; omega


lemma cond (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (γ : (ZMod p)ˣ) (hγ : orderOf γ = p - 1)
    (i r n k : ℕ) (hr : (r : ZMod p) = ((γ ^ i : (ZMod p)ˣ) : ZMod p)) :
    ((((r : ℤ) ^ n : ℤ) : ZMod p) = ((((-1 : ℤ) ^ k : ℤ)) : ZMod p)) ↔
      i * n ≡ (p / 2) * k [MOD p - 1] := by
  push_cast
  rw [hr, ← neg_one p hp2 γ hγ, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← pow_mul, ← pow_mul, Units.val_inj, pow_eq_pow_iff_modEq, hγ]

open OMA.S_oeis_a393131 in
theorem main_h3 : OMA.R_oeis_a393131_R1.H3 := by
  intro p q hp hq hp2 hpq
  have := Fact.mk hp
  have := Fact.mk hq
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
  obtain ⟨u, v, cop, hu_eq, hv_eq⟩ := Nat.exists_coprime (p - 1) (q - 1)
  obtain ⟨h, hg⟩ : 2 ∣ Nat.gcd (p - 1) (q - 1) :=
    Nat.dvd_gcd (by omega) (by omega)
  rw [hg] at hu_eq hv_eq ⊢
  have hpu : p - 1 = 2 * h * u := by rw [hu_eq]; ring
  have hqv : q - 1 = 2 * h * v := by rw [hv_eq]; ring
  have hh : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0] at hpu; omega
    · exact h0
  have hu : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · rw [h0] at hpu; omega
    · exact h0
  have hv : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h0 | h0
    · rw [h0] at hqv; omega
    · exact h0
  have hpB : p / 2 = h * u := by
    have : 2 * h * u = 2 * (h * u) := by ring
    omega
  have hqB : q / 2 = h * v := by
    have : 2 * h * v = 2 * (h * v) := by ring
    omega
  have hp' : p = 2 * h * u + 1 := by omega
  have hq' : q = 2 * h * v + 1 := by omega
  have hpq2 : p * q = 2 * (2 * h * h * u * v + h * u + h * v) + 1 := by rw [hp', hq']; ring
  have hn : (p * q - 1) / 2 = 2 * h * h * u * v + h * u + h * v := by omega
  have hm : 2 * ((p * q - 1) / 2) + 1 = p * q := by omega
  set n := (p * q - 1) / 2 with hn_def
  obtain ⟨γ, hγ, hγs⟩ := gen p
  obtain ⟨η, hη, hηs⟩ := gen q
  -- the key characterisation
  have key : ∀ i j r : ℕ, (r : ZMod p) = ((γ ^ i : (ZMod p)ˣ) : ZMod p) →
      (r : ZMod q) = ((η ^ j : (ZMod q)ˣ) : ZMod q) →
      r.Coprime (p * q) ∧ ((Int.ofNat r ^ n) % ((p * q : ℕ) : ℤ) =
        jacobiOfUnit r (p * q) % ((p * q : ℕ) : ℤ) ↔
        (i * n ≡ (p / 2) * (i + j) [MOD p - 1] ∧ j * n ≡ (q / 2) * (i + j) [MOD q - 1])) := by
    intro i j r hr hr'
    refine ⟨Nat.Coprime.mul_right ((ZMod.isUnit_iff_coprime r p).mp (hr ▸ Units.isUnit _))
      ((ZMod.isUnit_iff_coprime r q).mp (hr' ▸ Units.isUnit _)), ?_⟩
    have hJ : jacobiOfUnit r (p * q) = (-1) ^ (i + j) := by
      unfold jacobiOfUnit
      rw [((Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).map _).prod_eq,
        Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      rw [factor p (by omega) γ hγ i r hr, factor q (by omega) η hη j r hr', pow_add]
    rw [hJ]
    change Int.ModEq _ _ _ ↔ _
    rw [Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop),
      ← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff, Int.ofNat_eq_natCast,
      cond p (by omega) γ hγ i r n (i + j) hr, cond q (by omega) η hη j r n (i + j) hr']
  have hcrt : ∀ i j : ℕ,
      ((Nat.chineseRemainder hcop ((γ ^ i : (ZMod p)ˣ) : ZMod p).val
          ((η ^ j : (ZMod q)ˣ) : ZMod q).val : ℕ) : ZMod p) = ((γ ^ i : (ZMod p)ˣ) : ZMod p) ∧
      ((Nat.chineseRemainder hcop ((γ ^ i : (ZMod p)ˣ) : ZMod p).val
          ((η ^ j : (ZMod q)ˣ) : ZMod q).val : ℕ) : ZMod q) = ((η ^ j : (ZMod q)ˣ) : ZMod q) ∧
      (Nat.chineseRemainder hcop ((γ ^ i : (ZMod p)ˣ) : ZMod p).val
          ((η ^ j : (ZMod q)ˣ) : ZMod q).val : ℕ) < p * q := by
    intro i j
    have hc := (Nat.chineseRemainder hcop ((γ ^ i : (ZMod p)ˣ) : ZMod p).val
          ((η ^ j : (ZMod q)ˣ) : ZMod q).val).2
    refine ⟨?_, ?_, Nat.chineseRemainder_lt_mul _ _ _ hp.ne_zero hq.ne_zero⟩
    · rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hc.1, ZMod.natCast_zmod_val]
    · rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hc.2, ZMod.natCast_zmod_val]
  have hunits : ((Finset.range (p * q)).filter (fun r => Nat.Coprime r (p * q))).card
      = (p - 1) * (q - 1) := by
    rw [← Nat.totient_prime hp, ← Nat.totient_prime hq, ← Nat.totient_mul hcop,
      Nat.totient_eq_card_coprime]
    congr 1
    exact Finset.filter_congr (fun r _ => Nat.coprime_comm)
  have hpass : (((Finset.range (p * q)).filter (fun r => Nat.Coprime r (p * q))).filter
      (fun r => (Int.ofNat r ^ n) % ((p * q : ℕ) : ℤ) =
        jacobiOfUnit r (p * q) % ((p * q : ℕ) : ℤ))).card = 2 * (h * h) := by
    rw [← count h u v hh hu hv cop, ← hpu, ← hqv, ← hn,
      ← hpB, ← hqB]
    symm
    apply Finset.card_bij (fun (ij : ℕ × ℕ) _ => (Nat.chineseRemainder hcop
      ((γ ^ ij.1 : (ZMod p)ˣ) : ZMod p).val ((η ^ ij.2 : (ZMod q)ˣ) : ZMod q).val : ℕ))
    · rintro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij ⊢
      obtain ⟨h1, h2, h3⟩ := hcrt i j
      obtain ⟨hco, hiff⟩ := key i j _ h1 h2
      exact ⟨⟨h3, hco⟩, hiff.mpr hij.2⟩
    · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' he
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij hij'
      obtain ⟨h1, h2, -⟩ := hcrt i j
      obtain ⟨h1', h2', -⟩ := hcrt i' j'
      simp only at he
      rw [he] at h1 h2
      have e1 : γ ^ i = γ ^ i' := Units.ext (h1.symm.trans h1')
      have e2 : η ^ j = η ^ j' := Units.ext (h2.symm.trans h2')
      rw [pow_eq_pow_iff_modEq, hγ] at e1
      rw [pow_eq_pow_iff_modEq, hη] at e2
      have := Nat.ModEq.eq_of_lt_of_lt e1 hij.1.1 hij'.1.1
      have := Nat.ModEq.eq_of_lt_of_lt e2 hij.1.2 hij'.1.2
      simp only [Prod.mk.injEq]; omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      obtain ⟨⟨hrlt, hrco⟩, hrpass⟩ := hr
      have hup : IsUnit (r : ZMod p) :=
        (ZMod.isUnit_iff_coprime r p).mpr (Nat.Coprime.coprime_dvd_right (dvd_mul_right p q) hrco)
      have huq : IsUnit (r : ZMod q) :=
        (ZMod.isUnit_iff_coprime r q).mpr (Nat.Coprime.coprime_dvd_right (dvd_mul_left q p) hrco)
      obtain ⟨i, hi, hgi⟩ := hγs hup.unit
      obtain ⟨j, hj, hgj⟩ := hηs huq.unit
      have hri : (r : ZMod p) = ((γ ^ i : (ZMod p)ˣ) : ZMod p) := by rw [hgi]; rfl
      have hrj : (r : ZMod q) = ((η ^ j : (ZMod q)ˣ) : ZMod q) := by rw [hgj]; rfl
      obtain ⟨h1, h2, h3⟩ := hcrt i j
      refine ⟨(i, j), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨hi, hj⟩, (key i j r hri hrj).2.mp hrpass⟩
      · simp only
        apply Nat.ModEq.eq_of_lt_of_lt _ h3 hrlt
        rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop, ← ZMod.natCast_eq_natCast_iff,
          ← ZMod.natCast_eq_natCast_iff, h1, h2, hri, hrj]
        exact ⟨rfl, rfl⟩
  unfold a
  simp only []
  rw [hm, hunits, hpass, hpu, hqv]
  have hpos : 0 < h * h := Nat.mul_pos hh hh
  rw [Nat.div_eq_of_eq_mul_left (by positivity : 0 < 2 * (h * h))
      (show 2 * h * u * (2 * h * v) = 2 * u * v * (2 * (h * h)) by ring),
    Nat.div_eq_of_eq_mul_left (by positivity : 0 < (2 * h) ^ 2)
      (show 2 * (2 * h * u) * (2 * h * v) = 2 * u * v * (2 * h) ^ 2 by ring)]

end A393131H3

theorem OMA.solution : OMA.R_oeis_a393131_R1.H3 := A393131H3.main_h3
