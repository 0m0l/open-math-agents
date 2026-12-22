import OMAReductions.R_Erdos89_erdos_89_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Step H1 of Erdos89.erdos_89.R1.H2.R1.H1.R1.H2.R1: the equation `x ^ 2 + d * y ^ 2 = r` (`d` squarefree)
has at most `8 * tau(r)` integer solutions. Each solution `(x, y)` gets a slot: its index
`g = gcd |x| |y|` (so `g ^ 2 ∣ r`) and the slope `x / g * (y / g) ^ -1` of its primitive part in `ZMod (r / g ^ 2)`,
a root of `-d`. At most four solutions share a slot (they differ by a sign or by the quarter turn when `d = 1`),
the number of slots is at most twice the number of pairs `(g, a)` with `g ^ 2 * a ∣ r` squarefree, and those
inject into the divisors of `r` through `(g, a) ↦ g ^ 2 * a`. -/

open Finset

namespace E89dev

/-- Roots of `-d` modulo `m`, represented in `range m`. -/
private def S (d m : ℕ) : Finset ℕ := (range m).filter (fun t => m ∣ t ^ 2 + d)

private lemma mem_S {d m t : ℕ} : t ∈ S d m ↔ t < m ∧ m ∣ t ^ 2 + d := by simp [S]

private lemma S_coprime (d a b : ℕ) (hab : Nat.Coprime a b) :
    (S d (a * b)).card ≤ (S d a).card * (S d b).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun t => (t % a, t % b))
  · intro t ht
    rw [mem_coe, mem_S] at ht
    obtain ⟨hlt, hdvd⟩ := ht
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hlt)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hlt)
    simp only [coe_product, Set.mem_prod, mem_coe, mem_S]
    refine ⟨⟨Nat.mod_lt _ ha, ?_⟩, ⟨Nat.mod_lt _ hb, ?_⟩⟩
    · have h1 : (t % a) ^ 2 + d ≡ t ^ 2 + d [MOD a] := ((Nat.mod_modEq t a).pow 2).add_right d
      exact (Nat.modEq_zero_iff_dvd.1
        (h1.trans (Nat.modEq_zero_iff_dvd.2 ((Dvd.intro _ rfl).trans hdvd))))
    · have h1 : (t % b) ^ 2 + d ≡ t ^ 2 + d [MOD b] := ((Nat.mod_modEq t b).pow 2).add_right d
      exact (Nat.modEq_zero_iff_dvd.1
        (h1.trans (Nat.modEq_zero_iff_dvd.2 ((Dvd.intro_left _ rfl).trans hdvd))))
  · intro t ht s hs hts
    simp only [mem_coe, mem_S] at ht hs
    simp only [Prod.mk.injEq] at hts
    have h1 : t ≡ s [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hab).1 ⟨hts.1, hts.2⟩
    exact Nat.ModEq.eq_of_lt_of_lt h1 ht.1 hs.1

/-- The key divisibility for two roots modulo `p ^ n`. -/
private lemma roots_sub_dvd {d p n t s : ℕ} (ht : t ∈ S d (p ^ n)) (hs : s ∈ S d (p ^ n)) :
    (p : ℤ) ^ n ∣ ((t : ℤ) - s) * (t + s) := by
  rw [mem_S] at ht hs
  have h1 : ((p ^ n : ℕ) : ℤ) ∣ ((t ^ 2 + d : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 ht.2
  have h2 : ((p ^ n : ℕ) : ℤ) ∣ ((s ^ 2 + d : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hs.2
  have hsub := dvd_sub h1 h2
  push_cast at hsub
  have e0 : ((t : ℤ) - s) * (t + s) = (t : ℤ) ^ 2 + d - (s ^ 2 + d) := by ring
  rw [e0]; exact hsub

/-- If `p ∤ u` and `p ^ n ∣ u * v` then `p ^ n ∣ v`. -/
private lemma prime_pow_dvd_mul {p n : ℕ} (hp : Nat.Prime p) {u v : ℤ}
    (h : (p : ℤ) ^ n ∣ u * v) (hpu : ¬ (p : ℤ) ∣ u) : (p : ℤ) ^ n ∣ v := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  exact (IsCoprime.pow_left ((hpZ.coprime_iff_not_dvd).2 hpu)).dvd_of_dvd_mul_left h

private lemma S_pp_dvd {d p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : Squarefree d) (hpd : p ∣ d) :
    (S d (p ^ n)).card ≤ 1 := by
  apply card_le_one.2
  have key : ∀ t ∈ S d (p ^ n), t = 0 := by
    intro t ht
    rw [mem_S] at ht
    obtain ⟨hlt, hdvd⟩ := ht
    have hp1 : p ∣ t ^ 2 + d := (dvd_pow_self p hn.ne').trans hdvd
    have hpt : p ∣ t := hp.dvd_of_dvd_pow ((Nat.dvd_add_left hpd).1 hp1)
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 1 := by omega
      subst this
      rw [pow_one] at hlt
      exact Nat.eq_zero_of_dvd_of_lt hpt hlt
    · exfalso
      have h2 : p ^ 2 ∣ t ^ 2 + d := (pow_dvd_pow p h).trans hdvd
      have h3 : p ^ 2 ∣ t ^ 2 := pow_dvd_pow_of_dvd hpt 2
      have h4 : p * p ∣ d := by rw [← sq]; exact (Nat.dvd_add_right h3).1 h2
      exact hp.not_isUnit (hd p h4)
  intro a ha b hb
  rw [key a ha, key b hb]

/-- Two roots of `-d` mod `p ^ n` for odd `p ∤ d` are equal or opposite. -/
private lemma roots_odd {d p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 0 < n) (hpd : ¬ p ∣ d)
    {t s : ℕ} (ht : t ∈ S d (p ^ n)) (hs : s ∈ S d (p ^ n)) : t = s ∨ t + s = p ^ n := by
  have ht' := ht
  have hs' := hs
  rw [mem_S] at ht' hs'
  obtain ⟨htl, htd⟩ := ht'
  obtain ⟨hsl, hsd⟩ := hs'
  have hnt : ¬ p ∣ t := by
    intro h
    have hp1 : p ∣ t ^ 2 + d := (dvd_pow_self p hn.ne').trans htd
    exact hpd ((Nat.dvd_add_right (dvd_pow h two_ne_zero)).1 hp1)
  have hns' : ¬ p ∣ s := by
    intro h
    have hp1 : p ∣ s ^ 2 + d := (dvd_pow_self p hn.ne').trans hsd
    exact hpd ((Nat.dvd_add_right (dvd_pow h two_ne_zero)).1 hp1)
  have hZ := roots_sub_dvd ht hs
  have hpt' : ¬ (p : ℤ) ∣ (t : ℤ) := fun h => hnt (Int.natCast_dvd_natCast.1 h)
  have hps' : ¬ (p : ℤ) ∣ (s : ℤ) := fun h => hns' (Int.natCast_dvd_natCast.1 h)
  have hlt2 : (t : ℤ) < (p : ℤ) ^ n := by exact_mod_cast htl
  have hsl2 : (s : ℤ) < (p : ℤ) ^ n := by exact_mod_cast hsl
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  by_cases hc : (p : ℤ) ∣ (t : ℤ) - s
  · left
    have hns : ¬ (p : ℤ) ∣ (t : ℤ) + s := by
      intro h
      have h2t : (p : ℤ) ∣ 2 * t := by
        rw [show (2 : ℤ) * t = ((t : ℤ) - s) + ((t : ℤ) + s) by ring]
        exact dvd_add hc h
      rcases hpZ.dvd_or_dvd h2t with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (Int.natCast_dvd_natCast.1 h))
      · exact hpt' h
    have k : (p : ℤ) ^ n ∣ (t : ℤ) - s :=
      prime_pow_dvd_mul hp (u := (t : ℤ) + s) (v := (t : ℤ) - s) (by rw [mul_comm] at hZ; exact hZ) hns
    have hk : ((p ^ n : ℕ) : ℤ) ∣ ((t : ℤ) - s) := by push_cast; exact k
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.symm (Nat.modEq_of_dvd hk)) htl hsl
  · right
    have k : (p : ℤ) ^ n ∣ (t : ℤ) + s :=
      prime_pow_dvd_mul hp (u := (t : ℤ) - s) (v := (t : ℤ) + s) hZ hc
    have hd : (p ^ n : ℕ) ∣ t + s := Int.natCast_dvd_natCast.1 (by push_cast; exact k)
    obtain ⟨c, hc⟩ := hd
    have hc2 : c < 2 := Nat.lt_of_mul_lt_mul_left (by rw [← hc]; omega)
    have hs0 : t + s ≠ 0 := by
      intro h0
      exact hnt (by rw [show t = 0 by omega]; exact dvd_zero p)
    interval_cases c
    · exact absurd hc hs0
    · have : t + s = p ^ n := by omega
      omega

private lemma S_pp_odd {d p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 0 < n) (hpd : ¬ p ∣ d) :
    (S d (p ^ n)).card ≤ 2 := by
  classical
  rcases (S d (p ^ n)).eq_empty_or_nonempty with h | ⟨s, hs⟩
  · simp [h]
  have hsub : S d (p ^ n) ⊆ {s, p ^ n - s} := by
    intro t ht
    simp only [mem_insert, mem_singleton]
    rcases roots_odd hp hp2 hn hpd ht hs with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  calc
    (S d (p ^ n)).card ≤ ({s, p ^ n - s} : Finset ℕ).card := card_le_card hsub
    _ ≤ ({p ^ n - s} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
    _ ≤ 2 := by simp

/-- At most `k` numbers below `k * t` whose residues mod `t` are determined by `· / t`. -/
private lemma card_div_inj {k t : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hinj : ∀ a b, a < k * t → b < k * t → P a → P b → a / t = b / t → a = b) :
    ((range (k * t)).filter P).card ≤ k := by
  have key : ((range (k * t)).filter P).card ≤ (range k).card := by
    apply card_le_card_of_injOn (fun a => a / t)
    · intro a ha
      simp only [mem_coe, mem_filter, mem_range] at ha
      simp only [mem_coe, mem_range]
      by_cases hk : k = 0
      · simp [hk] at ha
      · have ht : 0 < t := by
          rcases Nat.eq_zero_or_pos t with rfl | ht
          · simp at ha
          · exact ht
        rw [Nat.div_lt_iff_lt_mul ht]
        exact ha.1
    · intro a ha b hb hab
      simp only [mem_coe, mem_filter, mem_range] at ha hb
      simp only at hab
      exact hinj a b ha.1 hb.1 ha.2 hb.2 hab
  rwa [card_range] at key

/-- If `2 ^ n ∣ 4 * (A * B)` with `n ≥ 2` and `A` odd, then `2 ^ (n-1) ∣ 2 * B`. -/
private lemma two_pow_dvd_mul {n : ℕ} (hn : 2 ≤ n) {A B : ℤ} (h : (2 : ℤ) ^ n ∣ 4 * (A * B))
    (hA : ¬ (2 : ℤ) ∣ A) : (2 : ℤ) ^ (n - 1) ∣ 2 * B := by
  have hprod : ((2 : ℤ) ^ 2) * ((2 : ℤ) ^ (n - 2)) ∣ ((2 : ℤ) ^ 2) * (A * B) := by
    have e : (2 + (n - 2) : ℕ) = n := by omega
    rw [← pow_add, e]
    exact h.trans (dvd_of_eq (by ring : 4 * (A * B) = (2 : ℤ) ^ 2 * (A * B)))
  have hX : ((2 : ℤ) ^ (n - 2)) ∣ A * B := (mul_dvd_mul_iff_left (a := (2 : ℤ) ^ 2) (by norm_num)).1 hprod
  have hB : ((2 : ℤ) ^ (n - 2)) ∣ B := prime_pow_dvd_mul Nat.prime_two (u := A) (v := B) hX hA
  have hpow : ((2 : ℤ) ^ (n - 1)) = 2 * (2 : ℤ) ^ (n - 2) := by
    calc
      (2 : ℤ) ^ (n - 1) = (2 : ℤ) ^ (1 + (n - 2)) := by congr 1; omega
      _ = (2 : ℤ) ^ 1 * (2 : ℤ) ^ (n - 2) := pow_add _ _ _
      _ = 2 * (2 : ℤ) ^ (n - 2) := by rw [pow_one]
  rw [hpow]
  exact mul_dvd_mul (dvd_refl 2) hB

/-- Two roots of `-d` mod `2 ^ n` (`n ≥ 3`, `d` squarefree) agree or are opposite mod `2 ^ (n-1)`. -/
private lemma roots_two {d n : ℕ} (hd : Squarefree d) (hn : 3 ≤ n) {t s : ℕ}
    (ht : t ∈ S d (2 ^ n)) (hs : s ∈ S d (2 ^ n)) :
    t % 2 ^ (n - 1) = s % 2 ^ (n - 1) ∨ (t + s) % 2 ^ (n - 1) = 0 := by
  have ht' := ht
  have hs' := hs
  rw [mem_S] at ht' hs'
  obtain ⟨htl, htd⟩ := ht'
  obtain ⟨hsl, hsd⟩ := hs'
  -- every root is odd
  have hodd : ∀ u : ℕ, 2 ^ n ∣ u ^ 2 + d → ¬ 2 ∣ u := by
    intro u hu h2u
    obtain ⟨v, rfl⟩ := h2u
    have h3 : 2 ^ 2 ∣ (2 * v) ^ 2 := by
      rw [Nat.mul_pow]; exact dvd_mul_right _ _
    have h4 : 2 ^ 2 ∣ d := by
      have h5 : 2 ^ 2 ∣ (2 ^ n : ℕ) := pow_dvd_pow 2 (by omega)
      have h6 : 2 ^ 2 ∣ (2 * v) ^ 2 + d := h5.trans hu
      simpa using Nat.dvd_sub h6 h3
    have := hd 2 (by simpa using h4)
    exact (by norm_num : ¬ IsUnit (2 : ℕ)) this
  have hto := hodd t htd
  have hso := hodd s hsd
  have ht1 : 2 * (t / 2) + 1 = t := by
    have := Nat.div_add_mod t 2
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hto
    · omega
  have hs1 : 2 * (s / 2) + 1 = s := by
    have := Nat.div_add_mod s 2
    rcases Nat.mod_two_eq_zero_or_one s with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hso
    · omega
  have hZ := roots_sub_dvd ht hs
  have key : ∀ t' s' : ℕ, 2 * t' + 1 = t → 2 * s' + 1 = s →
      t % 2 ^ (n - 1) = s % 2 ^ (n - 1) ∨ (t + s) % 2 ^ (n - 1) = 0 := by
    intro t' s' ht1 hs1
    have hid : ((t : ℤ) - s) * ((t : ℤ) + s) =
        4 * ((((t' : ℕ) : ℤ) - ((s' : ℕ) : ℤ)) * (((t' : ℕ) : ℤ) + ((s' : ℕ) : ℤ) + 1)) := by
      rw [← ht1, ← hs1]; push_cast; ring
    rw [hid] at hZ
    have e1 : ((t : ℤ) - s) = 2 * (((t' : ℕ) : ℤ) - ((s' : ℕ) : ℤ)) := by
      rw [← ht1, ← hs1]; push_cast; ring
    have e2 : ((t : ℤ) + s) = 2 * (((t' : ℕ) : ℤ) + ((s' : ℕ) : ℤ) + 1) := by
      rw [← ht1, ← hs1]; push_cast; ring
    by_cases hA : (2 : ℤ) ∣ ((t' : ℕ) : ℤ) - ((s' : ℕ) : ℤ)
    · left
      have hB : ¬ (2 : ℤ) ∣ ((t' : ℕ) : ℤ) + ((s' : ℕ) : ℤ) + 1 := by
        intro h
        have hsum : (2 : ℤ) ∣
            (((t' : ℕ) : ℤ) - ((s' : ℕ) : ℤ)) + (((t' : ℕ) : ℤ) + ((s' : ℕ) : ℤ) + 1) := dvd_add hA h
        have h1 : (2 : ℤ) ∣ 2 * ((t' : ℕ) : ℤ) + 1 :=
          hsum.trans (dvd_of_eq (by ring))
        have h2 : (2 : ℤ) ∣ 1 :=
          (dvd_sub h1 (dvd_mul_right 2 ((t' : ℕ) : ℤ))).trans (dvd_of_eq (by ring))
        exact Int.prime_two.not_dvd_one h2
      have k2 := two_pow_dvd_mul (n := n) (by omega)
        (A := ((t' : ℕ) : ℤ) + ((s' : ℕ) : ℤ) + 1) (B := ((t' : ℕ) : ℤ) - ((s' : ℕ) : ℤ))
        (hZ.trans (dvd_of_eq (by ring))) hB
      have k3 : ((2 : ℤ) ^ (n - 1)) ∣ (t : ℤ) - s := by rw [e1]; exact k2
      have hk : ((2 ^ (n - 1) : ℕ) : ℤ) ∣ ((t : ℤ) - s) := by push_cast; exact k3
      exact (Nat.ModEq.symm (Nat.modEq_of_dvd hk) : Nat.ModEq (2 ^ (n - 1)) t s)
    · right
      have k2 := two_pow_dvd_mul (n := n) (by omega)
        (A := ((t' : ℕ) : ℤ) - ((s' : ℕ) : ℤ)) (B := ((t' : ℕ) : ℤ) + ((s' : ℕ) : ℤ) + 1) hZ hA
      have k3 : ((2 : ℤ) ^ (n - 1)) ∣ (t : ℤ) + s := by rw [e2]; exact k2
      have hnat : (2 ^ (n - 1) : ℕ) ∣ t + s := Int.natCast_dvd_natCast.1 (by push_cast; exact k3)
      have h0 : Nat.ModEq (2 ^ (n - 1)) (t + s) 0 := Nat.modEq_zero_iff_dvd.2 hnat
      exact h0
  exact key (t / 2) (s / 2) ht1 hs1

private lemma S_pp_two {d n : ℕ} (hd : Squarefree d) (hn : 3 ≤ n) : (S d (2 ^ n)).card ≤ 4 := by
  classical
  rcases (S d (2 ^ n)).eq_empty_or_nonempty with h | ⟨s, hs⟩
  · simp [h]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  have hsub : S d (2 ^ n) ⊆ ((range (2 ^ n)).filter (fun t => t % 2 ^ (n - 1) = s % 2 ^ (n - 1))) ∪
      ((range (2 ^ n)).filter (fun t => (t + s) % 2 ^ (n - 1) = 0)) := by
    intro t ht
    simp only [mem_union, mem_filter, mem_range]
    have ht' := ht
    rw [mem_S] at ht'
    obtain ⟨htl, htd⟩ := ht'
    rcases roots_two hd hn ht hs with h | h
    · exact Or.inl ⟨htl, h⟩
    · exact Or.inr ⟨htl, h⟩
  have hA : ((range (2 ^ n)).filter (fun t => t % 2 ^ (n - 1) = s % 2 ^ (n - 1))).card ≤ 2 := by
    rw [hpow]
    apply card_div_inj
    · intro a b _ _ ha hb hab
      have hda := Nat.div_add_mod a (2 ^ (n - 1))
      have hdb := Nat.div_add_mod b (2 ^ (n - 1))
      have hmod : a % 2 ^ (n - 1) = b % 2 ^ (n - 1) := by rw [ha, hb]
      have hq : 2 ^ (n - 1) * (a / 2 ^ (n - 1)) = 2 ^ (n - 1) * (b / 2 ^ (n - 1)) := by rw [hab]
      omega
  have hB : ((range (2 ^ n)).filter (fun t => (t + s) % 2 ^ (n - 1) = 0)).card ≤ 2 := by
    rw [hpow]
    apply card_div_inj
    · intro a b _ _ ha hb hab
      have hm : a % 2 ^ (n - 1) = b % 2 ^ (n - 1) :=
        Nat.ModEq.add_right_cancel' s (a := a) (b := b)
          (show (a + s) % 2 ^ (n - 1) = (b + s) % 2 ^ (n - 1) by rw [ha, hb])
      have hda := Nat.div_add_mod a (2 ^ (n - 1))
      have hdb := Nat.div_add_mod b (2 ^ (n - 1))
      have hq : 2 ^ (n - 1) * (a / 2 ^ (n - 1)) = 2 ^ (n - 1) * (b / 2 ^ (n - 1)) := by rw [hab]
      omega
  calc
    (S d (2 ^ n)).card ≤ (((range (2 ^ n)).filter (fun t => t % 2 ^ (n - 1) = s % 2 ^ (n - 1))) ∪
      ((range (2 ^ n)).filter (fun t => (t + s) % 2 ^ (n - 1) = 0))).card := card_le_card hsub
    _ ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ 4 := by omega

/-- Squarefree divisors of `n`. -/
private def sqf (n : ℕ) : Finset ℕ := n.divisors.filter Squarefree

private lemma mem_sqf {n a : ℕ} (hn : n ≠ 0) : a ∈ sqf n ↔ a ∣ n ∧ Squarefree a := by
  simp only [sqf, mem_filter, Nat.mem_divisors]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hn⟩, h.2⟩⟩

/-- The squarefree divisors of coprime factors give (at least) as many squarefree divisors. -/
private lemma sqf_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    (sqf (a * b)).card ≥ (sqf a).card * (sqf b).card := by
  classical
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [sqf, Nat.divisors_zero]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [sqf, Nat.divisors_zero]
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => p.1 * p.2)
  · intro p hp
    simp only [mem_coe, mem_product, mem_coe, mem_sqf ha.ne', mem_sqf hb.ne'] at hp
    simp only [mem_coe, mem_sqf (Nat.mul_ne_zero ha.ne' hb.ne')]
    have hxy : p.1.Coprime p.2 := (hab.coprime_dvd_left hp.1.1).coprime_dvd_right hp.2.1
    exact ⟨Nat.mul_dvd_mul hp.1.1 hp.2.1, (Nat.squarefree_mul hxy).2 ⟨hp.1.2, hp.2.2⟩⟩
  · rintro ⟨x1, y1⟩ hp ⟨x2, y2⟩ hq hpq
    simp only [mem_coe, mem_product, mem_sqf ha.ne', mem_sqf hb.ne'] at hp hq
    dsimp only at hpq
    have hc1 : x1.Coprime y2 := (hab.coprime_dvd_left hp.1.1).coprime_dvd_right hq.2.1
    have hc2 : x2.Coprime y1 := (hab.coprime_dvd_left hq.1.1).coprime_dvd_right hp.2.1
    have hx1 : x1 ∣ x2 * y2 := by rw [← hpq]; exact dvd_mul_right _ _
    have hx2 : x2 ∣ x1 * y1 := by rw [hpq]; exact dvd_mul_right _ _
    have hxx : x1 = x2 :=
      Nat.dvd_antisymm (hc1.dvd_of_dvd_mul_right hx1) (hc2.dvd_of_dvd_mul_right hx2)
    have hx1pos : 0 < x1 :=
      Nat.pos_of_ne_zero (fun h0 => ha.ne' ((Nat.zero_dvd).1 (h0 ▸ hp.1.1)))
    refine Prod.ext hxx ?_
    rw [hxx] at hpq hx1pos
    exact mul_left_cancel₀ hx1pos.ne' hpq

/-- A prime power has at least the squarefree divisors `1` and `p`. -/
private lemma two_le_sqf_pow {p n : ℕ} (hp : p.Prime) (hn : 0 < n) : 2 ≤ (sqf (p ^ n)).card := by
  have h1 : ({1, p} : Finset ℕ) ⊆ sqf (p ^ n) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    simp only [mem_sqf (Nat.pow_pos hp.pos).ne']
    rcases hx with rfl | h
    · exact ⟨one_dvd _, squarefree_one⟩
    · rw [h]; exact ⟨(dvd_pow_self p hn.ne').trans (dvd_refl _), hp.squarefree⟩
  have h2 := card_le_card h1
  have h3 : ({1, p} : Finset ℕ).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp only [mem_singleton]; exact fun h => hp.ne_one h.symm),
      Finset.card_singleton]
  rw [h3] at h2
  exact h2

/-- The extra factor for even moduli. -/
private def e (n : ℕ) : ℕ := if 2 ∣ n then 2 else 1

private lemma e_coprime_mul {a b : ℕ} (hab : Nat.Coprime a b) : e a * e b ≤ e (a * b) := by
  unfold e
  by_cases h1 : 2 ∣ a
  · have h2b : ¬ 2 ∣ b := by
      have hmod := (Nat.odd_iff).mp ((Nat.coprime_two_left).1 (hab.coprime_dvd_left h1))
      intro h2
      rw [Nat.dvd_iff_mod_eq_zero.mp h2] at hmod
      exact absurd hmod (by norm_num)
    rw [if_pos h1, if_neg h2b, if_pos (dvd_mul_of_dvd_left h1 b)]
  · by_cases h2 : 2 ∣ b
    · rw [if_neg h1, if_pos h2, if_pos (dvd_mul_of_dvd_right h2 a)]
    · rw [if_neg h1, if_neg h2, if_neg (fun h => ((Nat.Prime.dvd_mul Nat.prime_two).1 h).elim h1 h2)]

/-- The number of roots of `-d` modulo `n` is at most `|sqf n| * e n`. -/
private lemma S_card_bound (d : ℕ) (hd : Squarefree d) :
    ∀ n, 0 < n → (S d n).card ≤ (sqf n).card * e n := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _
    have hsq := two_le_sqf_pow hp hk
    rcases Nat.Prime.eq_two_or_odd hp with rfl | hodd
    · have hS : (S d (2 ^ k)).card ≤ 4 := by
        rcases Nat.lt_or_ge k 3 with h | h
        · have hsub := card_le_card (show S d (2 ^ k) ⊆ range (2 ^ k) from fun t ht => mem_range.2 (mem_S.1 ht).1)
          rw [card_range] at hsub
          have h4 : (2 : ℕ) ^ k ≤ 4 := by
            calc
              (2 : ℕ) ^ k ≤ (2 : ℕ) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
              _ = 4 := by norm_num
          omega
        · exact S_pp_two hd h
      unfold e
      rw [if_pos (dvd_pow_self 2 hk.ne')]
      omega
    · have hp2 : p ≠ 2 := by
        intro h
        subst h
        omega
      have hS : (S d (p ^ k)).card ≤ 2 := by
        by_cases hpd : p ∣ d
        · have h1 := S_pp_dvd hp hk hd hpd
          omega
        · exact S_pp_odd hp hp2 hk hpd
      unfold e
      rw [if_neg]
      · omega
      · intro h
        have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h
        exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2p).symm
  | zero => intro h; exact absurd h (Nat.not_lt_zero _)
  | one =>
    intro _
    have hS : (S d 1).card ≤ 1 := by
      have hsub := card_le_card (show S d 1 ⊆ range 1 from fun t ht => mem_range.2 (mem_S.1 ht).1)
      rw [card_range] at hsub
      exact hsub
    have h1 : 1 ∈ sqf 1 := (mem_sqf one_ne_zero).2 ⟨one_dvd _, squarefree_one⟩
    have hsq : 1 ≤ (sqf 1).card := Finset.one_le_card.mpr ⟨1, h1⟩
    have he : e 1 = 1 := by simp [e]
    calc
      (S d 1).card ≤ 1 := hS
      _ ≤ (sqf 1).card := hsq
      _ = (sqf 1).card * 1 := by ring
      _ = (sqf 1).card * e 1 := by rw [he]
  | coprime a b ha hb hab iha ihb =>
    intro _
    calc
      (S d (a * b)).card ≤ (S d a).card * (S d b).card := S_coprime d a b hab
      _ ≤ ((sqf a).card * e a) * ((sqf b).card * e b) := Nat.mul_le_mul (iha (by omega)) (ihb (by omega))
      _ = ((sqf a).card * (sqf b).card) * (e a * e b) := by ring
      _ ≤ (sqf (a * b)).card * e (a * b) := Nat.mul_le_mul (sqf_coprime hab) (e_coprime_mul hab)

/-- The indices `g` with `g ^ 2 ∣ r`. -/
private def G (r : ℕ) : Finset ℕ := r.divisors.filter (fun g => g ^ 2 ∣ r)

private lemma mem_G {r g : ℕ} (hr : r ≠ 0) : g ∈ G r ↔ g ∣ r ∧ g ^ 2 ∣ r := by
  simp only [G, mem_filter, Nat.mem_divisors]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hr⟩, h.2⟩⟩

/-- Pairs `(g, a)` with `g ^ 2 ∣ r` and `a ∈ F (r / g ^ 2)`. -/
private def pairs (F : ℕ → Finset ℕ) (r : ℕ) : Finset (ℕ × ℕ) := (G r).biUnion (fun g => {g} ×ˢ F (r / g ^ 2))

private lemma mem_pairs {F : ℕ → Finset ℕ} {r g a : ℕ} :
    (g, a) ∈ pairs F r ↔ g ∈ G r ∧ a ∈ F (r / g ^ 2) := by
  simp [pairs]

private lemma card_pairs (F : ℕ → Finset ℕ) (r : ℕ) :
    (pairs F r).card = ∑ g ∈ G r, (F (r / g ^ 2)).card := by
  classical
  rw [pairs, card_biUnion]
  · apply sum_congr rfl
    intro g hg
    simp
  · intro g hg h hh hne
    apply Finset.disjoint_iff_ne.2
    intro p hp q hq hpq
    simp only [mem_product, mem_singleton] at hp hq
    rw [← hpq] at hq
    exact hne (hp.1.symm.trans hq.1)

private lemma e_le_two (n : ℕ) : e n ≤ 2 := by
  unfold e
  split_ifs <;> omega

/-- Positivity facts for an index with `g ^ 2 ∣ r`. -/
private lemma pos_of_sq_dvd {r g : ℕ} (hr : 0 < r) (hg : g ^ 2 ∣ r) : 0 < g ∧ 0 < r / g ^ 2 := by
  have hgpos : 0 < g :=
    Nat.pos_of_ne_zero (fun h0 => hr.ne' ((Nat.zero_dvd).1
      (by rw [Nat.pow_two, h0, Nat.zero_mul] at hg; exact hg)))
  exact ⟨hgpos, Nat.div_pos (Nat.le_of_dvd hr hg) (pow_pos hgpos 2)⟩

/-- `x ^ 2 * a = y ^ 2 * b` with `a`, `b` squarefree and positive `x`, `y` forces `x = y` and `a = b`. -/
private lemma sq_mul_sqfree_inj {x y a b : ℕ} (hx : 0 < x) (_hy : 0 < y) (hsa : Squarefree a) (hsb : Squarefree b)
    (he : x ^ 2 * a = y ^ 2 * b) : x = y ∧ a = b := by
  have hgc : 0 < x.gcd y := Nat.gcd_pos_of_pos_left y hx
  have hc : (x / x.gcd y).Coprime (y / x.gcd y) := Nat.coprime_div_gcd_div_gcd hgc
  have hx' : x.gcd y * (x / x.gcd y) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hy' : x.gcd y * (y / x.gcd y) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have hsq : (x / x.gcd y) ^ 2 * a = (y / x.gcd y) ^ 2 * b := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hgc.ne') ?_
    calc
      x.gcd y ^ 2 * ((x / x.gcd y) ^ 2 * a) = x ^ 2 * a := by
          conv_rhs => rw [← hx']; rw [mul_pow, mul_assoc]
      _ = y ^ 2 * b := he
      _ = x.gcd y ^ 2 * ((y / x.gcd y) ^ 2 * b) := by
          conv_lhs => rw [← hy']; rw [mul_pow, mul_assoc]
  have hkey : ∀ (k l a' c : ℕ), k.Coprime l → Squarefree c → k ^ 2 * a' = l ^ 2 * c → k = 1 := by
    intro k l a' c hkl hsc h
    have hd : k ^ 2 ∣ c := by
      refine ((hkl.pow_left 2).pow_right 2).dvd_of_dvd_mul_right ?_
      rw [mul_comm, ← h]
      exact dvd_mul_right _ _
    have hu := hsc k (pow_two k ▸ hd)
    rwa [Nat.isUnit_iff] at hu
  have hk1 : x / x.gcd y = 1 := hkey _ _ a b hc hsb hsq
  have hk2 : y / x.gcd y = 1 := hkey _ _ b a hc.symm hsa hsq.symm
  have hxy : x = y := by
    conv_lhs => rw [← hx']
    conv_rhs => rw [← hy']
    rw [hk1, hk2, mul_one]
  refine ⟨hxy, ?_⟩
  refine mul_left_cancel₀ (pow_ne_zero 2 hx.ne') ?_
  rw [← hxy] at he
  exact he

/-- The squarefree pairs of `r` inject into the divisors of `r` via `(g, a) ↦ g ^ 2 * a`. -/
private lemma pairs_sqf_card_le (r : ℕ) (hr : 0 < r) : (pairs sqf r).card ≤ r.divisors.card := by
  classical
  apply card_le_card_of_injOn (fun p => p.1 ^ 2 * p.2)
  · intro p hp
    obtain ⟨g, a⟩ := p
    simp only [mem_coe, mem_pairs] at hp
    obtain ⟨hg, ha⟩ := hp
    obtain ⟨hg1, hg2⟩ := (mem_G hr.ne').1 hg
    have hpos := (pos_of_sq_dvd hr hg2).2
    obtain ⟨⟨c, hc⟩, hsq⟩ := (mem_sqf hpos.ne').1 ha
    simp only [mem_coe, Nat.mem_divisors]
    refine ⟨⟨c, ?_⟩, hr.ne'⟩
    calc
      r = g ^ 2 * (r / g ^ 2) := (Nat.mul_div_cancel' hg2).symm
      _ = g ^ 2 * (a * c) := by rw [← hc]
      _ = g ^ 2 * a * c := by ring
  · intro p hp q hq hpq
    obtain ⟨g1, a1⟩ := p
    obtain ⟨g2, a2⟩ := q
    simp only [mem_coe, mem_pairs] at hp hq
    dsimp only at hpq
    obtain ⟨hg1, ha1⟩ := hp
    obtain ⟨hg2, ha2⟩ := hq
    obtain ⟨hg11, hg12⟩ := (mem_G hr.ne').1 hg1
    obtain ⟨hg21, hg22⟩ := (mem_G hr.ne').1 hg2
    have hg1pos := (pos_of_sq_dvd hr hg12).1
    have hg2pos := (pos_of_sq_dvd hr hg22).1
    have hsq1 : Squarefree a1 :=
      ((mem_sqf (pos_of_sq_dvd hr hg12).2.ne').1 ha1).2
    have hsq2 : Squarefree a2 :=
      ((mem_sqf (pos_of_sq_dvd hr hg22).2.ne').1 ha2).2
    obtain ⟨hgg, haa⟩ := sq_mul_sqfree_inj hg1pos hg2pos hsq1 hsq2 hpq
    simp only [hgg, haa]

/-- The root slots are at most twice the squarefree pairs. -/
private lemma slots_card_le (d r : ℕ) (hd : Squarefree d) (hr : 0 < r) :
    (pairs (S d) r).card ≤ 2 * (pairs sqf r).card := by
  rw [card_pairs _ _ , card_pairs _ _]
  have h : ∀ g ∈ G r, (S d (r / g ^ 2)).card ≤ (sqf (r / g ^ 2)).card * 2 := by
    intro g hg
    obtain ⟨hg1, hg2⟩ := (mem_G hr.ne').1 hg
    exact (S_card_bound d hd _ (pos_of_sq_dvd hr hg2).2).trans
      (Nat.mul_le_mul_left _ (e_le_two _))
  calc
    ( ∑ g ∈ G r, (S d (r / g ^ 2)).card) ≤ ∑ g ∈ G r, (sqf (r / g ^ 2)).card * 2 := sum_le_sum h
    _ = 2 * ∑ g ∈ G r, (sqf (r / g ^ 2)).card := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro g hg
        ring

/-- Positivity of a nonzero norm. -/
private lemma norm_pos {d : ℕ} (hd : 0 < d) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < x ^ 2 + (d : ℤ) * y ^ 2 := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  rcases hxy with hx | hy
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (mul_nonneg hd'.le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd' (sq_pos_of_ne_zero hy))

/-- Core fibre lemma over the integers: two primitive solutions of norm `n` with the same
slope mod `n` differ by sign or by the rotation `(x, y) ↦ (-y, x)` (the latter only for `d = 1`). -/
private lemma fibre_core {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {x1 y1 x2 y2 : ℤ}
    (h1 : x1 ^ 2 + (d : ℤ) * y1 ^ 2 = n) (h2 : x2 ^ 2 + (d : ℤ) * y2 ^ 2 = n)
    (hu : (n : ℤ) ∣ x1 * y2 - x2 * y1) :
    (x2, y2) = (x1, y1) ∨ (x2, y2) = (-(x1 : ℤ), -y1) ∨
      (x2, y2) = (-y1, x1) ∨ (x2, y2) = (y1, -x1) := by
  have hid : (x1 * x2 + (d : ℤ) * y1 * y2) ^ 2 + (d : ℤ) * (x1 * y2 - x2 * y1) ^ 2 = (n : ℤ) ^ 2 := by
    linear_combination (x2 ^ 2 + (d : ℤ) * y2 ^ 2) * h1 + n * h2
  have keyx : (n : ℤ) * x2 = x1 * (x1 * x2 + (d : ℤ) * y1 * y2) - (d : ℤ) * y1 * (x1 * y2 - x2 * y1) := by
    linear_combination -x2 * h1
  have keyy : (n : ℤ) * y2 = y1 * (x1 * x2 + (d : ℤ) * y1 * y2) + x1 * (x1 * y2 - x2 * y1) := by
    linear_combination -y2 * h1
  have hd1 : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have cancel : ∀ a b : ℤ, (n : ℤ) * a = (n : ℤ) * b → a = b := fun a b h => mul_left_cancel₀ hn0 h
  have hid0 := hid
  have hwzero : ∀ s : ℤ, s ^ 2 = 1 → x1 * y2 - x2 * y1 = s * n →
      x1 * x2 + (d : ℤ) * y1 * y2 = 0 ∧ (d : ℤ) = 1 := by
    intro s hs hu'
    rw [hu', mul_pow, hs, one_mul] at hid0
    have h1' : (d : ℤ) * (n : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by
      nlinarith [sq_nonneg (x1 * x2 + (d : ℤ) * y1 * y2)]
    have h2' : (n : ℤ) ^ 2 ≤ (d : ℤ) * (n : ℤ) ^ 2 := by
      calc
        (n : ℤ) ^ 2 = 1 * (n : ℤ) ^ 2 := by ring
        _ ≤ (d : ℤ) * (n : ℤ) ^ 2 := mul_le_mul_of_nonneg_right hd1 (sq_nonneg _)
    have hdeq : (d : ℤ) * (n : ℤ) ^ 2 = 1 * (n : ℤ) ^ 2 := by rw [le_antisymm h1' h2']; ring
    have hd1eq : (d : ℤ) = 1 :=
      mul_right_cancel₀ (sq_pos_of_pos (by exact_mod_cast hn)).ne' hdeq
    have hw : x1 * x2 + (d : ℤ) * y1 * y2 = 0 := by
      have h3 : (d : ℤ) * (n : ℤ) ^ 2 = (n : ℤ) ^ 2 := by rw [hd1eq, one_mul]
      nlinarith [sq_nonneg (x1 * x2 + (d : ℤ) * y1 * y2)]
    exact ⟨hw, hd1eq⟩
  obtain ⟨k, hk⟩ := hu
  have hk2 : k ^ 2 ≤ 1 := by
    have hn2 : ((n : ℤ) * k) ^ 2 ≤ (d : ℤ) * ((n : ℤ) * k) ^ 2 := by
      calc
        ((n : ℤ) * k) ^ 2 = 1 * ((n : ℤ) * k) ^ 2 := by ring
        _ ≤ (d : ℤ) * ((n : ℤ) * k) ^ 2 := mul_le_mul_of_nonneg_right hd1 (sq_nonneg _)
    have h1' : (n : ℤ) ^ 2 * k ^ 2 ≤ (n : ℤ) ^ 2 * 1 := by
      have h4 := hid
      rw [hk] at h4
      calc
        (n : ℤ) ^ 2 * k ^ 2 = ((n : ℤ) * k) ^ 2 := (mul_pow _ _ _).symm
        _ ≤ (d : ℤ) * ((n : ℤ) * k) ^ 2 := hn2
        _ ≤ (n : ℤ) ^ 2 := by nlinarith [sq_nonneg (x1 * x2 + (d : ℤ) * y1 * y2)]
        _ = (n : ℤ) ^ 2 * 1 := (mul_one _).symm
    rw [mul_one] at h1'
    by_contra hcon
    have h5 : 2 ≤ k ^ 2 := by omega
    have h6 : (n : ℤ) ^ 2 * 2 ≤ (n : ℤ) ^ 2 * k ^ 2 := Int.mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
    have h7 : (0 : ℤ) < (n : ℤ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hn)
    linarith
  rw [hk] at hid keyx keyy
  have hk3 : -1 ≤ k := le_of_not_gt (fun h => by nlinarith [sq_nonneg (k + 1)])
  have hk4 : k ≤ 1 := le_of_not_gt (fun h => by nlinarith [sq_nonneg (k - 1)])
  interval_cases k
  · obtain ⟨hw, hd1eq⟩ := hwzero (-1 : ℤ) (by norm_num) (by rw [hk]; ring)
    rw [hw] at keyx keyy
    have hx : (n : ℤ) * x2 = (n : ℤ) * y1 := by rw [keyx, hd1eq]; ring
    have hy : (n : ℤ) * y2 = (n : ℤ) * (-x1) := by rw [keyy]; ring
    exact Or.inr (Or.inr (Or.inr (Prod.ext (cancel _ _ hx) (cancel _ _ hy))))
  · have hw2 : (x1 * x2 + (d : ℤ) * y1 * y2) ^ 2 = (n : ℤ) ^ 2 := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw2 with hw | hw
    · rw [hw] at keyx keyy
      have hx : (n : ℤ) * x2 = (n : ℤ) * x1 := by rw [keyx]; ring
      have hy : (n : ℤ) * y2 = (n : ℤ) * y1 := by rw [keyy]; ring
      exact Or.inl (Prod.ext (cancel _ _ hx) (cancel _ _ hy))
    · rw [hw] at keyx keyy
      have hx : (n : ℤ) * x2 = (n : ℤ) * (-x1) := by rw [keyx]; ring
      have hy : (n : ℤ) * y2 = (n : ℤ) * (-y1) := by rw [keyy]; ring
      exact Or.inr (Or.inl (Prod.ext (cancel _ _ hx) (cancel _ _ hy)))
  · obtain ⟨hw, hd1eq⟩ := hwzero 1 (by norm_num) (by rw [hk]; ring)
    rw [hw] at keyx keyy
    have hx : (n : ℤ) * x2 = (n : ℤ) * (-y1) := by rw [keyx, hd1eq]; ring
    have hy : (n : ℤ) * y2 = (n : ℤ) * x1 := by rw [keyy]; ring
    exact Or.inr (Or.inr (Or.inl (Prod.ext (cancel _ _ hx) (cancel _ _ hy))))

/-- Dividing by a positive divisor commutes with taking the absolute value. -/
private lemma natAbs_div_dvd {x : ℤ} {g : ℕ} (hg : 0 < g) (hx : (g : ℤ) ∣ x) :
    (x / (g : ℤ)).natAbs = x.natAbs / g := by
  obtain ⟨q, hq⟩ : ∃ q, (g : ℤ) * q = x := ⟨_, Int.mul_ediv_cancel' hx⟩
  subst hq
  have hgne : ((g : ℤ)) ≠ 0 := by exact_mod_cast hg.ne'
  rw [Int.mul_ediv_cancel_left _ hgne, Int.natAbs_mul, Int.natAbs_natCast,
    Nat.mul_div_cancel_left _ (by exact_mod_cast hg)]

/-- Basic data of a point of norm `r` with index `g`: the index is positive and divides both
coordinates. -/
private lemma point_basic {d r : ℕ} (hr : 0 < r) {x y : ℤ} {g : ℕ}
    (hv : x ^ 2 + (d : ℤ) * y ^ 2 = (r : ℤ)) (hg : x.natAbs.gcd y.natAbs = g) :
    0 < g ∧ (g : ℤ) ∣ x ∧ (g : ℤ) ∣ y := by
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hcon
    simp only [not_or, not_not] at hcon
    obtain ⟨hx0, hy0⟩ := hcon
    rw [hx0, hy0] at hv
    norm_num at hv
    omega
  subst hg
  refine ⟨?_, ?_, ?_⟩
  · rcases hne with hx | hy
    · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.2 hx)
    · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.2 hy)
  · exact Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
  · exact Int.natCast_dvd.2 (Nat.gcd_dvd_right _ _)

/-- Dividing a point of norm `r` by its index gives a point of norm `r / g ^ 2`. -/
private lemma point_norm {d r : ℕ} (hr : 0 < r) {x y : ℤ} {g : ℕ}
    (hv : x ^ 2 + (d : ℤ) * y ^ 2 = (r : ℤ)) (hg : x.natAbs.gcd y.natAbs = g) :
    g ^ 2 ∣ r ∧ (x / (g : ℤ)) ^ 2 + (d : ℤ) * (y / (g : ℤ)) ^ 2 = ((r / g ^ 2 : ℕ) : ℤ) := by
  obtain ⟨hpos, hgx, hgy⟩ := point_basic hr hv hg
  have hx' : (g : ℤ) * (x / (g : ℤ)) = x := Int.mul_ediv_cancel' hgx
  have hy' : (g : ℤ) * (y / (g : ℤ)) = y := Int.mul_ediv_cancel' hgy
  have hexp : ((g ^ 2 : ℕ) : ℤ) * ((x / (g : ℤ)) ^ 2 + (d : ℤ) * (y / (g : ℤ)) ^ 2) =
      x ^ 2 + (d : ℤ) * y ^ 2 := by
    conv_rhs => rw [← hx', ← hy']
    push_cast
    ring
  have hg2 : (g ^ 2 : ℕ) ∣ r := by
    refine Int.natCast_dvd_natCast.1 ?_
    rw [← hv]
    exact (dvd_mul_right ((g ^ 2 : ℕ) : ℤ) _).trans (dvd_of_eq hexp)
  refine ⟨hg2, ?_⟩
  refine mul_left_cancel₀ (a := ((g ^ 2 : ℕ) : ℤ)) (by exact_mod_cast pow_ne_zero 2 hpos.ne') ?_
  rw [hexp, ← Int.natCast_mul, Nat.mul_div_cancel' hg2]
  exact hv

/-- The second coordinate of the primitive part is invertible modulo the reduced norm. -/
private lemma point_unit {d r : ℕ} (hr : 0 < r) {x y : ℤ} {g : ℕ}
    (hv : x ^ 2 + (d : ℤ) * y ^ 2 = (r : ℤ)) (hg : x.natAbs.gcd y.natAbs = g) :
    IsUnit ((y / (g : ℤ) : ℤ) : ZMod (r / g ^ 2)) := by
  obtain ⟨hpos, hgx, hgy⟩ := point_basic hr hv hg
  obtain ⟨hg2, heq⟩ := point_norm hr hv hg
  have hcop : (x / (g : ℤ)).natAbs.Coprime (y / (g : ℤ)).natAbs := by
    have h := Nat.coprime_div_gcd_div_gcd (m := x.natAbs) (n := y.natAbs) (by rw [hg]; exact hpos)
    rw [hg, ← natAbs_div_dvd hpos hgx, ← natAbs_div_dvd hpos hgy] at h
    exact h
  have hc1 : IsCoprime (y / (g : ℤ)) (x / (g : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
    exact (Nat.coprime_iff_gcd_eq_one).1 hcop.symm
  have hc2 : IsCoprime (y / (g : ℤ)) ((r / g ^ 2 : ℕ) : ℤ) := by
    have h2 := (hc1.pow_right (n := 2)).add_mul_right_right ((d : ℤ) * (y / (g : ℤ)))
    have h3 : (x / (g : ℤ)) ^ 2 + (d : ℤ) * (y / (g : ℤ)) * (y / (g : ℤ)) =
        ((r / g ^ 2 : ℕ) : ℤ) := by rw [← heq]; ring
    rw [h3] at h2
    exact h2
  exact (ZMod.coe_int_isUnit_iff_isCoprime _ _).2 hc2.symm

/-- The slot of a point of norm `r`: its index and the slope of its primitive part modulo the
reduced norm. -/
private def slot (r : ℕ) (x y : ℤ) : ℕ × ℕ :=
  (x.natAbs.gcd y.natAbs,
    ((((x / (x.natAbs.gcd y.natAbs : ℕ) : ℤ) : ZMod (r / (x.natAbs.gcd y.natAbs) ^ 2)) *
      (((y / (x.natAbs.gcd y.natAbs : ℕ) : ℤ) : ZMod (r / (x.natAbs.gcd y.natAbs) ^ 2))⁻¹)).val))

private lemma slot_fst (r : ℕ) (x y : ℤ) : (slot r x y).1 = x.natAbs.gcd y.natAbs := rfl

private lemma slot_snd (r : ℕ) (x y : ℤ) : (slot r x y).2 =
    ((((x / (x.natAbs.gcd y.natAbs : ℕ) : ℤ) : ZMod (r / (x.natAbs.gcd y.natAbs) ^ 2)) *
      (((y / (x.natAbs.gcd y.natAbs : ℕ) : ℤ) : ZMod (r / (x.natAbs.gcd y.natAbs) ^ 2))⁻¹)).val) := rfl

/-- Multiplying by an inverse. -/
private lemma zmod_slope {n : ℕ} {x y : ZMod n} (hy : IsUnit y) : x * y⁻¹ * y = x := by
  rw [mul_assoc, ZMod.inv_mul_of_unit y hy, mul_one]

/-- Two points with the same slope have a vanishing cross product. -/
private lemma zmod_cross {n : ℕ} {x1 y1 x2 y2 : ZMod n} (hy1 : IsUnit y1) (hy2 : IsUnit y2)
    (h : x1 * y1⁻¹ = x2 * y2⁻¹) : x1 * y2 = x2 * y1 := by
  have h' : x1 * y1⁻¹ * (y1 * y2) = x2 * y2⁻¹ * (y1 * y2) := by rw [h]
  rw [show x1 * y1⁻¹ * (y1 * y2) = x1 * (y1⁻¹ * y1) * y2 from by ring,
    ZMod.inv_mul_of_unit y1 hy1, mul_one,
    show x2 * y2⁻¹ * (y1 * y2) = x2 * (y2⁻¹ * y2) * y1 from by ring,
    ZMod.inv_mul_of_unit y2 hy2, mul_one] at h'
  exact h'

/-- The slope of a point of norm `n` is a root of `-d` modulo `n`. -/
private lemma zmod_root {n d : ℕ} {x y t : ZMod n} (hy : IsUnit y) (hs : t * y = x)
    (h : x ^ 2 + (d : ZMod n) * y ^ 2 = 0) : t ^ 2 + (d : ZMod n) = 0 := by
  have hsq : t ^ 2 * y ^ 2 = x ^ 2 := by
    rw [← mul_pow]
    exact congrArg (fun z => z ^ 2) hs
  have h0 : (t ^ 2 + (d : ZMod n)) * y ^ 2 = 0 := by rw [add_mul, hsq]; exact h
  have hinv : y ^ 2 * (y ^ 2)⁻¹ = 1 := ZMod.mul_inv_of_unit _ (hy.pow 2)
  have h1 := congrArg (fun z : ZMod n => z * (y ^ 2)⁻¹) h0
  rw [mul_assoc, hinv, mul_one, zero_mul] at h1
  exact h1

/-- Every point of norm `r` has a slot. -/
private lemma slot_mem {d r : ℕ} (hr : 0 < r) {x y : ℤ}
    (hv : x ^ 2 + (d : ℤ) * y ^ 2 = (r : ℤ)) : slot r x y ∈ pairs (S d) r := by
  obtain ⟨g, hg⟩ : ∃ g, x.natAbs.gcd y.natAbs = g := ⟨_, rfl⟩
  obtain ⟨hpos, hgx, hgy⟩ := point_basic hr hv hg
  obtain ⟨hg2, heq⟩ := point_norm hr hv hg
  have hy := point_unit hr hv hg
  have hn : 0 < r / g ^ 2 := (pos_of_sq_dvd hr hg2).2
  have : NeZero (r / g ^ 2) := ⟨hn.ne'⟩
  have hcast : ((x / (g : ℤ) : ℤ) : ZMod (r / g ^ 2)) ^ 2 +
      ((d : ℕ) : ZMod (r / g ^ 2)) * ((y / (g : ℤ) : ℤ) : ZMod (r / g ^ 2)) ^ 2 = 0 := by
    have h1 := congrArg (fun z : ℤ => (z : ZMod (r / g ^ 2))) heq
    rw [Int.cast_natCast, ZMod.natCast_self] at h1
    push_cast at h1
    exact h1
  have key : ∀ t : ZMod (r / g ^ 2),
      t * ((y / (g : ℤ) : ℤ) : ZMod (r / g ^ 2)) = ((x / (g : ℤ) : ℤ) : ZMod (r / g ^ 2)) →
      t.val ∈ S d (r / g ^ 2) := by
    intro t ht
    refine mem_S.2 ⟨ZMod.val_lt _, ?_⟩
    have h0 : ((t.val ^ 2 + d : ℕ) : ZMod (r / g ^ 2)) = 0 := by
      rw [Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val]
      exact zmod_root hy ht hcast
    exact (ZMod.natCast_eq_zero_iff _ _).mp h0
  rw [mem_pairs, slot_fst, slot_snd, hg]
  exact ⟨(mem_G hr.ne').2 ⟨(dvd_pow_self _ (by norm_num)).trans hg2, hg2⟩, key _ (zmod_slope hy)⟩

/-- A set with at most four elements. -/
private lemma card_quartet (a b c e : ℤ × ℤ) : ({a, b, c, e} : Finset (ℤ × ℤ)).card ≤ 4 := by
  have h1 := Finset.card_insert_le a {b, c, e}
  have h2 := Finset.card_insert_le b {c, e}
  have h3 := Finset.card_insert_le c {e}
  simp only [Finset.card_singleton] at h3
  omega

/-- Scaling both sides of an equality of pairs. -/
private lemma pair_scale {g : ℕ} {a b p q : ℤ} (h : (a, b) = (p, q)) :
    ((g : ℤ) * a, (g : ℤ) * b) = ((g : ℤ) * p, (g : ℤ) * q) := by
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- Two points of norm `r` with the same slot differ by a sign or by the quarter turn
`(x, y) ↦ (-y, x)`. -/
private lemma slot_fibre {d r : ℕ} (hd : 0 < d) (hr : 0 < r) {x1 y1 x2 y2 : ℤ}
    (h1 : x1 ^ 2 + (d : ℤ) * y1 ^ 2 = (r : ℤ)) (h2 : x2 ^ 2 + (d : ℤ) * y2 ^ 2 = (r : ℤ))
    (hs : slot r x1 y1 = slot r x2 y2) :
    (x2, y2) = (x1, y1) ∨ (x2, y2) = (-(x1 : ℤ), -y1) ∨ (x2, y2) = (-y1, x1) ∨
      (x2, y2) = (y1, -x1) := by
  have hg : x1.natAbs.gcd y1.natAbs = x2.natAbs.gcd y2.natAbs := by
    have h := congrArg Prod.fst hs
    rwa [slot_fst, slot_fst] at h
  obtain ⟨g, hg1, hg2⟩ : ∃ g, x1.natAbs.gcd y1.natAbs = g ∧ x2.natAbs.gcd y2.natAbs = g :=
    ⟨_, rfl, hg.symm⟩
  obtain ⟨hpos1, hgx1, hgy1⟩ := point_basic hr h1 hg1
  obtain ⟨hpos2, hgx2, hgy2⟩ := point_basic hr h2 hg2
  obtain ⟨hg21, heq1⟩ := point_norm hr h1 hg1
  obtain ⟨hg22, heq2⟩ := point_norm hr h2 hg2
  have hn : 0 < r / g ^ 2 := (pos_of_sq_dvd hr hg21).2
  have : NeZero (r / g ^ 2) := ⟨hn.ne'⟩
  have hy1 := point_unit hr h1 hg1
  have hy2 := point_unit hr h2 hg2
  have hval := congrArg Prod.snd hs
  rw [slot_snd, slot_snd, hg1, hg2] at hval
  have hz : (((x1 / (g : ℤ)) * (y2 / (g : ℤ)) - (x2 / (g : ℤ)) * (y1 / (g : ℤ)) : ℤ) :
      ZMod (r / g ^ 2)) = 0 := by
    push_cast
    rw [zmod_cross hy1 hy2 (ZMod.val_injective _ hval)]
    ring
  have hu := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hx1 : (g : ℤ) * (x1 / (g : ℤ)) = x1 := Int.mul_ediv_cancel' hgx1
  have hy1' : (g : ℤ) * (y1 / (g : ℤ)) = y1 := Int.mul_ediv_cancel' hgy1
  have hx2 : (g : ℤ) * (x2 / (g : ℤ)) = x2 := Int.mul_ediv_cancel' hgx2
  have hy2' : (g : ℤ) * (y2 / (g : ℤ)) = y2 := Int.mul_ediv_cancel' hgy2
  have base : (x2, y2) = ((g : ℤ) * (x2 / (g : ℤ)), (g : ℤ) * (y2 / (g : ℤ))) :=
    Prod.ext hx2.symm hy2'.symm
  rcases fibre_core hd hn heq1 heq2 hu with h | h | h | h
  · rw [base, pair_scale h, hx1, hy1']
    exact Or.inl rfl
  · rw [base, pair_scale h, mul_neg, hx1, mul_neg, hy1']
    exact Or.inr (Or.inl rfl)
  · rw [base, pair_scale h, mul_neg, hy1', hx1]
    exact Or.inr (Or.inr (Or.inl rfl))
  · rw [base, pair_scale h, mul_neg, hx1, hy1']
    exact Or.inr (Or.inr (Or.inr rfl))

/-- The main counting bound over the natural numbers: at most four points of norm `r` per slot. -/
private theorem main_bound (d : ℕ) (hd : 0 < d) (r : ℕ) (hr : 0 < r) (V : Finset (ℤ × ℤ))
    (hV : ∀ v ∈ V, v.1 ^ 2 + (d : ℤ) * v.2 ^ 2 = (r : ℤ)) :
    V.card ≤ 4 * (pairs (S d) r).card := by
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun v => slot r v.1 v.2)
    (t := pairs (S d) r) ?_ 4 ?_
  · intro v hv
    obtain ⟨x, y⟩ := v
    have hvx : x ^ 2 + (d : ℤ) * y ^ 2 = (r : ℤ) := hV (x, y) hv
    exact slot_mem hr hvx
  · intro b hb
    show (V.filter (fun v => slot r v.1 v.2 = b)).card ≤ 4
    rcases (V.filter (fun v => slot r v.1 v.2 = b)).eq_empty_or_nonempty with h | ⟨v1, hv1⟩
    · simp [h]
    · obtain ⟨x1, y1⟩ := v1
      simp only [mem_filter] at hv1
      have hsub : (V.filter (fun v => slot r v.1 v.2 = b)) ⊆
          {(x1, y1), (-(x1 : ℤ), -y1), (-y1, x1), (y1, -x1)} := by
        intro v hv
        obtain ⟨x, y⟩ := v
        simp only [mem_filter] at hv
        have hs : slot r x y = slot r x1 y1 := hv.2.trans hv1.2.symm
        simp only [mem_insert, mem_singleton]
        have hvV : x ^ 2 + (d : ℤ) * y ^ 2 = (r : ℤ) := hV (x, y) hv.1
        have hv1V : x1 ^ 2 + (d : ℤ) * y1 ^ 2 = (r : ℤ) := hV (x1, y1) hv1.1
        exact slot_fibre hd hr hv1V hvV hs.symm
      calc
        (V.filter (fun v => slot r v.1 v.2 = b)).card ≤
            ({(x1, y1), (-(x1 : ℤ), -y1), (-y1, x1), (y1, -x1)} : Finset (ℤ × ℤ)).card :=
          card_le_card hsub
        _ ≤ 4 := card_quartet _ _ _ _
end E89dev

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro d hd hsd r hr V hV
  have hr' : 0 < r.natAbs := Int.natAbs_pos.2 hr.ne'
  have hV' : ∀ v ∈ V, v.1 ^ 2 + (d : ℤ) * v.2 ^ 2 = ((r.natAbs : ℕ) : ℤ) := by
    intro v hv
    rw [hV v hv, Int.natAbs_of_nonneg hr.le]
  have h1 := E89dev.main_bound d hd r.natAbs hr' V hV'
  have h2 := E89dev.slots_card_le d r.natAbs hsd hr'
  have h3 := E89dev.pairs_sqf_card_le r.natAbs hr'
  omega
