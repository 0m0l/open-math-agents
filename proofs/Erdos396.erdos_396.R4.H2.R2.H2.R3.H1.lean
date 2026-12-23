import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R3
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from reductions/Erdos396.erdos_396.R4.H2.R2.H2.R3.H1.R1.lean

namespace OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3_H1_R1

open Finset

/-- In base q = p^h, discard multiples of q and numbers missing the digit
q-1. For large h the former have small density. For fixed h the latter
have density zero, by counting unrestricted strings in complete periods. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∀ K L : ℕ, 0 < L →
    ∃ h N : ℕ, 0 < h ∧ ∀ a T : ℕ, N ≤ T →
      ∃ E : Finset ℕ, K * E.card ≤ T ∧ ∀ z < L*T, z ∉ E →
        let m := a + z + 1
        let q := p^h
        ¬ q ∣ m ∧ ∃ j : ℕ, m / q^j % q = q-1

/-- A maximal base-p^h digit supplies h carries in doubling, enough to
cancel the p-part of a denominator whose valuation is less than h. -/
def H2 : Prop := ∀ p h m j : ℕ, p.Prime → 0 < h → 0 < m →
    ¬ p^h ∣ m → m / (p^h)^j % (p^h) = p^h-1 →
    ¬ p ∣ m / Nat.gcd m m.centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3.H1 := by
  intro digits cancel B L hL
  have sieve (b K : ℕ) : ∃ N : ℕ, ∀ a T : ℕ, N ≤ T →
      ∃ E : Finset ℕ, K * E.card ≤ T ∧ ∀ z < L*T, z ∉ E →
        ∀ p : ℕ, p.Prime → p ≤ b →
          ¬ p ∣ (a+z+1) / Nat.gcd (a+z+1) (a+z+1).centralBinom := by
    induction b generalizing K with
    | zero =>
      refine ⟨0, fun a T _ => ⟨∅, by simp, ?_⟩⟩
      intro z hz he p hp h
      have := hp.pos
      omega
    | succ b ih =>
      by_cases hb : (b+1).Prime
      · obtain ⟨M, prev⟩ := ih (2*K)
        obtain ⟨h,N,hh,next⟩ := digits (b+1) hb (2*K) L hL
        refine ⟨max M N, ?_⟩
        intro a T hT
        obtain ⟨E,hE,good⟩ := prev a T ((le_max_left _ _).trans hT)
        obtain ⟨F,hF,block⟩ := next a T ((le_max_right _ _).trans hT)
        refine ⟨E ∪ F, ?_, ?_⟩
        · have hc := Nat.mul_le_mul_left K (card_union_le E F)
          rw [Nat.mul_add] at hc
          rw [Nat.mul_assoc] at hE hF
          omega
        · intro z hz he p hp hpb
          by_cases heq : p = b+1
          · subst p
            obtain ⟨hd,j,hj⟩ := block z hz (fun h => he (mem_union_right _ h))
            exact cancel _ _ _ j hb hh (by omega) hd hj
          · exact good z hz (fun h => he (mem_union_left _ h)) p hp (by omega)
      · obtain ⟨M,prev⟩ := ih K
        refine ⟨M, ?_⟩
        intro a T hT
        obtain ⟨E,hE,good⟩ := prev a T hT
        refine ⟨E,hE,?_⟩
        intro z hz he p hp hpb
        have hne : p ≠ b+1 := fun h => hb (h ▸ hp)
        exact good z hz he p hp (by omega)
  obtain ⟨N,s⟩ := sieve B 2
  refine ⟨N, ?_⟩
  intro a T hT
  obtain ⟨E,hE,good⟩ := s a T hT
  refine ⟨E,hE,?_⟩
  intro z hz he
  by_contra hc
  obtain ⟨p,hp,hd,hf⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact good z hz he p hp (hp.dvd_factorial.mp hf) hd

end OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3_H1_R1


-- Adapted from proofs/Erdos396.erdos_396.R4.H2.R2.H2.R3.H1.R1.H1.lean
namespace Child0

open Finset

namespace OMAR4DigAux

theorem digit_mod (p c m r : ℕ) (hp : 0 < p) (hr : r < m) :
    (c % p ^ m) / p ^ r % p = c / p ^ r % p := by
  have h : p ^ m = p ^ r * p ^ (m - r) := by rw [← pow_add]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

theorem dcount (q : ℕ) (hq : 1 < q) :
    ∀ m, ((range (q ^ m)).filter (fun c => ∀ r < m, c / q ^ r % q ≠ q - 1)).card ≤ (q - 1) ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have hG : ((range q).filter (fun d => d ≠ q - 1)).card ≤ q - 1 := by
      calc _ ≤ (range (q - 1)).card := by
            apply card_le_card
            intro d hd
            rw [mem_filter, mem_range] at hd
            rw [mem_range]; omega
        _ = q - 1 := card_range _
    calc _ ≤ ((((range (q ^ m)).filter (fun c => ∀ r < m, c / q ^ r % q ≠ q - 1)) ×ˢ
          ((range q).filter (fun d => d ≠ q - 1))).image (fun x => x.1 + q ^ m * x.2)).card := by
          apply card_le_card
          intro c hc
          rw [mem_filter, mem_range] at hc
          rw [mem_image]
          have hpm : 0 < q ^ m := pow_pos (by omega) m
          have htop : c / q ^ m < q := by
            rw [Nat.div_lt_iff_lt_mul hpm, mul_comm, ← pow_succ]; exact hc.1
          refine ⟨(c % q ^ m, c / q ^ m), ?_, Nat.mod_add_div c (q ^ m)⟩
          rw [mem_product, mem_filter, mem_range, mem_filter, mem_range]
          refine ⟨⟨Nat.mod_lt _ hpm, fun r hr => ?_⟩, htop, ?_⟩
          · rw [digit_mod q c m r (by omega) hr]; exact hc.2 r (by omega)
          · have := hc.2 m (by omega)
            rwa [Nat.mod_eq_of_lt htop] at this
      _ ≤ _ := card_image_le
      _ = _ := card_product _ _
      _ ≤ (q - 1) ^ m * (q - 1) := Nat.mul_le_mul ih hG

theorem fib (Y Q A c : ℕ) (hQ : 0 < Q) :
    ((range Y).filter (fun z => (A + z) % Q = c)).card ≤ Y / Q + 1 := by
  calc ((range Y).filter (fun z => (A + z) % Q = c)).card ≤ (range (Y / Q + 1)).card := by
        refine card_le_card_of_injOn (fun z => z / Q) (fun z hz => ?_) (fun x hx y hy hxy => ?_)
        · rw [mem_coe, mem_filter, mem_range] at hz
          rw [mem_coe, mem_range]
          have := Nat.div_le_div_right (c := Q) hz.1.le
          show z / Q < Y / Q + 1
          omega
        · rw [mem_coe, mem_filter] at hx hy
          have h1 : x % Q = y % Q := by
            have h2 : A + x ≡ A + y [MOD Q] := hx.2.trans hy.2.symm
            exact Nat.ModEq.add_left_cancel' A h2
          have hxy' : x / Q = y / Q := hxy
          rw [← Nat.div_add_mod x Q, ← Nat.div_add_mod y Q, hxy', h1]
    _ = Y / Q + 1 := card_range _

theorem bern (q : ℕ) (hq : 1 ≤ q) : ∀ n, (q - 1) ^ n * (q - 1 + n) ≤ q ^ n * (q - 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, q = c + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : c ^ n * c * (c + (n + 1)) ≤ c ^ n * ((c + n) * (c + 1)) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    have h2 : c ^ n * ((c + n) * (c + 1)) ≤ (c + 1) ^ n * c * (c + 1) := by
      calc c ^ n * ((c + n) * (c + 1)) = c ^ n * (c + n) * (c + 1) := by ring
        _ ≤ (c + 1) ^ n * c * (c + 1) := Nat.mul_le_mul_right _ ih
    rw [pow_succ, pow_succ]
    calc c ^ n * c * (c + (n + 1)) ≤ (c + 1) ^ n * c * (c + 1) := h1.trans h2
      _ = (c + 1) ^ n * (c + 1) * c := by ring

end OMAR4DigAux

open OMAR4DigAux in
theorem result : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3_H1_R1.H1 := by
  intro p hp K L hL
  have hp2 := hp.two_le
  have hqbig : 4 * K * L + 2 < p ^ (4 * K * L + 2) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp2 _)
  have hB : (8 * K * L + 1) * (p ^ (4 * K * L + 2) - 1) ^ (8 * K * L * (p ^ (4 * K * L + 2) - 1)) ≤
      (p ^ (4 * K * L + 2)) ^ (8 * K * L * (p ^ (4 * K * L + 2) - 1)) := by
    have h := bern (p ^ (4 * K * L + 2)) (by omega) (8 * K * L * (p ^ (4 * K * L + 2) - 1))
    generalize p ^ (4 * K * L + 2) = q at h hqbig ⊢
    generalize (q - 1) ^ (8 * K * L * (q - 1)) = Z at h ⊢
    generalize q ^ (8 * K * L * (q - 1)) = W at h ⊢
    have e : q - 1 + 8 * K * L * (q - 1) = (q - 1) * (8 * K * L + 1) := by ring
    rw [e] at h
    have h' : (8 * K * L + 1) * Z * (q - 1) ≤ W * (q - 1) := by
      calc (8 * K * L + 1) * Z * (q - 1) = Z * ((q - 1) * (8 * K * L + 1)) := by ring
        _ ≤ W * (q - 1) := h
    exact Nat.le_of_mul_le_mul_right h' (by omega)
  refine ⟨4 * K * L + 2, 4 * K * (1 + (p ^ (4 * K * L + 2) - 1) ^ (8 * K * L * (p ^ (4 * K * L + 2) - 1))),
    by omega, fun a T hT => ?_⟩
  generalize hq : p ^ (4 * K * L + 2) = q at hqbig hB hT ⊢
  generalize hr : 8 * K * L * (q - 1) = r at hB hT ⊢
  refine ⟨(range (L * T)).filter (fun z => (a + 1 + z) % q = 0 ∨
      ∀ j < r, (a + 1 + z) % q ^ r / q ^ j % q ≠ q - 1), ?_, ?_⟩
  · have hQ : 0 < q ^ r := pow_pos (by omega) r
    have hE1 : ((range (L * T)).filter (fun z => (a + 1 + z) % q = 0)).card ≤ L * T / q + 1 :=
      fib (L * T) q (a + 1) 0 (by omega)
    have hE2 : ((range (L * T)).filter (fun z =>
        ∀ j < r, (a + 1 + z) % q ^ r / q ^ j % q ≠ q - 1)).card ≤
        (L * T / q ^ r + 1) * (q - 1) ^ r := by
      calc _ ≤ (L * T / q ^ r + 1) *
            ((range (q ^ r)).filter (fun c => ∀ j < r, c / q ^ j % q ≠ q - 1)).card := by
            apply card_le_mul_card_image_of_maps_to (f := fun z => (a + 1 + z) % q ^ r)
            · intro z hz
              rw [mem_filter] at hz ⊢
              exact ⟨mem_range.mpr (Nat.mod_lt _ hQ), hz.2⟩
            · intro c _
              refine le_trans (card_le_card ?_) (fib (L * T) (q ^ r) (a + 1) c hQ)
              intro z hz
              rw [mem_filter] at hz ⊢
              exact ⟨(mem_filter.mp hz.1).1, hz.2⟩
        _ ≤ _ := Nat.mul_le_mul_left _ (dcount q (by omega) r)
    have hsplit := card_union_le ((range (L * T)).filter (fun z => (a + 1 + z) % q = 0))
      ((range (L * T)).filter (fun z => ∀ j < r, (a + 1 + z) % q ^ r / q ^ j % q ≠ q - 1))
    rw [← filter_or] at hsplit
    have hX := Nat.div_mul_le_self (L * T) q
    have hY := Nat.div_mul_le_self (L * T) (q ^ r)
    generalize L * T / q = X at hE1 hX
    generalize L * T / q ^ r = Y at hE2 hY
    generalize (q - 1) ^ r = Z at hE2 hB hT
    generalize q ^ r = W at hB hY hQ hsplit hE2 ⊢
    have hA : 4 * (K * X) ≤ T := by
      have h1 : L * (4 * (K * X)) ≤ L * T := by
        calc L * (4 * (K * X)) = (4 * K * L) * X := by ring
          _ ≤ q * X := Nat.mul_le_mul_right _ (by omega)
          _ = X * q := by ring
          _ ≤ L * T := hX
      exact Nat.le_of_mul_le_mul_left h1 hL
    have hB2 : 4 * (K * (Z * Y)) ≤ T := by
      have h1 : W * (L * (4 * (K * (Z * Y)))) ≤ W * (L * T) := by
        calc W * (L * (4 * (K * (Z * Y)))) = (4 * K * L * Z) * (Y * W) := by ring
          _ ≤ (4 * K * L * Z) * (L * T) := Nat.mul_le_mul_left _ hY
          _ = (L * T) * (4 * K * L * Z) := by ring
          _ ≤ (L * T) * W := Nat.mul_le_mul_left _ (by
            have : 4 * K * L * Z ≤ (8 * K * L + 1) * Z := Nat.mul_le_mul_right _ (by nlinarith)
            omega)
          _ = W * (L * T) := by ring
      exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h1 hQ) hL
    have hC : 4 * (K * (1 + Z)) ≤ T := by
      have : 4 * K * (1 + Z) = 4 * (K * (1 + Z)) := by ring
      omega
    have hE : K * (((range (L * T)).filter (fun z => (a + 1 + z) % q = 0 ∨
        ∀ j < r, (a + 1 + z) % W / q ^ j % q ≠ q - 1)).card) ≤ K * ((X + 1) + (Y + 1) * Z) :=
      Nat.mul_le_mul_left _ (by omega)
    have e : K * ((X + 1) + (Y + 1) * Z) = K * X + K * (1 + Z) + K * (Z * Y) := by ring
    exact le_trans hE (show K * ((X + 1) + (Y + 1) * Z) ≤ T by omega)
  · intro z hz hzE
    dsimp only
    have h1 : ¬ ((a + 1 + z) % q = 0 ∨ ∀ j < r, (a + 1 + z) % q ^ r / q ^ j % q ≠ q - 1) :=
      fun h => hzE (mem_filter.mpr ⟨mem_range.mpr hz, h⟩)
    push_neg at h1
    obtain ⟨h2, j, hj, hdig⟩ := h1
    rw [digit_mod q (a + 1 + z) r j (by omega) hj] at hdig
    rw [show a + z + 1 = a + 1 + z by ring]
    refine ⟨fun hd => h2 ?_, j, hdig⟩
    obtain ⟨c, hc⟩ := hd
    rw [hc, Nat.mul_mod_right]

end Child0

-- Adapted from proofs/Erdos396.erdos_396.R4.H2.R2.H2.R3.H1.R1.H2.lean
namespace Child1

lemma E396W_digit (p h t x : ℕ) (hp : 2 ≤ p) (ht : t ≤ h) (hx : x % p ^ h = p ^ h - 1) :
    x % p ^ t = p ^ t - 1 := by
  have hdvd : p ^ t ∣ p ^ h := pow_dvd_pow p ht
  rw [← Nat.mod_mod_of_dvd x hdvd, hx]
  have hA : 1 ≤ p ^ t := Nat.one_le_pow _ _ (by omega)
  have hB : 1 ≤ p ^ (h - t) := Nat.one_le_pow _ _ (by omega)
  have hAB : p ^ t * p ^ (h - t) = p ^ h := by rw [← pow_add, Nat.add_sub_cancel' ht]
  have hAB1 : 1 ≤ p ^ t * p ^ (h - t) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e : p ^ h - 1 = (p ^ t - 1) + p ^ t * (p ^ (h - t) - 1) := by
    rw [← hAB]
    zify [hA, hB, hAB1]
    ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem result : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3_H1_R1.H2 := by
  intro p h m j hp hh hm hnd hdig
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  set v := padicValNat p m with hvdef
  have hv : v < h := by
    by_contra hc
    push_neg at hc
    exact hnd ((pow_dvd_pow p hc).trans pow_padicValNat_dvd)
  have hC0 : m.centralBinom ≠ 0 := Nat.centralBinom_ne_zero m
  have hC : h ≤ padicValNat p m.centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      padicValNat_choose' (b := h * j + h + 1 + Nat.log p (m + m)) (by omega)]
    have hsub : Finset.Ico (h * j + 1) (h * j + h + 1) ⊆
        (Finset.Ico 1 (h * j + h + 1 + Nat.log p (m + m))).filter
          (fun i => p ^ i ≤ m % p ^ i + m % p ^ i) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨t, rfl⟩ : ∃ t, i = h * j + t := ⟨i - h * j, by omega⟩
      have ht1 : 1 ≤ t := by omega
      have hth : t ≤ h := by omega
      have hx : m / p ^ (h * j) % p ^ h = p ^ h - 1 := by rw [pow_mul]; exact hdig
      have hd := E396W_digit p h t _ hp2 hth hx
      have hmod : m % p ^ (h * j + t) = m % p ^ (h * j) + p ^ (h * j) * (m / p ^ (h * j) % p ^ t) := by
        rw [pow_add, Nat.mod_mul]
      rw [hd] at hmod
      have hQ : 2 ≤ p ^ t := le_trans hp2 (by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ t := Nat.pow_le_pow_right (by omega) ht1)
      have hP : 0 < p ^ (h * j) := by positivity
      obtain ⟨Q1, hQ1⟩ : ∃ Q1, p ^ t = Q1 + 1 := ⟨p ^ t - 1, by omega⟩
      rw [hQ1, Nat.add_sub_cancel] at hmod
      rw [hmod, pow_add, hQ1]
      have h3 : p ^ (h * j) ≤ p ^ (h * j) * Q1 := Nat.le_mul_of_pos_right _ (by omega)
      rw [mul_add, mul_one]
      generalize p ^ (h * j) * Q1 = X at *
      generalize m % p ^ (h * j) = a at *
      omega
    calc h = (Finset.Ico (h * j + 1) (h * j + h + 1)).card := by simp
      _ ≤ _ := Finset.card_le_card hsub
  intro hdvd
  have hg : p ^ v ∣ Nat.gcd m m.centralBinom :=
    Nat.dvd_gcd pow_padicValNat_dvd ((padicValNat_dvd_iff_le hC0).mpr (by omega))
  have hmg : m = Nat.gcd m m.centralBinom * (m / Nat.gcd m m.centralBinom) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left m m.centralBinom)).symm
  have : p ^ (v + 1) ∣ m := by
    rw [pow_succ, hmg]
    exact mul_dvd_mul hg hdvd
  exact pow_succ_padicValNat_not_dvd hm.ne' this

end Child1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3.H1 :=
  OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3_H1_R1.main Child0.result Child1.result
