import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1

/-!
Abundancy contradiction for `closes [(3, 2, true), (5, 1, true), (7, 1, true)] 505 5 (10 ^ 21)`.

The three fixed prime-power slots contribute `σ(3² * 5 * 7) / (3² * 5 * 7) = 624 / 315 = 208 / 105`,
and the five remaining odd primes `≥ 505` must be at least `509, 521, 523, 541, 547`, giving
`σ(n)/n < (208/105) * (509/508) * (521/520) * (523/522) * (541/540) * (547/546) < 2`,
contradicting `n.Weird`.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.Abund505

open Finset ArithmeticFunction

private lemma mul_geom_lt (p e : ℕ) (hp : 2 ≤ p) :
    (p - 1) * ∑ k ∈ range (e + 1), p ^ k < p * p ^ e := by
  have h1 : (p - 1) * ∑ k ∈ range (e + 1), p ^ k = p ^ (e + 1) - 1 := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [sum_range_succ, mul_add, ih]
      have ha : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
      have hc : p ^ (e + 1 + 1) = p * p ^ (e + 1) := pow_succ' p (e + 1)
      have hb : p ^ (e + 1) ≤ p * p ^ (e + 1) := Nat.le_mul_of_pos_left _ (by omega)
      rw [Nat.sub_mul, one_mul, hc]
      omega
  have h2 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
  rw [h1, ← pow_succ' p e]
  omega

private lemma sigma_step_lt {q p e : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) (hp : p.Prime) :
    (q - 1) * sigma 1 (p ^ e) < q * p ^ e := by
  rw [sigma_one_apply_prime_pow hp]
  have h1 := mul_geom_lt p e hp.two_le
  have h2 : (q - 1) * p ≤ q * (p - 1) := by
    rcases q with _ | q; · omega
    rcases p with _ | p; · omega
    simp only [Nat.add_sub_cancel]
    nlinarith
  have h3 : 0 < q - 1 := by omega
  have h4 : 0 < p - 1 := by have := hp.two_le; omega
  have hm : (p - 1) * ((q - 1) * ∑ k ∈ range (e + 1), p ^ k) < (p - 1) * (q * p ^ e) := by
    calc (p - 1) * ((q - 1) * ∑ k ∈ range (e + 1), p ^ k)
        = (q - 1) * ((p - 1) * ∑ k ∈ range (e + 1), p ^ k) := by ring
      _ < ((q - 1) * p) * p ^ e := by
          rw [mul_assoc]
          exact Nat.mul_lt_mul_of_pos_left h1 h3
      _ ≤ (q * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ h2
      _ = (p - 1) * (q * p ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left hm

private lemma mul_lt_mul_nat {a b c d : ℕ} (ha : a < b) (hc : c < d) : a * c < b * d := by
  nlinarith

private lemma xs_eq : ∀ {xs : List (ℕ × ℕ)},
    List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3, 2, true), (5, 1, true), (7, 1, true)] xs →
    xs = [(3, 2), (5, 1), (7, 1)]
  | [(a0, b0), (a1, b1), (a2, b2)], h => by
    simp only [List.forall₂_cons] at h
    rcases h with ⟨⟨_, h0a, _, h0t⟩, ⟨_, h1a, _, h1t⟩, ⟨_, h2a, _, h2t⟩, _⟩
    have e0 : b0 = 2 := (h0t (by simp)).symm
    have e1 : b1 = 1 := (h1t (by simp)).symm
    have e2 : b2 = 1 := (h2t (by simp)).symm
    subst e0 e1 e2 h0a h1a h2a
    rfl
  | [], h => by cases h
  | [_], h => by cases h with | cons _ h1 => cases h1
  | [_, _], h => by cases h with | cons _ h1 => cases h1 with | cons _ h2 => cases h2
  | _ :: _ :: _ :: _ :: _, h => by
    cases h with | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with | cons _ h3 => cases h3

private lemma ys_eq : ∀ {ys : List (ℕ × ℕ)}, ys.length = 5 →
    ∃ p0 e0 p1 e1 p2 e2 p3 e3 p4 e4,
      ys = [(p0, e0), (p1, e1), (p2, e2), (p3, e3), (p4, e4)]
  | [(p0, e0), (p1, e1), (p2, e2), (p3, e3), (p4, e4)], _ =>
    ⟨p0, e0, p1, e1, p2, e2, p3, e3, p4, e4, rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | [_, _, _, _], h => by simp at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp only [List.length_cons] at h; omega

private lemma coprime_list_pow {p e : ℕ} (hp : p.Prime) : ∀ {ts : List (ℕ × ℕ)},
    (∀ x ∈ ts, x.1.Prime) → (∀ x ∈ ts, p < x.1) →
    Nat.Coprime (p ^ e) (ts.map fun (q, f) => q ^ f).prod
  | [], _, _ => by simp
  | (q, f) :: ts, hts, hlt => by
    have hq : q.Prime := hts (q, f) (by simp)
    have hne : p ≠ q := (hlt (q, f) (by simp)).ne
    have h1 : Nat.Coprime (p ^ e) (q ^ f) :=
      (hp.coprime_iff_not_dvd.mpr fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)).pow e f
    simp only [List.map_cons, List.prod_cons]
    exact h1.mul_right (coprime_list_pow hp
      (fun x hx => hts x (List.mem_cons_of_mem _ hx))
      (fun x hx => hlt x (List.mem_cons_of_mem _ hx)))

private lemma sigma_prod_eq : ∀ {l : List (ℕ × ℕ)},
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    sigma 1 (l.map fun (p, e) => p ^ e).prod =
      (l.map fun (p, e) => sigma 1 (p ^ e)).prod
  | [], _, _ => by simp
  | (p, e) :: ts, hpr, hpw => by
    simp only [List.pairwise_cons] at hpw
    have hp : p.Prime := hpr (p, e) (by simp)
    have hcop := coprime_list_pow (e := e) hp
      (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) hpw.1
    have ih := sigma_prod_eq (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) hpw.2
    simp only [List.map_cons, List.prod_cons]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, ih]

theorem h2Proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hpr, hpw⟩ n _ hw _
  have hxs_eq := xs_eq hxs
  obtain ⟨p0, e0, p1, e1, p2, e2, p3, e3, p4, e4, hys_eq⟩ := ys_eq hlen
  have hsig := sigma_prod_eq hpr hpw
  rw [hys_eq] at hys
  dsimp only [List.foldr] at hys
  rcases hys with ⟨hc0, _, pr0, odd0, _, hc1, _, pr1, odd1, _, hc2, _, pr2, _, _,
    hc3, _, pr3, odd3, _, hc4, _, pr4, odd4, _, _⟩
  have q0 : 509 ≤ p0 := by
    by_contra! h
    obtain ⟨k, rfl⟩ := odd0
    have : k = 252 ∨ k = 253 := by omega
    rcases this with rfl | rfl <;> norm_num at pr0
  have q1 : 521 ≤ p1 := by
    by_contra! h
    obtain ⟨k, rfl⟩ := odd1
    have : k = 255 ∨ k = 256 ∨ k = 257 ∨ k = 258 ∨ k = 259 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num at pr1
  have q2 : 523 ≤ p2 := by omega
  have q3 : 541 ≤ p3 := by
    by_contra! h
    obtain ⟨k, rfl⟩ := odd3
    have : k = 262 ∨ k = 263 ∨ k = 264 ∨ k = 265 ∨ k = 266 ∨ k = 267 ∨ k = 268 ∨ k = 269 := by
      omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at pr3
  have q4 : 547 ≤ p4 := by
    by_contra! h
    obtain ⟨k, rfl⟩ := odd4
    have : k = 271 ∨ k = 272 := by omega
    rcases this with rfl | rfl <;> norm_num at pr4
  have l0 := sigma_step_lt (e := e0) (by decide : 2 ≤ 509) q0 pr0
  have l1 := sigma_step_lt (e := e1) (by decide : 2 ≤ 521) q1 pr1
  have l2 := sigma_step_lt (e := e2) (by decide : 2 ≤ 523) q2 pr2
  have l3 := sigma_step_lt (e := e3) (by decide : 2 ≤ 541) q3 pr3
  have l4 := sigma_step_lt (e := e4) (by decide : 2 ≤ 547) q4 pr4
  have lall := mul_lt_mul_nat l0 (mul_lt_mul_nat l1 (mul_lt_mul_nat l2 (mul_lt_mul_nat l3 l4)))
  have hs3 : sigma 1 (3 ^ 2) = 13 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    norm_num [sum_range_succ, sum_range_zero]
  have hs5 : sigma 1 (5 ^ 1) = 6 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    norm_num [sum_range_succ, sum_range_zero]
  have hs7 : sigma 1 (7 ^ 1) = 8 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
    norm_num [sum_range_succ, sum_range_zero]
  have hAb : 2 * ((xs ++ ys).map fun (p, e) => p ^ e).prod <
      sigma 1 ((xs ++ ys).map fun (p, e) => p ^ e).prod := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hw.1
  rw [hsig, hxs_eq, hys_eq] at hAb
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, hs3, hs5, hs7] at hAb
  set P := p0 ^ e0 * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * p4 ^ e4)))
  set S := sigma 1 (p0 ^ e0) * (sigma 1 (p1 ^ e1) * (sigma 1 (p2 ^ e2) *
    (sigma 1 (p3 ^ e3) * sigma 1 (p4 ^ e4))))
  have h624 : 2 * (315 * P) < 624 * S := by
    calc 2 * (315 * P) = 2 * (3 ^ 2 * (5 ^ 1 * (7 ^ 1 * P))) := by ring
      _ < 13 * (6 * (8 * S)) := hAb
      _ = 624 * S := by ring
  have h1 : 2 * 315 * (508 * 520 * 522 * 540 * 546) * P <
      624 * (508 * 520 * 522 * 540 * 546) * S := by
    calc 2 * 315 * (508 * 520 * 522 * 540 * 546) * P
        = (508 * 520 * 522 * 540 * 546) * (2 * (315 * P)) := by ring
      _ < (508 * 520 * 522 * 540 * 546) * (624 * S) :=
          Nat.mul_lt_mul_of_pos_left h624 (by positivity)
      _ = 624 * (508 * 520 * 522 * 540 * 546) * S := by ring
  have h2 : 624 * (508 * 520 * 522 * 540 * 546) * S <
      624 * (509 * 521 * 523 * 541 * 547) * P := by
    have hstep : 508 * 520 * 522 * 540 * 546 * S < 509 * 521 * 523 * 541 * 547 * P := by
      calc 508 * 520 * 522 * 540 * 546 * S
          = (509 - 1) * sigma 1 (p0 ^ e0) * ((521 - 1) * sigma 1 (p1 ^ e1) *
              ((523 - 1) * sigma 1 (p2 ^ e2) * ((541 - 1) * sigma 1 (p3 ^ e3) *
              ((547 - 1) * sigma 1 (p4 ^ e4))))) := by ring
        _ < 509 * p0 ^ e0 * (521 * p1 ^ e1 * (523 * p2 ^ e2 * (541 * p3 ^ e3 *
              (547 * p4 ^ e4)))) := lall
        _ = 509 * 521 * 523 * 541 * 547 * P := by ring
    calc 624 * (508 * 520 * 522 * 540 * 546) * S
        = 624 * (508 * 520 * 522 * 540 * 546 * S) := by ring
      _ < 624 * (509 * 521 * 523 * 541 * 547 * P) :=
          Nat.mul_lt_mul_of_pos_left hstep (by positivity)
      _ = 624 * (509 * 521 * 523 * 541 * 547) * P := by ring
  have hfinal : 2 * 315 * (508 * 520 * 522 * 540 * 546) * P <
      624 * (509 * 521 * 523 * 541 * 547) * P := h1.trans h2
  have hnum := Nat.lt_of_mul_lt_mul_right hfinal
  norm_num at hnum

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.Abund505

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.Abund505.h2Proof
