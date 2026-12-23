import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_R2

/-!
Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H2.R2.H2:
Closes closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1213,1,false),(1217,1,false)] 1219 2 (10^21).
Every odd primitive abundant number n = 3 * 5 * 7 * 11 * 1213^e5 * 1217^e6 * p7^e7 * p8^e8 < 10^21
with 1219 <= p7 < p8 (so 1223 <= p7 <= 2096 by primality and abundancy) is proved pseudoperfect via
excess % 12 = 6, a 21-divisor bitmask DP + 42-step greedy extension on B = 1155 * 1213 * 1217
(covering [274, 1145], [1486, 2359], all k < 3588 with k % 12 = 6 except {2370, 3582}, and
[3588, 1701770000]), closing low hole 3582 via p7 + (3582 - p7), low hole 2370 via p7 + (2370 - p7)
for p7 >= 1225 and exact sigma elimination for p7 = 1223, and multiplicative prime lifting by p7 and p8.
-/

namespace OMA.E470P5_1213_1217

open Finset

private abbrev sigma (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

private lemma sigma_eq_sum_divisors (n : ℕ) : sigma n = ∑ d ∈ n.divisors, d := by
  simp [sigma, ArithmeticFunction.sigma_apply]

private lemma sigma_eq_sum_proper_add {n : ℕ} (_hn : 0 < n) :
    sigma n = (∑ d ∈ n.properDivisors, d) + n := by
  rw [sigma_eq_sum_divisors, ← Nat.sum_divisors_eq_sum_properDivisors_add_self]

private lemma sigma_abundant_iff {n : ℕ} (hn : 0 < n) :
    n.Abundant ↔ 2 * n < sigma n := by
  unfold Nat.Abundant
  rw [sigma_eq_sum_proper_add hn]
  omega

private lemma sigma_deficient_iff {n : ℕ} (hn : 0 < n) :
    n.Deficient ↔ sigma n < 2 * n := by
  unfold Nat.Deficient
  rw [sigma_eq_sum_proper_add hn]
  omega

private lemma sigma_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma (a * b) = sigma a * sigma b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma sigma_prime_pow_sum {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) = ∑ i ∈ range (e + 1), p ^ i := by
  rw [sigma_eq_sum_divisors, Nat.divisors_prime_pow hp, sum_map]
  rfl

private lemma sigma_prime_pow_one {p : ℕ} (hp : p.Prime) : sigma (p ^ 1) = p + 1 := by
  rw [sigma_prime_pow_sum hp]
  simp [Finset.sum_range_succ]
  omega

private lemma sigma_prime_pow_two {p : ℕ} (hp : p.Prime) : sigma (p ^ 2) = p * p + p + 1 := by
  rw [sigma_prime_pow_sum hp]
  simp [Finset.sum_range_succ]
  ring

private lemma sigma_1155 : sigma 1155 = 2304 := by
  have h1 : (1155 : ℕ) = 3 * (5 * (7 * 11)) := by norm_num
  rw [h1,
    sigma_mul_of_coprime (by decide : Nat.Coprime 3 (5 * (7 * 11))),
    sigma_mul_of_coprime (by decide : Nat.Coprime 5 (7 * 11)),
    sigma_mul_of_coprime (by decide : Nat.Coprime 7 11)]
  have s3 : sigma 3 = 4 := by
    have := sigma_prime_pow_one (by decide : Nat.Prime 3); simpa using this
  have s5 : sigma 5 = 6 := by
    have := sigma_prime_pow_one (by decide : Nat.Prime 5); simpa using this
  have s7 : sigma 7 = 8 := by
    have := sigma_prime_pow_one (by decide : Nat.Prime 7); simpa using this
  have s11 : sigma 11 = 12 := by
    have := sigma_prime_pow_one (by decide : Nat.Prime 11); simpa using this
  rw [s3, s5, s7, s11]

private lemma sigma_prime_pow_step {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    sigma (p ^ e) = p * sigma (p ^ (e - 1)) + 1 := by
  rw [sigma_prime_pow_sum hp, sigma_prime_pow_sum hp]
  have h1 : e = (e - 1) + 1 := by omega
  conv_lhs => rw [h1]
  rw [sum_range_succ', pow_zero]
  have h2 : ∑ k ∈ range ((e - 1) + 1), p ^ (k + 1) = p * ∑ k ∈ range ((e - 1) + 1), p ^ k := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [pow_succ']
  rw [h2]

private lemma sigma_prime_pow_bound {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) * (p - 1) < p ^ e * p := by
  rw [sigma_prime_pow_sum hp]
  have hgeom : ∀ k, (∑ i ∈ range (k + 1), p ^ i) * (p - 1) + 1 = p ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      have := hp.one_lt
      simp
      omega
    | succ k ih =>
      rw [sum_range_succ, add_mul]
      have h1 : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1 + 1) := by
        have hp1 : 1 ≤ p := hp.pos
        calc p ^ (k + 1) * (p - 1) + p ^ (k + 1)
            = p ^ (k + 1) * (p - 1 + 1) := by ring
          _ = p ^ (k + 1) * p := by rw [Nat.sub_add_cancel hp1]
          _ = p ^ (k + 1 + 1) := (pow_succ p (k + 1)).symm
      omega
  have := hgeom e
  rw [pow_succ] at this
  omega

private lemma sigma_prime_pow_bound_le {p e c : ℕ} (hp : p.Prime) (hc : 2 ≤ c) (hcp : c ≤ p) :
    sigma (p ^ e) * (c - 1) < p ^ e * c := by
  have h1 := sigma_prime_pow_bound (e := e) hp
  have h2 : sigma (p ^ e) * (p - 1) * (c - 1) < p ^ e * p * (c - 1) :=
    Nat.mul_lt_mul_of_pos_right h1 (by omega)
  have h3 : p * (c - 1) ≤ (p - 1) * c := by
    have hp1 : 1 ≤ p := hp.pos
    have hc1 : 1 ≤ c := by omega
    zify [hp1, hc1]
    nlinarith
  have h4 : p ^ e * p * (c - 1) ≤ p ^ e * c * (p - 1) := by
    calc p ^ e * p * (c - 1) = p ^ e * (p * (c - 1)) := by ring
      _ ≤ p ^ e * ((p - 1) * c) := Nat.mul_le_mul_left _ h3
      _ = p ^ e * c * (p - 1) := by ring
  have h5 : sigma (p ^ e) * (c - 1) * (p - 1) < p ^ e * c * (p - 1) := by
    have hl : sigma (p ^ e) * (c - 1) * (p - 1) = sigma (p ^ e) * (p - 1) * (c - 1) := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_right h5

private lemma pseudoperfect_of_excess_subset {n : ℕ} (hn : 0 < n) (s : Finset ℕ)
    (hs : s ⊆ n.properDivisors) (hsum : s.sum id = sigma n - 2 * n)
    (hab : 2 * n < sigma n) : n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ s, sdiff_subset, ?_⟩
  have hsplit := sum_sdiff hs (f := id)
  have htot : ∑ d ∈ n.properDivisors, d = sigma n - n := by
    have := sigma_eq_sum_proper_add hn
    omega
  change ∑ i ∈ n.properDivisors \ s, id i = n
  change (∑ i ∈ n.properDivisors \ s, id i) + s.sum id = ∑ d ∈ n.properDivisors, d at hsplit
  omega

-- Bitmask DP and greedy extension for proper divisors of B = 1155 * 1213 * 1217

private def reachMask (ws : List ℕ) : ℕ :=
  ws.foldl (fun acc w => acc ||| (acc <<< w)) 1

private def extendR (L : ℕ) : ℕ → List ℕ → Option ℕ
  | R, [] => some R
  | R, w :: ws => if w ≤ R - L + 1 then extendR L (R + w) ws else none

private def isStrictlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => (a < b) && isStrictlySorted (b :: t)

private def insSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insSorted x ys

private def sortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insSorted x (sortNat xs)

private def d1155 : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def allPropDivs : List ℕ :=
  sortNat (d1155 ++ d1155.map (1213 * ·) ++ d1155.map (1217 * ·) ++ (d1155.dropLast).map (1213 * 1217 * ·))

private def checkB : Bool :=
  let ds := allPropDivs
  let B := 1155 * 1213 * 1217
  let init := ds.take 21
  let rest := ds.drop 21
  let m := reachMask init
  let S0 := init.sum
  let R0 := S0 - 3588
  isStrictlySorted ds &&
  ds.all (fun d => 0 < d && B % d == 0 && d < B) &&
  (3588 ≤ R0) &&
  (List.range (R0 + 1)).all (fun k =>
    if k < 3588 then
      if (274 ≤ k && k ≤ 1145) || (1486 ≤ k && k ≤ 2359) then m.testBit k
      else (k % 12 != 6) || (k == 2370) || (k == 3582) || m.testBit k
    else m.testBit k) &&
  match extendR 3588 R0 rest with
  | some R' => 1701770000 ≤ R'
  | none => false

private theorem checkB_true : checkB = true := by decide +kernel

private lemma isStrictlySorted_pairwise : ∀ l : List ℕ, isStrictlySorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    unfold isStrictlySorted at h
    rw [Bool.and_eq_true] at h
    have hab : a < b := by simpa using h.1
    have hbt := isStrictlySorted_pairwise (b :: t) h.2
    refine List.pairwise_cons.mpr ⟨?_, hbt⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hab
    · exact hab.trans ((List.pairwise_cons.mp hbt).1 x hxt)

private lemma reachMask_sound : ∀ {ws : List ℕ}, ws.Nodup →
    ∀ {k : ℕ}, (reachMask ws).testBit k = true → ∃ s ⊆ ws.toFinset, s.sum id = k := by
  intro ws
  refine List.reverseRecOn ws ?_ ?_
  · intro _ k hk
    unfold reachMask at hk
    simp only [List.foldl_nil] at hk
    have hk0 : k = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hk
    subst hk0
    exact ⟨∅, empty_subset _, rfl⟩
  · intro ws w ih hnd k hk
    unfold reachMask at hk
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hk
    have hnd_ws : ws.Nodup := hnd.sublist (List.sublist_append_left ws [w])
    have hw_not : w ∉ ws := by
      intro hmem
      rw [List.nodup_append] at hnd
      exact hnd.2.2 w hmem w (List.mem_singleton_self w) rfl
    rw [Nat.testBit_or, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · obtain ⟨s, hs, hsum⟩ := ih hnd_ws h1
      exact ⟨s, hs.trans (by intro x hx; simp [List.mem_toFinset.mp hx]), hsum⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨s, hs, hsum⟩ := ih hnd_ws h2.2
      have hw_not_s : w ∉ s := fun hw => hw_not (List.mem_toFinset.mp (hs hw))
      refine ⟨insert w s, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hxs
        · simp
        · simp [List.mem_toFinset.mp (hs hxs)]
      · rw [sum_insert hw_not_s, hsum]; dsimp; omega

private def CoversInterval (A : Finset ℕ) (L R : ℕ) : Prop :=
  ∀ x, L ≤ x → x ≤ R → ∃ s ⊆ A, s.sum id = x

private lemma coversInterval_insert {A : Finset ℕ} {L R w : ℕ}
    (hcov : CoversInterval A L R) (hw_not : w ∉ A) (hw_le : w ≤ R - L + 1) (hLR : L ≤ R) :
    CoversInterval (insert w A) L (R + w) := by
  intro x hx_lo hx_hi
  by_cases hxr : x ≤ R
  · obtain ⟨s, hs, hsum⟩ := hcov x hx_lo hxr
    exact ⟨s, hs.trans (subset_insert w A), hsum⟩
  · have hsub_lo : L ≤ x - w := by omega
    have hsub_hi : x - w ≤ R := by omega
    obtain ⟨s, hs, hsum⟩ := hcov (x - w) hsub_lo hsub_hi
    have hw_not_s : w ∉ s := fun h => hw_not (hs h)
    refine ⟨insert w s, insert_subset_insert w hs, ?_⟩
    rw [sum_insert hw_not_s, hsum]; dsimp; omega

private lemma extendR_sound : ∀ (ws : List ℕ) (A : Finset ℕ) (L R R' : ℕ),
    L ≤ R → CoversInterval A L R → ws.Nodup → Disjoint A ws.toFinset →
    extendR L R ws = some R' → CoversInterval (A ∪ ws.toFinset) L R'
  | [], A, L, R, R', _, hcov, _, _, h => by
    simp only [extendR, Option.some.injEq] at h
    subst h
    simpa using hcov
  | w :: ws, A, L, R, R', hLR, hcov, hnd, hdisj, h => by
    unfold extendR at h
    by_cases hle : w ≤ R - L + 1
    · rw [if_pos hle] at h
      rw [List.nodup_cons] at hnd
      have hw_not_A : w ∉ A := by
        intro hw
        exact Finset.disjoint_left.mp hdisj hw (List.mem_toFinset.mpr List.mem_cons_self)
      have hcov1 := coversInterval_insert hcov hw_not_A hle hLR
      have hdisj1 : Disjoint (insert w A) ws.toFinset := by
        rw [Finset.disjoint_left]
        intro x hx hws
        rcases mem_insert.mp hx with rfl | hxA
        · exact hnd.1 (List.mem_toFinset.mp hws)
        · exact Finset.disjoint_left.mp hdisj hxA (List.mem_toFinset.mpr (List.mem_cons_of_mem w (List.mem_toFinset.mp hws)))
      have hcov2 := extendR_sound ws (insert w A) L (R + w) R' (by omega) hcov1 hnd.2 hdisj1 h
      have hunion : insert w A ∪ ws.toFinset = A ∪ (w :: ws).toFinset := by
        ext x; simp
      rwa [hunion] at hcov2
    · rw [if_neg hle] at h; cases h

private lemma checkB_sound (hchk : checkB = true) :
    ∃ A0 : Finset ℕ,
      (∀ z ∈ A0, 0 < z ∧ z ∣ 1155 * 1213 * 1217 ∧ z < 1155 * 1213 * 1217) ∧
      (∀ k, k < 3588 → k % 12 = 6 → k ≠ 2370 → k ≠ 3582 → ∃ s ⊆ A0, s.sum id = k) ∧
      CoversInterval A0 274 1145 ∧
      CoversInterval A0 1486 2359 ∧
      CoversInterval A0 3588 1701770000 := by
  unfold checkB at hchk
  set ds := allPropDivs
  set B := 1155 * 1213 * 1217
  set init := ds.take 21
  set rest := ds.drop 21
  set R0 := init.sum - 3588
  obtain ⟨hchk, hext⟩ := Bool.and_eq_true_iff.mp hchk
  obtain ⟨hchk, hrange⟩ := Bool.and_eq_true_iff.mp hchk
  obtain ⟨hchk, hR0⟩ := Bool.and_eq_true_iff.mp hchk
  obtain ⟨hsort, hdvd_all⟩ := Bool.and_eq_true_iff.mp hchk
  have hR0_ge : 3588 ≤ R0 := decide_eq_true_eq.mp hR0
  have hpw := isStrictlySorted_pairwise ds hsort
  have hnd_ds : ds.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have hds_eq : init ++ rest = ds := List.take_append_drop 21 ds
  rw [← hds_eq, List.nodup_append] at hnd_ds
  obtain ⟨hnd_init, hnd_rest, hdisj_list⟩ := hnd_ds
  have hdisj : Disjoint init.toFinset rest.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hdisj_list x (List.mem_toFinset.mp hx1) x (List.mem_toFinset.mp hx2) rfl
  have hcov_init : CoversInterval init.toFinset 3588 R0 := by
    intro k hk_lo hk_hi
    have hmem : k ∈ List.range (R0 + 1) := List.mem_range.mpr (by omega)
    have hbit := List.all_eq_true.mp hrange k hmem
    have hnot : ¬ (k < 3588) := by omega
    simp only [hnot, ite_false] at hbit
    exact reachMask_sound hnd_init hbit
  have hcov_mid1 : CoversInterval init.toFinset 274 1145 := by
    intro k hk_lo hk_hi
    have hmem : k ∈ List.range (R0 + 1) := List.mem_range.mpr (by omega)
    have hbit := List.all_eq_true.mp hrange k hmem
    have hk_lt : k < 3588 := by omega
    have hmid : ((decide (274 ≤ k) && decide (k ≤ 1145)) || (decide (1486 ≤ k) && decide (k ≤ 2359))) = true := by
      simp [hk_lo, hk_hi]
    simp only [hk_lt, ite_true, hmid] at hbit
    exact reachMask_sound hnd_init hbit
  have hcov_mid2 : CoversInterval init.toFinset 1486 2359 := by
    intro k hk_lo hk_hi
    have hmem : k ∈ List.range (R0 + 1) := List.mem_range.mpr (by omega)
    have hbit := List.all_eq_true.mp hrange k hmem
    have hk_lt : k < 3588 := by omega
    have hmid : ((decide (274 ≤ k) && decide (k ≤ 1145)) || (decide (1486 ≤ k) && decide (k ≤ 2359))) = true := by
      simp [hk_lo, hk_hi]
    simp only [hk_lt, ite_true, hmid] at hbit
    exact reachMask_sound hnd_init hbit
  have hcov_mod12 : ∀ k, k < 3588 → k % 12 = 6 → k ≠ 2370 → k ≠ 3582 → ∃ s ⊆ init.toFinset, s.sum id = k := by
    intro k hk_lt hk_mod hne1 hne2
    have hmem : k ∈ List.range (R0 + 1) := List.mem_range.mpr (by omega)
    have hbit := List.all_eq_true.mp hrange k hmem
    simp only [hk_lt, ite_true] at hbit
    by_cases hmid : (274 ≤ k ∧ k ≤ 1145) ∨ (1486 ≤ k ∧ k ≤ 2359)
    · have hb : ((decide (274 ≤ k) && decide (k ≤ 1145)) || (decide (1486 ≤ k) && decide (k ≤ 2359))) = true := by
        rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      simp only [hb, ite_true] at hbit
      exact reachMask_sound hnd_init hbit
    · have hb : ((decide (274 ≤ k) && decide (k ≤ 1145)) || (decide (1486 ≤ k) && decide (k ≤ 2359))) = false := by
        have hnot1 : ¬ (274 ≤ k ∧ k ≤ 1145) := fun h => hmid (Or.inl h)
        have hnot2 : ¬ (1486 ≤ k ∧ k ≤ 2359) := fun h => hmid (Or.inr h)
        have hb1 : (decide (274 ≤ k) && decide (k ≤ 1145)) = false := by
          by_cases h1 : 274 ≤ k
          · have h2 : ¬ k ≤ 1145 := fun h => hnot1 ⟨h1, h⟩; simp [h1, h2]
          · simp [h1]
        have hb2 : (decide (1486 ≤ k) && decide (k ≤ 2359)) = false := by
          by_cases h1 : 1486 ≤ k
          · have h2 : ¬ k ≤ 2359 := fun h => hnot2 ⟨h1, h⟩; simp [h1, h2]
          · simp [h1]
        simp [hb1, hb2]
      simp only [hb, Bool.false_eq_true, ite_false, Bool.or_eq_true, bne_iff_ne, ne_eq, hk_mod,
        not_true_eq_false, beq_iff_eq, hne1, hne2, false_or] at hbit
      exact reachMask_sound hnd_init hbit
  generalize hex_eq : extendR 3588 R0 rest = opt at hext
  cases opt with
  | none =>
    exact absurd hext Bool.false_ne_true
  | some R' =>
    have hR'_ge : 1701770000 ≤ R' := decide_eq_true_eq.mp hext
    have hcov_all := extendR_sound rest init.toFinset 3588 R0 R' hR0_ge hcov_init hnd_rest hdisj hex_eq
    refine ⟨init.toFinset ∪ rest.toFinset, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      have hz_ds : z ∈ ds := by
        rw [← hds_eq, List.mem_append]
        rcases mem_union.mp hz with h1 | h2
        · exact Or.inl (List.mem_toFinset.mp h1)
        · exact Or.inr (List.mem_toFinset.mp h2)
      have hprop := List.all_eq_true.mp hdvd_all z hz_ds
      obtain ⟨h12, hlt⟩ := Bool.and_eq_true_iff.mp hprop
      obtain ⟨hpos, hmod⟩ := Bool.and_eq_true_iff.mp h12
      exact ⟨decide_eq_true_eq.mp hpos, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod), decide_eq_true_eq.mp hlt⟩
    · intro k hk_lt hk_mod hne1 hne2
      obtain ⟨s, hs, hsum⟩ := hcov_mod12 k hk_lt hk_mod hne1 hne2
      exact ⟨s, hs.trans subset_union_left, hsum⟩
    · intro x hx_lo hx_hi
      obtain ⟨s, hs, hsum⟩ := hcov_mid1 x hx_lo hx_hi
      exact ⟨s, hs.trans subset_union_left, hsum⟩
    · intro x hx_lo hx_hi
      obtain ⟨s, hs, hsum⟩ := hcov_mid2 x hx_lo hx_hi
      exact ⟨s, hs.trans subset_union_left, hsum⟩
    · intro x hx_lo hx_hi
      exact hcov_all x hx_lo (hx_hi.trans hR'_ge)

-- Multiplicative prime lifting

private lemma covers_mul_prime {A : Finset ℕ} {M q L R : ℕ}
    (hA_dvd : ∀ z ∈ A, 0 < z ∧ z ∣ M ∧ z < M)
    (hcov : CoversInterval A L R) (hL : 1 ≤ L)
    (hq_pr : q.Prime) (hq_ndvd : ¬ q ∣ M) (hov : q * L + L ≤ R + 1) :
    ∃ A' : Finset ℕ,
      (∀ z ∈ A', 0 < z ∧ z ∣ M * q ∧ z < M * q) ∧
      CoversInterval A' L (q * R) := by
  let S := A.image (q * ·)
  have hdisj : Disjoint A S := by
    rw [Finset.disjoint_left]
    intro z hzA hzS
    simp only [S, mem_image] at hzS
    obtain ⟨w, _, rfl⟩ := hzS
    exact hq_ndvd ((dvd_mul_right q w).trans (hA_dvd (q * w) hzA).2.1)
  refine ⟨A ∪ S, ?_, ?_⟩
  · intro z hz
    rcases mem_union.mp hz with hzA | hzS
    · obtain ⟨hpos, hdvd, hlt⟩ := hA_dvd z hzA
      have hM_lt : M < M * q := lt_mul_of_one_lt_right (lt_trans hpos hlt) hq_pr.one_lt
      exact ⟨hpos, hdvd.trans (dvd_mul_right M q), hlt.trans hM_lt⟩
    · simp only [S, mem_image] at hzS
      obtain ⟨w, hwA, rfl⟩ := hzS
      obtain ⟨hpos, hdvd, hlt⟩ := hA_dvd w hwA
      refine ⟨Nat.mul_pos hq_pr.pos hpos, ?_, ?_⟩
      · rw [mul_comm M q]; exact Nat.mul_dvd_mul_left q hdvd
      · rw [mul_comm M q]; exact Nat.mul_lt_mul_of_pos_left hlt hq_pr.pos
  · intro x hx_lo hx_hi
    by_cases hxr : x ≤ R
    · obtain ⟨s, hs, hsum⟩ := hcov x hx_lo hxr
      exact ⟨s, hs.trans subset_union_left, hsum⟩
    · set s2 := (x - L) / q
      set s1 := L + (x - L) % q
      have hs2_lo : L ≤ s2 := by
        dsimp [s2]
        rw [Nat.le_div_iff_mul_le hq_pr.pos]
        have : L * q = q * L := mul_comm L q
        omega
      have hs2_hi : s2 ≤ R := by
        dsimp [s2]
        have h1 : x - L < q * R + q := by omega
        have h2 : x - L < (R + 1) * q := by nlinarith
        have h3 := (Nat.div_lt_iff_lt_mul hq_pr.pos).mpr h2
        omega
      have hmod_lt : (x - L) % q < q := Nat.mod_lt (x - L) hq_pr.pos
      have hs1_lo : L ≤ s1 := by dsimp [s1]; omega
      have hs1_hi : s1 ≤ R := by
        have hq_le : q ≤ q * L := Nat.le_mul_of_pos_right q hL
        dsimp [s1]; omega
      obtain ⟨t1, ht1, hsum1⟩ := hcov s1 hs1_lo hs1_hi
      obtain ⟨t2, ht2, hsum2⟩ := hcov s2 hs2_lo hs2_hi
      have hdisj_t : Disjoint t1 (t2.image (q * ·)) :=
        hdisj.mono ht1 (image_subset_image ht2)
      refine ⟨t1 ∪ t2.image (q * ·), union_subset_union ht1 (image_subset_image ht2), ?_⟩
      rw [sum_union hdisj_t, hsum1]
      have hsum_img : (t2.image (q * ·)).sum id = q * s2 := by
        rw [sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hq_pr.pos hab)]
        change ∑ x ∈ t2, q * id x = q * s2
        rw [← mul_sum, hsum2]
      rw [hsum_img]
      have hdivmod := Nat.div_add_mod (x - L) q
      dsimp [s1, s2]
      omega

private lemma excess_lt_two_mul_of_prime_pow {n q e m : ℕ}
    (hq : q.Prime) (he : 1 ≤ e) (hcop : Nat.Coprime (q ^ e) m)
    (hnm : n = q ^ e * m) (hm_pos : 0 < m)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma n - 2 * n < 2 * m := by
  have h1_lt_qe : 1 < q ^ e := one_lt_pow₀ hq.one_lt (by omega)
  have hm_prop : m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hnm]
    exact ⟨dvd_mul_left m (q ^ e), lt_mul_of_one_lt_left hm_pos h1_lt_qe⟩
  have hqm_prop : q ^ (e - 1) * m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hnm]
    have hpow_eq : q ^ e = q ^ (e - 1) * q := by
      have : e = (e - 1) + 1 := by omega
      conv_lhs => rw [this]
      exact pow_succ q (e - 1)
    refine ⟨⟨q, by rw [hpow_eq]; ring⟩, ?_⟩
    rw [hpow_eq]
    have hpos : 0 < q ^ (e - 1) * m := Nat.mul_pos (pow_pos hq.pos (e - 1)) hm_pos
    have : q ^ (e - 1) * q * m = (q ^ (e - 1) * m) * q := by ring
    rw [this]
    exact lt_mul_of_one_lt_right hpos hq.one_lt
  have hdef_m : sigma m < 2 * m := (sigma_deficient_iff hm_pos).mp (hdef m hm_prop)
  have hdef_qm : sigma (q ^ (e - 1) * m) < 2 * (q ^ (e - 1) * m) :=
    (sigma_deficient_iff (Nat.mul_pos (pow_pos hq.pos (e - 1)) hm_pos)).mp (hdef _ hqm_prop)
  have hcop_prev : Nat.Coprime (q ^ (e - 1)) m :=
    (hcop.coprime_dvd_left (Nat.pow_dvd_pow q (by omega)))
  rw [sigma_mul_of_coprime hcop_prev] at hdef_qm
  have hsig_n : sigma n = q * (sigma (q ^ (e - 1)) * sigma m) + sigma m := by
    rw [hnm, sigma_mul_of_coprime hcop, sigma_prime_pow_step hq he]; ring
  have hq_mul : q * (q ^ (e - 1) * m) = n := by
    rw [hnm]
    have hpow_eq : q ^ e = q * q ^ (e - 1) := by
      have : e = (e - 1) + 1 := by omega
      conv_lhs => rw [this]
      exact pow_succ' q (e - 1)
    rw [hpow_eq]; ring
  have hlt1 : q * (sigma (q ^ (e - 1)) * sigma m) < 2 * n := by
    calc q * (sigma (q ^ (e - 1)) * sigma m)
        < q * (2 * (q ^ (e - 1) * m)) := Nat.mul_lt_mul_of_pos_left hdef_qm hq.pos
      _ = 2 * (q * (q ^ (e - 1) * m)) := by ring
      _ = 2 * n := by rw [hq_mul]
  omega

private lemma coprime_1155_of_prime_ge {p : ℕ} (hp : p.Prime) (hge : 13 ≤ p) :
    Nat.Coprime 1155 p := by
  have h3 : ¬ p ∣ 3 := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h; omega
  have h5 : ¬ p ∣ 5 := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h; omega
  have h7 : ¬ p ∣ 7 := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h; omega
  have h11 : ¬ p ∣ 11 := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp h; omega
  have hndvd : ¬ p ∣ 1155 := by
    intro h
    have h1 : p ∣ 3 * (5 * (7 * 11)) := by simpa using h
    rcases hp.dvd_mul.mp h1 with h3' | h5711
    · exact h3 h3'
    · rcases hp.dvd_mul.mp h5711 with h5' | h711
      · exact h5 h5'
      · rcases hp.dvd_mul.mp h711 with h7' | h11'
        · exact h7 h7'
        · exact h11 h11'
  exact (hp.coprime_iff_not_dvd.mpr hndvd).symm

-- Elimination of excess = 2370 when p7 = 1223

private lemma no_excess_2370_at_1223 {n e5 e6 e7 p8 e8 : ℕ}
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hp8_pr : p8.Prime) (hp8_ge : 1225 ≤ p8)
    (hr_le : 1213 ^ (e5 - 1) * 1217 ^ (e6 - 1) * 1223 ^ (e7 - 1) * p8 ^ (e8 - 1) ≤ 391475)
    (hn_eq : n = 1155 * (1213 ^ e5 * (1217 ^ e6 * (1223 ^ e7 * p8 ^ e8))))
    (hsig_n : sigma n = 2304 * (sigma (1213 ^ e5) * (sigma (1217 ^ e6) * (sigma (1223 ^ e7) * sigma (p8 ^ e8)))))
    (hab : 2 * n < sigma n) (hex : sigma n - 2 * n = 2370) : False := by
  have hp5_pr : Nat.Prime 1213 := by norm_num
  have hp6_pr : Nat.Prime 1217 := by norm_num
  have hp7_pr : Nat.Prime 1223 := by norm_num
  have hsum_le : (e5 - 1) + (e6 - 1) + (e7 - 1) + (e8 - 1) ≤ 1 := by
    by_contra hgt
    have hk2 : 2 ≤ (e5 - 1) + (e6 - 1) + (e7 - 1) + (e8 - 1) := by omega
    have hpow_le : 1213 ^ 2 ≤ 1213 ^ ((e5 - 1) + (e6 - 1) + (e7 - 1) + (e8 - 1)) :=
      Nat.pow_le_pow_right (by decide) hk2
    have hpow_split : 1213 ^ ((e5 - 1) + (e6 - 1) + (e7 - 1) + (e8 - 1)) =
        1213 ^ (e5 - 1) * 1213 ^ (e6 - 1) * 1213 ^ (e7 - 1) * 1213 ^ (e8 - 1) := by
      simp [pow_add]
    have hmono : 1213 ^ (e5 - 1) * 1213 ^ (e6 - 1) * 1213 ^ (e7 - 1) * 1213 ^ (e8 - 1) ≤
        1213 ^ (e5 - 1) * 1217 ^ (e6 - 1) * 1223 ^ (e7 - 1) * p8 ^ (e8 - 1) := by
      have h1 : 1213 ^ (e6 - 1) ≤ 1217 ^ (e6 - 1) := Nat.pow_le_pow_left (by decide) _
      have h2 : 1213 ^ (e7 - 1) ≤ 1223 ^ (e7 - 1) := Nat.pow_le_pow_left (by decide) _
      have h3 : 1213 ^ (e8 - 1) ≤ p8 ^ (e8 - 1) := Nat.pow_le_pow_left (by omega) _
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) h3
    have hcontra : 1213 ^ 2 ≤ 391475 := (hpow_le.trans (hpow_split ▸ hmono)).trans hr_le
    norm_num at hcontra
  have hsig_eq : sigma n = 2 * n + 2370 := by omega
  have hcases :
      (e5 = 1 ∧ e6 = 1 ∧ e7 = 1 ∧ e8 = 1) ∨
      (e5 = 2 ∧ e6 = 1 ∧ e7 = 1 ∧ e8 = 1) ∨
      (e5 = 1 ∧ e6 = 2 ∧ e7 = 1 ∧ e8 = 1) ∨
      (e5 = 1 ∧ e6 = 1 ∧ e7 = 2 ∧ e8 = 1) ∨
      (e5 = 1 ∧ e6 = 1 ∧ e7 = 1 ∧ e8 = 2) := by omega
  rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rw [sigma_prime_pow_one hp5_pr, sigma_prime_pow_one hp6_pr, sigma_prime_pow_one hp7_pr,
        sigma_prime_pow_one hp8_pr] at hsig_n
    rw [hsig_n, hn_eq] at hsig_eq
    norm_num at hsig_eq
    omega
  · rw [sigma_prime_pow_two hp5_pr, sigma_prime_pow_one hp6_pr, sigma_prime_pow_one hp7_pr,
        sigma_prime_pow_one hp8_pr] at hsig_n
    rw [hsig_n, hn_eq] at hsig_eq
    norm_num at hsig_eq
    omega
  · rw [sigma_prime_pow_one hp5_pr, sigma_prime_pow_two hp6_pr, sigma_prime_pow_one hp7_pr,
        sigma_prime_pow_one hp8_pr] at hsig_n
    rw [hsig_n, hn_eq] at hsig_eq
    norm_num at hsig_eq
    omega
  · rw [sigma_prime_pow_one hp5_pr, sigma_prime_pow_one hp6_pr, sigma_prime_pow_two hp7_pr,
        sigma_prime_pow_one hp8_pr] at hsig_n
    rw [hsig_n, hn_eq] at hsig_eq
    norm_num at hsig_eq
    omega
  · rw [sigma_prime_pow_one hp5_pr, sigma_prime_pow_one hp6_pr, sigma_prime_pow_one hp7_pr,
        sigma_prime_pow_two hp8_pr] at hsig_n
    rw [hsig_n, hn_eq] at hsig_eq
    have hquad : 575643138 * (p8 * p8) = 4169940590592 * p8 + 4169940588222 := by
      have h1 : 4169940590592 * (p8 * p8 + p8 + 1) = 4170516233730 * (p8 * p8) + 2370 := by
        have hsq : p8 ^ 2 = p8 * p8 := sq p8
        rw [hsq] at hsig_eq
        linarith
      omega
    by_cases hle : p8 ≤ 7244
    · have h1 : 575643138 * p8 ≤ 4169940590592 + 18301080 := by omega
      have h2 : 575643138 * (p8 * p8) ≤ (4169940590592 + 18301080) * p8 := by
        have : 575643138 * (p8 * p8) = (575643138 * p8) * p8 := by ring
        rw [this]; exact Nat.mul_le_mul_right p8 h1
      have h3 : (4169940590592 + 18301080) * p8 = 4169940590592 * p8 + 18301080 * p8 := by ring
      have h4 : 18301080 * p8 ≤ 18301080 * 7244 := Nat.mul_le_mul_left _ hle
      omega
    · have hge : 7245 ≤ p8 := by omega
      have h1 : 4169940590592 + 593944218 ≤ 575643138 * p8 := by omega
      have h2 : (4169940590592 + 593944218) * p8 ≤ 575643138 * (p8 * p8) := by
        have : 575643138 * (p8 * p8) = (575643138 * p8) * p8 := by ring
        rw [this]; exact Nat.mul_le_mul_right p8 h1
      have h3 : (4169940590592 + 593944218) * p8 = 4169940590592 * p8 + 593944218 * p8 := by ring
      have h4 : 593944218 * 7245 ≤ 593944218 * p8 := Nat.mul_le_mul_left _ hge
      omega

-- Core solver for (p5, p6) = (1213, 1217)

private lemma solve_1213_1217 {e5 e6 p7 e7 p8 e8 : ℕ}
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8)
    (hp7_ge_raw : 1219 ≤ p7) (hp7_odd : Odd p7)
    (hp7_pr : p7.Prime) (hp8_pr : p8.Prime)
    (h78 : p7 + 2 ≤ p8)
    (hn_lt : 3 * 5 * 7 * 11 * 1213 ^ e5 * 1217 ^ e6 * p7 ^ e7 * p8 ^ e8 < 10 ^ 21)
    (hab : (3 * 5 * 7 * 11 * 1213 ^ e5 * 1217 ^ e6 * p7 ^ e7 * p8 ^ e8).Abundant)
    (hdef : ∀ d ∈ (3 * 5 * 7 * 11 * 1213 ^ e5 * 1217 ^ e6 * p7 ^ e7 * p8 ^ e8).properDivisors, d.Deficient) :
    (3 * 5 * 7 * 11 * 1213 ^ e5 * 1217 ^ e6 * p7 ^ e7 * p8 ^ e8).Pseudoperfect := by
  set n := 3 * 5 * 7 * 11 * 1213 ^ e5 * 1217 ^ e6 * p7 ^ e7 * p8 ^ e8
  have hp5_pr : Nat.Prime 1213 := by norm_num
  have hp6_pr : Nat.Prime 1217 := by norm_num
  have hp7_ge : 1223 ≤ p7 := by
    have h1219 : p7 ≠ 1219 := by
      intro h; subst h; norm_num at hp7_pr
    have h1221 : p7 ≠ 1221 := by
      intro h; subst h; norm_num at hp7_pr
    obtain ⟨k, hk⟩ := hp7_odd
    omega
  have hp8_ge : 1225 ≤ p8 := by omega
  have hn_eq : n = 1155 * (1213 ^ e5 * (1217 ^ e6 * (p7 ^ e7 * p8 ^ e8))) := by dsimp [n]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos (by decide) (Nat.mul_pos (pow_pos hp5_pr.pos e5)
      (Nat.mul_pos (pow_pos hp6_pr.pos e6) (Nat.mul_pos (pow_pos hp7_pr.pos e7) (pow_pos hp8_pr.pos e8))))
  have hab_ineq : 2 * n < sigma n := (sigma_abundant_iff hn_pos).mp hab
  have hcop_56 : Nat.Coprime (1213 ^ e5) (1217 ^ e6) :=
    (((Nat.coprime_primes hp5_pr hp6_pr).mpr (by decide)).pow_left e5).pow_right e6
  have hcop_57 : Nat.Coprime (1213 ^ e5) (p7 ^ e7) :=
    (((Nat.coprime_primes hp5_pr hp7_pr).mpr (by omega)).pow_left e5).pow_right e7
  have hcop_58 : Nat.Coprime (1213 ^ e5) (p8 ^ e8) :=
    (((Nat.coprime_primes hp5_pr hp8_pr).mpr (by omega)).pow_left e5).pow_right e8
  have hcop_67 : Nat.Coprime (1217 ^ e6) (p7 ^ e7) :=
    (((Nat.coprime_primes hp6_pr hp7_pr).mpr (by omega)).pow_left e6).pow_right e7
  have hcop_68 : Nat.Coprime (1217 ^ e6) (p8 ^ e8) :=
    (((Nat.coprime_primes hp6_pr hp8_pr).mpr (by omega)).pow_left e6).pow_right e8
  have hcop_78 : Nat.Coprime (p7 ^ e7) (p8 ^ e8) :=
    (((Nat.coprime_primes hp7_pr hp8_pr).mpr (by omega)).pow_left e7).pow_right e8
  have hcop_1155_5 : Nat.Coprime 1155 (1213 ^ e5) := (coprime_1155_of_prime_ge hp5_pr (by decide)).pow_right e5
  have hcop_1155_6 : Nat.Coprime 1155 (1217 ^ e6) := (coprime_1155_of_prime_ge hp6_pr (by decide)).pow_right e6
  have hcop_1155_7 : Nat.Coprime 1155 (p7 ^ e7) := (coprime_1155_of_prime_ge hp7_pr (by omega)).pow_right e7
  have hcop_1155_8 : Nat.Coprime 1155 (p8 ^ e8) := (coprime_1155_of_prime_ge hp8_pr (by omega)).pow_right e8
  have hsig_n : sigma n = 2304 * (sigma (1213 ^ e5) * (sigma (1217 ^ e6) * (sigma (p7 ^ e7) * sigma (p8 ^ e8)))) := by
    rw [hn_eq,
      sigma_mul_of_coprime (hcop_1155_5.mul_right (hcop_1155_6.mul_right (hcop_1155_7.mul_right hcop_1155_8))),
      sigma_1155,
      sigma_mul_of_coprime (hcop_56.mul_right (hcop_57.mul_right hcop_58)),
      sigma_mul_of_coprime (hcop_67.mul_right hcop_68),
      sigma_mul_of_coprime hcop_78]
  set excess := sigma n - 2 * n
  have hex_mod12 : excess % 12 = 6 := by
    have h12_sig : 12 ∣ sigma n := by
      rw [hsig_n]; exact dvd_mul_of_dvd_left (by decide : 12 ∣ 2304) _
    have h3_n : 3 ∣ n := by
      rw [hn_eq]; exact dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _
    have hodd_n : Odd n := by
      have hp8_odd : Odd p8 := hp8_pr.odd_of_ne_two (by omega)
      rw [hn_eq]
      exact (by decide : Odd 1155).mul ((Odd.pow (by decide : Odd 1213)).mul
        ((Odd.pow (by decide : Odd 1217)).mul ((hp7_odd.pow).mul hp8_odd.pow)))
    obtain ⟨k1, hk1⟩ := h12_sig
    obtain ⟨k2, hk2⟩ := h3_n
    obtain ⟨k3, hk3⟩ := hodd_n
    omega
  -- Upper bound p7 <= 2096 from abundancy
  have hp7_le : p7 ≤ 2096 := by
    by_contra hgt
    have h5 := sigma_prime_pow_bound (e := e5) hp5_pr
    have h6 := sigma_prime_pow_bound (e := e6) hp6_pr
    have h7 := sigma_prime_pow_bound_le (e := e7) (c := 2097) hp7_pr (by decide) (by omega)
    have h8 := sigma_prime_pow_bound_le (e := e8) (c := 2097) hp8_pr (by decide) (by omega)
    have h78_lt : (sigma (p7 ^ e7) * 2096) * (sigma (p8 ^ e8) * 2096) < (p7 ^ e7 * 2097) * (p8 ^ e8 * 2097) :=
      Nat.mul_lt_mul'' h7 h8
    have h678_lt : (sigma (1217 ^ e6) * 1216) * ((sigma (p7 ^ e7) * 2096) * (sigma (p8 ^ e8) * 2096)) <
        (1217 ^ e6 * 1217) * ((p7 ^ e7 * 2097) * (p8 ^ e8 * 2097)) :=
      Nat.mul_lt_mul'' h6 h78_lt
    have h5678_lt : (sigma (1213 ^ e5) * 1212) * ((sigma (1217 ^ e6) * 1216) * ((sigma (p7 ^ e7) * 2096) * (sigma (p8 ^ e8) * 2096))) <
        (1213 ^ e5 * 1213) * ((1217 ^ e6 * 1217) * ((p7 ^ e7 * 2097) * (p8 ^ e8 * 2097))) :=
      Nat.mul_lt_mul'' h5 h678_lt
    have hfull : sigma n * (1155 * 1212 * 1216 * 2096 * 2096) < n * (2304 * 1213 * 1217 * 2097 * 2097) := by
      have hl : sigma n * (1155 * 1212 * 1216 * 2096 * 2096) =
          (2304 * 1155) * ((sigma (1213 ^ e5) * 1212) * ((sigma (1217 ^ e6) * 1216) * ((sigma (p7 ^ e7) * 2096) * (sigma (p8 ^ e8) * 2096)))) := by
        rw [hsig_n]; ring
      have hr : n * (2304 * 1213 * 1217 * 2097 * 2097) =
          (2304 * 1155) * ((1213 ^ e5 * 1213) * ((1217 ^ e6 * 1217) * ((p7 ^ e7 * 2097) * (p8 ^ e8 * 2097)))) := by
        rw [hn_eq]; ring
      rw [hl, hr]
      exact Nat.mul_lt_mul_of_pos_left h5678_lt (by decide)
    have hconst : 2304 * 1213 * 1217 * 2097 * 2097 < 2 * (1155 * 1212 * 1216 * 2096 * 2096) := by norm_num
    have hlt2 : n * (2304 * 1213 * 1217 * 2097 * 2097) < 2 * n * (1155 * 1212 * 1216 * 2096 * 2096) := by
      have : 2 * n * (1155 * 1212 * 1216 * 2096 * 2096) = n * (2 * (1155 * 1212 * 1216 * 2096 * 2096)) := by ring
      rw [this]
      exact Nat.mul_lt_mul_of_pos_left hconst hn_pos
    have hlt3 : sigma n * (1155 * 1212 * 1216 * 2096 * 2096) < 2 * n * (1155 * 1212 * 1216 * 2096 * 2096) :=
      lt_trans hfull hlt2
    have := Nat.lt_of_mul_lt_mul_right hlt3
    omega
  set B := 1155 * 1213 * 1217
  set r := 1213 ^ (e5 - 1) * 1217 ^ (e6 - 1) * p7 ^ (e7 - 1) * p8 ^ (e8 - 1)
  have hr_pos : 0 < r :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp5_pr.pos _) (pow_pos hp6_pr.pos _))
      (pow_pos hp7_pr.pos _)) (pow_pos hp8_pr.pos _)
  have hsplit : n = B * p7 * p8 * r := by
    have h5e : 1213 ^ e5 = 1213 * 1213 ^ (e5 - 1) := by
      have : e5 = (e5 - 1) + 1 := by omega
      conv_lhs => rw [this]; exact pow_succ' 1213 (e5 - 1)
    have h6e : 1217 ^ e6 = 1217 * 1217 ^ (e6 - 1) := by
      have : e6 = (e6 - 1) + 1 := by omega
      conv_lhs => rw [this]; exact pow_succ' 1217 (e6 - 1)
    have h7e : p7 ^ e7 = p7 * p7 ^ (e7 - 1) := by
      have : e7 = (e7 - 1) + 1 := by omega
      conv_lhs => rw [this]; exact pow_succ' p7 (e7 - 1)
    have h8e : p8 ^ e8 = p8 * p8 ^ (e8 - 1) := by
      have : e8 = (e8 - 1) + 1 := by omega
      conv_lhs => rw [this]; exact pow_succ' p8 (e8 - 1)
    rw [hn_eq, h5e, h6e, h7e, h8e]; dsimp [B, r]; ring
  have hB_eq : B = 1705035255 := rfl
  have hp8_le : p8 ≤ 479556939 := by
    have h1 : 1705035255 * 1223 * p8 ≤ B * p7 * p8 := by
      have : 1705035255 * 1223 ≤ B * p7 := by rw [hB_eq]; exact Nat.mul_le_mul_left _ hp7_ge
      exact Nat.mul_le_mul_right p8 this
    have h2 : B * p7 * p8 ≤ n := by rw [hsplit]; exact Nat.le_mul_of_pos_right _ hr_pos
    have h3 : 1705035255 * 1223 * p8 < 10 ^ 21 := lt_of_le_of_lt (h1.trans h2) hn_lt
    omega
  have hr_le : r ≤ 391475 := by
    have h1 : 1705035255 * 1223 * 1225 * r ≤ B * p7 * p8 * r := by
      have h12 : 1705035255 * 1223 ≤ B * p7 := by rw [hB_eq]; exact Nat.mul_le_mul_left _ hp7_ge
      have h123 : 1705035255 * 1223 * 1225 ≤ B * p7 * p8 := Nat.mul_le_mul h12 hp8_ge
      exact Nat.mul_le_mul_right r h123
    rw [← hsplit] at h1
    have h2 : 1705035255 * 1223 * 1225 * r < 10 ^ 21 := lt_of_le_of_lt h1 hn_lt
    omega
  have hp7_ndvd_B : ¬ p7 ∣ B := by
    intro h
    have h1 : p7 ∣ 1155 * (1213 * 1217) := by dsimp [B] at h; rw [← mul_assoc]; exact h
    rcases hp7_pr.dvd_mul.mp h1 with h1155 | h56
    · have hcop := coprime_1155_of_prime_ge hp7_pr (by omega)
      exact hp7_pr.not_dvd_one (hcop.symm.dvd_of_dvd_mul_right (by simpa using h1155 : p7 ∣ 1 * 1155))
    · rcases hp7_pr.dvd_mul.mp h56 with h5 | h6
      · have := (Nat.prime_dvd_prime_iff_eq hp7_pr hp5_pr).mp h5; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp7_pr hp6_pr).mp h6; omega
  obtain ⟨A0, hA0_dvd, hA0_mod12, hA0_mid1, hA0_mid2, hA0_cov⟩ := checkB_sound checkB_true
  have hA0_prop : A0 ⊆ n.properDivisors := by
    intro z hz
    obtain ⟨_, hdvd, hlt⟩ := hA0_dvd z hz
    rw [Nat.mem_properDivisors]
    refine ⟨hdvd.trans ⟨p7 * p8 * r, by rw [hsplit]; ring⟩, ?_⟩
    have hB_le_n : B ≤ n := by
      rw [hsplit]
      have : 1 ≤ p7 * p8 * r := Nat.mul_pos (Nat.mul_pos hp7_pr.pos hp8_pr.pos) hr_pos
      calc B = B * 1 := (mul_one B).symm
        _ ≤ B * (p7 * p8 * r) := Nat.mul_le_mul_left B this
        _ = B * p7 * p8 * r := by ring
    exact lt_of_lt_of_le hlt hB_le_n
  have hp7_prop : p7 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨B * p8 * r, by rw [hsplit]; ring⟩, ?_⟩
    rw [hsplit]
    have h1 : 1 < B * p8 * r := by
      have hB1 : 1 < B := by omega
      have hp8r : 1 ≤ p8 * r := Nat.mul_pos hp8_pr.pos hr_pos
      have : B * p8 * r = B * (p8 * r) := by ring
      rw [this]; exact lt_of_lt_of_le hB1 (Nat.le_mul_of_pos_right B hp8r)
    have : B * p7 * p8 * r = p7 * (B * p8 * r) := by ring
    rw [this]; exact lt_mul_of_one_lt_right hp7_pr.pos h1
  by_cases hex_lt : excess < 3588
  · by_cases hex_3582 : excess = 3582
    · obtain ⟨s, hs, hsum⟩ := hA0_mid2 (excess - p7) (by omega) (by omega)
      have hp7_not_s : p7 ∉ s := fun hmem => hp7_ndvd_B (hA0_dvd p7 (hs hmem)).2.1
      refine pseudoperfect_of_excess_subset hn_pos (insert p7 s) (insert_subset hp7_prop (hs.trans hA0_prop)) ?_ hab_ineq
      rw [sum_insert hp7_not_s, hsum]; dsimp; omega
    · by_cases hex_2370 : excess = 2370
      · by_cases hp7_1223 : p7 = 1223
        · subst hp7_1223
          exact False.elim (no_excess_2370_at_1223 he5 he6 he7 he8 hp8_pr hp8_ge hr_le hn_eq hsig_n hab_ineq hex_2370)
        · have hp7_ge_1225 : 1225 ≤ p7 := by obtain ⟨k, hk⟩ := hp7_odd; omega
          obtain ⟨s, hs, hsum⟩ := hA0_mid1 (excess - p7) (by omega) (by omega)
          have hp7_not_s : p7 ∉ s := fun hmem => hp7_ndvd_B (hA0_dvd p7 (hs hmem)).2.1
          refine pseudoperfect_of_excess_subset hn_pos (insert p7 s) (insert_subset hp7_prop (hs.trans hA0_prop)) ?_ hab_ineq
          rw [sum_insert hp7_not_s, hsum]; dsimp; omega
      · obtain ⟨s, hs, hsum⟩ := hA0_mod12 excess hex_lt hex_mod12 hex_2370 hex_3582
        exact pseudoperfect_of_excess_subset hn_pos s (hs.trans hA0_prop) hsum hab_ineq
  · have hov7 : p7 * 3588 + 3588 ≤ 1701770000 + 1 := by omega
    obtain ⟨A1, hA1_dvd, hA1_cov⟩ := covers_mul_prime hA0_dvd hA0_cov (by decide) hp7_pr hp7_ndvd_B hov7
    have hp8_ndvd_Bp7 : ¬ p8 ∣ B * p7 := by
      intro h
      rcases hp8_pr.dvd_mul.mp h with hB | hp7d
      · have h1 : p8 ∣ 1155 * (1213 * 1217) := by dsimp [B] at hB; rw [← mul_assoc]; exact hB
        rcases hp8_pr.dvd_mul.mp h1 with h1155 | h56
        · have hcop := coprime_1155_of_prime_ge hp8_pr (by omega)
          exact hp8_pr.not_dvd_one (hcop.symm.dvd_of_dvd_mul_right (by simpa using h1155 : p8 ∣ 1 * 1155))
        · rcases hp8_pr.dvd_mul.mp h56 with h5 | h6
          · have := (Nat.prime_dvd_prime_iff_eq hp8_pr hp5_pr).mp h5; omega
          · have := (Nat.prime_dvd_prime_iff_eq hp8_pr hp6_pr).mp h6; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp8_pr hp7_pr).mp hp7d; omega
    have hov8 : p8 * 3588 + 3588 ≤ p7 * 1701770000 + 1 := by
      have h1 : p8 * 3588 + 3588 ≤ 479556939 * 3588 + 3588 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right 3588 hp8_le) 3588
      have h2 : 479556939 * 3588 + 3588 ≤ 1223 * 1701770000 + 1 := by norm_num
      have h3 : 1223 * 1701770000 + 1 ≤ p7 * 1701770000 + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right 1701770000 hp7_ge) 1
      exact (h1.trans h2).trans h3
    obtain ⟨A2, hA2_dvd, hA2_cov⟩ := covers_mul_prime hA1_dvd hA1_cov (by decide) hp8_pr hp8_ndvd_Bp7 hov8
    have hex_le : excess ≤ p8 * (p7 * 1701770000) := by
      by_cases hsf : e5 = 1 ∧ e6 = 1 ∧ e7 = 1 ∧ e8 = 1
      · rcases hsf with ⟨rfl, rfl, rfl, rfl⟩
        have hcop8 : Nat.Coprime (p8 ^ 1) (B * p7) := by
          rw [pow_one]
          exact hp8_pr.coprime_iff_not_dvd.mpr hp8_ndvd_Bp7
        have hnm8 : n = p8 ^ 1 * (B * p7) := by rw [hsplit]; dsimp [r]; ring
        have hex_lt8 := excess_lt_two_mul_of_prime_pow hp8_pr (by decide) hcop8 hnm8
          (Nat.mul_pos (by omega) hp7_pr.pos) hdef
        have h1 : 2 * (B * p7) = (2 * 1705035255) * p7 := by rw [hB_eq]; ring
        have h2 : 2 * 1705035255 ≤ 1225 * 1701770000 := by norm_num
        have h3 : 1225 * 1701770000 ≤ p8 * 1701770000 := Nat.mul_le_mul_right _ hp8_ge
        have h4 : (2 * 1705035255) * p7 ≤ p8 * (p7 * 1701770000) := by
          have hr : p8 * (p7 * 1701770000) = (p8 * 1701770000) * p7 := by ring
          rw [hr]; exact Nat.mul_le_mul_right p7 (h2.trans h3)
        exact le_of_lt (lt_of_lt_of_le (h1 ▸ hex_lt8) h4)
      · have hex_sq : ∃ m : ℕ, excess < 2 * m ∧ 1213 ^ 2 * m ≤ n := by
          have hor : 2 ≤ e5 ∨ 2 ≤ e6 ∨ 2 ≤ e7 ∨ 2 ≤ e8 := by omega
          rcases hor with h5 | h6 | h7 | h8
          · refine ⟨1155 * (1217 ^ e6 * (p7 ^ e7 * p8 ^ e8)), ?_, ?_⟩
            · exact excess_lt_two_mul_of_prime_pow hp5_pr he5
                (hcop_1155_5.symm.mul_right (hcop_56.mul_right (hcop_57.mul_right hcop_58)))
                (by rw [hn_eq]; ring)
                (Nat.mul_pos (by decide) (Nat.mul_pos (pow_pos hp6_pr.pos _) (Nat.mul_pos (pow_pos hp7_pr.pos _) (pow_pos hp8_pr.pos _))))
                hdef
            · rw [hn_eq]
              have hle : 1213 ^ 2 ≤ 1213 ^ e5 := Nat.pow_le_pow_right hp5_pr.pos h5
              have : 1155 * (1213 ^ e5 * (1217 ^ e6 * (p7 ^ e7 * p8 ^ e8))) =
                  1213 ^ e5 * (1155 * (1217 ^ e6 * (p7 ^ e7 * p8 ^ e8))) := by ring
              rw [this]; exact Nat.mul_le_mul_right _ hle
          · refine ⟨1155 * (1213 ^ e5 * (p7 ^ e7 * p8 ^ e8)), ?_, ?_⟩
            · exact excess_lt_two_mul_of_prime_pow hp6_pr he6
                (hcop_1155_6.symm.mul_right (hcop_56.symm.mul_right (hcop_67.mul_right hcop_68)))
                (by rw [hn_eq]; ring)
                (Nat.mul_pos (by decide) (Nat.mul_pos (pow_pos hp5_pr.pos _) (Nat.mul_pos (pow_pos hp7_pr.pos _) (pow_pos hp8_pr.pos _))))
                hdef
            · rw [hn_eq]
              have hle : 1213 ^ 2 ≤ 1217 ^ e6 :=
                (Nat.pow_le_pow_left (by decide : 1213 ≤ 1217) 2).trans (Nat.pow_le_pow_right hp6_pr.pos h6)
              have : 1155 * (1213 ^ e5 * (1217 ^ e6 * (p7 ^ e7 * p8 ^ e8))) =
                  1217 ^ e6 * (1155 * (1213 ^ e5 * (p7 ^ e7 * p8 ^ e8))) := by ring
              rw [this]; exact Nat.mul_le_mul_right _ hle
          · refine ⟨1155 * (1213 ^ e5 * (1217 ^ e6 * p8 ^ e8)), ?_, ?_⟩
            · exact excess_lt_two_mul_of_prime_pow hp7_pr he7
                (hcop_1155_7.symm.mul_right (hcop_57.symm.mul_right (hcop_67.symm.mul_right hcop_78)))
                (by rw [hn_eq]; ring)
                (Nat.mul_pos (by decide) (Nat.mul_pos (pow_pos hp5_pr.pos _) (Nat.mul_pos (pow_pos hp6_pr.pos _) (pow_pos hp8_pr.pos _))))
                hdef
            · rw [hn_eq]
              have hle : 1213 ^ 2 ≤ p7 ^ e7 :=
                (Nat.pow_le_pow_left (by omega : 1213 ≤ p7) 2).trans (Nat.pow_le_pow_right hp7_pr.pos h7)
              have : 1155 * (1213 ^ e5 * (1217 ^ e6 * (p7 ^ e7 * p8 ^ e8))) =
                  p7 ^ e7 * (1155 * (1213 ^ e5 * (1217 ^ e6 * p8 ^ e8))) := by ring
              rw [this]; exact Nat.mul_le_mul_right _ hle
          · refine ⟨1155 * (1213 ^ e5 * (1217 ^ e6 * p7 ^ e7)), ?_, ?_⟩
            · exact excess_lt_two_mul_of_prime_pow hp8_pr he8
                (hcop_1155_8.symm.mul_right (hcop_58.symm.mul_right (hcop_68.symm.mul_right hcop_78.symm)))
                (by rw [hn_eq]; ring)
                (Nat.mul_pos (by decide) (Nat.mul_pos (pow_pos hp5_pr.pos _) (Nat.mul_pos (pow_pos hp6_pr.pos _) (pow_pos hp7_pr.pos _))))
                hdef
            · rw [hn_eq]
              have hle : 1213 ^ 2 ≤ p8 ^ e8 :=
                (Nat.pow_le_pow_left (by omega : 1213 ≤ p8) 2).trans (Nat.pow_le_pow_right hp8_pr.pos h8)
              have : 1155 * (1213 ^ e5 * (1217 ^ e6 * (p7 ^ e7 * p8 ^ e8))) =
                  p8 ^ e8 * (1155 * (1213 ^ e5 * (1217 ^ e6 * p7 ^ e7))) := by ring
              rw [this]; exact Nat.mul_le_mul_right _ hle
        obtain ⟨m, hm_ex, hm_le⟩ := hex_sq
        have h1 : 1213 ^ 2 * excess ≤ 2 * n := by
          calc 1213 ^ 2 * excess ≤ 1213 ^ 2 * (2 * m) := Nat.mul_le_mul_left _ (le_of_lt hm_ex)
            _ = 2 * (1213 ^ 2 * m) := by ring
            _ ≤ 2 * n := Nat.mul_le_mul_left 2 hm_le
        have h2 : 2 * n ≤ (2 * 1705035255 * 391475) * (p7 * p8) := by
          rw [hsplit]
          have hBr : B * r ≤ 1705035255 * 391475 := by rw [hB_eq]; exact Nat.mul_le_mul_left _ hr_le
          have hl : 2 * (B * p7 * p8 * r) = 2 * (B * r) * (p7 * p8) := by ring
          have hr : (2 * 1705035255 * 391475) * (p7 * p8) = 2 * (1705035255 * 391475) * (p7 * p8) := by ring
          rw [hl, hr]; exact Nat.mul_le_mul_right (p7 * p8) (Nat.mul_le_mul_left 2 hBr)
        have h3 : 2 * 1705035255 * 391475 ≤ 1213 ^ 2 * 1701770000 := by norm_num
        have h4 : 1213 ^ 2 * excess ≤ 1213 ^ 2 * (p8 * (p7 * 1701770000)) := by
          calc 1213 ^ 2 * excess ≤ (2 * 1705035255 * 391475) * (p7 * p8) := h1.trans h2
            _ ≤ (1213 ^ 2 * 1701770000) * (p7 * p8) := Nat.mul_le_mul_right (p7 * p8) h3
            _ = 1213 ^ 2 * (p8 * (p7 * 1701770000)) := by ring
        exact Nat.le_of_mul_le_mul_left h4 (by decide : 0 < 1213 ^ 2)
    obtain ⟨s, hs, hsum⟩ := hA2_cov excess (by omega) hex_le
    have hA2_prop : A2 ⊆ n.properDivisors := by
      intro z hz
      obtain ⟨_, hdvd, hlt⟩ := hA2_dvd z hz
      rw [Nat.mem_properDivisors]
      refine ⟨hdvd.trans ⟨r, by rw [hsplit]⟩, ?_⟩
      have hBp78_le : B * p7 * p8 ≤ n := by rw [hsplit]; exact Nat.le_mul_of_pos_right _ hr_pos
      exact lt_of_lt_of_le hlt hBp78_le
    exact pseudoperfect_of_excess_subset hn_pos s (hs.trans hA2_prop) hsum hab_ineq

theorem main_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_R2.H2 := by
  rintro xs ys ⟨hfor, hfold, hlen⟩ _
  dsimp only
  intro hn_lt hweird hdef
  rcases ys with _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p8, e8⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hfold
  obtain ⟨hp7_ge, _, hp7_pr, hp7_odd, he7_pos, hp8_ge, _, hp8_pr, _, he8_pos, _⟩ := hfold
  have hxs_len : xs.length = 6 := by simpa using hfor.length_eq.symm
  rcases xs with _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨⟨a4, b4⟩, _ | ⟨⟨a5, b5⟩, _ | ⟨⟨a6, b6⟩, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hxs_len
  rcases hfor with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _⟩⟩⟩⟩⟩⟩
  obtain ⟨_, ha1, _, hb1⟩ := h1
  obtain ⟨_, ha2, _, hb2⟩ := h2
  obtain ⟨_, ha3, _, hb3⟩ := h3
  obtain ⟨_, ha4, _, hb4⟩ := h4
  obtain ⟨_, ha5, hb5, _⟩ := h5
  obtain ⟨_, ha6, hb6, _⟩ := h6
  have h1' : a1 = 3 := ha1.symm
  have h2' : a2 = 5 := ha2.symm
  have h3' : a3 = 7 := ha3.symm
  have h4' : a4 = 11 := ha4.symm
  have h5' : a5 = 1213 := ha5.symm
  have h6' : a6 = 1217 := ha6.symm
  have e1' : b1 = 1 := (hb1 rfl).symm
  have e2' : b2 = 1 := (hb2 rfl).symm
  have e3' : b3 = 1 := (hb3 rfl).symm
  have e4' : b4 = 1 := (hb4 rfl).symm
  have hprod : (([(a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6)] ++ [(p7, e7), (p8, e8)]).map
      fun (p, e) => p ^ e).prod =
      3 * 5 * 7 * 11 * 1213 ^ b5 * 1217 ^ b6 * p7 ^ e7 * p8 ^ e8 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      h1', h2', h3', h4', h5', h6', e1', e2', e3', e4', pow_one, mul_one]
    ring
  rw [hprod] at hn_lt hweird hdef
  exact hweird.2 (solve_1213_1217 hb5 hb6 he7_pos he8_pos hp7_ge hp7_odd hp7_pr hp8_pr hp8_ge hn_lt hweird.1 hdef)

end OMA.E470P5_1213_1217

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_R2.H2 :=
  OMA.E470P5_1213_1217.main_proof
