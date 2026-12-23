import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1

/-! Adapted from the merged Apache-2.0 proof in proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R3.H2.R1.H2.R1.H3.R1.H1.lean.
   Path weights and smooth cofactors bound the abundance of each five-prime support. -/

namespace FiveSupport

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_child path_bound kernel_balance two_dvd_of_isUnitaryPerfect two_mul_le
   one_add_le_B B_step B_anti prod_eq_two_mul one_add_pow_dvd_of_odd_mul three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos fact2_eq)

private def sieveMod : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910

set_option maxRecDepth 4000 in
private theorem sieveMod_dvd : sieveMod ∣ Nat.factorial 1000 := by decide +kernel

private def sieve (p : ℕ) : Bool :=
  if p ≤ 1000 then [5,7,11,13,17,19,23,29,31].all (fun d => decide (p = d ∨ p % d ≠ 0))
  else decide (p.Coprime sieveMod)
private theorem sieve_of_prime {p : ℕ} (hp : p.Prime) : sieve p = true := by
  unfold sieve
  split_ifs
  · apply List.all_eq_true.mpr
    intro d hd
    apply decide_eq_true
    have h1 : 1 < d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      omega
    by_cases h : p = d
    · exact Or.inl h
    · exact Or.inr (fun w => by have he := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero w); omega)
  · apply decide_eq_true
    exact hp.coprime_iff_not_dvd.mpr (fun h => by
      have := hp.dvd_factorial.mp (h.trans sieveMod_dvd)
      omega)

private theorem list_contains_true {l : List ℕ} {a : ℕ} : l.contains a = true ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | cons x t ih =>
    change (match a == x with | true => true | false => t.contains a) = true ↔ a ∈ x :: t
    cases h : (a == x)
    · simp only [ih, List.mem_cons, beq_eq_false_iff_ne.mp h, false_or]
    · simp [beq_iff_eq.mp h]

private theorem list_contains_false {l : List ℕ} {a : ℕ} : l.contains a = false ↔ a ∉ l := by
  rw [← Bool.not_eq_true, list_contains_true]

private def pseudoElig (forbP : List ℕ) (ban7 ban13 : Bool) (p : ℕ) : Bool :=
  decide (7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4) &&
  !(forbP.contains p) &&
  (!ban7 || decide (p = 13 ∨ p % 7 ≠ 6)) &&
  (!ban13 || decide (p = 103 ∨ p % 13 ≠ 12)) &&
  sieve p

private theorem pseudoElig_of_prime {forbP : List ℕ} {ban7 ban13 : Bool} {p : ℕ}
    (hp : p.Prime) (h7 : 7 ≤ p) (h6 : p % 6 = 1) (h5 : p % 5 ≠ 4)
    (hforb : p ∉ forbP)
    (hb7 : ban7 = true → p = 13 ∨ p % 7 ≠ 6)
    (hb13 : ban13 = true → p = 103 ∨ p % 13 ≠ 12) :
    pseudoElig forbP ban7 ban13 p = true := by
  simp only [pseudoElig, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    decide_eq_true_eq, List.all_eq_true, list_contains_false]
  refine ⟨⟨⟨⟨⟨h7, h6, h5⟩, hforb⟩, ?_⟩, ?_⟩, ?_⟩
  · cases ban7 with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hb7 rfl)
  · cases ban13 with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hb13 rfl)
  · exact sieve_of_prime hp

private def eMin (strong e11 e19 : Bool) (r : ℕ) : ℕ :=
  if strong && r == 79 then 4
  else if strong && e11 && r == 11 then 6
  else if e11 && r == 11 then 4
  else if e19 && r == 19 then 4
  else if r % 3 = 2 ∧ (r % 5 = 2 ∨ r % 5 = 3) then 4
  else if r % 3 = 1 ∧ (r % 5 = 2 ∨ r % 5 = 3) then 3
  else 2

private def cM (M : ℕ) : ℚ := if M % 3 = 1 then 4 / 3 else 2 / 3

private def chi (M : ℕ) : ℚ := if M % 3 = 1 then 1 else -1

private def stripFactor (r : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => if r ≤ 1 then m else if m % r = 0 then stripFactor r k (m / r) else m

private def isSmooth (fixed : List ℕ) (M : ℕ) : Bool :=
  decide (0 < M) && (fixed.foldl (fun m r => stripFactor r 6 m) M == 1)

private def isStrictAsc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictAsc (b :: t)

private def prodM (forbP : List ℕ) (ban7 ban13 : Bool) (w : ℕ → ℚ)
    (fixed forbL : List ℕ) (M : ℕ) : ℚ :=
  let ib := if M == 1 then 22 else 18
  ((List.range ib).map fun i =>
    let p := 2 ^ (i + 1) * M - 1
    if !(fixed.contains p) && !(forbL.contains p) && pseudoElig forbP ban7 ban13 p then w p else 1).prod

private def checkLeaf (forbP : List ℕ) (ban7 ban13 : Bool) (w : ℕ → ℚ)
    (forbL : List ℕ) (strong e11 e19 : Bool) (fixed : List ℕ) (lo : ℕ) (em : List ℕ) : Bool :=
  decide (7 ≤ lo ∧ fixed.length ≤ 5) &&
  isStrictAsc em &&
  em.all (isSmooth fixed) &&
  let kL := 5 - fixed.length
  let base : ℚ := (4 / 3 : ℚ) * (1 + 1 / (2 : ℚ) ^ 23) *
    (fixed.map fun (r : ℕ) => 1 + 1 / (r : ℚ) ^ eMin strong e11 e19 r).prod *
    (1 + 1 / (lo : ℚ) ^ 2) ^ kL
  let pr : ℚ := (em.map (prodM forbP ban7 ban13 w fixed forbL)).prod
  let tIn : ℚ := (em.map fun (M : ℕ) => cM M / ((2 : ℚ) ^ (if M == 1 then 22 else 18) * (M : ℚ))).sum
  let sumEm : ℚ := (em.map fun (M : ℕ) => cM M / (M : ℚ)).sum
  let sp : ℚ := (fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod
  let sm : ℚ := (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod
  let tailM : ℚ := (sp + (1 / 3 : ℚ) * sm) * ((lo : ℚ) / ((lo : ℚ) - 1)) ^ kL - sumEm
  let tail : ℚ := tailM + tIn
  decide (tail < 1 ∧ base * pr < 2 * (1 - tail))

private def blocked (ds forbP : List ℕ) (ban7 ban13 : Bool) (c u : ℕ) : Bool :=
  ds.any fun d => decide (u % d = 0) && (decide (d < c) || !pseudoElig forbP ban7 ban13 d)

private def checkTable (ds forbP : List ℕ) (ban7 ban13 leaf61 : Bool) (cap : ℕ → ℕ)
    (keys : List ℕ) (w : ℕ → ℚ) : Bool :=
  keys.all fun c =>
    let Pmax := cap c
    if leaf61 && c == 61 then
      decide (1 + 1 / (61 : ℚ) ≤ w 61 ∧ w 61 ≤ (62 : ℚ) / 60)
    else
      decide (1 + 1 / (c : ℚ) ≤ w c ∧ w c ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) ∧
              (1 + 1 / (c : ℚ)) * (((Pmax : ℚ) + 2) / (Pmax : ℚ)) ≤ w c) &&
      (List.range (Pmax / (6 * c) + 2)).all fun t =>
        let u := 6 * t + 2
        let p := u * c - 1
        if u % c = 0 ∨ Pmax < p ∨ blocked ds forbP ban7 ban13 c u = true ∨ !pseudoElig forbP ban7 ban13 p then true
        else decide ((1 + 1 / (c : ℚ)) * w p ≤ w c)


private theorem nodup_of_isStrictAsc : ∀ l : List ℕ, isStrictAsc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [isStrictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
    have iht := nodup_of_isStrictAsc (b :: t) h.2
    refine List.Pairwise.cons (fun x hx => ?_) iht
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons iht hxt)

private theorem stripFactor_spec {r : ℕ} (hr : r.Prime) : ∀ (k m : ℕ),
    ∀ q : ℕ, q.Prime → q ∣ m → q ≠ r → q ∣ stripFactor r k m
  | 0, m, q, _, hqm, _ => hqm
  | k + 1, m, q, hqp, hqm, hqr => by
    simp only [stripFactor]
    have hnot1 : ¬ r ≤ 1 := by have := hr.two_le; omega
    rw [if_neg hnot1]
    split_ifs with hdiv
    · apply stripFactor_spec hr k (m / r) q hqp _ hqr
      have hrd : r ∣ m := Nat.dvd_of_mod_eq_zero hdiv
      have hmul : m = r * (m / r) := (Nat.mul_div_cancel' hrd).symm
      rw [hmul] at hqm
      rcases hqp.dvd_mul.mp hqm with hqr' | hqdiv
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp hr).mp hqr') hqr
      · exact hqdiv
    · exact hqm

private theorem primeFactors_of_isSmooth {fixed : List ℕ} (hf : ∀ r ∈ fixed, r.Prime) {M : ℕ}
    (hs : isSmooth fixed M = true) : 0 < M ∧ M.primeFactors ⊆ fixed.toFinset := by
  simp only [isSmooth, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  refine ⟨hs.1, fun q hq => ?_⟩
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  by_contra hnot
  have hnotl : q ∉ fixed := by simpa [List.mem_toFinset] using hnot
  have hfold : ∀ (l : List ℕ) (m : ℕ), (∀ r ∈ l, r.Prime) → q ∉ l → q ∣ m →
      q ∣ l.foldl (fun x r => stripFactor r 6 x) m := by
    intro l
    induction l with
    | nil => intro m _ _ hd; exact hd
    | cons r t ih =>
      intro m hpr hqnt hd
      simp only [List.foldl_cons]
      have hqr : q ≠ r := fun h => hqnt (h ▸ List.mem_cons_self ..)
      have hqt : q ∉ t := fun h => hqnt (List.mem_cons_of_mem _ h)
      exact ih _ (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) hqt
        (stripFactor_spec (hpr r (List.mem_cons_self ..)) 6 m q hqp hd hqr)
  have hd1 := hfold fixed M hf hnotl hqd
  rw [hs.2] at hd1
  exact hqp.not_dvd_one hd1

private theorem geom_sum_odd_pos (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (2 * m + 2), x ^ k ∧
    ∑ k ∈ Finset.range (2 * m + 2), x ^ k ≤ 1 / (1 - x) := by
  refine ⟨Finset.sum_nonneg fun k _ => pow_nonneg hx0 k, ?_⟩
  have hgs := geom_sum_mul x (2 * m + 2)
  have hpos : 0 < 1 - x := by linarith
  have hpow : 0 ≤ x ^ (2 * m + 2) := pow_nonneg hx0 _
  rw [le_div_iff₀ hpos]
  nlinarith

private theorem geom_sum_odd_neg (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (2 * m + 2), (-x) ^ k ∧
    ∑ k ∈ Finset.range (2 * m + 2), (-x) ^ k ≤ 1 / (1 + x) := by
  have hgs := geom_sum_mul (-x) (2 * m + 2)
  have heven : (-x) ^ (2 * m + 2) = x ^ (2 * m + 2) := by
    rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul, neg_sq, ← pow_mul]
  rw [heven] at hgs
  have hpos : 0 < 1 + x := by linarith
  have hpow0 : 0 ≤ x ^ (2 * m + 2) := pow_nonneg hx0 _
  have hpow1 : x ^ (2 * m + 2) ≤ 1 := pow_le_one₀ hx0 hx1
  constructor
  · nlinarith
  · rw [le_div_iff₀ hpos]
    nlinarith

private theorem geom_sum_quarter (n : ℕ) :
    ∀ (s : Finset ℕ) (a : ℕ), s.card = n → (∀ i ∈ s, a ≤ i) →
      ∑ i ∈ s, (1 / 4 : ℚ) ^ i ≤ (4 / 3 : ℚ) * (1 / 4 : ℚ) ^ a := by
  induction n with
  | zero =>
    intro s a hc _
    rw [Finset.card_eq_zero.mp hc]
    simp only [Finset.sum_empty]
    positivity
  | succ n ih =>
    intro s a hc ha
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.min' hne
    have hm := s.min'_mem hne
    have ham : a ≤ m := ha m hm
    have rest := ih (s.erase m) (m + 1) (by rw [Finset.card_erase_of_mem hm, hc]; rfl) (by
      intro i hi
      have hl := s.min'_le _ (Finset.mem_of_mem_erase hi)
      have hne' := Finset.ne_of_mem_erase hi
      omega)
    rw [← Finset.add_sum_erase _ _ hm]
    have hpow : (1 / 4 : ℚ) ^ m ≤ (1 / 4 : ℚ) ^ a := pow_le_pow_of_le_one (by norm_num) (by norm_num) ham
    have hsucc : (1 / 4 : ℚ) ^ (m + 1) = (1 / 4 : ℚ) ^ m * (1 / 4 : ℚ) := pow_succ _ _
    linarith

private theorem sum_parity_tail {M ib : ℕ} (hM : 0 < M) (hM3 : M % 3 ≠ 0) (hib : ib % 2 = 0)
    (I : Finset ℕ) (hI : ∀ i ∈ I, ib ≤ i ∧ (2 ^ (i + 1) * M) % 3 = 2) :
    ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * (M : ℚ)) ≤ cM M / ((2 : ℚ) ^ ib * (M : ℚ)) := by
  classical
  have hMpos : (0 : ℚ) < M := Nat.cast_pos.mpr hM
  obtain ⟨h, rfl⟩ : ∃ h, ib = 2 * h := ⟨ib / 2, by omega⟩
  have h2pow : ∀ k : ℕ, 2 ^ (2 * k) % 3 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, Nat.mul_mod, ih]; decide
  rcases (by omega : M % 3 = 1 ∨ M % 3 = 2) with h1 | h2
  · -- Only even i = 2*k work
    have heven : ∀ i ∈ I, i % 2 = 0 := by
      intro i hi
      have hm := (hI i hi).2
      by_contra hodd
      have hi1 : i = 2 * (i / 2) + 1 := by omega
      rw [hi1, show 2 * (i / 2) + 1 + 1 = 2 * (i / 2 + 1) by ring, Nat.mul_mod, h2pow, h1] at hm
      omega
    let K := I.image (· / 2)
    have hbij : ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * (M : ℚ)) =
        (1 / (M : ℚ)) * ∑ k ∈ K, (1 / 4 : ℚ) ^ k := by
      rw [Finset.mul_sum]
      dsimp only [K]
      rw [Finset.sum_image (by
        intro x hx y hy heq
        dsimp only at heq
        have ex := heven x hx
        have ey := heven y hy
        omega)]
      apply Finset.sum_congr rfl
      intro i hi
      have ex := heven i hi
      have hi2 : i = 2 * (i / 2) := by omega
      nth_rw 1 [hi2]
      rw [pow_succ, pow_mul, one_div_pow]
      norm_num
      field_simp [hMpos.ne']
    have hK := geom_sum_quarter K.card K h rfl (by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have := (hI i hi).1
      omega)
    rw [hbij]
    have hstep := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℚ) ≤ 1 / (M : ℚ))
    refine hstep.trans (le_of_eq ?_)
    simp only [cM, h1, ↓reduceIte]
    rw [pow_mul, one_div_pow]
    norm_num
    field_simp [hMpos.ne']
  · -- Only odd i = 2*k + 1 work
    have hodd : ∀ i ∈ I, i % 2 = 1 := by
      intro i hi
      have hm := (hI i hi).2
      by_contra hev
      have hi2 : i = 2 * (i / 2) := by omega
      rw [hi2, pow_succ, Nat.mul_mod, Nat.mul_mod (2 ^ (2 * (i / 2))), h2pow, h2] at hm
      omega
    let K := I.image (· / 2)
    have hbij : ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * (M : ℚ)) =
        (1 / (2 * (M : ℚ))) * ∑ k ∈ K, (1 / 4 : ℚ) ^ k := by
      rw [Finset.mul_sum]
      dsimp only [K]
      rw [Finset.sum_image (by
        intro x hx y hy heq
        dsimp only at heq
        have ox := hodd x hx
        have oy := hodd y hy
        omega)]
      apply Finset.sum_congr rfl
      intro i hi
      have ox := hodd i hi
      have hi2 : i = 2 * (i / 2) + 1 := by omega
      nth_rw 1 [hi2]
      rw [show 2 * (i / 2) + 1 + 1 = 2 * (i / 2) + 2 by ring, pow_add, pow_mul, one_div_pow]
      norm_num
      field_simp [hMpos.ne']
      ring
    have hK := geom_sum_quarter K.card K h rfl (by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have := (hI i hi).1
      omega)
    rw [hbij]
    have hstep := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℚ) ≤ 1 / (2 * (M : ℚ)))
    refine hstep.trans (le_of_eq ?_)
    have hne1 : M % 3 ≠ 1 := by omega
    simp only [cM, hne1, ↓reduceIte]
    rw [pow_mul, one_div_pow]
    norm_num
    field_simp [hMpos.ne']
    ring

private def smoothBox (E : ℕ) : List ℕ → Finset ℕ
  | [] => {1}
  | r :: l => ((Finset.range (E + 1)) ×ˢ smoothBox E l).image (fun p => r ^ p.1 * p.2)

private theorem smoothBox_props (E : ℕ) : ∀ (l : List ℕ), (∀ r ∈ l, r.Prime ∧ 7 ≤ r) →
    ∀ M ∈ smoothBox E l, 0 < M ∧ M.primeFactors ⊆ l.toFinset ∧ M % 3 ≠ 0
  | [], _, M, hM => by
    rw [smoothBox, Finset.mem_singleton] at hM
    subst hM
    exact ⟨by decide, by simp, by decide⟩
  | r :: l, hl, M, hM => by
    simp only [smoothBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hM
    obtain ⟨⟨k, m⟩, ⟨_, hm⟩, rfl⟩ := hM
    have hr := hl r (List.mem_cons_self ..)
    have ih := smoothBox_props E l (fun x hx => hl x (List.mem_cons_of_mem _ hx)) m hm
    have hpos : 0 < r ^ k * m := Nat.mul_pos (pow_pos hr.1.pos k) ih.1
    refine ⟨hpos, fun q hq => ?_, ?_⟩
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      rcases hqp.dvd_mul.mp hqd with hqr | hqm
      · have heq := (Nat.prime_dvd_prime_iff_eq hqp hr.1).mp (hqp.dvd_of_dvd_pow hqr)
        simp [heq]
      · have hmem := ih.2.1 (Nat.mem_primeFactors.mpr ⟨hqp, hqm, ih.1.ne'⟩)
        simp only [List.toFinset_cons, Finset.mem_insert]
        exact Or.inr hmem
    · intro h0
      have h3d := Nat.dvd_of_mod_eq_zero h0
      rcases Nat.prime_three.dvd_mul.mp h3d with h3r | h3m
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr.1).mp (Nat.prime_three.dvd_of_dvd_pow h3r)
        omega
      · exact ih.2.2 (Nat.mod_eq_zero_of_dvd h3m)

private theorem mem_smoothBox (E : ℕ) : ∀ (l : List ℕ), l.Nodup → (∀ r ∈ l, r.Prime ∧ 7 ≤ r) →
    ∀ M : ℕ, 0 < M → M.primeFactors ⊆ l.toFinset → (∀ r ∈ l, M.factorization r ≤ E) →
      M ∈ smoothBox E l
  | [], _, _, M, hpos, hsub, _ => by
    simp only [List.toFinset_nil, Finset.subset_empty] at hsub
    have hM1 : M = 1 := by
      have := Nat.prod_primeFactors_pow_factorization hpos.ne'
      rw [hsub, Finset.prod_empty] at this
      exact this
    simp [smoothBox, hM1]
  | r :: l, hnd, hl, M, hpos, hsub, hexp => by
    obtain ⟨hrnl, hndl⟩ := List.nodup_cons.mp hnd
    have hr := hl r (List.mem_cons_self ..)
    let k := M.factorization r
    let m := ordCompl[r] M
    have hfac : r ^ k * m = M := Nat.ordProj_mul_ordCompl_eq_self M r
    have hmpos : 0 < m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hfac; omega)
    have hndvd : ¬ r ∣ m := Nat.not_dvd_ordCompl hr.1 hpos.ne'
    have hmdvd : m ∣ M := ⟨r ^ k, by rw [mul_comm, hfac]⟩
    have hmsub : m.primeFactors ⊆ l.toFinset := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hqM : q ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd.trans hmdvd, hpos.ne'⟩
      have hqr : q ≠ r := fun he => hndvd (he ▸ hqd)
      have hmem := hsub hqM
      simp only [List.toFinset_cons, Finset.mem_insert] at hmem
      exact hmem.resolve_left hqr
    have hmexp : ∀ x ∈ l, m.factorization x ≤ E := by
      intro x hx
      have hle : m.factorization x ≤ M.factorization x :=
        (Nat.factorization_le_iff_dvd hmpos.ne' hpos.ne').mpr hmdvd x
      exact hle.trans (hexp x (List.mem_cons_of_mem _ hx))
    have hm_in := mem_smoothBox E l hndl (fun x hx => hl x (List.mem_cons_of_mem _ hx)) m hmpos hmsub hmexp
    have hk_lt : k < E + 1 := Nat.lt_succ_of_le (hexp r (List.mem_cons_self ..))
    simp only [smoothBox, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    exact ⟨(k, m), ⟨hk_lt, hm_in⟩, hfac⟩

private theorem sum_smoothBox_mult (E : ℕ) (f : ℕ → ℚ) (hf1 : f 1 = 1)
    (hfmul : ∀ a b : ℕ, 0 < a → 0 < b → a % 3 ≠ 0 → b % 3 ≠ 0 → f (a * b) = f a * f b) :
    ∀ (l : List ℕ), l.Nodup → (∀ r ∈ l, r.Prime ∧ 7 ≤ r) →
      ∑ M ∈ smoothBox E l, f M =
        (l.map fun r => ∑ k ∈ Finset.range (E + 1), (f r) ^ k).prod
  | [], _, _ => by simp [smoothBox, hf1]
  | r :: l, hnd, hl => by
    obtain ⟨hrnl, hndl⟩ := List.nodup_cons.mp hnd
    have hr := hl r (List.mem_cons_self ..)
    have hl' : ∀ x ∈ l, x.Prime ∧ 7 ≤ x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hr3 : r % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr.1).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hnotdvd : ∀ m ∈ smoothBox E l, ¬ r ∣ m := by
      intro m hm hd
      have hm_p := smoothBox_props E l hl' m hm
      have hmem := hm_p.2.1 (Nat.mem_primeFactors.mpr ⟨hr.1, hd, hm_p.1.ne'⟩)
      exact hrnl (List.mem_toFinset.mp hmem)
    have hinj : Set.InjOn (fun p : ℕ × ℕ => r ^ p.1 * p.2)
        (((Finset.range (E + 1)) ×ˢ smoothBox E l : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨k1, m1⟩ h1 ⟨k2, m2⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
      have hm1 := smoothBox_props E l hl' m1 h1.2
      have hm2 := smoothBox_props E l hl' m2 h2.2
      have hnd1 := hnotdvd m1 h1.2
      have hnd2 := hnotdvd m2 h2.2
      have hv1 : (r ^ k1 * m1).factorization r = k1 := by
        rw [Nat.factorization_mul (pow_ne_zero k1 hr.1.ne_zero) hm1.1.ne', Finsupp.add_apply,
            hr.1.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnd1, add_zero]
      have hv2 : (r ^ k2 * m2).factorization r = k2 := by
        rw [Nat.factorization_mul (pow_ne_zero k2 hr.1.ne_zero) hm2.1.ne', Finsupp.add_apply,
            hr.1.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnd2, add_zero]
      dsimp only at heq
      have hk : k1 = k2 := by rw [← hv1, heq, hv2]
      subst hk
      have hm : m1 = m2 := Nat.eq_of_mul_eq_mul_left (pow_pos hr.1.pos k1) heq
      exact Prod.ext rfl hm
    have hpowf : ∀ k : ℕ, f (r ^ k) = (f r) ^ k := by
      intro k
      induction k with
      | zero => simp [hf1]
      | succ k ih =>
        have hrk3 : r ^ k % 3 ≠ 0 := by
          intro h0
          exact hr3 (Nat.mod_eq_zero_of_dvd (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)))
        rw [pow_succ, hfmul (r ^ k) r (pow_pos hr.1.pos k) hr.1.pos hrk3 hr3, ih, pow_succ]
    simp only [smoothBox, List.map_cons, List.prod_cons]
    rw [Finset.sum_image hinj, Finset.sum_product]
    have hinner : ∀ k ∈ Finset.range (E + 1),
        ∑ m ∈ smoothBox E l, f (r ^ k * m) = (f r) ^ k * ∑ m ∈ smoothBox E l, f m := by
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hm_p := smoothBox_props E l hl' m hm
      have hrk3 : r ^ k % 3 ≠ 0 := by
        intro h0
        exact hr3 (Nat.mod_eq_zero_of_dvd (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)))
      rw [hfmul (r ^ k) m (pow_pos hr.1.pos k) hm_p.1 hrk3 hm_p.2.2, hpowf k]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sum_smoothBox_mult E f hf1 hfmul l hndl hl']

private theorem smooth_char_bound (l : List ℕ) (hnd : l.Nodup) (hl : ∀ r ∈ l, r.Prime ∧ 7 ≤ r)
    (F : Finset ℕ) (hF : ∀ M ∈ F, 0 < M ∧ M.primeFactors ⊆ l.toFinset) :
    ∑ M ∈ F, cM M / (M : ℚ) ≤
      (l.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod +
      (1 / 3 : ℚ) * (l.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod := by
  classical
  let K := F.sup fun M => l.toFinset.sup fun r => M.factorization r
  let E := 2 * K + 1
  have hsub : F ⊆ smoothBox E l := by
    intro M hM
    refine mem_smoothBox E l hnd hl M (hF M hM).1 (hF M hM).2 (fun r hr => ?_)
    have h1 : M.factorization r ≤ l.toFinset.sup fun x => M.factorization x :=
      Finset.le_sup (f := fun x => M.factorization x) (List.mem_toFinset.mpr hr)
    have h2 : (l.toFinset.sup fun x => M.factorization x) ≤ K :=
      Finset.le_sup (f := fun M => l.toFinset.sup fun x => M.factorization x) hM
    omega
  have hle_box : ∑ M ∈ F, cM M / (M : ℚ) ≤ ∑ M ∈ smoothBox E l, cM M / (M : ℚ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro M _ _
    dsimp only [cM]
    split_ifs <;> positivity
  have hsplit : ∑ M ∈ smoothBox E l, cM M / (M : ℚ) =
      (∑ M ∈ smoothBox E l, 1 / (M : ℚ)) + (1 / 3 : ℚ) * ∑ M ∈ smoothBox E l, chi M / (M : ℚ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro M hM
    have hM3 := (smoothBox_props E l hl M hM).2.2
    rcases (by omega : M % 3 = 1 ∨ M % 3 = 2) with h1 | h2
    · simp only [cM, chi, h1, ↓reduceIte]; ring
    · have hne : M % 3 ≠ 1 := by omega
      simp only [cM, chi, hne, ↓reduceIte]; ring
  have hsum1 : ∑ M ∈ smoothBox E l, (1 / (M : ℚ)) =
      (l.map fun (r : ℕ) => ∑ k ∈ Finset.range (E + 1), (1 / (r : ℚ)) ^ k).prod :=
    sum_smoothBox_mult E (fun M => 1 / (M : ℚ)) (by norm_num)
      (fun a b _ _ _ _ => by push_cast; ring) l hnd hl
  have hsum2 : ∑ M ∈ smoothBox E l, (chi M / (M : ℚ)) =
      (l.map fun (r : ℕ) => ∑ k ∈ Finset.range (E + 1), (chi r / (r : ℚ)) ^ k).prod := by
    apply sum_smoothBox_mult E (fun M => chi M / (M : ℚ)) (by simp [chi])
    · intro a b _ _ ha3 hb3
      have hchi : chi (a * b) = chi a * chi b := by
        rcases (by omega : a % 3 = 1 ∨ a % 3 = 2) with ha | ha <;>
          rcases (by omega : b % 3 = 1 ∨ b % 3 = 2) with hb | hb <;>
          simp [chi, Nat.mul_mod, ha, hb]
      rw [hchi]; push_cast; ring
    · exact hnd
    · exact hl
  have hlist_le : ∀ (L : List ℕ) (g h : ℕ → ℚ),
      (∀ r ∈ L, 0 ≤ g r ∧ g r ≤ h r) → (L.map g).prod ≤ (L.map h).prod := by
    intro L g h hgh
    induction L with
    | nil => simp
    | cons r t ih =>
      simp only [List.map_cons, List.prod_cons]
      have hrt := hgh r (List.mem_cons_self ..)
      have iht := ih (fun x hx => hgh x (List.mem_cons_of_mem _ hx))
      have hnn : 0 ≤ (t.map g).prod :=
        List.prod_nonneg (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact (hgh x (List.mem_cons_of_mem _ hx)).1)
      have hnn2 : 0 ≤ h r := hrt.1.trans hrt.2
      exact mul_le_mul hrt.2 iht hnn hnn2
  have hprod1 : (l.map fun (r : ℕ) => ∑ k ∈ Finset.range (E + 1), (1 / (r : ℚ)) ^ k).prod ≤
      (l.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod := by
    apply hlist_le
    intro r hr
    have hr7 : (7 : ℚ) ≤ r := by exact_mod_cast (hl r hr).2
    have hg := geom_sum_odd_pos (1 / (r : ℚ)) (by positivity) (by rw [div_lt_one (by linarith)]; linarith) K
    have hE : E + 1 = 2 * K + 2 := rfl
    rw [hE]
    refine ⟨hg.1, hg.2.trans (le_of_eq ?_)⟩
    field_simp [(show (0 : ℚ) < r by linarith).ne', (show (0 : ℚ) < r - 1 by linarith).ne']
  have hprod2 : (l.map fun (r : ℕ) => ∑ k ∈ Finset.range (E + 1), (chi r / (r : ℚ)) ^ k).prod ≤
      (l.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod := by
    apply hlist_le
    intro r hr
    have hr7 : (7 : ℚ) ≤ r := by exact_mod_cast (hl r hr).2
    have hr3 : r % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hl r hr).1).mp (Nat.dvd_of_mod_eq_zero h0)
      have := (hl r hr).2; omega
    have hE : E + 1 = 2 * K + 2 := rfl
    rw [hE]
    rcases (by omega : r % 3 = 1 ∨ r % 3 = 2) with h1 | h2
    · simp only [chi, h1, ↓reduceIte]
      have hg := geom_sum_odd_pos (1 / (r : ℚ)) (by positivity) (by rw [div_lt_one (by linarith)]; linarith) K
      refine ⟨hg.1, hg.2.trans (le_of_eq ?_)⟩
      field_simp [(show (0 : ℚ) < r by linarith).ne', (show (0 : ℚ) < r - 1 by linarith).ne']
    · have hne : r % 3 ≠ 1 := by omega
      simp only [chi, hne, ↓reduceIte]
      have hneg : ∀ k : ℕ, ((-1 : ℚ) / (r : ℚ)) ^ k = (-(1 / (r : ℚ))) ^ k := fun k => by ring
      simp only [hneg]
      have hg := geom_sum_odd_neg (1 / (r : ℚ)) (by positivity) (by rw [div_le_one (by linarith)]; linarith) K
      refine ⟨hg.1, hg.2.trans (le_of_eq ?_)⟩
      field_simp [(show (0 : ℚ) < r by linarith).ne', (show (0 : ℚ) < r + 1 by linarith).ne']
  linarith

private theorem loss_product_inv {ι : Type*} (T : Finset ι) (f : ι → ℚ)
    (hf0 : ∀ t ∈ T, 0 ≤ f t) (hf1 : ∀ t ∈ T, f t ≤ 1) :
    1 - ∑ t ∈ T, f t ≤ ∏ t ∈ T, (1 - f t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self _ _)
    have ha1 := hf1 a (Finset.mem_insert_self _ _)
    have ih' := ih (fun t ht => hf0 t (Finset.mem_insert_of_mem ht))
      (fun t ht => hf1 t (Finset.mem_insert_of_mem ht))
    have hsum : 0 ≤ ∑ t ∈ s, f t := Finset.sum_nonneg fun t ht => hf0 t (Finset.mem_insert_of_mem ht)
    have hmul := mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr ha1)
    nlinarith [mul_nonneg ha0 hsum]

-- Section 4: Unitary perfect setup, path_roots4, and checkLeaf / checkTree soundness.

private theorem list_prod_le_pow {l : List ℕ} {f : ℕ → ℚ} {B : ℚ}
    (hf0 : ∀ r ∈ l, 0 ≤ f r) (hfB : ∀ r ∈ l, f r ≤ B) (hB : 0 ≤ B) :
    (l.map f).prod ≤ B ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have ha0 := hf0 a (List.mem_cons_self ..)
    have haB := hfB a (List.mem_cons_self ..)
    have iht := ih (fun x hx => hf0 x (List.mem_cons_of_mem _ hx))
      (fun x hx => hfB x (List.mem_cons_of_mem _ hx))
    have hnn : 0 ≤ (t.map f).prod := List.prod_nonneg (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hf0 x (List.mem_cons_of_mem _ hx))
    exact mul_le_mul haB iht hnn hB

private theorem checkLeaf_S_prod
    {n : ℕ} {S : Finset ℕ} {strong e11 e19 : Bool}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    (hexp : ∀ r ∈ S, eMin strong e11 e19 r ≤ n.factorization r)
    {fixed : List ℕ} {rest : Finset ℕ} {lo : ℕ}
    (hnd_fix : fixed.Nodup)
    (hdisj : Disjoint fixed.toFinset rest)
    (hunion : fixed.toFinset ∪ rest = S)
    (hlo : ∀ r ∈ rest, lo ≤ r) (hlo7 : 7 ≤ lo)
    (hrcard : rest.card = 5 - fixed.length) :
    ∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
      ((fixed.map fun (r : ℕ) => 1 + 1 / (r : ℚ) ^ eMin strong e11 e19 r).prod *
      (1 + 1 / (lo : ℚ) ^ 2) ^ (5 - fixed.length)) := by
  have hfix_sub : fixed.toFinset ⊆ S := hunion ▸ Finset.subset_union_left
  have hrest_sub : rest ⊆ S := hunion ▸ Finset.subset_union_right
  rw [← hunion, Finset.prod_union hdisj]
  have h1 : ∏ r ∈ fixed.toFinset, (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
      (fixed.map fun (r : ℕ) => 1 + 1 / (r : ℚ) ^ eMin strong e11 e19 r).prod := by
    rw [← List.prod_toFinset _ hnd_fix]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro r hr
    have hrS := hfix_sub hr
    have hge : (1 : ℚ) ≤ r := by exact_mod_cast (by have := (hS7 r hrS).2; omega : 1 ≤ r)
    have he := hexp r hrS
    gcongr
  have h2 : ∏ r ∈ rest, (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
      (1 + 1 / (lo : ℚ) ^ 2) ^ (5 - fixed.length) := by
    rw [← hrcard, ← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro r hr
    have hrS := hrest_sub hr
    have h2le : 2 ≤ n.factorization r := by
      obtain ⟨rp, _, rsq⟩ := (hS r).mp hrS
      exact (rp.pow_dvd_iff_le_factorization hn.2.ne').mp rsq
    have hlo_r : (lo : ℚ) ≤ r := by exact_mod_cast hlo r hr
    have hlo1 : (1 : ℚ) ≤ lo := by exact_mod_cast (by omega : 1 ≤ lo)
    have hr1 : (1 : ℚ) ≤ r := by linarith
    have hpow1 : (lo : ℚ) ^ 2 ≤ (r : ℚ) ^ 2 := by gcongr
    have hpow2 : (r : ℚ) ^ 2 ≤ (r : ℚ) ^ n.factorization r := pow_le_pow_right₀ hr1 h2le
    have hpos : (0 : ℚ) < (lo : ℚ) ^ 2 := by positivity
    have : 1 / (r : ℚ) ^ n.factorization r ≤ 1 / (lo : ℚ) ^ 2 :=
      one_div_le_one_div_of_le hpos (hpow1.trans hpow2)
    linarith
  have hrest_le : (∏ r ∈ fixed.toFinset, (1 + 1 / (r : ℚ) ^ n.factorization r)) *
      (∏ r ∈ rest, (1 + 1 / (r : ℚ) ^ n.factorization r)) ≤
      (fixed.map fun (r : ℕ) => 1 + 1 / (r : ℚ) ^ eMin strong e11 e19 r).prod *
      (1 + 1 / (lo : ℚ) ^ 2) ^ (5 - fixed.length) :=
    mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => by positivity)
      (List.prod_nonneg fun y hy => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hy; positivity)
  exact hrest_le

private theorem smooth_char_bound_5
    {S : Finset ℕ} (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    {fixed em : List ℕ} {rest Ms : Finset ℕ} {lo : ℕ}
    (hnd_fix : fixed.Nodup) (hem_nd : em.Nodup)
    (hdisj : Disjoint fixed.toFinset rest)
    (hunion : fixed.toFinset ∪ rest = S)
    (hlo : ∀ r ∈ rest, lo ≤ r) (hlo7 : 7 ≤ lo)
    (hrcard : rest.card = 5 - fixed.length)
    (hdisj_M : Disjoint Ms em.toFinset)
    (hF_prop : ∀ M ∈ Ms ∪ em.toFinset, 0 < M ∧ M.primeFactors ⊆ S) :
    ∑ M ∈ Ms, cM M / (M : ℚ) ≤
      ((fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod +
       (1 / 3 : ℚ) * (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod) *
       ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (5 - fixed.length) -
      (em.map fun (M : ℕ) => cM M / (M : ℚ)).sum := by
  have hfix_sub' : fixed.toFinset ⊆ S := hunion ▸ Finset.subset_union_left
  have hrest_sub' : rest ⊆ S := hunion ▸ Finset.subset_union_right
  have hfix_p : ∀ r ∈ fixed, r.Prime ∧ 7 ≤ r := fun r hr => hS7 r (hfix_sub' (List.mem_toFinset.mpr hr))
  have hrest_p : ∀ r ∈ rest, r.Prime ∧ 7 ≤ r := fun r hr => hS7 r (hrest_sub' hr)
  let rList := rest.toList
  have hrnd : rList.Nodup := Finset.nodup_toList rest
  have hrlen : rList.length = 5 - fixed.length := by rw [Finset.length_toList, hrcard]
  let allL := fixed ++ rList
  have hall_nd : allL.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd_fix, hrnd, fun a haf b hbr hab => ?_⟩
    subst hab
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr haf) (Finset.mem_toList.mp hbr)
  have hall_p : ∀ r ∈ allL, r.Prime ∧ 7 ≤ r := by
    intro r hr
    rcases List.mem_append.mp hr with hf | hrl
    · exact hfix_p r hf
    · exact hrest_p r (Finset.mem_toList.mp hrl)
  have hall_fin : allL.toFinset = S := by
    rw [List.toFinset_append, Finset.toList_toFinset, hunion]
  have hchar := smooth_char_bound allL hall_nd hall_p (Ms ∪ em.toFinset) (fun M hM => by rw [hall_fin]; exact hF_prop M hM)
  rw [Finset.sum_union hdisj_M, List.sum_toFinset _ hem_nd] at hchar
  simp only [allL, List.map_append, List.prod_append] at hchar
  have hlo_q : (7 : ℚ) ≤ lo := by exact_mod_cast hlo7
  have hC_pos : (0 : ℚ) ≤ (lo : ℚ) / ((lo : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
  have hr_sp : (rList.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod ≤
      ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (5 - fixed.length) := by
    rw [← hrlen]
    apply list_prod_le_pow
    · intro r hr; have h7 : (7 : ℚ) ≤ r := by exact_mod_cast (hrest_p r (Finset.mem_toList.mp hr)).2
      exact div_nonneg (by linarith) (by linarith)
    · intro r hr
      have hlr : (lo : ℚ) ≤ r := by exact_mod_cast hlo r (Finset.mem_toList.mp hr)
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · exact hC_pos
  have hr_sm : (rList.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod ≤
      ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (5 - fixed.length) := by
    rw [← hrlen]
    apply list_prod_le_pow
    · intro r hr; have h7 : (7 : ℚ) ≤ r := by exact_mod_cast (hrest_p r (Finset.mem_toList.mp hr)).2
      split_ifs <;> exact div_nonneg (by linarith) (by linarith)
    · intro r hr
      have hlr : (lo : ℚ) ≤ r := by exact_mod_cast hlo r (Finset.mem_toList.mp hr)
      split_ifs
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · exact hC_pos
  have hfix_sp_nn : 0 ≤ (fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod :=
    List.prod_nonneg fun y hy => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      have h7 : (7 : ℚ) ≤ r := by exact_mod_cast (hfix_p r hr).2
      exact div_nonneg (by linarith) (by linarith)
  have hfix_sm_nn : 0 ≤ (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod :=
    List.prod_nonneg fun y hy => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      have h7 : (7 : ℚ) ≤ r := by exact_mod_cast (hfix_p r hr).2
      split_ifs <;> exact div_nonneg (by linarith) (by linarith)
  nlinarith only [hchar, mul_le_mul_of_nonneg_left hr_sp hfix_sp_nn,
    mul_le_mul_of_nonneg_left hr_sm hfix_sm_nn]

private theorem checkLeaf_refutes
    {n : ℕ} {S : Finset ℕ} {forbP forbL : List ℕ} {ban7 ban13 strong e11 e19 : Bool}
    {w : ℕ → ℚ} {L : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1)
    (ha23 : 23 ≤ padicValNat 2 n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    (hScard : S.card = 5)
    (hexp : ∀ r ∈ S, eMin strong e11 e19 r ≤ n.factorization r)
    (hL_mem : ∀ p ∈ L, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S ∧ p ∉ forbL ∧
      pseudoElig forbP ban7 ban13 p = true ∧
      (ordCompl[2] (p + 1)).primeFactors ⊆ S)
    (hw_bnd : ∀ p ∈ L, 1 ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hw_elig : ∀ p : ℕ, pseudoElig forbP ban7 ban13 p = true → 1 ≤ w p)
    (hprod_lb : 2 ≤ (1 + (1 : ℚ) / 2 ^ 23) * (4 / 3) *
      (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) * (∏ p ∈ L, w p))
    (fixed : List ℕ) (rest : Finset ℕ) (lo : ℕ) (em : List ℕ)
    (hnd_fix : fixed.Nodup)
    (hdisj : Disjoint fixed.toFinset rest)
    (hunion : fixed.toFinset ∪ rest = S)
    (hlo : ∀ r ∈ rest, lo ≤ r)
    (hleaf : checkLeaf forbP ban7 ban13 w forbL strong e11 e19 fixed lo em = true) : False := by
  classical
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hleaf
  obtain ⟨⟨⟨⟨hlo7, hflen⟩, hasc⟩, hsmooth⟩, htail_lt, hstrict⟩ := hleaf
  have hfix_sub : fixed.toFinset ⊆ S := hunion ▸ Finset.subset_union_left
  have hrest_sub : rest ⊆ S := hunion ▸ Finset.subset_union_right
  have hfix_p : ∀ r ∈ fixed, r.Prime ∧ 7 ≤ r := fun r hr => hS7 r (hfix_sub (List.mem_toFinset.mpr hr))
  have hrest_p : ∀ r ∈ rest, r.Prime ∧ 7 ≤ r := fun r hr => hS7 r (hrest_sub hr)
  have hrcard : rest.card = 5 - fixed.length := by
    have hcu := Finset.card_union_of_disjoint hdisj
    rw [hunion, hScard, List.toFinset_card_of_nodup hnd_fix] at hcu
    omega
  -- 1. Bound ∏ r ∈ S, (1 + 1 / r ^ e_r)
  have hS_prod := checkLeaf_S_prod hn hS hS7 hexp hnd_fix hdisj hunion hlo hlo7 hrcard
  -- 2. Split L by g(p) = ((p+1).factorization 2 - 1, ordCompl[2] (p+1))
  let g : ℕ → ℕ × ℕ := fun p => ((p + 1).factorization 2 - 1, ordCompl[2] (p + 1))
  let valM : ℕ × ℕ → ℕ := fun t => 2 ^ (t.1 + 1) * t.2
  have hg_eq : ∀ p ∈ L, valM (g p) = p + 1 ∧ 0 < (g p).2 ∧ (g p).2 % 3 ≠ 0 ∧ (valM (g p)) % 3 = 2 := by
    intro p hp
    obtain ⟨hpr, hp7, hp6, _, _, _, _, hsubS⟩ := hL_mem p hp
    have heven : 2 ∣ p + 1 := by
      obtain ⟨k, hk⟩ := hpr.odd_of_ne_two (by omega)
      exact ⟨k + 1, by omega⟩
    have hv1 : 1 ≤ (p + 1).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (by omega) heven
    have hfac : 2 ^ ((p + 1).factorization 2) * ordCompl[2] (p + 1) = p + 1 :=
      Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    have hveq : valM (g p) = p + 1 := by
      dsimp only [valM, g]
      rw [Nat.sub_add_cancel hv1, hfac]
    have hMpos : 0 < (g p).2 := Nat.pos_of_ne_zero (fun h0 => by
      dsimp only [g] at h0; dsimp only [valM, g] at hveq; rw [h0, mul_zero] at hveq; omega)
    have hM3 : (g p).2 % 3 ≠ 0 := by
      intro h0
      have h3d : 3 ∣ p + 1 := (Nat.dvd_of_mod_eq_zero h0).trans (Nat.ordCompl_dvd (p + 1) 2)
      omega
    exact ⟨hveq, hMpos, hM3, by rw [hveq]; omega⟩
  let T := L.image g
  have hbij : ∏ p ∈ L, w p = ∏ t ∈ T, w (valM t - 1) := by
    dsimp only [T]
    rw [Finset.prod_image (by
      intro p hp q hq heq
      have ep := (hg_eq p hp).1
      have eq' := (hg_eq q hq).1
      rw [heq] at ep
      omega)]
    apply Finset.prod_congr rfl
    intro p hp
    have ep := (hg_eq p hp).1
    have : valM (g p) - 1 = p := by omega
    rw [this]
  have hem_pw := nodup_of_isStrictAsc em hasc
  have hem_nd : em.Nodup := hem_pw.imp (fun h => ne_of_lt h)
  let emFin : Finset ℕ := em.toFinset
  let ibFn : ℕ → ℕ := fun M => if M == 1 then 22 else 18
  let T_in := T.filter fun t => t.2 ∈ emFin ∧ t.1 < ibFn t.2
  let T_out := T.filter fun t => ¬ (t.2 ∈ emFin ∧ t.1 < ibFn t.2)
  -- 2a. Inside bound
  have hprod_in : ∏ t ∈ T_in, w (valM t - 1) ≤
      (em.map (prodM forbP ban7 ban13 w fixed forbL)).prod := by
    let capT : ℕ × ℕ → ℚ := fun t =>
      let p := valM t - 1
      if !(fixed.contains p) && !(forbL.contains p) && pseudoElig forbP ban7 ban13 p then w p else 1
    have hcap1 : ∀ t : ℕ × ℕ, 1 ≤ capT t := by
      intro t
      dsimp only [capT]
      split_ifs with hc
      · simp only [Bool.and_eq_true] at hc
        exact hw_elig _ hc.2
      · exact le_rfl
    have hTin_le : ∀ t ∈ T_in, w (valM t - 1) ≤ capT t := by
      intro t ht
      obtain ⟨htT, _⟩ := Finset.mem_filter.mp ht
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp htT
      have hpeq : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
      obtain ⟨_, _, _, _, hpS, hpFL, hpel, _⟩ := hL_mem p hpL
      have hpfix : p ∉ fixed := fun hm => hpS (hfix_sub (List.mem_toFinset.mpr hm))
      have hcond : (!(fixed.contains p) && !(forbL.contains p) && pseudoElig forbP ban7 ban13 p) = true := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', list_contains_false]
        exact ⟨⟨hpfix, hpFL⟩, hpel⟩
      dsimp only [capT]
      rw [hpeq, if_pos hcond]
    let Bbox : Finset (ℕ × ℕ) := emFin.biUnion fun M => (Finset.range (ibFn M)).image fun i => (i, M)
    have hsubB : T_in ⊆ Bbox := by
      intro t ht
      obtain ⟨_, hMem, hlt⟩ := Finset.mem_filter.mp ht
      simp only [Bbox, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
      exact ⟨t.2, hMem, t.1, hlt, Prod.eta t⟩
    have hstep1 : ∏ t ∈ T_in, w (valM t - 1) ≤ ∏ t ∈ T_in, capT t :=
      Finset.prod_le_prod (fun t ht => by
        obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
        have hpeq : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
        rw [hpeq]; exact zero_le_one.trans (hw_bnd p hpL).1) hTin_le
    have hstep2 : ∏ t ∈ T_in, capT t ≤ ∏ t ∈ Bbox, capT t := by
      rw [← Finset.prod_sdiff hsubB]
      have h1 : 1 ≤ ∏ t ∈ Bbox \ T_in, capT t := by
        induction (Bbox \ T_in) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have := hcap1 a
          nlinarith
      have h2 : 0 ≤ ∏ t ∈ T_in, capT t := Finset.prod_nonneg fun t _ => zero_le_one.trans (hcap1 t)
      nlinarith
    have hBbox_eq : ∏ t ∈ Bbox, capT t = (em.map (prodM forbP ban7 ban13 w fixed forbL)).prod := by
      rw [← List.prod_toFinset _ hem_nd]
      dsimp only [Bbox]
      rw [Finset.prod_biUnion (by
        intro M1 _ M2 _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
        exact hne (congrArg Prod.snd heq).symm)]
      apply Finset.prod_congr rfl
      intro M _
      rw [Finset.prod_image (by intro i _ j _ h; exact congrArg Prod.fst h)]
      dsimp only [prodM, ibFn, capT, valM]
      rw [← List.prod_toFinset _ (List.nodup_range)]
      simp only [List.toFinset_range]
    exact (hstep1.trans hstep2).trans (le_of_eq hBbox_eq)
  -- 2b. Outside bound via loss_product_inv
  have hout_term : ∀ t ∈ T_out, (0 : ℚ) < valM t ∧ 2 ≤ (valM t : ℚ) ∧
      w (valM t - 1) ≤ (1 - 2 / (valM t : ℚ))⁻¹ := by
    intro t ht
    obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
    have hpeq := (hg_eq p hpL).1
    have hp7 := (hL_mem p hpL).2.1
    have hMpos : (0 : ℚ) < (valM (g p) : ℚ) := by exact_mod_cast (by omega : 0 < valM (g p))
    have hMge : (8 : ℚ) ≤ (valM (g p) : ℚ) := by exact_mod_cast (by omega : 8 ≤ valM (g p))
    refine ⟨hMpos, by linarith, ?_⟩
    have hsub1 : valM (g p) - 1 = p := by omega
    rw [hsub1]
    have hwb := (hw_bnd p hpL).2
    refine hwb.trans ?_
    have hpc : (p : ℚ) = (valM (g p) : ℚ) - 1 := by
      have : (p : ℚ) + 1 = (valM (g p) : ℚ) := by exact_mod_cast hpeq.symm
      linarith
    rw [hpc]
    have hne : (valM (g p) : ℚ) ≠ 0 := hMpos.ne'
    have hsub2 : (1 : ℚ) - 2 / (valM (g p) : ℚ) = ((valM (g p) : ℚ) - 2) / (valM (g p) : ℚ) := by
      field_simp [hne]
    rw [hsub2, inv_div]
    apply le_of_eq
    congr 1 <;> ring
  have hprod_out_le : ∏ t ∈ T_out, w (valM t - 1) ≤ (∏ t ∈ T_out, (1 - 2 / (valM t : ℚ)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_le_prod
    · intro t ht
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
      have : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
      rw [this]; exact zero_le_one.trans (hw_bnd p hpL).1
    · intro t ht; exact (hout_term t ht).2.2
  -- Bound ∑ t ∈ T_out, 2 / valM t
  let T_out1 := T_out.filter fun t => t.2 ∈ emFin
  let T_out2 := T_out.filter fun t => t.2 ∉ emFin
  have hsum_out1 : ∑ t ∈ T_out1, 2 / (valM t : ℚ) ≤
      (em.map fun (M : ℕ) => cM M / ((2 : ℚ) ^ (if M == 1 then 22 else 18) * (M : ℚ))).sum := by
    rw [← List.sum_toFinset _ hem_nd]
    have hfiber : ∑ t ∈ T_out1, 2 / (valM t : ℚ) =
        ∑ M ∈ emFin, ∑ t ∈ T_out1.filter (fun t => t.2 = M), 2 / (valM t : ℚ) := by
      rw [Finset.sum_fiberwise_of_maps_to (fun t ht => (Finset.mem_filter.mp ht).2)]
    rw [hfiber]
    apply Finset.sum_le_sum
    intro M hMem
    let fm := T_out1.filter (fun t => t.2 = M)
    change ∑ t ∈ fm, 2 / (valM t : ℚ) ≤ _
    by_cases hne : fm.Nonempty
    · obtain ⟨t0, ht0⟩ := hne
      have ht0T := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht0).1).1).1
      obtain ⟨p0, hp0L, rfl⟩ := Finset.mem_image.mp ht0T
      have hM_eq : (g p0).2 = M := (Finset.mem_filter.mp ht0).2
      have hMpos : 0 < M := hM_eq ▸ (hg_eq p0 hp0L).2.1
      have hM3 : M % 3 ≠ 0 := hM_eq ▸ (hg_eq p0 hp0L).2.2.1
      let I := fm.image Prod.fst
      have hrew : ∑ t ∈ fm, 2 / (valM t : ℚ) = ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * (M : ℚ)) := by
        dsimp only [I]
        rw [Finset.sum_image (by
          intro x hx y hy heq
          have ex := (Finset.mem_filter.mp hx).2
          have ey := (Finset.mem_filter.mp hy).2
          exact Prod.ext heq (ex.trans ey.symm))]
        apply Finset.sum_congr rfl
        intro t ht
        have hM' := (Finset.mem_filter.mp ht).2
        dsimp only [valM]; rw [hM']; push_cast; rfl
      rw [hrew]
      apply sum_parity_tail hMpos hM3 (by split_ifs <;> decide) I
      intro i hi
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
      have hM' := (Finset.mem_filter.mp ht).2
      have ht_o1 := (Finset.mem_filter.mp ht).1
      have ht_o := (Finset.mem_filter.mp ht_o1).1
      have hnot_in := (Finset.mem_filter.mp ht_o).2
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht_o).1
      have hge : ibFn M ≤ (g p).1 := by
        have hMem' : (g p).2 ∈ emFin := hM'.symm ▸ hMem
        have : ¬ (g p).1 < ibFn (g p).2 := fun hlt => hnot_in ⟨hMem', hlt⟩
        rw [← hM']; omega
      have hmod := (hg_eq p hpL).2.2.2
      dsimp only [valM] at hmod
      rw [hM'] at hmod
      exact ⟨hge, hmod⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      dsimp only [cM]
      split_ifs <;> positivity
  have hsum_out2 : ∑ t ∈ T_out2, 2 / (valM t : ℚ) ≤
      ((fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod +
       (1 / 3 : ℚ) * (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod) *
       ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (5 - fixed.length) -
      (em.map fun (M : ℕ) => cM M / (M : ℚ)).sum := by
    let Ms := T_out2.image Prod.snd
    have hdisj_M : Disjoint Ms emFin := by
      rw [Finset.disjoint_left]
      intro M hM1 hM2
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hM1
      exact (Finset.mem_filter.mp ht).2 hM2
    have hfiber : ∑ t ∈ T_out2, 2 / (valM t : ℚ) ≤ ∑ M ∈ Ms, cM M / (M : ℚ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (fun t ht => Finset.mem_image_of_mem _ ht)]
      apply Finset.sum_le_sum
      intro M hM
      obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp hM
      have ht0T := (Finset.mem_filter.mp (Finset.mem_filter.mp ht0).1).1
      obtain ⟨p0, hp0L, rfl⟩ := Finset.mem_image.mp ht0T
      have hMpos := (hg_eq p0 hp0L).2.1
      have hM3 := (hg_eq p0 hp0L).2.2.1
      let fm := T_out2.filter fun t => t.2 = (g p0).2
      let I := fm.image Prod.fst
      have hrew : ∑ t ∈ fm, 2 / (valM t : ℚ) = ∑ i ∈ I, 2 / ((2 : ℚ) ^ (i + 1) * ((g p0).2 : ℚ)) := by
        dsimp only [I]
        rw [Finset.sum_image (by
          intro x hx y hy heq
          exact Prod.ext heq ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))]
        apply Finset.sum_congr rfl
        intro t ht
        dsimp only [valM]; rw [(Finset.mem_filter.mp ht).2]; push_cast; rfl
      rw [hrew]
      have h0 := sum_parity_tail (ib := 0) hMpos hM3 (by decide) I (by
        intro i hi
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
        have hM' := (Finset.mem_filter.mp ht).2
        obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1
        have hmod := (hg_eq p hpL).2.2.2
        dsimp only [valM] at hmod
        rw [hM'] at hmod
        exact ⟨Nat.zero_le _, hmod⟩)
      simpa using h0
    have hF_prop : ∀ M ∈ Ms ∪ em.toFinset, 0 < M ∧ M.primeFactors ⊆ S := by
      intro M hM
      rcases Finset.mem_union.mp hM with hM1 | hM2
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hM1
        obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
        exact ⟨(hg_eq p hpL).2.1, (hL_mem p hpL).2.2.2.2.2.2.2⟩
      · have hsm := primeFactors_of_isSmooth (fun r hr => (hfix_p r hr).1) (hsmooth M (List.mem_toFinset.mp hM2))
        exact ⟨hsm.1, hsm.2.trans hfix_sub⟩
    exact hfiber.trans (smooth_char_bound_5 hS7 hnd_fix hem_nd hdisj hunion hlo hlo7 hrcard hdisj_M hF_prop)
  have hsum_out : ∑ t ∈ T_out, 2 / (valM t : ℚ) ≤
      (((fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod +
        (1 / 3 : ℚ) * (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod) *
       ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (5 - fixed.length) -
       (em.map fun (M : ℕ) => cM M / (M : ℚ)).sum) +
      (em.map fun (M : ℕ) => cM M / ((2 : ℚ) ^ (if M == 1 then 22 else 18) * (M : ℚ))).sum := by
    have hsp := (Finset.sum_filter_add_sum_filter_not T_out (fun t => t.2 ∈ emFin) (fun t => 2 / (valM t : ℚ))).symm
    change ∑ t ∈ T_out, 2 / (valM t : ℚ) = (∑ t ∈ T_out1, 2 / (valM t : ℚ)) + ∑ t ∈ T_out2, 2 / (valM t : ℚ) at hsp
    linarith only [hsp, hsum_out1, hsum_out2]
  set tailVal : ℚ := (((fixed.map fun (r : ℕ) => (r : ℚ) / ((r : ℚ) - 1)).prod +
      (1 / 3 : ℚ) * (fixed.map fun (r : ℕ) => (r : ℚ) / (if r % 3 = 1 then (r : ℚ) - 1 else (r : ℚ) + 1)).prod) *
     ((lo : ℚ) / ((lo : ℚ) - 1)) ^ (5 - fixed.length) -
     (em.map fun (M : ℕ) => cM M / (M : ℚ)).sum) +
    (em.map fun (M : ℕ) => cM M / ((2 : ℚ) ^ (if M == 1 then 22 else 18) * (M : ℚ))).sum
  have hloss := loss_product_inv T_out (fun t => 2 / (valM t : ℚ))
    (fun t ht => div_nonneg (by norm_num) (hout_term t ht).1.le)
    (fun t ht => (div_le_one (hout_term t ht).1).mpr (hout_term t ht).2.1)
  have hpos1 : 0 < 1 - tailVal := by linarith
  have hprod_out : ∏ t ∈ T_out, w (valM t - 1) ≤ (1 - tailVal)⁻¹ :=
    hprod_out_le.trans (inv_anti₀ hpos1 (by linarith))
  have hL_le : ∏ p ∈ L, w p ≤ (em.map (prodM forbP ban7 ban13 w fixed forbL)).prod * (1 - tailVal)⁻¹ := by
    rw [hbij, ← Finset.prod_filter_mul_prod_filter_not T (fun t => t.2 ∈ emFin ∧ t.1 < ibFn t.2) (fun t => w (valM t - 1))]
    have hnn1 : 0 ≤ ∏ t ∈ T_in, w (valM t - 1) := Finset.prod_nonneg fun t ht => by
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
      have : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
      rw [this]; exact zero_le_one.trans (hw_bnd p hpL).1
    have hnn2 : 0 ≤ ∏ t ∈ T_out, w (valM t - 1) := Finset.prod_nonneg fun t ht => by
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
      have : valM (g p) - 1 = p := by have := (hg_eq p hpL).1; omega
      rw [this]; exact zero_le_one.trans (hw_bnd p hpL).1
    exact mul_le_mul hprod_in hprod_out hnn2 (hnn1.trans hprod_in)
  -- Combine with hprod_lb!
  have hbase_nn : 0 ≤ (1 + (1 : ℚ) / 2 ^ 23) * (4 / 3) := by positivity
  have hS_nn : 0 ≤ ∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hL_nn : 0 ≤ ∏ p ∈ L, w p := Finset.prod_nonneg fun p hp => zero_le_one.trans (hw_bnd p hp).1
  have hcomb : (2 : ℚ) ≤
      ((4 / 3 : ℚ) * (1 + 1 / (2 : ℚ) ^ 23) *
        (fixed.map fun (r : ℕ) => 1 + 1 / (r : ℚ) ^ eMin strong e11 e19 r).prod *
        (1 + 1 / (lo : ℚ) ^ 2) ^ (5 - fixed.length)) *
      (em.map (prodM forbP ban7 ban13 w fixed forbL)).prod * (1 - tailVal)⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_left hS_prod hbase_nn
    have h2 := mul_le_mul h1 hL_le hL_nn (mul_nonneg hbase_nn (hS_nn.trans hS_prod))
    calc (2 : ℚ) ≤ _ := hprod_lb
      _ ≤ _ := h2
      _ = _ := by ring
  have hmul_pos := mul_le_mul_of_nonneg_right hcomb hpos1.le
  rw [mul_assoc, inv_mul_cancel₀ hpos1.ne', mul_one] at hmul_pos
  linarith

private theorem refute_with_cert
    {n : ℕ} {S : Finset ℕ} {cap : ℕ → ℕ} {ds keys forbP forbL : List ℕ}
    {ban7 ban13 leaf61 strong e11 e19 : Bool} {w : ℕ → ℚ}
    (hPmax : ∀ c, 7 ≤ cap c)
    (hds : ∀ d ∈ ds, d.Prime ∧ d ≠ 2 ∧ d ∉ insert 3 S)
    (hdef : ∀ p, p ∉ keys → w p = ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (htab : checkTable ds forbP ban7 ban13 leaf61 cap keys w = true)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1)
    (hn5 : ¬ 5 ∣ n)
    (ha23 : 23 ≤ padicValNat 2 n)
    (hsimp : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r)
    (hScard : S.card = 5)
    (hexp : ∀ r ∈ S, eMin strong e11 e19 r ≤ n.factorization r)
    (hforbP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p ∉ forbP)
    (hban7 : ban7 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p = 13 ∨ p % 7 ≠ 6)
    (hban13 : ban13 = true → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), p = 103 ∨ p % 13 ≠ 12)
    (hleaf61 : leaf61 = true → 61 ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S) → ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S), ¬ 61 ∣ p + 1)
    (hforbL : ∀ p ∈ (n.primeFactors.erase 2).filter (fun p => p ∉ insert 3 S),
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ insert 3 S) → p ∉ forbL)
    (fixed : List ℕ) (rest : Finset ℕ) (lo : ℕ) (em : List ℕ)
    (hnd : fixed.Nodup) (hdisj : Disjoint fixed.toFinset rest) (hunion : fixed.toFinset ∪ rest = S)
    (hlo : ∀ r ∈ rest, lo ≤ r)
    (htree : checkLeaf forbP ban7 ban13 w forbL strong e11 e19 fixed lo em = true) : False := by
  classical
  let N : Finset ℕ := insert 3 S
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ N)
  have hn0 := hn.2.ne'
  have simp_exp : ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ N → n.factorization q = 1 := by
    intro q hq hq2 hout
    have hpos := fact_pos hq
    by_contra he
    have hp := Nat.prime_of_mem_primeFactors hq
    have hmem := (hS q).mpr ⟨hp, hq2, (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
    exact hout (Finset.mem_insert_of_mem hmem)
  have hP : ∀ p ∈ P, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S := by
    intro p hp
    obtain ⟨he, ho⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2, hm⟩ := Finset.mem_erase.mp he
    have ⟨pp, pn, _⟩ := Nat.mem_primeFactors.mp hm
    have pe := simp_exp p hm h2 ho
    have pm := hsimp p hm h2 pe
    have h3ne : p ≠ 3 := fun h => ho (h ▸ Finset.mem_insert_self 3 S)
    have hmod : p % 3 ≠ 0 := fun h0 =>
      h3ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hodd := Nat.odd_iff.mp (pp.odd_of_ne_two h2)
    have pbig := pp.two_le
    have h5ne : p ≠ 5 := fun h => hn5 (h ▸ pn)
    have pf : p % 5 ≠ 4 := by
      intro m
      apply hn5
      exact Erdos1052H2R3.factor_dvd_n (d := 1) hn pp pn (by decide) (by decide)
        (by simp [pe]) (by rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega)
    exact ⟨pp, by omega, by omega, pf, fun h => ho (Finset.mem_insert_of_mem h)⟩
  have hPel : ∀ p ∈ P, pseudoElig forbP ban7 ban13 p = true := fun p hp => by
    obtain ⟨pp, h7, h6, h5, _⟩ := hP p hp
    exact pseudoElig_of_prime pp h7 h6 h5 (hforbP p hp) (fun hb => hban7 hb p hp) (fun hb => hban13 hb p hp)
  have E := kernel_balance hn (two_dvd_of_isUnitaryPerfect hn) simp_exp
  have hprime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP p hp).1, by have := (hP p hp).2.1; omega⟩
  have base : ∀ c : ℕ, c.Prime →
      c ∣ (∏ v ∈ (n.primeFactors.erase 2).filter (fun v => v ∈ N), v ^ n.factorization v) → c ∈ N := by
    intro c hc hd
    obtain ⟨v, hv, hcv⟩ := (hc.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hv', hvn⟩ := Finset.mem_filter.mp hv
    have vp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hv')
    have eq := (Nat.prime_dvd_prime_iff_eq hc vp).mp (hc.dvd_of_dvd_pow hcv)
    exact eq.symm ▸ hvn
  have hf := facts hprime base E
  -- Extract table specs
  obtain ⟨g,hg⟩ := exists_child N
  have hkey_spec : ∀ c ∈ keys,
      let Pmax := cap c
      (1 + 1 / (c : ℚ) ≤ w c ∧ w c ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1)) ∧
      (¬ (leaf61 = true ∧ c = 61) →
        (1 + 1 / (c : ℚ)) * (((Pmax : ℚ) + 2) / (Pmax : ℚ)) ≤ w c ∧
        ∀ t < Pmax / (6 * c) + 2,
          let u := 6 * t + 2
          let p := u * c - 1
          u % c ≠ 0 → p ≤ Pmax → blocked ds forbP ban7 ban13 c u = false → pseudoElig forbP ban7 ban13 p = true →
          (1 + 1 / (c : ℚ)) * w p ≤ w c) := by
    intro c hc
    have h1 := List.all_eq_true.mp htab c hc
    by_cases h61 : leaf61 = true ∧ c = 61
    · rcases h61 with ⟨hl61, rfl⟩
      have hc61 : (leaf61 && 61 == 61) = true := by simp [hl61]
      rw [if_pos hc61] at h1
      have h2 := of_decide_eq_true h1
      refine ⟨⟨h2.1, by norm_num at h2 ⊢; linarith [h2.2]⟩, fun h => (h ⟨hl61, rfl⟩).elim⟩
    · have hnc61 : ¬ (leaf61 && c == 61) = true := by simp [h61]
      rw [if_neg hnc61] at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h1
      refine ⟨⟨h1.1.1, h1.1.2.1⟩, fun _ => ⟨h1.1.2.2, fun t ht huc hple hbl hpel => ?_⟩⟩
      have h2 := h1.2 t ht
      split_ifs at h2 with hcond
      · exfalso
        rcases hcond with h | h | h | h
        · exact huc h
        · omega
        · simp [hbl] at h
        · simp [hpel] at h
      · exact of_decide_eq_true h2
  have hw_elig_bnd : ∀ p : ℕ, pseudoElig forbP ban7 ban13 p = true →
      1 + 1 / (p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hp7 : 7 ≤ p := by
      simp only [pseudoElig, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.1.1.1.1.1
    by_cases hk : p ∈ keys
    · exact (hkey_spec p hk).1
    · rw [hdef p hk]
      exact ⟨one_add_le_B (by omega), le_rfl⟩
  have hw_elig1 : ∀ p : ℕ, pseudoElig forbP ban7 ban13 p = true → 1 ≤ w p := fun p hp => by
    have h1 := (hw_elig_bnd p hp).1
    have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith
  have hw_step : ∀ p ∈ P, ∀ c ∈ P, g p = c → (1 + 1 / (c : ℚ)) * w p ≤ w c := by
    intro p hp c hc hgc
    have hcd := hgc ▸ (hg p).1
    let Pmax := cap c
    have hcap : 7 ≤ Pmax := hPmax c
    obtain ⟨pp, pb, pm, pf, _⟩ := hP p hp
    obtain ⟨cp, cb, cm, cf, _⟩ := hP c hc
    have hle := two_mul_le cp (by omega) pp (by omega) hcd
    by_cases hck : c ∈ keys
    · by_cases h61 : leaf61 = true ∧ c = 61
      · exfalso; exact hleaf61 h61.1 (h61.2 ▸ hc) p hp (h61.2 ▸ hcd)
      · have hspec := (hkey_spec c hck).2 h61
        by_cases hbig : Pmax < p
        · have hwp := (hw_elig_bnd p (hPel p hp)).2
          have hanti : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ ((Pmax : ℚ) + 2) / (Pmax : ℚ) := by
            have h1 := B_anti (a := Pmax + 1) (b := p) (by omega) (by omega)
            have h2 : (((Pmax + 1 : ℕ) : ℚ) + 1) / (((Pmax + 1 : ℕ) : ℚ) - 1) =
                ((Pmax : ℚ) + 2) / (Pmax : ℚ) := by push_cast; ring
            rwa [h2] at h1
          exact (mul_le_mul_of_nonneg_left (hwp.trans hanti) (by positivity)).trans hspec.1
        · obtain ⟨u, hu⟩ := hcd
          have um : u % 6 = 2 := by
            have eq := congrArg (fun x : ℕ => x % 6) hu
            change (p + 1) % 6 = (c * u) % 6 at eq
            rw [Nat.add_mod, Nat.mul_mod, cm, pm] at eq
            simpa using eq.symm
          have hnsq : ¬ c * c ∣ p + 1 :=
            hf.2.2.2.2.2.1 c cp (by omega) (Finset.mem_filter.mp hc).2 p hp
          have huc : u % c ≠ 0 := by
            intro h0
            obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
            exact hnsq ⟨k, by rw [hu, hk]; ring⟩
          let t := u / 6
          have hut : 6 * t + 2 = u := by dsimp only [t]; omega
          have hpeq : (6 * t + 2) * c - 1 = p := by rw [hut, mul_comm, ← hu]; omega
          have htlt : t < Pmax / (6 * c) + 2 := by
            have hcpos : 0 < 6 * c := by omega
            have hle1 : t * (6 * c) ≤ Pmax + 1 := by nlinarith
            have hle2 : t ≤ (Pmax + 1) / (6 * c) := (Nat.le_div_iff_mul_le hcpos).mpr hle1
            have hle3 : (Pmax + 1) / (6 * c) ≤ Pmax / (6 * c) + 1 := by
              apply Nat.div_le_of_le_mul
              nlinarith [Nat.div_add_mod Pmax (6 * c), Nat.mod_lt Pmax hcpos]
            omega
          have hbl : blocked ds forbP ban7 ban13 c u = false := by
            apply Bool.eq_false_iff.mpr
            intro hb
            obtain ⟨d,hd,hit⟩ := List.any_eq_true.mp hb
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hit
            obtain ⟨dv,alt⟩ := hit
            obtain ⟨dp,d2,dN⟩ := hds d hd
            have dd : d ∣ p + 1 := hu ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero dv) c
            rcases alt with lt | ne
            · have := (hg p).2.2.2 d dp d2 dN dd
              omega
            · have dP := hf.1 d dp d2 dN p hp dd
              simpa [hPel d dP] using ne
          have hcall := hspec.2 t htlt (by rw [hut]; exact huc) (by omega) (hut ▸ hbl) (hpeq.symm ▸ hPel p hp)
          rwa [hpeq] at hcall
    · rw [hdef c hck]
      have hwp := (hw_elig_bnd p (hPel p hp)).2
      exact (mul_le_mul_of_nonneg_left hwp (by positivity)).trans (B_step (by omega) hle)
  -- Apply path_bound on P
  let L := P.filter fun q => g q ∉ P
  have ge : ∀ {p}, p ∈ P → g p ≠ 1 → g p ∈ P := fun hp hn1 => by
    obtain ⟨hgp, hg2, hgN⟩ := (hg _).2.2.1 hn1
    exact hf.1 _ hgp hg2 hgN _ hp (hg _).1
  have hpbound : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ L, w q :=
    path_bound g w P.card P rfl (fun p hp => by have := (hP p hp).2.1; omega)
      (fun p hp hgp => by
        have le := two_mul_le (hP _ hgp).1 (by have := (hP _ hgp).2.1; omega)
          (hP _ hp).1 (by have := (hP _ hp).2.1; omega) (hg p).1
        have := (hP _ hgp).1.two_le; omega)
      (fun p hp q hq hgp heq => by
        have cp := (hP _ hgp).1
        obtain ⟨_, h2, hN⟩ := (hg p).2.2.1 cp.ne_one
        exact hf.2.2.1 _ cp h2 hN p hp q hq (hg p).1 (heq.symm ▸ (hg q).1))
      (fun p hp => (hw_elig_bnd p (hPel p hp)).1)
      (fun p hp hgp => hw_step p hp (g p) hgp rfl)
  have hL_mem : ∀ p ∈ L, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4 ∧ p ∉ S ∧ p ∉ forbL ∧
      pseudoElig forbP ban7 ban13 p = true ∧
      (ordCompl[2] (p + 1)).primeFactors ⊆ S := by
    intro p hpL
    obtain ⟨hpP, hnot⟩ := Finset.mem_filter.mp hpL
    obtain ⟨pp, h7, h6, h5, hpS⟩ := hP p hpP
    have hg1 : g p = 1 := by by_contra hne; exact hnot (ge hpP hne)
    have hall := (hg p).2.1 hg1
    refine ⟨pp, h7, h6, h5, hpS, hforbL p hpP hall, hPel p hpP, fun q hq => ?_⟩
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h2 => Nat.not_dvd_ordCompl Nat.prime_two (by omega) (h2 ▸ hqd)
    have hqN := hall q hqp hq2 (hqd.trans (Nat.ordCompl_dvd (p + 1) 2))
    have hq3 : q ≠ 3 := by
      rintro rfl
      have : 3 ∣ p + 1 := hqd.trans (Nat.ordCompl_dvd (p + 1) 2)
      omega
    exact (Finset.mem_insert.mp hqN).resolve_left hq3
  -- Abundance inequality for S and P
  have habund : 2 ≤ (1 + (1 : ℚ) / 2 ^ 23) * (4 / 3) *
      (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) * (∏ p ∈ L, w p) := by
    let a := padicValNat 2 n
    let T := (n.primeFactors.erase 2).erase 3
    let f : ℕ → ℚ := fun p => (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p
    have hST : S ⊆ T := fun r hr => by
      obtain ⟨rp, r2, rsq⟩ := (hS r).mp hr
      have r3 : r ≠ 3 := by
        rintro rfl
        have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp rsq
        omega
      exact Finset.mem_erase.mpr ⟨r3, Finset.mem_erase.mpr ⟨r2,
        Nat.mem_primeFactors.mpr ⟨rp, (dvd_pow_self r (by decide : 2 ≠ 0)).trans rsq, hn0⟩⟩⟩
    have hTsdiff : T \ S = P := by
      ext p
      simp only [T, P, N, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_insert, not_or]
      tauto
    have hff : ∀ q : ℕ, 1 < q → f q = 1 + 1 / (q : ℚ) ^ n.factorization q := fun q hq => by
      have pq : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
      dsimp only [f]; field_simp; ring
    have hsameP : ∏ p ∈ P, f p = ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨he, ho⟩ := Finset.mem_filter.mp hp
      obtain ⟨h2, hm⟩ := Finset.mem_erase.mp he
      have pe := simp_exp p hm h2 ho
      rw [hff p (Nat.prime_of_mem_primeFactors hm).one_lt, pe, pow_one]
    have hsameS : ∏ r ∈ S, f r = ∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r) :=
      Finset.prod_congr rfl fun r hr => hff r (hS7 r hr).1.one_lt
    have hsplitT : ∏ p ∈ T, f p = (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) *
        ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
      rw [← Finset.prod_sdiff hST, hTsdiff, hsameP, hsameS, mul_comm]
    have hexact : (2 : ℚ) = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) * ∏ p ∈ T, f p := by
      change 2 = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) *
        ∏ p ∈ (n.primeFactors.erase 2).erase 3,
          ((1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p)
      rw [Erdos1052H2R3.weight_R_eq hn h3]
      change 2 = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) * (3 * 2 ^ (a - 1) / (1 + 2 ^ a))
      have ha1 : a = (a - 1) + 1 := by dsimp only [a]; omega
      have hpwr : (2 : ℚ) ^ a = 2 * (2 : ℚ) ^ (a - 1) := by nth_rw 1 [ha1]; rw [pow_succ, mul_comm]
      rw [hpwr]
      have hpos : (0 : ℚ) < 2 ^ (a - 1) := by positivity
      field_simp; ring
    have h2a : 1 + (1 : ℚ) / 2 ^ a ≤ 1 + (1 : ℚ) / 2 ^ 23 := by
      have : 23 ≤ a := ha23
      gcongr <;> norm_num
    have hSnn : 0 ≤ ∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hPnn : 0 ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    calc (2 : ℚ) = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) * ∏ p ∈ T, f p := hexact
      _ = (1 + (1 : ℚ) / 2 ^ a) * (4 / 3) *
            (∏ r ∈ S, (1 + 1 / (r : ℚ) ^ n.factorization r)) *
            (∏ p ∈ P, (1 + 1 / (p : ℚ))) := by rw [hsplitT]; ring
      _ ≤ _ := by gcongr
  have hw_L : ∀ p ∈ L, 1 ≤ w p ∧ w p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p hp =>
    ⟨hw_elig1 p (hL_mem p hp).2.2.2.2.2.2.1, (hw_elig_bnd p (hL_mem p hp).2.2.2.2.2.2.1).2⟩
  exact checkLeaf_refutes hn h3 ha23 hS hS7 hScard hexp hL_mem hw_L hw_elig1 habund
    fixed rest lo em hnd hdisj hunion hlo htree


private inductive Table where
  | tip
  | node (key num den : ℕ) (left right : Table)
private def Table.keys : Table → List ℕ
  | .tip => []
  | .node p _ _ l r => p :: (l.keys ++ r.keys)
private def Table.weight (p : ℕ) : Table → ℚ
  | .tip => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  | .node q num den l r =>
    if p < q then l.weight p else if p = q then (num : ℚ) / den else r.weight p
private theorem Table.default (T : Table) (p : ℕ) (h : p ∉ T.keys) :
    T.weight p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  induction T with
  | tip => rfl
  | node q a b l r il ir =>
    simp only [Table.keys, List.mem_cons, List.mem_append, not_or] at h
    simp only [Table.weight, if_neg h.1]
    split <;> first | exact il h.2.1 | exact ir h.2.2

private def free : Table :=
  (.node 1213 10623107 10613750
    (.node 541 2168 2163
    (.node 241 2299 2289
    (.node 73 1591 1569
    (.node 37 1634 1569
    (.node 13 5824 5349
    (.node 7 6656 5349
    .tip .tip) (.node 31 8192 7791
    .tip .tip)) (.node 61 7936 7791
    (.node 43 5005286 4886875
    .tip .tip) (.node 67 7735442 7616875
    .tip .tip))) (.node 157 10112 10011
    (.node 127 832 825
    (.node 103 5408 5349
    .tip .tip) (.node 151 2432 2415
    .tip .tip)) (.node 193 6208 6171
    (.node 163 5740328 5700625
    .tip .tip) (.node 211 9328 9261
    .tip .tip)))) (.node 373 2431 2424
    (.node 313 10048 10011
    (.node 277 4448 4431
    (.node 271 2176 2163
    .tip .tip) (.node 283 1349 1344
    .tip .tip)) (.node 337 2197 2187
    (.node 331 5312 5283
    .tip .tip) (.node 367 16192 16125
    .tip .tip))) (.node 463 3016 3009
    (.node 421 9284 9261
    (.node 397 2587 2580
    .tip .tip) (.node 457 10076 10053
    .tip .tip)) (.node 523 3406 3399
    (.node 487 7808 7791
    .tip .tip) .tip)))) (.node 877 7682939 7669375
    (.node 673 4381 4374
    (.node 607 5320304 5306875
    (.node 571 2288 2283
    (.node 547 4795274 4781875
    .tip .tip) (.node 577 5057789 5044375
    .tip .tip)) (.node 631 3002 2997
    (.node 613 2456 2451
    .tip .tip) (.node 661 5296 5283
    .tip .tip))) (.node 757 4927 4920
    (.node 733 16148 16125
    (.node 691 5536 5523
    .tip .tip) (.node 751 3008 3003
    .tip .tip)) (.node 823 5356 5349
    (.node 787 12608 12591
    .tip .tip) .tip))) (.node 1087 4760272 4755625
    (.node 991 3968 3963
    (.node 907 5902 5895
    (.node 883 3867721 3863125
    .tip .tip) (.node 967 8470484 8456875
    .tip .tip)) (.node 1033 4136 4131
    (.node 997 8732999 8719375
    .tip .tip) (.node 1051 4602763 4598125
    .tip .tip))) (.node 1153 10098077 10088750
    (.node 1117 9783059 9773750
    (.node 1093 9573047 9563750
    .tip .tip) (.node 1123 4917781 4913125
    .tip .tip)) (.node 1201 10518101 10508750
    (.node 1171 10255586 10241875
    .tip .tip) .tip))))) (.node 2143 9380536 9375625
    (.node 1663 7280416 7275625
    (.node 1423 5696 5691
    (.node 1303 5705326 5700625
    (.node 1291 5652823 5648125
    (.node 1237 10833119 10819375
    .tip .tip) (.node 1297 10384 10371
    .tip .tip)) (.node 1327 8632 8625
    (.node 1321 5288 5283
    .tip .tip) (.node 1381 5528 5523
    .tip .tip))) (.node 1543 6176 6171
    (.node 1453 12723227 12713750
    (.node 1447 6335362 6330625
    .tip .tip) (.node 1471 6440368 6435625
    .tip .tip)) (.node 1621 6488 6483
    (.node 1597 13983299 13973750
    .tip .tip) .tip))) (.node 1873 7496 7491
    (.node 1753 15348377 15338750
    (.node 1741 15243371 15233750
    (.node 1723 7542931 7538125
    .tip .tip) (.node 1747 7647937 7643125
    .tip .tip)) (.node 1801 7208 7203
    (.node 1783 7805446 7800625
    .tip .tip) (.node 1831 8015458 8010625
    .tip .tip))) (.node 2017 17658509 17648750
    (.node 1951 7808 7803
    (.node 1933 16923467 16913750
    .tip .tip) (.node 1993 17448497 17438750
    .tip .tip)) (.node 2083 9118021 9113125
    (.node 2053 17973527 17963750
    .tip .tip) .tip)))) (.node 2593 10376 10371
    (.node 2371 10378093 10373125
    (.node 2287 10010572 10005625
    (.node 2203 8816 8811
    (.node 2161 18918581 18908750
    .tip .tip) (.node 2251 9853063 9848125
    .tip .tip)) (.node 2341 20493671 20483750
    (.node 2293 20073647 20063750
    .tip .tip) (.node 2347 10273087 10268125
    .tip .tip))) (.node 2473 21648737 21638750
    (.node 2383 10430596 10425625
    (.node 2377 20808689 20798750
    .tip .tip) (.node 2437 21333719 21323750
    .tip .tip)) (.node 2521 22068761 22058750
    (.node 2503 10016 10011
    .tip .tip) .tip))) (.node 2797 24483899 24473750
    (.node 2683 11743171 11738125
    (.node 2671 11690668 11685625
    (.node 2647 11585662 11580625
    .tip .tip) (.node 2677 23433839 23423750
    .tip .tip)) (.node 2731 11953183 11948125
    (.node 2713 23748857 23738750
    .tip .tip) (.node 2767 12110692 12105625
    .tip .tip))) (.node 2887 12635722 12630625
    (.node 2833 24798917 24788750
    (.node 2803 12268201 12263125
    .tip .tip) (.node 2857 25008929 24998750
    .tip .tip)) (.node 2971 11888 11883
    (.node 2917 25533959 25523750
    .tip .tip) .tip))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem ok_free : checkTable [] [] true false false (fun _ => 35000) free.keys free.weight = true :=
  by decide +kernel

private def terminal : Table :=
  (.node 1213 10623107 10613750
    (.node 541 2168 2163
    (.node 241 2299 2289
    (.node 73 1591 1569
    (.node 37 1634 1569
    (.node 13 5824 5349
    (.node 7 6656 5349
    .tip .tip) (.node 31 64 61
    .tip .tip)) (.node 61 62 61
    (.node 43 5005286 4886875
    .tip .tip) (.node 67 7735442 7616875
    .tip .tip))) (.node 157 10112 10011
    (.node 127 832 825
    (.node 103 5408 5349
    .tip .tip) (.node 151 2432 2415
    .tip .tip)) (.node 193 6208 6171
    (.node 163 5740328 5700625
    .tip .tip) (.node 211 9328 9261
    .tip .tip)))) (.node 373 2431 2424
    (.node 313 10048 10011
    (.node 277 4448 4431
    (.node 271 2176 2163
    .tip .tip) (.node 283 1349 1344
    .tip .tip)) (.node 337 2197 2187
    (.node 331 5312 5283
    .tip .tip) (.node 367 16192 16125
    .tip .tip))) (.node 463 3016 3009
    (.node 421 9284 9261
    (.node 397 2587 2580
    .tip .tip) (.node 457 10076 10053
    .tip .tip)) (.node 523 3406 3399
    (.node 487 7808 7791
    .tip .tip) .tip)))) (.node 877 7682939 7669375
    (.node 673 4381 4374
    (.node 607 5320304 5306875
    (.node 571 2288 2283
    (.node 547 4795274 4781875
    .tip .tip) (.node 577 5057789 5044375
    .tip .tip)) (.node 631 3002 2997
    (.node 613 2456 2451
    .tip .tip) (.node 661 5296 5283
    .tip .tip))) (.node 757 4927 4920
    (.node 733 16148 16125
    (.node 691 5536 5523
    .tip .tip) (.node 751 3008 3003
    .tip .tip)) (.node 823 5356 5349
    (.node 787 12608 12591
    .tip .tip) .tip))) (.node 1087 4760272 4755625
    (.node 991 3968 3963
    (.node 907 5902 5895
    (.node 883 3867721 3863125
    .tip .tip) (.node 967 8470484 8456875
    .tip .tip)) (.node 1033 4136 4131
    (.node 997 8732999 8719375
    .tip .tip) (.node 1051 4602763 4598125
    .tip .tip))) (.node 1153 10098077 10088750
    (.node 1117 9783059 9773750
    (.node 1093 9573047 9563750
    .tip .tip) (.node 1123 4917781 4913125
    .tip .tip)) (.node 1201 10518101 10508750
    (.node 1171 10255586 10241875
    .tip .tip) .tip))))) (.node 2143 9380536 9375625
    (.node 1663 7280416 7275625
    (.node 1423 5696 5691
    (.node 1303 5705326 5700625
    (.node 1291 5652823 5648125
    (.node 1237 10833119 10819375
    .tip .tip) (.node 1297 10384 10371
    .tip .tip)) (.node 1327 8632 8625
    (.node 1321 5288 5283
    .tip .tip) (.node 1381 5528 5523
    .tip .tip))) (.node 1543 6176 6171
    (.node 1453 12723227 12713750
    (.node 1447 6335362 6330625
    .tip .tip) (.node 1471 6440368 6435625
    .tip .tip)) (.node 1621 6488 6483
    (.node 1597 13983299 13973750
    .tip .tip) .tip))) (.node 1873 7496 7491
    (.node 1753 15348377 15338750
    (.node 1741 15243371 15233750
    (.node 1723 7542931 7538125
    .tip .tip) (.node 1747 7647937 7643125
    .tip .tip)) (.node 1801 7208 7203
    (.node 1783 7805446 7800625
    .tip .tip) (.node 1831 8015458 8010625
    .tip .tip))) (.node 2017 17658509 17648750
    (.node 1951 7808 7803
    (.node 1933 16923467 16913750
    .tip .tip) (.node 1993 17448497 17438750
    .tip .tip)) (.node 2083 9118021 9113125
    (.node 2053 17973527 17963750
    .tip .tip) .tip)))) (.node 2593 10376 10371
    (.node 2371 10378093 10373125
    (.node 2287 10010572 10005625
    (.node 2203 8816 8811
    (.node 2161 18918581 18908750
    .tip .tip) (.node 2251 9853063 9848125
    .tip .tip)) (.node 2341 20493671 20483750
    (.node 2293 20073647 20063750
    .tip .tip) (.node 2347 10273087 10268125
    .tip .tip))) (.node 2473 21648737 21638750
    (.node 2383 10430596 10425625
    (.node 2377 20808689 20798750
    .tip .tip) (.node 2437 21333719 21323750
    .tip .tip)) (.node 2521 22068761 22058750
    (.node 2503 10016 10011
    .tip .tip) .tip))) (.node 2797 24483899 24473750
    (.node 2683 11743171 11738125
    (.node 2671 11690668 11685625
    (.node 2647 11585662 11580625
    .tip .tip) (.node 2677 23433839 23423750
    .tip .tip)) (.node 2731 11953183 11948125
    (.node 2713 23748857 23738750
    .tip .tip) (.node 2767 12110692 12105625
    .tip .tip))) (.node 2887 12635722 12630625
    (.node 2833 24798917 24788750
    (.node 2803 12268201 12263125
    .tip .tip) (.node 2857 25008929 24998750
    .tip .tip)) (.node 2971 11888 11883
    (.node 2917 25533959 25523750
    .tip .tip) .tip))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem ok_terminal : checkTable [] [] true false true (fun _ => 35000) terminal.keys terminal.weight = true :=
  by decide +kernel


private def Certified (fixed : List ℕ) (lo : ℕ) (e19 : Bool) : Prop :=
  (∃ em, checkLeaf [] true false free.weight [43] false false e19 fixed lo em = true) ∧
  (∃ em, checkLeaf [] true false free.weight [] false true e19 fixed lo em = true) ∧
  (∃ em, checkLeaf [] true false terminal.weight [241, 967] false false e19 fixed lo em = true)



private def limit (T : Table) (c : ℕ) : ℕ :=
  max 7 (⌈2 / (T.weight c / (1 + 1 / (c : ℚ)) - 1)⌉.toNat)

private def Routed (ds ban roots fixed : List ℕ) (z terminal strong high e19 : Bool)
    (lo : ℕ) : Prop :=
  ∃ T : Table, checkTable ds ban true z terminal (limit T) T.keys T.weight = true ∧
    ∃ em, checkLeaf ban true z T.weight roots strong high e19 fixed lo em = true

private def Sharp (ds fixed : List ℕ) (lo : ℕ) (strong e19 : Bool) : Prop :=
  Routed ds [103] [] fixed false false strong false e19 lo ∧
  Routed ds [] [43] fixed true false strong false e19 lo ∧
  Routed ds [] [] fixed true false strong true e19 lo ∧
  Routed ds [] [241,967,373] fixed true true strong false e19 lo ∧
  ∃ fl : List ℕ, (∀ p ∈ fl, p ≠ 43 ∧ p ≠ 373 ∧ 11 ∣ p + 1) ∧
    Routed ds [] fl fixed true true strong false e19 lo

private theorem eliminate (n : ℕ) (S : Finset ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1) (hn5 : ¬ 5 ∣ n) (haodd : padicValNat 2 n % 2 = 1)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hcard : S.card = 5)
    (h13 : 13 ∣ n) (h7S : 7 ∉ S) (h13S : 13 ∉ S) (h11S : 11 ∈ S)
    (fixed : List ℕ) (lo : ℕ) (e19 : Bool) (hn181 : e19 = true → 181 ∉ S)
    (hnd : fixed.Nodup) (hsub : fixed.toFinset ⊆ S)
    (hlo : ∀ r ∈ S \ fixed.toFinset, lo ≤ r)
    (cert : Certified fixed lo e19) : False := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2n : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hprod := prod_eq_two_mul hn
  have hf2 : n.factorization 2 = padicValNat 2 n := fact2_eq n
  -- Prove 3 ∤ a
  have ha3 : padicValNat 2 n % 3 ≠ 0 := by
    intro h0
    have hmod : n.factorization 2 % (2 * 3) = 3 := by omega
    have h9 : 9 ∣ 1 + 2 ^ n.factorization 2 := by
      simpa using one_add_pow_dvd_of_odd_mul (z := 2) hmod
    have h9n : 9 ∣ 2 * n := h9.trans (hprod ▸ Finset.dvd_prod_of_mem _ h2pf)
    have h9n' : 3 ^ 2 ∣ n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9n
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h9n'
    omega
  -- Prove 3 ∣ 1 + 2^a and no other factor is divisible by 3
  have h3_2a : 3 ∣ 1 + 2 ^ n.factorization 2 := by
    rw [hf2, add_comm]
    exact three_dvd_two_pow_add_one haodd
  have hnot3 : ∀ p ∈ n.primeFactors, p ≠ 2 → ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro p hpf hp2 h3p
    have hp_e2 : p ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hp2, hpf⟩
    have hprod2 : (1 + 2 ^ n.factorization 2) * (1 + p ^ n.factorization p) ∣ 2 * n := by
      rw [← hprod, ← Finset.mul_prod_erase _ _ h2pf,
          ← Finset.mul_prod_erase (n.primeFactors.erase 2) _ hp_e2, ← mul_assoc]
      exact dvd_mul_right _ _
    have h9 : 9 ∣ 2 * n := (mul_dvd_mul h3_2a h3p).trans hprod2
    have h9n : 3 ^ 2 ∣ n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h9n
    omega
  have hsimp : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2 := by
    intro q hq hq2 he hm
    apply hnot3 q hq hq2
    rw [he, pow_one, Nat.dvd_iff_mod_eq_zero]
    omega
  have ha23 : 23 ≤ padicValNat 2 n :=
    Erdos1052H2R3.a_ge_23_of_not_five hn hS (by omega) h3 haodd ha3 hsimp hn5
  have hnot5 : ∀ p ∈ n.primeFactors, ¬ 5 ∣ 1 + p ^ n.factorization p := by
    intro p hpf h5p
    have h5_2n : 5 ∣ 2 * n := h5p.trans (hprod ▸ Finset.dvd_prod_of_mem _ hpf)
    exact hn5 ((by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left h5_2n)
  have hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r := by
    intro r hr
    obtain ⟨rp, r2, rsq⟩ := (hS r).mp hr
    have r3 : r ≠ 3 := by
      rintro rfl
      have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp rsq
      omega
    have r5 : r ≠ 5 := by
      rintro rfl
      exact hn5 ((dvd_pow_self 5 (by decide : 2 ≠ 0)).trans rsq)
    refine ⟨rp, ?_⟩
    by_contra hlt
    interval_cases r <;> first | omega | norm_num at rp
  have hS_pf : ∀ r ∈ S, r ∈ n.primeFactors ∧ 2 ≤ n.factorization r := fun r hr => by
    obtain ⟨rp, _, rsq⟩ := (hS r).mp hr
    exact ⟨Nat.mem_primeFactors.mpr ⟨rp, (dvd_pow_self r (by decide : 2 ≠ 0)).trans rsq, hn0⟩,
      (rp.pow_dvd_iff_le_factorization hn0).mp rsq⟩
  have hS_even : ∀ r ∈ S, (r % 3 = 2 ∨ r % 5 = 4) → n.factorization r % 2 = 0 := by
    intro r hr hmod
    have ⟨rpf, _⟩ := hS_pf r hr
    have hr7 := (hS7 r hr).2
    by_contra hodd
    have h1 : n.factorization r % (2 * 1) = 1 := by omega
    have hd := one_add_pow_dvd_of_odd_mul (z := r) h1
    rcases hmod with hm3 | hm5
    · exact hnot3 r rpf (by omega) ((by rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega : 3 ∣ 1 + r ^ 1).trans hd)
    · exact hnot5 r rpf ((by rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega : 5 ∣ 1 + r ^ 1).trans hd)
  have hS_eMin : ∀ r ∈ S, eMin false false false r ≤ n.factorization r := by
    intro r hr
    have ⟨rpf, h2le⟩ := hS_pf r hr
    have hnot5_2 : (r % 5 = 2 ∨ r % 5 = 3) → n.factorization r % 4 ≠ 2 := by
      intro h5m hmod
      have hd := one_add_pow_dvd_of_odd_mul (z := r) (e0 := 2) (by omega : n.factorization r % (2 * 2) = 2)
      have h5d : 5 ∣ 1 + r ^ 2 := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
        rcases h5m with h | h <;> rw [h] <;> decide
      exact hnot5 r rpf (h5d.trans hd)
    dsimp only [eMin]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h1 h2
    · have hev := hS_even r hr (Or.inl h1.1)
      have hn4 := hnot5_2 h1.2
      omega
    · have hn4 := hnot5_2 h2.2
      omega
    · exact h2le
  -- Setup P and kernel_balance facts
  let N : Finset ℕ := insert 3 S
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ N)
  have simp_exp : ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ N → n.factorization q = 1 := by
    intro q hq hq2 hout
    have hpos := fact_pos hq
    by_contra he
    have hp := Nat.prime_of_mem_primeFactors hq
    exact hout (Finset.mem_insert_of_mem ((hS q).mpr ⟨hp, hq2, (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩))
  have hP_prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => by
    obtain ⟨he, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2, hm⟩ := Finset.mem_erase.mp he
    exact ⟨Nat.prime_of_mem_primeFactors hm, h2⟩
  have hbase : ∀ c : ℕ, c.Prime →
      c ∣ (∏ v ∈ (n.primeFactors.erase 2).filter (fun v => v ∈ N), v ^ n.factorization v) → c ∈ N := by
    intro c hc hd
    obtain ⟨v, hv, hcv⟩ := (hc.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hv', hvn⟩ := Finset.mem_filter.mp hv
    have vp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hv')
    exact ((Nat.prime_dvd_prime_iff_eq hc vp).mp (hc.dvd_of_dvd_pow hcv)).symm ▸ hvn
  have E := kernel_balance hn h2n simp_exp
  have hf := facts hP_prime hbase E
  have h13P : 13 ∈ P := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide, h13, hn0⟩⟩, by simp [N,h13S]⟩
  have h7N : 7 ∉ N := by simp [N,h7S]
  have hban7_P : ∀ p ∈ P, p = 13 ∨ p % 7 ≠ 6 := by
    intro p hp
    by_cases h13 : p = 13
    · exact Or.inl h13
    · right
      intro hm
      have h7d : 7 ∣ p + 1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
      have heq := hf.2.2.1 7 (by decide) (by decide) h7N p hp 13 h13P h7d (by decide)
      exact h13 heq
  -- Helper: if q ∈ S, e_q % 4 = 2, r.Prime, r ≠ 2, r ∣ 1 + q^2 → r ∣ n
  have hsrc_mod4 : ∀ {q r : ℕ}, q ∈ S → n.factorization q % 4 = 2 →
      r.Prime → r ≠ 2 → r ∣ 1 + q ^ 2 → r ∈ n.primeFactors := by
    intro q r hqS hmod hr hr2 hrd
    have ⟨hqpf, _⟩ := hS_pf q hqS
    have hrn := Erdos1052H2R3.factor_dvd_n (d := 2) hn (hS7 q hqS).1
      (Nat.dvd_of_mem_primeFactors hqpf) hr hr2 hmod hrd
    exact Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩

  have expBound (e11 : Bool) (he11 : e11 = true → n.factorization 11 ≠ 2) :
      ∀ r ∈ S, eMin false e11 e19 r ≤ n.factorization r := by
    intro r hr
    by_cases k11 : e11 = true ∧ r = 11
    · obtain ⟨rfl,rfl⟩ := k11
      have := hS_even 11 hr (Or.inl (by decide))
      have := (hS_pf 11 hr).2
      have := he11 rfl
      change 4 ≤ n.factorization 11
      omega
    by_cases k19 : e19 = true ∧ r = 19
    · obtain ⟨rfl,rfl⟩ := k19
      have hev := hS_even 19 hr (Or.inr (by decide))
      have hle := (hS_pf 19 hr).2
      have hn2 : n.factorization 19 ≠ 2 := by
        intro he
        have hd := hsrc_mod4 hr (by omega) (by norm_num : Nat.Prime 181) (by decide) (by decide)
        have hm : 181 ∈ P := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,hd⟩,by simp [N,hn181 rfl]⟩
        rcases hban7_P 181 hm with h | h <;> norm_num at h
      simp only [eMin, Bool.false_and, show (19 == 11) = false by decide, Bool.and_false, Bool.false_eq_true, if_false, beq_self_eq_true, Bool.and_self, if_true]
      omega
    simpa [eMin,k11,k19] using hS_eMin r hr
  let rest := S \ fixed.toFinset
  have hu : fixed.toFinset ∪ rest = S := Finset.union_sdiff_of_subset hsub
  have hdis : Disjoint fixed.toFinset rest := Finset.disjoint_sdiff
  obtain ⟨⟨em0,hc0⟩,⟨em1,hc1⟩,⟨em2,hc2⟩⟩ := cert
  by_cases h43P : 43 ∈ P
  · by_cases he11 : n.factorization 11 = 2
    · have leaf : 61 ∈ P → ∀ p ∈ P, ¬ 61 ∣ p + 1 := by
        intro h61
        have h61nN := (Finset.mem_filter.mp h61).2
        have h11_in : 11 ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N) :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, (hS_pf 11 h11S).1⟩,
            Finset.mem_insert_of_mem h11S⟩
        have h61K' : 61 ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z) :=
          (by rw [he11]; decide : 61 ∣ 1 + 11 ^ n.factorization 11).trans (Finset.dvd_prod_of_mem _ h11_in)
        exact  hf.2.2.2.2.2.2.2 61 (by decide) (by decide) h61nN h61K'
      have hno121 : ∀ p ∈ P, p ∉ ([241, 967] : List ℕ) := by
        intro p hpP hm
        have h121 : 121 ∣ p + 1 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> decide
        have hne43 : p ≠ 43 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> decide
        have h43pf := Finset.mem_of_mem_erase (Finset.mem_filter.mp h43P).1
        have hppf := Finset.mem_of_mem_erase (Finset.mem_filter.mp hpP).1
        have he43 : n.factorization 43 = 1 :=
          simp_exp 43 h43pf (by decide) (Finset.mem_filter.mp h43P).2
        have hep : n.factorization p = 1 :=
          simp_exp p hppf (hP_prime p hpP).2 (Finset.mem_filter.mp hpP).2
        have hpair : (1 + 43 ^ n.factorization 43) * (1 + p ^ n.factorization p) ∣ 2 * n := by
          rw [← hprod, ← Finset.mul_prod_erase _ _ h43pf,
              ← Finset.mul_prod_erase (n.primeFactors.erase 43) _ (Finset.mem_erase.mpr ⟨hne43, hppf⟩),
              ← mul_assoc]
          exact dvd_mul_right _ _
        have h11_3 : 11 ^ 3 ∣ 2 * n := by
          have hd1 : 11 ∣ 1 + 43 ^ n.factorization 43 := by rw [he43]; decide
          have hd2 : 121 ∣ 1 + p ^ n.factorization p := by rw [hep, pow_one, add_comm]; exact h121
          exact (mul_dvd_mul hd1 hd2).trans hpair
        have h11_3n : 11 ^ 3 ∣ n := (by decide : Nat.Coprime (11 ^ 3) 2).dvd_of_dvd_mul_left h11_3
        have := ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hn0).mp h11_3n
        omega

      exact refute_with_cert (fun _ => by decide) (by simp) terminal.default ok_terminal hn h3 hn5 ha23 hsimp hS hS7
        hcard (expBound false (fun h => Bool.noConfusion h)) (by simp) (fun _ => hban7_P) (fun h => Bool.noConfusion h)
        (fun _ => leaf) (fun p hp _ => hno121 p hp) fixed rest lo em2 hnd hdis hu hlo hc2
    · exact refute_with_cert (fun _ => by decide) (by simp) free.default ok_free hn h3 hn5 ha23 hsimp hS hS7
        hcard (expBound true (fun _ => he11)) (by simp) (fun _ => hban7_P) (fun h => Bool.noConfusion h)
        (fun h => Bool.noConfusion h) (by simp) fixed rest lo em1 hnd hdis hu hlo hc1
  · exact refute_with_cert (fun _ => by decide) (by simp) free.default ok_free hn h3 hn5 ha23 hsimp hS hS7
      hcard (expBound false (fun h => Bool.noConfusion h)) (by simp) (fun _ => hban7_P) (fun h => Bool.noConfusion h)
      (fun h => Bool.noConfusion h) (fun p hp _ hm => h43P ((show p = 43 from List.mem_singleton.mp hm) ▸ hp))
      fixed rest lo em0 hnd hdis hu hlo hc0

private theorem sharpEliminate (n : ℕ) (S : Finset ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1) (hn5 : ¬ 5 ∣ n) (haodd : padicValNat 2 n % 2 = 1)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hcard : S.card = 5)
    (h13 : 13 ∣ n) (h7S : 7 ∉ S) (h13S : 13 ∉ S) (h11S : 11 ∈ S)
    (fixed : List ℕ) (lo : ℕ) (e19 : Bool) (hn181 : e19 = true → 181 ∉ S)
    (hnd : fixed.Nodup) (hsub : fixed.toFinset ⊆ S)
    (hlo : ∀ r ∈ S \ fixed.toFinset, lo ≤ r)
    (ds : List ℕ) (dgood : ∀ d ∈ ds, d.Prime ∧ d ≠ 2 ∧ d ∉ insert 3 S)
    (strong : Bool) (outs : strong = true → 3121 ∉ S ∧ 7321 ∉ S)
    (cert : Sharp ds fixed lo strong e19) : False := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2n : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hprod := prod_eq_two_mul hn
  have hf2 : n.factorization 2 = padicValNat 2 n := fact2_eq n
  -- Prove 3 ∤ a
  have ha3 : padicValNat 2 n % 3 ≠ 0 := by
    intro h0
    have hmod : n.factorization 2 % (2 * 3) = 3 := by omega
    have h9 : 9 ∣ 1 + 2 ^ n.factorization 2 := by
      simpa using one_add_pow_dvd_of_odd_mul (z := 2) hmod
    have h9n : 9 ∣ 2 * n := h9.trans (hprod ▸ Finset.dvd_prod_of_mem _ h2pf)
    have h9n' : 3 ^ 2 ∣ n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9n
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h9n'
    omega
  -- Prove 3 ∣ 1 + 2^a and no other factor is divisible by 3
  have h3_2a : 3 ∣ 1 + 2 ^ n.factorization 2 := by
    rw [hf2, add_comm]
    exact three_dvd_two_pow_add_one haodd
  have hnot3 : ∀ p ∈ n.primeFactors, p ≠ 2 → ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro p hpf hp2 h3p
    have hp_e2 : p ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hp2, hpf⟩
    have hprod2 : (1 + 2 ^ n.factorization 2) * (1 + p ^ n.factorization p) ∣ 2 * n := by
      rw [← hprod, ← Finset.mul_prod_erase _ _ h2pf,
          ← Finset.mul_prod_erase (n.primeFactors.erase 2) _ hp_e2, ← mul_assoc]
      exact dvd_mul_right _ _
    have h9 : 9 ∣ 2 * n := (mul_dvd_mul h3_2a h3p).trans hprod2
    have h9n : 3 ^ 2 ∣ n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h9n
    omega
  have hsimp : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 → q % 3 ≠ 2 := by
    intro q hq hq2 he hm
    apply hnot3 q hq hq2
    rw [he, pow_one, Nat.dvd_iff_mod_eq_zero]
    omega
  have ha23 : 23 ≤ padicValNat 2 n :=
    Erdos1052H2R3.a_ge_23_of_not_five hn hS (by omega) h3 haodd ha3 hsimp hn5
  have hnot5 : ∀ p ∈ n.primeFactors, ¬ 5 ∣ 1 + p ^ n.factorization p := by
    intro p hpf h5p
    have h5_2n : 5 ∣ 2 * n := h5p.trans (hprod ▸ Finset.dvd_prod_of_mem _ hpf)
    exact hn5 ((by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left h5_2n)
  have hS7 : ∀ r ∈ S, r.Prime ∧ 7 ≤ r := by
    intro r hr
    obtain ⟨rp, r2, rsq⟩ := (hS r).mp hr
    have r3 : r ≠ 3 := by
      rintro rfl
      have := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp rsq
      omega
    have r5 : r ≠ 5 := by
      rintro rfl
      exact hn5 ((dvd_pow_self 5 (by decide : 2 ≠ 0)).trans rsq)
    refine ⟨rp, ?_⟩
    by_contra hlt
    interval_cases r <;> first | omega | norm_num at rp
  have hS_pf : ∀ r ∈ S, r ∈ n.primeFactors ∧ 2 ≤ n.factorization r := fun r hr => by
    obtain ⟨rp, _, rsq⟩ := (hS r).mp hr
    exact ⟨Nat.mem_primeFactors.mpr ⟨rp, (dvd_pow_self r (by decide : 2 ≠ 0)).trans rsq, hn0⟩,
      (rp.pow_dvd_iff_le_factorization hn0).mp rsq⟩
  have hS_even : ∀ r ∈ S, (r % 3 = 2 ∨ r % 5 = 4) → n.factorization r % 2 = 0 := by
    intro r hr hmod
    have ⟨rpf, _⟩ := hS_pf r hr
    have hr7 := (hS7 r hr).2
    by_contra hodd
    have h1 : n.factorization r % (2 * 1) = 1 := by omega
    have hd := one_add_pow_dvd_of_odd_mul (z := r) h1
    rcases hmod with hm3 | hm5
    · exact hnot3 r rpf (by omega) ((by rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega : 3 ∣ 1 + r ^ 1).trans hd)
    · exact hnot5 r rpf ((by rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega : 5 ∣ 1 + r ^ 1).trans hd)
  have hS_eMin : ∀ r ∈ S, eMin false false false r ≤ n.factorization r := by
    intro r hr
    have ⟨rpf, h2le⟩ := hS_pf r hr
    have hnot5_2 : (r % 5 = 2 ∨ r % 5 = 3) → n.factorization r % 4 ≠ 2 := by
      intro h5m hmod
      have hd := one_add_pow_dvd_of_odd_mul (z := r) (e0 := 2) (by omega : n.factorization r % (2 * 2) = 2)
      have h5d : 5 ∣ 1 + r ^ 2 := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
        rcases h5m with h | h <;> rw [h] <;> decide
      exact hnot5 r rpf (h5d.trans hd)
    dsimp only [eMin]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h1 h2
    · have hev := hS_even r hr (Or.inl h1.1)
      have hn4 := hnot5_2 h1.2
      omega
    · have hn4 := hnot5_2 h2.2
      omega
    · exact h2le
  -- Setup P and kernel_balance facts
  let N : Finset ℕ := insert 3 S
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ N)
  have simp_exp : ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ N → n.factorization q = 1 := by
    intro q hq hq2 hout
    have hpos := fact_pos hq
    by_contra he
    have hp := Nat.prime_of_mem_primeFactors hq
    exact hout (Finset.mem_insert_of_mem ((hS q).mpr ⟨hp, hq2, (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩))
  have hP_prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => by
    obtain ⟨he, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2, hm⟩ := Finset.mem_erase.mp he
    exact ⟨Nat.prime_of_mem_primeFactors hm, h2⟩
  have hbase : ∀ c : ℕ, c.Prime →
      c ∣ (∏ v ∈ (n.primeFactors.erase 2).filter (fun v => v ∈ N), v ^ n.factorization v) → c ∈ N := by
    intro c hc hd
    obtain ⟨v, hv, hcv⟩ := (hc.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hv', hvn⟩ := Finset.mem_filter.mp hv
    have vp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hv')
    exact ((Nat.prime_dvd_prime_iff_eq hc vp).mp (hc.dvd_of_dvd_pow hcv)).symm ▸ hvn
  have E := kernel_balance hn h2n simp_exp
  have hf := facts hP_prime hbase E
  have h13P : 13 ∈ P := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide, h13, hn0⟩⟩, by simp [N,h13S]⟩
  have h7N : 7 ∉ N := by simp [N,h7S]
  have hban7_P : ∀ p ∈ P, p = 13 ∨ p % 7 ≠ 6 := by
    intro p hp
    by_cases h13 : p = 13
    · exact Or.inl h13
    · right
      intro hm
      have h7d : 7 ∣ p + 1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
      have heq := hf.2.2.1 7 (by decide) (by decide) h7N p hp 13 h13P h7d (by decide)
      exact h13 heq
  -- Helper: if q ∈ S, e_q % 4 = 2, r.Prime, r ≠ 2, r ∣ 1 + q^2 → r ∣ n
  have hsrc_mod4 : ∀ {q r : ℕ}, q ∈ S → n.factorization q % 4 = 2 →
      r.Prime → r ≠ 2 → r ∣ 1 + q ^ 2 → r ∈ n.primeFactors := by
    intro q r hqS hmod hr hr2 hrd
    have ⟨hqpf, _⟩ := hS_pf q hqS
    have hrn := Erdos1052H2R3.factor_dvd_n (d := 2) hn (hS7 q hqS).1
      (Nat.dvd_of_mem_primeFactors hqpf) hr hr2 hmod hrd
    exact Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩

  have expBound (e11 : Bool) (he11 : e11 = true → n.factorization 11 ≠ 2) :
      ∀ r ∈ S, eMin false e11 e19 r ≤ n.factorization r := by
    intro r hr
    by_cases k11 : e11 = true ∧ r = 11
    · obtain ⟨rfl,rfl⟩ := k11
      have := hS_even 11 hr (Or.inl (by decide))
      have := (hS_pf 11 hr).2
      have := he11 rfl
      change 4 ≤ n.factorization 11
      omega
    by_cases k19 : e19 = true ∧ r = 19
    · obtain ⟨rfl,rfl⟩ := k19
      have hev := hS_even 19 hr (Or.inr (by decide))
      have hle := (hS_pf 19 hr).2
      have hn2 : n.factorization 19 ≠ 2 := by
        intro he
        have hd := hsrc_mod4 hr (by omega) (by norm_num : Nat.Prime 181) (by decide) (by decide)
        have hm : 181 ∈ P := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,hd⟩,by simp [N,hn181 rfl]⟩
        rcases hban7_P 181 hm with h | h <;> norm_num at h
      simp only [eMin, Bool.false_and, show (19 == 11) = false by decide, Bool.and_false, Bool.false_eq_true, if_false, beq_self_eq_true, Bool.and_self, if_true]
      omega
    simpa [eMin,k11,k19] using hS_eMin r hr
  let rest := S \ fixed.toFinset
  have hu : fixed.toFinset ∪ rest = S := Finset.union_sdiff_of_subset hsub
  have hdis : Disjoint fixed.toFinset rest := Finset.disjoint_sdiff

  have block_exp {p q : ℕ} (hp : p ∈ S) (qp : q.Prime) (q7 : q % 7 = 6) (q13 : q ≠ 13)
      (q2 : q ≠ 2) (q3 : q ≠ 3) (out : q ∉ S) (e : ℕ) (num : q ∣ 1 + p^e) :
      n.factorization p ≠ e := by
    intro he
    have src := (show q ∣ 1 + p ^ n.factorization p by simpa [he] using num).trans
      (Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) (hS_pf p hp).1)
    rw [hprod] at src
    have qn := (qp.dvd_mul.mp src).resolve_left (fun hd => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp hd))
    have qP : q ∈ P := mem_filter.mpr ⟨mem_erase.mpr ⟨q2,Nat.mem_primeFactors.mpr ⟨qp,qn,hn0⟩⟩,
      by simp [N,q3,out]⟩
    exact ((hban7_P q qP).resolve_left q13) q7
  have highExp (hi : Bool) (hhi : hi = true → n.factorization 11 ≠ 2) :
      ∀ r ∈ S, eMin strong hi e19 r ≤ n.factorization r := by
    cases strong with
    | false => exact expBound hi hhi
    | true =>
      intro r hr
      by_cases hr79 : r = 79
      · subst r
        have he := hS_even 79 hr (Or.inr (by decide))
        have h2 := (hS_pf 79 hr).2
        have hbad := block_exp hr (by norm_num : Nat.Prime 3121) (by decide) (by decide)
          (by decide) (by decide) (outs rfl).1 2 (by decide)
        change 4 ≤ n.factorization 79
        omega
      by_cases hr11 : hi = true ∧ r = 11
      · obtain ⟨rfl,rfl⟩ := hr11
        have he := hS_even 11 hr (Or.inl (by decide))
        have h2 := (hS_pf 11 hr).2
        have hne := hhi rfl
        have hbad := block_exp hr (by norm_num : Nat.Prime 7321) (by decide) (by decide)
          (by decide) (by decide) (outs rfl).2 4 (by decide)
        change 6 ≤ n.factorization 11
        omega
      simpa [eMin,hr79,hr11] using expBound hi hhi r hr
  have route (ban fl : List ℕ) (z term hi : Bool) (rt : Routed ds ban fl fixed z term strong hi e19 lo)
      (hb : ∀ p ∈ P, p ∉ ban)
      (hz : z = true → ∀ p ∈ P, p = 103 ∨ p % 13 ≠ 12)
      (ht : term = true → 61 ∈ P → ∀ p ∈ P, ¬ 61 ∣ p + 1)
      (hh : hi = true → n.factorization 11 ≠ 2) (hr : ∀ p ∈ P, p ∉ fl) : False := by
    obtain ⟨T,tab,em,ch⟩ := rt
    exact refute_with_cert (fun _ => le_max_left ..) dgood T.default tab hn h3 hn5 ha23 hsimp hS hS7
      hcard (highExp hi hh) hb (fun _ => hban7_P) hz ht (fun p hp _ => hr p hp)
      fixed rest lo em hnd hdis hu hlo ch
  obtain ⟨r0,r1,r2,r3,fl,hfl,r4⟩ := cert
  by_cases hz : 103 ∈ P
  · have hban13 : ∀ p ∈ P, p = 103 ∨ p % 13 ≠ 12 := by
      intro p hp
      by_cases eq : p = 103
      · exact Or.inl eq
      · refine Or.inr (fun hm => eq ?_)
        exact hf.2.2.1 13 (by decide) (by decide) (by simp [N,h13S]) p hp 103 hz
          (by rw [Nat.dvd_iff_mod_eq_zero]; omega) (by decide)
    by_cases h43P : 43 ∈ P
    · by_cases he11 : n.factorization 11 = 2
      · have leaf : 61 ∈ P → ∀ p ∈ P, ¬ 61 ∣ p + 1 := by
          intro h61
          have h61nN := (Finset.mem_filter.mp h61).2
          have h11_in : 11 ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N) :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, (hS_pf 11 h11S).1⟩,
              Finset.mem_insert_of_mem h11S⟩
          have h61K' : 61 ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z) :=
            (by rw [he11]; decide : 61 ∣ 1 + 11 ^ n.factorization 11).trans (Finset.dvd_prod_of_mem _ h11_in)
          exact  hf.2.2.2.2.2.2.2 61 (by decide) (by decide) h61nN h61K'
        have hno121 : ∀ p ∈ P, p ∉ ([241, 967] : List ℕ) := by
          intro p hpP hm
          have h121 : 121 ∣ p + 1 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl <;> decide
          have hne43 : p ≠ 43 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl <;> decide
          have h43pf := Finset.mem_of_mem_erase (Finset.mem_filter.mp h43P).1
          have hppf := Finset.mem_of_mem_erase (Finset.mem_filter.mp hpP).1
          have he43 : n.factorization 43 = 1 :=
            simp_exp 43 h43pf (by decide) (Finset.mem_filter.mp h43P).2
          have hep : n.factorization p = 1 :=
            simp_exp p hppf (hP_prime p hpP).2 (Finset.mem_filter.mp hpP).2
          have hpair : (1 + 43 ^ n.factorization 43) * (1 + p ^ n.factorization p) ∣ 2 * n := by
            rw [← hprod, ← Finset.mul_prod_erase _ _ h43pf,
                ← Finset.mul_prod_erase (n.primeFactors.erase 43) _ (Finset.mem_erase.mpr ⟨hne43, hppf⟩),
                ← mul_assoc]
            exact dvd_mul_right _ _
          have h11_3 : 11 ^ 3 ∣ 2 * n := by
            have hd1 : 11 ∣ 1 + 43 ^ n.factorization 43 := by rw [he43]; decide
            have hd2 : 121 ∣ 1 + p ^ n.factorization p := by rw [hep, pow_one, add_comm]; exact h121
            exact (mul_dvd_mul hd1 hd2).trans hpair
          have h11_3n : 11 ^ 3 ∣ n := (by decide : Nat.Coprime (11 ^ 3) 2).dvd_of_dvd_mul_left h11_3
          have := ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hn0).mp h11_3n
          omega


        by_cases h373 : 373 ∈ P
        · apply route _ _ _ _ _ r4 (by simp) (fun _ => hban13) (fun _ => leaf)
            (fun h => Bool.noConfusion h)
          intro p hp hmem
          obtain ⟨p43,p373,p11⟩ := hfl p hmem
          have exp1 {q} (hq : q ∈ P) : n.factorization q = 1 := simp_exp q
            (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1) (hP_prime q hq).2 (Finset.mem_filter.mp hq).2
          have hn43 := Finset.mem_of_mem_erase (Finset.mem_filter.mp h43P).1
          have hn373 := Finset.mem_of_mem_erase (Finset.mem_filter.mp h373).1
          have hnp := Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
          have hdiv : 11 ^ 3 ∣ 2 * n := by
            rw [← hprod, ← Finset.mul_prod_erase _ _ hn43,
              ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨(by decide : 373 ≠ 43), hn373⟩),
              ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨p373,Finset.mem_erase.mpr ⟨p43,hnp⟩⟩),
              exp1 h43P,exp1 h373,exp1 hp,pow_one,pow_one,pow_one]
            rw [← mul_assoc, ← mul_assoc]
            apply Dvd.dvd.mul_right
            exact mul_dvd_mul (mul_dvd_mul (by decide : 11 ∣ 1+43) (by decide : 11 ∣ 1+373)) (by simpa [add_comm] using p11)
          have hpow : 11^3 ∣ n := (by decide : Nat.Coprime (11^3) 2).dvd_of_dvd_mul_left hdiv
          have := ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hn0).mp hpow
          omega
        · apply route _ _ _ _ _ r3 (by simp) (fun _ => hban13) (fun _ => leaf)
            (fun h => Bool.noConfusion h)
          intro p hp hmem
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact hno121 _ hp (by decide)
          · exact hno121 _ hp (by decide)
          · exact h373 hp
      · exact route _ _ _ _ _ r2 (by simp) (fun _ => hban13) (fun h => Bool.noConfusion h)
          (fun _ => he11) (by simp)
    · exact route _ _ _ _ _ r1 (by simp) (fun _ => hban13) (fun h => Bool.noConfusion h)
        (fun h => Bool.noConfusion h) (fun p hp hm => h43P ((show p = 43 from List.mem_singleton.mp hm) ▸ hp))
  · exact route _ _ _ _ _ r0
      (fun p hp hm => hz ((show p = 103 from List.mem_singleton.mp hm) ▸ hp))
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) (by simp)


private abbrev Away (fixed : List ℕ) (lo p : ℕ) :=
  p ∉ fixed ∧ (p < lo ∨ fixed.length = 5)

private def Checked (fixed : List ℕ) (lo : ℕ) : Prop :=
  fixed.Nodup ∧ ∃ e19 : Bool, (e19 = true → Away fixed lo 181) ∧
    (Certified fixed lo e19 ∨ ∃ (ds : List ℕ) (strong : Bool),
      (∀ d ∈ ds, d.Prime ∧ d ≠ 2 ∧ d ≠ 3 ∧ Away fixed lo d) ∧
      (strong = true → Away fixed lo 3121 ∧ Away fixed lo 7321) ∧ Sharp ds fixed lo strong e19)

private theorem excludeChecked (n : ℕ) (S : Finset ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1) (hn5 : ¬ 5 ∣ n) (ha : padicValNat 2 n % 2 = 1)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hc : S.card = 5)
    (h13 : 13 ∣ n) (h7 : 7 ∉ S) (h13S : 13 ∉ S) (h11 : 11 ∈ S)
    (fixed : List ℕ) (lo : ℕ) (cc : Checked fixed lo) (sub : fixed.toFinset ⊆ S)
    (hlo : ∀ r ∈ S \ fixed.toFinset, lo ≤ r) : False := by
  obtain ⟨nd,e,ne,rt⟩ := cc
  have out (p : ℕ) (h : Away fixed lo p) : p ∉ S := by
    intro hp
    have hf : p ∉ fixed.toFinset := fun m => h.1 (List.mem_toFinset.mp m)
    rcases h.2 with hlt | hlen
    · exact hlt.not_ge (hlo p (Finset.mem_sdiff.mpr ⟨hp,hf⟩))
    · have eq := Finset.eq_of_subset_of_card_le sub (show S.card ≤ fixed.toFinset.card by
        rw [hc,List.toFinset_card_of_nodup nd,hlen])
      exact hf (eq ▸ hp)
  rcases rt with c | ⟨ds,strong,hd,hs,c⟩
  · exact eliminate n S hn h3 hn5 ha hS hc h13 h7 h13S h11 fixed lo e (fun h => out _ (ne h))
      nd sub hlo c
  · apply sharpEliminate n S hn h3 hn5 ha hS hc h13 h7 h13S h11 fixed lo e (fun h => out _ (ne h))
      nd sub hlo ds _ strong _ c
    · intro d h
      obtain ⟨dp,d2,d3,da⟩ := hd d h
      exact ⟨dp,d2,by simp [d3,out d da]⟩
    · intro h
      exact ⟨out _ (hs h).1,out _ (hs h).2⟩


private theorem extractFifth (S : Finset ℕ) (hc : S.card = 5)
    (x : ℕ) (hx : x ∈ S) (hx' : x ∈ ([41,53,79] : List ℕ))
    (h11 : 11 ∈ S) (h17 : 17 ∈ S) (h19 : 19 ∈ S) :
    ∃ y ∈ S, y ∉ ([11,17,19,x] : List ℕ) ∧ S = [11,17,19,x,y].toFinset := by
  let T := [11,17,19,x].toFinset
  have sub : T ⊆ S := by
    intro q hq
    simp only [T,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have c4 : T.card = 4 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx'
    rcases hx' with rfl | rfl | rfl <;> decide
  have diff : (S \ T).card = 1 := by rw [Finset.card_sdiff_of_subset sub,hc,c4]
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp diff
  have hy' := Finset.mem_sdiff.mp (show y ∈ S \ T by rw [hy]; simp)
  refine ⟨y,hy'.1,by simpa [T] using hy'.2,?_⟩
  have eq := Finset.sdiff_union_of_subset sub
  rw [hy] at eq
  rw [← eq]; ext q; simp [T]; tauto

private def no1030 : Table :=
  (.node 4663 1000224204319 1000000000000
    (.node 1543 1000731542841 1000000000000
    (.node 661 200473583621 200000000000
    (.node 313 1003658338641 1000000000000
    (.node 151 1006939837493 1000000000000
    (.node 43 1023565225431 1000000000000
    (.node 31 105140322327 100000000000
    (.node 13 539596507077 500000000000
    (.node 7 308340861187 250000000000
    .tip .tip) .tip) (.node 37 520610761501 500000000000
    .tip .tip)) (.node 73 1013820956607 1000000000000
    (.node 67 101542051119 100000000000
    (.node 61 509273436271 500000000000
    .tip .tip) .tip) (.node 127 1007946710793 1000000000000
    .tip .tip))) (.node 241 1004314560911 1000000000000
    (.node 193 1005916680369 1000000000000
    (.node 163 503471132043 500000000000
    (.node 157 1010051066913 1000000000000
    .tip .tip) .tip) (.node 211 503591562103 500000000000
    .tip .tip)) (.node 277 200745860947 200000000000
    (.node 271 502894120367 500000000000
    .tip .tip) (.node 283 1003634319219 1000000000000
    .tip .tip)))) (.node 487 501059348589 500000000000
    (.node 397 1002601399103 1000000000000
    (.node 367 125516632559 125000000000
    (.node 337 31391421817 31250000000
    (.node 331 1005396219973 1000000000000
    .tip .tip) .tip) (.node 373 62673087439 62500000000
    .tip .tip)) (.node 457 1002287874267 1000000000000
    (.node 421 250608065103 250000000000
    .tip .tip) (.node 463 31318551517 31250000000
    .tip .tip))) (.node 577 250653873779 250000000000
    (.node 547 1002786442089 1000000000000
    (.node 541 125261311231 125000000000
    (.node 523 1001999130813 1000000000000
    .tip .tip) .tip) (.node 571 1002107798857 1000000000000
    .tip .tip)) (.node 613 1001838102701 1000000000000
    (.node 607 25062917643 25000000000
    .tip .tip) (.node 631 62601716683 62500000000
    .tip .tip))))) (.node 1117 1000914735019 1000000000000
    (.node 883 200236808237 200000000000
    (.node 757 125170564667 125000000000
    (.node 733 40056177521 40000000000
    (.node 691 1002310485657 1000000000000
    (.node 673 500776764607 500000000000
    .tip .tip) .tip) (.node 751 1001501126563 1000000000000
    .tip .tip)) (.node 823 125154505269 125000000000
    (.node 787 1001312500523 1000000000000
    .tip .tip) (.node 877 1001718320639 1000000000000
    .tip .tip))) (.node 1033 500559741007 500000000000
    (.node 991 125142192207 125000000000
    (.node 967 125197407831 125000000000
    (.node 907 1001138597193 1000000000000
    .tip .tip) .tip) (.node 997 100152811039 100000000000
    .tip .tip)) (.node 1087 1000939981201 1000000000000
    (.node 1051 200200320513 200000000000
    .tip .tip) (.node 1093 500478269911 500000000000
    .tip .tip)))) (.node 1303 1000802372231 1000000000000
    (.node 1213 1000867829559 1000000000000
    (.node 1171 1001286917779 1000000000000
    (.node 1153 1000880866231 1000000000000
    (.node 1123 1000930985631 1000000000000
    .tip .tip) .tip) (.node 1201 40035389019 40000000000
    .tip .tip)) (.node 1291 250203848663 250000000000
    (.node 1237 500608851087 500000000000
    .tip .tip) (.node 1297 2503014573 2500000000
    .tip .tip))) (.node 1447 200144504131 200000000000
    (.node 1381 1000862060099 1000000000000
    (.node 1327 200160143187 200000000000
    (.node 1321 1000853767171 1000000000000
    .tip .tip) .tip) (.node 1423 1000792168589 1000000000000
    .tip .tip)) (.node 1471 500357807357 500000000000
    (.node 1453 500362240093 500000000000
    .tip .tip) (.node 1531 500634220383 500000000000
    .tip .tip)))))) (.node 2437 1000435998051 1000000000000
    (.node 2017 1000518333221 1000000000000
    (.node 1783 250142631971 250000000000
    (.node 1663 1000619019827 1000000000000
    (.node 1627 500465637743 500000000000
    (.node 1621 1000742304617 1000000000000
    (.node 1597 1000632085113 1000000000000
    .tip .tip) .tip) (.node 1657 250229814091 250000000000
    .tip .tip)) (.node 1747 50030410361 50000000000
    (.node 1741 1000610303357 1000000000000
    (.node 1723 500298731671 500000000000
    .tip .tip) .tip) (.node 1753 1000577411389 1000000000000
    .tip .tip))) (.node 1933 1000544573327 1000000000000
    (.node 1867 1000838142063 1000000000000
    (.node 1831 1000558029089 1000000000000
    (.node 1801 1000661003181 1000000000000
    .tip .tip) .tip) (.node 1873 200120743269 200000000000
    .tip .tip)) (.node 1993 1000524575209 1000000000000
    (.node 1951 125072583907 125000000000
    .tip .tip) (.node 2011 200151479183 200000000000
    .tip .tip)))) (.node 2251 200094405109 200000000000
    (.node 2143 1000487856613 1000000000000
    (.node 2131 200178982733 200000000000
    (.node 2083 500252678391 500000000000
    (.node 2053 1000494706639 1000000000000
    .tip .tip) .tip) (.node 2137 1000731723641 1000000000000
    .tip .tip)) (.node 2203 1000524889703 1000000000000
    (.node 2161 125061460593 125000000000
    .tip .tip) (.node 2221 500365929179 500000000000
    .tip .tip))) (.node 2347 1000433063717 1000000000000
    (.node 2311 500407514501 500000000000
    (.node 2293 100045907359 100000000000
    (.node 2287 200089352763 200000000000
    .tip .tip) .tip) (.node 2341 200086515481 200000000000
    .tip .tip)) (.node 2377 1000425481057 1000000000000
    (.node 2371 1000440942467 1000000000000
    .tip .tip) (.node 2383 15631855031 15625000000
    .tip .tip))))) (.node 3571 12503684707 12500000000
    (.node 2887 125046004633 125000000000
    (.node 2593 200086896837 200000000000
    (.node 2503 200092394901 200000000000
    (.node 2473 1000408964127 1000000000000
    (.node 2467 1000610716797 1000000000000
    .tip .tip) .tip) (.node 2551 1000597036207 1000000000000
    .tip .tip)) (.node 2683 1000389665397 1000000000000
    (.node 2647 1000382758947 1000000000000
    .tip .tip) (.node 2767 500182755293 500000000000
    .tip .tip))) (.node 3343 100031488129 100000000000
    (.node 3253 200063290567 200000000000
    (.node 3061 1000614871287 1000000000000
    (.node 3001 1000375796531 1000000000000
    .tip .tip) .tip) (.node 3313 500157782809 500000000000
    .tip .tip)) (.node 3391 1000451633717 1000000000000
    (.node 3361 500156597451 500000000000
    .tip .tip) (.node 3433 1000304534923 1000000000000
    .tip .tip)))) (.node 4273 500131827273 500000000000
    (.node 4021 1000260001583 1000000000000
    (.node 3733 1000302361473 1000000000000
    (.node 3631 1000292624151 1000000000000
    (.node 3607 1000423215563 1000000000000
    .tip .tip) .tip) (.node 3943 1000285820293 1000000000000
    .tip .tip)) (.node 4231 1000428468007 1000000000000
    (.node 4027 1000374046901 1000000000000
    .tip .tip) (.node 4261 1000425450759 1000000000000
    .tip .tip))) (.node 4567 200071172429 200000000000
    (.node 4447 250091366563 250000000000
    (.node 4441 62517592749 62500000000
    (.node 4327 200048322881 200000000000
    .tip .tip) .tip) (.node 4483 1000278846691 1000000000000
    .tip .tip)) (.node 4621 1000382150529 1000000000000
    (.node 4597 1000222263207 1000000000000
    .tip .tip) (.node 4657 500109125727 500000000000
    .tip .tip))))))) (.node 14173 500044098711 500000000000
    (.node 8893 1000140563943 1000000000000
    (.node 6781 1000156689249 1000000000000
    (.node 5503 1000187064741 1000000000000
    (.node 4993 1000210823689 1000000000000
    (.node 4933 1000205282957 1000000000000
    (.node 4903 1000206444553 1000000000000
    (.node 4831 500157616649 500000000000
    .tip .tip) .tip) (.node 4987 500151189699 500000000000
    .tip .tip)) (.node 5281 500100597669 500000000000
    (.node 5167 500145666119 500000000000
    (.node 5101 125025619091 125000000000
    .tip .tip) .tip) (.node 5323 125024550617 125000000000
    .tip .tip))) (.node 6121 1000288086547 1000000000000
    (.node 5881 500088884767 500000000000
    (.node 5791 3907093209 3906250000
    (.node 5737 100017809709 100000000000
    .tip .tip) .tip) (.node 6007 20003386863 20000000000
    .tip .tip)) (.node 6277 500121590233 500000000000
    (.node 6247 40006694171 40000000000
    .tip .tip) (.node 6367 1000158975509 1000000000000
    .tip .tip)))) (.node 8017 500095198703 500000000000
    (.node 7561 1000233214639 1000000000000
    (.node 7207 200027986007 200000000000
    (.node 6991 1000178807711 1000000000000
    (.node 6961 500108199939 500000000000
    .tip .tip) .tip) (.node 7213 1000145936401 1000000000000
    .tip .tip)) (.node 7927 250032081607 250000000000
    (.node 7717 1000132401453 1000000000000
    .tip .tip) (.node 7963 1000156980943 1000000000000
    .tip .tip))) (.node 8467 1000120673409 1000000000000
    (.node 8263 500075640677 500000000000
    (.node 8191 1000186352567 1000000000000
    (.node 8053 500062845937 500000000000
    .tip .tip) .tip) (.node 8461 500096035933 500000000000
    .tip .tip)) (.node 8863 1000118767667 1000000000000
    (.node 8521 500095359653 500000000000
    .tip .tip) (.node 8887 200022994073 200000000000
    .tip .tip))))) (.node 11383 1000089365099 1000000000000
    (.node 9973 1000101837621 1000000000000
    (.node 9343 200021677397 200000000000
    (.node 9241 250041427823 250000000000
    (.node 9157 1000164500741 1000000000000
    (.node 9133 125017108757 125000000000
    .tip .tip) .tip) (.node 9283 1000113394113 1000000000000
    .tip .tip)) (.node 9613 195333887 195312500
    (.node 9511 62506714209 62500000000
    .tip .tip) (.node 9661 62506763401 62500000000
    .tip .tip))) (.node 11047 25003446183 25000000000
    (.node 10567 125012086463 125000000000
    (.node 10333 1000097777413 1000000000000
    (.node 10111 200020679641 200000000000
    .tip .tip) .tip) (.node 10753 250023612631 250000000000
    .tip .tip)) (.node 11131 500045621527 500000000000
    (.node 11071 1000095971999 1000000000000
    .tip .tip) (.node 11287 1000134916081 1000000000000
    .tip .tip)))) (.node 12553 1000083855333 1000000000000
    (.node 12241 1000124694177 1000000000000
    (.node 11971 1000084840559 1000000000000
    (.node 11551 1000091129459 1000000000000
    (.node 11527 500066209139 500000000000
    .tip .tip) .tip) (.node 12007 125010537563 125000000000
    .tip .tip)) (.node 12451 1000100395559 1000000000000
    (.node 12343 20001668013 20000000000
    .tip .tip) (.node 12511 1000084136841 1000000000000
    .tip .tip))) (.node 13567 1000074979191 1000000000000
    (.node 12967 1000125324157 1000000000000
    (.node 12703 100008230011 100000000000
    (.node 12577 1000121362779 1000000000000
    .tip .tip) .tip) (.node 13147 1000116100777 1000000000000
    .tip .tip)) (.node 13903 1000075712837 1000000000000
    (.node 13723 100007378131 100000000000
    .tip .tip) (.node 13921 1000072731909 1000000000000
    .tip .tip)))))) (.node 22093 500023660361 500000000000
    (.node 17041 1000073353579 1000000000000
    (.node 15583 1000065175257 1000000000000
    (.node 14731 500036063557 500000000000
    (.node 14431 250017543121 250000000000
    (.node 14407 1000105697407 1000000000000
    (.node 14347 100007090281 100000000000
    .tip .tip) .tip) (.node 14563 100007178863 100000000000
    .tip .tip)) (.node 15121 20002018873 20000000000
    (.node 14983 1000069776261 1000000000000
    (.node 14851 20001375989 20000000000
    .tip .tip) .tip) (.node 15493 100006794263 100000000000
    .tip .tip))) (.node 16381 500032129753 500000000000
    (.node 16033 500032827139 500000000000
    (.node 15907 250016698689 250000000000
    (.node 15607 1000068078699 1000000000000
    .tip .tip) .tip) (.node 16111 500032668209 500000000000
    .tip .tip)) (.node 16921 200014774759 200000000000
    (.node 16411 1000064142037 1000000000000
    .tip .tip) (.node 16927 1000060045751 1000000000000
    .tip .tip)))) (.node 18523 200011365703 200000000000
    (.node 17623 1000070931041 1000000000000
    (.node 17383 500029609777 500000000000
    (.node 17203 500036331401 500000000000
    (.node 17137 200017813651 200000000000
    .tip .tip) .tip) (.node 17467 250014491623 250000000000
    .tip .tip)) (.node 18313 1000055288631 1000000000000
    (.node 17791 62504391327 62500000000
    .tip .tip) (.node 18481 1000057491673 1000000000000
    .tip .tip))) (.node 20743 1000048811677 1000000000000
    (.node 20101 200012437347 200000000000
    (.node 20023 250015607247 250000000000
    (.node 19843 250013171609 250000000000
    .tip .tip) .tip) (.node 20563 200012157907 200000000000
    .tip .tip)) (.node 21487 1000047551551 1000000000000
    (.node 21247 1000047837071 1000000000000
    .tip .tip) (.node 21961 250014229933 250000000000
    .tip .tip))))) (.node 27847 250009538751 250000000000
    (.node 24223 1000043455967 1000000000000
    (.node 23167 500022931387 500000000000
    (.node 22573 250011578619 250000000000
    (.node 22303 200009122021 200000000000
    (.node 22153 250014106601 250000000000
    .tip .tip) .tip) (.node 23053 40001826459 40000000000
    .tip .tip)) (.node 23977 1000042613341 1000000000000
    (.node 23473 500021927599 500000000000
    .tip .tip) (.node 24007 1000042560089 1000000000000
    .tip .tip))) (.node 25471 1000049075901 1000000000000
    (.node 25153 500020924617 500000000000
    (.node 24547 500021642211 500000000000
    (.node 24481 125005374749 125000000000
    .tip .tip) .tip) (.node 25183 50002089969 50000000000
    .tip .tip)) (.node 26293 1000040034751 1000000000000
    (.node 25933 1000048201599 1000000000000
    .tip .tip) (.node 27763 50001895749 50000000000
    .tip .tip)))) (.node 31231 31251030039 31250000000
    (.node 29863 500017235589 500000000000
    (.node 29023 200007204329 200000000000
    (.node 28813 200007256837 200000000000
    (.node 28627 200007100947 200000000000
    .tip .tip) .tip) (.node 29311 500017338099 500000000000
    .tip .tip)) (.node 30703 1000034284383 1000000000000
    (.node 30241 200006961631 200000000000
    .tip .tip) (.node 30871 500016932657 500000000000
    .tip .tip))) (.node 34183 500014809999 500000000000
    (.node 32911 1000037981511 1000000000000
    (.node 32251 1000031680873 1000000000000
    (.node 31543 1000032198127 1000000000000
    .tip .tip) .tip) (.node 33211 25000792383 25000000000
    .tip .tip)) (.node 34693 1000029184573 1000000000000
    (.node 34273 125003839149 125000000000
    .tip .tip) (.node 34807 1000029088987 1000000000000
    .tip .tip))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem valid_no1030 : checkTable [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [103] true false false (limit no1030) no1030.keys no1030.weight = true :=
  by decide +kernel

private def with1030 : Table :=
  (.node 4987 500151189699 500000000000
    (.node 1543 1000731542841 1000000000000
    (.node 631 62601716683 62500000000
    (.node 277 200745860947 200000000000
    (.node 103 505478390213 500000000000
    (.node 43 1023565225431 1000000000000
    (.node 31 105140322327 100000000000
    (.node 13 1088722686613 1000000000000
    (.node 7 1244254498987 1000000000000
    .tip .tip) .tip) (.node 37 520610761501 500000000000
    .tip .tip)) (.node 67 101542051119 100000000000
    (.node 61 509273436271 500000000000
    .tip .tip) (.node 73 1013820956607 1000000000000
    .tip .tip))) (.node 193 1005916680369 1000000000000
    (.node 157 1010051066913 1000000000000
    (.node 151 1006939837493 1000000000000
    (.node 127 1007946710793 1000000000000
    .tip .tip) .tip) (.node 163 503471132043 500000000000
    .tip .tip)) (.node 241 1004314560911 1000000000000
    (.node 211 503591562103 500000000000
    .tip .tip) (.node 271 502894120367 500000000000
    .tip .tip)))) (.node 463 31318551517 31250000000
    (.node 373 62673087439 62500000000
    (.node 331 1005396219973 1000000000000
    (.node 313 1003658338641 1000000000000
    (.node 283 1003634319219 1000000000000
    .tip .tip) .tip) (.node 367 125516632559 125000000000
    .tip .tip)) (.node 421 250608065103 250000000000
    (.node 397 1002601399103 1000000000000
    .tip .tip) (.node 457 1002287874267 1000000000000
    .tip .tip))) (.node 547 1002786442089 1000000000000
    (.node 523 1001999130813 1000000000000
    (.node 487 501059348589 500000000000
    .tip .tip) (.node 541 125261311231 125000000000
    .tip .tip)) (.node 607 25062917643 25000000000
    (.node 577 250653873779 250000000000
    .tip .tip) (.node 613 1001838102701 1000000000000
    .tip .tip))))) (.node 1123 1000930985631 1000000000000
    (.node 877 1001718320639 1000000000000
    (.node 751 1001501126563 1000000000000
    (.node 691 1002310485657 1000000000000
    (.node 673 500776764607 500000000000
    (.node 661 200473583621 200000000000
    .tip .tip) .tip) (.node 733 40056177521 40000000000
    .tip .tip)) (.node 787 1001312500523 1000000000000
    (.node 757 125170564667 125000000000
    .tip .tip) (.node 823 125154505269 125000000000
    .tip .tip))) (.node 1033 500559741007 500000000000
    (.node 991 125142192207 125000000000
    (.node 967 125197407831 125000000000
    (.node 907 1001138597193 1000000000000
    .tip .tip) .tip) (.node 997 100152811039 100000000000
    .tip .tip)) (.node 1087 1000939981201 1000000000000
    (.node 1051 200200320513 200000000000
    .tip .tip) (.node 1093 500478269911 500000000000
    .tip .tip)))) (.node 1321 1000853767171 1000000000000
    (.node 1237 500608851087 500000000000
    (.node 1201 40035389019 40000000000
    (.node 1171 1001286917779 1000000000000
    (.node 1153 1000880866231 1000000000000
    .tip .tip) .tip) (.node 1213 1000867829559 1000000000000
    .tip .tip)) (.node 1297 2503014573 2500000000
    (.node 1291 250203848663 250000000000
    .tip .tip) (.node 1303 1000802372231 1000000000000
    .tip .tip))) (.node 1447 200144504131 200000000000
    (.node 1381 1000862060099 1000000000000
    (.node 1327 200160143187 200000000000
    .tip .tip) (.node 1423 1000792168589 1000000000000
    .tip .tip)) (.node 1471 500357807357 500000000000
    (.node 1453 500362240093 500000000000
    .tip .tip) (.node 1531 500634220383 500000000000
    .tip .tip)))))) (.node 2503 200092394901 200000000000
    (.node 2083 500252678391 500000000000
    (.node 1801 1000661003181 1000000000000
    (.node 1723 500298731671 500000000000
    (.node 1627 500465637743 500000000000
    (.node 1621 1000742304617 1000000000000
    (.node 1597 1000632085113 1000000000000
    .tip .tip) .tip) (.node 1657 250229814091 250000000000
    .tip .tip)) (.node 1753 1000577411389 1000000000000
    (.node 1747 50030410361 50000000000
    .tip .tip) (.node 1783 250142631971 250000000000
    .tip .tip))) (.node 1951 125072583907 125000000000
    (.node 1873 200120743269 200000000000
    (.node 1867 1000838142063 1000000000000
    (.node 1831 1000558029089 1000000000000
    .tip .tip) .tip) (.node 1933 1000544573327 1000000000000
    .tip .tip)) (.node 2011 200151479183 200000000000
    (.node 1993 1000524575209 1000000000000
    .tip .tip) (.node 2017 1000518333221 1000000000000
    .tip .tip)))) (.node 2341 200086515481 200000000000
    (.node 2221 500365929179 500000000000
    (.node 2161 125061460593 125000000000
    (.node 2143 1000487856613 1000000000000
    (.node 2137 1000731723641 1000000000000
    .tip .tip) .tip) (.node 2203 1000524889703 1000000000000
    .tip .tip)) (.node 2293 100045907359 100000000000
    (.node 2251 200094405109 200000000000
    .tip .tip) (.node 2311 500407514501 500000000000
    .tip .tip))) (.node 2383 15631855031 15625000000
    (.node 2371 1000440942467 1000000000000
    (.node 2347 1000433063717 1000000000000
    .tip .tip) (.node 2377 1000425481057 1000000000000
    .tip .tip)) (.node 2467 1000610716797 1000000000000
    (.node 2437 1000435998051 1000000000000
    .tip .tip) (.node 2473 1000408964127 1000000000000
    .tip .tip))))) (.node 3733 1000302361473 1000000000000
    (.node 3253 200063290567 200000000000
    (.node 2767 500182755293 500000000000
    (.node 2647 1000382758947 1000000000000
    (.node 2593 200086896837 200000000000
    (.node 2551 1000597036207 1000000000000
    .tip .tip) .tip) (.node 2683 1000389665397 1000000000000
    .tip .tip)) (.node 3001 1000375796531 1000000000000
    (.node 2887 125046004633 125000000000
    .tip .tip) (.node 3061 1000614871287 1000000000000
    .tip .tip))) (.node 3433 1000304534923 1000000000000
    (.node 3361 500156597451 500000000000
    (.node 3343 100031488129 100000000000
    (.node 3313 500157782809 500000000000
    .tip .tip) .tip) (.node 3391 1000451633717 1000000000000
    .tip .tip)) (.node 3607 1000423215563 1000000000000
    (.node 3571 12503684707 12500000000
    .tip .tip) (.node 3631 1000292624151 1000000000000
    .tip .tip)))) (.node 4483 1000278846691 1000000000000
    (.node 4273 500131827273 500000000000
    (.node 4027 1000374046901 1000000000000
    (.node 4021 1000260001583 1000000000000
    (.node 3943 1000285820293 1000000000000
    .tip .tip) .tip) (.node 4231 1000428468007 1000000000000
    .tip .tip)) (.node 4441 62517592749 62500000000
    (.node 4327 200048322881 200000000000
    .tip .tip) (.node 4447 250091366563 250000000000
    .tip .tip))) (.node 4663 1000224204319 1000000000000
    (.node 4621 1000382150529 1000000000000
    (.node 4597 1000222263207 1000000000000
    .tip .tip) (.node 4657 500109125727 500000000000
    .tip .tip)) (.node 4903 1000206444553 1000000000000
    (.node 4831 500157616649 500000000000
    .tip .tip) (.node 4933 1000205282957 1000000000000
    .tip .tip))))))) (.node 14431 250017543121 250000000000
    (.node 9283 1000113394113 1000000000000
    (.node 7207 200027986007 200000000000
    (.node 5881 500088884767 500000000000
    (.node 5323 125024550617 125000000000
    (.node 5167 500145666119 500000000000
    (.node 5101 125025619091 125000000000
    (.node 4993 1000210823689 1000000000000
    .tip .tip) .tip) (.node 5281 500100597669 500000000000
    .tip .tip)) (.node 5737 100017809709 100000000000
    (.node 5503 1000187064741 1000000000000
    .tip .tip) (.node 5791 3907093209 3906250000
    .tip .tip))) (.node 6367 1000158975509 1000000000000
    (.node 6247 40006694171 40000000000
    (.node 6121 1000288086547 1000000000000
    (.node 6007 20003386863 20000000000
    .tip .tip) .tip) (.node 6277 500121590233 500000000000
    .tip .tip)) (.node 6961 500108199939 500000000000
    (.node 6781 1000156689249 1000000000000
    .tip .tip) (.node 6991 1000178807711 1000000000000
    .tip .tip)))) (.node 8263 500075640677 500000000000
    (.node 7963 1000156980943 1000000000000
    (.node 7717 1000132401453 1000000000000
    (.node 7561 1000233214639 1000000000000
    (.node 7213 1000145936401 1000000000000
    .tip .tip) .tip) (.node 7927 250032081607 250000000000
    .tip .tip)) (.node 8053 500062845937 500000000000
    (.node 8017 500095198703 500000000000
    .tip .tip) (.node 8191 1000186352567 1000000000000
    .tip .tip))) (.node 8887 200022994073 200000000000
    (.node 8467 1000120673409 1000000000000
    (.node 8461 500096035933 500000000000
    .tip .tip) (.node 8863 1000118767667 1000000000000
    .tip .tip)) (.node 9157 1000164500741 1000000000000
    (.node 8893 1000140563943 1000000000000
    .tip .tip) (.node 9241 250041427823 250000000000
    .tip .tip))))) (.node 12007 125010537563 125000000000
    (.node 10753 250023612631 250000000000
    (.node 9973 1000101837621 1000000000000
    (.node 9613 195333887 195312500
    (.node 9511 62506714209 62500000000
    (.node 9343 200021677397 200000000000
    .tip .tip) .tip) (.node 9661 62506763401 62500000000
    .tip .tip)) (.node 10333 1000097777413 1000000000000
    (.node 10111 200020679641 200000000000
    .tip .tip) (.node 10567 125012086463 125000000000
    .tip .tip))) (.node 11383 1000089365099 1000000000000
    (.node 11131 500045621527 500000000000
    (.node 11071 1000095971999 1000000000000
    (.node 11047 25003446183 25000000000
    .tip .tip) .tip) (.node 11287 1000134916081 1000000000000
    .tip .tip)) (.node 11551 1000091129459 1000000000000
    (.node 11527 500066209139 500000000000
    .tip .tip) (.node 11971 1000084840559 1000000000000
    .tip .tip)))) (.node 13147 1000116100777 1000000000000
    (.node 12553 1000083855333 1000000000000
    (.node 12451 1000100395559 1000000000000
    (.node 12343 20001668013 20000000000
    (.node 12241 1000124694177 1000000000000
    .tip .tip) .tip) (.node 12511 1000084136841 1000000000000
    .tip .tip)) (.node 12703 100008230011 100000000000
    (.node 12577 1000121362779 1000000000000
    .tip .tip) (.node 12967 1000125324157 1000000000000
    .tip .tip))) (.node 13921 1000072731909 1000000000000
    (.node 13723 100007378131 100000000000
    (.node 13567 1000074979191 1000000000000
    .tip .tip) (.node 13903 1000075712837 1000000000000
    .tip .tip)) (.node 14347 100007090281 100000000000
    (.node 14173 500044098711 500000000000
    .tip .tip) (.node 14407 1000105697407 1000000000000
    .tip .tip)))))) (.node 22303 200009122021 200000000000
    (.node 17383 500029609777 500000000000
    (.node 15907 250016698689 250000000000
    (.node 15121 20002018873 20000000000
    (.node 14851 20001375989 20000000000
    (.node 14731 500036063557 500000000000
    (.node 14563 100007178863 100000000000
    .tip .tip) .tip) (.node 14983 1000069776261 1000000000000
    .tip .tip)) (.node 15583 1000065175257 1000000000000
    (.node 15493 100006794263 100000000000
    .tip .tip) (.node 15607 1000068078699 1000000000000
    .tip .tip))) (.node 16921 200014774759 200000000000
    (.node 16381 500032129753 500000000000
    (.node 16111 500032668209 500000000000
    (.node 16033 500032827139 500000000000
    .tip .tip) .tip) (.node 16411 1000064142037 1000000000000
    .tip .tip)) (.node 17137 200017813651 200000000000
    (.node 16927 1000060045751 1000000000000
    .tip .tip) (.node 17203 500036331401 500000000000
    .tip .tip)))) (.node 20101 200012437347 200000000000
    (.node 18481 1000057491673 1000000000000
    (.node 17791 62504391327 62500000000
    (.node 17623 1000070931041 1000000000000
    (.node 17467 250014491623 250000000000
    .tip .tip) .tip) (.node 18313 1000055288631 1000000000000
    .tip .tip)) (.node 19843 250013171609 250000000000
    (.node 18523 200011365703 200000000000
    .tip .tip) (.node 20023 250015607247 250000000000
    .tip .tip))) (.node 21487 1000047551551 1000000000000
    (.node 20743 1000048811677 1000000000000
    (.node 20563 200012157907 200000000000
    .tip .tip) (.node 21247 1000047837071 1000000000000
    .tip .tip)) (.node 22093 500023660361 500000000000
    (.node 21961 250014229933 250000000000
    .tip .tip) (.node 22153 250014106601 250000000000
    .tip .tip))))) (.node 28627 200007100947 200000000000
    (.node 24547 500021642211 500000000000
    (.node 23977 1000042613341 1000000000000
    (.node 23167 500022931387 500000000000
    (.node 23053 40001826459 40000000000
    (.node 22573 250011578619 250000000000
    .tip .tip) .tip) (.node 23473 500021927599 500000000000
    .tip .tip)) (.node 24223 1000043455967 1000000000000
    (.node 24007 1000042560089 1000000000000
    .tip .tip) (.node 24481 125005374749 125000000000
    .tip .tip))) (.node 25933 1000048201599 1000000000000
    (.node 25183 50002089969 50000000000
    (.node 25153 500020924617 500000000000
    .tip .tip) (.node 25471 1000049075901 1000000000000
    .tip .tip)) (.node 27763 50001895749 50000000000
    (.node 26293 1000040034751 1000000000000
    .tip .tip) (.node 27847 250009538751 250000000000
    .tip .tip)))) (.node 31543 1000032198127 1000000000000
    (.node 30241 200006961631 200000000000
    (.node 29311 500017338099 500000000000
    (.node 29023 200007204329 200000000000
    (.node 28813 200007256837 200000000000
    .tip .tip) .tip) (.node 29863 500017235589 500000000000
    .tip .tip)) (.node 30871 500016932657 500000000000
    (.node 30703 1000034284383 1000000000000
    .tip .tip) (.node 31231 31251030039 31250000000
    .tip .tip))) (.node 34183 500014809999 500000000000
    (.node 32911 1000037981511 1000000000000
    (.node 32251 1000031680873 1000000000000
    .tip .tip) (.node 33211 25000792383 25000000000
    .tip .tip)) (.node 34693 1000029184573 1000000000000
    (.node 34273 125003839149 125000000000
    .tip .tip) (.node 34807 1000029088987 1000000000000
    .tip .tip))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem valid_with1030 : checkTable [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [] true true false (limit with1030) with1030.keys with1030.weight = true :=
  by decide +kernel

private def leaf610 : Table :=
  (.node 4987 500151189699 500000000000
    (.node 1543 1000731542841 1000000000000
    (.node 631 62601716683 62500000000
    (.node 277 200745860947 200000000000
    (.node 103 505478390213 500000000000
    (.node 43 1023565225431 1000000000000
    (.node 31 1049180327869 1000000000000
    (.node 13 1088722686613 1000000000000
    (.node 7 1244254498987 1000000000000
    .tip .tip) .tip) (.node 37 520610761501 500000000000
    .tip .tip)) (.node 67 101542051119 100000000000
    (.node 61 62 61
    .tip .tip) (.node 73 1013820956607 1000000000000
    .tip .tip))) (.node 193 1005916680369 1000000000000
    (.node 157 1010051066913 1000000000000
    (.node 151 1006939837493 1000000000000
    (.node 127 1007946710793 1000000000000
    .tip .tip) .tip) (.node 163 503471132043 500000000000
    .tip .tip)) (.node 241 1004314560911 1000000000000
    (.node 211 503591562103 500000000000
    .tip .tip) (.node 271 502894120367 500000000000
    .tip .tip)))) (.node 463 31318551517 31250000000
    (.node 373 62673087439 62500000000
    (.node 331 1005396219973 1000000000000
    (.node 313 1003658338641 1000000000000
    (.node 283 1003634319219 1000000000000
    .tip .tip) .tip) (.node 367 125516632559 125000000000
    .tip .tip)) (.node 421 250608065103 250000000000
    (.node 397 1002601399103 1000000000000
    .tip .tip) (.node 457 1002287874267 1000000000000
    .tip .tip))) (.node 547 1002786442089 1000000000000
    (.node 523 1001999130813 1000000000000
    (.node 487 501059348589 500000000000
    .tip .tip) (.node 541 125261311231 125000000000
    .tip .tip)) (.node 607 25062917643 25000000000
    (.node 577 250653873779 250000000000
    .tip .tip) (.node 613 1001838102701 1000000000000
    .tip .tip))))) (.node 1123 1000930985631 1000000000000
    (.node 877 1001718320639 1000000000000
    (.node 751 1001501126563 1000000000000
    (.node 691 1002310485657 1000000000000
    (.node 673 500776764607 500000000000
    (.node 661 200473583621 200000000000
    .tip .tip) .tip) (.node 733 40056177521 40000000000
    .tip .tip)) (.node 787 1001312500523 1000000000000
    (.node 757 125170564667 125000000000
    .tip .tip) (.node 823 125154505269 125000000000
    .tip .tip))) (.node 1033 500559741007 500000000000
    (.node 991 125142192207 125000000000
    (.node 967 125197407831 125000000000
    (.node 907 1001138597193 1000000000000
    .tip .tip) .tip) (.node 997 100152811039 100000000000
    .tip .tip)) (.node 1087 1000939981201 1000000000000
    (.node 1051 200200320513 200000000000
    .tip .tip) (.node 1093 500478269911 500000000000
    .tip .tip)))) (.node 1321 1000853767171 1000000000000
    (.node 1237 500608851087 500000000000
    (.node 1201 40035389019 40000000000
    (.node 1171 1001286917779 1000000000000
    (.node 1153 1000880866231 1000000000000
    .tip .tip) .tip) (.node 1213 1000867829559 1000000000000
    .tip .tip)) (.node 1297 2503014573 2500000000
    (.node 1291 250203848663 250000000000
    .tip .tip) (.node 1303 1000802372231 1000000000000
    .tip .tip))) (.node 1447 200144504131 200000000000
    (.node 1381 1000862060099 1000000000000
    (.node 1327 200160143187 200000000000
    .tip .tip) (.node 1423 1000792168589 1000000000000
    .tip .tip)) (.node 1471 500357807357 500000000000
    (.node 1453 500362240093 500000000000
    .tip .tip) (.node 1531 500634220383 500000000000
    .tip .tip)))))) (.node 2503 200092394901 200000000000
    (.node 2083 500252678391 500000000000
    (.node 1801 1000661003181 1000000000000
    (.node 1723 500298731671 500000000000
    (.node 1627 500465637743 500000000000
    (.node 1621 1000742304617 1000000000000
    (.node 1597 1000632085113 1000000000000
    .tip .tip) .tip) (.node 1657 250229814091 250000000000
    .tip .tip)) (.node 1753 1000577411389 1000000000000
    (.node 1747 50030410361 50000000000
    .tip .tip) (.node 1783 250142631971 250000000000
    .tip .tip))) (.node 1951 125072583907 125000000000
    (.node 1873 200120743269 200000000000
    (.node 1867 1000838142063 1000000000000
    (.node 1831 1000558029089 1000000000000
    .tip .tip) .tip) (.node 1933 1000544573327 1000000000000
    .tip .tip)) (.node 2011 200151479183 200000000000
    (.node 1993 1000524575209 1000000000000
    .tip .tip) (.node 2017 1000518333221 1000000000000
    .tip .tip)))) (.node 2341 200086515481 200000000000
    (.node 2221 500365929179 500000000000
    (.node 2161 125061460593 125000000000
    (.node 2143 1000487856613 1000000000000
    (.node 2137 1000731723641 1000000000000
    .tip .tip) .tip) (.node 2203 1000524889703 1000000000000
    .tip .tip)) (.node 2293 100045907359 100000000000
    (.node 2251 200094405109 200000000000
    .tip .tip) (.node 2311 500407514501 500000000000
    .tip .tip))) (.node 2383 15631855031 15625000000
    (.node 2371 1000440942467 1000000000000
    (.node 2347 1000433063717 1000000000000
    .tip .tip) (.node 2377 1000425481057 1000000000000
    .tip .tip)) (.node 2467 1000610716797 1000000000000
    (.node 2437 1000435998051 1000000000000
    .tip .tip) (.node 2473 1000408964127 1000000000000
    .tip .tip))))) (.node 3733 1000302361473 1000000000000
    (.node 3253 200063290567 200000000000
    (.node 2767 500182755293 500000000000
    (.node 2647 1000382758947 1000000000000
    (.node 2593 200086896837 200000000000
    (.node 2551 1000597036207 1000000000000
    .tip .tip) .tip) (.node 2683 1000389665397 1000000000000
    .tip .tip)) (.node 3001 1000375796531 1000000000000
    (.node 2887 125046004633 125000000000
    .tip .tip) (.node 3061 1000614871287 1000000000000
    .tip .tip))) (.node 3433 1000304534923 1000000000000
    (.node 3361 500156597451 500000000000
    (.node 3343 100031488129 100000000000
    (.node 3313 500157782809 500000000000
    .tip .tip) .tip) (.node 3391 1000451633717 1000000000000
    .tip .tip)) (.node 3607 1000423215563 1000000000000
    (.node 3571 12503684707 12500000000
    .tip .tip) (.node 3631 1000292624151 1000000000000
    .tip .tip)))) (.node 4483 1000278846691 1000000000000
    (.node 4273 500131827273 500000000000
    (.node 4027 1000374046901 1000000000000
    (.node 4021 1000260001583 1000000000000
    (.node 3943 1000285820293 1000000000000
    .tip .tip) .tip) (.node 4231 1000428468007 1000000000000
    .tip .tip)) (.node 4441 62517592749 62500000000
    (.node 4327 200048322881 200000000000
    .tip .tip) (.node 4447 250091366563 250000000000
    .tip .tip))) (.node 4663 1000224204319 1000000000000
    (.node 4621 1000382150529 1000000000000
    (.node 4597 1000222263207 1000000000000
    .tip .tip) (.node 4657 500109125727 500000000000
    .tip .tip)) (.node 4903 1000206444553 1000000000000
    (.node 4831 500157616649 500000000000
    .tip .tip) (.node 4933 1000205282957 1000000000000
    .tip .tip))))))) (.node 14431 250017543121 250000000000
    (.node 9283 1000113394113 1000000000000
    (.node 7207 200027986007 200000000000
    (.node 5881 500088884767 500000000000
    (.node 5323 125024550617 125000000000
    (.node 5167 500145666119 500000000000
    (.node 5101 125025619091 125000000000
    (.node 4993 1000210823689 1000000000000
    .tip .tip) .tip) (.node 5281 500100597669 500000000000
    .tip .tip)) (.node 5737 100017809709 100000000000
    (.node 5503 1000187064741 1000000000000
    .tip .tip) (.node 5791 3907093209 3906250000
    .tip .tip))) (.node 6367 1000158975509 1000000000000
    (.node 6247 40006694171 40000000000
    (.node 6121 1000288086547 1000000000000
    (.node 6007 20003386863 20000000000
    .tip .tip) .tip) (.node 6277 500121590233 500000000000
    .tip .tip)) (.node 6961 500108199939 500000000000
    (.node 6781 1000156689249 1000000000000
    .tip .tip) (.node 6991 1000178807711 1000000000000
    .tip .tip)))) (.node 8263 500075640677 500000000000
    (.node 7963 1000156980943 1000000000000
    (.node 7717 1000132401453 1000000000000
    (.node 7561 1000233214639 1000000000000
    (.node 7213 1000145936401 1000000000000
    .tip .tip) .tip) (.node 7927 250032081607 250000000000
    .tip .tip)) (.node 8053 500062845937 500000000000
    (.node 8017 500095198703 500000000000
    .tip .tip) (.node 8191 1000186352567 1000000000000
    .tip .tip))) (.node 8887 200022994073 200000000000
    (.node 8467 1000120673409 1000000000000
    (.node 8461 500096035933 500000000000
    .tip .tip) (.node 8863 1000118767667 1000000000000
    .tip .tip)) (.node 9157 1000164500741 1000000000000
    (.node 8893 1000140563943 1000000000000
    .tip .tip) (.node 9241 250041427823 250000000000
    .tip .tip))))) (.node 12007 125010537563 125000000000
    (.node 10753 250023612631 250000000000
    (.node 9973 1000101837621 1000000000000
    (.node 9613 195333887 195312500
    (.node 9511 62506714209 62500000000
    (.node 9343 200021677397 200000000000
    .tip .tip) .tip) (.node 9661 62506763401 62500000000
    .tip .tip)) (.node 10333 1000097777413 1000000000000
    (.node 10111 200020679641 200000000000
    .tip .tip) (.node 10567 125012086463 125000000000
    .tip .tip))) (.node 11383 1000089365099 1000000000000
    (.node 11131 500045621527 500000000000
    (.node 11071 1000095971999 1000000000000
    (.node 11047 25003446183 25000000000
    .tip .tip) .tip) (.node 11287 1000134916081 1000000000000
    .tip .tip)) (.node 11551 1000091129459 1000000000000
    (.node 11527 500066209139 500000000000
    .tip .tip) (.node 11971 1000084840559 1000000000000
    .tip .tip)))) (.node 13147 1000116100777 1000000000000
    (.node 12553 1000083855333 1000000000000
    (.node 12451 1000100395559 1000000000000
    (.node 12343 20001668013 20000000000
    (.node 12241 1000124694177 1000000000000
    .tip .tip) .tip) (.node 12511 1000084136841 1000000000000
    .tip .tip)) (.node 12703 100008230011 100000000000
    (.node 12577 1000121362779 1000000000000
    .tip .tip) (.node 12967 1000125324157 1000000000000
    .tip .tip))) (.node 13921 1000072731909 1000000000000
    (.node 13723 100007378131 100000000000
    (.node 13567 1000074979191 1000000000000
    .tip .tip) (.node 13903 1000075712837 1000000000000
    .tip .tip)) (.node 14347 100007090281 100000000000
    (.node 14173 500044098711 500000000000
    .tip .tip) (.node 14407 1000105697407 1000000000000
    .tip .tip)))))) (.node 22303 200009122021 200000000000
    (.node 17383 500029609777 500000000000
    (.node 15907 250016698689 250000000000
    (.node 15121 20002018873 20000000000
    (.node 14851 20001375989 20000000000
    (.node 14731 500036063557 500000000000
    (.node 14563 100007178863 100000000000
    .tip .tip) .tip) (.node 14983 1000069776261 1000000000000
    .tip .tip)) (.node 15583 1000065175257 1000000000000
    (.node 15493 100006794263 100000000000
    .tip .tip) (.node 15607 1000068078699 1000000000000
    .tip .tip))) (.node 16921 200014774759 200000000000
    (.node 16381 500032129753 500000000000
    (.node 16111 500032668209 500000000000
    (.node 16033 500032827139 500000000000
    .tip .tip) .tip) (.node 16411 1000064142037 1000000000000
    .tip .tip)) (.node 17137 200017813651 200000000000
    (.node 16927 1000060045751 1000000000000
    .tip .tip) (.node 17203 500036331401 500000000000
    .tip .tip)))) (.node 20101 200012437347 200000000000
    (.node 18481 1000057491673 1000000000000
    (.node 17791 62504391327 62500000000
    (.node 17623 1000070931041 1000000000000
    (.node 17467 250014491623 250000000000
    .tip .tip) .tip) (.node 18313 1000055288631 1000000000000
    .tip .tip)) (.node 19843 250013171609 250000000000
    (.node 18523 200011365703 200000000000
    .tip .tip) (.node 20023 250015607247 250000000000
    .tip .tip))) (.node 21487 1000047551551 1000000000000
    (.node 20743 1000048811677 1000000000000
    (.node 20563 200012157907 200000000000
    .tip .tip) (.node 21247 1000047837071 1000000000000
    .tip .tip)) (.node 22093 500023660361 500000000000
    (.node 21961 250014229933 250000000000
    .tip .tip) (.node 22153 250014106601 250000000000
    .tip .tip))))) (.node 28627 200007100947 200000000000
    (.node 24547 500021642211 500000000000
    (.node 23977 1000042613341 1000000000000
    (.node 23167 500022931387 500000000000
    (.node 23053 40001826459 40000000000
    (.node 22573 250011578619 250000000000
    .tip .tip) .tip) (.node 23473 500021927599 500000000000
    .tip .tip)) (.node 24223 1000043455967 1000000000000
    (.node 24007 1000042560089 1000000000000
    .tip .tip) (.node 24481 125005374749 125000000000
    .tip .tip))) (.node 25933 1000048201599 1000000000000
    (.node 25183 50002089969 50000000000
    (.node 25153 500020924617 500000000000
    .tip .tip) (.node 25471 1000049075901 1000000000000
    .tip .tip)) (.node 27763 50001895749 50000000000
    (.node 26293 1000040034751 1000000000000
    .tip .tip) (.node 27847 250009538751 250000000000
    .tip .tip)))) (.node 31543 1000032198127 1000000000000
    (.node 30241 200006961631 200000000000
    (.node 29311 500017338099 500000000000
    (.node 29023 200007204329 200000000000
    (.node 28813 200007256837 200000000000
    .tip .tip) .tip) (.node 29863 500017235589 500000000000
    .tip .tip)) (.node 30871 500016932657 500000000000
    (.node 30703 1000034284383 1000000000000
    .tip .tip) (.node 31231 31251030039 31250000000
    .tip .tip))) (.node 34183 500014809999 500000000000
    (.node 32911 1000037981511 1000000000000
    (.node 32251 1000031680873 1000000000000
    .tip .tip) (.node 33211 25000792383 25000000000
    .tip .tip)) (.node 34693 1000029184573 1000000000000
    (.node 34273 125003839149 125000000000
    .tip .tip) (.node 34807 1000029088987 1000000000000
    .tip .tip))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem valid_leaf610 : checkTable [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [] true true true (limit leaf610) leaf610.keys leaf610.weight = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41big_0 : checkLeaf [103] true false no1030.weight [] false false true [11, 17, 19, 41] 233 [1, 11, 17, 19, 41, 121, 187, 209, 289, 323, 361, 451, 697, 779] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41big_1 : checkLeaf [] true true with1030.weight [43] false false true [11, 17, 19, 41] 233 [1, 11, 17, 19, 41, 121, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41big_2 : checkLeaf [] true true with1030.weight [] false true true [11, 17, 19, 41] 233 [1, 11, 17, 19, 41, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1331, 1681] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41big_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] false false true [11, 17, 19, 41] 233 [1, 11, 17, 19, 41, 121, 187, 209, 289, 323, 361, 451, 697, 779] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41big_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 3607, 4597, 5323, 14431, 17137, 19843, 32911, 53503, 57727] false false true [11, 17, 19, 41] 233 [1, 11, 17, 19, 41, 121, 187, 209, 289, 323, 361, 451, 697, 779] = true :=
  by decide +kernel

private theorem p11_17_19_41big : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 41] 233 false true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_41big_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_41big_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_41big_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_41big_3⟩, [241, 967, 3343, 3607, 4597, 5323, 14431, 17137, 19843, 32911, 53503, 57727], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_41big_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_23_0 : checkLeaf [103] true false no1030.weight [] false false true [11, 17, 19, 41, 23] 7 [1, 11, 17, 19, 23, 41, 121, 187, 209, 253, 289, 323, 361, 391, 437, 451, 529, 697, 779, 943, 1331, 1681, 2057, 2299, 2783] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_23_1 : checkLeaf [] true true with1030.weight [43] false false true [11, 17, 19, 41, 23] 7 [1, 11, 17, 19, 23, 41, 121, 187, 209, 253, 289, 323, 361, 391] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_23_2 : checkLeaf [] true true with1030.weight [] false true true [11, 17, 19, 41, 23] 7 [1, 11, 17, 19, 23, 41, 121, 187, 209, 253, 289, 323, 361, 391, 437, 451, 529, 697, 779, 943, 1331, 1681, 2057, 2299, 2783, 3179, 3553, 3971, 4301, 4807, 4913, 4961] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_23_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] false false true [11, 17, 19, 41, 23] 7 [1, 11, 17, 19, 23, 41, 121, 187, 209, 253, 289, 323, 361, 391, 437, 451, 529, 697, 779, 943] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_23_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 3607, 4597, 5323, 9613, 11131, 14431, 17137, 17203, 19843, 32911, 41491, 53503, 57727] false false true [11, 17, 19, 41, 23] 7 [1, 11, 17, 19, 23, 41, 121, 187, 209, 253, 289, 323, 361, 391, 437, 451, 529, 697, 779, 943, 1331, 1681, 2057, 2299, 2783] = true :=
  by decide +kernel

private theorem p11_17_19_41_23 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 41, 23] 7 false true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_41_23_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_41_23_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_41_23_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_41_23_3⟩, [241, 967, 3343, 3607, 4597, 5323, 9613, 11131, 14431, 17137, 17203, 19843, 32911, 41491, 53503, 57727], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_41_23_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_29_0 : checkLeaf [103] true false no1030.weight [] false false true [11, 17, 19, 41, 29] 7 [1, 11, 17, 19, 29, 41, 121, 187, 209, 289, 319, 323, 361, 451, 493, 551, 697, 779, 841, 1189, 1331, 1681] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_29_1 : checkLeaf [] true true with1030.weight [43] false false true [11, 17, 19, 41, 29] 7 [1, 11, 17, 19, 29, 41, 121, 187, 209, 289, 319, 323, 361] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_29_2 : checkLeaf [] true true with1030.weight [] false true true [11, 17, 19, 41, 29] 7 [1, 11, 17, 19, 29, 41, 121, 187, 209, 289, 319, 323, 361, 451, 493, 551, 697, 779, 841, 1189, 1331, 1681] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_29_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] false false true [11, 17, 19, 41, 29] 7 [1, 11, 17, 19, 29, 41, 121, 187, 209, 289, 319, 323, 361, 451, 493, 551, 697, 779, 841] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_29_4 : checkLeaf [] true true leaf610.weight [241, 967, 2551, 3343, 3607, 4597, 5323, 14431, 17137, 19843, 32911, 37003, 48487, 53503, 57727] false false true [11, 17, 19, 41, 29] 7 [1, 11, 17, 19, 29, 41, 121, 187, 209, 289, 319, 323, 361, 451, 493, 551, 697, 779, 841] = true :=
  by decide +kernel

private theorem p11_17_19_41_29 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 41, 29] 7 false true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_41_29_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_41_29_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_41_29_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_41_29_3⟩, [241, 967, 2551, 3343, 3607, 4597, 5323, 14431, 17137, 19843, 32911, 37003, 48487, 53503, 57727], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_41_29_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_53_0 : checkLeaf [103] true false no1030.weight [] false false true [11, 17, 19, 41, 53] 7 [1, 11, 17, 19, 41, 53, 121, 187, 209, 289, 323, 361, 451, 583, 697, 779, 901, 1007, 1331, 1681, 2057, 2173, 2299, 2809, 3179, 3553, 3971, 4913, 4961, 5491, 6137, 6413, 6859, 7667, 8569] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_53_1 : checkLeaf [] true true with1030.weight [43] false false true [11, 17, 19, 41, 53] 7 [1, 11, 17, 19, 41, 53, 121, 187, 209, 289, 323, 361] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_53_2 : checkLeaf [] true true with1030.weight [] false true true [11, 17, 19, 41, 53] 7 [1, 11, 17, 19, 41, 53, 121, 187, 209, 289, 323, 361, 451, 583, 697, 779, 901, 1007, 1331, 1681, 2057, 2173, 2299, 2809, 3179, 3553, 3971, 4913, 4961, 5491, 6137, 6413, 6859, 7667, 8569, 9911, 11077, 11849, 13243, 14641, 14801, 15317, 17119, 18491, 19133, 22627, 23903, 25289] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_53_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] false false true [11, 17, 19, 41, 53] 7 [1, 11, 17, 19, 41, 53, 121, 187, 209, 289, 323, 361, 451, 583, 697, 779, 901, 1007, 1331, 1681, 2057, 2173, 2299, 2809] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_53_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 3607, 4597, 4663, 5323, 14431, 17137, 19843, 22153, 32911, 53503, 57727] false false true [11, 17, 19, 41, 53] 7 [1, 11, 17, 19, 41, 53, 121, 187, 209, 289, 323, 361, 451, 583, 697, 779, 901, 1007, 1331, 1681, 2057, 2173, 2299, 2809, 3179, 3553, 3971, 4913, 4961] = true :=
  by decide +kernel

private theorem p11_17_19_41_53 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 41, 53] 7 false true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_41_53_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_41_53_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_41_53_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_41_53_3⟩, [241, 967, 3343, 3607, 4597, 4663, 5323, 14431, 17137, 19843, 22153, 32911, 53503, 57727], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_41_53_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_83_0 : checkLeaf [103] true false no1030.weight [] false false true [11, 17, 19, 41, 83] 7 [1, 11, 17, 19, 41, 83, 121, 187, 209, 289, 323, 361, 451, 697, 779, 913, 1331, 1411, 1577, 1681] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_83_1 : checkLeaf [] true true with1030.weight [43] false false true [11, 17, 19, 41, 83] 7 [1, 11, 17, 19, 41, 83, 121, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_83_2 : checkLeaf [] true true with1030.weight [] false true true [11, 17, 19, 41, 83] 7 [1, 11, 17, 19, 41, 83, 121, 187, 209, 289, 323, 361, 451, 697, 779, 913, 1331, 1411, 1577, 1681, 2057, 2299] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_83_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] false false true [11, 17, 19, 41, 83] 7 [1, 11, 17, 19, 41, 83, 121, 187, 209, 289, 323, 361, 451, 697, 779, 913] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_83_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 3607, 4597, 5323, 14431, 17137, 19843, 32911, 34693, 53503, 57727] false false true [11, 17, 19, 41, 83] 7 [1, 11, 17, 19, 41, 83, 121, 187, 209, 289, 323, 361, 451, 697, 779, 913, 1331, 1411, 1577, 1681] = true :=
  by decide +kernel

private theorem p11_17_19_41_83 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 41, 83] 7 false true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_41_83_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_41_83_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_41_83_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_41_83_3⟩, [241, 967, 3343, 3607, 4597, 5323, 14431, 17137, 19843, 32911, 34693, 53503, 57727], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_41_83_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_97_0 : checkLeaf [103] true false no1030.weight [] false false true [11, 17, 19, 41, 97] 7 [1, 11, 17, 19, 41, 97, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1067, 1331, 1649, 1681] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_97_1 : checkLeaf [] true true with1030.weight [43] false false true [11, 17, 19, 41, 97] 7 [1, 11, 17, 19, 41, 97, 121, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_97_2 : checkLeaf [] true true with1030.weight [] false true true [11, 17, 19, 41, 97] 7 [1, 11, 17, 19, 41, 97, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1067, 1331, 1649, 1681, 1843, 2057, 2299] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_97_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] false false true [11, 17, 19, 41, 97] 7 [1, 11, 17, 19, 41, 97, 121, 187, 209, 289, 323, 361, 451, 697, 779] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_97_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 3607, 4597, 5323, 14431, 17137, 19843, 23473, 32911, 36277, 53503, 57727] false false true [11, 17, 19, 41, 97] 7 [1, 11, 17, 19, 41, 97, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1067, 1331, 1649, 1681] = true :=
  by decide +kernel

private theorem p11_17_19_41_97 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 41, 97] 7 false true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_41_97_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_41_97_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_41_97_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_41_97_3⟩, [241, 967, 3343, 3607, 4597, 5323, 14431, 17137, 19843, 23473, 32911, 36277, 53503, 57727], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_41_97_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53big_0 : checkLeaf [103] true false no1030.weight [] false false true [11, 17, 19, 53] 239 [1, 11, 17, 19, 53, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1331] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53big_1 : checkLeaf [] true true with1030.weight [43] false false true [11, 17, 19, 53] 239 [1, 11, 17, 19, 53, 121, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53big_2 : checkLeaf [] true true with1030.weight [] false true true [11, 17, 19, 53] 239 [1, 11, 17, 19, 53, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1331, 2057, 2299, 2809] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53big_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] false false true [11, 17, 19, 53] 239 [1, 11, 17, 19, 53, 121, 187, 209, 289, 323, 361, 583] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53big_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 4597, 4663, 5323, 22153, 32911, 53503] false false true [11, 17, 19, 53] 239 [1, 11, 17, 19, 53, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1331] = true :=
  by decide +kernel

private theorem p11_17_19_53big : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 53] 239 false true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_53big_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_53big_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_53big_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_53big_3⟩, [241, 967, 3343, 4597, 4663, 5323, 22153, 32911, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_53big_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_23_0 : checkLeaf [103] true false no1030.weight [] false false true [11, 17, 19, 53, 23] 7 [1, 11, 17, 19, 23, 53, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 583, 901, 1007, 1219, 1331, 2057, 2299, 2783, 2809, 3179, 3553, 3971, 4301, 4807, 4913] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_23_1 : checkLeaf [] true true with1030.weight [43] false false true [11, 17, 19, 53, 23] 7 [1, 11, 17, 19, 23, 53, 121, 187, 209, 253, 289, 323, 361, 391] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_23_2 : checkLeaf [] true true with1030.weight [] false true true [11, 17, 19, 53, 23] 7 [1, 11, 17, 19, 23, 53, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 583, 901, 1007, 1219, 1331, 2057, 2299, 2783, 2809, 3179, 3553, 3971, 4301, 4807, 4913, 5491, 5819, 6137, 6413, 6647, 6859, 7429, 8303, 8993] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_23_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] false false true [11, 17, 19, 53, 23] 7 [1, 11, 17, 19, 23, 53, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 583, 901, 1007, 1219, 1331] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_23_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 4597, 4663, 5323, 9613, 11131, 17203, 22153, 32911, 53503] false false true [11, 17, 19, 53, 23] 7 [1, 11, 17, 19, 23, 53, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 583, 901, 1007, 1219, 1331, 2057, 2299, 2783, 2809, 3179, 3553, 3971, 4301, 4807, 4913] = true :=
  by decide +kernel

private theorem p11_17_19_53_23 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 53, 23] 7 false true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_53_23_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_53_23_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_53_23_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_53_23_3⟩, [241, 967, 3343, 4597, 4663, 5323, 9613, 11131, 17203, 22153, 32911, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_53_23_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_29_0 : checkLeaf [103] true false no1030.weight [] false false true [11, 17, 19, 53, 29] 7 [1, 11, 17, 19, 29, 53, 121, 187, 209, 289, 319, 323, 361, 493, 551, 583, 841, 901, 1007, 1331, 1537] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_29_1 : checkLeaf [] true true with1030.weight [43] false false true [11, 17, 19, 53, 29] 7 [1, 11, 17, 19, 29, 53, 121, 187, 209, 289, 319, 323, 361] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_29_2 : checkLeaf [] true true with1030.weight [] false true true [11, 17, 19, 53, 29] 7 [1, 11, 17, 19, 29, 53, 121, 187, 209, 289, 319, 323, 361, 493, 551, 583, 841, 901, 1007, 1331, 1537, 2057, 2299, 2809] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_29_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] false false true [11, 17, 19, 53, 29] 7 [1, 11, 17, 19, 29, 53, 121, 187, 209, 289, 319, 323, 361, 493, 551, 583, 841, 901] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_29_4 : checkLeaf [] true true leaf610.weight [241, 967, 2551, 3343, 4597, 4663, 5323, 22153, 32911, 37003, 48487, 53503] false false true [11, 17, 19, 53, 29] 7 [1, 11, 17, 19, 29, 53, 121, 187, 209, 289, 319, 323, 361, 493, 551, 583, 841, 901, 1007, 1331, 1537] = true :=
  by decide +kernel

private theorem p11_17_19_53_29 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 53, 29] 7 false true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_53_29_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_53_29_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_53_29_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_53_29_3⟩, [241, 967, 2551, 3343, 4597, 4663, 5323, 22153, 32911, 37003, 48487, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_53_29_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_41_0 : checkLeaf [103] true false no1030.weight [] false false true [11, 17, 19, 53, 41] 7 [1, 11, 17, 19, 41, 53, 121, 187, 209, 289, 323, 361, 451, 583, 697, 779, 901, 1007, 1331, 1681, 2057, 2173, 2299, 2809, 3179, 3553, 3971, 4913, 4961, 5491, 6137, 6413, 6859, 7667, 8569] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_41_1 : checkLeaf [] true true with1030.weight [43] false false true [11, 17, 19, 53, 41] 7 [1, 11, 17, 19, 41, 53, 121, 187, 209, 289, 323, 361] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_41_2 : checkLeaf [] true true with1030.weight [] false true true [11, 17, 19, 53, 41] 7 [1, 11, 17, 19, 41, 53, 121, 187, 209, 289, 323, 361, 451, 583, 697, 779, 901, 1007, 1331, 1681, 2057, 2173, 2299, 2809, 3179, 3553, 3971, 4913, 4961, 5491, 6137, 6413, 6859, 7667, 8569, 9911, 11077, 11849, 13243, 14641, 14801, 15317, 17119, 18491, 19133, 22627, 23903, 25289] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_41_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] false false true [11, 17, 19, 53, 41] 7 [1, 11, 17, 19, 41, 53, 121, 187, 209, 289, 323, 361, 451, 583, 697, 779, 901, 1007, 1331, 1681, 2057, 2173, 2299, 2809] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_41_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 3607, 4597, 4663, 5323, 14431, 17137, 19843, 22153, 32911, 53503, 57727] false false true [11, 17, 19, 53, 41] 7 [1, 11, 17, 19, 41, 53, 121, 187, 209, 289, 323, 361, 451, 583, 697, 779, 901, 1007, 1331, 1681, 2057, 2173, 2299, 2809, 3179, 3553, 3971, 4913, 4961] = true :=
  by decide +kernel

private theorem p11_17_19_53_41 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 53, 41] 7 false true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_53_41_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_53_41_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_53_41_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_53_41_3⟩, [241, 967, 3343, 3607, 4597, 4663, 5323, 14431, 17137, 19843, 22153, 32911, 53503, 57727], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_53_41_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_83_0 : checkLeaf [103] true false no1030.weight [] false false true [11, 17, 19, 53, 83] 7 [1, 11, 17, 19, 53, 83, 121, 187, 209, 289, 323, 361, 583, 901, 913, 1007, 1331, 1411, 1577, 2057, 2299, 2809] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_83_1 : checkLeaf [] true true with1030.weight [43] false false true [11, 17, 19, 53, 83] 7 [1, 11, 17, 19, 53, 83, 121, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_83_2 : checkLeaf [] true true with1030.weight [] false true true [11, 17, 19, 53, 83] 7 [1, 11, 17, 19, 53, 83, 121, 187, 209, 289, 323, 361, 583, 901, 913, 1007, 1331, 1411, 1577, 2057, 2299, 2809] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_83_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] false false true [11, 17, 19, 53, 83] 7 [1, 11, 17, 19, 53, 83, 121, 187, 209, 289, 323, 361, 583, 901, 913, 1007, 1331, 1411, 1577] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_83_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 4597, 4663, 5323, 22153, 32911, 34693, 53503] false false true [11, 17, 19, 53, 83] 7 [1, 11, 17, 19, 53, 83, 121, 187, 209, 289, 323, 361, 583, 901, 913, 1007, 1331, 1411, 1577, 2057, 2299, 2809] = true :=
  by decide +kernel

private theorem p11_17_19_53_83 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 53, 83] 7 false true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_53_83_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_53_83_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_53_83_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_53_83_3⟩, [241, 967, 3343, 4597, 4663, 5323, 22153, 32911, 34693, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_53_83_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_97_0 : checkLeaf [103] true false no1030.weight [] false false true [11, 17, 19, 53, 97] 7 [1, 11, 17, 19, 53, 97, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1067, 1331, 1649, 1843, 2057, 2299, 2809] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_97_1 : checkLeaf [] true true with1030.weight [43] false false true [11, 17, 19, 53, 97] 7 [1, 11, 17, 19, 53, 97, 121, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_97_2 : checkLeaf [] true true with1030.weight [] false true true [11, 17, 19, 53, 97] 7 [1, 11, 17, 19, 53, 97, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1067, 1331, 1649, 1843, 2057, 2299, 2809] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_97_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] false false true [11, 17, 19, 53, 97] 7 [1, 11, 17, 19, 53, 97, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1067, 1331, 1649] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_97_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 4597, 4663, 5323, 22153, 23473, 32911, 36277, 53503] false false true [11, 17, 19, 53, 97] 7 [1, 11, 17, 19, 53, 97, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1067, 1331, 1649, 1843, 2057, 2299, 2809] = true :=
  by decide +kernel

private theorem p11_17_19_53_97 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 53, 97] 7 false true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_53_97_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_53_97_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_53_97_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_53_97_3⟩, [241, 967, 3343, 4597, 4663, 5323, 22153, 23473, 32911, 36277, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_53_97_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_139_0 : checkLeaf [103] true false no1030.weight [] false false true [11, 17, 19, 53, 139] 7 [1, 11, 17, 19, 53, 121, 139, 187, 209, 289, 323, 361, 583, 901] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_139_1 : checkLeaf [] true true with1030.weight [43] false false true [11, 17, 19, 53, 139] 7 [1, 11, 17, 19, 53, 121, 139, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_139_2 : checkLeaf [] true true with1030.weight [] false true true [11, 17, 19, 53, 139] 7 [1, 11, 17, 19, 53, 121, 139, 187, 209, 289, 323, 361, 583, 901, 1007, 1331, 1529] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_139_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] false false true [11, 17, 19, 53, 139] 7 [1, 11, 17, 19, 53, 121, 139, 187, 209, 289, 323, 361, 583] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_139_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 4597, 4663, 5323, 22153, 32911, 33637, 53503] false false true [11, 17, 19, 53, 139] 7 [1, 11, 17, 19, 53, 121, 139, 187, 209, 289, 323, 361, 583, 901] = true :=
  by decide +kernel

private theorem p11_17_19_53_139 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 53, 139] 7 false true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_53_139_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_53_139_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_53_139_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_53_139_3⟩, [241, 967, 3343, 4597, 4663, 5323, 22153, 32911, 33637, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_53_139_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79big_0 : checkLeaf [103] true false no1030.weight [] false false true [11, 17, 19, 79] 367 [1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79big_1 : checkLeaf [] true true with1030.weight [43] false false true [11, 17, 19, 79] 367 [1, 11, 17, 19, 79, 121, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79big_2 : checkLeaf [] true true with1030.weight [] false true true [11, 17, 19, 79] 367 [1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3553, 3971, 4913] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79big_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] false false true [11, 17, 19, 79] 367 [1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 361, 869] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79big_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 4597, 5323, 13903, 32911, 53503] false false true [11, 17, 19, 79] 367 [1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299] = true :=
  by decide +kernel

private theorem p11_17_19_79big : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 79] 367 false true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_79big_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_79big_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_79big_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_79big_3⟩, [241, 967, 3343, 4597, 5323, 13903, 32911, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_79big_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_29_0 : checkLeaf [103] true false no1030.weight [] true false true [11, 17, 19, 79, 29] 7 [1, 11, 17, 19, 29, 79, 121, 187, 209, 289, 319, 323, 361, 493, 551, 841, 869, 1331, 1343, 1501, 2057, 2291, 2299, 3179, 3509, 3553, 3971, 4913, 5423, 5491, 6061, 6137, 6241, 6859, 8381] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_29_1 : checkLeaf [] true true with1030.weight [43] true false true [11, 17, 19, 79, 29] 7 [1, 11, 17, 19, 29, 79, 121, 187, 209, 289, 319, 323, 361] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_29_2 : checkLeaf [] true true with1030.weight [] true true true [11, 17, 19, 79, 29] 7 [1, 11, 17, 19, 29, 79, 121, 187, 209, 289, 319, 323, 361, 493, 551, 841, 869, 1331, 1343, 1501, 2057, 2291, 2299, 3179, 3509, 3553, 3971, 4913, 5423, 5491, 6061, 6137, 6241, 6859, 8381] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_29_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] true false true [11, 17, 19, 79, 29] 7 [1, 11, 17, 19, 29, 79, 121, 187, 209, 289, 319, 323, 361, 493, 551, 841, 869, 1331, 1343, 1501, 2057, 2291, 2299] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_29_4 : checkLeaf [] true true leaf610.weight [241, 967, 2551, 3343, 4597, 5323, 13903, 32911, 37003, 48487, 53503] true false true [11, 17, 19, 79, 29] 7 [1, 11, 17, 19, 29, 79, 121, 187, 209, 289, 319, 323, 361, 493, 551, 841, 869, 1331, 1343, 1501, 2057, 2291, 2299, 3179, 3509, 3553, 3971, 4913] = true :=
  by decide +kernel

private theorem p11_17_19_79_29 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 79, 29] 7 true true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_79_29_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_29_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_29_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_79_29_3⟩, [241, 967, 2551, 3343, 4597, 5323, 13903, 32911, 37003, 48487, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_79_29_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_47_0 : checkLeaf [103] true false no1030.weight [] true false true [11, 17, 19, 79, 47] 7 [1, 11, 17, 19, 47, 79, 121, 187, 209, 289, 323, 361, 517, 799, 869, 893, 1331, 1343, 1501, 2057, 2209, 2299] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_47_1 : checkLeaf [] true true with1030.weight [43] true false true [11, 17, 19, 79, 47] 7 [1, 11, 17, 19, 47, 79, 121, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_47_2 : checkLeaf [] true true with1030.weight [] true true true [11, 17, 19, 79, 47] 7 [1, 11, 17, 19, 47, 79, 121, 187, 209, 289, 323, 361, 517, 799, 869, 893, 1331, 1343, 1501, 2057, 2209, 2299, 3179, 3553, 3713, 3971, 4913] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_47_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] true false true [11, 17, 19, 79, 47] 7 [1, 11, 17, 19, 47, 79, 121, 187, 209, 289, 323, 361, 517, 799, 869, 893, 1331, 1343, 1501] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_47_4 : checkLeaf [] true true leaf610.weight [241, 967, 1033, 3343, 4597, 5323, 13903, 32911, 53503] true false true [11, 17, 19, 79, 47] 7 [1, 11, 17, 19, 47, 79, 121, 187, 209, 289, 323, 361, 517, 799, 869, 893, 1331, 1343, 1501, 2057, 2209, 2299] = true :=
  by decide +kernel

private theorem p11_17_19_79_47 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 79, 47] 7 true true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_79_47_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_47_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_47_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_79_47_3⟩, [241, 967, 1033, 3343, 4597, 5323, 13903, 32911, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_79_47_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_59_0 : checkLeaf [103] true false no1030.weight [] true false true [11, 17, 19, 79, 59] 7 [1, 11, 17, 19, 59, 79, 121, 187, 209, 289, 323, 361, 649, 869, 1003, 1121, 1331, 1343, 1501] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_59_1 : checkLeaf [] true true with1030.weight [43] true false true [11, 17, 19, 79, 59] 7 [1, 11, 17, 19, 59, 79, 121, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_59_2 : checkLeaf [] true true with1030.weight [] true true true [11, 17, 19, 79, 59] 7 [1, 11, 17, 19, 59, 79, 121, 187, 209, 289, 323, 361, 649, 869, 1003, 1121, 1331, 1343, 1501] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_59_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] true false true [11, 17, 19, 79, 59] 7 [1, 11, 17, 19, 59, 79, 121, 187, 209, 289, 323, 361, 649, 869] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_59_4 : checkLeaf [] true true leaf610.weight [241, 967, 1297, 3343, 4597, 5323, 13903, 32911, 44131, 53503] true false true [11, 17, 19, 79, 59] 7 [1, 11, 17, 19, 59, 79, 121, 187, 209, 289, 323, 361, 649, 869, 1003, 1121, 1331, 1343, 1501] = true :=
  by decide +kernel

private theorem p11_17_19_79_59 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 79, 59] 7 true true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_79_59_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_59_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_59_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_79_59_3⟩, [241, 967, 1297, 3343, 4597, 5323, 13903, 32911, 44131, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_79_59_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_61_0 : checkLeaf [103] true false no1030.weight [] true false true [11, 17, 19, 79, 61] 7 [1, 11, 17, 19, 61, 79, 121, 187, 209, 289, 323, 361, 671, 869, 1037, 1159, 1331, 1343, 1501, 2057, 2299, 3179, 3553, 3721, 3971, 4819, 4913] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_61_1 : checkLeaf [] true true with1030.weight [43] true false true [11, 17, 19, 79, 61] 7 [1, 11, 17, 19, 61, 79, 121, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_61_2 : checkLeaf [] true true with1030.weight [] true true true [11, 17, 19, 79, 61] 7 [1, 11, 17, 19, 61, 79, 121, 187, 209, 289, 323, 361, 671, 869, 1037, 1159, 1331, 1343, 1501, 2057, 2299, 3179, 3553, 3721, 3971, 4819, 4913] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_61_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] true false true [11, 17, 19, 79, 61] 7 [1, 11, 17, 19, 61, 79, 121, 187, 209, 289, 323, 361, 671, 869, 1037, 1159, 1331, 1343, 1501] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_61_4 : checkLeaf [] true true leaf610.weight [241, 967, 2683, 3343, 4597, 5323, 13903, 32911, 42943, 53503] true false true [11, 17, 19, 79, 61] 7 [1, 11, 17, 19, 61, 79, 121, 187, 209, 289, 323, 361, 671, 869, 1037, 1159, 1331, 1343, 1501, 2057, 2299] = true :=
  by decide +kernel

private theorem p11_17_19_79_61 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 79, 61] 7 true true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_79_61_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_61_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_61_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_79_61_3⟩, [241, 967, 2683, 3343, 4597, 5323, 13903, 32911, 42943, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_79_61_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_71_0 : checkLeaf [103] true false no1030.weight [] true false true [11, 17, 19, 79, 71] 7 [1, 11, 17, 19, 71, 79, 121, 187, 209, 289, 323, 361, 781, 869, 1207, 1331, 1343, 1349, 1501, 2057, 2299, 3179, 3553, 3971, 4913] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_71_1 : checkLeaf [] true true with1030.weight [43] true false true [11, 17, 19, 79, 71] 7 [1, 11, 17, 19, 71, 79, 121, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_71_2 : checkLeaf [] true true with1030.weight [] true true true [11, 17, 19, 79, 71] 7 [1, 11, 17, 19, 71, 79, 121, 187, 209, 289, 323, 361, 781, 869, 1207, 1331, 1343, 1349, 1501, 2057, 2299, 3179, 3553, 3971, 4913] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_71_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] true false true [11, 17, 19, 79, 71] 7 [1, 11, 17, 19, 71, 79, 121, 187, 209, 289, 323, 361, 781, 869, 1207, 1331, 1343, 1349, 1501] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_71_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 4597, 5323, 6247, 13903, 32911, 53503] true false true [11, 17, 19, 79, 71] 7 [1, 11, 17, 19, 71, 79, 121, 187, 209, 289, 323, 361, 781, 869, 1207, 1331, 1343, 1349, 1501, 2057, 2299] = true :=
  by decide +kernel

private theorem p11_17_19_79_71 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 79, 71] 7 true true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_79_71_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_71_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_71_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_79_71_3⟩, [241, 967, 3343, 4597, 5323, 6247, 13903, 32911, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_79_71_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_101_0 : checkLeaf [103] true false no1030.weight [] true false true [11, 17, 19, 79, 101] 7 [1, 11, 17, 19, 79, 101, 121, 187, 209, 289, 323, 361, 869, 1111, 1331, 1343, 1501, 1717] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_101_1 : checkLeaf [] true true with1030.weight [43] true false true [11, 17, 19, 79, 101] 7 [1, 11, 17, 19, 79, 101, 121] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_101_2 : checkLeaf [] true true with1030.weight [] true true true [11, 17, 19, 79, 101] 7 [1, 11, 17, 19, 79, 101, 121, 187, 209, 289, 323, 361, 869, 1111, 1331, 1343, 1501, 1717] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_101_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] true false true [11, 17, 19, 79, 101] 7 [1, 11, 17, 19, 79, 101, 121, 187, 209, 289, 323, 361] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_101_4 : checkLeaf [] true true leaf610.weight [241, 967, 2221, 3343, 4597, 5323, 8887, 13903, 32911, 48883, 53503] true false true [11, 17, 19, 79, 101] 7 [1, 11, 17, 19, 79, 101, 121, 187, 209, 289, 323, 361, 869, 1111, 1331, 1343, 1501, 1717] = true :=
  by decide +kernel

private theorem p11_17_19_79_101 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 79, 101] 7 true true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_79_101_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_101_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_101_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_79_101_3⟩, [241, 967, 2221, 3343, 4597, 5323, 8887, 13903, 32911, 48883, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_79_101_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_131_0 : checkLeaf [103] true false no1030.weight [] true false true [11, 17, 19, 79, 131] 7 [1, 11, 17, 19, 79, 121, 131, 187, 209, 289, 323, 361, 869, 1331, 1343, 1441, 1501] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_131_1 : checkLeaf [] true true with1030.weight [43] true false true [11, 17, 19, 79, 131] 7 [1, 11, 17, 19, 79, 121, 131, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_131_2 : checkLeaf [] true true with1030.weight [] true true true [11, 17, 19, 79, 131] 7 [1, 11, 17, 19, 79, 121, 131, 187, 209, 289, 323, 361, 869, 1331, 1343, 1441, 1501] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_131_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] true false true [11, 17, 19, 79, 131] 7 [1, 11, 17, 19, 79, 121, 131, 187, 209, 289, 323, 361, 869] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_131_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 4597, 5323, 11527, 13903, 32911, 53503] true false true [11, 17, 19, 79, 131] 7 [1, 11, 17, 19, 79, 121, 131, 187, 209, 289, 323, 361, 869, 1331, 1343, 1441, 1501] = true :=
  by decide +kernel

private theorem p11_17_19_79_131 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 79, 131] 7 true true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_79_131_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_131_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_131_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_79_131_3⟩, [241, 967, 3343, 4597, 5323, 11527, 13903, 32911, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_79_131_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_137_0 : checkLeaf [103] true false no1030.weight [] true false true [11, 17, 19, 79, 137] 7 [1, 11, 17, 19, 79, 121, 137, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1507] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_137_1 : checkLeaf [] true true with1030.weight [43] true false true [11, 17, 19, 79, 137] 7 [1, 11, 17, 19, 79, 121, 137, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_137_2 : checkLeaf [] true true with1030.weight [] true true true [11, 17, 19, 79, 137] 7 [1, 11, 17, 19, 79, 121, 137, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1507, 2057, 2299, 2329, 2603] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_137_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] true false true [11, 17, 19, 79, 137] 7 [1, 11, 17, 19, 79, 121, 137, 187, 209, 289, 323, 361, 869] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_137_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 4597, 5323, 13903, 32911, 53503] true false true [11, 17, 19, 79, 137] 7 [1, 11, 17, 19, 79, 121, 137, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1507, 2057, 2299, 2329, 2603] = true :=
  by decide +kernel

private theorem p11_17_19_79_137 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 79, 137] 7 true true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_79_137_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_137_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_137_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_79_137_3⟩, [241, 967, 3343, 4597, 5323, 13903, 32911, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_79_137_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_139_0 : checkLeaf [103] true false no1030.weight [] true false true [11, 17, 19, 79, 139] 7 [1, 11, 17, 19, 79, 121, 139, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1529, 2057, 2299, 2363, 2641, 3179, 3553, 3971, 4913] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_139_1 : checkLeaf [] true true with1030.weight [43] true false true [11, 17, 19, 79, 139] 7 [1, 11, 17, 19, 79, 121, 139, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_139_2 : checkLeaf [] true true with1030.weight [] true true true [11, 17, 19, 79, 139] 7 [1, 11, 17, 19, 79, 121, 139, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1529, 2057, 2299, 2363, 2641, 3179, 3553, 3971, 4913] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_139_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] true false true [11, 17, 19, 79, 139] 7 [1, 11, 17, 19, 79, 121, 139, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1529] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_139_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 4597, 5323, 13903, 32911, 33637, 53503] true false true [11, 17, 19, 79, 139] 7 [1, 11, 17, 19, 79, 121, 139, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1529, 2057, 2299, 2363, 2641, 3179, 3553, 3971, 4913] = true :=
  by decide +kernel

private theorem p11_17_19_79_139 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 79, 139] 7 true true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_79_139_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_139_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_139_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_79_139_3⟩, [241, 967, 3343, 4597, 5323, 13903, 32911, 33637, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_79_139_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_173_0 : checkLeaf [103] true false no1030.weight [] true false true [11, 17, 19, 79, 173] 7 [1, 11, 17, 19, 79, 121, 173, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1903, 2057, 2299, 2941] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_173_1 : checkLeaf [] true true with1030.weight [43] true false true [11, 17, 19, 79, 173] 7 [1, 11, 17, 19, 79, 121, 173, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_173_2 : checkLeaf [] true true with1030.weight [] true true true [11, 17, 19, 79, 173] 7 [1, 11, 17, 19, 79, 121, 173, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1903, 2057, 2299, 2941] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_173_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] true false true [11, 17, 19, 79, 173] 7 [1, 11, 17, 19, 79, 121, 173, 187, 209, 289, 323, 361, 869] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_173_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 4597, 5323, 13903, 32911, 53503] true false true [11, 17, 19, 79, 173] 7 [1, 11, 17, 19, 79, 121, 173, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1903, 2057, 2299, 2941] = true :=
  by decide +kernel

private theorem p11_17_19_79_173 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 79, 173] 7 true true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_79_173_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_173_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_173_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_79_173_3⟩, [241, 967, 3343, 4597, 5323, 13903, 32911, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_79_173_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_181_0 : checkLeaf [103] true false no1030.weight [] true false false [11, 17, 19, 79, 181] 7 [1, 11, 17, 19, 79, 121, 181, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1991, 2057, 2299, 3077, 3179, 3439, 3553, 3971, 4913] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_181_1 : checkLeaf [] true true with1030.weight [43] true false false [11, 17, 19, 79, 181] 7 [1, 11, 17, 19, 79, 121, 181, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_181_2 : checkLeaf [] true true with1030.weight [] true true false [11, 17, 19, 79, 181] 7 [1, 11, 17, 19, 79, 121, 181, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1991, 2057, 2299, 3077, 3179, 3439, 3553, 3971, 4913] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_181_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] true false false [11, 17, 19, 79, 181] 7 [1, 11, 17, 19, 79, 121, 181, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_181_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 4597, 5323, 7963, 13903, 32911, 43801, 53503] true false false [11, 17, 19, 79, 181] 7 [1, 11, 17, 19, 79, 121, 181, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1991, 2057, 2299] = true :=
  by decide +kernel

private theorem p11_17_19_79_181 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 79, 181] 7 true false :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_79_181_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_181_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_181_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_79_181_3⟩, [241, 967, 3343, 4597, 5323, 7963, 13903, 32911, 43801, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_79_181_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_199_0 : checkLeaf [103] true false no1030.weight [] true false true [11, 17, 19, 79, 199] 7 [1, 11, 17, 19, 79, 121, 187, 199, 209, 289, 323, 361, 869, 1331, 1343, 1501] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_199_1 : checkLeaf [] true true with1030.weight [43] true false true [11, 17, 19, 79, 199] 7 [1, 11, 17, 19, 79, 121, 187, 199, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_199_2 : checkLeaf [] true true with1030.weight [] true true true [11, 17, 19, 79, 199] 7 [1, 11, 17, 19, 79, 121, 187, 199, 209, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2189, 2299] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_199_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] true false true [11, 17, 19, 79, 199] 7 [1, 11, 17, 19, 79, 121, 187, 199, 209, 289, 323, 361] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_199_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 4597, 5323, 13903, 32911, 35023, 48157, 53503] true false true [11, 17, 19, 79, 199] 7 [1, 11, 17, 19, 79, 121, 187, 199, 209, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2189, 2299] = true :=
  by decide +kernel

private theorem p11_17_19_79_199 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 79, 199] 7 true true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_79_199_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_199_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_199_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_79_199_3⟩, [241, 967, 3343, 4597, 5323, 13903, 32911, 35023, 48157, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_79_199_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_211_0 : checkLeaf [103] true false no1030.weight [] true false true [11, 17, 19, 79, 211] 7 [1, 11, 17, 19, 79, 121, 187, 209, 211, 289, 323, 361, 869, 1331, 1343, 1501] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_211_1 : checkLeaf [] true true with1030.weight [43] true false true [11, 17, 19, 79, 211] 7 [1, 11, 17, 19, 79, 121, 187, 209, 211] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_211_2 : checkLeaf [] true true with1030.weight [] true true true [11, 17, 19, 79, 211] 7 [1, 11, 17, 19, 79, 121, 187, 209, 211, 289, 323, 361, 869, 1331, 1343, 1501] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_211_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] true false true [11, 17, 19, 79, 211] 7 [1, 11, 17, 19, 79, 121, 187, 209, 211, 289, 323, 361] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_211_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 4597, 5323, 9283, 13903, 32911, 51061, 53503] true false true [11, 17, 19, 79, 211] 7 [1, 11, 17, 19, 79, 121, 187, 209, 211, 289, 323, 361, 869, 1331, 1343, 1501] = true :=
  by decide +kernel

private theorem p11_17_19_79_211 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 79, 211] 7 true true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_79_211_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_211_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_211_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_79_211_3⟩, [241, 967, 3343, 4597, 5323, 9283, 13903, 32911, 51061, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_79_211_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_227_0 : checkLeaf [103] true false no1030.weight [] true false true [11, 17, 19, 79, 227] 7 [1, 11, 17, 19, 79, 121, 187, 209, 227, 289, 323, 361, 869] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_227_1 : checkLeaf [] true true with1030.weight [43] true false true [11, 17, 19, 79, 227] 7 [1, 11, 17, 19, 79, 121, 187, 209, 227] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_227_2 : checkLeaf [] true true with1030.weight [] true true true [11, 17, 19, 79, 227] 7 [1, 11, 17, 19, 79, 121, 187, 209, 227, 289, 323, 361, 869, 1331, 1343, 1501] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_227_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] true false true [11, 17, 19, 79, 227] 7 [1, 11, 17, 19, 79, 121, 187, 209, 227, 289, 323, 361] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_227_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 4597, 4993, 5323, 13903, 32911, 53503] true false true [11, 17, 19, 79, 227] 7 [1, 11, 17, 19, 79, 121, 187, 209, 227, 289, 323, 361, 869, 1331, 1343, 1501] = true :=
  by decide +kernel

private theorem p11_17_19_79_227 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 79, 227] 7 true true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_79_227_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_227_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_227_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_79_227_3⟩, [241, 967, 3343, 4597, 4993, 5323, 13903, 32911, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_79_227_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_229_0 : checkLeaf [103] true false no1030.weight [] true false true [11, 17, 19, 79, 229] 7 [1, 11, 17, 19, 79, 121, 187, 209, 229, 289, 323, 361, 869, 1331, 1343, 1501] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_229_1 : checkLeaf [] true true with1030.weight [43] true false true [11, 17, 19, 79, 229] 7 [1, 11, 17, 19, 79, 121, 187, 209, 229] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_229_2 : checkLeaf [] true true with1030.weight [] true true true [11, 17, 19, 79, 229] 7 [1, 11, 17, 19, 79, 121, 187, 209, 229, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 2519] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_229_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] true false true [11, 17, 19, 79, 229] 7 [1, 11, 17, 19, 79, 121, 187, 209, 229, 289, 323, 361] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_229_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 4597, 5323, 13903, 32911, 53503] true false true [11, 17, 19, 79, 229] 7 [1, 11, 17, 19, 79, 121, 187, 209, 229, 289, 323, 361, 869, 1331, 1343, 1501] = true :=
  by decide +kernel

private theorem p11_17_19_79_229 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 79, 229] 7 true true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_79_229_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_229_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_229_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_79_229_3⟩, [241, 967, 3343, 4597, 5323, 13903, 32911, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_79_229_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_307_0 : checkLeaf [103] true false no1030.weight [] true false true [11, 17, 19, 79, 307] 7 [1, 11, 17, 19, 79, 121, 187, 209, 289, 307, 323, 361, 869] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_307_1 : checkLeaf [] true true with1030.weight [43] true false true [11, 17, 19, 79, 307] 7 [1, 11, 17, 19, 79, 121, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_307_2 : checkLeaf [] true true with1030.weight [] true true true [11, 17, 19, 79, 307] 7 [1, 11, 17, 19, 79, 121, 187, 209, 289, 307, 323, 361, 869, 1331, 1343, 1501] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_307_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] true false true [11, 17, 19, 79, 307] 7 [1, 11, 17, 19, 79, 121, 187, 209, 289, 307, 323, 361] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_307_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 4597, 5323, 13903, 32911, 53503] true false true [11, 17, 19, 79, 307] 7 [1, 11, 17, 19, 79, 121, 187, 209, 289, 307, 323, 361, 869, 1331, 1343, 1501] = true :=
  by decide +kernel

private theorem p11_17_19_79_307 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 79, 307] 7 true true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_79_307_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_307_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_307_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_79_307_3⟩, [241, 967, 3343, 4597, 5323, 13903, 32911, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_79_307_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_331_0 : checkLeaf [103] true false no1030.weight [] true false true [11, 17, 19, 79, 331] 7 [1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 331, 361, 869, 1331, 1343, 1501] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_331_1 : checkLeaf [] true true with1030.weight [43] true false true [11, 17, 19, 79, 331] 7 [1, 11, 17, 19, 79, 121, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_331_2 : checkLeaf [] true true with1030.weight [] true true true [11, 17, 19, 79, 331] 7 [1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 331, 361, 869, 1331, 1343, 1501] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_331_3 : checkLeaf [] true true leaf610.weight [241, 967, 373] true false true [11, 17, 19, 79, 331] 7 [1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 331, 361] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_331_4 : checkLeaf [] true true leaf610.weight [241, 967, 3343, 4597, 5323, 13903, 14563, 32911, 53503] true false true [11, 17, 19, 79, 331] 7 [1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 331, 361, 869, 1331, 1343, 1501] = true :=
  by decide +kernel

private theorem p11_17_19_79_331 : Sharp [5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151] [11, 17, 19, 79, 331] 7 true true :=
  ⟨⟨no1030, valid_no1030, _, p11_17_19_79_331_0⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_331_1⟩, ⟨with1030, valid_with1030, _, p11_17_19_79_331_2⟩, ⟨leaf610, valid_leaf610, _, p11_17_19_79_331_3⟩, [241, 967, 3343, 4597, 5323, 13903, 14563, 32911, 53503], by decide, ⟨leaf610, valid_leaf610, _, p11_17_19_79_331_4⟩⟩

private def no1031 : Table :=
  (.node 18481 1000057491673 1000000000000
    (.node 2083 1000493381901 1000000000000
    (.node 907 1001138597193 1000000000000
    (.node 397 1002601399103 1000000000000
    (.node 163 1006938104219 1000000000000
    (.node 61 509273436271 500000000000
    (.node 31 105140322327 100000000000
    (.node 13 33724344401 31250000000
    (.node 7 61667372619 50000000000
    .tip .tip) .tip) (.node 43 51175232489 50000000000
    (.node 37 1041208731657 1000000000000
    .tip .tip) .tip)) (.node 127 1007907752241 1000000000000
    (.node 73 253452125469 250000000000
    (.node 67 507705154483 500000000000
    .tip .tip) .tip) (.node 157 10100463377 10000000000
    (.node 151 201387499659 200000000000
    .tip .tip) .tip))) (.node 283 1003628353177 1000000000000
    (.node 241 1004314560911 1000000000000
    (.node 211 503591562103 500000000000
    (.node 193 1005916680369 1000000000000
    .tip .tip) .tip) (.node 277 1003727069543 1000000000000
    (.node 271 1005783023907 1000000000000
    .tip .tip) .tip)) (.node 337 1004509595953 1000000000000
    (.node 331 1005396219973 1000000000000
    (.node 313 3136417623 3125000000
    .tip .tip) .tip) (.node 373 1002762765943 1000000000000
    (.node 367 502062289989 500000000000
    .tip .tip) .tip)))) (.node 631 62601716683 62500000000
    (.node 541 1002085292201 1000000000000
    (.node 463 100217762763 100000000000
    (.node 457 501132041349 500000000000
    (.node 421 250608065103 250000000000
    .tip .tip) .tip) (.node 523 1001993974049 1000000000000
    (.node 487 501059348589 500000000000
    .tip .tip) .tip)) (.node 577 10026090591 10000000000
    (.node 571 501047402529 500000000000
    (.node 547 1002776564789 1000000000000
    .tip .tip) .tip) (.node 613 250459180337 250000000000
    (.node 607 200499550899 200000000000
    .tip .tip) .tip))) (.node 757 125170564667 125000000000
    (.node 691 1002310485657 1000000000000
    (.node 673 1001537674071 1000000000000
    (.node 661 200473583621 200000000000
    .tip .tip) .tip) (.node 751 500750222877 500000000000
    (.node 733 40055839223 40000000000
    .tip .tip) .tip)) (.node 877 500858922749 500000000000
    (.node 823 50061126517 50000000000
    (.node 787 1001312500523 1000000000000
    .tip .tip) .tip) (.node 883 1001159442673 1000000000000
    .tip .tip))))) (.node 1471 1000698101049 1000000000000
    (.node 1201 1000860052481 1000000000000
    (.node 1087 250232624723 250000000000
    (.node 997 1001519544537 1000000000000
    (.node 991 500568180649 500000000000
    (.node 967 1001569035879 1000000000000
    .tip .tip) .tip) (.node 1051 1000989226803 1000000000000
    (.node 1033 50055406167 50000000000
    .tip .tip) .tip)) (.node 1123 160146147 160000000
    (.node 1117 125113143397 125000000000
    (.node 1093 500473340273 500000000000
    .tip .tip) .tip) (.node 1171 500642519241 500000000000
    (.node 1153 20017488827 20000000000
    .tip .tip) .tip))) (.node 1321 1000853767171 1000000000000
    (.node 1291 1000795262009 1000000000000
    (.node 1237 500608637653 500000000000
    (.node 1213 15638264211 15625000000
    .tip .tip) .tip) (.node 1303 1000798237729 1000000000000
    (.node 1297 2503014573 2500000000
    .tip .tip) .tip)) (.node 1423 1000791653519 1000000000000
    (.node 1381 1000862060099 1000000000000
    (.node 1327 500389193799 500000000000
    .tip .tip) .tip) (.node 1453 1000708656353 1000000000000
    (.node 1447 100070751703 100000000000
    .tip .tip) .tip)))) (.node 1783 62535331571 62500000000
    (.node 1657 250228134813 250000000000
    (.node 1597 125078752257 125000000000
    (.node 1543 1000731542841 1000000000000
    (.node 1531 500634220383 500000000000
    .tip .tip) .tip) (.node 1627 62557992611 62500000000
    (.node 1621 1000737541199 1000000000000
    .tip .tip) .tip)) (.node 1741 100059273307 100000000000
    (.node 1723 1000589029877 1000000000000
    (.node 1663 1000612383411 1000000000000
    .tip .tip) .tip) (.node 1753 100057693679 100000000000
    (.node 1747 1000591121791 1000000000000
    .tip .tip) .tip))) (.node 1951 125072583907 125000000000
    (.node 1867 1000838142063 1000000000000
    (.node 1831 1000558029089 1000000000000
    (.node 1801 1000661003181 1000000000000
    .tip .tip) .tip) (.node 1933 500267178561 500000000000
    (.node 1873 200120743269 200000000000
    .tip .tip) .tip)) (.node 2017 400205181 400000000
    (.node 2011 1000751996569 1000000000000
    (.node 1993 1000516017939 1000000000000
    .tip .tip) .tip) (.node 2053 25012277493 25000000000
    .tip .tip)))))) (.node 6793 500074441729 500000000000
    (.node 3253 1000313061209 1000000000000
    (.node 2347 1000430470267 1000000000000
    (.node 2221 1000704302489 1000000000000
    (.node 2143 500238902211 500000000000
    (.node 2137 1000731723641 1000000000000
    (.node 2131 200177581103 200000000000
    .tip .tip) .tip) (.node 2203 1000518166439 1000000000000
    (.node 2161 500240416771 500000000000
    .tip .tip) .tip)) (.node 2293 250112615521 250000000000
    (.node 2287 100044319763 100000000000
    (.node 2251 1000465285023 1000000000000
    .tip .tip) .tip) (.node 2341 1000430699711 1000000000000
    (.node 2311 500407514501 500000000000
    .tip .tip) .tip))) (.node 2473 1000408537603 1000000000000
    (.node 2383 200087386587 200000000000
    (.node 2377 1000425481057 1000000000000
    (.node 2371 20008637147 20000000000
    .tip .tip) .tip) (.node 2467 1000610716797 1000000000000
    (.node 2437 20008476887 20000000000
    .tip .tip) .tip)) (.node 2887 1000357778493 1000000000000
    (.node 2593 200086896837 200000000000
    (.node 2503 100045729019 100000000000
    .tip .tip) .tip) (.node 3061 1000614871287 1000000000000
    (.node 3001 1000375796531 1000000000000
    .tip .tip) .tip)))) (.node 4621 1000382150529 1000000000000
    (.node 4261 1000418445897 1000000000000
    (.node 3733 1000302361473 1000000000000
    (.node 3343 1000308975443 1000000000000
    (.node 3313 1000308852557 1000000000000
    .tip .tip) .tip) (.node 4231 1000421169899 1000000000000
    (.node 4021 25006365123 25000000000
    .tip .tip) .tip)) (.node 4441 250063485129 250000000000
    (.node 4327 250059106587 250000000000
    (.node 4273 500131827273 500000000000
    .tip .tip) .tip) (.node 4597 6251378059 6250000000
    (.node 4567 1000342891063 1000000000000
    .tip .tip) .tip))) (.node 5503 250046117627 250000000000
    (.node 4933 1000205282957 1000000000000
    (.node 4903 20004101309 20000000000
    (.node 4831 100031290949 100000000000
    .tip .tip) .tip) (.node 5323 125024550617 125000000000
    (.node 5167 500145666119 500000000000
    .tip .tip) .tip)) (.node 6121 1000288086547 1000000000000
    (.node 6007 500084331623 500000000000
    (.node 5737 100017809709 100000000000
    .tip .tip) .tip) (.node 6277 500121590233 500000000000
    .tip .tip))))) (.node 12007 500042142417 500000000000
    (.node 9613 250026862017 250000000000
    (.node 8521 125022964511 125000000000
    (.node 8191 1000186352567 1000000000000
    (.node 7927 125015893907 125000000000
    (.node 6991 100016115937 100000000000
    .tip .tip) .tip) (.node 8461 500092387741 500000000000
    (.node 8263 200027986733 200000000000
    .tip .tip) .tip)) (.node 9157 1000164500741 1000000000000
    (.node 9133 1000123901813 1000000000000
    (.node 8863 200023308103 200000000000
    .tip .tip) .tip) (.node 9343 200021677397 200000000000
    (.node 9241 250041427823 250000000000
    .tip .tip) .tip))) (.node 11047 25003446183 25000000000
    (.node 10333 1000097777413 1000000000000
    (.node 10111 500050856097 500000000000
    (.node 9661 1000105891089 1000000000000
    .tip .tip) .tip) (.node 10753 250023612631 250000000000
    (.node 10567 125012086463 125000000000
    .tip .tip) .tip)) (.node 11383 1000088850391 1000000000000
    (.node 11287 1000134916081 1000000000000
    (.node 11131 500045621527 500000000000
    .tip .tip) .tip) (.node 11551 1000091129459 1000000000000
    .tip .tip)))) (.node 15583 1000065175257 1000000000000
    (.node 12703 100008230011 100000000000
    (.node 12451 1000090487207 1000000000000
    (.node 12343 20001668013 20000000000
    (.node 12241 1000124694177 1000000000000
    .tip .tip) .tip) (.node 12553 1000083855333 1000000000000
    (.node 12511 1000084136841 1000000000000
    .tip .tip) .tip)) (.node 14173 250020395519 250000000000
    (.node 13903 1000075712837 1000000000000
    (.node 12967 250030140919 250000000000
    .tip .tip) .tip) (.node 14983 1000069776261 1000000000000
    (.node 14407 1000105697407 1000000000000
    .tip .tip) .tip))) (.node 17041 1000066351183 1000000000000
    (.node 16411 1000064142037 1000000000000
    (.node 16381 500032129753 500000000000
    (.node 15607 1000068078699 1000000000000
    .tip .tip) .tip) (.node 16927 1000059815723 1000000000000
    (.node 16921 1000066578273 1000000000000
    .tip .tip) .tip)) (.node 17623 250016052707 250000000000
    (.node 17467 250014491623 250000000000
    (.node 17203 1000065726351 1000000000000
    .tip .tip) .tip) (.node 18313 1000055288631 1000000000000
    .tip .tip))))))) (.node 99607 200002034311 200000000000
    (.node 49663 200004656399 200000000000
    (.node 29023 200007204329 200000000000
    (.node 23977 1000042613341 1000000000000
    (.node 21247 200009530763 200000000000
    (.node 20101 1000056045451 1000000000000
    (.node 20023 1000057746543 1000000000000
    (.node 18523 200011365703 200000000000
    .tip .tip) .tip) (.node 20743 1000048811677 1000000000000
    (.node 20107 250018933293 250000000000
    .tip .tip) .tip)) (.node 22573 250011578619 250000000000
    (.node 22093 500023660361 500000000000
    (.node 21487 1000047551551 1000000000000
    .tip .tip) .tip) (.node 23473 500021927599 500000000000
    (.node 23011 31252555369 31250000000
    .tip .tip) .tip))) (.node 25933 200008688297 200000000000
    (.node 24481 125005374749 125000000000
    (.node 24223 1000043455967 1000000000000
    (.node 24007 1000042560089 1000000000000
    .tip .tip) .tip) (.node 25183 50002089969 50000000000
    (.node 24547 500021642211 500000000000
    .tip .tip) .tip)) (.node 27967 6250352683 6250000000
    (.node 27763 50001895749 50000000000
    (.node 26227 500029851361 500000000000
    .tip .tip) .tip) (.node 28813 200007256837 200000000000
    (.node 28627 250008842181 250000000000
    .tip .tip) .tip)))) (.node 38851 500013454683 500000000000
    (.node 34183 500014809999 500000000000
    (.node 32251 1000031680873 1000000000000
    (.node 29863 500017235589 500000000000
    (.node 29611 100005171313 100000000000
    .tip .tip) .tip) (.node 33211 25000792383 25000000000
    (.node 32911 1000037981511 1000000000000
    .tip .tip) .tip)) (.node 35527 1000028759529 1000000000000
    (.node 34693 1000029184573 1000000000000
    (.node 34543 500016736463 500000000000
    .tip .tip) .tip) (.node 38431 1000027390207 1000000000000
    (.node 36277 62501744391 62500000000
    .tip .tip) .tip))) (.node 46093 31250765219 31250000000
    (.node 40213 200005199591 200000000000
    (.node 39937 1000037716131 1000000000000
    (.node 39877 125003173823 125000000000
    .tip .tip) .tip) (.node 46021 500019156333 500000000000
    (.node 42463 500012394707 500000000000
    .tip .tip) .tip)) (.node 49057 1000020652673 1000000000000
    (.node 48091 125003967303 125000000000
    (.node 47497 200006411959 200000000000
    .tip .tip) .tip) (.node 49411 62501432899 62500000000
    .tip .tip))))) (.node 73453 1000017017743 1000000000000
    (.node 55927 40000724629 40000000000
    (.node 53593 500009820617 500000000000
    (.node 50047 1000021230071 1000000000000
    (.node 49927 500010640549 500000000000
    (.node 49843 125002639871 125000000000
    .tip .tip) .tip) (.node 53503 8000169199 8000000000
    (.node 52453 1000021573253 1000000000000
    .tip .tip) .tip)) (.node 55711 1000018339997 1000000000000
    (.node 55213 1000020411059 1000000000000
    (.node 53617 1000018883941 1000000000000
    .tip .tip) .tip) (.node 55903 25000467531 25000000000
    (.node 55897 1000018278969 1000000000000
    .tip .tip) .tip))) (.node 63667 500008210339 500000000000
    (.node 57331 1000030754417 1000000000000
    (.node 57037 250006602133 250000000000
    (.node 55933 1000020672113 1000000000000
    .tip .tip) .tip) (.node 59263 1000017762053 1000000000000
    (.node 59221 100001794129 100000000000
    .tip .tip) .tip)) (.node 72031 1000021028679 1000000000000
    (.node 69151 1000018076449 1000000000000
    (.node 66103 200003781991 200000000000
    .tip .tip) .tip) (.node 73063 250003601797 250000000000
    .tip .tip)))) (.node 89821 500005859611 500000000000
    (.node 79873 125001584547 125000000000
    (.node 77983 250003374557 250000000000
    (.node 76603 1000016317953 1000000000000
    (.node 76471 50001062503 50000000000
    .tip .tip) .tip) (.node 79153 62500831169 62500000000
    (.node 78607 200002576107 200000000000
    .tip .tip) .tip)) (.node 87133 1000014345927 1000000000000
    (.node 84991 500006056007 500000000000
    (.node 80407 1000020209841 1000000000000
    .tip .tip) .tip) (.node 88747 250004289543 250000000000
    (.node 87691 12500178183 12500000000
    .tip .tip) .tip))) (.node 94621 1000013210633 1000000000000
    (.node 93103 1000013426027 1000000000000
    (.node 92383 50000569711 50000000000
    (.node 92041 200003316619 200000000000
    .tip .tip) .tip) (.node 94291 200002232731 200000000000
    (.node 94207 1000010747611 1000000000000
    .tip .tip) .tip)) (.node 95947 500005324499 500000000000
    (.node 95083 62500687199 62500000000
    (.node 94993 1000011005601 1000000000000
    .tip .tip) .tip) (.node 96181 250002736071 250000000000
    .tip .tip)))))) (.node 220447 1000006839813 1000000000000
    (.node 144847 20000144353 20000000000
    (.node 114661 500006655807 500000000000
    (.node 104911 250003593093 250000000000
    (.node 102763 50000494159 50000000000
    (.node 100927 500005263709 500000000000
    (.node 100003 500005263003 500000000000
    .tip .tip) .tip) (.node 104851 100001728657 100000000000
    (.node 104323 8000080721 8000000000
    .tip .tip) .tip)) (.node 113083 1000011053853 1000000000000
    (.node 111871 62500593597 62500000000
    (.node 107227 500004721293 500000000000
    .tip .tip) .tip) (.node 114073 1000008875897 1000000000000
    (.node 113383 200002204921 200000000000
    .tip .tip) .tip))) (.node 135367 250001869917 250000000000
    (.node 119851 1000010429639 1000000000000
    (.node 117163 62500540113 62500000000
    (.node 117127 500004361673 500000000000
    .tip .tip) .tip) (.node 131071 500004053149 500000000000
    (.node 127033 1000009839983 1000000000000
    .tip .tip) .tip)) (.node 140983 125000933297 125000000000
    (.node 137623 1000007596513 1000000000000
    (.node 136327 100000766873 100000000000
    .tip .tip) .tip) (.node 144253 62500438751 62500000000
    (.node 144061 250001786417 250000000000
    .tip .tip) .tip)))) (.node 184081 1000005718309 1000000000000
    (.node 160687 1000006506157 1000000000000
    (.node 147583 40000285299 40000000000
    (.node 145771 1000007009209 1000000000000
    (.node 145723 200001389623 200000000000
    .tip .tip) .tip) (.node 160183 1000007803587 1000000000000
    (.node 152941 10000081731 10000000000
    .tip .tip) .tip)) (.node 169783 20000147247 20000000000
    (.node 160813 125000971627 125000000000
    (.node 160807 1000006296369 1000000000000
    .tip .tip) .tip) (.node 177493 1000005890119 1000000000000
    (.node 176923 200001181819 200000000000
    .tip .tip) .tip))) (.node 208657 1000005092091 1000000000000
    (.node 194671 1000005457929 1000000000000
    (.node 190387 250001329529 250000000000
    (.node 184831 50000414231 50000000000
    .tip .tip) .tip) (.node 207463 1000004880389 1000000000000
    (.node 200191 40000324691 40000000000
    .tip .tip) .tip)) (.node 210403 1000005940987 1000000000000
    (.node 209821 250001210109 250000000000
    (.node 209701 31250242161 31250000000
    .tip .tip) .tip) (.node 211507 250001780383 250000000000
    .tip .tip))))) (.node 381937 250000684311 250000000000
    (.node 279751 125000558533 125000000000
    (.node 237157 1000004272099 1000000000000
    (.node 223681 31250147061 31250000000
    (.node 221203 40000226037 40000000000
    (.node 220543 62500296273 62500000000
    .tip .tip) .tip) (.node 229321 250001147553 250000000000
    (.node 228223 31250139067 31250000000
    .tip .tip) .tip)) (.node 262783 250001001427 250000000000
    (.node 258421 250000980143 250000000000
    (.node 241603 1000005173783 1000000000000
    .tip .tip) .tip) (.node 276343 1000004523369 1000000000000
    (.node 275263 200000764819 200000000000
    .tip .tip) .tip))) (.node 365293 1000003421913 1000000000000
    (.node 336793 500001855741 500000000000
    (.node 321631 200000777289 200000000000
    (.node 305761 500001737469 500000000000
    .tip .tip) .tip) (.node 361327 15625045209 15625000000
    (.node 341461 100000308273 100000000000
    .tip .tip) .tip)) (.node 369877 125000342397 125000000000
    (.node 369661 62500179641 62500000000
    (.node 368743 1000002791679 1000000000000
    .tip .tip) .tip) (.node 374203 200000550189 200000000000
    .tip .tip)))) (.node 423013 125000299193 125000000000
    (.node 400381 1000003122029 1000000000000
    (.node 392767 200000515573 200000000000
    (.node 389971 1000002699257 1000000000000
    (.node 383791 500001371361 500000000000
    .tip .tip) .tip) (.node 397303 125000393277 125000000000
    (.node 395287 1000002687921 1000000000000
    .tip .tip) .tip)) (.node 419401 1000002980443 1000000000000
    (.node 413071 1000002548307 1000000000000
    (.node 408271 500001530847 500000000000
    .tip .tip) .tip) (.node 422923 1000002955623 1000000000000
    (.node 419623 500001254259 500000000000
    .tip .tip) .tip))) (.node 440893 250000575891 250000000000
    (.node 432343 200000486943 200000000000
    (.node 428023 125000307411 125000000000
    (.node 425083 15625037217 15625000000
    .tip .tip) .tip) (.node 435247 1000002327777 1000000000000
    (.node 434383 1000002877647 1000000000000
    .tip .tip) .tip)) (.node 444883 100000280973 100000000000
    (.node 442243 500001413251 500000000000
    (.node 441703 50000114967 50000000000
    .tip .tip) .tip) (.node 447463 1000002793529 1000000000000
    .tip .tip))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem valid_no1031 : checkTable [5, 7, 13, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 89, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151] [103] true false false (limit no1031) no1031.keys no1031.weight = true :=
  by decide +kernel

private def with1031 : Table :=
  (.node 18523 200011365703 200000000000
    (.node 2083 1000493381901 1000000000000
    (.node 877 500858922749 500000000000
    (.node 367 502062289989 500000000000
    (.node 151 201387499659 200000000000
    (.node 61 509273436271 500000000000
    (.node 31 105140322327 100000000000
    (.node 13 1088707994157 1000000000000
    (.node 7 155529713451 125000000000
    .tip .tip) .tip) (.node 43 51175232489 50000000000
    (.node 37 1041208731657 1000000000000
    .tip .tip) .tip)) (.node 103 1010943137431 1000000000000
    (.node 73 253452125469 250000000000
    (.node 67 507705154483 500000000000
    .tip .tip) .tip) (.node 127 1007907752241 1000000000000
    .tip .tip))) (.node 271 1005783023907 1000000000000
    (.node 193 1005916680369 1000000000000
    (.node 163 1006938104219 1000000000000
    (.node 157 10100463377 10000000000
    .tip .tip) .tip) (.node 241 1004314560911 1000000000000
    (.node 211 503591562103 500000000000
    .tip .tip) .tip)) (.node 313 3136417623 3125000000
    (.node 283 1003628353177 1000000000000
    (.node 277 1003727069543 1000000000000
    .tip .tip) .tip) (.node 331 1005396219973 1000000000000
    .tip .tip)))) (.node 607 200499550899 200000000000
    (.node 487 501059348589 500000000000
    (.node 421 250608065103 250000000000
    (.node 397 1002601399103 1000000000000
    (.node 373 1002762765943 1000000000000
    .tip .tip) .tip) (.node 463 100217762763 100000000000
    (.node 457 501132041349 500000000000
    .tip .tip) .tip)) (.node 547 1002776564789 1000000000000
    (.node 541 1002085292201 1000000000000
    (.node 523 1001993974049 1000000000000
    .tip .tip) .tip) (.node 577 10026090591 10000000000
    .tip .tip))) (.node 733 40055839223 40000000000
    (.node 661 200473583621 200000000000
    (.node 631 62601716683 62500000000
    (.node 613 250459180337 250000000000
    .tip .tip) .tip) (.node 691 1002310485657 1000000000000
    (.node 673 1001537674071 1000000000000
    .tip .tip) .tip)) (.node 787 1001312500523 1000000000000
    (.node 757 125170564667 125000000000
    (.node 751 500750222877 500000000000
    .tip .tip) .tip) (.node 823 50061126517 50000000000
    .tip .tip))))) (.node 1447 100070751703 100000000000
    (.node 1171 500642519241 500000000000
    (.node 1051 1000989226803 1000000000000
    (.node 991 500568180649 500000000000
    (.node 967 1001569035879 1000000000000
    (.node 907 1001138597193 1000000000000
    .tip .tip) .tip) (.node 1033 50055406167 50000000000
    (.node 997 1001519544537 1000000000000
    .tip .tip) .tip)) (.node 1123 160146147 160000000
    (.node 1093 500473340273 500000000000
    (.node 1087 250232624723 250000000000
    .tip .tip) .tip) (.node 1153 20017488827 20000000000
    .tip .tip))) (.node 1303 1000798237729 1000000000000
    (.node 1237 500608637653 500000000000
    (.node 1213 15638264211 15625000000
    (.node 1201 1000860052481 1000000000000
    .tip .tip) .tip) (.node 1297 2503014573 2500000000
    (.node 1291 1000795262009 1000000000000
    .tip .tip) .tip)) (.node 1381 1000862060099 1000000000000
    (.node 1327 500389193799 500000000000
    (.node 1321 1000853767171 1000000000000
    .tip .tip) .tip) (.node 1423 1000791653519 1000000000000
    .tip .tip)))) (.node 1753 100057693679 100000000000
    (.node 1621 1000737541199 1000000000000
    (.node 1531 500634220383 500000000000
    (.node 1471 1000698101049 1000000000000
    (.node 1453 1000708656353 1000000000000
    .tip .tip) .tip) (.node 1597 125078752257 125000000000
    (.node 1543 1000731542841 1000000000000
    .tip .tip) .tip)) (.node 1723 1000589029877 1000000000000
    (.node 1657 250228134813 250000000000
    (.node 1627 62557992611 62500000000
    .tip .tip) .tip) (.node 1747 1000591121791 1000000000000
    .tip .tip))) (.node 1933 500267178561 500000000000
    (.node 1831 1000558029089 1000000000000
    (.node 1801 1000661003181 1000000000000
    (.node 1783 62535331571 62500000000
    .tip .tip) .tip) (.node 1873 200120743269 200000000000
    (.node 1867 1000838142063 1000000000000
    .tip .tip) .tip)) (.node 2011 1000751996569 1000000000000
    (.node 1993 1000516017939 1000000000000
    (.node 1951 125072583907 125000000000
    .tip .tip) .tip) (.node 2017 400205181 400000000
    .tip .tip)))))) (.node 6991 100016115937 100000000000
    (.node 3253 1000313061209 1000000000000
    (.node 2371 20008637147 20000000000
    (.node 2251 1000465285023 1000000000000
    (.node 2161 500240416771 500000000000
    (.node 2143 500238902211 500000000000
    (.node 2137 1000731723641 1000000000000
    .tip .tip) .tip) (.node 2221 1000704302489 1000000000000
    (.node 2203 1000518166439 1000000000000
    .tip .tip) .tip)) (.node 2341 1000430699711 1000000000000
    (.node 2311 500407514501 500000000000
    (.node 2293 250112615521 250000000000
    .tip .tip) .tip) (.node 2347 1000430470267 1000000000000
    .tip .tip))) (.node 2503 100045729019 100000000000
    (.node 2437 20008476887 20000000000
    (.node 2383 200087386587 200000000000
    (.node 2377 1000425481057 1000000000000
    .tip .tip) .tip) (.node 2473 1000408537603 1000000000000
    (.node 2467 1000610716797 1000000000000
    .tip .tip) .tip)) (.node 3001 1000375796531 1000000000000
    (.node 2887 1000357778493 1000000000000
    (.node 2593 200086896837 200000000000
    .tip .tip) .tip) (.node 3061 1000614871287 1000000000000
    .tip .tip)))) (.node 4831 100031290949 100000000000
    (.node 4273 500131827273 500000000000
    (.node 3733 1000302361473 1000000000000
    (.node 3343 1000308975443 1000000000000
    (.node 3313 1000308852557 1000000000000
    .tip .tip) .tip) (.node 4231 1000421169899 1000000000000
    (.node 4021 25006365123 25000000000
    .tip .tip) .tip)) (.node 4597 6251378059 6250000000
    (.node 4441 250063485129 250000000000
    (.node 4327 250059106587 250000000000
    .tip .tip) .tip) (.node 4621 1000382150529 1000000000000
    .tip .tip))) (.node 5737 100017809709 100000000000
    (.node 5167 500145666119 500000000000
    (.node 4933 1000205282957 1000000000000
    (.node 4903 20004101309 20000000000
    .tip .tip) .tip) (.node 5503 250046117627 250000000000
    (.node 5323 125024550617 125000000000
    .tip .tip) .tip)) (.node 6277 500121590233 500000000000
    (.node 6121 1000288086547 1000000000000
    (.node 6007 500084331623 500000000000
    .tip .tip) .tip) (.node 6793 500074441729 500000000000
    .tip .tip))))) (.node 12343 20001668013 20000000000
    (.node 10111 500050856097 500000000000
    (.node 9157 1000164500741 1000000000000
    (.node 8263 200027986733 200000000000
    (.node 8191 1000186352567 1000000000000
    (.node 7927 125015893907 125000000000
    .tip .tip) .tip) (.node 8863 200023308103 200000000000
    (.node 8461 500092387741 500000000000
    .tip .tip) .tip)) (.node 9613 250026862017 250000000000
    (.node 9343 200021677397 200000000000
    (.node 9241 250041427823 250000000000
    .tip .tip) .tip) (.node 9661 1000105891089 1000000000000
    .tip .tip))) (.node 11287 1000134916081 1000000000000
    (.node 10753 250023612631 250000000000
    (.node 10567 125012086463 125000000000
    (.node 10333 1000097777413 1000000000000
    .tip .tip) .tip) (.node 11131 500045621527 500000000000
    (.node 11047 25003446183 25000000000
    .tip .tip) .tip)) (.node 12007 500042142417 500000000000
    (.node 11551 1000091129459 1000000000000
    (.node 11383 1000088850391 1000000000000
    .tip .tip) .tip) (.node 12241 1000124694177 1000000000000
    .tip .tip)))) (.node 15607 1000068078699 1000000000000
    (.node 13903 1000075712837 1000000000000
    (.node 12553 1000083855333 1000000000000
    (.node 12511 1000084136841 1000000000000
    (.node 12451 1000090487207 1000000000000
    .tip .tip) .tip) (.node 12967 250030140919 250000000000
    (.node 12703 100008230011 100000000000
    .tip .tip) .tip)) (.node 14983 1000069776261 1000000000000
    (.node 14407 1000105697407 1000000000000
    (.node 14173 250020395519 250000000000
    .tip .tip) .tip) (.node 15583 1000065175257 1000000000000
    .tip .tip))) (.node 17203 1000065726351 1000000000000
    (.node 16921 1000066578273 1000000000000
    (.node 16411 1000064142037 1000000000000
    (.node 16381 500032129753 500000000000
    .tip .tip) .tip) (.node 16927 1000059815723 1000000000000
    .tip .tip)) (.node 18313 1000055288631 1000000000000
    (.node 17623 250016052707 250000000000
    (.node 17467 250014491623 250000000000
    .tip .tip) .tip) (.node 18481 1000057491673 1000000000000
    .tip .tip))))))) (.node 96181 250002736071 250000000000
    (.node 49411 62501432899 62500000000
    (.node 28813 200007256837 200000000000
    (.node 23977 1000042613341 1000000000000
    (.node 21487 1000047551551 1000000000000
    (.node 20107 250018933293 250000000000
    (.node 20101 1000056045451 1000000000000
    (.node 20023 1000057746543 1000000000000
    .tip .tip) .tip) (.node 21247 200009530763 200000000000
    (.node 20743 1000048811677 1000000000000
    .tip .tip) .tip)) (.node 23011 31252555369 31250000000
    (.node 22573 250011578619 250000000000
    (.node 22093 500023660361 500000000000
    .tip .tip) .tip) (.node 23473 500021927599 500000000000
    .tip .tip))) (.node 25933 200008688297 200000000000
    (.node 24481 125005374749 125000000000
    (.node 24223 1000043455967 1000000000000
    (.node 24007 1000042560089 1000000000000
    .tip .tip) .tip) (.node 25183 50002089969 50000000000
    (.node 24547 500021642211 500000000000
    .tip .tip) .tip)) (.node 27967 6250352683 6250000000
    (.node 27763 50001895749 50000000000
    (.node 26227 500029851361 500000000000
    .tip .tip) .tip) (.node 28627 250008842181 250000000000
    .tip .tip)))) (.node 36277 62501744391 62500000000
    (.node 33211 25000792383 25000000000
    (.node 29863 500017235589 500000000000
    (.node 29611 100005171313 100000000000
    (.node 29023 200007204329 200000000000
    .tip .tip) .tip) (.node 32911 1000037981511 1000000000000
    (.node 32251 1000031680873 1000000000000
    .tip .tip) .tip)) (.node 34693 1000029184573 1000000000000
    (.node 34543 500016736463 500000000000
    (.node 34183 500014809999 500000000000
    .tip .tip) .tip) (.node 35527 1000028759529 1000000000000
    .tip .tip))) (.node 46021 500019156333 500000000000
    (.node 39937 1000037716131 1000000000000
    (.node 39877 125003173823 125000000000
    (.node 38431 1000027390207 1000000000000
    .tip .tip) .tip) (.node 42463 500012394707 500000000000
    (.node 40213 200005199591 200000000000
    .tip .tip) .tip)) (.node 48091 125003967303 125000000000
    (.node 47497 200006411959 200000000000
    (.node 46093 31250765219 31250000000
    .tip .tip) .tip) (.node 49057 1000020652673 1000000000000
    .tip .tip))))) (.node 73453 1000017017743 1000000000000
    (.node 55903 25000467531 25000000000
    (.node 53503 8000169199 8000000000
    (.node 49927 500010640549 500000000000
    (.node 49843 125002639871 125000000000
    (.node 49663 200004656399 200000000000
    .tip .tip) .tip) (.node 52453 1000021573253 1000000000000
    (.node 50047 1000021230071 1000000000000
    .tip .tip) .tip)) (.node 55213 1000020411059 1000000000000
    (.node 53617 1000018883941 1000000000000
    (.node 53593 500009820617 500000000000
    .tip .tip) .tip) (.node 55897 1000018278969 1000000000000
    .tip .tip))) (.node 59263 1000017762053 1000000000000
    (.node 57037 250006602133 250000000000
    (.node 55933 1000020672113 1000000000000
    (.node 55927 40000724629 40000000000
    .tip .tip) .tip) (.node 59221 100001794129 100000000000
    (.node 57331 1000030754417 1000000000000
    .tip .tip) .tip)) (.node 69151 1000018076449 1000000000000
    (.node 66103 200003781991 200000000000
    (.node 63667 500008210339 500000000000
    .tip .tip) .tip) (.node 72031 1000021028679 1000000000000
    .tip .tip)))) (.node 89821 500005859611 500000000000
    (.node 80407 1000020209841 1000000000000
    (.node 78607 200002576107 200000000000
    (.node 77983 250003374557 250000000000
    (.node 76471 50001062503 50000000000
    .tip .tip) .tip) (.node 79873 125001584547 125000000000
    (.node 79153 62500831169 62500000000
    .tip .tip) .tip)) (.node 87691 12500178183 12500000000
    (.node 87133 1000014345927 1000000000000
    (.node 84991 500006056007 500000000000
    .tip .tip) .tip) (.node 88747 250004289543 250000000000
    .tip .tip))) (.node 94291 200002232731 200000000000
    (.node 93103 1000013426027 1000000000000
    (.node 92383 50000569711 50000000000
    (.node 92041 200003316619 200000000000
    .tip .tip) .tip) (.node 94207 1000010747611 1000000000000
    .tip .tip)) (.node 95083 62500687199 62500000000
    (.node 94993 1000011005601 1000000000000
    (.node 94621 1000013210633 1000000000000
    .tip .tip) .tip) (.node 95947 500005324499 500000000000
    .tip .tip)))))) (.node 220543 62500296273 62500000000
    (.node 144847 20000144353 20000000000
    (.node 114661 500006655807 500000000000
    (.node 104911 250003593093 250000000000
    (.node 100927 500005263709 500000000000
    (.node 100003 500005263003 500000000000
    (.node 99607 200002034311 200000000000
    .tip .tip) .tip) (.node 104851 100001728657 100000000000
    (.node 104323 8000080721 8000000000
    .tip .tip) .tip)) (.node 113383 200002204921 200000000000
    (.node 111871 62500593597 62500000000
    (.node 107227 500004721293 500000000000
    .tip .tip) .tip) (.node 114073 1000008875897 1000000000000
    .tip .tip))) (.node 135367 250001869917 250000000000
    (.node 119851 1000010429639 1000000000000
    (.node 117163 62500540113 62500000000
    (.node 117127 500004361673 500000000000
    .tip .tip) .tip) (.node 131071 500004053149 500000000000
    (.node 127033 1000009839983 1000000000000
    .tip .tip) .tip)) (.node 144061 250001786417 250000000000
    (.node 140983 125000933297 125000000000
    (.node 137623 1000007596513 1000000000000
    .tip .tip) .tip) (.node 144253 62500438751 62500000000
    .tip .tip)))) (.node 184081 1000005718309 1000000000000
    (.node 160687 1000006506157 1000000000000
    (.node 147583 40000285299 40000000000
    (.node 145771 1000007009209 1000000000000
    (.node 145723 200001389623 200000000000
    .tip .tip) .tip) (.node 160183 1000007803587 1000000000000
    (.node 152941 10000081731 10000000000
    .tip .tip) .tip)) (.node 176923 200001181819 200000000000
    (.node 160813 125000971627 125000000000
    (.node 160807 1000006296369 1000000000000
    .tip .tip) .tip) (.node 177493 1000005890119 1000000000000
    .tip .tip))) (.node 208657 1000005092091 1000000000000
    (.node 194671 1000005457929 1000000000000
    (.node 190387 250001329529 250000000000
    (.node 184831 50000414231 50000000000
    .tip .tip) .tip) (.node 207463 1000004880389 1000000000000
    (.node 200191 40000324691 40000000000
    .tip .tip) .tip)) (.node 211507 250001780383 250000000000
    (.node 209821 250001210109 250000000000
    (.node 209701 31250242161 31250000000
    .tip .tip) .tip) (.node 220447 1000006839813 1000000000000
    .tip .tip))))) (.node 389971 1000002699257 1000000000000
    (.node 305761 500001737469 500000000000
    (.node 241603 1000005173783 1000000000000
    (.node 228223 31250139067 31250000000
    (.node 223681 31250147061 31250000000
    (.node 221203 40000226037 40000000000
    .tip .tip) .tip) (.node 237157 1000004272099 1000000000000
    (.node 229321 250001147553 250000000000
    .tip .tip) .tip)) (.node 276343 1000004523369 1000000000000
    (.node 275263 200000764819 200000000000
    (.node 258421 250000980143 250000000000
    .tip .tip) .tip) (.node 279751 125000558533 125000000000
    .tip .tip))) (.node 369661 62500179641 62500000000
    (.node 341461 100000308273 100000000000
    (.node 336793 500001855741 500000000000
    (.node 321631 200000777289 200000000000
    .tip .tip) .tip) (.node 368743 1000002791679 1000000000000
    (.node 365293 1000003421913 1000000000000
    .tip .tip) .tip)) (.node 381937 250000684311 250000000000
    (.node 374203 200000550189 200000000000
    (.node 369877 125000342397 125000000000
    .tip .tip) .tip) (.node 383791 500001371361 500000000000
    .tip .tip)))) (.node 425083 15625037217 15625000000
    (.node 413071 1000002548307 1000000000000
    (.node 397303 125000393277 125000000000
    (.node 395287 1000002687921 1000000000000
    (.node 392767 200000515573 200000000000
    .tip .tip) .tip) (.node 408271 500001530847 500000000000
    (.node 400381 1000003122029 1000000000000
    .tip .tip) .tip)) (.node 422923 1000002955623 1000000000000
    (.node 419623 500001254259 500000000000
    (.node 419401 1000002980443 1000000000000
    .tip .tip) .tip) (.node 423013 125000299193 125000000000
    .tip .tip))) (.node 440893 250000575891 250000000000
    (.node 434383 1000002877647 1000000000000
    (.node 432343 200000486943 200000000000
    (.node 428023 125000307411 125000000000
    .tip .tip) .tip) (.node 435247 1000002327777 1000000000000
    .tip .tip)) (.node 444883 100000280973 100000000000
    (.node 442243 500001413251 500000000000
    (.node 441703 50000114967 50000000000
    .tip .tip) .tip) (.node 447463 1000002793529 1000000000000
    .tip .tip))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem valid_with1031 : checkTable [5, 7, 13, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 89, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151] [] true true false (limit with1031) with1031.keys with1031.weight = true :=
  by decide +kernel

private def leaf611 : Table :=
  (.node 18523 200011365703 200000000000
    (.node 2083 1000493381901 1000000000000
    (.node 877 500858922749 500000000000
    (.node 367 502062289989 500000000000
    (.node 151 201387499659 200000000000
    (.node 61 62 61
    (.node 31 1049180327869 1000000000000
    (.node 13 1088707994157 1000000000000
    (.node 7 155529713451 125000000000
    .tip .tip) .tip) (.node 43 51175232489 50000000000
    (.node 37 1041208731657 1000000000000
    .tip .tip) .tip)) (.node 103 1010943137431 1000000000000
    (.node 73 253452125469 250000000000
    (.node 67 507705154483 500000000000
    .tip .tip) .tip) (.node 127 1007907752241 1000000000000
    .tip .tip))) (.node 271 1005783023907 1000000000000
    (.node 193 1005916680369 1000000000000
    (.node 163 1006938104219 1000000000000
    (.node 157 10100463377 10000000000
    .tip .tip) .tip) (.node 241 1004314560911 1000000000000
    (.node 211 503591562103 500000000000
    .tip .tip) .tip)) (.node 313 3136417623 3125000000
    (.node 283 1003628353177 1000000000000
    (.node 277 1003727069543 1000000000000
    .tip .tip) .tip) (.node 331 1005396219973 1000000000000
    .tip .tip)))) (.node 607 200499550899 200000000000
    (.node 487 501059348589 500000000000
    (.node 421 250608065103 250000000000
    (.node 397 1002601399103 1000000000000
    (.node 373 1002762765943 1000000000000
    .tip .tip) .tip) (.node 463 100217762763 100000000000
    (.node 457 501132041349 500000000000
    .tip .tip) .tip)) (.node 547 1002776564789 1000000000000
    (.node 541 1002085292201 1000000000000
    (.node 523 1001993974049 1000000000000
    .tip .tip) .tip) (.node 577 10026090591 10000000000
    .tip .tip))) (.node 733 40055839223 40000000000
    (.node 661 200473583621 200000000000
    (.node 631 62601716683 62500000000
    (.node 613 250459180337 250000000000
    .tip .tip) .tip) (.node 691 1002310485657 1000000000000
    (.node 673 1001537674071 1000000000000
    .tip .tip) .tip)) (.node 787 1001312500523 1000000000000
    (.node 757 125170564667 125000000000
    (.node 751 500750222877 500000000000
    .tip .tip) .tip) (.node 823 50061126517 50000000000
    .tip .tip))))) (.node 1447 100070751703 100000000000
    (.node 1171 500642519241 500000000000
    (.node 1051 1000989226803 1000000000000
    (.node 991 500568180649 500000000000
    (.node 967 1001569035879 1000000000000
    (.node 907 1001138597193 1000000000000
    .tip .tip) .tip) (.node 1033 50055406167 50000000000
    (.node 997 1001519544537 1000000000000
    .tip .tip) .tip)) (.node 1123 160146147 160000000
    (.node 1093 500473340273 500000000000
    (.node 1087 250232624723 250000000000
    .tip .tip) .tip) (.node 1153 20017488827 20000000000
    .tip .tip))) (.node 1303 1000798237729 1000000000000
    (.node 1237 500608637653 500000000000
    (.node 1213 15638264211 15625000000
    (.node 1201 1000860052481 1000000000000
    .tip .tip) .tip) (.node 1297 2503014573 2500000000
    (.node 1291 1000795262009 1000000000000
    .tip .tip) .tip)) (.node 1381 1000862060099 1000000000000
    (.node 1327 500389193799 500000000000
    (.node 1321 1000853767171 1000000000000
    .tip .tip) .tip) (.node 1423 1000791653519 1000000000000
    .tip .tip)))) (.node 1753 100057693679 100000000000
    (.node 1621 1000737541199 1000000000000
    (.node 1531 500634220383 500000000000
    (.node 1471 1000698101049 1000000000000
    (.node 1453 1000708656353 1000000000000
    .tip .tip) .tip) (.node 1597 125078752257 125000000000
    (.node 1543 1000731542841 1000000000000
    .tip .tip) .tip)) (.node 1723 1000589029877 1000000000000
    (.node 1657 250228134813 250000000000
    (.node 1627 62557992611 62500000000
    .tip .tip) .tip) (.node 1747 1000591121791 1000000000000
    .tip .tip))) (.node 1933 500267178561 500000000000
    (.node 1831 1000558029089 1000000000000
    (.node 1801 1000661003181 1000000000000
    (.node 1783 62535331571 62500000000
    .tip .tip) .tip) (.node 1873 200120743269 200000000000
    (.node 1867 1000838142063 1000000000000
    .tip .tip) .tip)) (.node 2011 1000751996569 1000000000000
    (.node 1993 1000516017939 1000000000000
    (.node 1951 125072583907 125000000000
    .tip .tip) .tip) (.node 2017 400205181 400000000
    .tip .tip)))))) (.node 6991 100016115937 100000000000
    (.node 3253 1000313061209 1000000000000
    (.node 2371 20008637147 20000000000
    (.node 2251 1000465285023 1000000000000
    (.node 2161 500240416771 500000000000
    (.node 2143 500238902211 500000000000
    (.node 2137 1000731723641 1000000000000
    .tip .tip) .tip) (.node 2221 1000704302489 1000000000000
    (.node 2203 1000518166439 1000000000000
    .tip .tip) .tip)) (.node 2341 1000430699711 1000000000000
    (.node 2311 500407514501 500000000000
    (.node 2293 250112615521 250000000000
    .tip .tip) .tip) (.node 2347 1000430470267 1000000000000
    .tip .tip))) (.node 2503 100045729019 100000000000
    (.node 2437 20008476887 20000000000
    (.node 2383 200087386587 200000000000
    (.node 2377 1000425481057 1000000000000
    .tip .tip) .tip) (.node 2473 1000408537603 1000000000000
    (.node 2467 1000610716797 1000000000000
    .tip .tip) .tip)) (.node 3001 1000375796531 1000000000000
    (.node 2887 1000357778493 1000000000000
    (.node 2593 200086896837 200000000000
    .tip .tip) .tip) (.node 3061 1000614871287 1000000000000
    .tip .tip)))) (.node 4831 100031290949 100000000000
    (.node 4273 500131827273 500000000000
    (.node 3733 1000302361473 1000000000000
    (.node 3343 1000308975443 1000000000000
    (.node 3313 1000308852557 1000000000000
    .tip .tip) .tip) (.node 4231 1000421169899 1000000000000
    (.node 4021 25006365123 25000000000
    .tip .tip) .tip)) (.node 4597 6251378059 6250000000
    (.node 4441 250063485129 250000000000
    (.node 4327 250059106587 250000000000
    .tip .tip) .tip) (.node 4621 1000382150529 1000000000000
    .tip .tip))) (.node 5737 100017809709 100000000000
    (.node 5167 500145666119 500000000000
    (.node 4933 1000205282957 1000000000000
    (.node 4903 20004101309 20000000000
    .tip .tip) .tip) (.node 5503 250046117627 250000000000
    (.node 5323 125024550617 125000000000
    .tip .tip) .tip)) (.node 6277 500121590233 500000000000
    (.node 6121 1000288086547 1000000000000
    (.node 6007 500084331623 500000000000
    .tip .tip) .tip) (.node 6793 500074441729 500000000000
    .tip .tip))))) (.node 12343 20001668013 20000000000
    (.node 10111 500050856097 500000000000
    (.node 9157 1000164500741 1000000000000
    (.node 8263 200027986733 200000000000
    (.node 8191 1000186352567 1000000000000
    (.node 7927 125015893907 125000000000
    .tip .tip) .tip) (.node 8863 200023308103 200000000000
    (.node 8461 500092387741 500000000000
    .tip .tip) .tip)) (.node 9613 250026862017 250000000000
    (.node 9343 200021677397 200000000000
    (.node 9241 250041427823 250000000000
    .tip .tip) .tip) (.node 9661 1000105891089 1000000000000
    .tip .tip))) (.node 11287 1000134916081 1000000000000
    (.node 10753 250023612631 250000000000
    (.node 10567 125012086463 125000000000
    (.node 10333 1000097777413 1000000000000
    .tip .tip) .tip) (.node 11131 500045621527 500000000000
    (.node 11047 25003446183 25000000000
    .tip .tip) .tip)) (.node 12007 500042142417 500000000000
    (.node 11551 1000091129459 1000000000000
    (.node 11383 1000088850391 1000000000000
    .tip .tip) .tip) (.node 12241 1000124694177 1000000000000
    .tip .tip)))) (.node 15607 1000068078699 1000000000000
    (.node 13903 1000075712837 1000000000000
    (.node 12553 1000083855333 1000000000000
    (.node 12511 1000084136841 1000000000000
    (.node 12451 1000090487207 1000000000000
    .tip .tip) .tip) (.node 12967 250030140919 250000000000
    (.node 12703 100008230011 100000000000
    .tip .tip) .tip)) (.node 14983 1000069776261 1000000000000
    (.node 14407 1000105697407 1000000000000
    (.node 14173 250020395519 250000000000
    .tip .tip) .tip) (.node 15583 1000065175257 1000000000000
    .tip .tip))) (.node 17203 1000065726351 1000000000000
    (.node 16921 1000066578273 1000000000000
    (.node 16411 1000064142037 1000000000000
    (.node 16381 500032129753 500000000000
    .tip .tip) .tip) (.node 16927 1000059815723 1000000000000
    .tip .tip)) (.node 18313 1000055288631 1000000000000
    (.node 17623 250016052707 250000000000
    (.node 17467 250014491623 250000000000
    .tip .tip) .tip) (.node 18481 1000057491673 1000000000000
    .tip .tip))))))) (.node 96181 250002736071 250000000000
    (.node 49411 62501432899 62500000000
    (.node 28813 200007256837 200000000000
    (.node 23977 1000042613341 1000000000000
    (.node 21487 1000047551551 1000000000000
    (.node 20107 250018933293 250000000000
    (.node 20101 1000056045451 1000000000000
    (.node 20023 1000057746543 1000000000000
    .tip .tip) .tip) (.node 21247 200009530763 200000000000
    (.node 20743 1000048811677 1000000000000
    .tip .tip) .tip)) (.node 23011 31252555369 31250000000
    (.node 22573 250011578619 250000000000
    (.node 22093 500023660361 500000000000
    .tip .tip) .tip) (.node 23473 500021927599 500000000000
    .tip .tip))) (.node 25933 200008688297 200000000000
    (.node 24481 125005374749 125000000000
    (.node 24223 1000043455967 1000000000000
    (.node 24007 1000042560089 1000000000000
    .tip .tip) .tip) (.node 25183 50002089969 50000000000
    (.node 24547 500021642211 500000000000
    .tip .tip) .tip)) (.node 27967 6250352683 6250000000
    (.node 27763 50001895749 50000000000
    (.node 26227 500029851361 500000000000
    .tip .tip) .tip) (.node 28627 250008842181 250000000000
    .tip .tip)))) (.node 36277 62501744391 62500000000
    (.node 33211 25000792383 25000000000
    (.node 29863 500017235589 500000000000
    (.node 29611 100005171313 100000000000
    (.node 29023 200007204329 200000000000
    .tip .tip) .tip) (.node 32911 1000037981511 1000000000000
    (.node 32251 1000031680873 1000000000000
    .tip .tip) .tip)) (.node 34693 1000029184573 1000000000000
    (.node 34543 500016736463 500000000000
    (.node 34183 500014809999 500000000000
    .tip .tip) .tip) (.node 35527 1000028759529 1000000000000
    .tip .tip))) (.node 46021 500019156333 500000000000
    (.node 39937 1000037716131 1000000000000
    (.node 39877 125003173823 125000000000
    (.node 38431 1000027390207 1000000000000
    .tip .tip) .tip) (.node 42463 500012394707 500000000000
    (.node 40213 200005199591 200000000000
    .tip .tip) .tip)) (.node 48091 125003967303 125000000000
    (.node 47497 200006411959 200000000000
    (.node 46093 31250765219 31250000000
    .tip .tip) .tip) (.node 49057 1000020652673 1000000000000
    .tip .tip))))) (.node 73453 1000017017743 1000000000000
    (.node 55903 25000467531 25000000000
    (.node 53503 8000169199 8000000000
    (.node 49927 500010640549 500000000000
    (.node 49843 125002639871 125000000000
    (.node 49663 200004656399 200000000000
    .tip .tip) .tip) (.node 52453 1000021573253 1000000000000
    (.node 50047 1000021230071 1000000000000
    .tip .tip) .tip)) (.node 55213 1000020411059 1000000000000
    (.node 53617 1000018883941 1000000000000
    (.node 53593 500009820617 500000000000
    .tip .tip) .tip) (.node 55897 1000018278969 1000000000000
    .tip .tip))) (.node 59263 1000017762053 1000000000000
    (.node 57037 250006602133 250000000000
    (.node 55933 1000020672113 1000000000000
    (.node 55927 40000724629 40000000000
    .tip .tip) .tip) (.node 59221 100001794129 100000000000
    (.node 57331 1000030754417 1000000000000
    .tip .tip) .tip)) (.node 69151 1000018076449 1000000000000
    (.node 66103 200003781991 200000000000
    (.node 63667 500008210339 500000000000
    .tip .tip) .tip) (.node 72031 1000021028679 1000000000000
    .tip .tip)))) (.node 89821 500005859611 500000000000
    (.node 80407 1000020209841 1000000000000
    (.node 78607 200002576107 200000000000
    (.node 77983 250003374557 250000000000
    (.node 76471 50001062503 50000000000
    .tip .tip) .tip) (.node 79873 125001584547 125000000000
    (.node 79153 62500831169 62500000000
    .tip .tip) .tip)) (.node 87691 12500178183 12500000000
    (.node 87133 1000014345927 1000000000000
    (.node 84991 500006056007 500000000000
    .tip .tip) .tip) (.node 88747 250004289543 250000000000
    .tip .tip))) (.node 94291 200002232731 200000000000
    (.node 93103 1000013426027 1000000000000
    (.node 92383 50000569711 50000000000
    (.node 92041 200003316619 200000000000
    .tip .tip) .tip) (.node 94207 1000010747611 1000000000000
    .tip .tip)) (.node 95083 62500687199 62500000000
    (.node 94993 1000011005601 1000000000000
    (.node 94621 1000013210633 1000000000000
    .tip .tip) .tip) (.node 95947 500005324499 500000000000
    .tip .tip)))))) (.node 220543 62500296273 62500000000
    (.node 144847 20000144353 20000000000
    (.node 114661 500006655807 500000000000
    (.node 104911 250003593093 250000000000
    (.node 100927 500005263709 500000000000
    (.node 100003 500005263003 500000000000
    (.node 99607 200002034311 200000000000
    .tip .tip) .tip) (.node 104851 100001728657 100000000000
    (.node 104323 8000080721 8000000000
    .tip .tip) .tip)) (.node 113383 200002204921 200000000000
    (.node 111871 62500593597 62500000000
    (.node 107227 500004721293 500000000000
    .tip .tip) .tip) (.node 114073 1000008875897 1000000000000
    .tip .tip))) (.node 135367 250001869917 250000000000
    (.node 119851 1000010429639 1000000000000
    (.node 117163 62500540113 62500000000
    (.node 117127 500004361673 500000000000
    .tip .tip) .tip) (.node 131071 500004053149 500000000000
    (.node 127033 1000009839983 1000000000000
    .tip .tip) .tip)) (.node 144061 250001786417 250000000000
    (.node 140983 125000933297 125000000000
    (.node 137623 1000007596513 1000000000000
    .tip .tip) .tip) (.node 144253 62500438751 62500000000
    .tip .tip)))) (.node 184081 1000005718309 1000000000000
    (.node 160687 1000006506157 1000000000000
    (.node 147583 40000285299 40000000000
    (.node 145771 1000007009209 1000000000000
    (.node 145723 200001389623 200000000000
    .tip .tip) .tip) (.node 160183 1000007803587 1000000000000
    (.node 152941 10000081731 10000000000
    .tip .tip) .tip)) (.node 176923 200001181819 200000000000
    (.node 160813 125000971627 125000000000
    (.node 160807 1000006296369 1000000000000
    .tip .tip) .tip) (.node 177493 1000005890119 1000000000000
    .tip .tip))) (.node 208657 1000005092091 1000000000000
    (.node 194671 1000005457929 1000000000000
    (.node 190387 250001329529 250000000000
    (.node 184831 50000414231 50000000000
    .tip .tip) .tip) (.node 207463 1000004880389 1000000000000
    (.node 200191 40000324691 40000000000
    .tip .tip) .tip)) (.node 211507 250001780383 250000000000
    (.node 209821 250001210109 250000000000
    (.node 209701 31250242161 31250000000
    .tip .tip) .tip) (.node 220447 1000006839813 1000000000000
    .tip .tip))))) (.node 389971 1000002699257 1000000000000
    (.node 305761 500001737469 500000000000
    (.node 241603 1000005173783 1000000000000
    (.node 228223 31250139067 31250000000
    (.node 223681 31250147061 31250000000
    (.node 221203 40000226037 40000000000
    .tip .tip) .tip) (.node 237157 1000004272099 1000000000000
    (.node 229321 250001147553 250000000000
    .tip .tip) .tip)) (.node 276343 1000004523369 1000000000000
    (.node 275263 200000764819 200000000000
    (.node 258421 250000980143 250000000000
    .tip .tip) .tip) (.node 279751 125000558533 125000000000
    .tip .tip))) (.node 369661 62500179641 62500000000
    (.node 341461 100000308273 100000000000
    (.node 336793 500001855741 500000000000
    (.node 321631 200000777289 200000000000
    .tip .tip) .tip) (.node 368743 1000002791679 1000000000000
    (.node 365293 1000003421913 1000000000000
    .tip .tip) .tip)) (.node 381937 250000684311 250000000000
    (.node 374203 200000550189 200000000000
    (.node 369877 125000342397 125000000000
    .tip .tip) .tip) (.node 383791 500001371361 500000000000
    .tip .tip)))) (.node 425083 15625037217 15625000000
    (.node 413071 1000002548307 1000000000000
    (.node 397303 125000393277 125000000000
    (.node 395287 1000002687921 1000000000000
    (.node 392767 200000515573 200000000000
    .tip .tip) .tip) (.node 408271 500001530847 500000000000
    (.node 400381 1000003122029 1000000000000
    .tip .tip) .tip)) (.node 422923 1000002955623 1000000000000
    (.node 419623 500001254259 500000000000
    (.node 419401 1000002980443 1000000000000
    .tip .tip) .tip) (.node 423013 125000299193 125000000000
    .tip .tip))) (.node 440893 250000575891 250000000000
    (.node 434383 1000002877647 1000000000000
    (.node 432343 200000486943 200000000000
    (.node 428023 125000307411 125000000000
    .tip .tip) .tip) (.node 435247 1000002327777 1000000000000
    .tip .tip)) (.node 444883 100000280973 100000000000
    (.node 442243 500001413251 500000000000
    (.node 441703 50000114967 50000000000
    .tip .tip) .tip) (.node 447463 1000002793529 1000000000000
    .tip .tip))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem valid_leaf611 : checkTable [5, 7, 13, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 89, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151] [] true true true (limit leaf611) leaf611.keys leaf611.weight = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_23_0 : checkLeaf [103] true false no1031.weight [] true false true [11, 17, 19, 79, 23] 7 [1, 11, 17, 19, 23, 79, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 869, 1331, 1343, 1501, 1817, 2057, 2299, 2783, 3179, 3553, 3971, 4301, 4807, 4913, 5491, 5819, 6137, 6241, 6647, 6859, 7429, 8303, 8993, 9559, 10051, 12167, 14641, 14773, 16511, 19987, 22627, 22831, 25289, 25517] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_23_1 : checkLeaf [] true true with1031.weight [43] true false true [11, 17, 19, 79, 23] 7 [1, 11, 17, 19, 23, 79, 121, 187, 209, 253, 289, 323, 361, 391] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_23_2 : checkLeaf [] true true with1031.weight [] true true true [11, 17, 19, 79, 23] 7 [1, 11, 17, 19, 23, 79, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 869, 1331, 1343, 1501, 1817, 2057, 2299, 2783, 3179, 3553, 3971, 4301, 4807, 4913, 5491, 5819, 6137, 6241, 6647, 6859, 7429, 8303, 8993, 9559, 10051, 12167, 14641, 14773, 16511, 19987, 22627, 22831, 25289, 25517, 28519, 30613, 30889, 34523, 34969, 39083, 41791, 43681, 47311, 52877, 54043, 60401, 64009, 67507, 68651, 73117, 75449, 81719, 83521, 91333, 93347, 98923, 104329, 105149, 106097, 110561, 112999, 116603, 118579, 126293, 130321, 133837, 141151, 143543, 152881, 157757, 161051, 162503, 170867, 181621, 190969, 206839, 219857] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_23_3 : checkLeaf [] true true leaf611.weight [241, 967, 373] true false true [11, 17, 19, 79, 23] 7 [1, 11, 17, 19, 23, 79, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 869, 1331, 1343, 1501, 1817, 2057, 2299, 2783, 3179, 3553, 3971, 4301, 4807, 4913] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_23_4 : checkLeaf [] true true leaf611.weight [241, 967, 3343, 4597, 5323, 9613, 11131, 13903, 17203, 32911, 53503] true false true [11, 17, 19, 79, 23] 7 [1, 11, 17, 19, 23, 79, 121, 187, 209, 253, 289, 323, 361, 391, 437, 529, 869, 1331, 1343, 1501, 1817, 2057, 2299, 2783, 3179, 3553, 3971, 4301, 4807, 4913, 5491, 5819, 6137, 6241, 6647, 6859, 7429, 8303, 8993, 9559, 10051, 12167, 14641, 14773] = true :=
  by decide +kernel

private theorem p11_17_19_79_23 : Sharp [5, 7, 13, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 89, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151] [11, 17, 19, 79, 23] 7 true true :=
  ⟨⟨no1031, valid_no1031, _, p11_17_19_79_23_0⟩, ⟨with1031, valid_with1031, _, p11_17_19_79_23_1⟩, ⟨with1031, valid_with1031, _, p11_17_19_79_23_2⟩, ⟨leaf611, valid_leaf611, _, p11_17_19_79_23_3⟩, [241, 967, 3343, 4597, 5323, 9613, 11131, 13903, 17203, 32911, 53503], by decide, ⟨leaf611, valid_leaf611, _, p11_17_19_79_23_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_83_0 : checkLeaf [103] true false no1031.weight [] true false true [11, 17, 19, 79, 83] 7 [1, 11, 17, 19, 79, 83, 121, 187, 209, 289, 323, 361, 869, 913, 1331, 1343, 1411, 1501, 1577, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6557, 6859, 6889, 9559, 10043, 14641, 14773] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_83_1 : checkLeaf [] true true with1031.weight [43] true false true [11, 17, 19, 79, 83] 7 [1, 11, 17, 19, 79, 83, 121, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_83_2 : checkLeaf [] true true with1031.weight [] true true true [11, 17, 19, 79, 83] 7 [1, 11, 17, 19, 79, 83, 121, 187, 209, 289, 323, 361, 869, 913, 1331, 1343, 1411, 1501, 1577, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6557, 6859, 6889, 9559, 10043, 14641, 14773, 15521, 16511, 17347, 22627, 22831, 23987, 25289, 25517, 26809, 28519, 29963, 34969, 39083, 43681, 54043, 60401, 67507, 68651, 72127, 75449, 75779] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_83_3 : checkLeaf [] true true leaf611.weight [241, 967, 373] true false true [11, 17, 19, 79, 83] 7 [1, 11, 17, 19, 79, 83, 121, 187, 209, 289, 323, 361, 869, 913, 1331, 1343, 1411, 1501, 1577, 2057, 2299, 3179, 3553, 3971, 4913] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_83_4 : checkLeaf [] true true leaf611.weight [241, 967, 3343, 4597, 5323, 13903, 32911, 34693, 53503] true false true [11, 17, 19, 79, 83] 7 [1, 11, 17, 19, 79, 83, 121, 187, 209, 289, 323, 361, 869, 913, 1331, 1343, 1411, 1501, 1577, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6557, 6859, 6889, 9559, 10043, 14641, 14773] = true :=
  by decide +kernel

private theorem p11_17_19_79_83 : Sharp [5, 7, 13, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 89, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151] [11, 17, 19, 79, 83] 7 true true :=
  ⟨⟨no1031, valid_no1031, _, p11_17_19_79_83_0⟩, ⟨with1031, valid_with1031, _, p11_17_19_79_83_1⟩, ⟨with1031, valid_with1031, _, p11_17_19_79_83_2⟩, ⟨leaf611, valid_leaf611, _, p11_17_19_79_83_3⟩, [241, 967, 3343, 4597, 5323, 13903, 32911, 34693, 53503], by decide, ⟨leaf611, valid_leaf611, _, p11_17_19_79_83_4⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_97_0 : checkLeaf [103] true false no1031.weight [] true false true [11, 17, 19, 79, 97] 7 [1, 11, 17, 19, 79, 97, 121, 187, 209, 289, 323, 361, 869, 1067, 1331, 1343, 1501, 1649, 1843, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 7663] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_97_1 : checkLeaf [] true true with1031.weight [43] true false true [11, 17, 19, 79, 97] 7 [1, 11, 17, 19, 79, 97, 121, 187, 209] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_97_2 : checkLeaf [] true true with1031.weight [] true true true [11, 17, 19, 79, 97] 7 [1, 11, 17, 19, 79, 97, 121, 187, 209, 289, 323, 361, 869, 1067, 1331, 1343, 1501, 1649, 1843, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 7663, 9409, 9559, 11737, 14641, 14773] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_97_3 : checkLeaf [] true true leaf611.weight [241, 967, 373] true false true [11, 17, 19, 79, 97] 7 [1, 11, 17, 19, 79, 97, 121, 187, 209, 289, 323, 361, 869, 1067, 1331, 1343, 1501, 1649, 1843, 2057, 2299] = true :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_97_4 : checkLeaf [] true true leaf611.weight [241, 967, 3343, 4597, 5323, 13903, 23473, 32911, 36277, 53503] true false true [11, 17, 19, 79, 97] 7 [1, 11, 17, 19, 79, 97, 121, 187, 209, 289, 323, 361, 869, 1067, 1331, 1343, 1501, 1649, 1843, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 7663] = true :=
  by decide +kernel

private theorem p11_17_19_79_97 : Sharp [5, 7, 13, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 89, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151] [11, 17, 19, 79, 97] 7 true true :=
  ⟨⟨no1031, valid_no1031, _, p11_17_19_79_97_0⟩, ⟨with1031, valid_with1031, _, p11_17_19_79_97_1⟩, ⟨with1031, valid_with1031, _, p11_17_19_79_97_2⟩, ⟨leaf611, valid_leaf611, _, p11_17_19_79_97_3⟩, [241, 967, 3343, 4597, 5323, 13903, 23473, 32911, 36277, 53503], by decide, ⟨leaf611, valid_leaf611, _, p11_17_19_79_97_4⟩⟩

private theorem p11_17_19_41bigok : Checked [11, 17, 19, 41] 233 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], false, by decide +kernel, by decide, p11_17_19_41big⟩⟩

private theorem p11_17_19_41_23ok : Checked [11, 17, 19, 41, 23] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], false, by decide +kernel, by decide, p11_17_19_41_23⟩⟩

private theorem p11_17_19_41_29ok : Checked [11, 17, 19, 41, 29] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], false, by decide +kernel, by decide, p11_17_19_41_29⟩⟩

private theorem p11_17_19_41_53ok : Checked [11, 17, 19, 41, 53] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], false, by decide +kernel, by decide, p11_17_19_41_53⟩⟩

private theorem p11_17_19_41_83ok : Checked [11, 17, 19, 41, 83] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], false, by decide +kernel, by decide, p11_17_19_41_83⟩⟩

private theorem p11_17_19_41_97ok : Checked [11, 17, 19, 41, 97] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], false, by decide +kernel, by decide, p11_17_19_41_97⟩⟩

private theorem p11_17_19_53bigok : Checked [11, 17, 19, 53] 239 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], false, by decide +kernel, by decide, p11_17_19_53big⟩⟩

private theorem p11_17_19_53_23ok : Checked [11, 17, 19, 53, 23] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], false, by decide +kernel, by decide, p11_17_19_53_23⟩⟩

private theorem p11_17_19_53_29ok : Checked [11, 17, 19, 53, 29] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], false, by decide +kernel, by decide, p11_17_19_53_29⟩⟩

private theorem p11_17_19_53_41ok : Checked [11, 17, 19, 53, 41] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], false, by decide +kernel, by decide, p11_17_19_53_41⟩⟩

private theorem p11_17_19_53_83ok : Checked [11, 17, 19, 53, 83] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], false, by decide +kernel, by decide, p11_17_19_53_83⟩⟩

private theorem p11_17_19_53_97ok : Checked [11, 17, 19, 53, 97] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], false, by decide +kernel, by decide, p11_17_19_53_97⟩⟩

private theorem p11_17_19_53_139ok : Checked [11, 17, 19, 53, 139] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], false, by decide +kernel, by decide, p11_17_19_53_139⟩⟩

private theorem p11_17_19_79bigok : Checked [11, 17, 19, 79] 367 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], false, by decide +kernel, by decide, p11_17_19_79big⟩⟩

private theorem p11_17_19_79_23ok : Checked [11, 17, 19, 79, 23] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 89, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_23⟩⟩

private theorem p11_17_19_79_29ok : Checked [11, 17, 19, 79, 29] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_29⟩⟩

private theorem p11_17_19_79_47ok : Checked [11, 17, 19, 79, 47] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_47⟩⟩

private theorem p11_17_19_79_59ok : Checked [11, 17, 19, 79, 59] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_59⟩⟩

private theorem p11_17_19_79_61ok : Checked [11, 17, 19, 79, 61] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_61⟩⟩

private theorem p11_17_19_79_71ok : Checked [11, 17, 19, 79, 71] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_71⟩⟩

private theorem p11_17_19_79_83ok : Checked [11, 17, 19, 79, 83] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 89, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_83⟩⟩

private theorem p11_17_19_79_97ok : Checked [11, 17, 19, 79, 97] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 89, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_97⟩⟩

private theorem p11_17_19_79_101ok : Checked [11, 17, 19, 79, 101] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_101⟩⟩

private theorem p11_17_19_79_131ok : Checked [11, 17, 19, 79, 131] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_131⟩⟩

private theorem p11_17_19_79_137ok : Checked [11, 17, 19, 79, 137] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_137⟩⟩

private theorem p11_17_19_79_139ok : Checked [11, 17, 19, 79, 139] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_139⟩⟩

private theorem p11_17_19_79_173ok : Checked [11, 17, 19, 79, 173] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_173⟩⟩

private theorem p11_17_19_79_181ok : Checked [11, 17, 19, 79, 181] 7 :=
  ⟨by decide, false, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_181⟩⟩

private theorem p11_17_19_79_199ok : Checked [11, 17, 19, 79, 199] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_199⟩⟩

private theorem p11_17_19_79_211ok : Checked [11, 17, 19, 79, 211] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_211⟩⟩

private theorem p11_17_19_79_227ok : Checked [11, 17, 19, 79, 227] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_227⟩⟩

private theorem p11_17_19_79_229ok : Checked [11, 17, 19, 79, 229] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_229⟩⟩

private theorem p11_17_19_79_307ok : Checked [11, 17, 19, 79, 307] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_307⟩⟩

private theorem p11_17_19_79_331ok : Checked [11, 17, 19, 79, 331] 7 :=
  ⟨by decide, true, by decide, Or.inr ⟨[5, 7, 13, 31, 37, 43, 67, 73, 89, 103, 107, 109, 113, 127, 149, 151], true, by decide +kernel, by decide, p11_17_19_79_331⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_31 : Certified [11, 17, 19, 41, 31] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 31], ?_⟩, ⟨[1, 11, 17, 19, 31, 41, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 31, 41, 121, 187, 209], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_31ok : Checked [11, 17, 19, 41, 31] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_31⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_37 : Certified [11, 17, 19, 41, 37] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 37, 41], ?_⟩, ⟨[1, 11, 17, 19, 37, 41, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 37, 41, 121, 187, 209], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_37ok : Checked [11, 17, 19, 41, 37] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_37⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_43 : Certified [11, 17, 19, 41, 43] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 43, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 43, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 43, 121, 187, 209], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_43ok : Checked [11, 17, 19, 41, 43] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_43⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_47 : Certified [11, 17, 19, 41, 47] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 47, 121, 187, 209, 289, 323, 361, 451, 517], ?_⟩, ⟨[1, 11, 17, 19, 41, 47, 121, 187, 209, 289, 323, 361, 451, 517, 697, 779, 799, 893, 1331, 1681, 1927, 2057, 2209, 2299, 3179, 3553, 3971, 4913, 4961, 5491, 5687, 6137, 6859, 7667, 8569, 8789], ?_⟩, ⟨[1, 11, 17, 19, 41, 47, 121, 187, 209, 289, 323, 361, 451, 517, 697, 779, 799, 893, 1331, 1681, 1927, 2057, 2209, 2299, 3179, 3553, 3971, 4913, 4961, 5491, 5687, 6137, 6859, 7667, 8569, 8789], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_47ok : Checked [11, 17, 19, 41, 47] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_47⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_59 : Certified [11, 17, 19, 41, 59] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 59, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 59, 121, 187, 209, 289, 323, 361, 451, 649, 697, 779, 1003, 1121, 1331, 1681, 2057, 2299, 2419, 3179, 3481, 3553, 3971], ?_⟩, ⟨[1, 11, 17, 19, 41, 59, 121, 187, 209, 289, 323, 361, 451, 649, 697, 779, 1003, 1121, 1331, 1681, 2057, 2299, 2419, 3179, 3481, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_59ok : Checked [11, 17, 19, 41, 59] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_59⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_61 : Certified [11, 17, 19, 41, 61] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 61, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 61, 121, 187, 209, 289, 323, 361, 451, 671, 697, 779, 1037, 1159, 1331, 1681, 2057, 2299, 2501, 3179, 3553, 3721, 3971], ?_⟩, ⟨[1, 11, 17, 19, 41, 61, 121, 187, 209, 289, 323, 361, 451, 671, 697, 779, 1037, 1159, 1331, 1681, 2057, 2299, 2501, 3179, 3553, 3721, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_61ok : Checked [11, 17, 19, 41, 61] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_61⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_67 : Certified [11, 17, 19, 41, 67] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 67], ?_⟩, ⟨[1, 11, 17, 19, 41, 67, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 67, 121, 187, 209], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_67ok : Checked [11, 17, 19, 41, 67] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_67⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_71 : Certified [11, 17, 19, 41, 71] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 71, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 71, 121, 187, 209, 289, 323, 361, 451, 697, 779, 781, 1207, 1331, 1349, 1681, 2057, 2299, 2911, 3179, 3553, 3971, 4913, 4961, 5041, 5491, 6137, 6859, 7667, 8569, 8591], ?_⟩, ⟨[1, 11, 17, 19, 41, 71, 121, 187, 209, 289, 323, 361, 451, 697, 779, 781, 1207, 1331, 1349, 1681, 2057, 2299, 2911, 3179, 3553, 3971, 4913, 4961, 5041, 5491, 6137, 6859, 7667, 8569, 8591], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_71ok : Checked [11, 17, 19, 41, 71] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_71⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_73 : Certified [11, 17, 19, 41, 73] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 73, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 73, 121, 187, 209, 289, 323, 361, 451, 697, 779, 803, 1241, 1331, 1387], ?_⟩, ⟨[1, 11, 17, 19, 41, 73, 121, 187, 209, 289, 323, 361, 451, 697, 779, 803, 1241, 1331, 1387], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_73ok : Checked [11, 17, 19, 41, 73] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_73⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_89 : Certified [11, 17, 19, 41, 89] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 89, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 89, 121, 187, 209, 289, 323, 361, 451, 697, 779, 979, 1331], ?_⟩, ⟨[1, 11, 17, 19, 41, 89, 121, 187, 209, 289, 323, 361, 451, 697, 779, 979, 1331, 1513, 1681, 1691, 2057, 2299, 3179, 3553, 3649, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_89ok : Checked [11, 17, 19, 41, 89] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_89⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_101 : Certified [11, 17, 19, 41, 101] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 101, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 101, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1111, 1331], ?_⟩, ⟨[1, 11, 17, 19, 41, 101, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1111, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_101ok : Checked [11, 17, 19, 41, 101] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_101⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_103 : Certified [11, 17, 19, 41, 103] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 103, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 103, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1133, 1331], ?_⟩, ⟨[1, 11, 17, 19, 41, 103, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1133, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_103ok : Checked [11, 17, 19, 41, 103] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_103⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_107 : Certified [11, 17, 19, 41, 107] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 107, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 107, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1177, 1331], ?_⟩, ⟨[1, 11, 17, 19, 41, 107, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1177, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_107ok : Checked [11, 17, 19, 41, 107] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_107⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_109 : Certified [11, 17, 19, 41, 109] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 109, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 109, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1199, 1331], ?_⟩, ⟨[1, 11, 17, 19, 41, 109, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1199, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_109ok : Checked [11, 17, 19, 41, 109] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_109⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_113 : Certified [11, 17, 19, 41, 113] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 113, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 113, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1243, 1331], ?_⟩, ⟨[1, 11, 17, 19, 41, 113, 121, 187, 209, 289, 323, 361, 451, 697, 779, 1243, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_113ok : Checked [11, 17, 19, 41, 113] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_113⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_127 : Certified [11, 17, 19, 41, 127] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 127, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 127, 187, 209, 289, 323, 361, 451], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 127, 187, 209, 289, 323, 361, 451], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_127ok : Checked [11, 17, 19, 41, 127] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_127⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_131 : Certified [11, 17, 19, 41, 131] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 131, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 131, 187, 209, 289, 323, 361, 451, 697, 779, 1331, 1441, 1681, 2057, 2227, 2299, 2489, 3179, 3553, 3971], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 131, 187, 209, 289, 323, 361, 451, 697, 779, 1331, 1441, 1681, 2057, 2227, 2299, 2489, 3179, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_131ok : Checked [11, 17, 19, 41, 131] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_131⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_137 : Certified [11, 17, 19, 41, 137] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 137, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 137, 187, 209, 289, 323, 361, 451, 697, 779, 1331, 1507, 1681, 2057, 2299, 2329, 2603, 3179, 3553, 3971], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 137, 187, 209, 289, 323, 361, 451, 697, 779, 1331, 1507, 1681, 2057, 2299, 2329, 2603, 3179, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_137ok : Checked [11, 17, 19, 41, 137] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_137⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_139 : Certified [11, 17, 19, 41, 139] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 139, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 139, 187, 209, 289, 323, 361, 451, 697, 779, 1331, 1529, 1681, 2057, 2299, 2363, 2641, 3179, 3553, 3971, 4913, 4961, 5491, 5699, 6137, 6859, 7667, 8569], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 139, 187, 209, 289, 323, 361, 451, 697, 779, 1331, 1529, 1681, 2057, 2299, 2363, 2641, 3179, 3553, 3971, 4913, 4961, 5491, 5699, 6137, 6859, 7667, 8569], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_139ok : Checked [11, 17, 19, 41, 139] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_139⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_149 : Certified [11, 17, 19, 41, 149] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 149, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 149, 187, 209, 289, 323, 361, 451, 697, 779, 1331], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 149, 187, 209, 289, 323, 361, 451, 697, 779, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_149ok : Checked [11, 17, 19, 41, 149] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_149⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_151 : Certified [11, 17, 19, 41, 151] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 151, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 151, 187, 209, 289, 323, 361, 451], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 151, 187, 209, 289, 323, 361, 451], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_151ok : Checked [11, 17, 19, 41, 151] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_151⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_157 : Certified [11, 17, 19, 41, 157] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 157, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 157, 187, 209, 289, 323, 361, 451, 697, 779, 1331, 1681, 1727, 2057, 2299, 2669, 2983, 3179, 3553, 3971, 4913, 4961, 5491, 6137, 6437, 6859, 7667, 8569], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 157, 187, 209, 289, 323, 361, 451, 697, 779, 1331, 1681, 1727, 2057, 2299, 2669, 2983, 3179, 3553, 3971, 4913, 4961, 5491, 6137, 6437, 6859, 7667, 8569], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_157ok : Checked [11, 17, 19, 41, 157] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_157⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_163 : Certified [11, 17, 19, 41, 163] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 163, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 163, 187, 209, 289, 323, 361, 451], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 163, 187, 209, 289, 323, 361, 451], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_163ok : Checked [11, 17, 19, 41, 163] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_163⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_167 : Certified [11, 17, 19, 41, 167] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 167, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 167, 187, 209, 289, 323, 361, 451, 697, 779, 1331], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 167, 187, 209, 289, 323, 361, 451, 697, 779, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_167ok : Checked [11, 17, 19, 41, 167] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_167⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_173 : Certified [11, 17, 19, 41, 173] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 173, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 173, 187, 209, 289, 323, 361, 451, 697, 779, 1331, 1681, 1903, 2057, 2299, 2941, 3179, 3287, 3553, 3971], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 173, 187, 209, 289, 323, 361, 451, 697, 779, 1331, 1681, 1903, 2057, 2299, 2941, 3179, 3287, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_173ok : Checked [11, 17, 19, 41, 173] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_173⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_179 : Certified [11, 17, 19, 41, 179] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 179, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 179, 187, 209, 289, 323, 361, 451, 697, 779, 1331], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 179, 187, 209, 289, 323, 361, 451, 697, 779, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_179ok : Checked [11, 17, 19, 41, 179] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_179⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_181 : Certified [11, 17, 19, 41, 181] 7 false :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 181, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 181, 187, 209, 289, 323, 361, 451, 697, 779, 1331, 1681, 1991, 2057, 2299, 3077, 3179, 3439, 3553, 3971], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 181, 187, 209, 289, 323, 361, 451, 697, 779, 1331, 1681, 1991, 2057, 2299, 3077, 3179, 3439, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_181ok : Checked [11, 17, 19, 41, 181] 7 :=
  ⟨by decide, false, by decide, Or.inl p11_17_19_41_181⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_191 : Certified [11, 17, 19, 41, 191] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 187, 191, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 187, 191, 209, 289, 323, 361, 451, 697, 779, 1331], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 187, 191, 209, 289, 323, 361, 451, 697, 779, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_191ok : Checked [11, 17, 19, 41, 191] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_191⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_193 : Certified [11, 17, 19, 41, 193] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 187, 193, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 187, 193, 209, 289, 323, 361, 451, 697, 779, 1331], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 187, 193, 209, 289, 323, 361, 451, 697, 779, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_193ok : Checked [11, 17, 19, 41, 193] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_193⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_197 : Certified [11, 17, 19, 41, 197] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 187, 197, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 187, 197, 209, 289, 323, 361, 451, 697, 779, 1331], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 187, 197, 209, 289, 323, 361, 451, 697, 779, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_197ok : Checked [11, 17, 19, 41, 197] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_197⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_199 : Certified [11, 17, 19, 41, 199] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 187, 199, 209], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 187, 199, 209, 289, 323, 361, 451, 697, 779, 1331, 1681, 2057, 2189, 2299, 3179, 3383, 3553, 3781, 3971], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 187, 199, 209, 289, 323, 361, 451, 697, 779, 1331, 1681, 2057, 2189, 2299, 3179, 3383, 3553, 3781, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_199ok : Checked [11, 17, 19, 41, 199] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_199⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_211 : Certified [11, 17, 19, 41, 211] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 187, 209, 211], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 187, 209, 211, 289, 323, 361, 451, 697, 779, 1331, 1681, 2057, 2299, 2321, 3179, 3553, 3587, 3971], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 187, 209, 211, 289, 323, 361, 451, 697, 779, 1331, 1681, 2057, 2299, 2321, 3179, 3553, 3587, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_211ok : Checked [11, 17, 19, 41, 211] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_211⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_223 : Certified [11, 17, 19, 41, 223] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 187, 209, 223], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 187, 209, 223, 289, 323, 361, 451, 697, 779, 1331], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 187, 209, 223, 289, 323, 361, 451, 697, 779, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_223ok : Checked [11, 17, 19, 41, 223] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_223⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_227 : Certified [11, 17, 19, 41, 227] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 187, 209, 227], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 187, 209, 227, 289, 323, 361, 451, 697, 779, 1331], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 187, 209, 227, 289, 323, 361, 451, 697, 779, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_227ok : Checked [11, 17, 19, 41, 227] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_227⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_41_229 : Certified [11, 17, 19, 41, 229] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 41, 121, 187, 209, 229], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 187, 209, 229, 289, 323, 361, 451, 697, 779, 1331, 1681, 2057, 2299, 2519, 3179, 3553, 3893, 3971], ?_⟩, ⟨[1, 11, 17, 19, 41, 121, 187, 209, 229, 289, 323, 361, 451, 697, 779, 1331, 1681, 2057, 2299, 2519, 3179, 3553, 3893, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_41_229ok : Checked [11, 17, 19, 41, 229] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_41_229⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_31 : Certified [11, 17, 19, 53, 31] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 31], ?_⟩, ⟨[1, 11, 17, 19, 31, 53], ?_⟩, ⟨[1, 11, 17, 19, 31, 53, 121, 187, 209], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_31ok : Checked [11, 17, 19, 53, 31] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_31⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_37 : Certified [11, 17, 19, 53, 37] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 37, 53], ?_⟩, ⟨[1, 11, 17, 19, 37, 53], ?_⟩, ⟨[1, 11, 17, 19, 37, 53, 121, 187, 209], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_37ok : Checked [11, 17, 19, 53, 37] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_37⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_43 : Certified [11, 17, 19, 53, 43] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 43, 53, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 43, 53, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 43, 53, 121, 187, 209], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_43ok : Checked [11, 17, 19, 53, 43] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_43⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_47 : Certified [11, 17, 19, 53, 47] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 47, 53, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 47, 53, 121, 187, 209, 289, 323, 361, 517, 583, 799, 893, 901, 1007, 1331, 2057, 2209, 2299, 2491, 2809, 3179, 3553, 3971, 4913, 5491, 5687, 6137, 6413, 6859, 8789, 9823, 9911, 11077, 13583, 14641, 15181, 15317, 16967, 17119, 19133, 22627, 24299], ?_⟩, ⟨[1, 11, 17, 19, 47, 53, 121, 187, 209, 289, 323, 361, 517, 583, 799, 893, 901, 1007, 1331, 2057, 2209, 2299, 2491, 2809, 3179, 3553, 3971, 4913, 5491, 5687, 6137, 6413, 6859, 8789, 9823, 9911, 11077, 13583, 14641, 15181, 15317, 16967, 17119, 19133, 22627, 24299], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_47ok : Checked [11, 17, 19, 53, 47] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_47⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_59 : Certified [11, 17, 19, 53, 59] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 59, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 59, 121, 187, 209, 289, 323, 361, 583, 649, 901, 1003, 1007, 1121, 1331, 2057, 2299, 2809, 3127, 3179, 3481, 3553, 3971], ?_⟩, ⟨[1, 11, 17, 19, 53, 59, 121, 187, 209, 289, 323, 361, 583, 649, 901, 1003, 1007, 1121, 1331, 2057, 2299, 2809, 3127, 3179, 3481, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_59ok : Checked [11, 17, 19, 53, 59] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_59⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_61 : Certified [11, 17, 19, 53, 61] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 61, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 61, 121, 187, 209, 289, 323, 361, 583, 671, 901, 1007, 1037, 1159, 1331, 2057, 2299, 2809, 3179, 3233, 3553, 3721, 3971, 4913, 5491, 6137, 6413, 6859, 7381], ?_⟩, ⟨[1, 11, 17, 19, 53, 61, 121, 187, 209, 289, 323, 361, 583, 671, 901, 1007, 1037, 1159, 1331, 2057, 2299, 2809, 3179, 3233, 3553, 3721, 3971, 4913, 5491, 6137, 6413, 6859, 7381], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_61ok : Checked [11, 17, 19, 53, 61] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_61⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_67 : Certified [11, 17, 19, 53, 67] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 67], ?_⟩, ⟨[1, 11, 17, 19, 53, 67, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 67, 121, 187, 209], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_67ok : Checked [11, 17, 19, 53, 67] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_67⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_71 : Certified [11, 17, 19, 53, 71] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 71, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 71, 121, 187, 209, 289, 323, 361, 583, 781, 901, 1007, 1207, 1331, 1349, 2057, 2299, 2809, 3179, 3553, 3763, 3971, 4913, 5041, 5491, 6137, 6413, 6859, 8591, 9911, 11077, 13277, 14641, 14839, 15317, 17119, 19133, 20519, 22627, 22933], ?_⟩, ⟨[1, 11, 17, 19, 53, 71, 121, 187, 209, 289, 323, 361, 583, 781, 901, 1007, 1207, 1331, 1349, 2057, 2299, 2809, 3179, 3553, 3763, 3971, 4913, 5041, 5491, 6137, 6413, 6859, 8591, 9911, 11077, 13277, 14641, 14839, 15317, 17119, 19133, 20519, 22627, 22933], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_71ok : Checked [11, 17, 19, 53, 71] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_71⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_73 : Certified [11, 17, 19, 53, 73] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 73, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 73, 121, 187, 209, 289, 323, 361, 583, 803, 901, 1007, 1241, 1331, 1387], ?_⟩, ⟨[1, 11, 17, 19, 53, 73, 121, 187, 209, 289, 323, 361, 583, 803, 901, 1007, 1241, 1331, 1387], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_73ok : Checked [11, 17, 19, 53, 73] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_73⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_89 : Certified [11, 17, 19, 53, 89] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 89, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 89, 121, 187, 209, 289, 323, 361, 583, 901, 979, 1007, 1331, 1513, 1691, 2057, 2299, 2809, 3179, 3553, 3971], ?_⟩, ⟨[1, 11, 17, 19, 53, 89, 121, 187, 209, 289, 323, 361, 583, 901, 979, 1007, 1331, 1513, 1691, 2057, 2299, 2809, 3179, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_89ok : Checked [11, 17, 19, 53, 89] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_89⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_101 : Certified [11, 17, 19, 53, 101] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 101, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 101, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1111, 1331, 1717, 1919, 2057, 2299, 2809, 3179, 3553, 3971], ?_⟩, ⟨[1, 11, 17, 19, 53, 101, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1111, 1331, 1717, 1919, 2057, 2299, 2809, 3179, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_101ok : Checked [11, 17, 19, 53, 101] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_101⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_103 : Certified [11, 17, 19, 53, 103] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 103, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 103, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1133, 1331, 1751, 1957, 2057, 2299, 2809, 3179, 3553, 3971], ?_⟩, ⟨[1, 11, 17, 19, 53, 103, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1133, 1331, 1751, 1957, 2057, 2299, 2809, 3179, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_103ok : Checked [11, 17, 19, 53, 103] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_103⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_107 : Certified [11, 17, 19, 53, 107] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 107, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 107, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1177, 1331], ?_⟩, ⟨[1, 11, 17, 19, 53, 107, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1177, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_107ok : Checked [11, 17, 19, 53, 107] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_107⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_109 : Certified [11, 17, 19, 53, 109] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 109, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 109, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1199, 1331], ?_⟩, ⟨[1, 11, 17, 19, 53, 109, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1199, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_109ok : Checked [11, 17, 19, 53, 109] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_109⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_113 : Certified [11, 17, 19, 53, 113] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 113, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 113, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1243, 1331], ?_⟩, ⟨[1, 11, 17, 19, 53, 113, 121, 187, 209, 289, 323, 361, 583, 901, 1007, 1243, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_113ok : Checked [11, 17, 19, 53, 113] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_113⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_127 : Certified [11, 17, 19, 53, 127] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 127, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 127, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 127, 187, 209], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_127ok : Checked [11, 17, 19, 53, 127] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_127⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_131 : Certified [11, 17, 19, 53, 131] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 131, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 131, 187, 209, 289, 323, 361, 583, 901, 1007, 1331, 1441, 2057, 2227, 2299, 2489, 2809, 3179, 3553, 3971], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 131, 187, 209, 289, 323, 361, 583, 901, 1007, 1331, 1441, 2057, 2227, 2299, 2489, 2809, 3179, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_131ok : Checked [11, 17, 19, 53, 131] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_131⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_137 : Certified [11, 17, 19, 53, 137] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 137, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 137, 187, 209, 289, 323, 361, 583, 901, 1007, 1331, 1507, 2057, 2299, 2329, 2603, 2809, 3179, 3553, 3971], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 137, 187, 209, 289, 323, 361, 583, 901, 1007, 1331, 1507, 2057, 2299, 2329, 2603, 2809, 3179, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_137ok : Checked [11, 17, 19, 53, 137] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_137⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_149 : Certified [11, 17, 19, 53, 149] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 149, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 149, 187, 209, 289, 323, 361, 583, 901, 1007, 1331, 1639, 2057, 2299, 2533, 2809, 2831, 3179, 3553, 3971], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 149, 187, 209, 289, 323, 361, 583, 901, 1007, 1331, 1639, 2057, 2299, 2533, 2809, 2831, 3179, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_149ok : Checked [11, 17, 19, 53, 149] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_149⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_151 : Certified [11, 17, 19, 53, 151] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 151, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 151, 187, 209, 289, 323, 361, 583], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 151, 187, 209, 289, 323, 361, 583], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_151ok : Checked [11, 17, 19, 53, 151] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_151⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_157 : Certified [11, 17, 19, 53, 157] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 157, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 157, 187, 209, 289, 323, 361, 583, 901, 1007, 1331, 1727, 2057, 2299, 2669, 2809, 2983, 3179, 3553, 3971, 4913, 5491, 6137, 6413, 6859, 8321, 9911, 11077, 14641, 15317, 17119, 18997, 19133, 22627, 24649], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 157, 187, 209, 289, 323, 361, 583, 901, 1007, 1331, 1727, 2057, 2299, 2669, 2809, 2983, 3179, 3553, 3971, 4913, 5491, 6137, 6413, 6859, 8321, 9911, 11077, 14641, 15317, 17119, 18997, 19133, 22627, 24649], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_157ok : Checked [11, 17, 19, 53, 157] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_157⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_163 : Certified [11, 17, 19, 53, 163] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 163, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 163, 187, 209, 289, 323, 361, 583, 901, 1007, 1331], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 163, 187, 209, 289, 323, 361, 583, 901, 1007, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_163ok : Checked [11, 17, 19, 53, 163] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_163⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_167 : Certified [11, 17, 19, 53, 167] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 167, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 167, 187, 209, 289, 323, 361, 583, 901, 1007, 1331, 1837, 2057, 2299, 2809, 2839, 3173, 3179, 3553, 3971], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 167, 187, 209, 289, 323, 361, 583, 901, 1007, 1331, 1837, 2057, 2299, 2809, 2839, 3173, 3179, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_167ok : Checked [11, 17, 19, 53, 167] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_167⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_173 : Certified [11, 17, 19, 53, 173] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 173, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 173, 187, 209, 289, 323, 361, 583, 901, 1007, 1331, 1903, 2057, 2299, 2809, 2941, 3179, 3287, 3553, 3971], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 173, 187, 209, 289, 323, 361, 583, 901, 1007, 1331, 1903, 2057, 2299, 2809, 2941, 3179, 3287, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_173ok : Checked [11, 17, 19, 53, 173] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_173⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_179 : Certified [11, 17, 19, 53, 179] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 179, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 179, 187, 209, 289, 323, 361, 583, 901, 1007, 1331], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 179, 187, 209, 289, 323, 361, 583, 901, 1007, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_179ok : Checked [11, 17, 19, 53, 179] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_179⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_181 : Certified [11, 17, 19, 53, 181] 7 false :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 181, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 181, 187, 209, 289, 323, 361, 583, 901, 1007, 1331, 1991, 2057, 2299, 2809, 3077, 3179, 3439, 3553, 3971, 4913, 5491, 6137, 6413, 6859, 9593, 9911, 11077, 14641, 15317, 17119, 19133, 21901, 22627], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 181, 187, 209, 289, 323, 361, 583, 901, 1007, 1331, 1991, 2057, 2299, 2809, 3077, 3179, 3439, 3553, 3971, 4913, 5491, 6137, 6413, 6859, 9593, 9911, 11077, 14641, 15317, 17119, 19133, 21901, 22627], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_181ok : Checked [11, 17, 19, 53, 181] 7 :=
  ⟨by decide, false, by decide, Or.inl p11_17_19_53_181⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_191 : Certified [11, 17, 19, 53, 191] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 187, 191, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 187, 191, 209, 289, 323, 361, 583], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 187, 191, 209, 289, 323, 361, 583], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_191ok : Checked [11, 17, 19, 53, 191] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_191⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_193 : Certified [11, 17, 19, 53, 193] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 187, 193, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 187, 193, 209, 289, 323, 361, 583, 901, 1007, 1331], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 187, 193, 209, 289, 323, 361, 583, 901, 1007, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_193ok : Checked [11, 17, 19, 53, 193] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_193⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_197 : Certified [11, 17, 19, 53, 197] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 187, 197, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 187, 197, 209, 289, 323, 361, 583, 901, 1007, 1331, 2057, 2167, 2299, 2809, 3179, 3349, 3553, 3743, 3971], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 187, 197, 209, 289, 323, 361, 583, 901, 1007, 1331, 2057, 2167, 2299, 2809, 3179, 3349, 3553, 3743, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_197ok : Checked [11, 17, 19, 53, 197] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_197⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_199 : Certified [11, 17, 19, 53, 199] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 187, 199, 209], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 187, 199, 209, 289, 323, 361, 583, 901, 1007, 1331, 2057, 2189, 2299, 2809, 3179, 3383, 3553, 3781, 3971], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 187, 199, 209, 289, 323, 361, 583, 901, 1007, 1331, 2057, 2189, 2299, 2809, 3179, 3383, 3553, 3781, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_199ok : Checked [11, 17, 19, 53, 199] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_199⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_211 : Certified [11, 17, 19, 53, 211] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 187, 209, 211], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 187, 209, 211, 289, 323, 361, 583], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 187, 209, 211, 289, 323, 361, 583], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_211ok : Checked [11, 17, 19, 53, 211] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_211⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_223 : Certified [11, 17, 19, 53, 223] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 187, 209, 223], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 187, 209, 223, 289, 323, 361, 583], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 187, 209, 223, 289, 323, 361, 583, 901, 1007, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_223ok : Checked [11, 17, 19, 53, 223] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_223⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_227 : Certified [11, 17, 19, 53, 227] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 187, 209, 227], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 187, 209, 227, 289, 323, 361, 583, 901, 1007, 1331, 2057, 2299, 2497, 2809, 3179, 3553, 3859, 3971], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 187, 209, 227, 289, 323, 361, 583, 901, 1007, 1331, 2057, 2299, 2497, 2809, 3179, 3553, 3859, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_227ok : Checked [11, 17, 19, 53, 227] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_227⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_229 : Certified [11, 17, 19, 53, 229] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 187, 209, 229], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 187, 209, 229, 289, 323, 361, 583, 901, 1007, 1331, 2057, 2299, 2519, 2809, 3179, 3553, 3893, 3971], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 187, 209, 229, 289, 323, 361, 583, 901, 1007, 1331, 2057, 2299, 2519, 2809, 3179, 3553, 3893, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_229ok : Checked [11, 17, 19, 53, 229] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_229⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_53_233 : Certified [11, 17, 19, 53, 233] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 53, 121, 187, 209, 233], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 187, 209, 233, 289, 323, 361, 583, 901, 1007, 1331], ?_⟩, ⟨[1, 11, 17, 19, 53, 121, 187, 209, 233, 289, 323, 361, 583, 901, 1007, 1331], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_53_233ok : Checked [11, 17, 19, 53, 233] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_53_233⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_31 : Certified [11, 17, 19, 79, 31] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 31], ?_⟩, ⟨[1, 11, 17, 19, 31, 79], ?_⟩, ⟨[1, 11, 17, 19, 31, 79, 121, 187, 209], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_31ok : Checked [11, 17, 19, 79, 31] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_31⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_37 : Certified [11, 17, 19, 79, 37] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 37], ?_⟩, ⟨[1, 11, 17, 19, 37, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 37, 79, 121, 187, 209], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_37ok : Checked [11, 17, 19, 79, 37] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_37⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_43 : Certified [11, 17, 19, 79, 43] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 43, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 43, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 43, 79, 121, 187, 209], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_43ok : Checked [11, 17, 19, 79, 43] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_43⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_67 : Certified [11, 17, 19, 79, 67] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 67, 79], ?_⟩, ⟨[1, 11, 17, 19, 67, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 67, 79, 121, 187, 209], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_67ok : Checked [11, 17, 19, 79, 67] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_67⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_73 : Certified [11, 17, 19, 79, 73] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 73, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 73, 79, 121, 187, 209, 289, 323, 361, 803, 869, 1241, 1331, 1343, 1387, 1501, 2057, 2299, 3179, 3553, 3971, 4913, 5329, 5491, 5767, 6137, 6241, 6859, 8833], ?_⟩, ⟨[1, 11, 17, 19, 73, 79, 121, 187, 209, 289, 323, 361, 803, 869, 1241, 1331, 1343, 1387, 1501, 2057, 2299, 3179, 3553, 3971, 4913, 5329, 5491, 5767, 6137, 6241, 6859, 8833], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_73ok : Checked [11, 17, 19, 79, 73] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_73⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_89 : Certified [11, 17, 19, 79, 89] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 89, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 89, 121, 187, 209, 289, 323, 361, 869, 979, 1331, 1343, 1501, 1513, 1691, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 7031, 7921, 9559, 10769, 14641, 14773, 16511, 16643, 18601, 22627, 22831], ?_⟩, ⟨[1, 11, 17, 19, 79, 89, 121, 187, 209, 289, 323, 361, 869, 979, 1331, 1343, 1501, 1513, 1691, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 7031, 7921, 9559, 10769, 14641, 14773, 16511, 16643, 18601, 22627, 22831], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_89ok : Checked [11, 17, 19, 79, 89] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_89⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_103 : Certified [11, 17, 19, 79, 103] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 103, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 103, 121, 187, 209, 289, 323, 361, 869, 1133, 1331, 1343, 1501, 1751, 1957, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 8137, 9559, 10609, 12463, 14641, 14773, 16511, 19261, 21527, 22627, 22831, 25289, 25517, 28519, 29767, 33269, 34969, 37183, 39083, 43681, 54043], ?_⟩, ⟨[1, 11, 17, 19, 79, 103, 121, 187, 209, 289, 323, 361, 869, 1133, 1331, 1343, 1501, 1751, 1957, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 8137, 9559, 10609, 12463, 14641, 14773, 16511, 19261, 21527, 22627, 22831, 25289, 25517, 28519, 29767, 33269, 34969, 37183, 39083, 43681, 54043], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_103ok : Checked [11, 17, 19, 79, 103] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_103⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_107 : Certified [11, 17, 19, 79, 107] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 107, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 107, 121, 187, 209, 289, 323, 361, 869, 1177, 1331, 1343, 1501, 1819, 2033, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 8453], ?_⟩, ⟨[1, 11, 17, 19, 79, 107, 121, 187, 209, 289, 323, 361, 869, 1177, 1331, 1343, 1501, 1819, 2033, 2057, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 8453], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_107ok : Checked [11, 17, 19, 79, 107] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_107⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_109 : Certified [11, 17, 19, 79, 109] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 109, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 109, 121, 187, 209, 289, 323, 361, 869, 1199, 1331, 1343, 1501, 1853, 2057, 2071, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 8611], ?_⟩, ⟨[1, 11, 17, 19, 79, 109, 121, 187, 209, 289, 323, 361, 869, 1199, 1331, 1343, 1501, 1853, 2057, 2071, 2299, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 8611], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_109ok : Checked [11, 17, 19, 79, 109] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_109⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_113 : Certified [11, 17, 19, 79, 113] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 113, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 113, 121, 187, 209, 289, 323, 361, 869, 1243, 1331, 1343, 1501, 1921, 2057, 2147, 2299, 3179, 3553, 3971], ?_⟩, ⟨[1, 11, 17, 19, 79, 113, 121, 187, 209, 289, 323, 361, 869, 1243, 1331, 1343, 1501, 1921, 2057, 2147, 2299, 3179, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_113ok : Checked [11, 17, 19, 79, 113] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_113⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_127 : Certified [11, 17, 19, 79, 127] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 127, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 127, 187, 209, 289, 323, 361], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 127, 187, 209, 289, 323, 361], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_127ok : Checked [11, 17, 19, 79, 127] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_127⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_149 : Certified [11, 17, 19, 79, 149] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 149, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 149, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1639, 2057, 2299, 2533, 2831, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 149, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1639, 2057, 2299, 2533, 2831, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_149ok : Checked [11, 17, 19, 79, 149] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_149⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_151 : Certified [11, 17, 19, 79, 151] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 151, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 151, 187, 209, 289, 323, 361], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 151, 187, 209, 289, 323, 361], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_151ok : Checked [11, 17, 19, 79, 151] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_151⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_157 : Certified [11, 17, 19, 79, 157] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 157, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 157, 187, 209, 289, 323, 361], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 157, 187, 209, 289, 323, 361], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_157ok : Checked [11, 17, 19, 79, 157] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_157⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_163 : Certified [11, 17, 19, 79, 163] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 163, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 163, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1793, 2057, 2299, 2771, 3097, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 163, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1793, 2057, 2299, 2771, 3097, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 9559, 12877, 14641, 14773, 16511, 19723, 22627, 22831], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_163ok : Checked [11, 17, 19, 79, 163] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_163⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_167 : Certified [11, 17, 19, 79, 167] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 167, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 167, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1837, 2057, 2299, 2839, 3173, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 9559, 13193, 14641, 14773, 16511, 20207, 22627, 22831], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 167, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1837, 2057, 2299, 2839, 3173, 3179, 3553, 3971, 4913, 5491, 6137, 6241, 6859, 9559, 13193, 14641, 14773, 16511, 20207, 22627, 22831], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_167ok : Checked [11, 17, 19, 79, 167] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_167⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_179 : Certified [11, 17, 19, 79, 179] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 179, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 179, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1969, 2057, 2299, 3043, 3179, 3401, 3553, 3971], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 179, 187, 209, 289, 323, 361, 869, 1331, 1343, 1501, 1969, 2057, 2299, 3043, 3179, 3401, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_179ok : Checked [11, 17, 19, 79, 179] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_179⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_191 : Certified [11, 17, 19, 79, 191] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 191, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 191, 209, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2101, 2299, 3179, 3247, 3553, 3629, 3971, 4913, 5491, 6137, 6241, 6859], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 191, 209, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2101, 2299, 3179, 3247, 3553, 3629, 3971, 4913, 5491, 6137, 6241, 6859], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_191ok : Checked [11, 17, 19, 79, 191] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_191⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_193 : Certified [11, 17, 19, 79, 193] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 193, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 193, 209, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2123, 2299, 3179, 3281, 3553, 3667, 3971, 4913, 5491, 6137, 6241, 6859], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 193, 209, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2123, 2299, 3179, 3281, 3553, 3667, 3971, 4913, 5491, 6137, 6241, 6859], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_193ok : Checked [11, 17, 19, 79, 193] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_193⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_197 : Certified [11, 17, 19, 79, 197] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 197, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 197, 209, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2167, 2299, 3179, 3349, 3553, 3743, 3971, 4913, 5491, 6137, 6241, 6859, 9559, 14641, 14773, 15563, 16511, 22627, 22831, 23837], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 197, 209, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2167, 2299, 3179, 3349, 3553, 3743, 3971, 4913, 5491, 6137, 6241, 6859, 9559, 14641, 14773, 15563, 16511, 22627, 22831, 23837], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_197ok : Checked [11, 17, 19, 79, 197] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_197⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_223 : Certified [11, 17, 19, 79, 223] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209, 223], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 223, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 2453, 3179, 3553, 3791, 3971, 4237, 4913, 5491, 6137, 6241, 6859], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 223, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 2453, 3179, 3553, 3791, 3971, 4237, 4913, 5491, 6137, 6241, 6859], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_223ok : Checked [11, 17, 19, 79, 223] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_223⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_233 : Certified [11, 17, 19, 79, 233] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209, 233], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 233, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 2563, 3179, 3553, 3961, 3971, 4427, 4913, 5491, 6137, 6241, 6859], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 233, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 2563, 3179, 3553, 3961, 3971, 4427, 4913, 5491, 6137, 6241, 6859], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_233ok : Checked [11, 17, 19, 79, 233] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_233⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_239 : Certified [11, 17, 19, 79, 239] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209, 239], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 239, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 2629, 3179, 3553, 3971, 4063, 4541, 4913, 5491, 6137, 6241, 6859], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 239, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 2629, 3179, 3553, 3971, 4063, 4541, 4913, 5491, 6137, 6241, 6859], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_239ok : Checked [11, 17, 19, 79, 239] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_239⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_241 : Certified [11, 17, 19, 79, 241] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209, 241], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 241, 289, 323, 361], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 241, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 2651, 3179, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_241ok : Checked [11, 17, 19, 79, 241] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_241⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_251 : Certified [11, 17, 19, 79, 251] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 251, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 2761, 3179, 3553, 3971, 4267, 4769, 4913, 5491, 6137, 6241, 6859], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 251, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 2761, 3179, 3553, 3971, 4267, 4769, 4913, 5491, 6137, 6241, 6859], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_251ok : Checked [11, 17, 19, 79, 251] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_251⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_257 : Certified [11, 17, 19, 79, 257] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 257, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 2827, 3179, 3553, 3971, 4369, 4883, 4913, 5491, 6137, 6241, 6859], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 257, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 2827, 3179, 3553, 3971, 4369, 4883, 4913, 5491, 6137, 6241, 6859], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_257ok : Checked [11, 17, 19, 79, 257] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_257⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_263 : Certified [11, 17, 19, 79, 263] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 263, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 2893, 3179, 3553, 3971, 4471, 4913, 4997, 5491, 6137, 6241, 6859, 9559, 14641, 14773, 16511, 20777, 22627, 22831], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 263, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 2893, 3179, 3553, 3971, 4471, 4913, 4997, 5491, 6137, 6241, 6859, 9559, 14641, 14773, 16511, 20777, 22627, 22831], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_263ok : Checked [11, 17, 19, 79, 263] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_263⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_269 : Certified [11, 17, 19, 79, 269] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 269, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 2959, 3179, 3553, 3971], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 269, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 2959, 3179, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_269ok : Checked [11, 17, 19, 79, 269] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_269⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_271 : Certified [11, 17, 19, 79, 271] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 271, 289, 323, 361], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 271, 289, 323, 361], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_271ok : Checked [11, 17, 19, 79, 271] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_271⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_277 : Certified [11, 17, 19, 79, 277] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 277, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 3047, 3179, 3553, 3971, 4709, 4913, 5263, 5491, 6137, 6241, 6859], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 277, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 3047, 3179, 3553, 3971, 4709, 4913, 5263, 5491, 6137, 6241, 6859], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_277ok : Checked [11, 17, 19, 79, 277] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_277⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_281 : Certified [11, 17, 19, 79, 281] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 281, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 3091, 3179, 3553, 3971, 4777, 4913, 5339, 5491, 6137, 6241, 6859], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 281, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 3091, 3179, 3553, 3971, 4777, 4913, 5339, 5491, 6137, 6241, 6859], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_281ok : Checked [11, 17, 19, 79, 281] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_281⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_283 : Certified [11, 17, 19, 79, 283] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 283, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 3113, 3179, 3553, 3971, 4811, 4913, 5377, 5491, 6137, 6241, 6859], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 283, 289, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 3113, 3179, 3553, 3971, 4811, 4913, 5377, 5491, 6137, 6241, 6859], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_283ok : Checked [11, 17, 19, 79, 283] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_283⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_293 : Certified [11, 17, 19, 79, 293] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 289, 293, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3223, 3553, 3971, 4913, 4981, 5491, 5567, 6137, 6241, 6859, 9559, 14641, 14773, 16511, 22627, 22831, 23147], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 289, 293, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3223, 3553, 3971, 4913, 4981, 5491, 5567, 6137, 6241, 6859, 9559, 14641, 14773, 16511, 22627, 22831, 23147], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_293ok : Checked [11, 17, 19, 79, 293] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_293⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_311 : Certified [11, 17, 19, 79, 311] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 289, 311, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3421, 3553, 3971, 4913, 5287, 5491, 5909, 6137, 6241, 6859], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 289, 311, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3421, 3553, 3971, 4913, 5287, 5491, 5909, 6137, 6241, 6859], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_311ok : Checked [11, 17, 19, 79, 311] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_311⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_313 : Certified [11, 17, 19, 79, 313] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 289, 313, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3443, 3553, 3971, 4913, 5321, 5491, 5947, 6137, 6241, 6859], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 289, 313, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3443, 3553, 3971, 4913, 5321, 5491, 5947, 6137, 6241, 6859], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_313ok : Checked [11, 17, 19, 79, 313] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_313⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_317 : Certified [11, 17, 19, 79, 317] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 289, 317, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3487, 3553, 3971], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 289, 317, 323, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3487, 3553, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_317ok : Checked [11, 17, 19, 79, 317] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_317⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_337 : Certified [11, 17, 19, 79, 337] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 337, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3553, 3707, 3971, 4913, 5491, 5729, 6137, 6241, 6403, 6859, 9559, 14641, 14773, 16511, 22627, 22831], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 337, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3553, 3707, 3971, 4913, 5491, 5729, 6137, 6241, 6403, 6859, 9559, 14641, 14773, 16511, 22627, 22831], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_337ok : Checked [11, 17, 19, 79, 337] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_337⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_347 : Certified [11, 17, 19, 79, 347] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 347, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3553, 3817, 3971], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 347, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3553, 3817, 3971], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_347ok : Checked [11, 17, 19, 79, 347] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_347⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_349 : Certified [11, 17, 19, 79, 349] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 349, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3553, 3839, 3971, 4913, 5491, 5933, 6137, 6241, 6631, 6859], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 349, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3553, 3839, 3971, 4913, 5491, 5933, 6137, 6241, 6631, 6859], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_349ok : Checked [11, 17, 19, 79, 349] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_349⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_353 : Certified [11, 17, 19, 79, 353] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 353, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3553, 3883, 3971, 4913, 5491, 6001, 6137, 6241, 6707, 6859], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 353, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3553, 3883, 3971, 4913, 5491, 6001, 6137, 6241, 6707, 6859], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_353ok : Checked [11, 17, 19, 79, 353] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_353⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem p11_17_19_79_359 : Certified [11, 17, 19, 79, 359] 7 true :=
  by
  refine ⟨⟨[1, 11, 17, 19, 79, 121, 187, 209], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 359, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3553, 3949, 3971, 4913, 5491, 6103, 6137, 6241, 6821, 6859], ?_⟩, ⟨[1, 11, 17, 19, 79, 121, 187, 209, 289, 323, 359, 361, 869, 1331, 1343, 1501, 2057, 2299, 3179, 3553, 3949, 3971, 4913, 5491, 6103, 6137, 6241, 6821, 6859], ?_⟩⟩ <;> decide +kernel

private theorem p11_17_19_79_359ok : Checked [11, 17, 19, 79, 359] 7 :=
  ⟨by decide, true, by decide, Or.inl p11_17_19_79_359⟩

private def ys41 : List ℕ := [23, 29, 31, 37, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem range41 : ∀ v : Fin 233, v.val.Prime → v.val ≠ 2 → v.val ≠ 3 → v.val ≠ 5 → v.val ≠ 7 → v.val ≠ 13 → v.val ∉ [11,17,19,41] → v.val ∈ ys41 :=
  by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem family41 (y : ℕ) (hy : y ∈ ys41) :
    ([11,17,19,41,y].toFinset = ({11,17,19,41,79} : Finset ℕ) ∨
      [11,17,19,41,y].toFinset = ({11,17,19,53,79} : Finset ℕ)) ∨
    Checked [11,17,19,41,y] 7 := by
  simp only [ys41,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr p11_17_19_41_23ok
  · exact Or.inr p11_17_19_41_29ok
  · exact Or.inr p11_17_19_41_31ok
  · exact Or.inr p11_17_19_41_37ok
  · exact Or.inr p11_17_19_41_43ok
  · exact Or.inr p11_17_19_41_47ok
  · exact Or.inr p11_17_19_41_53ok
  · exact Or.inr p11_17_19_41_59ok
  · exact Or.inr p11_17_19_41_61ok
  · exact Or.inr p11_17_19_41_67ok
  · exact Or.inr p11_17_19_41_71ok
  · exact Or.inr p11_17_19_41_73ok
  · exact Or.inl (by decide)
  · exact Or.inr p11_17_19_41_83ok
  · exact Or.inr p11_17_19_41_89ok
  · exact Or.inr p11_17_19_41_97ok
  · exact Or.inr p11_17_19_41_101ok
  · exact Or.inr p11_17_19_41_103ok
  · exact Or.inr p11_17_19_41_107ok
  · exact Or.inr p11_17_19_41_109ok
  · exact Or.inr p11_17_19_41_113ok
  · exact Or.inr p11_17_19_41_127ok
  · exact Or.inr p11_17_19_41_131ok
  · exact Or.inr p11_17_19_41_137ok
  · exact Or.inr p11_17_19_41_139ok
  · exact Or.inr p11_17_19_41_149ok
  · exact Or.inr p11_17_19_41_151ok
  · exact Or.inr p11_17_19_41_157ok
  · exact Or.inr p11_17_19_41_163ok
  · exact Or.inr p11_17_19_41_167ok
  · exact Or.inr p11_17_19_41_173ok
  · exact Or.inr p11_17_19_41_179ok
  · exact Or.inr p11_17_19_41_181ok
  · exact Or.inr p11_17_19_41_191ok
  · exact Or.inr p11_17_19_41_193ok
  · exact Or.inr p11_17_19_41_197ok
  · exact Or.inr p11_17_19_41_199ok
  · exact Or.inr p11_17_19_41_211ok
  · exact Or.inr p11_17_19_41_223ok
  · exact Or.inr p11_17_19_41_227ok
  · exact Or.inr p11_17_19_41_229ok

private def ys53 : List ℕ := [23, 29, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem range53 : ∀ v : Fin 239, v.val.Prime → v.val ≠ 2 → v.val ≠ 3 → v.val ≠ 5 → v.val ≠ 7 → v.val ≠ 13 → v.val ∉ [11,17,19,53] → v.val ∈ ys53 :=
  by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem family53 (y : ℕ) (hy : y ∈ ys53) :
    ([11,17,19,53,y].toFinset = ({11,17,19,41,79} : Finset ℕ) ∨
      [11,17,19,53,y].toFinset = ({11,17,19,53,79} : Finset ℕ)) ∨
    Checked [11,17,19,53,y] 7 := by
  simp only [ys53,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr p11_17_19_53_23ok
  · exact Or.inr p11_17_19_53_29ok
  · exact Or.inr p11_17_19_53_31ok
  · exact Or.inr p11_17_19_53_37ok
  · exact Or.inr p11_17_19_53_41ok
  · exact Or.inr p11_17_19_53_43ok
  · exact Or.inr p11_17_19_53_47ok
  · exact Or.inr p11_17_19_53_59ok
  · exact Or.inr p11_17_19_53_61ok
  · exact Or.inr p11_17_19_53_67ok
  · exact Or.inr p11_17_19_53_71ok
  · exact Or.inr p11_17_19_53_73ok
  · exact Or.inl (by decide)
  · exact Or.inr p11_17_19_53_83ok
  · exact Or.inr p11_17_19_53_89ok
  · exact Or.inr p11_17_19_53_97ok
  · exact Or.inr p11_17_19_53_101ok
  · exact Or.inr p11_17_19_53_103ok
  · exact Or.inr p11_17_19_53_107ok
  · exact Or.inr p11_17_19_53_109ok
  · exact Or.inr p11_17_19_53_113ok
  · exact Or.inr p11_17_19_53_127ok
  · exact Or.inr p11_17_19_53_131ok
  · exact Or.inr p11_17_19_53_137ok
  · exact Or.inr p11_17_19_53_139ok
  · exact Or.inr p11_17_19_53_149ok
  · exact Or.inr p11_17_19_53_151ok
  · exact Or.inr p11_17_19_53_157ok
  · exact Or.inr p11_17_19_53_163ok
  · exact Or.inr p11_17_19_53_167ok
  · exact Or.inr p11_17_19_53_173ok
  · exact Or.inr p11_17_19_53_179ok
  · exact Or.inr p11_17_19_53_181ok
  · exact Or.inr p11_17_19_53_191ok
  · exact Or.inr p11_17_19_53_193ok
  · exact Or.inr p11_17_19_53_197ok
  · exact Or.inr p11_17_19_53_199ok
  · exact Or.inr p11_17_19_53_211ok
  · exact Or.inr p11_17_19_53_223ok
  · exact Or.inr p11_17_19_53_227ok
  · exact Or.inr p11_17_19_53_229ok
  · exact Or.inr p11_17_19_53_233ok

private def ys79 : List ℕ := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem range79 : ∀ v : Fin 367, v.val.Prime → v.val ≠ 2 → v.val ≠ 3 → v.val ≠ 5 → v.val ≠ 7 → v.val ≠ 13 → v.val ∉ [11,17,19,79] → v.val ∈ ys79 :=
  by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem family79 (y : ℕ) (hy : y ∈ ys79) :
    ([11,17,19,79,y].toFinset = ({11,17,19,41,79} : Finset ℕ) ∨
      [11,17,19,79,y].toFinset = ({11,17,19,53,79} : Finset ℕ)) ∨
    Checked [11,17,19,79,y] 7 := by
  simp only [ys79,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr p11_17_19_79_23ok
  · exact Or.inr p11_17_19_79_29ok
  · exact Or.inr p11_17_19_79_31ok
  · exact Or.inr p11_17_19_79_37ok
  · exact Or.inl (by decide)
  · exact Or.inr p11_17_19_79_43ok
  · exact Or.inr p11_17_19_79_47ok
  · exact Or.inl (by decide)
  · exact Or.inr p11_17_19_79_59ok
  · exact Or.inr p11_17_19_79_61ok
  · exact Or.inr p11_17_19_79_67ok
  · exact Or.inr p11_17_19_79_71ok
  · exact Or.inr p11_17_19_79_73ok
  · exact Or.inr p11_17_19_79_83ok
  · exact Or.inr p11_17_19_79_89ok
  · exact Or.inr p11_17_19_79_97ok
  · exact Or.inr p11_17_19_79_101ok
  · exact Or.inr p11_17_19_79_103ok
  · exact Or.inr p11_17_19_79_107ok
  · exact Or.inr p11_17_19_79_109ok
  · exact Or.inr p11_17_19_79_113ok
  · exact Or.inr p11_17_19_79_127ok
  · exact Or.inr p11_17_19_79_131ok
  · exact Or.inr p11_17_19_79_137ok
  · exact Or.inr p11_17_19_79_139ok
  · exact Or.inr p11_17_19_79_149ok
  · exact Or.inr p11_17_19_79_151ok
  · exact Or.inr p11_17_19_79_157ok
  · exact Or.inr p11_17_19_79_163ok
  · exact Or.inr p11_17_19_79_167ok
  · exact Or.inr p11_17_19_79_173ok
  · exact Or.inr p11_17_19_79_179ok
  · exact Or.inr p11_17_19_79_181ok
  · exact Or.inr p11_17_19_79_191ok
  · exact Or.inr p11_17_19_79_193ok
  · exact Or.inr p11_17_19_79_197ok
  · exact Or.inr p11_17_19_79_199ok
  · exact Or.inr p11_17_19_79_211ok
  · exact Or.inr p11_17_19_79_223ok
  · exact Or.inr p11_17_19_79_227ok
  · exact Or.inr p11_17_19_79_229ok
  · exact Or.inr p11_17_19_79_233ok
  · exact Or.inr p11_17_19_79_239ok
  · exact Or.inr p11_17_19_79_241ok
  · exact Or.inr p11_17_19_79_251ok
  · exact Or.inr p11_17_19_79_257ok
  · exact Or.inr p11_17_19_79_263ok
  · exact Or.inr p11_17_19_79_269ok
  · exact Or.inr p11_17_19_79_271ok
  · exact Or.inr p11_17_19_79_277ok
  · exact Or.inr p11_17_19_79_281ok
  · exact Or.inr p11_17_19_79_283ok
  · exact Or.inr p11_17_19_79_293ok
  · exact Or.inr p11_17_19_79_307ok
  · exact Or.inr p11_17_19_79_311ok
  · exact Or.inr p11_17_19_79_313ok
  · exact Or.inr p11_17_19_79_317ok
  · exact Or.inr p11_17_19_79_331ok
  · exact Or.inr p11_17_19_79_337ok
  · exact Or.inr p11_17_19_79_347ok
  · exact Or.inr p11_17_19_79_349ok
  · exact Or.inr p11_17_19_79_353ok
  · exact Or.inr p11_17_19_79_359ok

end FiveSupport

open FiveSupport

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro n S hn h3 hn5 ha hS hc _ h7 h13S h13 h11 h17 h19 hfam
  have useCert := excludeChecked n S hn h3 hn5 ha hS hc h13 h7 h13S h11
  have handle (x : ℕ) (hx : x ∈ S) (hx' : x ∈ ([41,53,79] : List ℕ))
      (b : ℕ) (large : Checked [11,17,19,x] b) (ys : List ℕ)
      (rangeProof : ∀ v : Fin b, v.val.Prime → v.val ≠ 2 → v.val ≠ 3 → v.val ≠ 5 →
        v.val ≠ 7 → v.val ≠ 13 → v.val ∉ [11,17,19,x] → v.val ∈ ys)
      (fam : ∀ y ∈ ys, ([11,17,19,x,y].toFinset = ({11,17,19,41,79} : Finset ℕ) ∨
        [11,17,19,x,y].toFinset = ({11,17,19,53,79} : Finset ℕ)) ∨ Checked [11,17,19,x,y] 7) :
      S = {11,17,19,41,79} ∨ S = {11,17,19,53,79} := by
    obtain ⟨y,hy,hout,heq⟩ := extractFifth S hc x hx hx' h11 h17 h19
    obtain ⟨yp,y2,ysq⟩ := (hS y).mp hy
    have y3 : y ≠ 3 := by
      rintro rfl
      have := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp ysq
      omega
    have y5 : y ≠ 5 := by rintro rfl; exact hn5 ((dvd_pow_self 5 (by decide : 2 ≠ 0)).trans ysq)
    have hmem : ∀ q, q ∈ S ↔ q ∈ [11,17,19,x] ∨ q = y := by intro q; simp [heq]; tauto
    have sub : [11,17,19,x].toFinset ⊆ S := fun q hq => (hmem q).mpr (Or.inl (List.mem_toFinset.mp hq))
    have small : y < b := by
      by_contra! high
      exact useCert _ _ large sub (fun r hr => by
        have hh := Finset.mem_sdiff.mp hr
        have e := ((hmem r).mp hh.1).resolve_left (fun m => hh.2 (List.mem_toFinset.mpr m))
        omega)
    have inYs := rangeProof ⟨y,small⟩ yp y2 y3 y5 (fun h => h7 (h ▸ hy)) (fun h => h13S (h ▸ hy)) hout
    rcases fam y inYs with he | cc
    · rwa [heq]
    · exact (useCert _ _ cc (by rw [heq]) (by rw [heq]; simp)).elim
  rcases hfam with hx | hx | hx
  · exact handle 41 hx (by decide) 233 p11_17_19_41bigok ys41 range41 family41
  · exact handle 53 hx (by decide) 239 p11_17_19_53bigok ys53 range53 family53
  · exact handle 79 hx (by decide) 367 p11_17_19_79bigok ys79 range79 family79
