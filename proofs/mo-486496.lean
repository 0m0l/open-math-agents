import OMAStatements.S_mo_486496
import Mathlib.Tactic

namespace W17P486496
open OMA.S_mo_486496

lemma qr_iff (d : ℤ) (p : ℕ) [NeZero p] : isQuadResMod d p ↔ IsSquare ((d : ZMod p)) := by
  constructor
  · rintro ⟨x, hx⟩
    have hdvd : (p : ℤ) ∣ ((x.val : ℤ) * (x.val : ℤ) - d) := Int.dvd_of_emod_eq_zero hx
    have h2 : ((((x.val : ℤ) * (x.val : ℤ) - d : ℤ)) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdvd
    refine ⟨((x.val : ℕ) : ZMod p), ?_⟩
    push_cast at h2
    rw [sub_eq_zero] at h2
    exact h2.symm
  · rintro ⟨y, hy⟩
    refine ⟨⟨y.val, ZMod.val_lt y⟩, ?_⟩
    have h2 : ((((y.val : ℤ) * (y.val : ℤ) - d : ℤ)) : ZMod p) = 0 := by
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id]
      rw [hy, sub_self]
    exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2)

lemma qs_neg1 (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) :
    quadSplitCount (-1) p = if p % 4 = 1 then 2 else 1 := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have hb : isQuadResMod (-1) p ↔ p % 4 = 1 := by
    rw [qr_iff]
    push_cast
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  unfold quadSplitCount
  by_cases h : p % 4 = 1
  · rw [if_pos (hb.mpr h), if_pos h]
  · rw [if_neg (fun hx => h (hb.mp hx)), if_neg h]

lemma qs_two (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) :
    quadSplitCount 2 p = if p % 8 = 1 ∨ p % 8 = 7 then 2 else 1 := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hb : isQuadResMod 2 p ↔ (p % 8 = 1 ∨ p % 8 = 7) := by
    rw [qr_iff]
    push_cast
    exact ZMod.exists_sq_eq_two_iff h2
  unfold quadSplitCount
  by_cases h : p % 8 = 1 ∨ p % 8 = 7
  · rw [if_pos (hb.mpr h), if_pos h]
  · rw [if_neg (fun hx => h (hb.mp hx)), if_neg h]

lemma qs_neg2 (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) :
    quadSplitCount (-2) p = if p % 8 = 1 ∨ p % 8 = 3 then 2 else 1 := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hb : isQuadResMod (-2) p ↔ (p % 8 = 1 ∨ p % 8 = 3) := by
    rw [qr_iff]
    push_cast
    exact ZMod.exists_sq_eq_neg_two_iff h2
  unfold quadSplitCount
  by_cases h : p % 8 = 1 ∨ p % 8 = 3
  · rw [if_pos (hb.mpr h), if_pos h]
  · rw [if_neg (fun hx => h (hb.mp hx)), if_neg h]

lemma mod8_cases (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) :
    p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  omega

lemma omegaQuad_cons (d : ℤ) (a : ℕ) (t : List ℕ) :
    omegaQuad d (a :: t) = quadSplitCount d a + omegaQuad d t := by
  simp [omegaQuad]

lemma part1aux (L : List ℕ) (hL : ∀ p ∈ L, Nat.Prime p ∧ p ≠ 2) :
    omegaQuad (-1) L = omegaQ L + (L.filter (fun p => p % 4 == 1)).length ∧
    omegaQuad (-1) L + (L.filter (fun p => p % 4 == 3)).length = 2 * omegaQ L := by
  induction L with
  | nil => simp [omegaQuad, omegaQ]
  | cons a t ih =>
    obtain ⟨ha, ha2⟩ := hL a (List.mem_cons_self ..)
    obtain ⟨ih1, ih2⟩ := ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))
    have hq := qs_neg1 a ha ha2
    have e1 := omegaQuad_cons (-1) a t
    have e2 : omegaQ (a :: t) = omegaQ t + 1 := by simp [omegaQ]
    rcases Nat.lt_or_ge (a % 4) 2 with h | h
    · have h4 : a % 4 = 1 := by
        have hodd : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two ha2)
        omega
      rw [if_pos h4] at hq
      have f1 : (a :: t).filter (fun p => p % 4 == 1) = a :: t.filter (fun p => p % 4 == 1) := by
        simp [List.filter_cons, h4]
      have f3 : (a :: t).filter (fun p => p % 4 == 3) = t.filter (fun p => p % 4 == 3) := by
        simp [List.filter_cons, h4]
      rw [e1, e2, f1, f3, hq, List.length_cons]
      omega
    · have h4 : a % 4 = 3 := by
        have hodd : a % 2 = 1 := Nat.odd_iff.mp (ha.odd_of_ne_two ha2)
        omega
      rw [if_neg (by omega)] at hq
      have f1 : (a :: t).filter (fun p => p % 4 == 1) = t.filter (fun p => p % 4 == 1) := by
        simp [List.filter_cons, h4]
      have f3 : (a :: t).filter (fun p => p % 4 == 3) = a :: t.filter (fun p => p % 4 == 3) := by
        simp [List.filter_cons, h4]
      rw [e1, e2, f1, f3, hq, List.length_cons]
      omega


lemma filter_cons_len (a : ℕ) (t : List ℕ) (m k : ℕ) :
    ((a :: t).filter (fun p => p % m == k)).length =
      (if a % m = k then 1 else 0) + (t.filter (fun p => p % m == k)).length := by
  by_cases h : a % m = k <;> simp [List.filter_cons, h] <;> omega

lemma part2aux (L : List ℕ) (hL : ∀ p ∈ L, Nat.Prime p ∧ p ≠ 2) :
    (2 : ℤ) * ((L.filter (fun p => p % 8 == 1)).length : ℤ) =
        (omegaQuad (-1) L : ℤ) + (omegaQuad 2 L : ℤ) + (omegaQuad (-2) L : ℤ) -
          4 * (omegaQ L : ℤ) ∧
      (2 : ℤ) * ((L.filter (fun p => p % 8 == 3)).length : ℤ) =
        2 * (omegaQ L : ℤ) - (omegaQuad (-1) L : ℤ) - (omegaQuad 2 L : ℤ) +
          (omegaQuad (-2) L : ℤ) ∧
      (2 : ℤ) * ((L.filter (fun p => p % 8 == 5)).length : ℤ) =
        2 * (omegaQ L : ℤ) + (omegaQuad (-1) L : ℤ) - (omegaQuad 2 L : ℤ) -
          (omegaQuad (-2) L : ℤ) ∧
      (2 : ℤ) * ((L.filter (fun p => p % 8 == 7)).length : ℤ) =
        2 * (omegaQ L : ℤ) - (omegaQuad (-1) L : ℤ) + (omegaQuad 2 L : ℤ) -
          (omegaQuad (-2) L : ℤ) := by
  induction L with
  | nil => simp [omegaQuad, omegaQ]
  | cons a t ih =>
    obtain ⟨ha, ha2⟩ := hL a (List.mem_cons_self ..)
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))
    have e2 : omegaQ (a :: t) = omegaQ t + 1 := by simp [omegaQ]
    have hv1 := qs_neg1 a ha ha2
    have hv2 := qs_two a ha ha2
    have hv3 := qs_neg2 a ha ha2
    rcases mod8_cases a ha ha2 with h8 | h8 | h8 | h8 <;>
      [ (rw [if_pos (show a % 4 = 1 by omega)] at hv1;
         rw [if_pos (show a % 8 = 1 ∨ a % 8 = 7 by omega)] at hv2;
         rw [if_pos (show a % 8 = 1 ∨ a % 8 = 3 by omega)] at hv3) ;
        (rw [if_neg (show ¬ a % 4 = 1 by omega)] at hv1;
         rw [if_neg (show ¬ (a % 8 = 1 ∨ a % 8 = 7) by omega)] at hv2;
         rw [if_pos (show a % 8 = 1 ∨ a % 8 = 3 by omega)] at hv3) ;
        (rw [if_pos (show a % 4 = 1 by omega)] at hv1;
         rw [if_neg (show ¬ (a % 8 = 1 ∨ a % 8 = 7) by omega)] at hv2;
         rw [if_neg (show ¬ (a % 8 = 1 ∨ a % 8 = 3) by omega)] at hv3) ;
        (rw [if_neg (show ¬ a % 4 = 1 by omega)] at hv1;
         rw [if_pos (show a % 8 = 1 ∨ a % 8 = 7 by omega)] at hv2;
         rw [if_neg (show ¬ (a % 8 = 1 ∨ a % 8 = 3) by omega)] at hv3) ] <;>
    · rw [omegaQuad_cons, omegaQuad_cons, omegaQuad_cons, hv1, hv2, hv3, e2,
        filter_cons_len, filter_cons_len, filter_cons_len, filter_cons_len]
      simp only [h8]
      norm_num
      omega


lemma char_pm (d : ℤ) (p : ℕ) : quadCharSign d p = 1 ∨ quadCharSign d p = -1 := by
  unfold quadCharSign
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma split_char (d : ℤ) (p : ℕ) :
    2 * (quadSplitCount d p : ℤ) - 3 = quadCharSign d p := by
  unfold quadSplitCount quadCharSign
  split <;> norm_num

lemma qr_two (d : ℤ) (hd : ¬ ((2 : ℤ) ∣ d)) : isQuadResMod d 2 := by
  refine ⟨⟨1, by norm_num⟩, ?_⟩
  have h : (2 : ℤ) ∣ (1 - d) := by
    rcases Int.even_or_odd d with he | ho
    · exact absurd he.two_dvd hd
    · obtain ⟨m, hm⟩ := ho
      exact ⟨-m, by omega⟩
  have : ((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) - d = 1 - d := by norm_num
  simp only [Fin.val_mk, this]
  exact Int.emod_eq_zero_of_dvd h

lemma legendre_pow (p : ℕ) [Fact (Nat.Prime p)] (a : ℤ) (n : ℕ) :
    legendreSym p (a ^ n) = (legendreSym p a) ^ n := by
  induction n with
  | zero => simp [legendreSym.at_one]
  | succ n ih => rw [pow_succ, pow_succ, legendreSym.mul, ih]

lemma char_eq_legendre (p : ℕ) [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (d : ℤ)
    (hd : ¬ ((p : ℤ) ∣ d)) : quadCharSign d p = legendreSym p d := by
  have hd0 : ((d : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hd
  unfold quadCharSign
  split
  · rename_i h
    exact ((legendreSym.eq_one_iff p hd0).mpr ((qr_iff d p).mp h)).symm
  · rename_i h
    refine ((legendreSym.eq_neg_one_iff p).mpr ?_).symm
    intro hs
    exact h ((qr_iff d p).mpr hs)

lemma char_mul (p : ℕ) (hp : Nat.Prime p) (d₁ d₂ : ℤ)
    (h₁ : ¬ ((p : ℤ) ∣ d₁)) (h₂ : ¬ ((p : ℤ) ∣ d₂)) :
    quadCharSign (d₁ * d₂) p = quadCharSign d₁ p * quadCharSign d₂ p := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    rw [quadCharSign, quadCharSign, quadCharSign, if_pos (qr_two _ h₁), if_pos (qr_two _ h₂),
      if_pos (qr_two _ (fun hdvd => ((Int.prime_two.dvd_mul.mp hdvd).elim h₁ h₂)))]
    norm_num
  · have hmul : ¬ ((p : ℤ) ∣ d₁ * d₂) := by
      intro hdvd
      have hpp : Prime ((p : ℤ)) := Nat.prime_iff_prime_int.mp hp
      rcases (hpp.dvd_mul).mp hdvd with h | h
      · exact h₁ h
      · exact h₂ h
    rw [char_eq_legendre p hp2 _ hmul, char_eq_legendre p hp2 _ h₁,
      char_eq_legendre p hp2 _ h₂, legendreSym.mul]

lemma char_prod {k : ℕ} (p : ℕ) (hp : Nat.Prime p) (d : Fin k → ℤ)
    (hd : ∀ j, ¬ ((p : ℤ) ∣ d j)) (S : Finset (Fin k)) :
    quadCharSign (∏ j ∈ S, d j) p = ∏ j ∈ S, quadCharSign (d j) p := by
  classical
  have hpp : Prime ((p : ℤ)) := Nat.prime_iff_prime_int.mp hp
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    rw [quadCharSign, if_pos]
    exact ⟨⟨1, hp.one_lt⟩, by norm_num⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, char_mul p hp _ _ (hd a)
      (hpp.not_dvd_finsetProd (fun j _ => hd j)), ih]

lemma walsh_prod {k : ℕ} (d ε : Fin k → ℤ) (a : ℕ) (hε : ∀ j, ε j = 1 ∨ ε j = -1) :
    ∑ S : Finset (Fin k), (∏ j ∈ S, ε j) * (∏ j ∈ S, quadCharSign (d j) a) =
      if (∀ j, quadCharSign (d j) a = ε j) then (2 : ℤ) ^ k else 0 := by
  classical
  have hsplit : ∀ S : Finset (Fin k), (∏ j ∈ S, ε j) * (∏ j ∈ S, quadCharSign (d j) a) =
      ∏ j ∈ S, (ε j * quadCharSign (d j) a) := fun S => (Finset.prod_mul_distrib).symm
  have key : ∏ j : Fin k, (ε j * quadCharSign (d j) a + 1) =
      ∑ S : Finset (Fin k), ∏ j ∈ S, (ε j * quadCharSign (d j) a) := by
    rw [Finset.prod_add]
    simp
  simp only [hsplit, ← key]
  by_cases hc : ∀ j, quadCharSign (d j) a = ε j
  · rw [if_pos hc]
    have : ∀ j : Fin k, ε j * quadCharSign (d j) a + 1 = 2 := by
      intro j
      rw [hc j]
      rcases hε j with h | h <;> rw [h] <;> norm_num
    rw [Finset.prod_congr rfl (fun j _ => this j), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · rw [if_neg hc]
    push_neg at hc
    obtain ⟨j, hj⟩ := hc
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rcases hε j with h | h <;> rcases char_pm (d j) a with h' | h' <;>
      rw [h, h'] <;> first | (exfalso; rw [h, h'] at hj; exact hj rfl) | norm_num

lemma part3a (k : ℕ) (d ε : Fin k → ℤ) (L : List ℕ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (hL : ∀ p ∈ L, Nat.Prime p ∧ ∀ j, ¬ ((p : ℤ) ∣ d j)) :
    (2 : ℤ) ^ k * ((L.filter (fun p => decide (∀ j, quadCharSign (d j) p = ε j))).length : ℤ) =
      ∑ S : Finset (Fin k),
        (∏ j ∈ S, ε j) * (2 * (omegaQuad (∏ j ∈ S, d j) L : ℤ) - 3 * (omegaQ L : ℤ)) := by
  classical
  induction L with
  | nil => simp [omegaQuad, omegaQ]
  | cons a t ih =>
    obtain ⟨ha, had⟩ := hL a (List.mem_cons_self ..)
    have iht := ih (fun p hp => hL p (List.mem_cons_of_mem _ hp))
    have e2 : omegaQ (a :: t) = omegaQ t + 1 := by simp [omegaQ]
    have hterm : ∀ S : Finset (Fin k),
        (∏ j ∈ S, ε j) * (2 * (omegaQuad (∏ j ∈ S, d j) (a :: t) : ℤ) - 3 * (omegaQ (a :: t) : ℤ)) =
          (∏ j ∈ S, ε j) * (∏ j ∈ S, quadCharSign (d j) a) +
          (∏ j ∈ S, ε j) * (2 * (omegaQuad (∏ j ∈ S, d j) t : ℤ) - 3 * (omegaQ t : ℤ)) := by
      intro S
      rw [omegaQuad_cons, e2, ← char_prod a ha d had S, ← split_char]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun S _ => hterm S), Finset.sum_add_distrib, walsh_prod d ε a hε,
      ← iht]
    by_cases hc : ∀ j, quadCharSign (d j) a = ε j
    · rw [if_pos hc]
      have hf : ((a :: t).filter (fun p => decide (∀ j, quadCharSign (d j) p = ε j))).length =
          (t.filter (fun p => decide (∀ j, quadCharSign (d j) p = ε j))).length + 1 := by
        simp [List.filter_cons, hc]
      rw [hf]
      push_cast
      ring
    · rw [if_neg hc]
      have hf : ((a :: t).filter (fun p => decide (∀ j, quadCharSign (d j) p = ε j))).length =
          (t.filter (fun p => decide (∀ j, quadCharSign (d j) p = ε j))).length := by
        simp [List.filter_cons, hc]
      rw [hf]
      ring

lemma part3b (p l : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) (hl : Nat.Prime l) (hl2 : l ≠ 2)
    (hpl : p ≠ l) : quadSplitCount (primeDisc l) p = 2 ↔ isQuadResMod (p : ℤ) l := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  haveI : Fact (Nat.Prime l) := ⟨hl⟩
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hpl' : ¬ (p : ℤ) ∣ (l : ℤ) := by
    intro hdvd
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).mp (Int.natCast_dvd_natCast.mp hdvd))
  have hdvd1 : ¬ ((p : ℤ) ∣ primeDisc l) := by
    intro hdvd
    unfold primeDisc at hdvd
    rcases Nat.even_or_odd (l / 2) with he | ho
    · rw [he.neg_one_pow, one_mul] at hdvd
      exact hpl' hdvd
    · rw [ho.neg_one_pow, neg_one_mul, dvd_neg] at hdvd
      exact hpl' hdvd
  have hdvd2 : ((p : ℤ) : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hdvd
    exact hpl ((Nat.prime_dvd_prime_iff_eq hl hp).mp (Int.natCast_dvd_natCast.mp hdvd)).symm
  have hrec : legendreSym p (primeDisc l) = legendreSym l p := by
    unfold primeDisc
    rw [legendreSym.mul, legendre_pow, legendreSym.at_neg_one hp2,
      ZMod.χ₄_eq_neg_one_pow hpodd, ← pow_mul,
      legendreSym.quadratic_reciprocity' hp2 hl2]
  constructor
  · intro h
    have hq : isQuadResMod (primeDisc l) p := by
      unfold quadSplitCount at h
      by_contra hcon
      rw [if_neg hcon] at h
      exact absurd h (by norm_num)
    have h1 : legendreSym p (primeDisc l) = 1 := by
      rw [← char_eq_legendre p hp2 _ hdvd1, quadCharSign, if_pos hq]
    rw [hrec] at h1
    exact (qr_iff (p : ℤ) l).mpr ((legendreSym.eq_one_iff l hdvd2).mp h1)
  · intro h
    have h1 : legendreSym l p = 1 := (legendreSym.eq_one_iff l hdvd2).mpr ((qr_iff (p:ℤ) l).mp h)
    rw [← hrec, ← char_eq_legendre p hp2 _ hdvd1] at h1
    unfold quadCharSign at h1
    unfold quadSplitCount
    split
    · rfl
    · exfalso
      rw [if_neg (by assumption)] at h1
      exact absurd h1 (by norm_num)


lemma crt_p (p q : ℕ) [NeZero p] (u v : ℤ) (huv : u * p + v * q = 1) (α β : ℤ) :
    ((α * (v * q) + β * (u * p) : ℤ) : ZMod p) = (α : ZMod p) := by
  have h : ((u * p + v * q : ℤ) : ZMod p) = ((1 : ℤ) : ZMod p) := by rw [huv]
  push_cast at h ⊢
  rw [ZMod.natCast_self] at h
  rw [ZMod.natCast_self]
  linear_combination (α : ZMod p) * h

lemma crt_q (p q : ℕ) [NeZero q] (u v : ℤ) (huv : u * p + v * q = 1) (α β : ℤ) :
    ((α * (v * q) + β * (u * p) : ℤ) : ZMod q) = (β : ZMod q) := by
  have h : ((u * p + v * q : ℤ) : ZMod q) = ((1 : ℤ) : ZMod q) := by rw [huv]
  push_cast at h ⊢
  rw [ZMod.natCast_self] at h
  rw [ZMod.natCast_self]
  linear_combination (β : ZMod q) * h

lemma gcd_left (p q : ℕ) (z : ℤ) (hq : Nat.Prime q)
    (h1 : (p : ℤ) ∣ z) (h2 : ¬ ((q : ℤ) ∣ z)) : Int.gcd z ((p * q : ℕ) : ℤ) = p := by
  have hdp : (p : ℤ) ∣ ((p * q : ℕ) : ℤ) := ⟨q, by push_cast; ring⟩
  have hd1 : p ∣ Int.gcd z ((p * q : ℕ) : ℤ) :=
    Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h1))
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdp))
  have hd2 : Int.gcd z ((p * q : ℕ) : ℤ) ∣ p * q := by
    have h := Int.gcd_dvd_right z ((p * q : ℕ) : ℤ)
    exact_mod_cast h
  have hnq : ¬ q ∣ Int.gcd z ((p * q : ℕ) : ℤ) := by
    intro hdvd
    have hz : q ∣ z.natAbs := hdvd.trans (Nat.gcd_dvd_left _ _)
    exact h2 (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hz))
  exact Nat.dvd_antisymm
    ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnq)).dvd_of_dvd_mul_right hd2) hd1

lemma gcd_right (p q : ℕ) (z : ℤ) (hp : Nat.Prime p)
    (h1 : (q : ℤ) ∣ z) (h2 : ¬ ((p : ℤ) ∣ z)) : Int.gcd z ((p * q : ℕ) : ℤ) = q := by
  have hdq : (q : ℤ) ∣ ((p * q : ℕ) : ℤ) := ⟨p, by push_cast; ring⟩
  have hd1 : q ∣ Int.gcd z ((p * q : ℕ) : ℤ) :=
    Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h1))
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdq))
  have hd2 : Int.gcd z ((p * q : ℕ) : ℤ) ∣ p * q := by
    have h := Int.gcd_dvd_right z ((p * q : ℕ) : ℤ)
    exact_mod_cast h
  have hnp : ¬ p ∣ Int.gcd z ((p * q : ℕ) : ℤ) := by
    intro hdvd
    have hz : p ∣ z.natAbs := hdvd.trans (Nat.gcd_dvd_left _ _)
    exact h2 (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hz))
  exact Nat.dvd_antisymm
    ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnp)).dvd_of_dvd_mul_left hd2) hd1

lemma omegaQuad_pair (d : ℤ) (p q : ℕ) :
    omegaQuad d [p, q] = quadSplitCount d p + quadSplitCount d q := by
  simp [omegaQuad]

lemma part4a (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hq2 : q ≠ 2)
    (hpq : p ≠ q) : ∃ d : ℤ, ¬ ((p : ℤ) ∣ d) ∧ ¬ ((q : ℤ) ∣ d) ∧ omegaQuad d [p, q] = 3 := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  haveI : Fact (Nat.Prime q) := ⟨hq⟩
  obtain ⟨u, v, huv⟩ : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hq).mpr hpq)
  obtain ⟨α, hα⟩ : ∃ a : ZMod q, ¬ IsSquare a :=
    FiniteField.exists_nonsquare (by rw [ZMod.ringChar_zmod_n]; exact hq2)
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective α
  have hdp : (((1 : ℤ) * (v * q) + n * (u * p) : ℤ) : ZMod p) = 1 := by
    rw [crt_p p q u v huv, Int.cast_one]
  have hdq : (((1 : ℤ) * (v * q) + n * (u * p) : ℤ) : ZMod q) = α := by
    rw [crt_q p q u v huv, hn]
  refine ⟨(1 : ℤ) * (v * q) + n * (u * p), ?_, ?_, ?_⟩
  · intro hdvd
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    rw [hdp] at h0
    exact one_ne_zero h0
  · intro hdvd
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
    rw [hdq] at h0
    exact hα (h0 ▸ (⟨0, by ring⟩ : IsSquare (0 : ZMod q)))
  · have hsp : quadSplitCount ((1 : ℤ) * (v * q) + n * (u * p)) p = 2 := by
      rw [quadSplitCount, if_pos]
      rw [qr_iff, hdp]
      exact ⟨1, by norm_num⟩
    have hsq : quadSplitCount ((1 : ℤ) * (v * q) + n * (u * p)) q = 1 := by
      rw [quadSplitCount, if_neg]
      intro hcon
      have h2 := (qr_iff _ q).mp hcon
      rw [hdq] at h2
      exact hα h2
    rw [omegaQuad_pair, hsp, hsq]

lemma part4b (p q : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) (hq : Nat.Prime q) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (a : ℤ) (hpa : ¬ ((p : ℤ) ∣ a)) (hqa : ¬ ((q : ℤ) ∣ a))
    (h4 : omegaQuad a [p, q] = 4) :
    ∃ x y : ℤ,
      ((p * q : ℕ) : ℤ) ∣ (x * x - a) ∧
      ((p * q : ℕ) : ℤ) ∣ (y * y - a) ∧
      ¬ (((p * q : ℕ) : ℤ) ∣ (x - y)) ∧
      ¬ (((p * q : ℕ) : ℤ) ∣ (x + y)) ∧
      Int.gcd (x - y) ((p * q : ℕ) : ℤ) = p ∧
      Int.gcd (x + y) ((p * q : ℕ) : ℤ) = q := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  haveI : Fact (Nat.Prime q) := ⟨hq⟩
  obtain ⟨u, v, huv⟩ : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hq).mpr hpq)
  have hcop : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hq).mpr hpq)
  have hsum : quadSplitCount a p + quadSplitCount a q = 4 := by
    rw [← omegaQuad_pair]; exact h4
  have hle : ∀ (d : ℤ) (r : ℕ), quadSplitCount d r ≤ 2 := by
    intro d r
    unfold quadSplitCount
    split <;> norm_num
  have hresp : isQuadResMod a p := by
    by_contra hcon
    rw [show quadSplitCount a p = 1 from if_neg hcon] at hsum
    have := hle a q
    omega
  have hresq : isQuadResMod a q := by
    by_contra hcon
    rw [show quadSplitCount a q = 1 from if_neg hcon] at hsum
    have := hle a p
    omega
  obtain ⟨r, hr⟩ := (qr_iff a p).mp hresp
  obtain ⟨s, hs⟩ := (qr_iff a q).mp hresq
  obtain ⟨R, hRp⟩ := ZMod.intCast_surjective r
  obtain ⟨S, hSq⟩ := ZMod.intCast_surjective s
  set X : ℤ := R * (v * q) + S * (u * p) with hX
  set Y : ℤ := R * (v * q) + (-S) * (u * p) with hY
  have hXp : ((X : ℤ) : ZMod p) = r := by rw [hX, crt_p p q u v huv, hRp]
  have hXq : ((X : ℤ) : ZMod q) = s := by rw [hX, crt_q p q u v huv, hSq]
  have hYp : ((Y : ℤ) : ZMod p) = r := by rw [hY, crt_p p q u v huv, hRp]
  have hYq : ((Y : ℤ) : ZMod q) = -s := by
    rw [hY, crt_q p q u v huv]
    push_cast
    rw [hSq]
  have hs0 : s ≠ 0 := by
    intro h0
    apply hqa
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [hs, h0, mul_zero]
  have hr0 : r ≠ 0 := by
    intro h0
    apply hpa
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [hr, h0, mul_zero]
  have h2q : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h1 : ((2 : ℤ) : ZMod q) = 0 := by push_cast; exact h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    have h2 : q ∣ 2 := by exact_mod_cast h1
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h1 : ((2 : ℤ) : ZMod p) = 0 := by push_cast; exact h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    have h2 : p ∣ 2 := by exact_mod_cast h1
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  have hdX : ((p * q : ℕ) : ℤ) ∣ (X * X - a) := by
    have hdp : (p : ℤ) ∣ (X * X - a) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hXp, ← hr, sub_self]
    have hdq : (q : ℤ) ∣ (X * X - a) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hXq, ← hs, sub_self]
    have := hcop.mul_dvd hdp hdq
    rwa [show ((p * q : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) by push_cast; ring]
  have hdY : ((p * q : ℕ) : ℤ) ∣ (Y * Y - a) := by
    have hdp : (p : ℤ) ∣ (Y * Y - a) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hYp, ← hr, sub_self]
    have hdq : (q : ℤ) ∣ (Y * Y - a) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hYq, neg_mul_neg, ← hs, sub_self]
    have := hcop.mul_dvd hdp hdq
    rwa [show ((p * q : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) by push_cast; ring]
  have hpXY : (p : ℤ) ∣ (X - Y) := ⟨2 * S * u, by rw [hX, hY]; ring⟩
  have hqXY : (q : ℤ) ∣ (X + Y) := ⟨2 * R * v, by rw [hX, hY]; ring⟩
  have hnqXY : ¬ ((q : ℤ) ∣ (X - Y)) := by
    intro hdvd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
    push_cast at hdvd
    rw [hXq, hYq, sub_neg_eq_add, ← two_mul] at hdvd
    exact (mul_ne_zero h2q hs0) hdvd
  have hnpXY : ¬ ((p : ℤ) ∣ (X + Y)) := by
    intro hdvd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
    push_cast at hdvd
    rw [hXp, hYp, ← two_mul] at hdvd
    exact (mul_ne_zero h2p hr0) hdvd
  refine ⟨X, Y, hdX, hdY, ?_, ?_, gcd_left p q _ hq hpXY hnqXY, gcd_right p q _ hp hqXY hnpXY⟩
  · intro hdvd
    exact hnqXY (dvd_trans ⟨(p : ℤ), by push_cast; ring⟩ hdvd)
  · intro hdvd
    exact hnpXY (dvd_trans ⟨(q : ℤ), by push_cast; ring⟩ hdvd)

end W17P486496

open W17P486496 OMA.S_mo_486496 in
theorem OMA.solution : type_of% @OMA.S_mo_486496.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro L hL
    obtain ⟨h1, h2⟩ := part1aux L hL
    omega
  · intro L hL
    exact part2aux L hL
  · intro k d ε L hε hL
    exact part3a k d ε L hε hL
  · intro pp ll hp hp2 hl hl2 hpl
    exact part3b pp ll hp hp2 hl hl2 hpl
  · intro pp qq hp hp2 hq hq2 hpq
    exact ⟨part4a pp qq hp hq hq2 hpq, fun a hpa hqa h4 => part4b pp qq hp hp2 hq hq2 hpq a hpa hqa h4⟩
