import OMAStatements.S_mo_486496
import Mathlib

open OMA.S_mo_486496
namespace Recovery

lemma qr (a : ℤ) (p : ℕ) [NeZero p] :
    isQuadResMod a p ↔ IsSquare (a : ZMod p) := by
  simp only [isQuadResMod, ← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_eq_zero]
  constructor
  · rintro ⟨x, h⟩
    exact ⟨x.val, h.symm⟩
  · rintro ⟨x, h⟩
    exact ⟨⟨x.val, x.val_lt⟩, by simpa using h.symm⟩

lemma recip {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2) (hq : q ≠ 2) :
    quadSplitCount (primeDisc q) p = 2 ↔ isQuadResMod p q := by
  have e : legendreSym p (primeDisc q) = legendreSym q p := by
    rw [legendreSym.quadratic_reciprocity' hp hq, pow_mul, primeDisc, legendreSym.mul,
      ← ZMod.χ₄_eq_neg_one_pow ((Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp),
      ← legendreSym.at_neg_one hp]
    simp [legendreSym, map_pow]
  simp only [quadSplitCount, ite_eq_left_iff, OfNat.one_ne_ofNat, imp_false, not_not,
    qr, ← not_iff_not, ← legendreSym.eq_neg_one_iff, e]

lemma signProd {k p : ℕ} [Fact p.Prime] (d : Fin k → ℤ)
    (hd : ∀ j, ¬ (p : ℤ) ∣ d j) (S : Finset (Fin k)) :
    (2 : ℤ) * quadSplitCount (∏ j ∈ S, d j) p - 3 =
      ∏ j ∈ S, quadCharSign (d j) p := by
  have h (a : ℤ) (ha : (a : ZMod p) ≠ 0) : quadCharSign a p = legendreSym p a := by
    unfold quadCharSign
    split
    · exact ((legendreSym.eq_one_iff p ha).mpr ((qr a p).mp ‹_›)).symm
    · exact ((legendreSym.eq_neg_one_iff p).mpr (mt (qr a p).mpr ‹_›)).symm
  have hn (j) : (d j : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hd j)
  have ht : ((∏ j ∈ S, d j : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hn j
  rw [show (2 : ℤ) * quadSplitCount (∏ j ∈ S, d j) p - 3 =
    quadCharSign (∏ j ∈ S, d j) p by unfold quadSplitCount quadCharSign; split <;> decide,
    h _ ht]
  simp [fun j => h _ (hn j), legendreSym, map_prod]

lemma walsh {k p : ℕ} [Fact p.Prime] (d ε : Fin k → ℤ)
    (he : ∀ j, ε j = 1 ∨ ε j = -1) (hd : ∀ j, ¬ (p : ℤ) ∣ d j) :
    (∑ S : Finset (Fin k), (∏ j ∈ S, ε j) *
      (2 * (quadSplitCount (∏ j ∈ S, d j) p : ℤ) - 3)) =
    if ∀ j, quadCharSign (d j) p = ε j then (2 : ℤ)^k else 0 := by
  simp only [signProd d hd, ← Finset.prod_mul_distrib]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  split
  next h =>
    simp only [h]
    have e (j) : 1 + ε j * ε j = 2 := by rcases he j with hj | hj <;> norm_num [hj]
    simp [e]
  next h =>
    obtain ⟨j, hj⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    unfold quadCharSign at *
    rcases he j with e | e <;> by_cases hh : isQuadResMod (d j) p <;>
      simp [hh, e] at hj ⊢

lemma step (d : ℤ) (p : ℕ) (L : List ℕ) (c : ℤ) :
    c * (2 * (omegaQuad d (p :: L) : ℤ) - 3 * omegaQ (p :: L)) =
    c * (2 * (quadSplitCount d p : ℤ) - 3) +
    c * (2 * (omegaQuad d L : ℤ) - 3 * omegaQ L) := by
  simp [omegaQuad, omegaQ]
  ring

lemma bounds (L : List ℕ) : omegaQ L ≤ omegaQuad (-1) L ∧ omegaQuad (-1) L ≤ 2 * omegaQ L := by
  induction L with
  | nil => simp [omegaQ, omegaQuad]
  | cons p L ih =>
    simp [omegaQ, omegaQuad] at *
    unfold quadSplitCount at *
    split <;> omega

lemma counts {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    quadSplitCount (-1) p = (if p % 4 = 3 then 1 else 2) ∧
    quadSplitCount 2 p = (if p % 8 = 1 ∨ p % 8 = 7 then 2 else 1) ∧
    quadSplitCount (-2) p = (if p % 8 = 1 ∨ p % 8 = 3 then 2 else 1) := by
  simp [quadSplitCount, qr, ZMod.exists_sq_eq_neg_one_iff, ZMod.exists_sq_eq_two_iff hp,
    ZMod.exists_sq_eq_neg_two_iff hp, ite_not]

lemma liftPair {p q : ℕ} [NeZero p] [NeZero q] (hc : p.Coprime q)
    (u : ZMod p) (v : ZMod q) : ∃ x : ℤ, (x : ZMod p) = u ∧ (x : ZMod q) = v := by
  let e := ZMod.chineseRemainder hc
  let t := e.symm (u, v)
  refine ⟨t.val, ?_⟩
  have h : e (t.val : ZMod (p*q)) = (u, v) := by
    rw [ZMod.natCast_zmod_val]
    exact e.apply_symm_apply _
  rw [map_natCast] at h
  simp only [Int.cast_natCast]
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

lemma factors {p q : ℕ} [Fact q.Prime] (x : ℤ)
    (hp : (x : ZMod p) = 0) (hq : (x : ZMod q) ≠ 0) :
    ¬ ((p*q : ℕ) : ℤ) ∣ x ∧ Int.gcd x ((p*q : ℕ) : ℤ) = p := by
  simp only [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at hp hq
  have hc := (Nat.Prime.coprime_iff_not_dvd (show q.Prime from Fact.out)).mpr hq
  rw [Int.natCast_dvd, Int.gcd, Int.natAbs_natCast, hc.gcd_mul_right_cancel_right,
    Nat.gcd_eq_right hp]
  exact ⟨fun h => hq (dvd_trans (dvd_mul_left _ _) h), rfl⟩

lemma charNe {p : ℕ} [Fact p.Prime] (h : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rwa [ringChar.eq (ZMod p) p]

lemma root {p q : ℕ} (hc : p.Coprime q) (x a : ℤ)
    (hp : (x : ZMod p) * x = a) (hq : (x : ZMod q) * x = a) :
    ((p*q : ℕ) : ℤ) ∣ x*x-a := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply (ZMod.chineseRemainder hc).injective
  rw [map_intCast, map_zero]
  ext <;> simp [hp, hq]

lemma twice {p : ℕ} [Fact p.Prime] (h : p ≠ 2) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    {u : ZMod p} (hu : (a : ZMod p) = u * u) : u + u ≠ 0 := by
  rw [← two_mul]
  apply mul_ne_zero (Ring.two_ne_zero (charNe h))
  intro e
  apply ha
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hu, e, zero_mul]

end Recovery

open Recovery

theorem OMA.solution : type_of% @OMA.S_mo_486496.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro L hl
    induction L with
    | nil => simp [omegaQ, omegaQuad]
    | cons p L ih =>
      obtain ⟨hp, h2⟩ := hl p (by simp)
      let : Fact p.Prime := ⟨hp⟩
      specialize ih (fun r hr => hl r (by simp [hr]))
      have ho := hp.mod_two_eq_one_iff_ne_two.mpr h2
      obtain ⟨a, b, c⟩ := counts h2
      have hb := bounds L
      simp only [omegaQ, omegaQuad, List.length_cons, List.map_cons, List.sum_cons] at ih hb ⊢
      rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h
      all_goals simp [a, h] <;> omega
  · intro L hl
    induction L with
    | nil => simp [omegaQ, omegaQuad]
    | cons p L ih =>
      obtain ⟨hp, h2⟩ := hl p (by simp)
      let : Fact p.Prime := ⟨hp⟩
      specialize ih (fun r hr => hl r (by simp [hr]))
      have ho := hp.mod_two_eq_one_iff_ne_two.mpr h2
      obtain ⟨a, b, c⟩ := counts h2
      simp only [omegaQ, omegaQuad, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
      rcases (show p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 by omega) with h | h | h | h <;>
        have h4 : p % 4 = (p % 8) % 4 := by omega
      all_goals simp [a, b, c, h4, h] at ih ⊢ <;> omega
  · intro k d ε L he hl
    induction L with
    | nil => simp [omegaQ, omegaQuad]
    | cons p L ih =>
      obtain ⟨hp, hd⟩ := hl p (by simp)
      let : Fact p.Prime := ⟨hp⟩
      specialize ih (fun r hr => hl r (by simp [hr]))
      simp only [step, Finset.sum_add_distrib, walsh d ε he hd, ← ih]
      by_cases h : ∀ j, quadCharSign (d j) p = ε j
      · simp [h, mul_add, add_comm]
      · simp [h]
  · intro p q hp h2 hq h3 _
    let : Fact p.Prime := ⟨hp⟩
    let : Fact q.Prime := ⟨hq⟩
    exact recip h2 h3
  · intro p q hp h2 hq h3 hn
    let : Fact p.Prime := ⟨hp⟩
    let : Fact q.Prime := ⟨hq⟩
    have hc := (Nat.coprime_primes hp hq).mpr hn
    constructor
    · obtain ⟨v, hv⟩ := quadraticChar_exists_neg_one (charNe h3)
      have ns := quadraticChar_neg_one_iff_not_isSquare.mp hv
      have nv : v ≠ 0 := by rintro rfl; exact ns (by simp)
      obtain ⟨d, dp, dq⟩ := liftPair hc 1 v
      refine ⟨d, ?_, ?_, ?_⟩
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, dp]
        exact one_ne_zero
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, dq]
        exact nv
      · simp [omegaQuad, quadSplitCount, qr, dp, dq, ns]
    · intro a ap aq ha
      have hab : isQuadResMod a p ∧ isQuadResMod a q := by
        simp only [omegaQuad, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          quadSplitCount] at ha
        split_ifs at ha <;> first | exact ⟨by assumption, by assumption⟩ | omega
      obtain ⟨u, hu⟩ := (qr a p).mp hab.1
      obtain ⟨v, hv⟩ := (qr a q).mp hab.2
      obtain ⟨x, xp, xq⟩ := liftPair hc u v
      obtain ⟨y, yp, yq⟩ := liftPair hc u (-v)
      have hm := factors (p := p) (q := q) (x-y) (by simp [xp, yp])
        (by simpa only [Int.cast_sub, xq, yq, sub_neg_eq_add] using twice h3 aq hv)
      have hs := factors (p := q) (q := p) (x+y) (by simp [xq, yq])
        (by simpa only [Int.cast_add, xp, yp] using twice h2 ap hu)
      rw [Nat.mul_comm q p] at hs
      exact ⟨x, y, root hc x a (by rw [xp, hu]) (by rw [xq, hv]),
        root hc y a (by rw [yp, hu]) (by rw [yq, neg_mul_neg, hv]),
        hm.1, hs.1, hm.2, hs.2⟩
