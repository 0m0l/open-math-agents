import OMAStatements.S_mo_310427
import Mathlib

-- Problem: mo-310427
-- Upstream: https://mathoverflow.net/questions/310427
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_310427
open OMA.S_mo_310427
variable {k : ℕ}

lemma sums (f : Fin k → ℤ) : isum k f = ∑ i, f i := by
  induction k with
  | zero => simp [isum]
  | succ n ih => rw [isum, ih, Fin.sum_univ_castSucc]; rfl

lemma form (D E : PicDiv k) :
    inter D E = D.deg * E.deg - ∑ i, D.mult i * E.mult i := by
  rw [inter, sums]

lemma self (D : PicDiv k) :
    inter D D = D.deg ^ 2 - ∑ i, D.mult i ^ 2 := by simp [form, sq]

lemma degA (D : PicDiv k) :
    inter D (antiCanonK k) = 3 * D.deg - ∑ i, D.mult i := by
  simp [form, antiCanonK, mul_comm]

lemma negK (D : PicDiv k) : inter D (canonK k) = -inter D (antiCanonK k) := by
  simp [form, canonK, antiCanonK, Finset.sum_neg_distrib]; ring

lemma symmI (D E : PicDiv k) : inter D E = inter E D := by simp [form, mul_comm]

lemma addI (D E F : PicDiv k) :
    inter D (picAdd E F) = inter D E + inter D F := by
  simp only [form, picAdd, mul_add, Finset.sum_add_distrib]
  ring

lemma parity (x : ℤ) : Even (x * (x+1)) := by
  rw [Int.even_iff]
  rcases Int.emod_two_eq_zero_or_one x with h|h <;>
    simp [Int.mul_emod, Int.add_emod, h]

lemma rr (D : PicDiv k) : 2 * chiRR D = 2 + inter D D + inter D (antiCanonK k) := by
  have h : Even (inter D (picAdd D (antiCanonK k))) := by
    rw [form]
    apply Even.sub
    · change Even (D.deg * (D.deg + 3))
      rw [show D.deg * (D.deg + 3) = D.deg * (D.deg + 1) + 2 * D.deg by ring]
      exact (parity D.deg).add (even_two.mul_right _)
    · rw [even_iff_two_dvd]
      exact Finset.dvd_sum fun i _ => even_iff_two_dvd.mp (parity (D.mult i))
  obtain ⟨x,hx⟩ := h
  unfold chiRR
  rw [addI] at hx ⊢
  omega

lemma bound (D : PicDiv k) :
    (3 * D.deg - inter D (antiCanonK k)) ^ 2 ≤
      (k : ℤ) * (D.deg ^ 2 - inter D D) := by
  rw [degA, self, sub_sub_cancel, sub_sub_cancel]
  simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := D.mult))

lemma extD {D E : PicDiv k} (h : D.deg = E.deg) (g : ∀ i, D.mult i = E.mult i) :
    D = E := by
  cases D; cases E; congr; first | exact h | exact funext g

lemma aa (k : ℕ) : inter (antiCanonK k) (antiCanonK k) = 9 - (k : ℤ) := by
  rw [degA]; simp [antiCanonK]

lemma posE (E : PicDiv k) (h : IsMinusOneClass E) :
    inter (antiCanonK k) E = 1 := by
  rw [symmI]
  have t := h.2
  rw [negK] at t
  omega

lemma ampleA (hk : k ≤ 8) : IsNumericallyAmpleDP k (antiCanonK k) := by
  exact ⟨by norm_num [antiCanonK], by rw [aa]; omega, fun E h => (posE E h).ge⟩

section
variable {a b c : Fin k} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
include ab ac bc

lemma reflectI (D E : PicDiv k) :
    inter (cremona a b c D) E =
    inter D E + (D.deg - D.mult a - D.mult b - D.mult c) *
      (E.deg - E.mult a - E.mult b - E.mult c) := by
  let t := D.deg - D.mult a - D.mult b - D.mult c
  have h (i : Fin k) : (cremona a b c D).mult i * E.mult i =
      D.mult i * E.mult i + (if i = a then t * E.mult a else 0) +
      (if i = b then t * E.mult b else 0) + (if i = c then t * E.mult c else 0) := by
    by_cases ha : i = a
    · subst i; simp [cremona, ab, ac, t, add_mul]
    by_cases hb : i = b
    · subst i; simp [cremona, ha, bc, t, add_mul]
    by_cases hc : i = c
    · subst i; simp [cremona, ha, hb, t]; ring
    simp [cremona, ha, hb, hc]
  simp only [form, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  dsimp [cremona, t]
  ring

lemma isoI (D E : PicDiv k) :
    inter (cremona a b c D) (cremona a b c E) = inter D E := by
  rw [reflectI ab ac bc, symmI D, reflectI ab ac bc, symmI E D]
  simp [cremona]
  ring

omit ab ac bc in
lemma invol (D : PicDiv k) : cremona a b c (cremona a b c D) = D := by
  apply extD
  · simp [cremona]; ring
  intro i
  simp [cremona]
  split <;> ring

lemma fixK (D : PicDiv k) : inter (cremona a b c D) (canonK k) = inter D (canonK k) := by
  rw [reflectI ab ac bc]
  norm_num [canonK]

end

lemma positive {D : PicDiv k} (h : IsNumericallyAmpleDP k D) (hk : k ≤ 8) :
    1 ≤ inter D (antiCanonK k) := by
  have b := bound D
  have hd := h.1
  have hs := h.2.1
  have h8 : (k : ℤ) ≤ 8 := by omega
  by_contra! hn
  have hn' : inter D (antiCanonK k) ≤ 0 := by omega
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le hn',
    mul_le_mul_of_nonneg_right h8 (sq_nonneg D.deg),
    mul_nonneg (Int.natCast_nonneg k) hs.le]

lemma uniqueD (D : PicDiv k) (t : ℤ)
    (ht : inter D (antiCanonK k) = t * (9 - k))
    (hs : inter D D = t^2 * (9 - k)) (hd : D.deg = 3*t) :
    D = picSmul t (antiCanonK k) := by
  apply extD (by simp [picSmul, antiCanonK, hd, mul_comm])
  intro i
  have z : ∑ j, (D.mult j - t)^2 = 0 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [degA, hd] at ht
    rw [self, hd] at hs
    linear_combination -hs + 2*t*ht
  have hi := Finset.single_le_sum (f := fun j => (D.mult j - t)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  simp only [picSmul, antiCanonK, mul_one]
  nlinarith

lemma seven (D : PicDiv 7) (h : IsNumericallyAmpleDP 7 D)
    (ht : inter D (antiCanonK 7) ≤ 2) : D = antiCanonK 7 := by
  have hp := positive h (by decide)
  have b := bound D
  norm_num at b
  have r := rr D
  have s := h.2.1
  have u : inter D (antiCanonK 7) = 2 := by
    by_contra hn
    rw [show inter D (antiCanonK 7) = 1 by omega] at b
    nlinarith [sq_nonneg (2*D.deg - 3)]
  rw [u] at b
  have v : inter D D = 2 := by
    have : inter D D ≤ 2 := by nlinarith [sq_nonneg (D.deg - 3)]
    omega
  have w : D.deg = 3 := by nlinarith
  have e := uniqueD D 1 (by norm_num; exact u) (by norm_num; exact v) (by omega)
  simpa [picSmul, antiCanonK] using e

lemma eight (D : PicDiv 8) (h : IsNumericallyAmpleDP 8 D)
    (ht : inter D (antiCanonK 8) ≤ 2) :
    D = antiCanonK 8 ∨ D = picSmul 2 (antiCanonK 8) := by
  have hp := positive h (by decide)
  have b := bound D
  norm_num at b
  have r := rr D
  have s := h.2.1
  rcases show inter D (antiCanonK 8) = 1 ∨ inter D (antiCanonK 8) = 2 by omega with u|u
  · rw [u] at b
    have v : inter D D = 1 := by nlinarith [sq_nonneg (D.deg - 3)]
    have w : D.deg = 3 := by nlinarith
    have e := uniqueD D 1 (by norm_num; exact u) (by norm_num; exact v) (by omega)
    left
    simpa [picSmul, antiCanonK] using e
  rw [u] at b
  have v : inter D D ≤ 4 := by nlinarith [sq_nonneg (D.deg - 6)]
  by_cases q : inter D D = 2
  · let E := picAdd D (canonK 8)
    have de : inter D E = 0 := by unfold E; rw [addI, negK, q, u]; norm_num
    have ae : inter E (antiCanonK 8) = 1 := by
      rw [symmI, addI, negK, aa, symmI _ D, u]; norm_num
    have he : IsMinusOneClass E := by
      refine ⟨?_, by rw [negK, ae]⟩
      change inter E (picAdd D _) = _
      rw [addI, symmI E D, de, negK, ae]; norm_num
    have := h.2.2 E he
    omega
  right
  have y : inter D D = 4 := by omega
  exact uniqueD D 2 (by norm_num; exact u) (by norm_num; exact y) (by nlinarith)

lemma multPos {D : PicDiv k} (h : IsNumericallyAmpleDP k D) (i : Fin k) :
    1 ≤ D.mult i := by
  let E : PicDiv k := ⟨0, fun j => if j = i then -1 else 0⟩
  have he : IsMinusOneClass E := by
    unfold IsMinusOneClass
    rw [negK, degA, self]
    simp [E, apply_ite (fun x : ℤ => x ^ 2)]
  simpa [form, E, mul_ite] using h.2.2 E he

lemma three {D : PicDiv k} (h : IsNumericallyAmpleDP k D) (hk : 2 ≤ k) :
    3 ≤ D.deg := by
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have ij : i ≠ j := by simp [i,j]
  let E : PicDiv k := ⟨1, fun l => (if l = i then 1 else 0) + (if l = j then 1 else 0)⟩
  have em (l : Fin k) : E.mult l ^ 2 = E.mult l := by
    by_cases hl : l = i
    · subst l; simp [E, ij]
    simp [E, hl]
  have he : IsMinusOneClass E := by
    unfold IsMinusOneClass
    rw [negK, degA, self]
    simp only [em]
    simp [E, Finset.sum_add_distrib]
  have x := h.2.2 E he
  simp [form, E, mul_add, mul_ite, Finset.sum_add_distrib] at x
  have := multPos h i
  have := multPos h j
  omega

lemma six {D : PicDiv 6} (h : IsNumericallyAmpleDP 6 D)
    (ht : inter D (antiCanonK 6) ≤ 3) : D = antiCanonK 6 := by
  have m (i : Fin 6) : 1 ≤ 2 * D.deg - (∑ j, D.mult j) + D.mult i := by
    let E : PicDiv 6 := ⟨2, fun j => if j = i then 0 else 1⟩
    have he : IsMinusOneClass E := by
      fin_cases i <;> norm_num [IsMinusOneClass, E, inter, canonK, isum]
    have x := h.2.2 E he
    have e (j : Fin 6) : D.mult j * E.mult j =
        D.mult j - (if j = i then D.mult j else 0) := by
      simp [E]; split <;> simp
    rw [form] at x
    simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at x
    change 1 ≤ D.deg * 2 - _ at x
    omega
  have z := Finset.sum_le_sum (s := Finset.univ) (fun i _ => m i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at z
  rw [degA] at ht
  have d := three h (by decide)
  apply extD (by change D.deg = 3; omega)
  have f : ∀ i ∈ Finset.univ, (1 : ℤ) ≤ D.mult i := fun i _ => multPos h i
  exact fun i => ((Finset.sum_eq_sum_iff_of_le f).mp
    (by simp; omega) i (Finset.mem_univ i)).symm

lemma small (hk : 1 ≤ k) (hk' : k ≤ 6) (D : PicDiv k) (h : IsNumericallyAmpleDP k D)
    (ht : inter D (antiCanonK k) ≤ 3) : k = 6 ∧ D = antiCanonK k := by
  by_cases e : k = 6
  · subst k; exact ⟨rfl, six h ht⟩
  have hd := h.1
  have hs := h.2.1
  have b := bound D
  have l : (3*D.deg - 3)^2 ≤ (3*D.deg - inter D (antiCanonK k))^2 := by
    gcongr; omega
  by_cases e5 : k = 5
  · subst k
    let E : PicDiv 5 := ⟨2, fun _ => 1⟩
    have x := h.2.2 E (by norm_num [IsMinusOneClass, E, inter, canonK, isum])
    simp [form, E] at x
    rw [degA] at ht
    have := three h (by decide)
    omega
  have q : 0 ≤ D.deg ^ 2 - inter D D := by
    rw [self, sub_sub_cancel]; positivity
  by_cases e1 : k = 1
  · subst k
    have p := multPos h 0
    have dd : 2 ≤ D.deg := by
      simp [self] at hs
      nlinarith
    norm_num at b
    exfalso
    nlinarith
  have dd := three h (by omega)
  have u := mul_le_mul_of_nonneg_right (show (k : ℤ) ≤ 4 by omega) q
  exfalso
  nlinarith

lemma twice (E : PicDiv k) :
    inter (picSmul 2 (antiCanonK k)) E = 2 * inter (antiCanonK k) E := by
  simp [form, picSmul, mul_sub, mul_assoc, Finset.mul_sum]

lemma ampleTwo : IsNumericallyAmpleDP 8 (picSmul 2 (antiCanonK 8)) := by
  refine ⟨by decide, by decide, fun E h => ?_⟩
  rw [twice, posE E h]
  decide

lemma chiA (k : ℕ) : chiRR (antiCanonK k) = 10 - (k : ℤ) := by
  have r := rr (antiCanonK k)
  rw [aa] at r
  omega

end OMA.Aux_mo_310427

open OMA.S_mo_310427 OMA.Aux_mo_310427

theorem OMA.solution : type_of% @OMA.S_mo_310427.main := by
  refine ⟨?_, ?_, fun k _ hk => ⟨ampleA hk, chiA k⟩, ?_, ?_, by decide, ?_,
    ⟨by decide, by decide, ampleTwo, by decide, by decide, by decide⟩,
    ⟨by decide, fun E h => (posE E h).ge, by decide, ?_⟩, ?_⟩
  · intro k D
    constructor
    · norm_num [form, canonK]
    rw [rr, self, degA, sums]
    simp only [add_mul, one_mul, Finset.sum_add_distrib, sq]
    ring
  · intro k a b c ab ac bc
    have iso := isoI ab ac bc
    have fix := fixK ab ac bc
    refine ⟨invol, iso, ?_, ?_, ?_, ?_⟩
    · apply extD
      · norm_num [cremona, canonK]
      intro i
      norm_num [cremona, canonK]
    · intro E
      rw [IsMinusOneClass, iso, fix]
      rfl
    · intro R
      rw [IsRootClass, iso, fix]
      rfl
    · intro D
      have r := rr (cremona a b c D)
      have f := fix D
      rw [negK, negK] at f
      rw [iso] at r
      have := rr D
      omega
  · intro k hk hk' D h
    by_cases ht : inter D (antiCanonK k) ≤ 3
    · obtain ⟨rfl, rfl⟩ := small hk hk' D h ht
      decide
    have := rr D
    have := h.2.1
    omega
  · intro D
    have f := seven D
    refine ⟨fun h => ?_, ?_⟩
    · by_contra! hn
      have e := f h (by omega)
      rw [e, aa] at hn
      norm_num at hn
    · exact Iff.intro (fun h => f h.1 h.2) (by rintro rfl; exact ⟨ampleA (by decide), by decide⟩)
  · intro D
    refine ⟨fun h => positive h (by decide), ⟨fun h => eight D h.1 h.2, ?_⟩⟩
    rintro (rfl | rfl)
    · exact ⟨ampleA (by decide), by decide⟩
    · exact ⟨ampleTwo, by decide⟩
  · intro h
    have := h.2.1
    rw [aa] at this
    norm_num at this
  · intro k hk
    have r := rr (ampleFamily k)
    rw [self, degA] at r ⊢
    simp [ampleFamily] at r ⊢
    have h : (1 : ℤ) ≤ k := by omega
    exact ⟨by nlinarith, by omega, by nlinarith [sq_nonneg ((k : ℤ) - 1)]⟩
