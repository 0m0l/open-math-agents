import OMAStatements.S_mo_325090

open OMA.S_mo_325090

namespace OMA.P_mo_325090

def residual (x : CuspRep) : ZMod 2 × ZMod 2 := (x.val.1, x.val.2)

lemma residual_ne_zero (x : CuspRep) : residual x ≠ 0 := by
  intro hx
  obtain ⟨u, v, h⟩ := x.property
  have := congrArg (Int.cast : ℤ → ZMod 2) h
  have a : (x.val.1 : ZMod 2) = 0 := congrArg Prod.fst hx
  have b : (x.val.2 : ZMod 2) = 0 := congrArg Prod.snd hx
  simp [a, b] at this

def symbol (x y : CuspRep) : ZMod 2 × ZMod 2 :=
  residual x - residual y

lemma symbol_isSymbol : IsSymbol symbol where
  respectsCusp x x' y y' hx hy := by
    have key : ∀ x y : CuspRep, sameCusp x y → residual x = residual y := fun x y h =>
      (by decide : ∀ s t : ZMod 2 × ZMod 2, s ≠ 0 → t ≠ 0 → s.1 * t.2 = s.2 * t.1 → s = t)
        _ _ (residual_ne_zero x) (residual_ne_zero y)
        (by simpa [residual] using congrArg (Int.cast : ℤ → ZMod 2) h)
    simp only [symbol, key _ _ hx, key _ _ hy]
  triangle _ _ _ := sub_add_sub_cancel ..
  equivariant a b c d h x y := by
    ext <;> simp [symbol, residual, transformCusp, transform] <;> ring

lemma fin : ∀ a b c d v w s t : ZMod 2, d * v - b * w = s → a * w - c * v = t →
    transform d (-b) (-c) a (v, w) = (s, t) := by unfold transform; decide

lemma value(p : ℕ) (hp : p.Prime) (a b c d : ℤ) (hd : a * d - b * c = p)
    (h : a * d - b * c ≠ 0) (x : CuspRep) :
    heckeTerm a b c d h (fun x _ => residual x) x x =
      if p = 2 then
        if transform (a : ZMod 2) b c d (residual x) = 0 then residual x else 0
      else residual x := by
  have e1 : (Int.gcd _ _ : ℤ) * (imageCusp a b c d h x).val.1 = a * x.val.1 + b * x.val.2 :=
    Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have e2 : (Int.gcd _ _ : ℤ) * (imageCusp a b c d h x).val.2 = c * x.val.1 + d * x.val.2 :=
    Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  change transform _ _ _ _ (residual (imageCusp a b c d h x)) = _
  have hw := residual_ne_zero (imageCusp a b c d h x)
  unfold residual at hw ⊢
  generalize (imageCusp a b c d h x).val = w at *
  change (Int.gcd (a * x.val.1 + b * x.val.2) (c * x.val.1 + d * x.val.2) : ℤ) * _ = _ at e1
  change (Int.gcd (a * x.val.1 + b * x.val.2) (c * x.val.1 + d * x.val.2) : ℤ) * _ = _ at e2
  generalize Int.gcd (a * x.val.1 + b * x.val.2) (c * x.val.1 + d * x.val.2) = g at e1 e2
  have f1 : (g : ℤ) * (d * w.1 - b * w.2) = p * x.val.1 := by
    linear_combination d * e1 - b * e2 + x.val.1 * hd
  have f2 : (g : ℤ) * (a * w.2 - c * w.1) = p * x.val.2 := by
    linear_combination a * e2 - c * e1 + x.val.2 * hd
  have m1 := congrArg (Int.cast : ℤ → ZMod 2) f1
  have m2 := congrArg (Int.cast : ℤ → ZMod 2) f2
  have n1 := congrArg (Int.cast : ℤ → ZMod 2) e1
  have n2 := congrArg (Int.cast : ℤ → ZMod 2) e2
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast] at m1 m2 n1 n2
  have hr := residual_ne_zero x
  unfold residual at hr
  split_ifs with hp2 hz
  · subst hp2
    obtain ⟨u, t, hut⟩ := x.property
    have hg : g ∣ 2 := Int.natCast_dvd_natCast.mp
      ⟨u * (d * w.1 - b * w.2) + t * (a * w.2 - c * w.1), by
        linear_combination (-u) * f1 - t * f2 - 2 * hut⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp hg with rfl | rfl
    · rw [Nat.cast_one, one_mul] at n1 n2
      exact absurd (by rw [n1, n2]; exact hz) hw
    · have k : d * w.1 - b * w.2 = x.val.1 := by push_cast at f1; linarith
      have l : a * w.2 - c * w.1 = x.val.2 := by push_cast at f2; linarith
      replace k := congrArg (Int.cast : ℤ → ZMod 2) k
      replace l := congrArg (Int.cast : ℤ → ZMod 2) l
      simp only [Int.cast_sub, Int.cast_mul] at k l
      exact fin _ _ _ _ _ _ _ _ k l
  · simp only [transform, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, ← n1, ← n2] at hz
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) g with hg | hg
    · simp [hg] at hz
    · have : ((2 : ℕ) : ZMod 2) = 0 := rfl
      simp only [hg, hp2, this, one_mul, zero_mul] at m1 m2
      exact fin _ _ _ _ _ _ _ _ m1 m2
  · have hp1 : (p : ZMod 2) = 1 :=
      ZMod.natCast_eq_one_iff_odd.mpr (hp.odd_of_ne_two hp2)
    simp only [hp1, one_mul] at m1 m2
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) g with hg | hg
    · simp [hg] at m1 m2
      simp [← m1, ← m2] at hr
    · rw [hg, one_mul] at m1 m2
      exact fin _ _ _ _ _ _ _ _ m1 m2

lemma symbol_eigen (p : ℕ) (hp : p.Prime) (x y : CuspRep) :
    heckePrime p hp symbol x y = (if p = 2 then (1 : ZMod 2) else 0) • symbol x y := by
  have boundary (x : CuspRep) : heckePrime p hp (fun x _ => residual x) x x =
      (if p = 2 then (1 : ZMod 2) else 0) • residual x := by
    unfold heckePrime
    rw [value p hp _ _ _ _ (by ring)]
    simp only [fun j : Fin p => value p hp 1 j 0 p (by ring)]
    by_cases h2 : p = 2
    · subst h2
      simp only [if_true, Fin.sum_univ_two, one_smul]
      exact (by decide : ∀ x : ZMod 2 × ZMod 2, x ≠ 0 →
        (if transform 0 0 0 1 x = 0 then x else 0) +
          ((if transform 1 0 0 0 x = 0 then x else 0) +
           (if transform 1 1 0 0 x = 0 then x else 0)) = x) _ (residual_ne_zero x)
    · simp only [if_neg h2]
      rw [zero_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← succ_nsmul',
        ← Nat.cast_smul_eq_nsmul (ZMod 2), Nat.cast_add_one,
        ZMod.natCast_eq_one_iff_odd.mpr (hp.odd_of_ne_two h2),
        show (1 + 1 : ZMod 2) = 0 from rfl, zero_smul]
  have hterm (a b c d : ℤ) (h : a * d - b * c ≠ 0) :
      heckeTerm a b c d h symbol x y = heckeTerm a b c d h (fun x _ => residual x) x x -
        heckeTerm a b c d h (fun x _ => residual x) y y := by
    ext <;> simp [heckeTerm, symbol, transform] <;> ring
  rw [symbol, smul_sub, ← boundary, ← boundary]
  simp only [heckePrime, hterm, Finset.sum_sub_distrib, sub_add_sub_comm]

end OMA.P_mo_325090

open OMA.P_mo_325090

theorem OMA.solution : type_of% @OMA.S_mo_325090.main := by
  let i : CuspRep := ⟨(1, 0), 1, 0, by norm_num⟩
  let j : CuspRep := ⟨(0, 1), 0, 1, by norm_num⟩
  have one : (symbol i j).1 = 1 := by simp [symbol, OMA.P_mo_325090.residual, i, j]
  refine ⟨symbol, symbol_isSymbol, ⟨i, j, fun hz => ?_⟩, symbol_eigen, ?_⟩
  · simp [hz] at one
  · intro R _ _ _ K _ base red F hF hlift
    have h := congrArg Prod.fst (hlift i j)
    have hd : (-1 : ℤ) * (-1) - 0 * 0 = 1 := by norm_num
    have fixed (z : CuspRep) : sameCusp (transformCusp (-1) 0 0 (-1) hd z) z := by
      simp only [sameCusp, transformCusp, transform]
      ring
    have he := hF.equivariant (-1) 0 0 (-1) hd i j
    rw [hF.respectsCusp _ _ _ _ (fixed i) (fixed j)] at he
    have h0 := congrArg Prod.fst he
    simp [transform, CharZero.eq_neg_self_iff] at h0
    simp [h0, one] at h
