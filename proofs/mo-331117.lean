import OMAStatements.S_mo_331117
import Mathlib
-- Credit: @pankajarm

namespace OMA.X331117
open OMA.S_mo_331117 Polynomial

theorem finSum_eq : ∀ {k : Nat} (f : Fin k → Int), finSum f = ∑ i, f i
  | 0, f => by simp [finSum]
  | k + 1, f => by
    rw [finSum, finSum_eq, Fin.sum_univ_castSucc]
    rfl

def ext {n : Nat} (a : ChowPn n) (m : Nat) : Int := if h : m < n + 1 then a ⟨m, h⟩ else 0

noncomputable def P {n : Nat} (a : ChowPn n) : Polynomial Int := ∑ i : Fin (n + 1), C (a i) * X ^ (i : Nat)

theorem coeffP {n : Nat} (a : ChowPn n) (m : Nat) : (P a).coeff m = ext a m := by
  simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  unfold ext
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      have : m ≠ (b : Nat) := fun e => hb (Fin.ext e.symm)
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    have : m ≠ (b : Nat) := fun e => h (e ▸ b.isLt)
    simp [this]

abbrev R (n : Nat) := Polynomial Int ⧸ Ideal.span {(X : Polynomial Int) ^ (n + 1)}

noncomputable def phi (n : Nat) : ChowPn n →+ R n :=
  AddMonoidHom.mk' (fun a => Ideal.Quotient.mk _ (P a)) (by
    intro a b
    rw [← map_add]
    congr 1
    simp only [P, Pi.add_apply, C_add, add_mul, Finset.sum_add_distrib])

theorem phi_apply {n : Nat} (a : ChowPn n) : phi n a = Ideal.Quotient.mk _ (P a) := rfl

theorem phi_eq_iff {n : Nat} (p : Polynomial Int) (a : ChowPn n) :
    phi n a = Ideal.Quotient.mk _ p ↔ ∀ m < n + 1, ext a m = p.coeff m := by
  rw [phi_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp only [coeff_sub, coeffP, sub_eq_zero]

theorem phi_inj {n : Nat} : Function.Injective (phi n) := by
  intro a b h
  rw [phi_apply b, phi_eq_iff] at h
  funext i
  have := h i i.isLt
  rw [coeffP] at this
  simpa [ext, i.isLt] using this

theorem chowMul_ext {n : Nat} (a b : ChowPn n) (k : Fin (n + 1)) :
    chowMul a b k = (P a * P b).coeff k := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (P a).coeff i * (P b).coeff j)]
  simp only [coeffP]
  rw [chowMul, finSum_eq, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have h1 : (j : Nat) < n + 1 := by have := j.isLt; have := k.isLt; omega
  have h2 : (k : Nat) - j < n + 1 := by have := k.isLt; omega
  simp [ext, h1, h2]

theorem phi_mul {n : Nat} (a b : ChowPn n) : phi n (chowMul a b) = phi n a * phi n b := by
  rw [phi_apply a, phi_apply b, ← map_mul, phi_eq_iff]
  intro m hm
  rw [← chowMul_ext a b ⟨m, hm⟩]
  simp [ext, hm]

theorem phi_one {n : Nat} : phi n (chowOne n) = 1 := by
  rw [← map_one (Ideal.Quotient.mk _), phi_eq_iff]
  intro m hm
  rw [coeff_one]
  simp [ext, hm, chowOne]

theorem phi_pow {n : Nat} (a : ChowPn n) (m : Nat) : phi n (chowPow a m) = phi n a ^ m := by
  induction m with
  | zero => exact phi_one
  | succ m ih => rw [chowPow, phi_mul, ih]; exact (pow_succ _ _).symm

theorem phi_neg {n : Nat} (a : ChowPn n) : phi n (chowNeg a) = - phi n a := by
  rw [← map_neg]; rfl

theorem phi_add {n : Nat} (a b : ChowPn n) : phi n (chowAdd a b) = phi n a + phi n b := by
  rw [← map_add]; rfl

theorem phi_zero {n : Nat} : phi n (chowZero n) = 0 := by
  rw [← map_zero (phi n)]; rfl

theorem pillar1 (n : Nat) (a b c : ChowPn n) :
      chowAdd (chowAdd a b) c = chowAdd a (chowAdd b c) ∧
      chowAdd a b = chowAdd b a ∧
      chowAdd (chowZero n) a = a ∧
      chowAdd (chowNeg a) a = chowZero n ∧
      chowMul (chowMul a b) c = chowMul a (chowMul b c) ∧
      chowMul a b = chowMul b a ∧
      chowMul (chowOne n) a = a ∧
      chowMul a (chowAdd b c) = chowAdd (chowMul a b) (chowMul a c) ∧
      (a ⟨0, Nat.succ_pos n⟩ = 0 →
        chowMul (chowAdd (chowOne n) a) (chowInvOnePlus a) = chowOne n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i; simp [chowAdd, add_assoc]
  · funext i; simp [chowAdd, add_comm]
  · funext i; simp [chowAdd, chowZero]
  · funext i; simp [chowAdd, chowZero, chowNeg]
  · apply phi_inj; simp only [phi_mul, mul_assoc]
  · apply phi_inj; simp only [phi_mul, mul_comm]
  · apply phi_inj; simp only [phi_mul, phi_one, one_mul]
  · apply phi_inj; simp only [phi_mul, phi_add, mul_add]
  · intro h0
    apply phi_inj
    have hinv : chowInvOnePlus a = ∑ m : Fin (n + 1), chowPow (chowNeg a) m := by
      funext k
      rw [chowInvOnePlus, finSum_eq, Finset.sum_apply]
    rw [phi_mul, phi_add, phi_one, hinv, map_sum]
    simp only [phi_pow, phi_neg]
    rw [Fin.sum_univ_eq_sum_range (fun m => (-phi n a) ^ m)]
    have hx : phi n a ^ (n + 1) = 0 := by
      rw [phi_apply, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      apply pow_dvd_pow_of_dvd
      rw [X_dvd_iff, coeffP]
      simpa [ext] using h0
    have := mul_neg_geom_sum (-phi n a) (n + 1)
    have h2 : (-phi n a) ^ (n + 1) = 0 := by
      first | rw [neg_pow, hx, mul_zero] | exact (neg_pow (phi n a) (n + 1)).trans (by rw [hx, mul_zero])
    rw [sub_neg_eq_add, h2, sub_zero] at this
    exact this

theorem mul2 (a b : ChowPn 2) : chowMul a b =
    ![a 0 * b 0, a 0 * b 1 + a 1 * b 0, a 0 * b 2 + a 1 * b 1 + a 2 * b 0] := by
  funext k; fin_cases k <;> simp [chowMul, finSum]

theorem mul3 (a b : ChowPn 3) : chowMul a b =
    ![a 0 * b 0, a 0 * b 1 + a 1 * b 0, a 0 * b 2 + a 1 * b 1 + a 2 * b 0,
      a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0] := by
  funext k; fin_cases k <;> simp [chowMul, finSum]

theorem one2 : chowOne 2 = ![1, 0, 0] := by funext k; fin_cases k <;> simp [chowOne, chowH]
theorem one3 : chowOne 3 = ![1, 0, 0, 0] := by funext k; fin_cases k <;> simp [chowOne, chowH]
theorem h2 : chowH 2 = ![0, 1, 0] := by funext k; fin_cases k <;> simp [chowOne, chowH]
theorem h3 : chowH 3 = ![0, 1, 0, 0] := by funext k; fin_cases k <;> simp [chowOne, chowH]

theorem tp2 : chernTPn 2 = ![1, 3, 3] := by
  funext k; fin_cases k <;> simp [chernTPn, chowPow, mul2, one2, h2, chowAdd]
theorem tp3 : chernTPn 3 = ![1, 4, 6, 4] := by
  funext k; fin_cases k <;> simp [chernTPn, chowPow, mul3, one3, h3, chowAdd]

theorem hypA (d : Int) :
      chernFultonHypersurface 2 d ⟨0, by decide⟩ = 0 ∧
      chernFultonHypersurface 2 d ⟨1, by decide⟩ = d ∧
      chernFultonHypersurface 2 d ⟨2, by decide⟩ = d * (3 - d) ∧
      chernFultonHypersurface 3 d ⟨0, by decide⟩ = 0 ∧
      chernFultonHypersurface 3 d ⟨1, by decide⟩ = d ∧
      chernFultonHypersurface 3 d ⟨2, by decide⟩ = d * (4 - d) ∧
      chernFultonHypersurface 3 d ⟨3, by decide⟩ = d * (d * d - 4 * d + 6) := by
  simp [chernFultonHypersurface, tp2, tp3, chowInvOnePlus, finSum, chowPow, mul2, mul3, one2,
    one3, h2, h3, chowNeg, chowSmul]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem ptA : chernFultonPoint = ptClassP2 1 ∧
      blPushforward (chernFultonDivBlP2 blE) ≠ chernFultonPoint := by
  have : chernFultonPoint = ptClassP2 1 := by
    funext k; fin_cases k <;> simp [chernFultonPoint, tp2, chowInvOnePlus, finSum, chowPow,
      mul2, one2, h2, chowNeg, ptClassP2]
  refine ⟨this, ?_⟩
  rw [this]
  intro h
  have := congrFun h 2
  simp [blPushforward, chernFultonDivBlP2, blMul, blInvOnePlus, blAdd, blSub, blOne, blE,
    chernTBlP2, ptClassP2] at this

theorem p4 : (chernFultonDivBlP2 blE = ⟨0, 0, 1, 2⟩ ∧
      blPushforward (chernFultonDivBlP2 blE) = ptClassP2 2 ∧
      blPushforward (chernFultonDivBlP2 blE) ≠ ptClassP2 1) := by
  have e : chernFultonDivBlP2 blE = ⟨0, 0, 1, 2⟩ := by
    simp [chernFultonDivBlP2, blMul, blInvOnePlus, blAdd, blSub, blOne, blE, chernTBlP2]
  have e2 : blPushforward (chernFultonDivBlP2 blE) = ptClassP2 2 := by
    rw [e]; funext k; fin_cases k <;> rfl
  refine ⟨e, e2, ?_⟩
  rw [e2]; intro h; have := congrFun h 2; simp [ptClassP2] at this

theorem odd_ne (r : Int) : (r - 1) * (r - 2) ≠ 1 := by
  intro h
  have := Int.eq_one_or_neg_one_of_mul_eq_one h
  rcases this with h1 | h1 <;> [skip; skip] <;> nlinarith

theorem p5 (d r : Int) :
      chowSub (blPushforward (chernFultonDivBlP2 (reducedTotalTransform d r)))
        (chernFultonHypersurface 2 d) = ptClassP2 ((r - 1) * (r - 2)) ∧
      (blPushforward (chernFultonDivBlP2 (reducedTotalTransform d r)) =
        chernFultonHypersurface 2 d ↔ r = 1 ∨ r = 2) ∧
      (3 ≤ r →
        blPushforward (chernFultonDivBlP2 (reducedTotalTransform d r)) ≠
          chernFultonHypersurface 2 d) ∧
      chowSub
        (blPushforward (blSub chernTBlP2 (chernFultonDivBlP2 (reducedTotalTransform d r))))
        (chowSub (chernTPn 2) (chernFultonHypersurface 2 d)) =
        ptClassP2 (1 - (r - 1) * (r - 2)) ∧
      blPushforward (blSub chernTBlP2 (chernFultonDivBlP2 (reducedTotalTransform d r))) ≠
        chowSub (chernTPn 2) (chernFultonHypersurface 2 d) := by
  have hf : chernFultonHypersurface 2 d = ![0, d, d * (3 - d)] := by
    obtain ⟨a, b, c, -⟩ := hypA d
    funext k; fin_cases k
    · exact a
    · exact b
    · exact c
  have hx : chernFultonDivBlP2 (reducedTotalTransform d r) =
      ⟨0, d, -(r - 1), 3 * d - d * d + (r - 1) * (r - 2)⟩ := by
    simp only [chernFultonDivBlP2, blMul, blInvOnePlus, blAdd, blSub, blOne, chernTBlP2,
      reducedTotalTransform, ChowBlP2.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have key : ∀ y : ChowPn 2, blPushforward ⟨0, d, -(r - 1), 3 * d - d * d + (r - 1) * (r - 2)⟩
      = y ↔ (0 = y 0 ∧ d = y 1 ∧ 3 * d - d * d + (r - 1) * (r - 2) = y 2) := by
    intro y
    constructor
    · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨a, b, c⟩; funext k; fin_cases k
      · exact a
      · exact b
      · exact c
  have hT : chernTBlP2 = ⟨1, 3, -1, 4⟩ := rfl
  rw [hx, hf]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext k; fin_cases k <;> simp [chowSub, blPushforward, ptClassP2] <;> ring
  · rw [key]
    change (0 = 0 ∧ d = d ∧ 3 * d - d * d + (r - 1) * (r - 2) = d * (3 - d)) ↔ _
    constructor
    · rintro ⟨-, -, h⟩
      have : (r - 1) * (r - 2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    · rintro (h | h) <;> subst h <;> refine ⟨rfl, rfl, by ring⟩
  · intro hr; rw [Ne, key]
    change ¬ (0 = 0 ∧ d = d ∧ 3 * d - d * d + (r - 1) * (r - 2) = d * (3 - d))
    rintro ⟨-, -, h⟩; nlinarith
  · rw [tp2, hT]; funext k; fin_cases k <;> simp [chowSub, blSub, blPushforward, ptClassP2] <;> ring
  · rw [tp2, hT]; intro h; have := congrFun h 2
    simp [chowSub, blSub, blPushforward] at this
    apply odd_ne r; linarith

theorem pillar3 (x y z : ChowBlP2) (a b : ChowPn 2) :
      blAdd (blAdd x y) z = blAdd x (blAdd y z) ∧
      blAdd x y = blAdd y x ∧
      blAdd blZero x = x ∧
      blAdd (blNeg x) x = blZero ∧
      blMul (blMul x y) z = blMul x (blMul y z) ∧
      blMul x y = blMul y x ∧
      blMul blOne x = x ∧
      blMul x (blAdd y z) = blAdd (blMul x y) (blMul x z) ∧
      (x.c0 = 0 → blMul (blAdd blOne x) (blInvOnePlus x) = blOne) ∧
      blPullback (chowAdd a b) = blAdd (blPullback a) (blPullback b) ∧
      blPullback (chowMul a b) = blMul (blPullback a) (blPullback b) ∧
      blPushforward (blAdd x y) = chowAdd (blPushforward x) (blPushforward y) ∧
      blPushforward (blMul (blPullback a) x) = chowMul a (blPushforward x) := by
  obtain ⟨x0, xH, xE, xp⟩ := x
  obtain ⟨y0, yH, yE, yp⟩ := y
  obtain ⟨z0, zH, zE, zp⟩ := z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [blAdd, ChowBlP2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · simp only [blAdd, ChowBlP2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · simp [blAdd, blZero]
  · simp [blAdd, blNeg, blZero]
  · simp only [blMul, ChowBlP2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · simp only [blMul, ChowBlP2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · simp [blMul, blOne]
  · simp only [blMul, blAdd, ChowBlP2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro h
    simp only at h
    subst h
    simp only [blMul, blAdd, blOne, blInvOnePlus, blSub, ChowBlP2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · simp [blPullback, blAdd, chowAdd]
  · rw [mul2]; simp only [blPullback, blMul, ChowBlP2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring
  · funext k; fin_cases k <;> rfl
  · rw [mul2]; funext k; fin_cases k <;> simp [blPushforward, blMul, blPullback] <;> ring

end OMA.X331117

open OMA.X331117 in
theorem OMA.solution : type_of% @OMA.S_mo_331117.main :=
  ⟨pillar1, hypA, ptA, pillar3, p4, p5⟩
