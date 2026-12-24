import OMAStatements.S_mo_185823
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_185823

namespace OMA.P_mo_185823

variable { S : Type } [Ring S]

theorem inverse_difference {a b p q : S} (hp : p * a = 1) (hq : b * q = 1) :
    p - q = p * (b - a) * q := by
  rw [mul_sub, sub_mul, mul_assoc p b q, hp, hq, mul_one, one_mul]

theorem commute_inverse {x a p : S} (h : Commute x a) (hap : a * p = 1)
    (hpa : p * a = 1) : Commute x p := by
  show x * p = p * x
  calc
    x * p = p * ((a * x) * p) := by rw [← mul_assoc p (a * x), ← mul_assoc p a x, hpa, one_mul]
    _ = p * x := by rw [← h.eq, mul_assoc x a p, hap, mul_one]

theorem eigen_inverse {a p q r v : S} (hp : p * a = 1) (hr : r * q = 1)
    (hc : Commute r p) (hv : a * v = q * v) : p * v = r * v := by
  calc
    p * v = p * (r * (q * v)) := by rw [← mul_assoc r q v, hr, one_mul]
    _ = r * v := by rw [← hv, ← mul_assoc p r, ← hc.eq, mul_assoc, ← mul_assoc p a, hp, one_mul]

end OMA.P_mo_185823

open OMA.P_mo_185823

theorem OMA.solution : type_of% @OMA.S_mo_185823.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F S _ _ ι hs hc s t A p q hp hq
    have hst : Commute (ι s - A) (ι t - A) :=
      Commute.sub_left ((show Commute (ι s) (ι t) from hc _ _).sub_right (hc _ _))
        ((show Commute (ι t) A from hc _ _).symm.sub_right (Commute.refl A))
    have hd : (ι t - A) - (ι s - A) = ι (t - s) := by rw [hs]; abel
    refine ⟨?_, (commute_inverse (commute_inverse hst.symm hp.1 hp.2).symm hq.1 hq.2).eq⟩
    rw [inverse_difference hp.2 hq.1, hd, ← hc (t - s) p, mul_assoc]
  · intro F S _ _ ι s A B p q hp hq
    have hd : (ι s - B) - (ι s - A) = A - B := by abel
    exact ⟨by rw [inverse_difference hp.2 hq.1, hd],
      by
        calc
          p - q = -(q - p) := by abel
          _ = q * (A - B) * p := by
            rw [inverse_difference hq.2 hp.1, show (ι s - A) - (ι s - B) = B - A by abel]
            simp only [mul_sub, sub_mul]
            abel⟩
  · intro F S _ _ ι hs hc R t B hid hcomm hRB hBR s
    let D := ι (s - t)
    have hd : ι s - (ι t - B) = B + D := by dsimp [D]; rw [hs]; abel
    have h := hid t s
    change R t - R s = D * (R t * R s) at h
    have hleft : 1 - B * R s = D * R s := by
      have he := congrArg (B * ·) h
      change B * (R t - R s) = B * (D * (R t * R s)) at he
      rwa [mul_sub, hBR, ← mul_assoc B D, ← hc (s - t) B, mul_assoc D B,
        ← mul_assoc B (R t), hBR, one_mul] at he
    have hright : 1 - R s * B = R s * D := by
      have he := congrArg (· * B) h
      change (R t - R s) * B = (D * (R t * R s)) * B at he
      rw [sub_mul, hRB, hcomm s, mul_assoc D, mul_assoc (R s), hRB, mul_one] at he
      exact he.trans (hc (s - t) (R s))
    exact ⟨by rw [hd, add_mul, ← hleft]; abel, by rw [hd, mul_add, ← hright]; abel⟩
  · intro F S _ _ ι R hc hid hcomm
    have hk (s t : F) (x : S) (hx : R t * x = 0) : R s * x = 0 := by
      have he : (R s - R t) * x = (ι (t - s) * (R s * R t)) * x :=
        congrArg (· * x) (hid s t)
      rwa [sub_mul, hx, sub_zero, mul_assoc, mul_assoc, hx, mul_zero, mul_zero] at he
    have him (s t : F) (x : S) : R t * ((1 + ι (t - s) * R s) * x) = R s * x := by
      have he : R t * (1 + ι (t - s) * R s) = R s := by
        rw [mul_add, mul_one, ← mul_assoc, ← hc (t - s) (R t), mul_assoc,
          ← hcomm s t, ← hid s t]
        abel
      rw [← mul_assoc, he]
    exact ⟨fun s t x => ⟨hk t s x, hk s t x⟩,
      fun s t y => ⟨fun ⟨x, hx⟩ => ⟨_, (him s t x).trans hx⟩,
        fun ⟨x, hx⟩ => ⟨_, (him t s x).trans hx⟩⟩⟩
  · intro F S _ _ ι h1 hs hm hc s lam mu A p v g hp
    refine ⟨?_, ?_, ?_⟩
    · intro hv hn
      apply eigen_inverse hp.2 (q := ι (s - lam))
      · rw [← hm, inv_mul_cancel₀ (sub_ne_zero.mpr hn), h1]
      · exact hc _ _
      · rw [sub_mul, hv, hs, sub_mul]
    · intro hv hn
      have he := eigen_inverse hp.1 (q := ι mu) (r := ι mu⁻¹)
        (by rw [← hm, inv_mul_cancel₀ hn, h1]) (hc _ _) hv
      rw [sub_mul] at he
      rw [hs, sub_mul, ← he]
      abel
    · intro ha hg
      exact (commute_inverse (Commute.sub_right (hg s) ha) hp.1 hp.2).eq
  · intro F S _ _ ι h1 hm hc s A p n hn hp
    have hstep (k : ℕ) : ι s * ι (s⁻¹ ^ (k + 1)) = ι (s⁻¹ ^ k) := by
      rw [← hm, pow_succ' (s⁻¹), ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    have he (k : ℕ) : (ι s - A) * neumannSum ι s A k = 1 - ι (s⁻¹ ^ k) * A ^ k := by
      induction k with
      | zero => simp [neumannSum, h1]
      | succ k ih =>
        rw [neumannSum, mul_add, ih, sub_mul, ← mul_assoc (ι s), hstep,
          ← mul_assoc A, ← hc _ A, mul_assoc, ← pow_succ' A]
        abel
    refine ⟨he n, ?_⟩
    have h := congrArg (p * ·) (he n)
    change p * ((ι s - A) * neumannSum ι s A n) = p * (1 - ι (s⁻¹ ^ n) * A ^ n) at h
    rw [← mul_assoc p, hp.2, one_mul, mul_sub, mul_one, ← mul_assoc p,
      ← hc (s⁻¹ ^ n) p, mul_assoc] at h
    have ha : Commute A (ι s - A) :=
      (show Commute (ι s) A from hc _ _).symm.sub_right (Commute.refl A)
    rw [← ((commute_inverse ha hp.1 hp.2).pow_left n).eq] at h
    rw [h]
    abel
  · intro F S _ _ ι conj star hneg hc h1 hm hs hn hi i A R hci hA hR
    let X := A - ι i
    let Y := A - ι (-i)
    let P := -R
    have hYP : Y * P = 1 := by rw [← hR.1]; dsimp [Y, P]; noncomm_ring
    have hPY : P * Y = 1 := by rw [← hR.2]; dsimp [Y, P]; noncomm_ring
    have hXY : Commute X Y := by
      apply Commute.sub_left
      · exact (Commute.refl A).sub_right (show Commute (ι (-i)) A from hc _ _).symm
      · exact (show Commute (ι i) A from hc _ _).sub_right (hc _ _)
    have hstarX : star X = Y := by dsimp [X, Y]; rw [hs, hA, hi, hci]
    have hstarY : star Y = X := by
      dsimp [X, Y]
      rw [hs, hA, hneg, hn, hi, hci, hneg, neg_neg]
    have hXQ : X * star P = 1 := by simpa only [hm, hstarY, h1] using congrArg star hPY
    have hQX : star P * X = 1 := by simpa only [hm, hstarY, h1] using congrArg star hYP
    change X * P * star (X * P) = 1 ∧ star (X * P) * (X * P) = 1
    rw [hm, hstarX]
    constructor
    · rw [(commute_inverse hXY hYP hPY).eq, mul_assoc P X, ← mul_assoc X,
        hXQ, one_mul, hPY]
    · rw [← mul_assoc (star P * Y), mul_assoc (star P) Y X, ← hXY.eq,
        ← mul_assoc (star P) X Y, hQX, one_mul, hYP]
