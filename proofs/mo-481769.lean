import OMAStatements.S_mo_481769
import Mathlib

-- Problem: mo-481769
-- Upstream: https://mathoverflow.net/questions/481769
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_481769

namespace OMA.Aux_mo_481769

lemma cop {a b : ℕ} (h : Coprime a b) : Nat.Coprime a b := by
  obtain ⟨u,v,e⟩ := h
  exact Nat.isCoprime_iff_coprime.mp ⟨u,v,by rwa [mul_comm u, mul_comm v]⟩

lemma uniq {a b x y : ℕ} (h : Coprime a b) (hx : x < a*b) (hy : y < a*b)
    (e : x % a = y % a) (f : x % b = y % b) : x = y := by
  have t : x % (a*b) = y % (a*b) :=
    (Nat.modEq_and_modEq_iff_modEq_mul (cop h)).mp ⟨e,f⟩
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at t

variable {G : GroupData} {g : G.carrier} {d m : ℕ}

lemma addP (a b : ℕ) :
    gpow G g (a+b) = G.mul (gpow G g a) (gpow G g b) := by
  induction b with
  | zero => exact (G.mul_one _).symm
  | succ b ih => rw [Nat.add_succ, gpow, ih, G.mul_assoc, gpow]

lemma mulP (a b : ℕ) : gpow G (gpow G g a) b = gpow G g (a*b) := by
  induction b with
  | zero => rw [Nat.mul_zero, gpow, gpow]
  | succ b ih => rw [gpow, ih, Nat.mul_succ, addP]

lemma red (h : HasExactOrder G g (d*m)) (k : ℕ) :
    gpow G (gpow G g d) (k % m) = gpow G (gpow G g d) k := by
  have per : Function.Periodic (gpow G (gpow G g d)) m := by
    intro n
    rw [addP, mulP d m, h.2.1, G.mul_one]
  exact per.map_mod_nat k

lemma injP (hd : 0 < d) (hm : 0 < m) (h : HasExactOrder G g (d*m))
    (i j : ℕ) (e : gpow G (gpow G g d) i = gpow G (gpow G g d) j) :
    i % m = j % m := by
  have t := (red h i).trans (e.trans (red h j).symm)
  rw [mulP, mulP] at t
  exact Nat.eq_of_mul_eq_mul_left hd (h.2.2 _ _
    (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt i hm) hd)
    (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt j hm) hd) t)

end OMA.Aux_mo_481769

open OMA.Aux_mo_481769

theorem OMA.solution : type_of% @OMA.S_mo_481769.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b r s ha hb h
    exact ⟨⟨_, Nat.chineseRemainder_lt_mul (cop h) r s ha.ne' hb.ne',
      (Nat.chineseRemainder (cop h) r s).property⟩, fun _ _ => uniq h⟩
  · intro G g z a b x ha hb h ord hx hz
    subst z
    have rev : HasExactOrder G g (b*a) := by rwa [Nat.mul_comm]
    have e := red rev x
    have f := red ord x
    constructor
    · constructor
      · rw [e, mulP, mulP, Nat.mul_comm]
      · rw [f, mulP, mulP, Nat.mul_comm]
    · intro y hy u v
      rw [red rev, mulP, mulP, Nat.mul_comm x] at u
      rw [red ord, mulP, mulP, Nat.mul_comm x] at v
      exact uniq h hy hx (injP hb ha rev y x (by rwa [mulP, mulP]))
        (injP ha hb ord y x (by rwa [mulP, mulP]))
  · intro G g d m hd hm h
    refine ⟨?_, injP hd hm h, ?_⟩
    · intro k
      constructor
      · rw [mulP, mulP, Nat.mul_comm]
      · rw [mulP k d, mulP, Nat.mul_assoc, Nat.mul_comm k, ← mulP, h.2.1]
        induction k with
        | zero => rfl
        | succ k ih => rw [gpow, ih, G.one_mul]
    · intro k
      refine ⟨k % (d*m) / m, (Nat.div_lt_iff_lt_mul hm).mpr
        (Nat.mod_lt k (Nat.mul_pos hd hm)), ?_⟩
      have t := Nat.mod_add_div (k % (d*m)) m
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left m d), Nat.mul_comm m] at t
      exact t.symm
  · intro F a p d m _ e h
    constructor
    · rwa [mulP]
    · rwa [mulP d m, ← e, mulP]
