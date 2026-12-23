import OMAStatements.S_mo_226227

open OMA.S_mo_226227
open Finset

namespace OMA.P_mo_226227

variable {M : Type} [AddCommGroup M]

lemma mulApp (A B : AddMonoid.End M) (v : M) : (A*B) v = A (B v) := rfl

lemma smulApp (n : ℕ) (A : AddMonoid.End M) (v : M) : (n • A) v = n • A v := rfl

lemma sumApp (s : Finset ℕ) (A : ℕ → AddMonoid.End M) (v : M) :
    (∑ i ∈ s, A i) v = ∑ i ∈ s, A i v := by
  exact AddMonoidHom.finsetSum_apply A s v

lemma rel (p : ℕ) (hp : p.Prime) (D : AddMonoid.End M)
    (hD : (D + 1)^p = 1) :
    p • D + (∑ i ∈ range (p-2), p.choose (i+2) • D^(i+2)) + D^p = 0 := by
  have H := (Commute.one_right D).add_pow p
  rw [hD] at H
  simp only [one_pow, mul_one, ← nsmul_eq_mul', Nat.cast_ofNat] at H
  rw [sum_range_succ] at H
  have he : p = p-2+1+1 := by have := hp.two_le; omega
  conv at H => rhs; lhs; rw [he]
  rw [sum_range_succ', sum_range_succ'] at H
  simp only [Nat.choose_zero_right, pow_zero, one_nsmul, Nat.choose_self,
    Nat.choose_one_right, pow_one, Nat.cast_ofNat] at H
  rw [show p-2+1+1 = p by omega] at H
  have H' := congrArg (fun t : AddMonoid.End M => t - 1) H.symm
  abel_nf at H' ⊢
  simpa only [Nat.choose_one_right, pow_one, Nat.nsmul_eq_mul, mul_one, add_assoc, add_comm, add_left_comm] using H'

lemma powV (D : AddMonoid.End M) (g : M) (a b : ℕ)
    (h : (D^a) g = 0) (hab : a ≤ b) : (D^b) g = 0 := by
  rw [show b = (b-a)+a by omega, pow_add, mulApp, h, map_zero]

lemma kill (p : ℕ) (hp : p.Prime) (D : AddMonoid.End M)
    (hD : (D + 1)^p = 1) (g : M) (hg : (D^p) g = 0) :
    p • D g = 0 := by
  have hr := rel p hp D hD
  suffices H : ∀ n (v : M), (D^n) v = 0 → (D^p) v = 0 → p • D v = 0 by
    exact H p g hg hg
  intro n
  induction n with
  | zero =>
    intro v hv _
    simp only [pow_zero, AddMonoid.End.one_apply] at hv
    simp [hv]
  | succ n ih =>
    intro v hv hvp
    have hnv : (D^n) (D v) = 0 := by
      simpa [pow_succ, mulApp] using hv
    have hpv : (D^p) (D v) = 0 := by
      rw [← mulApp, ← pow_succ, pow_succ', mulApp, hvp, map_zero]
    have h := ih (D v) hnv hpv
    have hs : ∀ i ∈ range (p-2), p.choose (i+2) • (D^(i+2)) v = 0 := by
      intro i hi
      obtain ⟨c,hc⟩ := hp.dvd_choose_self (k := i+2) (by omega)
        (by have := mem_range.mp hi; omega)
      have Hpow : (D^(i+2)) v = (D^i) (D (D v)) := by
        rw [pow_add, mulApp, pow_succ, mulApp, pow_one]
      rw [hc, mul_comm p c, mul_smul, Hpow, ← map_nsmul, h, map_zero, smul_zero]
    have H := DFunLike.congr_fun hr v
    change (p • D) v + (∑ i ∈ range (p-2), p.choose (i+2) • D^(i+2)) v + (D^p) v = 0 at H
    rw [smulApp, sumApp, hvp] at H
    simp only [smulApp] at H
    rw [Finset.sum_eq_zero hs, add_zero, add_zero] at H
    exact H

lemma weighted (p : ℕ) (hp : p.Prime) (D : AddMonoid.End M)
    (hD : (D+1)^p = 1) (f : M) (m j : ℕ)
    (hf : (D^(j+1+m*(p-1))) f = 0) :
    p^m • (D^(j+1)) f = 0 := by
  induction m generalizing j with
  | zero => simpa using hf
  | succ m ih =>
    let v := p^m • (D^j) f
    have hv : (D^p) v = 0 := by
      change (D^p) (p^m • (D^j) f) = 0
      rw [map_nsmul, ← mulApp, ← pow_add]
      have he : p+j = (p+j-1)+1 := by have := hp.two_le; omega
      rw [he]
      apply ih
      convert hf using 3 <;> rw [Nat.succ_mul] <;> have := hp.two_le <;> omega
    have H := kill p hp D hD v hv
    change p • D (p^m • (D^j) f) = 0 at H
    rw [map_nsmul, ← mulApp, ← pow_succ', ← mul_smul, ← pow_succ'] at H
    exact H

variable {V G : Type} [AddCommGroup V] [AddCommGroup G]

def shift (h : V) : AddMonoid.End (V → G) where
  toFun f x := f (x+h)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma shiftpow (h : V) (n : ℕ) (f : V → G) (x : V) :
    ((shift h)^n) f x = f (x+n • h) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mulApp]
    change ((shift h)^n) f (x+h) = _
    rw [ih, succ_nsmul]
    congr 1
    abel

lemma vanPow (h : V) (n : ℕ) (f : V → G) (hf : Vanish n f) :
    (((shift h : AddMonoid.End (V → G)) - 1)^n) f = 0 := by
  induction n generalizing f with
  | zero => exact funext hf
  | succ n ih =>
    rw [pow_succ, mulApp]
    apply ih
    exact hf h

end OMA.P_mo_226227

open OMA.P_mo_226227

theorem OMA.solution : type_of% @OMA.S_mo_226227.main := by
  intro p hp k d G _ f hf x
  have hprime := hp.out
  have hp2 := hprime.two_le
  let D := (shift x : AddMonoid.End ((Fin k → ZMod p) → G)) - 1
  have hD : (D+1)^p = 1 := by
    dsimp [D]
    rw [sub_add_cancel]
    ext g y
    rw [shiftpow]
    have hpx : p • x = 0 := by
      ext i
      exact ZModModule.char_nsmul_eq_zero p (x i)
    simp [hpx]
  let m := (d+p-2)/(p-1)
  have hm : d ≤ m*(p-1) := by
    dsimp [m]
    have H := Nat.mod_add_div (d+p-2) (p-1)
    have H' := Nat.mod_lt (d+p-2) (show 0 < p-1 by omega)
    rw [Nat.mul_comm (p-1)] at H
    omega
  have H := weighted p hprime D hD f m 0
    (powV D f (d+1) (0+1+m*(p-1)) (vanPow x (d+1) f hf) (by omega))
  have HH := congrFun H 0
  change p^m • (f (0+x) - f 0) = 0 at HH
  simpa [m] using HH
