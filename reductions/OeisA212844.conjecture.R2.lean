import FormalConjectures.OEIS.«212844»
import Mathlib.FieldTheory.Finite.Basic

/-! Reduction of A212844 to affine exponential congruences and local halving.
Credit: @Zihanbubu (Codex, gpt-6.2-astra). -/
namespace OMA.R_OeisA212844_conjecture_R2
open OeisA212844
/-- Affine exponential congruences have a progression of diagonal solutions. -/
def H1 : Prop := ∀ r A c : ℕ, 0 < r → 0 < A → ∃ v P : ℕ, 0 < P ∧
  ∀ j : ℕ, v+P*j ≡ A*2^(v+P*j)+c [MOD r]

/-- Repair one failed halving step. When the half-index works there is nothing to repair. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Even (a n) → a n ≠ 2*a (n/2) →
  ∃ s : ℕ, 0 < s ∧ a s = a n / 2

theorem powerCong {m s : ℕ} (h : 2^s ≡ 1 [MOD m]) {x y : ℕ} (e : x ≡ y [MOD s]) :
    2^x ≡ 2^y [MOD m] := by
  have red (a : ℕ) : 2^a ≡ 2^(a%s) [MOD m] := by
    calc
      2^a = 2^(a%s+s*(a/s)) := by rw [Nat.mod_add_div]
      _ = 2^(a%s)*(2^s)^(a/s) := by rw [pow_add,pow_mul]
      _ ≡ 2^(a%s) [MOD m] := by simpa using (h.pow (a/s)).mul_left (2^(a%s))
  exact (red x).trans ((show x%s=y%s from e) ▸ (red y).symm)

theorem progression (hf : H1) {m h w : ℕ} (hm : Odd m) (lt : h < m)
    (base : 2^w ≡ h [MOD m]) :
    ∃ v P, 0 < P ∧ ∀ j, let t := v+P*j
      a (2^t*m) = 2^t*h := by
  have mp : 0 < m := by omega
  let r := m.totient
  have rp : 0 < r := Nat.totient_pos.mpr mp
  have unit : Nat.Coprime 2 m := hm.coprime_two_left
  have phi := Nat.ModEq.pow_totient unit
  let c := r*(w+1)+2-w
  have cw : (c+w) ≡ 2 [MOD r] := by
    have z : c+w=r*(w+1)+2 := by dsimp [c];have := Nat.le_mul_of_pos_left (w+1) rp;omega
    simp [z,Nat.ModEq]
  obtain ⟨v,P,hP,f⟩ := hf r m c rp mp
  refine ⟨v,P,hP,?_⟩
  intro j
  let t := v+P*j
  have sol : t ≡ m*2^t+c [MOD r] := f j
  have ee : t+w ≡ m*2^t+2 [MOD r] := (sol.add_right w).trans (by simpa [Nat.add_assoc] using cw.add_left (m*2^t))
  have bound : t ≤ m*2^t+2 := by have := Nat.lt_two_pow_self (n:=t);nlinarith
  let E := m*2^t+2-t
  have eqE : E+t=m*2^t+2 := Nat.sub_add_cancel bound
  have e : w ≡ E [MOD r] := Nat.ModEq.add_right_cancel' t (by simpa [Nat.add_comm w t,eqE] using (show w+t ≡ E+t [MOD r] by rw [eqE,Nat.add_comm w t];exact ee))
  have rem := ((powerCong phi e.symm).trans base).mul_left' (2^t)
  change 2^(2^t*m+2)%(2^t*m)=2^t*h
  have exp : 2^t*m+2=t+E := by rw [Nat.mul_comm,← eqE,Nat.add_comm]
  rw [exp,pow_add]
  exact Nat.mod_eq_of_modEq rem (Nat.mul_lt_mul_of_pos_left lt (by positivity))

theorem everyOddRay (hf : H1) {h : ℕ} (odd : Odd h) :
    ∃ m v P, Odd m ∧ h < m ∧ 0 < P ∧ ∀ j, a (2^(v+P*j)*m)=2^(v+P*j)*h := by
  let w := h+2
  have pw : 2*h < 2^w := by
    have q := Nat.lt_two_pow_self (n:=h)
    dsimp [w];rw [pow_add];norm_num;nlinarith
  let m := 2^w-h
  have eq : m+h=2^w := Nat.sub_add_cancel (by omega)
  have ev : Even (2^w) := ⟨2^(h+1), by dsimp [w];rw [pow_succ]; omega⟩
  have oddm : Odd m := by rw [Nat.odd_iff];rcases odd with ⟨k,hk⟩;rcases ev with ⟨b,hb⟩;omega
  obtain ⟨v,P,hP,hv⟩ := progression hf oddm (show h < m by omega)
    (show 2^w ≡ h [MOD m] by rw [← eq];simp [Nat.ModEq])
  exact ⟨m,v,P,oddm,by omega,hP,hv⟩

theorem halve (hh : H2) {k n : ℕ} (hn : 0 < n) (val : a n = 2*k) :
    ∃ s, 0 < s ∧ a s=k := by
  by_cases nz : k=0
  · exact ⟨1,by decide,by subst k;decide⟩
  have hn2 : 2≤n := by
    by_contra! hl
    have eq : n=1 := by omega
    rw [eq,OeisA212844.a_1] at val
    omega
  by_cases ok : a n=2*a (n/2)
  · exact ⟨n/2,by omega,by omega⟩
  obtain ⟨s,hs,e⟩ := hh n hn2 ⟨k,by omega⟩ ok
  exact ⟨s,hs,by omega⟩

theorem descend (hh : H2) (b k : ℕ) :
    (∃ n, 0 < n ∧ a n=2^b*k) → ∃ s, 0 < s ∧ a s=k := by
  induction b with
  | zero => simpa
  | succ b ih =>
    rintro ⟨n,hn,val⟩
    apply ih
    apply halve hh hn
    simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using val

theorem main : H1 → H2 → type_of% @OeisA212844.conjecture := by
  intro hf hh k
  by_cases z : k=0
  · exact ⟨1,by decide,by subst k;decide⟩
  obtain ⟨e,h,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd z
  obtain ⟨m,v,P,_,hm,hP,f⟩ := everyOddRay hf odd
  let t := v+P*e
  have ge : e≤t := by dsimp [t];have := Nat.le_mul_of_pos_left e hP;omega
  apply descend hh (t-e) k
  refine ⟨2^t*m,Nat.mul_pos (by positivity) (by omega),?_⟩
  rw [eq,← Nat.mul_assoc,← pow_add,Nat.sub_add_cancel ge]
  exact f e

end OMA.R_OeisA212844_conjecture_R2



