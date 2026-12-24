import OMAReductions.R_mo_326138_R2

-- Step mo-326138.R2.H1
-- Credit: @a458312

/-!
A factorial shift inserts a further omitted integer without changing
any old square-divisibility witnesses. Translation by a new factorial
then yields bounded spacing. No distribution result is needed.
-/

namespace ImageGaps
open OMA.S_mo_326138 (sqfPart)
variable {x : ℕ}

def Damped (x : ℕ) := ∃ d : ℕ, 2 ≤ d ∧ d*d ∣ x

lemma sf_le (x : ℕ) : sqfPart x ≤ x := Nat.div_le_self _ _

/-- Make a gap as long and as far to the right as desired.
A shift by a multiple of (L+m)! preserves the m old witnesses,
and the next point is made a multiple of ((L+m)!+1)^2. -/
theorem gap (K m : ℕ) : ∃ L ≥ K, ∀ x : ℕ, L < x → x ≤ L+m → Damped x := by
  induction m with
  | zero => exact ⟨K,le_rfl,fun x a b => by omega⟩
  | succ m ih =>
    obtain ⟨L,hL,h⟩ := ih
    let P := Nat.factorial (L+m)
    let T := (L+m+1)*P*(P+2)
    refine ⟨L+T,by omega,?_⟩
    intro x a b
    by_cases last : x=L+T+(m+1)
    · refine ⟨P+1,by have := Nat.factorial_pos (L+m);unfold P;omega,L+m+1,?_⟩
      rw [last]
      unfold T
      ring
    obtain ⟨d,hd,dvd⟩ := h (x-T) (by omega) (by omega)
    have dvdP : d*d ∣ P := dvd.trans (Nat.dvd_factorial (by omega) (by omega))
    have dvdT : d*d ∣ T := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvdP _) _
    exact ⟨d,hd,by simpa only [Nat.sub_add_cancel (by omega : T ≤ x)] using dvd_add dvd dvdT⟩

/-- Factor the normalization and show that no non-trivial
square can be extracted from it a second time. -/
theorem normalized (hx : 0 < x) :
    0 < sqfPart x ∧ ¬ Damped (sqfPart x) ∧
      ∃ d : ℕ, 1 ≤ d ∧ x = d*d*sqfPart x := by
  let r := Nat.findGreatest (fun j => j*j ∣ x) x
  have a : 1 ≤ x := hx
  have b : 1*1 ∣ x := by simp
  have lo : 1 ≤ r := Nat.le_findGreatest (P:=fun j => j*j ∣ x) a b
  have dvd : r*r ∣ x := Nat.findGreatest_spec (P:=fun j => j*j ∣ x) a b
  have eq : x = r*r*sqfPart x := by
    change x = r*r*(x/r^2)
    rw [sq, Nat.mul_div_cancel' dvd]
  refine ⟨?_,?_,r,lo,eq⟩
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at eq
    omega
  rintro ⟨d,hd,z,hz⟩
  have u : (r*d)*(r*d) ∣ x := by
    refine ⟨z,?_⟩
    calc
      x = r*r*sqfPart x := eq
      _ = r*r*(d*d*z) := by rw [hz]
      _ = r*d*(r*d)*z := by ring
  have le : r*d ≤ x :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0<r*d)).trans (Nat.le_of_dvd hx u)
  have := show r*d ≤ r from Nat.le_findGreatest (P:=fun j => j*j ∣ x) le u
  nlinarith

/-- Repeat the whole excluded interval with a single period. -/
theorem translated (m : ℕ) :
    ∃ L P : ℕ, 0 < P ∧ ∀ k n : ℕ,
      sqfPart n ≤ L+k*P ∨ L+k*P+m < sqfPart n := by
  obtain ⟨L,_,h⟩ := gap 0 m
  let P := Nat.factorial (L+m)
  refine ⟨L,P,Nat.factorial_pos _,?_⟩
  intro k n
  by_contra! hbad
  have pos := show 0 < n by have := sf_le n;omega
  obtain ⟨d,hd,dvd⟩ := h (sqfPart n-k*P) (by omega) (by omega)
  have div : d*d ∣ P := dvd.trans (Nat.dvd_factorial (by omega) (by omega))
  have dn : d*d ∣ k*P := dvd_mul_of_dvd_right div _
  exact (normalized pos).2.1 ⟨d,hd,by
    simpa only [Nat.sub_add_cancel (by omega : k*P ≤ sqfPart n)] using dvd_add dvd dn⟩

end ImageGaps

theorem OMA.solution : OMA.R_mo_326138_R2.H1 := by
  intro m
  obtain ⟨L,P,hp,h⟩ := ImageGaps.translated m
  refine ⟨L+P,fun x => ?_⟩
  have sm : x/P*P ≤ x := Nat.div_mul_le_self x P
  have gt := Nat.mod_lt x hp
  have eq := Nat.mod_add_div x P
  rw [mul_comm P (x/P)] at eq
  refine ⟨L+(x/P+1)*P,?_,?_,h _⟩ <;> rw [Nat.succ_mul] <;> omega
