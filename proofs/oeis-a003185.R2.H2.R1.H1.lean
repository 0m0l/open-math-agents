import OMAReductions.R_oeis_a003185_R2_H2_R1
import Mathlib

/- The starting S and T formulas use the approach in the merged
proofs/oeis-a003185.R2.H2.lean, licensed under Apache-2.0.
We keep the principal square root in the Euclidean recursion to retain
the full eta multiplier, including its sign. -/

namespace Eta96
open Complex ModularForm UpperHalfPlane Function Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped ModularForm MatrixGroups

structure Four where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Inhabited

def Four.den (M : Four) (z : ℂ) := (M.c : ℂ)*z+M.d
noncomputable def Four.mob (M : Four) (z : ℂ) := ((M.a : ℂ)*z+M.b)/M.den z
def Four.good (M : Four) := 0 < M.c ∨ M.c = 0 ∧ M.d = 1

private lemma den_range {M : Four} (h : M.good) {z : ℂ} (hz : 0 < z.im) :
    M.den z ≠ 0 ∧ 0 ≤ (M.den z).arg ∧ (M.den z).arg < Real.pi := by
  rcases h with h | ⟨hc,hd⟩
  · have hp : 0 < (M.den z).im := by simp [Four.den]; positivity
    exact ⟨by rintro he; simp [he] at hp, arg_nonneg_iff.mpr hp.le,
      arg_lt_pi_iff.mpr (Or.inr hp.ne')⟩
  · simp [Four.den,hc,hd,Real.pi_pos]

private lemma sqrt_quot {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxa : 0 ≤ x.arg) (hxb : x.arg < Real.pi) (hya : 0 ≤ y.arg) (hyb : y.arg < Real.pi) :
    Complex.sqrt (x/y) * Complex.sqrt y = Complex.sqrt x := by
  have e : cexp (Complex.log x - Complex.log y) = x/y := by rw [Complex.exp_sub, exp_log hx,exp_log hy]
  have l : Complex.log (x/y) = Complex.log x - Complex.log y := by
    rw [←e,Complex.log_exp] <;> simp only [sub_im,log_im] <;> linarith
  rw [sqrt_eq_exp (div_ne_zero hx hy),sqrt_eq_exp hy,sqrt_eq_exp hx,l,←Complex.exp_add]
  congr 1
  ring

noncomputable def chi (u : ℤ) : ℂ := ZMod.stdAddChar (N := 24) (u : ZMod 24)

private lemma chi_add (u v : ℤ) : chi (u+v) = chi u * chi v := by
  simp [chi, AddChar.map_add_eq_mul]

private lemma chi_S : chi (-3) = (Complex.sqrt Complex.I)⁻¹ := by
  rw [chi,ZMod.stdAddChar_coe,sqrt_eq_exp Complex.I_ne_zero, Complex.log_I, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

private lemma eta_translate (q : ℤ) (z : ℂ) : ModularForm.eta ((q:ℂ)+z) =
    chi q * ModularForm.eta z := by
  have qp : Periodic.qParam 1 ((q:ℂ)+z) = Periodic.qParam 1 z := by
    simp only [Periodic.qParam,Complex.ofReal_one,div_one,mul_add,Complex.exp_add]
    rw [mul_comm _ (q:ℂ),Complex.exp_int_mul_two_pi_mul_I,one_mul]
  have pref : Periodic.qParam 24 ((q:ℂ)+z) = chi q * Periodic.qParam 24 z := by
    rw [chi,ZMod.stdAddChar_coe]
    simp only [Periodic.qParam,← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [ModularForm.eta,eta_q,qp,pref,mul_assoc]

def Four.next (M : Four) (q : ℤ) : Four := ⟨M.c,M.d,q*M.c-M.a,q*M.d-M.b⟩

/-- A bounded checker for a negative continued fraction. A successful result
carries its own analytic proof, independently of the recursion bound. -/
def phase : ℕ → Four → Option ℤ
  | 0, _ => none
  | n+1, M =>
    if M.c = 0 ∧ M.a = 1 ∧ M.d = 1 then some M.b
    else if 0 < M.c then
      let q := -((-M.a)/M.c)
      (phase n (M.next q)).map (q-3+·)
    else none

private lemma phase_sound {n : ℕ} {M : Four} {p : ℤ} (hp : phase n M = some p) :
    M.good ∧ ∀ (z : ℂ), 0 < z.im → 0 < (M.mob z).im ∧
      ModularForm.eta (M.mob z) = chi p * Complex.sqrt (M.den z) * ModularForm.eta z := by
  induction n generalizing M p with
  | zero => simp [phase] at hp
  | succ n ih =>
    rw [phase] at hp
    split at hp
    · rename_i hb
      obtain ⟨hc,ha,hd⟩ := hb
      cases hp
      refine ⟨Or.inr ⟨hc,hd⟩, fun z hz => ?_⟩
      simpa [Four.mob,Four.den,ha,hc,hd,add_comm] using
        And.intro hz (eta_translate M.b z)
    · split at hp
      · rename_i hc
        let q := -((-M.a)/M.c)
        let N := M.next q
        change (phase n N).map (q-3+·) = some p at hp
        cases he : phase n N with
        | none => simp [he] at hp
        | some r =>
          have pe : q-3+r=p := by simpa [he] using hp
          obtain ⟨hn,prev⟩ := ih he
          refine ⟨Or.inl hc,fun z hz => ?_⟩
          obtain ⟨hy,et⟩ := prev z hz
          obtain ⟨dx,ax,bx⟩ := den_range (M:=M) (Or.inl hc) hz
          obtain ⟨dy,ay,b_y⟩ := den_range hn hz
          have ny : N.mob z = M.den z / N.den z := rfl
          have nz : N.mob z ≠ 0 := by rw [ny]; exact div_ne_zero dx dy
          have mob : M.mob z = (q:ℂ) + (-(N.mob z)⁻¹) := by
            rw [ny,inv_div]
            unfold Four.mob
            field_simp
            dsimp [N,Four.next,Four.den]
            push_cast
            ring
          have hs : ModularForm.eta (-(N.mob z)⁻¹) =
              chi (-3) * (Complex.sqrt (N.mob z) * ModularForm.eta (N.mob z)) := by
            rw [chi_S]
            simpa [neg_div] using ModularForm.eta_comp_eq_csqrt_I_inv hy
          rw [mob]
          constructor
          · simp only [add_im,intCast_im,zero_add,neg_im,inv_im,neg_div,neg_neg]
            exact div_pos hy (normSq_pos.mpr nz)
          · rw [eta_translate,hs,et,←pe,chi_add,sub_eq_add_neg,chi_add]
            have sq := sqrt_quot dx dy ax bx ay b_y
            rw [←ny] at sq
            rw [←sq]
            ring
      · contradiction

def Four.times (M N : Four) : Four :=
  ⟨M.a*N.a+M.b*N.c,M.a*N.b+M.b*N.d,M.c*N.a+M.d*N.c,M.c*N.b+M.d*N.d⟩

def Four.det (M : Four) := M.a*M.d-M.b*M.c
def Four.minus (M : Four) : Four := ⟨-M.a,-M.b,-M.c,-M.d⟩
def Four.scaled (M : Four) (m : ℕ) : Four := ⟨M.a,m*M.b,M.c/m,M.d⟩

def levels : List ℕ := [1,2,3,4,6,8,12,16,24,32,48,96]

private lemma covered {m : ℕ} (hd : m ∣ 96) : m ∈ levels := by
  have bound := Nat.le_of_dvd (by decide : 0 < 96) hd
  have cert : ∀ j : Fin 97, j.val ∣ 96 → j.val ∈ levels := by decide +kernel
  exact cert ⟨m,by omega⟩ hd

structure Generator where
  mat : Four
  u : ℤ
  v : ℤ
  s : ℤ
  t : ℤ
  k : ℤ
  deriving Inhabited

def Generator.form (g : Generator) (m : ℕ) : ℤ :=
  g.u*m + g.v*(96/m:ℕ) + 12*g.s*padicValNat 2 m + 12*g.t*padicValNat 3 m + 2*g.k

def Generator.check (g : Generator) : Bool :=
  decide (g.mat.det = 1 ∧ g.mat.c % 96 = 0) &&
  levels.all (fun m =>
    decide (g.mat.c/(m:ℤ)*m = g.mat.c) &&
    ((phase 56 (g.mat.scaled m)).map (· % 24) == some (g.form m % 24)))

private def representatives : Array (Array Four) := #[
  #[⟨1,0,0,1⟩, ⟨0,-1,1,0⟩, ⟨0,-1,1,1⟩, ⟨0,-1,1,-1⟩, ⟨0,-1,1,2⟩, ⟨0,-1,1,-2⟩, ⟨-1,0,2,-1⟩, ⟨0,-1,1,3⟩],
  #[⟨1,0,2,1⟩, ⟨0,-1,1,-3⟩, ⟨-1,1,2,-3⟩, ⟨-1,0,3,-1⟩, ⟨0,-1,1,4⟩, ⟨1,1,2,3⟩, ⟨1,0,3,1⟩, ⟨0,-1,1,-4⟩],
  #[⟨-1,-1,3,2⟩, ⟨-1,2,2,-5⟩, ⟨-1,1,3,-4⟩, ⟨-1,0,4,-1⟩, ⟨0,-1,1,5⟩, ⟨1,-1,3,-2⟩, ⟨1,2,2,5⟩, ⟨1,1,3,4⟩],
  #[⟨1,0,4,1⟩, ⟨0,-1,1,-5⟩, ⟨-1,-2,3,5⟩, ⟨-2,-1,5,2⟩, ⟨-1,3,2,-7⟩, ⟨-1,-1,4,3⟩, ⟨-1,2,3,-7⟩, ⟨-1,1,4,-5⟩],
  #[⟨-1,0,5,-1⟩, ⟨0,-1,1,6⟩, ⟨1,-2,3,-5⟩, ⟨2,-1,5,-2⟩, ⟨1,3,2,7⟩, ⟨1,-1,4,-3⟩, ⟨1,2,3,7⟩, ⟨1,1,4,5⟩],
  #[⟨1,0,5,1⟩, ⟨0,-1,1,-6⟩, ⟨-2,1,5,-3⟩, ⟨-1,-3,3,8⟩, ⟨-2,-3,5,7⟩, ⟨-3,-1,7,2⟩, ⟨-1,4,2,-9⟩, ⟨-1,-2,4,7⟩],
  #[⟨-2,-1,7,3⟩, ⟨-1,3,3,-10⟩, ⟨-1,-1,5,4⟩, ⟨-1,2,4,-9⟩, ⟨-1,1,5,-6⟩, ⟨-1,0,6,-1⟩, ⟨0,-1,1,7⟩, ⟨2,1,5,3⟩],
  #[⟨1,-3,3,-8⟩, ⟨2,-3,5,-7⟩, ⟨3,-1,7,-2⟩, ⟨1,4,2,9⟩, ⟨1,-2,4,-7⟩, ⟨2,-1,7,-3⟩, ⟨1,3,3,10⟩, ⟨1,-1,5,-4⟩],
  #[⟨1,2,4,9⟩, ⟨1,1,5,6⟩, ⟨1,0,6,1⟩, ⟨0,-1,1,-7⟩, ⟨-2,3,5,-8⟩, ⟨-3,1,8,-3⟩, ⟨-1,-4,3,11⟩, ⟨-3,2,7,-5⟩],
  #[⟨-2,-5,5,12⟩, ⟨-3,-4,7,9⟩, ⟨-1,5,2,-11⟩, ⟨-2,1,7,-4⟩, ⟨-1,-3,4,11⟩, ⟨-2,-3,7,10⟩, ⟨-1,4,3,-13⟩, ⟨-1,-2,5,9⟩],
  #[⟨-2,-1,9,4⟩, ⟨-1,-1,6,5⟩, ⟨-1,2,5,-11⟩, ⟨-1,1,6,-7⟩, ⟨-1,0,7,-1⟩, ⟨0,-1,1,8⟩, ⟨2,3,5,8⟩, ⟨3,1,8,3⟩],
  #[⟨1,-4,3,-11⟩, ⟨3,2,7,5⟩, ⟨2,-5,5,-12⟩, ⟨3,-4,7,-9⟩, ⟨1,5,2,11⟩, ⟨2,1,7,4⟩, ⟨1,-3,4,-11⟩, ⟨2,-3,7,-10⟩],
  #[⟨1,4,3,13⟩, ⟨1,-2,5,-9⟩, ⟨2,-1,9,-4⟩, ⟨1,-1,6,-5⟩, ⟨1,2,5,11⟩, ⟨1,1,6,7⟩, ⟨1,0,7,1⟩, ⟨0,-1,1,-8⟩],
  #[⟨-3,-2,8,5⟩, ⟨-3,4,8,-11⟩, ⟨-4,1,11,-3⟩, ⟨-1,-5,3,14⟩, ⟨-3,5,7,-12⟩, ⟨-5,2,12,-5⟩, ⟨-2,-7,5,17⟩, ⟨-3,-7,7,16⟩],
  #[⟨-1,6,2,-13⟩, ⟨-2,3,7,-11⟩, ⟨-3,1,11,-4⟩, ⟨-2,-5,7,17⟩, ⟨-1,5,3,-16⟩, ⟨-2,1,9,-5⟩, ⟨-1,-3,5,14⟩, ⟨-2,-3,9,13⟩],
  #[⟨-1,-1,7,6⟩, ⟨-1,2,6,-13⟩, ⟨-1,0,8,-1⟩, ⟨0,-1,1,9⟩, ⟨3,-2,8,-5⟩, ⟨1,-5,3,-14⟩, ⟨3,5,7,12⟩, ⟨5,2,12,5⟩],
  #[⟨2,-7,5,-17⟩, ⟨3,-7,7,-16⟩, ⟨1,6,2,13⟩, ⟨2,3,7,11⟩, ⟨3,1,11,4⟩, ⟨2,-5,7,-17⟩, ⟨2,1,9,5⟩, ⟨1,-3,5,-14⟩],
  #[⟨2,-3,9,-13⟩, ⟨1,-1,7,-6⟩, ⟨1,2,6,13⟩, ⟨-4,5,11,-14⟩, ⟨-5,1,14,-3⟩, ⟨-5,-3,12,7⟩, ⟨-3,8,7,-19⟩, ⟨-2,-9,5,22⟩],
  #[⟨-7,3,16,-7⟩, ⟨-1,7,2,-15⟩, ⟨-3,-2,11,7⟩, ⟨-2,5,7,-18⟩, ⟨-3,4,11,-15⟩, ⟨-5,2,17,-7⟩, ⟨-2,-7,7,24⟩, ⟨-5,-1,16,3⟩],
  #[⟨-2,3,9,-14⟩, ⟨-1,-4,5,19⟩, ⟨-1,-2,7,13⟩, ⟨-2,-1,13,6⟩, ⟨0,-1,1,10⟩, ⟨5,1,14,3⟩, ⟨5,-3,12,-7⟩, ⟨3,8,7,19⟩],
  #[⟨2,-9,5,-22⟩, ⟨7,3,16,7⟩, ⟨1,7,2,15⟩, ⟨3,4,11,15⟩, ⟨2,-7,7,-24⟩, ⟨2,3,9,14⟩, ⟨-5,-4,14,11⟩, ⟨-5,6,14,-17⟩],
  #[⟨-9,2,22,-5⟩, ⟨-2,-11,5,27⟩, ⟨-1,8,2,-17⟩, ⟨-2,7,7,-25⟩, ⟨-3,7,11,-26⟩, ⟨-7,2,24,-7⟩, ⟨-2,5,9,-23⟩, ⟨-2,-3,13,19⟩],
  #[⟨-1,0,10,-1⟩, ⟨5,6,14,17⟩, ⟨2,-11,5,-27⟩, ⟨3,7,11,26⟩, ⟨7,2,24,7⟩, ⟨2,5,9,23⟩, ⟨-2,-13,5,32⟩, ⟨-3,10,11,-37⟩],
  #[⟨-2,7,9,-32⟩, ⟨-2,-5,13,32⟩, ⟨3,10,11,37⟩, ⟨-13,2,32,-5⟩, ⟨-3,13,11,-48⟩, ⟨-7,-2,32,9⟩, ⟨-5,2,32,-13⟩, ⟨-13,-3,48,11⟩]]

private def generators : Array (Array Generator) := #[
  #[⟨⟨1,0,0,1⟩,0,0,0,0,0⟩, ⟨⟨1,1,0,1⟩,1,0,0,0,0⟩, ⟨⟨1,-1,0,1⟩,23,0,0,0,0⟩, ⟨⟨-43,-13,96,29⟩,7,19,1,1,6⟩, ⟨⟨-29,-13,96,43⟩,17,5,1,1,3⟩, ⟨⟨-23,-6,96,25⟩,18,23,0,0,0⟩, ⟨⟨43,-13,96,-29⟩,17,5,1,1,3⟩, ⟨⟨29,-13,96,-43⟩,7,19,1,1,6⟩],
  #[⟨⟨23,-6,96,-25⟩,6,1,0,0,9⟩, ⟨⟨-37,5,96,-13⟩,7,13,1,0,9⟩, ⟨⟨-25,-6,96,23⟩,6,1,0,0,9⟩, ⟨⟨-17,3,96,-17⟩,21,17,0,1,3⟩, ⟨⟨-37,-16,192,83⟩,16,2,1,0,3⟩, ⟨⟨-13,5,96,-37⟩,7,13,1,0,9⟩, ⟨⟨37,5,96,13⟩,17,11,1,0,0⟩, ⟨⟨35,4,96,11⟩,20,13,1,0,9⟩],
  #[⟨⟨25,-6,96,-23⟩,18,23,0,0,0⟩, ⟨⟨31,10,96,31⟩,22,17,0,1,3⟩, ⟨⟨17,3,96,17⟩,3,7,0,1,6⟩, ⟨⟨37,-16,192,-83⟩,8,22,1,0,6⟩, ⟨⟨13,5,96,37⟩,17,11,1,0,0⟩, ⟨⟨11,4,96,35⟩,20,13,1,0,9⟩, ⟨⟨-73,-27,192,71⟩,3,2,0,0,9⟩, ⟨⟨-35,4,96,-11⟩,4,11,1,0,0⟩],
  #[⟨⟨-71,-27,192,73⟩,21,22,0,0,0⟩, ⟨⟨-67,15,192,-43⟩,3,14,1,1,0⟩, ⟨⟨-119,-50,288,121⟩,22,21,0,0,0⟩, ⟨⟨-83,-16,192,37⟩,8,22,1,0,6⟩, ⟨⟨-89,19,192,-41⟩,13,10,0,1,3⟩, ⟨⟨-31,10,96,-31⟩,2,7,0,1,6⟩, ⟨⟨-41,19,192,-89⟩,13,10,0,1,3⟩, ⟨⟨-43,15,192,-67⟩,3,14,1,1,0⟩],
  #[⟨⟨-31,5,192,-31⟩,13,14,0,1,6⟩, ⟨⟨-11,4,96,-35⟩,4,11,1,0,0⟩, ⟨⟨67,15,192,43⟩,21,10,1,1,9⟩, ⟨⟨119,-50,288,-121⟩,2,3,0,0,9⟩, ⟨⟨83,-16,192,-37⟩,16,2,1,0,3⟩, ⟨⟨89,19,192,41⟩,11,14,0,1,6⟩, ⟨⟨53,8,192,29⟩,16,14,1,1,0⟩, ⟨⟨85,18,288,61⟩,18,9,1,0,0⟩],
  #[⟨⟨41,19,192,89⟩,11,14,0,1,6⟩, ⟨⟨61,18,288,85⟩,18,9,1,0,0⟩, ⟨⟨43,15,192,67⟩,21,10,1,1,9⟩, ⟨⟨29,8,192,53⟩,16,14,1,1,0⟩, ⟨⟨31,5,192,31⟩,11,10,0,1,3⟩, ⟨⟨-139,59,384,-163⟩,7,4,1,1,6⟩, ⟨⟨-121,-50,288,119⟩,2,3,0,0,9⟩, ⟨⟨-41,-3,96,7⟩,3,17,0,1,3⟩],
  #[⟨⟨-209,91,480,-209⟩,13,13,0,1,3⟩, ⟨⟨-53,8,192,-29⟩,8,10,1,1,9⟩, ⟨⟨-85,18,288,-61⟩,6,15,1,0,9⟩, ⟨⟨-169,-49,576,167⟩,1,6,0,0,9⟩, ⟨⟨-167,-49,576,169⟩,23,18,0,0,0⟩, ⟨⟨-61,27,192,-85⟩,9,2,1,0,3⟩, ⟨⟨-61,18,288,-85⟩,6,15,1,0,9⟩, ⟨⟨-59,17,288,-83⟩,5,9,1,0,0⟩],
  #[⟨⟨-29,8,192,-53⟩,8,10,1,1,9⟩, ⟨⟨-7,-3,96,41⟩,21,7,0,1,6⟩, ⟨⟨121,-50,288,-119⟩,22,21,0,0,0⟩, ⟨⟨163,59,384,139⟩,17,20,1,1,3⟩, ⟨⟨157,74,384,181⟩,2,20,1,0,0⟩, ⟨⟨209,91,480,209⟩,11,11,0,1,6⟩, ⟨⟨85,27,192,61⟩,15,22,1,0,6⟩, ⟨⟨181,74,384,157⟩,2,20,1,0,0⟩],
  #[⟨⟨83,17,288,59⟩,19,15,1,0,9⟩, ⟨⟨-103,-49,288,137⟩,7,21,0,1,0⟩, ⟨⟨-101,27,288,-77⟩,9,15,1,1,9⟩, ⟨⟨-239,85,672,-239⟩,13,17,0,0,6⟩, ⟨⟨-79,-7,192,17⟩,1,14,0,1,6⟩, ⟨⟨-157,74,384,-181⟩,22,4,1,0,9⟩, ⟨⟨-235,-51,576,125⟩,9,18,1,1,6⟩, ⟨⟨-181,74,384,-157⟩,22,4,1,0,9⟩],
  #[⟨⟨-137,-49,288,103⟩,17,3,0,1,9⟩, ⟨⟨-107,-17,384,61⟩,19,20,1,0,0⟩, ⟨⟨-109,-44,384,155⟩,20,4,1,0,9⟩, ⟨⟨-77,27,288,-101⟩,9,15,1,1,9⟩, ⟨⟨-125,-51,576,235⟩,15,6,1,1,3⟩, ⟨⟨-61,-17,384,107⟩,5,4,1,0,9⟩, ⟨⟨-17,-7,192,79⟩,23,10,0,1,3⟩, ⟨⟨101,27,288,77⟩,15,9,1,1,0⟩],
  #[⟨⟨239,85,672,239⟩,11,7,0,0,3⟩, ⟨⟨235,-51,576,-125⟩,15,6,1,1,3⟩, ⟨⟨233,36,576,89⟩,12,18,0,1,0⟩, ⟨⟨77,27,288,101⟩,15,9,1,1,0⟩, ⟨⟨167,-49,576,-169⟩,1,6,0,0,9⟩, ⟨⟨169,-49,576,-167⟩,23,18,0,0,0⟩, ⟨⟨125,-51,576,-235⟩,9,18,1,1,6⟩, ⟨⟨127,28,576,127⟩,4,6,0,1,9⟩],
  #[⟨⟨-155,-44,384,109⟩,4,20,1,0,0⟩, ⟨⟨-337,91,1248,-337⟩,5,13,0,0,9⟩, ⟨⟨-127,28,576,-127⟩,20,18,0,1,0⟩, ⟨⟨-89,36,576,-233⟩,12,6,0,1,9⟩, ⟨⟨337,91,1248,337⟩,19,11,0,0,0⟩, ⟨⟨287,78,1056,287⟩,18,11,0,0,3⟩, ⟨⟨-311,-49,768,121⟩,23,16,0,0,0⟩, ⟨⟨-287,78,1056,-287⟩,6,13,0,0,6⟩],
  #[⟨⟨-379,-59,1728,269⟩,17,6,1,1,0⟩, ⟨⟨-121,-49,768,311⟩,1,8,0,0,9⟩, ⟨⟨-269,-59,1728,379⟩,7,18,1,1,9⟩, ⟨⟨-625,-169,2304,623⟩,1,0,0,0,9⟩, ⟨⟨-623,-169,2304,625⟩,23,0,0,0,0⟩]]

private def edgeWords : Array ℕ := #[
  0x500020201000203010003050400030403000000020000010004010100020100, 0x4000b010c000b000a0004000804040109000800030008010200060107000600, 0x120007001000070111001000060010010f000e0005000e01060205010d000500,
  0x1900180009001801150009011700090008001501160015000700130114001300, 0x1f000c001d000c011e001d000b001d011c001b000a001b010b000a011a000a00, 0xe002501260025000d0023012400230022000d000e000d010c00200121002000,
  0x2a0011012c00110010002a012b002a00290028000f00280125000f0127000f00, 0x33003200130032013100300012003001130012012f0012002e002d0011002d01, 0x3900160037001601380037001500370114003501360035003400140032001401,
  0x18003f0140003f0017003d013e003d003c0017001800170116003a013b003a00, 0x1a0045014600450044001a001b001a0143004200190042013f00190141001900, 0x1d004b014c004b004a0031071c00310647001c0149001c001b00470148004700,
  0x4c0a50001f00500120001f014f001f004e002e091e002e084b001e014d001e00, 0x2300220156002200210054015500540053002100510021015200510020005101, 0x24003e0d5c003e0c5b002400590024015a005900230059015800570022005701,
  0x610027002800270126003b0f60003b0e5f0026005d0026015e005d0025005d01, 0x670066002900660163002901650029002800630164006300270062015e116200, 0x6c002c002d002c012b006a016b006a0069002b0068002b01661268002a006801,
  0x71002f0030002f0170004d062e004d072d004e066f004e072c006d016e006d00, 0x3200750176007500740049083100490930004a0873004a092f00720133157200, 0x79007800350078016f1864163400641735003401631734007500330177003300,
  0x7c0038017a1f380037007c01541d7c0036007a017b007a00561a360078003601, 0x8100600c3a00600d80007f0039007f013a0039017e0039007d007b1e38007b1f, 0x85005c0e3d005c0f402084003c0084013d003c0183003c003b005f0c82005f0d,
  0x51244100420041018800400086004001870086003f0086013e005b0e74235b0f, 0x6a2a692b4300692a8900430144294300420089018a0089004100522481275225, 0x46008c0188338c008b004600672f46016830672f4500672e45004401692d4400,
  0x490090015237900048008e348f008e358d3448008d0048018e008d0047008d01, 0x4d0095019600950094004c0092004c01930092004b009201910087394a008738, 0x5000940a7d3f940b4f00823d9900823c98004f0050004f01603a97004e009701,
  0x550058429c005843574255007c1b55018a409b0053009b01540053019a005300, 0x9e005a019e475a0059009e019f009e0077449d0058009d017a1c560057005601, 0x5d009a4d9b4d9a4c5c00764ba200764a6448a1005b00a101a0009f465a009f47,
  0x955270516100705062006101a5006100a400994e5f00994f9a4c5e01a3005e00, 0x9f5aa6006a00a601650093567959935792566500660065016b54a3106200a311, 0x6e00a801a900a8009c5e6e5c6c006e5d6d006c016d5d6c00a7006b00a6006b01,
  0xab008a6271008a637200710189637100aa00a5387000a539a1606f0097076f01, 0x90087401a16b74007300ad019569ad009666730087657301ac00771472007715, 0x83707901af00790078008371847183707600856ca46f856dae00a23c7500a23d,
  0x7e0080748b7780757f747e007f007e01b01e7d01b1007d007b00b0018e73b000, 0x84008820b30088218200984aa87f984b977c8101907b8100b200aa798000aa78, 0xb186b3848c00b3858c008b01aa838b0086009150b50091519980b4008500b401,
  0xb694af929300af93a690a08f9100a08e8f00ae8cb600ae8da28a8f00b0898f01, 0x9b00ab9ab900ab9bb800a9989800a999ad689600ad679601b700b1969400b197, 0xa300a7a6ba00a7a7b9a4b5a2a000b5a39d00ac9ea7a1ac9fa89c9c009d439c01,
  0xbc00bab2ac00bab3a900bb01abb1bb00a500b2acb8afb2adb4aaa401b4a9a400, 0xbebcb600bd8db601b300b7b8bcbbb7b9af00be01b2b7be00b5b4bd00ae00bd01, 0xbfc8bc01bfc7bc00bdc4b900bbc3b901bb98b801bec1b800babebf00b700bf01]
private def moves : Array (Four) := #[
  ⟨0,-1,1,0⟩, ⟨1,1,0,1⟩, ⟨0,1,-1,0⟩, ⟨1,-1,0,1⟩]

private def rep (i : Fin 192) := (representatives[i.val/8]!)[i.val%8]!
private def gen (i : Fin 101) := (generators[i.val/8]!)[i.val%8]!
/- Each 16-bit edge stores the destination in its high byte, followed by
the generator index and the sign of the representative. -/
private def edge (i : Fin 192) (k : Fin 4) : Fin 192 × Fin 101 × Bool :=
  let n := i.val*4+k.val
  let x := (edgeWords[n/16]! >>> ((n%16)*16)) % 65536
  (Fin.ofNat 192 (x/256), Fin.ofNat 101 (x%256/2), x%2 == 1)
private def move (k : Fin 4) := moves[k.val]!


private def repTest (i : Fin 192) : Bool :=
  decide ((rep i).det = 1 ∧ ((rep i).c % 96 = 0 → i = 0))
private def edgeTest (i : Fin 192) : Bool :=
  decide (∀ k : Fin 4, let e := edge i k; let M := (gen e.2.1).mat
    (rep i).times (move k) = (if e.2.2 then M.minus else M).times (rep e.1))
private def genTest (i : Fin 101) := (gen i).check


/-- Verify disjoint blocks so the kernel can release each reduction separately. -/
private def runBlock {N : ℕ} [NeZero N] (f : Fin N → Bool) (lo len : ℕ) :=
  ∀ j : Fin len, f (Fin.ofNat N (lo+j.val)) = true

private lemma combineBlocks {N : ℕ} [NeZero N] {f : Fin N → Bool} {lo : ℕ} (a b : ℕ)
    (left : runBlock f lo a) (right : runBlock f (lo+a) b) : runBlock f lo (a+b) := by
  intro j
  by_cases h : j.val < a
  · exact left ⟨j.val,h⟩
  · have hj := j.isLt
    have h' := right ⟨j.val-a,by omega⟩
    change f (Fin.ofNat N (lo+a+(j.val-a))) = true at h'
    rwa [show lo+a+(j.val-a) = lo+j.val by omega] at h'

private lemma blocksCover {N : ℕ} [NeZero N] (f : Fin N → Bool) {len : ℕ} (hn : N ≤ len)
    (h : runBlock f 0 len) (i : Fin N) : f i = true := by
  simpa [Fin.ofNat, Nat.mod_eq_of_lt i.isLt] using h ⟨i.val,i.isLt.trans_le hn⟩

private theorem rep_valid (i : Fin 192) : repTest i = true := by
  apply blocksCover repTest (len:=192) (by decide) _ i
  apply combineBlocks 96 96
  all_goals apply combineBlocks 48 48
  all_goals apply combineBlocks 24 24
  all_goals unfold runBlock; decide +kernel

private theorem edge_valid (i : Fin 192) : edgeTest i = true := by
  apply blocksCover edgeTest (len:=192) (by decide) _ i
  apply combineBlocks 96 96
  all_goals apply combineBlocks 48 48
  all_goals apply combineBlocks 24 24
  all_goals apply combineBlocks 12 12
  all_goals apply combineBlocks 6 6
  all_goals apply combineBlocks 3 3
  all_goals unfold runBlock; decide +kernel

private theorem gen_valid (i : Fin 101) : genTest i = true := by
  apply blocksCover genTest (len:=128) (by decide) _ i
  apply combineBlocks 64 64
  all_goals apply combineBlocks 32 32
  all_goals apply combineBlocks 16 16
  all_goals apply combineBlocks 8 8
  all_goals apply combineBlocks 4 4
  all_goals apply combineBlocks 2 2
  all_goals unfold runBlock; decide +kernel

private lemma rep_check (i : Fin 192) :
    (rep i).det = 1 ∧ ((rep i).c % 96 = 0 → i = 0) := of_decide_eq_true (rep_valid i)

private lemma edge_check (i : Fin 192) (k : Fin 4) :
    let e := edge i k
    let M := (gen e.2.1).mat
    (rep i).times (move k) = (if e.2.2 then M.minus else M).times (rep e.1) :=
  (of_decide_eq_true (edge_valid i) : ∀ _ : Fin 4, _) k

private lemma gen_check (i : Fin 101) : (gen i).check = true := gen_valid i

private lemma checked_det {g : Generator} (hg : g.check = true) :
    g.mat.det = 1 ∧ g.mat.c % 96 = 0 := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hg).1

private lemma transform_factor {g : Generator} (hg : g.check = true)
    {m : ℕ} (hm : m ∣ 96) (z : ℍ) :
    ModularForm.eta ((m:ℂ) * g.mat.mob z) =
    chi (g.form m) * Complex.sqrt (g.mat.den z) * ModularForm.eta ((m:ℂ)*z) := by
  have hc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hg).2 m (covered hm)
  obtain ⟨hdiv,he⟩ := Bool.and_eq_true_iff.mp hc
  have dm : (g.mat.c/(m:ℤ))*m = g.mat.c := of_decide_eq_true hdiv
  have dm' : ((g.mat.c/(m:ℤ):ℤ):ℂ)*(m:ℂ) = g.mat.c := by exact_mod_cast dm
  have hden : (g.mat.scaled m).den ((m:ℂ)*z) = g.mat.den z := by
    change ((g.mat.c/(m:ℤ):ℤ):ℂ)*((m:ℂ)*z)+_ = _
    rw [← mul_assoc,dm']; rfl
  have hmob : (g.mat.scaled m).mob ((m:ℂ)*z) = (m:ℂ)*g.mat.mob z := by
    rw [Four.mob,hden]
    unfold Four.mob
    dsimp [Four.scaled]
    push_cast
    ring
  cases ep : phase 56 (g.mat.scaled m) with
  | none => simp [ep] at he
  | some p =>
    have eq : p % 24 = g.form m % 24 := by simpa [ep] using he
    have ch : chi p = chi (g.form m) := by
      unfold chi
      congr 1
      exact (ZMod.intCast_mod p 24).symm.trans ((congrArg (fun t : ℤ => (t : ZMod 24)) eq).trans (ZMod.intCast_mod _ 24))
    have hmpos := Nat.pos_of_dvd_of_pos hm (by decide)
    obtain ⟨_,h⟩ := (phase_sound ep).2 ((m:ℂ)*z) (by have := z.im_pos; simp; positivity)
    rwa [hmob,ch,hden] at h

private def total (l : List (ℕ × ℤ)) (f : ℕ → ℤ) : ℤ :=
  (l.map (fun e => f e.1 * e.2)).sum

private def wt (l : List (ℕ × ℤ)) (f : ℕ → ℕ) := total l (fun m => f m)

private lemma total_form (g : Generator) (l : List (ℕ × ℤ)) :
    total l g.form = g.u * wt l id + g.v * wt l (fun m => 96/m) +
      12*g.s * wt l (padicValNat 2) + 12*g.t * wt l (padicValNat 3) +
      2*g.k * wt l (fun _ => 1) := by
  induction l with
  | nil => simp [total,wt]
  | cons e l ih =>
    simp only [wt,total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [Generator.form,id_eq,Nat.cast_one]
    ring

private lemma phase_cancels (g : Generator) (l : List (ℕ × ℤ))
    (hw : wt l (fun _ => 1) = 12)
    (hT : wt l id % 24 = 0) (hS : wt l (fun m => 96/m) % 24 = 0)
    (h₂ : wt l (padicValNat 2) % 2 = 0) (h₃ : wt l (padicValNat 3) % 2 = 0) :
    chi (total l g.form) = 1 := by
  obtain ⟨a,ha⟩ := Int.dvd_of_emod_eq_zero hT
  obtain ⟨b,hb⟩ := Int.dvd_of_emod_eq_zero hS
  obtain ⟨c,hc⟩ := Int.dvd_of_emod_eq_zero h₂
  obtain ⟨d,hd⟩ := Int.dvd_of_emod_eq_zero h₃
  have h : (24:ℤ) ∣ total l g.form := by
    refine ⟨g.u*a + g.v*b + g.s*c + g.t*d + g.k,?_⟩
    rw [total_form,hw,ha,hb,hc,hd]
    ring
  simp only [chi,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mpr h,AddChar.map_zero_eq_one]

private noncomputable def etaProd (l : List (ℕ × ℤ)) (z : ℂ) : ℂ :=
  (l.map (fun e => ModularForm.eta ((e.1:ℂ)*z)^e.2)).prod

private lemma chi_mul (x r : ℤ) : chi (x*r) = (chi x)^r := by
  have h := (ZMod.stdAddChar (N:=24)).map_zsmul_eq_zpow r (x:ZMod 24)
  simpa only [chi,Int.cast_mul,zsmul_eq_mul,mul_comm (r:ZMod 24)] using h

private lemma transform_product {g : Generator} (hg : g.check = true)
    (l : List (ℕ × ℤ)) (hd : ∀ e ∈ l, e.1 ∣ 96) (z : ℍ) :
    etaProd l (g.mat.mob z) = chi (total l g.form) *
      Complex.sqrt (g.mat.den z)^(wt l (fun _ => 1)) * etaProd l z := by
  have den_ne : g.mat.den z ≠ 0 := by
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hg).2 1 (by decide)
    have he := (Bool.and_eq_true_iff.mp h).2
    cases ep : phase 56 (g.mat.scaled 1) with
    | none => simp [ep] at he
    | some p =>
      have eq : g.mat.scaled 1 = g.mat := by cases g.mat; simp [Four.scaled]
      rw [eq] at ep
      exact (den_range (phase_sound ep).1 z.im_pos).1
  have nzero : Complex.sqrt (g.mat.den z) ≠ 0 := by
    rw [sqrt_eq_exp den_ne]; exact Complex.exp_ne_zero _
  induction l with
  | nil => simp [etaProd,total,wt,chi]
  | cons e l ih =>
    have tr := transform_factor hg (hd e List.mem_cons_self) z
    have tailEq :=  ih (fun t ht => hd t (List.mem_cons_of_mem _ ht))
    simp only [etaProd,total,wt,List.map_cons,List.prod_cons,List.sum_cons,Nat.cast_one,one_mul] at tailEq ⊢
    rw [tr,mul_zpow,mul_zpow,tailEq,chi_add,chi_mul,zpow_add₀ nzero]
    ring

private def Four.toSL (M : Four) (h : M.det=1) : SL(2,ℤ) :=
  ⟨!![M.a,M.b;M.c,M.d], by simpa [Matrix.det_fin_two_of,Four.det] using h⟩

private def raw (A : SL(2,ℤ)) : Four := ⟨A 0 0,A 0 1,A 1 0,A 1 1⟩

private lemma raw_inj : Injective raw := by
  intro A B h
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrArg Four.a h
  · exact congrArg Four.b h
  · exact congrArg Four.c h
  · exact congrArg Four.d h

private lemma raw_mul (A B : SL(2,ℤ)) : raw (A*B) = (raw A).times (raw B) := by
  have entry (i j : Fin 2) : (A*B) i j = A i 0*B 0 j + A i 1*B 1 j := by
    change (A.val * B.val) i j = _
    rw [Matrix.mul_apply,Fin.sum_univ_two]
  simp only [raw,entry,Four.times]

private lemma raw_neg (A : SL(2,ℤ)) : raw (-A) = (raw A).minus := rfl
private lemma raw_toSL (M : Four) (h : M.det=1) : raw (M.toSL h) = M := by cases M; rfl

private def fixes (F : ℍ → ℂ) : Subgroup SL(2,ℤ) where
  carrier := {M | F ∣[(6:ℤ)] M = F}
  one_mem' := SlashAction.slash_one _ _
  mul_mem' := by
    intro a b ha hb
    change F ∣[(6:ℤ)] (a*b) = F
    rw [SlashAction.slash_mul,show F ∣[(6:ℤ)] a = F from ha]; exact hb
  inv_mem' := by
    intro a ha
    change F ∣[(6:ℤ)] a⁻¹ = F
    calc _ = (F ∣[(6:ℤ)] a) ∣[(6:ℤ)] a⁻¹ := by rw [show F ∣[(6:ℤ)] a = F from ha]
         _ = F := by rw [←SlashAction.slash_mul,mul_inv_cancel,SlashAction.slash_one]

private lemma generator_fixes {g : Generator} (hg : g.check = true)
    (l : List (ℕ × ℤ)) (hd : ∀ e ∈ l, e.1 ∣ 96) (hw : wt l (fun _ => 1) = 12)
    (hT : wt l id % 24 = 0) (hS : wt l (fun m => 96/m) % 24 = 0)
    (h₂ : wt l (padicValNat 2) % 2 = 0) (h₃ : wt l (padicValNat 3) % 2 = 0) :
    g.mat.toSL (checked_det hg).1 ∈ fixes (fun z => etaProd l z) := by
  let M := g.mat.toSL (checked_det hg).1
  change (fun z : ℍ => etaProd l z) ∣[(6:ℤ)] M = _
  funext z
  apply (slash_action_eq'_iff _ _ M z).mpr
  have mob : ((M • z : ℍ):ℂ) = g.mat.mob z := by
    rw [coe_specialLinearGroup_apply]
    simp [Four.mob,Four.den,M,Four.toSL]
  change etaProd l ((M • z : ℍ):ℂ) = (g.mat.den z)^(6:ℤ) * etaProd l z
  rw [mob,transform_product hg l hd,hw,phase_cancels g l hw hT hS h₂ h₃,one_mul]
  congr 1
  have hn : g.mat.den z ≠ 0 := by
    change (M 1 0:ℂ)*z + (M 1 1:ℂ) ≠ 0
    simpa [denom] using denom_ne_zero (M : GL (Fin 2) ℝ) z
  simp only [zpow_ofNat,sqrt_eq_exp hn,←Complex.exp_nat_mul]
  calc _ = Complex.exp ((6:ℕ)*Complex.log (g.mat.den z)) := by congr 1; push_cast; ring
       _ = _ := by rw [Complex.exp_nat_mul,exp_log hn]

open CongruenceSubgroup

private def cosetRep (i : Fin 192) := (rep i).toSL (rep_check i).1
private def genSL (t : Fin 101) := (gen t).mat.toSL (checked_det (gen_check t)).1
private def moveSL (k : Fin 4) := (move k).toSL (show (move k).det = 1 by fin_cases k <;> decide)

private lemma identity_rep : cosetRep 0 = 1 := by apply raw_inj; decide +kernel
private lemma move_S : moveSL 0 = S := by apply raw_inj; decide
private lemma move_T : moveSL 1 = T := by apply raw_inj; decide
private lemma move_S_inv : moveSL 2 = S⁻¹ := by rw [S_inv]; apply raw_inj; decide
private lemma move_T_inv : moveSL 3 = T⁻¹ := by
  apply raw_inj
  unfold raw
  rw [coe_T_inv]
  rfl

private lemma coverage (Q : Subgroup SL(2,ℤ)) (negOne : (-1 : SL(2,ℤ)) ∈ Q)
    (gens : ∀ t, genSL t ∈ Q) (level : Q ≤ Gamma0 96) : Gamma0 96 ≤ Q := by
  intro M hm
  let coveredM (X : SL(2,ℤ)) := ∃ i : Fin 192, X * (cosetRep i)⁻¹ ∈ Q
  have next (X : SL(2,ℤ)) (k : Fin 4) (hx : coveredM X) : coveredM (X*moveSL k) := by
    obtain ⟨i,hi⟩ := hx
    let e := edge i k
    let G := genSL e.2.1
    let H := if e.2.2 then -G else G
    have hG : H ∈ Q := by
      dsimp only [H]; split
      · simpa only [neg_one_mul] using Q.mul_mem negOne (gens e.2.1)
      · exact gens _
    have row : cosetRep i * moveSL k = H * cosetRep e.1 := by
      apply raw_inj
      rw [raw_mul,raw_mul]
      have hH : raw H = (if e.2.2 then (gen e.2.1).mat.minus else (gen e.2.1).mat) := by
        dsimp only [H]; split <;> rfl
      rw [hH]
      simp only [cosetRep,moveSL,raw_toSL]
      exact edge_check i k
    have hx' : (X*moveSL k)*(cosetRep e.1)⁻¹ = (X*(cosetRep i)⁻¹)*H := by
      apply mul_inv_eq_iff_eq_mul.mpr
      rw [mul_assoc,←row]; group
    refine ⟨e.1,?_⟩
    rw [hx']
    exact Q.mul_mem hi hG
  have all : M ∈ Subgroup.closure ({S,T} : Set SL(2,ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  have hm' : coveredM M := by
    apply Subgroup.closure_induction_right (p:=fun X _ => coveredM X) _ _ _ all
    · exact ⟨0,by simp [identity_rep]⟩
    · intro X _ A ha hX
      rcases ha with rfl | ha
      · simpa only [move_S] using next X 0 hX
      · simpa only [show A=T from ha,move_T] using next X 1 hX
    · intro X _ A ha hX
      rcases ha with rfl | ha
      · simpa only [move_S_inv] using next X 2 hX
      · simpa only [show A=T from ha,move_T_inv] using next X 3 hX
  obtain ⟨i,hi⟩ := hm'
  have hrep : cosetRep i ∈ Gamma0 96 := by
    have h := (Gamma0 96).mul_mem ((Gamma0 96).inv_mem (level hi)) hm
    simpa [mul_assoc] using h
  have hz := Gamma0_mem.mp hrep
  change ((rep i).c : ZMod 96) = 0 at hz
  have hc : (rep i).c % 96 = 0 :=
    Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 96).mp hz)
  rw [(rep_check i).2 hc,identity_rep] at hi
  simpa using hi

private lemma neg_one_fixes (F : ℍ → ℂ) : (-1 : SL(2,ℤ)) ∈ fixes F := by
  change F ∣[(6:ℤ)] (-1 : SL(2,ℤ)) = F
  funext z
  apply (slash_action_eq'_iff _ _ _ z).mpr
  rw [ModularGroup.SL_neg_smul,one_smul]
  change F z = (((-(0:ℤ):ℤ):ℂ)*z+((-(1:ℤ):ℤ):ℂ))^(6:ℤ) * F z
  norm_num

end Eta96

open Eta96 CongruenceSubgroup
theorem OMA.solution : OMA.R_oeis_a003185_R2_H2_R1.H1 := by
  intro l
  dsimp only
  intro hd hw hT hS h₂ h₃ γ hγ
  obtain ⟨M,hM,rfl⟩ := hγ
  let F := fun z : UpperHalfPlane => etaProd l z
  let Q := fixes F ⊓ Gamma0 96
  have negOne : (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈ Q :=
    ⟨neg_one_fixes _,Gamma0_mem.mpr (by decide)⟩
  have gens (t : Fin 101) : genSL t ∈ Q := by
    refine ⟨generator_fixes (gen_check t) l hd hw hT hS h₂ h₃,?_⟩
    apply Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 96).mpr
    exact Int.dvd_of_emod_eq_zero (checked_det (gen_check t)).2
  exact (coverage Q negOne gens inf_le_right hM).1
