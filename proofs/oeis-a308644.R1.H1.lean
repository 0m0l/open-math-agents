import OMAReductions.R_oeis_a308644_R1

/-!
# Positive representation counts through 10000
Credit: @Oceanswave

A bit at index n records a sum equal to n. Translating a set of sums by a
permitted summand shifts its bits left. Taking the union over summands
computes all represented integers at once. The verification below uses Lean's
kernel reduction on three such unions. Quadratic growth also bounds every
representation in a finite box, as required by the definition of the count.
-/

namespace OEIS308644
open OMA.S_oeis_a308644

def shifts {α : Type*} (cost : α → ℕ) (bits : ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => (bits <<< cost x) ||| shifts cost bits xs

lemma decode {α : Type*} (cost : α → ℕ) (bits : ℕ) (xs : List α) (n : ℕ)
    (h : (shifts cost bits xs).testBit n = true) :
    ∃ x ∈ xs, ∃ k : ℕ, bits.testBit k = true ∧ n = cost x + k := by
  induction xs with
  | nil => simp [shifts] at h
  | cons x xs ih =>
    simp only [shifts, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hx,hb⟩|ht
    · exact ⟨x,by simp,_,hb,by omega⟩
    · obtain ⟨y,hy,k,hk,eqn⟩ := ih ht
      exact ⟨y,by simp [hy],k,hk,eqn⟩

def form (b : ℤ) (x : ℤ) : ℤ := x*(b*x+1)/2

lemma form_bounds (b x : ℤ) (hb : 3≤b) :
    0 ≤ form b x ∧ x ≤ form b x ∧ -x ≤ form b x := by
  have h1 : 0≤x*(x+1) := by
    rcases le_or_gt 0 x with hx|hx
    · exact mul_nonneg hx (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos hx.le (by omega)
  have h2 : 0≤x*(x-1) := by
    rcases le_or_gt x 0 with hx|hx
    · exact mul_nonneg_of_nonpos_of_nonpos hx (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hsq : x^2 ≤ form b x := by
    apply (Int.le_ediv_iff_mul_le (by decide : (0:ℤ)<2)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg x)]
  exact ⟨(sq_nonneg x).trans hsq, by linarith, by linarith⟩

lemma finite_reps (n : ℕ) :
    {t : ℕ × ℕ × ℤ × ℤ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  have exp_bound (r k : ℕ) (hr : 2≤r) : k+1≤r^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact (show k+1+1≤(k+1)*2 by omega).trans (Nat.mul_le_mul ih hr)
  apply (((Set.finite_le_nat n).prod ((Set.finite_le_nat n).prod
    ((Set.finite_Icc (-(n:ℤ)) (n:ℤ)).prod (Set.finite_Icc (-(n:ℤ)) (n:ℤ)))))).subset
  rintro ⟨a,b,c,d⟩ h
  change (((3^a*5^b:ℕ):ℤ)^2 + form 3 c + form 7 d = (n:ℤ)) at h
  obtain ⟨hc,hcl,hcu⟩ := form_bounds 3 c (by decide)
  obtain ⟨hd,hdl,hdu⟩ := form_bounds 7 d (by decide)
  have hh : (3^a*5^b:ℕ) ≤ n := by
    have hp : (0:ℤ)<(↑(3^a*5^b:ℕ):ℤ) := by positivity
    have hs := sq_nonneg ((↑(3^a*5^b:ℕ):ℤ)-1)
    exact_mod_cast (show (↑(3^a*5^b:ℕ):ℤ)≤(n:ℤ) by nlinarith)
  have ha := (Nat.le_add_right a 1).trans (exp_bound 3 a (by decide))
  have hb := (Nat.le_add_right b 1).trans (exp_bound 5 b (by decide))
  have hg := sq_nonneg (↑(3^a*5^b:ℕ):ℤ)
  exact ⟨ha.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans hh),
    hb.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans hh),
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def squares := (List.range 3).flatMap fun a => (List.range 3).map fun b => (a,b)

def squareCost (q : ℕ × ℕ) : ℕ := (3^q.1 * 5^q.2)^2

def signedRange (radius : ℕ) : List ℤ := (List.range (2*radius+1)).map fun k => (k:ℤ)-radius

def diagram : ℕ :=
  shifts squareCost
    (shifts (fun c => (form 3 c).toNat)
      (shifts (fun d => (form 7 d).toNat) 1 (signedRange 54)) (signedRange 82)) squares

-- The low 10001 bits, including the explicitly added zero bit, are all set.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma coverage : (diagram ||| 1) % (1 <<< 10001) = (1 <<< 10001)-1 := by decide +kernel

lemma coveredBit (bits size n : ℕ) (hn : 0<n) (hu : n<size)
    (cov : (bits ||| 1) % (1 <<< size) = (1 <<< size)-1) : bits.testBit n = true := by
  rw [Nat.shiftLeft_eq, one_mul] at cov
  have h := congrArg (fun t => Nat.testBit t n) cov
  simpa [hu, Nat.testBit_one_eq_true_iff_self_eq_zero, hn.ne'] using h

lemma representations {n : ℕ} (hn : 0<n) (hu : n≤10000) :
    ∃ a b : ℕ, ∃ c d : ℤ, P n a b c d := by
  have hb := coveredBit diagram 10001 n hn (by omega) coverage
  obtain ⟨q,_,nc,hc0,eqn⟩ := decode _ _ _ _ hb
  obtain ⟨c,_,nd,hd0,eqc⟩ := decode _ _ _ _ hc0
  obtain ⟨d,_,z,hz,eqd⟩ := decode _ _ _ _ hd0
  have ez : z=0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
  refine ⟨q.1,q.2,c,d,?_⟩
  change ((↑(3^q.1*5^q.2:ℕ):ℤ)^2 + form 3 c + form 7 d = (n:ℤ))
  rw [eqn,eqc,eqd,ez]
  simp [squareCost, Int.toNat_of_nonneg (form_bounds 3 c (by decide)).1,
    Int.toNat_of_nonneg (form_bounds 7 d (by decide)).1]
  ring

end OEIS308644

theorem OMA.solution : OMA.R_oeis_a308644_R1.H1 := by
  intro n hn hu
  obtain ⟨a,b,c,d,h⟩ := OEIS308644.representations hn hu
  exact (Set.ncard_pos (OEIS308644.finite_reps n)).mpr ⟨(a,b,c,d),h⟩
