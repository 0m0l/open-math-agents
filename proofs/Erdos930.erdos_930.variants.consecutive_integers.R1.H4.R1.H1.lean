import OMAReductions.R_Erdos930_erdos_930_variants_consecutive_integers_R1_H4_R1

/-! Erdős and Selfridge (1975), Section 2.1. For each integer take its largest divisor from the indicated finite smooth set. A prime dividing the complementary factor forces a lower q7 on this divisor. The remaining cardinality estimates follow from explicit periodic counts. -/

namespace Coeff930

def q0 (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => q0 P n + (P (n+1)).toNat

def q1 (P : ℕ → Bool) (d c err : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, t, a => decide (d*a ≤ c*t+err)
  | n+1, t, a => decide (d*a ≤ c*t+err) && q1 P d c err n (t+1) (a+(P (t+1)).toNat)

theorem q2 (P : ℕ → Bool) (d c e n t : ℕ)
    (h : q1 P d c e n t (q0 P t)) {r : ℕ} (hlo : t ≤ r) (hhi : r ≤ t+n) :
    d*q0 P r ≤ c*r+e := by
  induction n generalizing t with
  | zero =>
    have hr : r=t := by omega
    simpa [q1,hr] using h
  | succ n ih =>
    have hh := Bool.and_eq_true_iff.mp h
    rcases eq_or_lt_of_le hlo with hr|hr
    · simpa [hr] using hh.1
    · exact ih (t+1) hh.2 (by omega) (by omega)

theorem q3 (P : ℕ → Bool) (m d c e : ℕ) (hm : 0 < m)
    (hper : ∀ n, P (n+m)=P n)
    (hblock : d*q0 P m ≤ c*m)
    (hscan : q1 P d c e m 0 0) (n : ℕ) :
    d*q0 P n ≤ c*n+e := by
  have shift (r : ℕ) : q0 P (r+m) = q0 P r + q0 P m := by
    induction r with
    | zero => simp [q0]
    | succ r ih =>
      rw [show r+1+m=(r+m)+1 by omega, q0, ih,
        show r+m+1=(r+1)+m by omega, hper, q0]
      omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ m
    · exact q2 P d c e m 0 hscan (Nat.zero_le _) (by omega)
    · have prev := ih (n-m) (by omega)
      have he : (n-m)+m=n := by omega
      have hs := shift (n-m)
      rw [he] at hs
      rw [hs,Nat.mul_add]
      calc _ ≤ c*(n-m)+e+c*m := Nat.add_le_add prev hblock
        _ = _ := by have := congrArg (c*·) he; simp only [Nat.mul_add] at this; omega

open Finset

def q4 (P : ℕ → Bool) (b : ℕ) : Finset ℕ := ((range b).filter (fun t => P (t+1))).image (·+1)

theorem q5 (P : ℕ → Bool) (b : ℕ) : (q4 P b).card = q0 P b := by
  rw [q4, card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]
  induction b with
  | zero => simp [q0]
  | succ n ih =>
    rw [range_add_one, filter_insert]
    cases h : P (n+1) <;> simp [h,q0,ih]

theorem q6 {P : ℕ → Bool} {n b : ℕ} (hn : 0<n) (hb : n≤b) (h : P n) :
    n ∈ q4 P b := by
  refine mem_image.mpr ⟨n-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
  simpa [show n-1+1=n by omega] using h

theorem q7 (P : ℕ → Bool) (m d c e : ℕ) (hm : 0 < m) (hper : ∀ n, P (n+m)=P n)
    (hblock : d*q0 P m ≤ c*m) (hscan : q1 P d c e m 0 0) (n : ℕ) :
    d*(q4 P n).card ≤ c*n+e :=
  q5 P n ▸ q3 P m d c e hm hper hblock hscan n

def q8 (n : ℕ) : Bool := decide (n%2 = 0)
def q9 (n : ℕ) : Bool := decide (n%2 ≠ 0 ∧ n%3 = 0)
def q10 (n : ℕ) : Bool := decide (n%2 ≠ 0 ∧ n%3 ≠ 0 ∧ n%5 = 0)
def q11 (n : ℕ) : Bool := decide (n%2 ≠ 0 ∧ n%3 ≠ 0 ∧ n%5 ≠ 0 ∧ n%7 = 0)
def q12 (n : ℕ) : Bool := decide (n%2 ≠ 0 ∧ n%3 ≠ 0 ∧ n%5 ≠ 0 ∧ n%7 ≠ 0)
def q13 (n : ℕ) : Bool := decide (n%2 ≠ 0 ∧ n%3 ≠ 0 ∧ n%5 ≠ 0 ∧ n%7 ≠ 0 ∧ n%11 = 0)
def q14 (n : ℕ) : Bool := decide (n%2 ≠ 0 ∧ n%3 ≠ 0 ∧ n%5 ≠ 0 ∧ n%7 ≠ 0 ∧ n%11 ≠ 0)

def q15 := q7 q8 2 2 1 0 (by decide) (by simp [q8, Nat.add_mod])
  (by decide +kernel) (by decide +kernel)
def q16 := q7 q9 6 6 1 3 (by decide) (by simp [q9, Nat.add_mod])
  (by decide +kernel) (by decide +kernel)
def q17 := q7 q10 30 30 2 20 (by decide) (by simp [q10, Nat.add_mod])
  (by decide +kernel) (by decide +kernel)
def q18 := q7 q11 210 210 8 196 (by decide) (by simp [q11, Nat.add_mod])
  (by decide +kernel) (by decide +kernel)
def q19 := q7 q12 210 210 48 318 (by decide) (by simp [q12, Nat.add_mod])
  (by decide +kernel) (by decide +kernel)
def q20 := q7 q13 2310 2310 48 3498 (by decide) (by simp [q13, Nat.add_mod])
  (by decide +kernel) (by decide +kernel)
def q21 := q7 q14 2310 2310 480 5820 (by decide)
  (by simp [q14, Nat.add_mod]) (by decide +kernel) (by decide +kernel)

theorem q22 {V : Finset ℕ} (h1 : 1 ∈ V) {s : ℕ} (hs : 0<s) :
    ∃ u v : ℕ, 0<u ∧ 0<v ∧ v ∈ V ∧ s=u*v ∧
      ∀ p : ℕ, 1<p → p ∣ u → p*v ∉ V := by
  classical
  let D := V.filter (· ∣ s)
  have hD : D.Nonempty := ⟨1,mem_filter.mpr ⟨h1,one_dvd _⟩⟩
  have hv := mem_filter.mp (D.max'_mem hD)
  obtain ⟨u,hu⟩ := hv.2
  have hval : s=u*D.max' hD := hu.trans (Nat.mul_comm _ _)
  have hpos : 0 < u*D.max' hD := hval ▸ hs
  refine ⟨u,_,Nat.pos_of_mul_pos_right hpos,Nat.pos_of_mul_pos_left hpos,hv.1,hval,
    fun p hp hd hmem => ?_⟩
  have hl := D.le_max' (p*_) (mem_filter.mpr ⟨hmem,hval ▸ mul_dvd_mul hd (dvd_refl _)⟩)
  have := Nat.mul_lt_mul_of_pos_right hp (Nat.pos_of_mul_pos_left hpos)
  omega

/-- If the prime `p` divides `u`, maximality of `v` forces `v ≥ c`, so `u ≤ x / c`. -/
theorem q23 {V : Finset ℕ} {P : ℕ → Bool} {u v x : ℕ} (c p : ℕ) (hc : 0 < c) (hp : 1 < p)
    (hcl : ∀ v ∈ V, v < c → p*v ∈ V) (hu : 0<u) (hup : u*v ≤ x)
    (hmax : ∀ p : ℕ, 1<p → p ∣ u → p*v ∉ V) (hV : v ∈ V) (hd : u%p=0) (hP : P u) :
    u ∈ q4 P (x/c) := by
  have hh : c ≤ v := by
    by_contra! hlt
    exact hmax p hp (Nat.dvd_of_mod_eq_zero hd) (hcl v hV hlt)
  exact q6 hu ((Nat.le_div_iff_mul_le hc).mpr ((Nat.mul_le_mul_left u hh).trans hup)) hP

private def q24 : Finset ℕ := ([1,2,3,4,5,6,7,8,9,10,12,14,15,16,18,20,21,24,25,27,28,30,32,35,36] : List ℕ).toFinset

private def q25 (x : ℕ) := q4 q8 (x/20) ∪ q4 q9 (x/14) ∪ q4 q10 (x/8) ∪ q4 q11 (x/6) ∪ q4 q12 x

theorem q26 (x s : ℕ) (hs : 0 < s) (hx : s ≤ x) : ∃ u ∈ q25 x, ∃ v ∈ q24, s=u*v := by
  obtain ⟨u,v,hu,hv,hV,he,hmax⟩ := q22 (V := q24) (by decide) hs
  refine ⟨u, ?_, v,hV,he⟩
  have hup : u*v ≤ x := he ▸ hx
  simp only [q25,Finset.mem_union]
  by_cases h2 : u%2=0
  · have := q23 20 2 (by decide) (by decide) (by decide +kernel) hu hup hmax hV h2 (P := q8) (by simp [q8,h2])
    tauto
  by_cases h3 : u%3=0
  · have := q23 14 3 (by decide) (by decide) (by decide +kernel) hu hup hmax hV h3 (P := q9) (by simp [q9,h2,h3])
    tauto
  by_cases h5 : u%5=0
  · have := q23 8 5 (by decide) (by decide) (by decide +kernel) hu hup hmax hV h5 (P := q10) (by simp [q10,h2,h3,h5])
    tauto
  by_cases h7 : u%7=0
  · have := q23 6 7 (by decide) (by decide) (by decide +kernel) hu hup hmax hV h7 (P := q11) (by simp [q11,h2,h3,h5,h7])
    tauto
  have := q6 (P := q12) hu (by simpa using (Nat.le_mul_of_pos_right u hv).trans hup) (by simp [q12,h2,h3,h5,h7])
  tauto

theorem q27 (x : ℕ) : 1260 * (q25 x).card ≤ 353*x+5040 := by
  have := q15 (x/20)
  have := q16 (x/14)
  have := q17 (x/8)
  have := q18 (x/6)
  have := q19 x
  have : (q25 x).card ≤ (q4 q8 (x/20)).card + (q4 q9 (x/14)).card + (q4 q10 (x/8)).card + (q4 q11 (x/6)).card + (q4 q12 x).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)
  omega

private def q28 : Finset ℕ := ([1,2,3,4,5,6,7,8,9,10,11,12,14,15,16,18,20,21,22,24,25,27,28,30,32,33,35,36,40,42,44,45,48,49,50,54,55,56,60,63,64,66,70,72,75,77,80,81,84,88,90,96,98,99,100] : List ℕ).toFinset

private def q29 (x : ℕ) := q4 q8 (x/54) ∪ q4 q9 (x/35) ∪ q4 q10 (x/21) ∪ q4 q11 (x/15) ∪ q4 q13 (x/10) ∪ q4 q14 x

theorem q30 (x s : ℕ) (hs : 0 < s) (hx : s ≤ x) : ∃ u ∈ q29 x, ∃ v ∈ q28, s=u*v := by
  obtain ⟨u,v,hu,hv,hV,he,hmax⟩ := q22 (V := q28) (by decide) hs
  refine ⟨u, ?_, v,hV,he⟩
  have hup : u*v ≤ x := he ▸ hx
  simp only [q29,Finset.mem_union]
  by_cases h2 : u%2=0
  · have := q23 54 2 (by decide) (by decide) (by decide +kernel) hu hup hmax hV h2 (P := q8) (by simp [q8,h2])
    tauto
  by_cases h3 : u%3=0
  · have := q23 35 3 (by decide) (by decide) (by decide +kernel) hu hup hmax hV h3 (P := q9) (by simp [q9,h2,h3])
    tauto
  by_cases h5 : u%5=0
  · have := q23 21 5 (by decide) (by decide) (by decide +kernel) hu hup hmax hV h5 (P := q10) (by simp [q10,h2,h3,h5])
    tauto
  by_cases h7 : u%7=0
  · have := q23 15 7 (by decide) (by decide) (by decide +kernel) hu hup hmax hV h7 (P := q11) (by simp [q11,h2,h3,h5,h7])
    tauto
  by_cases h11 : u%11=0
  · have := q23 10 11 (by decide) (by decide) (by decide +kernel) hu hup hmax hV h11 (P := q13) (by simp [q13,h2,h3,h5,h7,h11])
    tauto
  have := q6 (P := q14) hu (by simpa using (Nat.le_mul_of_pos_right u hv).trans hup) (by simp [q14,h2,h3,h5,h7,h11])
  tauto

theorem q31 (x : ℕ) : 41580 * (q29 x).card ≤ 9547*x+291060 := by
  have := q15 (x/54)
  have := q16 (x/35)
  have := q17 (x/21)
  have := q18 (x/15)
  have := q20 (x/10)
  have := q21 x
  have : (q29 x).card ≤ (q4 q8 (x/54)).card + (q4 q9 (x/35)).card + (q4 q10 (x/21)).card + (q4 q11 (x/15)).card + (q4 q13 (x/10)).card + (q4 q14 x).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)) _)
  omega

end Coeff930

open Coeff930

theorem OMA.solution : OMA.R_Erdos930_erdos_930_variants_consecutive_integers_R1_H4_R1.H1 := by
  intro x
  constructor
  · refine ⟨q25 x,q24,q26 x,?_⟩
    have hc : q24.card.choose 2 = 300 := by decide +kernel
    have := q27 x
    omega
  · refine ⟨q29 x,q28,q30 x,?_⟩
    have hc : q28.card.choose 2 = 1485 := by decide +kernel
    have := q31 x
    omega

