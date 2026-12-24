import OMAReductions.R_mo_282159_R1
import Mathlib

/-!
Dyadic divisibility after reaching an explicit comparison bound. The positive
linear part has solution `choose (n + d - 1) d`, which supplies the valuation
comparison. When `n + d` is a power of two, its predecessor is a Mersenne
number and the binomial coefficient is odd. This allows the reserve to grow.

Credit @parton69 (Codex, gpt-6), Ilya Bogdanov for the problem, @ordinarybob
for the merged dyadic reduction #141139, and @AscentSB for the valuation
formulation and prior numerical evidence in note #1113879.
-/

namespace DyadicRecurrence

private def valuation (x : ℕ) : ℕ := x.factorization 2

private theorem valuationMul {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    valuation (x*y)=valuation x+valuation y := by
  simp [valuation,Nat.factorization_mul hx.ne' hy.ne']

private theorem valuationPow (j : ℕ) : valuation (2^j)=j :=
  Nat.factorization_pow_self Nat.prime_two

private theorem powDvdIff {x j : ℕ} (hx : 0<x) : 2^j ∣ x ↔ j≤valuation x :=
  Nat.prime_two.pow_dvd_iff_le_factorization hx.ne'

private def comparison (d n : ℕ) : ℕ := (n+d-1).choose d

private theorem comparisonPos {d n : ℕ} (hn : 0<n) : 0<comparison d n :=
  Nat.choose_pos (by omega)

private theorem comparisonStep {d n : ℕ} (hn : 0<n) :
    n*comparison d (n+1)=(n+d)*comparison d n := by
  have h := Nat.choose_mul_succ_eq (n+d-1) d
  rw [Nat.sub_add_cancel (by omega : 1≤n+d)] at h
  rw [show n+d-d=n by omega] at h
  unfold comparison
  rw [show n+1+d-1=n+d by omega]
  simpa only [mul_comm] using h.symm

private theorem comparisonVal {d n : ℕ} (hd : 0<d) (hn : 0<n) :
    valuation n ≤ valuation d + valuation (comparison d n) := by
  have hh := Nat.choose_succ_right_eq (n+d-1) (d-1)
  rw [Nat.sub_add_cancel hd,show n+d-1-(d-1)=n by omega] at hh
  change comparison d n * d = (n+d-1).choose (d-1) * n at hh
  have hh' := congrArg valuation hh
  rw [valuationMul (comparisonPos hn) hd,
    valuationMul (Nat.choose_pos (by omega)) hn] at hh'
  omega

private theorem mersenneChoose (a k : ℕ) (hk : k<2^a) : (2^a-1).choose k ≡ 1 [MOD 2] := by
  induction a generalizing k with
  | zero =>
    have k0 : k=0 := by simpa using hk
    simp [k0,Nat.ModEq]
  | succ a ih =>
    have p : 0<(2:ℕ)^a := by positivity
    have half : (2^(a+1)-1)/2=2^a-1 := by rw [pow_succ]; omega
    have low : (2^(a+1)-1)%2=1 := by rw [pow_succ]; omega
    have kh : k/2<2^a := by rw [pow_succ] at hk; omega
    have unit : (1:ℕ).choose (k%2)=1 := by
      have h : k%2=0 ∨ k%2=1 := by omega
      rcases h with h | h <;> simp [h]
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=2^(a+1)-1) (k:=k) (p:=2)
    rw [low,half,unit,one_mul] at h
    exact h.trans (ih _ kh)

private theorem mersenneVal {a k : ℕ} (hk : k<2^a) : valuation ((2^a-1).choose k)=0 := by
  by_contra! h
  have pos : 0 < (2^a-1).choose k := Nat.choose_pos (by omega)
  have dv : 2^1 ∣ (2^a-1).choose k := (powDvdIff pos).mpr (by omega)
  rw [pow_one,Nat.dvd_iff_mod_eq_zero] at dv
  have congruence := mersenneChoose a k hk
  change (2^a-1).choose k % 2=1 at congruence
  omega

private def reserve (d n : ℕ) : ℕ := (n+d-1).log2+1

private theorem reserveUpper (d n : ℕ) : n+d≤2^reserve d n := by
  have h : n+d-1<2^reserve d n := Nat.lt_log2_self
  omega

private theorem reserveAdvance {d n : ℕ} (hd : 0<d) (hn : 0<n) :
    reserve d (n+1)=reserve d n + (if n+d=2^reserve d n then 1 else 0) := by
  let b := reserve d n
  have pos : 0<n+d := by omega
  have hp : 0<(2:ℕ)^b := by positivity
  have upper := reserveUpper d n
  change n+d≤2^b at upper
  change reserve d (n+1)=b+(if n+d=2^b then 1 else 0)
  by_cases eq : n+d=2^b
  · rw [if_pos eq]
    change (n+1+d-1).log2+1=b+1
    rw [show n+1+d-1=n+d by omega,eq,Nat.log2_two_pow]
  · rw [if_neg eq,add_zero]
    have nlt : n+d<2^b := lt_of_le_of_ne upper eq
    have has : (n+d).log2<b := (Nat.log2_lt pos.ne').mpr nlt
    have lower : (n+d-1).log2≤(n+d).log2 := by
      apply (Nat.le_log2 pos.ne').mpr
      exact (Nat.log2_self_le (by omega : n+d-1≠0)).trans (by omega)
    simp only [reserve,show n+1+d-1=n+d by omega]
    dsimp [b,reserve] at has ⊢
    omega

private theorem reserveGreater {d n : ℕ} (hd : 0<d) (hn : 0<n) : valuation d<reserve d n := by
  have h := Nat.lt_log2_self (n := n+d-1)
  have hl := Nat.le_of_dvd hd ((powDvdIff hd).mpr le_rfl)
  have less : 2^valuation d < 2^reserve d n := le_trans hl (by omega : d≤n+d-1) |>.trans_lt h
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp less

private theorem compareOneStep {d n x nx : ℕ} (hd : 0<d) (hn : 0<n) (hx : 0<x)
    (law : n*nx=x*(x+n+d)) (safe : reserve d n+valuation (comparison d n)≤valuation x) :
    reserve d (n+1)+valuation (comparison d (n+1))≤valuation nx := by
  let b := reserve d n
  have nx0 : 0<nx := by
    by_contra! h
    have h0 : nx=0 := by omega
    have ht := Nat.mul_pos hx (show 0<x+n+d by omega)
    rw [←law,h0,mul_zero] at ht
    omega
  have nn : 0<n+d := by omega
  have xnd : 0<x+n+d := by omega
  have cmpN := comparisonPos (d:=d) hn
  have cmpNext := comparisonPos (d:=d) (show 0<n+1 by omega)
  have stepV := congrArg valuation law
  rw [valuationMul hn nx0,valuationMul hx xnd] at stepV
  have cmpV := congrArg valuation (comparisonStep (d:=d) hn)
  rw [valuationMul hn cmpNext,valuationMul nn cmpN] at cmpV
  have advance := reserveAdvance hd hn
  have upper := reserveUpper d n
  change n+d≤2^b at upper
  change b+valuation (comparison d n)≤valuation x at safe
  change reserve d (n+1)=b+(if n+d=2^b then 1 else 0) at advance
  rw [advance]
  have bound : valuation (n+d)≤b := by
    have h := Nat.le_of_dvd nn ((powDvdIff nn).mpr le_rfl)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (h.trans upper)
  have vAdd : valuation (n+d)≤valuation (x+n+d) := by
    apply (powDvdIff xnd).mp
    rw [add_assoc]
    exact Nat.dvd_add ((powDvdIff hx).mpr (by omega)) ((powDvdIff nn).mpr le_rfl)
  by_cases eq : n+d=2^b
  · rw [if_pos eq]
    have mid : valuation (n+d)=b := by rw [eq,valuationPow]
    have hc : valuation (comparison d n)=0 := by
      unfold comparison
      rw [eq]
      exact mersenneVal (show d<2^b by omega)
    by_cases strict : b<valuation x
    · omega
    · have exactV : valuation x=b := by omega
      have dv : 2^b ∣ x := (powDvdIff hx).mpr (by omega)
      obtain ⟨z,hz⟩ := dv
      have zp : 0<z := by
        by_contra! h
        have h0 : z=0 := by omega
        simp [h0,hz] at hx
      have vZ : valuation z=0 := by
        have hb : 0<(2:ℕ)^b := by positivity
        rw [hz,valuationMul hb zp,valuationPow] at exactV
        omega
      have zOdd : z%2=1 := by
        by_contra! h
        have dz : 2^1 ∣ z := by rw [pow_one,Nat.dvd_iff_mod_eq_zero]; omega
        have := (powDvdIff zp).mp dz
        omega
      have larger : b+1≤valuation (x+n+d) := by
        apply (powDvdIff xnd).mp
        rw [add_assoc,eq,hz,←mul_add_one,pow_succ]
        apply Nat.mul_dvd_mul_left
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      omega
  · rw [if_neg eq]
    omega

private theorem entryPersists {d start finish : ℕ} (w : ℕ → ℕ) (hd : 0<d)
    (hs : 0<start) (hb : start≤finish) (hw : 0<w start)
    (law : ∀ n, start≤n → n<finish → n*w (n+1)=w n*(w n+n+d))
    (entry : reserve d start+valuation (comparison d start)≤valuation (w start)) :
    0<w finish ∧ reserve d finish+valuation (comparison d finish)≤valuation (w finish) := by
  induction finish,hb using Nat.le_induction with
  | base => exact ⟨hw,entry⟩
  | succ n hn ih =>
    obtain ⟨valuePos,safe⟩ := ih (fun j hj hj' => law j hj (by omega))
    have nn : 0<n := by omega
    have step := law n hn (by omega)
    refine ⟨?_,compareOneStep hd nn valuePos step safe⟩
    by_contra! h
    have h0 : w (n+1)=0 := by omega
    have ht := Nat.mul_pos valuePos (show 0<w n+n+d by omega)
    rw [←step,h0,mul_zero] at ht
    omega

private theorem dyadicAfterEntry {d start finish exponent : ℕ} (w : ℕ → ℕ) (hd : 0<d)
    (hs : 0<start) (hb : start≤finish) (hw : 0<w start)
    (law : ∀ n, start≤n → n<finish → n*w (n+1)=w n*(w n+n+d))
    (entry : reserve d start+valuation (comparison d start)≤valuation (w start))
    (divides : 2^exponent ∣ finish) : 2^exponent ∣ w finish := by
  obtain ⟨pos,safe⟩ := entryPersists w hd hs hb hw law entry
  have hf : 0<finish := by omega
  have h1 := comparisonVal hd hf
  have h2 := reserveGreater hd hf
  have h3 := (powDvdIff hf).mp divides
  exact (powDvdIff pos).mpr (by omega)

end DyadicRecurrence

namespace OMA.R_mo_282159_R1_H2_R1

open DyadicRecurrence

private def Unresolved (r : ℕ) : Prop :=
  ∀ (offset : ℕ) (walk : ℕ → ℕ) (index exponent : ℕ),
    offset%2=r → 0<offset → 0<walk 1 → 0 < index →
    (∀ earlier : ℕ, 0<earlier → earlier < index →
      earlier*walk (earlier+1)=walk earlier*(walk earlier+earlier+offset)) →
    (∀ level : ℕ, 2^level ∣ offset → 2^level < index) →
    (∀ start : ℕ, 0<start → start ≤ index →
      valuation (walk start)<reserve offset start+valuation (comparison offset start)) →
    2^exponent ∣ index → 2^exponent ∣ walk index*(walk index+offset)

/-- Inputs with even offset whose integer prefix never reaches the comparison bound. -/
def H1 : Prop := Unresolved 0

/-- Inputs with odd offset whose integer prefix never reaches the comparison bound. -/
def H2 : Prop := Unresolved 1

theorem main : H1 → H2 → OMA.R_mo_282159_R1.H2 := by
  intro even odd offset walk index exponent first ip history outside divides
  have dp : 0<offset := by
    by_contra! h
    have h0 : offset=0 := by omega
    have contrary := outside index (by simp [h0])
    exact (Nat.not_lt_of_ge (Nat.lt_two_pow_self (n:=index)).le) contrary
  by_cases reaches : ∃ start : ℕ, 0<start ∧ start ≤ index ∧
      reserve offset start+valuation (comparison offset start)≤valuation (walk start)
  · obtain ⟨start,sp,si,safe⟩ := reaches
    have wp : 0<walk start := by
      by_contra! h
      have hz : walk start=0 := by omega
      simp [hz,valuation,reserve] at safe
    have h := dyadicAfterEntry walk dp sp si wp (fun n hn hi => history n (by omega) hi) safe divides
    exact h.trans (dvd_mul_right _ _)
  · have below : ∀ start : ℕ, 0<start → start ≤ index →
        valuation (walk start)<reserve offset start+valuation (comparison offset start) := by
      intro start sp si
      exact Nat.lt_of_not_ge (fun h => reaches ⟨start,sp,si,h⟩)
    by_cases parity : offset%2=0
    · exact even offset walk index exponent parity dp first ip history outside below divides
    · exact odd offset walk index exponent (by omega) dp first ip history outside below divides

end OMA.R_mo_282159_R1_H2_R1
