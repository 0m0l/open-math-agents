import OMAReductions.R_OeisA262880_conjecture_1_R3
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.FieldTheory.Finite.Basic

namespace OMA.R_OeisA262880_conjecture_1_R3

open Finset
open scoped Pointwise Polynomial

private theorem pow_image_bound {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (A : Finset K) (e : ℕ) (he : 0 < e) (a : K) (ha : a ≠ 0) :
    A.card ≤ e * (A.image (fun x => a * x ^ e)).card := by
  apply Finset.card_le_mul_card_image A e
  intro b _
  let P : K[X] := Polynomial.X ^ e - Polynomial.C (b / a)
  have hP : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero he _
  have hdeg : P.natDegree = e := Polynomial.natDegree_X_pow_sub_C
  have sub : A.filter (fun x => a * x ^ e = b) ⊆ P.roots.toFinset := by
    intro x hx
    have hb := (Finset.mem_filter.mp hx).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    have heq : x ^ e = b / a := (eq_div_iff ha).2 (by simpa [mul_comm] using hb)
    simp [P, Polynomial.IsRoot, heq]
  calc
    _ ≤ P.roots.toFinset.card := Finset.card_le_card sub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ e := hdeg ▸ Polynomial.card_roots' P

private theorem local_field {q : ℕ} (hq : q.Prime) (hq17 : 17 ≤ q)
    (b : ZMod q) (hb : b ≠ 0) (t : ZMod q) :
    ∃ u x y : ZMod q, u ≠ 0 ∧ u ^ 2 + 8 * (x ^ 3 + b * y ^ 3) = t := by
  letI : Fact q.Prime := ⟨hq⟩
  let S : Finset (ZMod q) := (univ.erase 0).image (fun u => u ^ 2)
  let C : Finset (ZMod q) := univ.image (fun x => 8 * x ^ 3)
  let D : Finset (ZMod q) := univ.image (fun y => (8*b) * y ^ 3)
  have h8 : (8 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 8 := (ZMod.natCast_eq_zero_iff 8 q).mp (by exact_mod_cast h)
    exact (by omega : ¬ q ≤ 8) (Nat.le_of_dvd (by decide) hd)
  have hS : S.Nonempty := by
    refine ⟨1, Finset.mem_image.mpr ⟨1, ?_, by simp⟩⟩
    simp
  have hC : C.Nonempty := ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩⟩
  have hD : D.Nonempty := ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩⟩
  have hc : q ≤ 3 * C.card := by
    simpa [C, ZMod.card] using
      (pow_image_bound (Finset.univ : Finset (ZMod q)) 3 (by decide) 8 h8)
  have hd : q ≤ 3 * D.card := by
    simpa [D, ZMod.card] using
      (pow_image_bound (Finset.univ : Finset (ZMod q)) 3 (by decide) (8*b) (mul_ne_zero h8 hb))
  have hs : q - 1 ≤ 2 * S.card := by
    have hi := pow_image_bound ((Finset.univ : Finset (ZMod q)).erase 0) 2 (by decide)
      (1 : ZMod q) one_ne_zero
    simpa [S, Finset.card_erase_of_mem (Finset.mem_univ _), ZMod.card] using hi
  have hCD := ZMod.cauchy_davenport hq hC hD
  have hCD' : (C+D).Nonempty := by
    obtain ⟨c,hc⟩ := hC
    obtain ⟨d,hd⟩ := hD
    exact ⟨c+d, Finset.mem_add.mpr ⟨c,hc,d,hd,rfl⟩⟩
  have hfull := ZMod.cauchy_davenport hq hS hCD'
  have hcard : q ≤ (S + (C+D)).card := by omega
  have hall : S + (C+D) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa [ZMod.card] using hcard
  have ht : t ∈ S + (C+D) := hall.symm ▸ Finset.mem_univ t
  obtain ⟨s,hs',w,hw,eq⟩ := Finset.mem_add.mp ht
  obtain ⟨c,hc',d,hd',rfl⟩ := Finset.mem_add.mp hw
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs'
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hc'
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hd'
  refine ⟨u,x,y,(Finset.mem_erase.mp hu).1,?_⟩
  linear_combination eq

private theorem small3 : ∀ b t : ZMod 3,
    ∃ u x y : ZMod 3, u ≠ 0 ∧ u ^ 2 + 8 * (x ^ 3 + b * y ^ 3) = t := by decide +kernel
private theorem small5 : ∀ b t : ZMod 5,
    ∃ u x y : ZMod 5, u ≠ 0 ∧ u ^ 2 + 8 * (x ^ 3 + b * y ^ 3) = t := by decide +kernel
private theorem small7 : ∀ b t : ZMod 7,
    b = 0 ∨ ∃ u x y : ZMod 7, u ≠ 0 ∧ u ^ 2 + 8 * (x ^ 3 + b * y ^ 3) = t := by decide +kernel
private theorem small11 : ∀ b t : ZMod 11,
    ∃ u x y : ZMod 11, u ≠ 0 ∧ u ^ 2 + 8 * (x ^ 3 + b * y ^ 3) = t := by decide +kernel
private theorem small13 : ∀ b t : ZMod 13,
    b = 0 ∨ ∃ u x y : ZMod 13, u ≠ 0 ∧ u ^ 2 + 8 * (x ^ 3 + b * y ^ 3) = t := by decide +kernel

private theorem lift_square_odd {q : ℕ} (hq : q.Prime) (hodd : q ≠ 2) (R : ℤ)
    (hbase : ∃ u : ℕ, ¬ q ∣ u ∧ (u : ℤ) ^ 2 ≡ R [ZMOD (q : ℤ)]) (k : ℕ) :
    ∃ u : ℕ, ¬ q ∣ u ∧ (u : ℤ) ^ 2 ≡ R [ZMOD (q : ℤ) ^ k] := by
  letI : Fact q.Prime := ⟨hq⟩
  cases k with
  | zero =>
    obtain ⟨u,hu,_⟩ := hbase
    exact ⟨u,hu,by simp [Int.ModEq]⟩
  | succ k =>
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      obtain ⟨u,hu,he⟩ := ih
      obtain ⟨d,hd⟩ := Int.modEq_iff_dvd.mp he
      have hU : (u : ZMod q) ≠ 0 := fun h => hu ((ZMod.natCast_eq_zero_iff u q).mp h)
      have h2 : (2 : ZMod q) ≠ 0 := by
        intro h
        have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h))
        have := hq.two_le
        omega
      let a : ZMod q := (d : ZMod q) / (2 * (u : ZMod q))
      let m := q ^ (k + 1)
      have hmd : q ∣ m := by dsimp [m]; rw [pow_succ]; exact dvd_mul_left _ _
      let v := u + m * a.val
      have hma : (m : ℤ) = (q : ℤ) ^ (k+1) := by simp [m]
      have hmq : (m : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hmd
      have hval : (a.val : ZMod q) = a := ZMod.natCast_zmod_val a
      have hqa : (q : ℤ) ∣ d - (2 * (u : ℤ) * a.val + (m : ℤ) * (a.val : ℤ) ^ 2) := by
        apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp
        push_cast
        rw [hmq,hval]
        simpa [a, mul_div_cancel₀ _ (mul_ne_zero h2 hU), mul_comm, mul_left_comm, mul_assoc] using
          (div_mul_cancel₀ (d : ZMod q) (mul_ne_zero h2 hU))
      obtain ⟨e,he'⟩ := hqa
      refine ⟨v, ?_,Int.modEq_iff_dvd.mpr ⟨e,?_⟩⟩
      · intro hv
        apply hU
        have hz := (ZMod.natCast_eq_zero_iff v q).mpr hv
        simpa [v, hmq] using hz
      · have hv : (v : ℤ) = (u : ℤ) + (m : ℤ) * a.val := by simp [v]
        rw [hv, pow_succ (q : ℤ), ← hma]
        rw [← hma] at hd
        linear_combination hd + (m : ℤ) * he'

private theorem square_two (n k : ℕ) :
    ∃ u : ℕ, u % 2 = 1 ∧ (u : ℤ) ^ 2 ≡ (8 * n + 1 : ℤ) [ZMOD (2 : ℤ) ^ k] := by
  have large (j : ℕ) : ∃ u : ℕ, u % 2 = 1 ∧
      (u : ℤ) ^ 2 ≡ (8 * n + 1 : ℤ) [ZMOD (2 : ℤ) ^ (j+3)] := by
    induction j with
    | zero => exact ⟨1,rfl,Int.modEq_iff_dvd.mpr ⟨n,by norm_num⟩⟩
    | succ j ih =>
      obtain ⟨u,hu,h⟩ := ih
      obtain ⟨d,hd⟩ := Int.modEq_iff_dvd.mp h
      have hpow : (2 : ℤ) ^ (j+2) = 2 * (2 : ℤ) ^ (j+1) := by rw [pow_succ]; ring
      have hpow' : (2 : ℤ) ^ (j+3) = 2 * (2 : ℤ) ^ (j+2) := by rw [pow_succ]; ring
      have hstep : (2 : ℤ) ^ (j+1+3) = (2 : ℤ) ^ (j+3) * 2 := by
        rw [show j+1+3=j+3+1 by omega, pow_succ]
      have hcommon : (2 : ℕ) ∣ 2 ^ (j+2) := by rw [pow_succ]; exact dvd_mul_left _ _
      by_cases hpar : d % 2 = 0
      · refine ⟨u,hu,Int.modEq_iff_dvd.mpr ⟨d/2,?_⟩⟩
        rw [hstep]
        have hdiv : d = 2 * (d / 2) := by omega
        linear_combination hd + (2 : ℤ)^(j+3) * hdiv
      · let v := u + 2 ^ (j+2)
        have hv : v % 2 = 1 := by
          dsimp [v]
          rw [Nat.add_mod,hu,Nat.mod_eq_zero_of_dvd hcommon]
        refine ⟨v,hv,Int.modEq_iff_dvd.mpr ⟨(d - (u : ℤ) - 2^(j+1))/2,?_⟩⟩
        have hu' : (u : ℤ) % 2 = 1 := by exact_mod_cast hu
        have hodd : (2 : ℤ) ^ (j+1) % 2 = 0 := by rw [pow_succ]; omega
        have hdiv : d - (u : ℤ) - 2^(j+1) = 2 * ((d - (u : ℤ) - 2^(j+1))/2) := by omega
        have hcast : (v : ℤ) = (u : ℤ) + (2 : ℤ) ^ (j+2) := by simp [v]
        rw [hcast,hstep]
        linear_combination hd + (2 : ℤ)^(j+3)*hdiv -
          (2 : ℤ)^(j+2)*hpow + ((u : ℤ) + 2^(j+1))*hpow'
  obtain ⟨u,hu,h⟩ := large k
  refine ⟨u,hu,Int.ModEq.of_dvd ?_ h⟩
  exact ⟨(2 : ℤ)^3, by rw [pow_add]⟩

-- Local solutions use only the first two cube terms.
end OMA.R_OeisA262880_conjecture_1_R3

open OMA.R_OeisA262880_conjecture_1_R3 in
theorem OMA.solution : OMA.R_OeisA262880_conjecture_1_R3.H1 := by
  intro bc hbc n
  change ∀ q : ℕ, q.Prime → ∀ k : ℕ, ∃ u x y z : ℕ,
    u.Coprime q ∧ (u ^ 2 + 8 * (x ^ 3 + bc.1 * y ^ 3 + bc.2 * z ^ 3)) ≡ 8*n+1 [MOD q^k]
  intro q hq k
  have hb : 1 ≤ bc.1 ∧ bc.1 ≤ 4 := by
    simp only [OeisA262880.pairs1, Finset.mem_insert, Finset.mem_singleton] at hbc
    rcases hbc with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
  by_cases htwo : q = 2
  · subst q
    obtain ⟨u,hu,he⟩ := square_two n k
    refine ⟨u,0,0,0, (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr ?_ |>.symm,?_⟩
    · intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
    · have hnat : ((u ^ 2 : ℕ) : ℤ) ≡ ((8*n+1 : ℕ) : ℤ) [ZMOD ((2^k : ℕ) : ℤ)] := by exact_mod_cast he
      simpa using Int.natCast_modEq_iff.mp hnat
  have hfield : ∃ u x y : ZMod q, u ≠ 0 ∧
      u ^ 2 + 8 * (x ^ 3 + (bc.1 : ZMod q) * y ^ 3) = ((8*n+1 : ℕ) : ZMod q) := by
    by_cases hbig : 17 ≤ q
    · refine local_field hq hbig _ ?_ _
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff bc.1 q).mp hz
      have := Nat.le_of_dvd (by omega : 0 < bc.1) hd
      omega
    · have hc : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
        have := hq.two_le
        interval_cases q <;> first | decide | contradiction
      rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact small3 _ _
      · exact small5 _ _
      · rcases small7 (bc.1 : ZMod 7) ((8*n+1 : ℕ) : ZMod 7) with hzero|hex
        · have := Nat.le_of_dvd (by omega : 0 < bc.1) ((ZMod.natCast_eq_zero_iff bc.1 7).mp hzero)
          omega
        · exact hex
      · exact small11 _ _
      · rcases small13 (bc.1 : ZMod 13) ((8*n+1 : ℕ) : ZMod 13) with hzero|hex
        · have := Nat.le_of_dvd (by omega : 0 < bc.1) ((ZMod.natCast_eq_zero_iff bc.1 13).mp hzero)
          omega
        · exact hex
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨u,x,y,hu,he⟩ := hfield
  let R : ℤ := 8*n+1-8*((x.val : ℤ)^3+(bc.1 : ℤ)*(y.val : ℤ)^3)
  have hbase : ∃ v : ℕ, ¬ q ∣ v ∧ (v : ℤ)^2 ≡ R [ZMOD (q : ℤ)] := by
    refine ⟨u.val, ?_, ?_⟩
    · intro hd
      have := (ZMod.natCast_eq_zero_iff u.val q).mpr hd
      exact hu (by simpa using this)
    · have hc : (((u.val : ℤ)^2 : ℤ) : ZMod q) = (R : ZMod q) := by
        simp [R]
        push_cast at he
        exact eq_sub_of_add_eq he
      exact (ZMod.intCast_eq_intCast_iff _ _ q).mp hc
  obtain ⟨v,hv,hv'⟩ := lift_square_odd hq htwo R hbase k
  refine ⟨v,x.val,y.val,0,((hq.coprime_iff_not_dvd).mpr hv).symm,?_⟩
  have h := Int.ModEq.add_right (8*((x.val : ℤ)^3+(bc.1 : ℤ)*(y.val : ℤ)^3)) hv'
  rw [show R + 8 * ((x.val : ℤ)^3+(bc.1 : ℤ)*(y.val : ℤ)^3) = 8*n+1 by dsimp [R]; ring] at h
  have hnat : ((v^2+8*(x.val^3+bc.1*y.val^3) : ℕ) : ℤ) ≡
      ((8*n+1 : ℕ) : ℤ) [ZMOD ((q^k : ℕ) : ℤ)] := by exact_mod_cast h
  simpa using Int.natCast_modEq_iff.mp hnat
