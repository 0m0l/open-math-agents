import OMAStatements.S_mo_46901
import Mathlib

-- Problem: mo-46901
-- Upstream: https://mathoverflow.net/questions/46901
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_46901
open OMA.S_mo_46901
open Nat

lemma parity (n x : ℕ) : 2 ∣ Nat.gcd n x ↔ 2 ∣ n ∧ 2 ∣ x :=
  ⟨fun h => ⟨h.trans (Nat.gcd_dvd_left ..), h.trans (Nat.gcd_dvd_right ..)⟩,
    fun h => Nat.dvd_gcd h.1 h.2⟩

lemma triple {n x y : ℕ} (hn : 0 < n) (h : Nat.gcd (Nat.gcd n x) y = 1) :
    Nat.gcd n (x+y) + Nat.gcd n x + Nat.gcd n y ≤ n + 2 ∧
    2 ∣ (n + 2 - (Nat.gcd n (x+y) + Nat.gcd n x + Nat.gcd n y)) := by
  have one (d : ℕ) (dn : d ∣ n) (dx : d ∣ x) (dy : d ∣ y) : d = 1 :=
    Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd (Nat.dvd_gcd dn dx) dy : d ∣ 1)
  have ab : Coprime (Nat.gcd n (x+y)) (Nat.gcd n x) := by
    apply one
    · exact (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
    · exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)
    · exact (Nat.dvd_add_iff_right ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..))).mpr
        ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..))
  have ac : Coprime (Nat.gcd n (x+y)) (Nat.gcd n y) := by
    apply one
    · exact (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
    · exact (Nat.dvd_add_iff_left ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..))).mpr
        ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..))
    · exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)
  have bc : Coprime (Nat.gcd n x) (Nat.gcd n y) := by
    apply one
    · exact (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
    · exact (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..)
    · exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)
  have prod := Nat.le_of_dvd hn ((ac.mul_left bc).mul_dvd_of_dvd_of_dvd
    (ab.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)) (Nat.gcd_dvd_left ..))
  have bound (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : a+b ≤ a*b+1 := by
    nlinarith
  have ha := gcd_pos_of_pos_left (x+y) hn
  have hb := gcd_pos_of_pos_left x hn
  have hc := gcd_pos_of_pos_left y hn
  have := bound _ _ ha hb
  have aux := bound _ _ (Nat.mul_pos ha hb) hc
  constructor
  · omega
  · have := parity n x
    have := parity n y
    have := parity n (x+y)
    omega

structure Side (n m k x y D S G : ℕ) : Prop where
  pos : 0 < k
  divides : k ∣ m
  bound : S ≤ D + 2
  even : 2 ∣ D + 2 - S
  marked : dmEulerChar G S = D ∧ 0 < dmEulerChar G S
  unmarked : 0 < dmEulerChar G (m/k) ↔ x+y < n
  balance : 2 * (k * G) + m + x + y = n + 2*k

lemma side {n m k x y : ℕ} (hn : 0 < n) (hm : m = Nat.gcd n (x+y))
    (hk : k = Nat.gcd (Nat.gcd n x) y) :
    Side n m k (Nat.gcd n x) (Nat.gcd n y) (n/k)
      (m/k + Nat.gcd n x/k + Nat.gcd n y/k)
      ((n/k + 2 - (m/k + Nat.gcd n x/k + Nat.gcd n y/k))/2) := by
  have kp : 0 < k := hk.symm ▸ gcd_pos_of_pos_left y (gcd_pos_of_pos_left x hn)
  have kx' : k ∣ Nat.gcd n x := hk.symm ▸ Nat.gcd_dvd_left ..
  have kn := kx'.trans (Nat.gcd_dvd_left ..)
  have kx := kx'.trans (Nat.gcd_dvd_right ..)
  have ky : k ∣ y := hk.symm ▸ Nat.gcd_dvd_right ..
  have ky' := Nat.dvd_gcd kn ky
  have km : k ∣ m := hm.symm ▸ Nat.dvd_gcd kn (dvd_add kx ky)
  have dp := Nat.div_pos (Nat.le_of_dvd hn kn) kp
  have red : Nat.gcd (Nat.gcd (n/k) (x/k)) (y/k) = 1 := by
    rw [Nat.gcd_div kn kx, Nat.gcd_div kx' ky, ← hk, Nat.div_self kp]
  have t := triple dp red
  rw [← Nat.add_div_of_dvd_left ky, Nat.gcd_div kn (dvd_add kx ky), ← hm,
      Nat.gcd_div kn kx, Nat.gcd_div kn ky] at t
  refine ⟨kp, km, t.1, t.2, ?_, ?_, ?_⟩
  · unfold dmEulerChar
    omega
  · unfold dmEulerChar
    have e : Nat.gcd n x + Nat.gcd n y < n ↔ Nat.gcd n x/k + Nat.gcd n y/k < n/k := by
      rw [← Nat.mul_lt_mul_left kp (b := Nat.gcd n x/k + Nat.gcd n y/k), Nat.mul_add,
        Nat.mul_div_cancel' kx', Nat.mul_div_cancel' ky', Nat.mul_div_cancel' kn]
    rw [e]
    omega
  · have eq : 2 * ((n/k + 2 - (m/k + Nat.gcd n x/k + Nat.gcd n y/k))/2)
        + (m/k + Nat.gcd n x/k + Nat.gcd n y/k) = n/k + 2 := by omega
    have e := congrArg (k * ·) eq
    simp only [Nat.mul_add, Nat.mul_div_cancel' km, Nat.mul_div_cancel' kx',
      Nat.mul_div_cancel' ky', Nat.mul_div_cancel' kn, Nat.mul_left_comm k 2] at e
    omega

lemma outer (C : CyclicCover4) :
    Side C.N (nodeCount C) (outerCompCount C) (Nat.gcd C.N C.b) (Nat.gcd C.N C.d)
      (outerDeg C) (outerMarkedSpecial C) (outerCompGenus C) := by
  have hs : C.N ∣ (C.a+C.c) + (C.b+C.d) := by
    convert C.hsum using 1
    omega
  have hm : nodeCount C = Nat.gcd C.N (C.b+C.d) := by
    apply Nat.dvd_antisymm
    · have h := Nat.gcd_dvd_left C.N (C.a+C.c)
      exact Nat.dvd_gcd h ((Nat.dvd_add_iff_right (Nat.gcd_dvd_right ..)).mpr (h.trans hs))
    · have h := Nat.gcd_dvd_left C.N (C.b+C.d)
      exact Nat.dvd_gcd h ((Nat.dvd_add_iff_left (Nat.gcd_dvd_right ..)).mpr (h.trans hs))
  apply side (by have := C.hN; omega) hm
  change Nat.gcd (nodeCount C) C.b = _
  rw [hm, Nat.gcd_assoc, Nat.gcd_comm (C.b+C.d), add_comm C.b C.d, Nat.gcd_add_self_right, Nat.gcd_assoc]

lemma bubble (C : CyclicCover4) :
    Side C.N (nodeCount C) (bubbleCompCount C) (Nat.gcd C.N C.a) (Nat.gcd C.N C.c)
      (bubbleDeg C) (bubbleMarkedSpecial C) (bubbleCompGenus C) :=
  side (by have := C.hN; omega) rfl rfl

lemma cop (C : CyclicCover4) : Coprime (outerCompCount C) (bubbleCompCount C) := by
  apply Nat.eq_one_of_dvd_one
  rw [← C.hconn]
  have l := Nat.gcd_dvd_left (outerCompCount C) (bubbleCompCount C)
  have r := Nat.gcd_dvd_right (outerCompCount C) (bubbleCompCount C)
  exact Nat.dvd_gcd (r.trans (Nat.gcd_dvd_left ..))
    (Nat.dvd_gcd (l.trans (Nat.gcd_dvd_right ..)) (r.trans (Nat.gcd_dvd_right ..)))

lemma product (C : CyclicCover4) : outerCompCount C * bubbleCompCount C ∣ nodeCount C :=
  (cop C).mul_dvd_of_dvd_of_dvd (outer C).divides (bubble C).divides

lemma nodes (C : CyclicCover4) : 0 < nodeCount C :=
  Nat.gcd_pos_of_pos_left _ (by have := C.hN; omega)

lemma graph (C : CyclicCover4) : dualGraphBipartiteConnected C := by
  have a := (outer C).pos
  have b := (bubble C).pos
  refine ⟨a, b, nodes C, fun i j hi hj => ?_⟩
  let e := Nat.chineseRemainder (cop C) i j
  refine ⟨e.val, lt_of_lt_of_le (Nat.chineseRemainder_lt_mul (cop C) i j a.ne' b.ne')
    (Nat.le_of_dvd (nodes C) (product C)), ?_, ?_⟩
  · exact Eq.trans e.property.1 (Nat.mod_eq_of_lt hi)
  · exact Eq.trans e.property.2 (Nat.mod_eq_of_lt hj)

lemma total (C : CyclicCover4) :
    0 ≤ arithmeticGenus C ∧
    2 * arithmeticGenus C + smoothMarkedCount C = 2 * (C.N : ℤ) + 2 := by
  have a := (outer C).pos
  have b := (bubble C).pos
  have p := Nat.le_of_dvd (nodes C) (product C)
  have h : outerCompCount C + bubbleCompCount C ≤ nodeCount C + 1 := by nlinarith
  have e := (outer C).balance
  have f := (bubble C).balance
  unfold arithmeticGenus smoothMarkedCount
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  omega

end OMA.Aux_mo_46901

open OMA.S_mo_46901 OMA.Aux_mo_46901

theorem OMA.solution : type_of% @OMA.S_mo_46901.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C
    have := total C
    have := C.hN
    unfold dmEulerChar smoothGenus
    omega
  · intro C
    have a := outer C
    have b := bubble C
    refine ⟨a.divides, b.divides, product C, cop C, graph C, a.bound, a.even,
      b.bound, b.even, ?_⟩
    have := total C
    unfold smoothGenus
    omega
  · intro C
    exact ⟨(outer C).marked.1, (outer C).marked.2, (bubble C).marked⟩
  · intro C
    exact ⟨(outer C).unmarked, (bubble C).unmarked⟩
  · refine ⟨⟨5,1,1,1,2,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩, ?_⟩
    decide
  · refine ⟨⟨4,2,1,2,3,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩, ?_⟩
    decide
