import OMAReductions.R_oeis_a391205_R1_H2_R1

/-!
A391205, even bases. Credit: @William7743 with Codex.
Parent by @KeyJayY, decimal membership lemma by @ellisjr.
Source: https://oeis.org/A391205

Each branch refines only one of the two prime-power moduli at a time.
For a base divisible by 2^a we can certify min (a*k+d) e decimal places
of its kth power from the residue of the base modulo 2^(a+d) * 5^e.
At a leaf a final exact check excludes the representative itself.
-/

namespace OMA.R_oeis_a391205_R1_H2_R1_H1_R1

open OMA.R_oeis_a391205_R1

theorem precision {m x a d e i k : ℕ} (hm : 2^a ∣ m)
    (he : m ≡ x [MOD 2^(a+d) * 5^e]) (hi : i < min (a*k+d) e) :
    m^k / 10^i % 10 = x^k / 10^i % 10 := by
  obtain ⟨hd, hk⟩ := lt_min_iff.mp hi
  have h₅ := (he.of_dvd (dvd_mul_left _ _)).pow k
  have h₂ := he.of_dvd (dvd_mul_right _ _)
  rw [pow_add] at h₂
  have hx : 2^a ∣ x := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact (h₂.of_dvd (dvd_mul_right _ _)).symm.trans hm.modEq_zero_nat
  have pow₂ : m^k ≡ x^k [MOD 2^(a*k+d)] := by
    obtain ⟨u,rfl⟩ := hm
    obtain ⟨v,rfl⟩ := hx
    have h : u ≡ v [MOD 2^d] := by
      have ht := h₂.cancel_left_div_gcd (by positivity)
      simpa [Nat.gcd_mul_left, Nat.mul_div_cancel_left, show 0 < 2^a by positivity] using ht
    rw [mul_pow, mul_pow, pow_add, pow_mul]
    exact (h.pow k).mul_left' _
  have hcop : (2^(i+1)).Coprime (5^(i+1)) :=
    ((show Nat.Coprime 2 5 by decide).pow_left _).pow_right _
  have hg := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    ⟨pow₂.of_dvd (pow_dvd_pow 2 hd), h₅.of_dvd (pow_dvd_pow 5 hk)⟩
  rw [← mul_pow, show 2*5=10 by decide, pow_succ] at hg
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x^k)]
  exact congrArg (· / 10^i) hg

/-- A true step doubles the modulus, a false step multiplies it by five.
The proof follows the actual residue of m at each level. -/
theorem follow (m a d e r : ℕ) (steps : List Bool) (ok : ℕ → Bool)
    (ha : 0 < a) (hm : 2^a ∣ m) (unit : ¬ 5 ∣ m)
    (miss : ¬ ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k))
    (base : m % (2^(a+d)*5^e) = r)
    (start : 0 < e ∨ steps.head? = some false) :
    let visit := fun (binary : Bool) (next : ℕ → ℕ → ℕ → Bool) (d e r : ℕ) =>
      let d' := if binary then d+1 else d
      let e' := if binary then e else e+1
      (List.range (if binary then 2 else 5)).all fun j =>
        let t := r + 2^(a+d)*5^e*j
        t % 5 == 0 ||
        (List.range 14).any (fun k =>
          let i := min (a*(k+1)+d') e' - 1
          t^(k+1)/10^i%10 == 7) ||
        next d' e' t
    let leaf := fun (_ _ t : ℕ) => ok t && (decide (t < 1000000) ||
      (List.range 14).any fun k => (List.range 26).any fun i => t^(k+1)/10^(6+i)%10 == 7)
    let size := 2^(a+d)*5^e * (steps.map fun b => if b then 2 else 5).prod
    steps.foldr visit leaf d e r = true →
      ok (m % size) = true ∧ (1000000 ≤ m → size ≤ m) := by
  intro visit leaf
  induction steps generalizing d e r with
  | nil =>
    intro size cert
    change leaf d e r = true at cert
    have hsize : size = 2^(a+d)*5^e := by simp [size]
    rw [hsize, base]
    obtain ⟨pass,h⟩ := Bool.and_eq_true_iff.mp cert
    refine ⟨pass, fun low => ?_⟩
    by_contra! lt
    rw [Nat.mod_eq_of_lt lt] at base
    subst r
    rcases Bool.or_eq_true_iff.mp h with small | hit
    · exact (not_lt.mpr low) (of_decide_eq_true small)
    obtain ⟨k,hk,f⟩ := List.any_eq_true.mp hit
    obtain ⟨i,_,digit⟩ := List.any_eq_true.mp f
    exact miss ⟨k+1, List.mem_range.mp hk, mem7 (6+i) _ (eq_of_beq digit)⟩
  | cons b bs ih =>
    intro size cert
    let stride := 2^(a+d)*5^e
    let q : ℕ := if b then 2 else 5
    let u := if b then d+1 else d
    let v := if b then e else e+1
    have ev : 0 < v := by
      cases b
      · exact Nat.succ_pos e
      · exact start.resolve_right (by simp)
    have upd : 2^(a+u)*5^v = stride*q := by
      cases b <;> simp [u,v,stride,q,← Nat.add_assoc,pow_succ] <;> ring
    let j := m/stride%q
    let t := r+stride*j
    have eq : m % (2^(a+u)*5^v) = t := by
      rw [upd, Nat.mod_mul]
      unfold t
      exact congrArg (· + stride*j) base
    have hj : j < q := Nat.mod_lt _ (by unfold q; split <;> decide)
    rw [List.foldr_cons] at cert
    have pass := List.all_eq_true.mp cert j (List.mem_range.mpr hj)
    have hmod : m ≡ t [MOD 2^(a+u)*5^v] := by
      change m % _ = t % _
      rw [← eq, Nat.mod_mod]
    rcases Bool.or_eq_true_iff.mp pass with early | later
    · exfalso
      rcases Bool.or_eq_true_iff.mp early with skip | hit
      · have dvd : 5 ∣ 2^(a+u)*5^v :=
          dvd_mul_of_dvd_right (dvd_pow_self 5 ev.ne') _
        exact unit ((hmod.dvd_iff dvd).mpr (Nat.dvd_of_mod_eq_zero (eq_of_beq skip)))
      obtain ⟨k,hk,f⟩ := List.any_eq_true.mp hit
      let i := min (a*(k+1)+u) v - 1
      have hi : i < min (a*(k+1)+u) v := by
        have h : 0 < a*(k+1) := by positivity
        unfold i
        omega
      exact miss ⟨k+1, List.mem_range.mp hk, mem7 i _
        ((precision hm hmod hi).trans (eq_of_beq f))⟩
    · have sz : size = 2^(a+u)*5^v * (bs.map fun x => if x then 2 else 5).prod := by
        rw [upd, mul_assoc]
        simp [size,stride,q]
      rw [sz]
      exact ih u v t eq (Or.inl ev) later

set_option maxHeartbeats 15000000 in
theorem four_screen (m : ℕ) (hm : 4 ∣ m) (unit : ¬ 5 ∣ m)
    (miss : ¬ ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)) :
    m % 78125000 = 52419252 ∧ 781250000000000 ≤ m := by
  have h : ((m % 781250000000000) % 78125000 == 52419252) = true ∧
      (1000000 ≤ m → 781250000000000 ≤ m) := by
    apply follow m 2 0 0 0
      [false,false,false,false,false,false,false,false,false,false,true,true,false,
        true,false,true,false,true,false,true,false,true,false,true,false]
      (fun t => t%78125000 == 52419252) (by decide) hm unit miss
      (Nat.mod_eq_zero_of_dvd hm) (by decide)
    decide +kernel
  have eq := eq_of_beq h.1
  rw [Nat.mod_mod_of_dvd _ (by decide : 78125000 ∣ 781250000000000)] at eq
  exact ⟨eq,h.2 (by omega)⟩

set_option maxHeartbeats 7000000 in
/-- The last five digits alone suffice by exponent 13. -/
theorem window (m : ℕ) (hm : 8 ∣ m) (unit : ¬ 5 ∣ m) :
    ∃ k i : ℕ, 1 ≤ k ∧ k ≤ 13 ∧ i < 5 ∧ m^k / 10^i % 10 = 7 := by
  have table : (List.range 125).all (fun a => (List.range 25).all fun b =>
      let x := 8*(a*25+b)
      x % 5 == 0 || (List.range 13).any (fun j => (List.range (min (3*(j+1)) 5)).any
        fun i => x^(j+1) / 10^i % 10 == 7)) = true := by decide +kernel
  let x := m % 25000
  have lt : x < 25000 := Nat.mod_lt _ (by decide)
  have modx : m ≡ x [MOD 25000] := (Nat.mod_mod m 25000).symm
  have dv : 8 ∣ x := (modx.dvd_iff (by decide : 8 ∣ 25000)).mp hm
  have g := List.all_eq_true.mp table (x / 8 / 25) (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp g (x / 8 % 25)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : 8*(x / 8 / 25 * 25 + x / 8 % 25) = x := by omega
  simp only [eq, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with skip | hit
  · exact False.elim (unit ((modx.dvd_iff (by decide : 5 ∣ 25000)).mpr
      (Nat.dvd_of_mod_eq_zero skip)))
  obtain ⟨j,hj,h⟩ := List.any_eq_true.mp hit
  obtain ⟨i,hi,w⟩ := List.any_eq_true.mp h
  have le := List.mem_range.mp hi
  exact ⟨j+1,i,Nat.succ_pos _, List.mem_range.mp hj, (lt_min_iff.mp le).2,
    (precision (a := 3) (d := 0) (e := 5) hm modx le).trans (eq_of_beq w)⟩

/-- Neither reducing the exponent cap to 12 nor keeping only four places
gives a uniform test of this kind, even with 14 powers in the latter case. -/
theorem window_limits :
    (8 ∣ 6312 ∧ ¬ 5 ∣ 6312 ∧ ∀ k : Fin 13, ∀ i : Fin 5,
      (6312 : ℕ)^k.val / 10^i.val % 10 ≠ 7) ∧
    (8 ∣ 2152 ∧ ¬ 5 ∣ 2152 ∧ ∀ k : Fin 15, ∀ i : Fin 4,
      (2152 : ℕ)^k.val / 10^i.val % 10 ≠ 7) := by decide +kernel

/-- Appending any number of zeros preserves the bound on the exponent. -/
theorem multiple_eight (m j : ℕ) (hm : 8 ∣ m) (unit : ¬ 5 ∣ m) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 13 ∧ 7 ∈ Nat.digits 10 ((10^j*m)^k) := by
  obtain ⟨k,i,lo,hi,_,h⟩ := window m hm unit
  have pos : 0 < m := Nat.pos_of_ne_zero fun he => unit (by rw [he]; exact dvd_zero 5)
  refine ⟨k,lo,hi,?_⟩
  rw [mul_pow, ← pow_mul]
  exact (dz (j*k) _ (pow_pos pos k)).mpr (mem7 i _ h)

set_option maxHeartbeats 15000000 in
theorem two_screen (m : ℕ) (hm : m % 4 = 2) (unit : ¬ 5 ∣ m)
    (miss : ¬ ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)) :
    m % 1000 ∈ ([2,102,222,502,602] : List ℕ) ∧ (1000000 ≤ m → 1000000000 ≤ m) := by
  have h : ([2,102,222,502,602] : List ℕ).contains (m % 1000000000 % 1000) = true ∧
      (1000000 ≤ m → 1000000000 ≤ m) := by
    apply follow m 1 1 0 2
      [false,false,false,false,false,false,true,true,true,true,false,true,false,true,false,true]
      (fun t => [2,102,222,502,602].contains (t%1000)) (by decide)
      (by norm_num; omega) unit miss hm (by decide)
    decide +kernel
  rw [Nat.mod_mod_of_dvd _ (by decide : 1000 ∣ 1000000000)] at h
  exact ⟨List.contains_iff_mem.mp h.1,h.2⟩

/-- Only one congruence class remains for bases divisible by four. -/
def H1 : Prop :=
  ∀ m : ℕ, 781250000000000 ≤ m → m % 78125000 = 52419252 →
    (∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m^k / 10^i % 10 ≠ 7) →
    ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)

/-- The other branch has five possible three-digit endings. -/
def H2 : Prop :=
  ∀ m : ℕ, 1000000000 ≤ m → m % 1000 ∈ ([2,102,222,502,602] : List ℕ) →
    m % 1000000 ≠ 2 →
    (∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m^k / 10^i % 10 ≠ 7) →
    ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)

theorem main : H1 → H2 → OMA.R_oeis_a391205_R1_H2_R1.H1 := by
  intro four two m low ten even ne avoid
  by_contra miss
  have unit : ¬ 5 ∣ m := by omega
  by_cases h : 4 ∣ m
  · obtain ⟨res,lb⟩ := four_screen m h unit miss
    exact miss (four m lb res avoid)
  · obtain ⟨res,lb⟩ := two_screen m (by omega) unit miss
    exact miss (two m (lb low) res ne avoid)

end OMA.R_oeis_a391205_R1_H2_R1_H1_R1
