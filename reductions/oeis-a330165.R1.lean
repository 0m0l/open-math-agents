import OMAStatements.S_oeis_a330165

-- Credit: @nixhound
namespace OMA.R_oeis_a330165_R1
open OMA.S_oeis_a330165

-- A small split prime in the fundamental-discriminant case, in root form.
def H1 : Prop := ∀ d : ℕ, Squarefree d → 3315 < d → d % 8 = 3 →
  ∃ p b : ℕ, p.Prime ∧ 0 < b ∧ b < p ∧ 4*p^2 < d ∧ 4*p ∣ d+b^2

-- Descent for nonmaximal orders: remove a prime from the conductor.
-- The class number formula and genus number bound limit that prime to 7.
def H2 : Prop := ∀ d : ℕ, d % 4 = 3 → ¬Squarefree d → OneClassPerGenus d →
  ∃ p m : ℕ, p.Prime ∧ p ≤ 7 ∧ d = p^2*m ∧ OneClassPerGenus m

theorem even_lead_excludes (k : ℕ) (hk : 3 ≤ k) : ¬ OneClassPerGenus (8*k-1) := by
  intro h
  have hd : ((8*k-1 : ℕ) : ℤ) = 8*(k : ℤ)-1 := by omega
  have hr : IsReducedPrimitive 2 1 k := by
    refine ⟨by decide, by decide, by decide, by omega, by omega, ?_⟩
    simp
  have amb := h 2 1 k hr (by rw [hd]; ring)
  omega


theorem smallPrimeExcludes (d p b : ℕ) (hp : p.Prime) (hb : 0 < b)
    (hlt : b < p) (hsize : 4*p^2 < d) (hdvd : 4*p ∣ d+b^2) : ¬ OneClassPerGenus d := by
  obtain ⟨c, hc⟩ := hdvd
  have hp0 := hp.pos
  have hpc : p < c := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left (4*p) h]
  have hcop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hb hlt)
  have hg : Nat.gcd p (Nat.gcd b c) = 1 :=
    (hcop.coprime_dvd_right (Nat.gcd_dvd_left b c)).gcd_eq_one
  have hr : IsReducedPrimitive p b c := by
    refine ⟨by exact_mod_cast hp0, by omega, by exact_mod_cast hlt.le,
      by exact_mod_cast hpc.le, by omega, ?_⟩
    simpa [Int.gcd] using hg
  have hdisc : (b : ℤ)^2 - 4*p*c = -(d : ℤ) := by
    have e : (d : ℤ) + (b : ℤ)^2 = 4*(p : ℤ)*c := by exact_mod_cast hc
    linarith
  intro h
  have amb := h _ _ _ hr hdisc
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem finiteFacts :
    let L : Finset ℕ := {3, 7, 11, 15, 19, 27, 35, 43, 51, 67, 75, 91, 99, 115, 123, 147, 163, 187, 195, 235, 267, 315, 403, 427, 435, 483, 555, 595, 627, 715, 795, 1155, 1435, 1995, 3003, 3315}
    (∀ d ∈ L, OneClassPerGenus d) ∧
    (∀ d ≤ 3315, d % 4 = 3 → OneClassPerGenus d → d ∈ L) ∧
    (∀ m ∈ L, ∀ p ∈ ([3,5,7] : List ℕ), OneClassPerGenus (p^2*m) → p^2*m ∈ L) := by
  let L : Finset ℕ := {3, 7, 11, 15, 19, 27, 35, 43, 51, 67, 75, 91, 99, 115, 123, 147, 163, 187, 195, 235, 267, 315, 403, 427, 435, 483, 555, 595, 627, 715, 795, 1155, 1435, 1995, 3003, 3315}
  let entries : List ℕ := [3, 7, 11, 15, 19, 27, 35, 43, 51, 67, 75, 91, 99, 115, 123, 147, 163, 187, 195, 235, 267, 315, 403, 427, 435, 483, 555, 595, 627, 715, 795, 1155, 1435, 1995, 3003, 3315]
  let certificate (d : ℕ) : Bool :=
    (List.range ((d / 3).sqrt + 1)).all fun x =>
      let a : ℤ := x
      (List.range (2*x + 1)).all fun y =>
        let b : ℤ := (y : ℤ) - a
        let c := ((d : ℤ) + b^2) / (4*a)
        decide (b = 0 ∨ b = a ∨ a = c ∨ b^2 - 4*a*c ≠ -(d : ℤ) ∨
          ¬ (0 < a ∧ -a < b ∧ b ≤ a ∧ a ≤ c ∧ (a = c → 0 ≤ b) ∧ Int.gcd a (Int.gcd b c) = 1))
  have sound (d : ℕ) (h : certificate d = true) : OneClassPerGenus d := by
    intro a b c hr hd
    obtain ⟨ha, hlo, hhi, hac, heq, hg⟩ := hr
    have bound : 3*a^2 ≤ (d : ℤ) := by
      nlinarith [mul_nonneg (show 0 ≤ a+b by omega) (show 0 ≤ a-b by omega),
        mul_nonneg ha.le (sub_nonneg.mpr hac)]
    have hn : a.toNat^2 ≤ d / 3 := by
      have hh : a.toNat^2 * 3 ≤ d := by
        exact_mod_cast (show (a.toNat : ℤ)^2 * 3 ≤ (d : ℤ) by
          rw [Int.toNat_of_nonneg ha.le]; linarith)
      omega
    have hx : a.toNat ∈ List.range ((d / 3).sqrt + 1) := by
      rw [List.mem_range, Nat.lt_succ_iff]
      exact (Nat.le_sqrt.mpr (by simpa [pow_two] using hn))
    have hy : (a+b).toNat ∈ List.range (2*a.toNat+1) := by simp only [List.mem_range]; omega
    unfold certificate at h
    have q := List.all_eq_true.mp (List.all_eq_true.mp h _ hx) _ hy
    have hdiv : ((d : ℤ)+b^2)/(4*a) = c := by
      have t : (d : ℤ)+b^2 = c*(4*a) := by linarith only [hd, show 4*a*c = c*(4*a) by ring]
      rw [t, Int.mul_ediv_cancel _ (by positivity : 4*a ≠ 0)]
    have hb : ((a+b).toNat : ℤ) - a = b := by omega
    simp only [hb, Int.toNat_of_nonneg ha.le, hdiv, decide_eq_true_eq] at q
    tauto
  have complete (d : ℕ) (h : OneClassPerGenus d) : certificate d = true := by
    apply List.all_eq_true.mpr
    intro x _
    apply List.all_eq_true.mpr
    intro y _
    apply decide_eq_true
    by_contra! contra
    obtain ⟨hb0, hba, hac, hd, hr⟩ := contra
    exact (h _ _ _ hr hd).elim hb0 (fun h => h.elim hba hac)
  change (∀ d ∈ L, _) ∧ (∀ d ≤ 3315, _ → _ → d ∈ L) ∧ (∀ m ∈ L, ∀ p ∈ _, _ → _ ∈ L)
  constructor
  · intro d hd
    apply sound
    have check : entries.all certificate = true := by decide +kernel
    exact List.all_eq_true.mp check _ (by simpa [L, entries] using hd)
  constructor
  · intro d hd hm h
    have check : (List.range 829).all (fun i =>
      !(certificate (4*i+3)) || decide (4*i+3 ∈ L)) = true := by decide +kernel
    have hi : d/4 ∈ List.range 829 := by simp only [List.mem_range]; omega
    have q := List.all_eq_true.mp check _ hi
    have he : 4*(d/4)+3 = d := by omega
    simpa [he, complete d h] using q
  · intro m hm p hp h
    have check : entries.all (fun m => ([3,5,7] : List ℕ).all fun p =>
      !(certificate (p^2*m)) || decide (p^2*m ∈ L)) = true := by decide +kernel
    have q := List.all_eq_true.mp (List.all_eq_true.mp check _ (by simpa [L, entries] using hm)) _ hp
    simpa [complete _ h] using q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330165.main := by
  intro splitPrime descend
  let L : Finset ℕ := {3, 7, 11, 15, 19, 27, 35, 43, 51, 67, 75, 91, 99, 115, 123, 147, 163, 187, 195, 235, 267, 315, 403, 427, 435, 483, 555, 595, 627, 715, 795, 1155, 1435, 1995, 3003, 3315}
  obtain ⟨listed, small, lifts⟩ := finiteFacts
  have necessary (d : ℕ) (hd : d % 4 = 3) (h : OneClassPerGenus d) : d ∈ L := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases hs : d ≤ 3315
      · exact small d hs hd h
      by_cases hsq : Squarefree d
      · have hm : d % 8 = 3 := by
          by_contra hmod
          have he : d = 8*((d+1)/8)-1 := by omega
          apply even_lead_excludes ((d+1)/8) (by omega)
          conv => arg 1; rw [← he]
          exact h
        obtain ⟨p,b,hp,hb,hlt,hsize,hdiv⟩ := splitPrime d hsq (by omega) hm
        exact (smallPrimeExcludes _ _ _ hp hb hlt hsize hdiv h).elim
      · obtain ⟨p,m,hp,hp7,he,hm⟩ := descend d hd hsq h
        have hp2 := hp.two_le
        have cases : p = 3 ∨ p = 5 ∨ p = 7 := by
          have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
          have h6 : p ≠ 6 := fun e => (by decide : ¬ Nat.Prime 6) (e ▸ hp)
          have h2 : p ≠ 2 := by rintro rfl; subst d; omega
          omega
        rcases cases with rfl | rfl | rfl <;> subst d <;>
          first
          | exact lifts m (ih m (by omega) (by omega) hm) 3 (by decide) h
          | exact lifts m (ih m (by omega) (by omega) hm) 5 (by decide) h
          | exact lifts m (ih m (by omega) (by omega) hm) 7 (by decide) h
  intro d hd
  exact ⟨necessary d hd, listed d⟩

end OMA.R_oeis_a330165_R1
