import OMAStatements.S_oeis_a351899

/-!
OEIS A351899, statement #82012, first proof #83659, shortening #122385.
It suffices to test the residues of q times a power of p, and neither generator
has to be prime. At the first crossing of k, the quotient lies between 1 and
p-1. Neither generator can therefore divide the remainder, so it must be 1.
-/

namespace PrimeResidues

theorem containment {k p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (hq : q < k)
    (hpk : p.Coprime k) (hqk : q.Coprime k)
    (test : ∀ i, let r := (p ^ i * q) % k
                 r = 1 ∨ p ∣ r ∨ q ∣ r) :
    ∀ j : ℕ, ∃ i : ℕ, q ^ j ≡ p ^ i [MOD k] := by
  have hk : 0 < k := by omega
  have crosses : ∃ i : ℕ, k ≤ p ^ i * q :=
    ⟨k, (Nat.lt_pow_self hp).le.trans (Nat.le_mul_of_pos_right _ (by omega))⟩
  obtain ⟨i, hi⟩ : ∃ i, Nat.find crosses = i+1 := by
    cases h : Nat.find crosses with
    | zero => have := Nat.find_spec crosses; simp [h] at this; omega
    | succ i => exact ⟨i, rfl⟩
  let a := p ^ (i+1) * q
  have lower : k ≤ a := by
    change k ≤ p ^ (i+1) * q
    rw [← hi]
    exact Nat.find_spec crosses
  have prev : p ^ i * q < k := by
    have := Nat.find_min crosses (show i < Nat.find crosses by omega)
    omega
  have upper : a < p * k := by
    simpa [a, pow_succ, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using
      Nat.mul_lt_mul_of_pos_left prev (by omega : 0 < p)
  have dpos := Nat.div_pos lower hk
  have dlt := (Nat.div_lt_iff_lt_mul hk).2 upper
  have excludes {b : ℕ} (hb : p ≤ b) (cop : b.Coprime k) (factor : b ∣ a) :
      ¬ b ∣ a % k := by
    intro rem
    have hd : b ∣ k * (a / k) := (Nat.dvd_add_left rem).mp (by rwa [Nat.div_add_mod])
    have := Nat.le_of_dvd dpos (cop.dvd_of_dvd_mul_left hd)
    omega
  have h1 : a % k = 1 := (test (i+1)).resolve_right (fun h => h.elim
    (excludes le_rfl hpk (by dsimp [a]; rw [pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
    (excludes hpq hqk (dvd_mul_left _ _)))
  let b := p ^ (i+1)
  have hit : b * q ≡ 1 [MOD k] := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < k by omega)] using h1
  let e := k.totient - 1
  have he : e+1 = k.totient := by have := Nat.totient_pos.mpr hk; dsimp [e]; omega
  have unit : b ^ e * b ≡ 1 [MOD k] := by
    rw [← pow_succ, he]
    exact Nat.ModEq.pow_totient (hpk.pow_left _)
  have eq : q ≡ b ^ e [MOD k] := calc
    q ≡ b ^ e * b * q [MOD k] := by simpa using (unit.mul_right q).symm
    _ ≡ b ^ e [MOD k] := by simpa [mul_assoc] using hit.mul_left (b ^ e)
  intro j
  exact ⟨((i+1)*e)*j, by simpa [b, pow_mul] using eq.pow j⟩

end PrimeResidues

theorem OMA.solution : type_of% @OMA.S_oeis_a351899.main := by
  rintro k p q ⟨hp, _, hpq, hq, hpk, hqk, test⟩
  exact PrimeResidues.containment hp.one_lt hpq.le hq hpk hqk (fun i => by simpa using test i 1)
