import OMAReductions.R_oeis_a136958_R1_H1_R1

/- The last two digits fix the bottom two positions in both k and k². The next
two digits of either number depend only on k modulo 10000. Filtering the
100 possible pairs of higher digits forces both of them to vanish. -/

namespace DecimalSuffix

open OMA.S_oeis_a136958

private def allowed (d : ℕ) : Prop := d = 0 ∨ d = 4 ∨ d = 7 ∨ d = 8
private instance (d : ℕ) : Decidable (allowed d) := by unfold allowed; infer_instance

private theorem units {n : ℕ} (hn : UsesDigits0478 n) : allowed (n%10) := by
  by_cases hz : n = 0
  · simp [hz,allowed]
  · apply hn
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz]
    exact List.mem_cons_self

private theorem truncate {n : ℕ} (hn : UsesDigits0478 n) : UsesDigits0478 (n/10) := by
  by_cases hz : n = 0
  · subst n
    exact hn
  · intro d hd
    apply hn
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz]
    exact List.mem_cons_of_mem _ hd

private theorem higher_digits {n : ℕ} (hn : UsesDigits0478 n) :
    allowed (n%10000/100%10) ∧ allowed (n%10000/1000%10) := by
  have h := truncate (truncate hn)
  have h2 := units h
  have h3 := units (truncate h)
  rwa [show n%10000/100%10 = n/10/10%10 by omega,
    show n%10000/1000%10 = n/10/10/10%10 by omega, and_iff_right h2]

private theorem candidates : ∀ t : Fin 100,
    let r := 100*t.val+88
    let s := r^2%10000
    allowed (r/100%10) → allowed (r/1000%10) →
    allowed (s/100%10) → allowed (s/1000%10) → r = 88 := by decide +kernel

theorem result {n : ℕ} (hn : IsTerm n) (h88 : n%100=88) : n%10000=88 := by
  let t : Fin 100 := ⟨n%10000/100,by omega⟩
  have hr : 100*t.val+88 = n%10000 := by dsimp [t]; omega
  have hs : (n%10000)^2%10000 = n^2%10000 := (Nat.pow_mod n 2 10000).symm
  obtain ⟨h1,h2⟩ := higher_digits hn.1
  obtain ⟨h3,h4⟩ := higher_digits hn.2
  have hc := candidates t
  dsimp only at hc
  rw [hr,hs] at hc
  exact hc h1 h2 h3 h4

end DecimalSuffix

theorem OMA.solution : OMA.R_oeis_a136958_R1_H1_R1.H1 := by
  intro n hn h88
  exact DecimalSuffix.result hn h88
