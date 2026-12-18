import OMAStatements.S_oeis_a156695

-- Keep the published counterexample and use only the 70 needed prime factors
-- of the previous covering modulus; the kernel checks coverage directly.
private def witness : ℕ := 275984581255575
private def cover : ℕ :=
  576533892700201956005144590236264389192837686054676164461984744013738307756135829204255660323417475424554325315562466317543349128294037157970918559036468679780718428525714581782171899201004666016233175858531525397155

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem covered : ∀ a b : Fin 48, 0 < a.val → 0 < b.val →
    let v := witness - 2 ^ b.val - 2 ^ a.val
    v < 2 ∨ (1 < v.gcd cover ∧ v.gcd cover < v) := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a156695.main) := by
  intro h
  apply (by decide : ¬ 255 ∣ witness)
  apply h witness (by decide) (by decide)
  rintro ⟨p, a, b, hp, ha, hb, e⟩
  have bound (k : ℕ) (hk : 2 ^ k ≤ witness) : k < 48 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hk.trans_lt (by decide))
  have za := Nat.zero_le (2 ^ a)
  have zb := Nat.zero_le (2 ^ b)
  have hc := covered ⟨a, bound a (by omega)⟩ ⟨b, bound b (by omega)⟩ ha hb
  change witness - 2 ^ b - 2 ^ a < 2 ∨ _ at hc
  simp only [e, Nat.add_sub_cancel] at hc
  exact hc.elim hp.two_le.not_gt fun ⟨lo, hi⟩ => Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_left p cover) lo hi hp
