import OMAStatements.S_mo_423839

namespace OMA.S_mo_423839

private lemma w_disproof :
    ¬ ∀ K L M : ℤ, Int.gcd (Int.gcd K L : ℤ) M = 1 → M.natAbs ≤ L.natAbs → L.natAbs ≤ K.natAbs →
      ∀ n : ℤ × ℤ × ℤ, K * n.1 + L * n.2.1 + M * n.2.2 = 0 →
        ∃ a b : ℤ, n = (a * -L + b * 0, a * K + b * -M, a * 0 + b * L) := by
  intro h
  obtain ⟨a, b, hab⟩ := h 3 2 1 (by decide) (by decide) (by decide) (1, -1, -1) (by decide)
  have h1 : (1 : ℤ) = a * -2 + b * 0 := congrArg Prod.fst hab
  omega

end OMA.S_mo_423839

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423839.main) := OMA.S_mo_423839.w_disproof
