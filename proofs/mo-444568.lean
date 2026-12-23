import OMAStatements.S_mo_444568

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_444568.main := by
  intro N G _ _ ι π hι hπ hexact
  obtain ⟨t, ht⟩ := hπ (Multiplicative.ofAdd (1 : ℤ))
  let s : Multiplicative ℤ →* G :=
    { toFun := fun z => t ^ (Multiplicative.toAdd z)
      map_one' := by simp
      map_mul' := fun x y => by
        change t ^ (Multiplicative.toAdd x + Multiplicative.toAdd y) = _
        rw [zpow_add] }
  have hπs : ∀ z : Multiplicative ℤ, π (s z) = z := by
    intro z
    change π (t ^ Multiplicative.toAdd z) = z
    rw [map_zpow, ht]
    change Multiplicative.ofAdd (Multiplicative.toAdd z • (1 : ℤ)) = z
    simp
  have hπi : ∀ n : N, π (ι n) = 1 := by
    intro n
    have hmem : ι n ∈ MonoidHom.ker π := by
      rw [hexact]
      exact ⟨n, rfl⟩
    exact hmem
  have hconj : ∀ (z : Multiplicative ℤ) (n : N), ∃ m : N, ι m = s z * ι n * (s z)⁻¹ := by
    intro z n
    have hmem : s z * ι n * (s z)⁻¹ ∈ MonoidHom.ker π := by
      change π (s z * ι n * (s z)⁻¹) = 1
      rw [map_mul, map_mul, map_inv, hπs, hπi]
      group
    rw [hexact] at hmem
    exact hmem
  let act : Multiplicative ℤ → N → N := fun z n => Classical.choose (hconj z n)
  have hact : ∀ z n, ι (act z n) = s z * ι n * (s z)⁻¹ := fun z n =>
    Classical.choose_spec (hconj z n)
  let φ_aut : Multiplicative ℤ → MulAut N := fun z =>
    { toFun := act z
      invFun := act z⁻¹
      left_inv := fun n => hι <| by
        rw [hact, hact, map_inv]
        group
      right_inv := fun n => hι <| by
        rw [hact, hact, map_inv]
        group
      map_mul' := fun a b => hι <| by
        rw [map_mul, hact, hact, hact, map_mul]
        group }
  let φ : Multiplicative ℤ →* MulAut N :=
    { toFun := φ_aut
      map_one' := by
        ext n
        apply hι
        change ι (act 1 n) = ι n
        rw [hact, map_one]
        group
      map_mul' := fun x y => by
        ext n
        apply hι
        change ι (act (x * y) n) = ι (act x (act y n))
        rw [hact, hact, hact, map_mul]
        group }
  let f : SemidirectProduct N (Multiplicative ℤ) φ →* G :=
    { toFun := fun p => ι p.left * s p.right
      map_one' := by simp
      map_mul' := fun p q => by
        change ι (p.left * act p.right q.left) * s (p.right * q.right) =
          ι p.left * s p.right * (ι q.left * s q.right)
        rw [map_mul, hact, map_mul]
        group }
  have hbij : Function.Bijective f := by
    constructor
    · intro p q hpq
      have hpr : p.right = q.right := by
        have h1 := congr_arg π hpq
        change π (ι p.left * s p.right) = π (ι q.left * s q.right) at h1
        rw [map_mul, map_mul, hπi, hπi, hπs, hπs, one_mul, one_mul] at h1
        exact h1
      have hpl : p.left = q.left := by
        apply hι
        have h1 : ι p.left * s p.right = ι q.left * s q.right := hpq
        rw [hpr] at h1
        exact mul_right_cancel h1
      cases p; cases q
      simp_all
    · intro g
      let z := π g
      have hmem : g * (s z)⁻¹ ∈ MonoidHom.ker π := by
        change π (g * (s z)⁻¹) = 1
        rw [map_mul, map_inv, hπs]
        exact mul_inv_cancel (π g)
      rw [hexact] at hmem
      obtain ⟨n, hn⟩ := hmem
      refine ⟨⟨n, z⟩, ?_⟩
      change ι n * s z = g
      rw [hn]
      group
  exact ⟨φ, ⟨(MulEquiv.ofBijective f hbij).symm⟩⟩
