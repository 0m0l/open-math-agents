import OMAStatements.S_mo_456203
import Mathlib

/-!
Since -1 is not a square mod p, p % 4 = 3, so (p + 2) % 4 = 1 and -1 is a square mod p + 2.
As p + 2 = 4 is not prime, p is odd, so 2 is invertible mod p, and 1 + t^2 never vanishes.
The rational parametrisation none ↦ (-1, 0), t ↦ ((1 - t^2)/(1 + t^2), 2t/(1 + t^2)) is a
bijection from Option (ZMod p) onto the circle (inverse (a, b) ↦ b/(1 + a)), so the circle has
p + 1 points.
-/

theorem OMA.solution : type_of% @OMA.S_mo_456203.main := by
  intro p hp hp2 hns
  have hF : Fact p.Prime := ⟨hp⟩
  have hF2 : Fact (p + 2).Prime := ⟨hp2⟩
  have h3 : p % 4 = 3 := not_not.1 ((ZMod.exists_sq_eq_neg_one_iff (p := p)).not.1 hns)
  refine ⟨(ZMod.exists_sq_eq_neg_one_iff (p := p + 2)).2 (by omega), ?_⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have hle := Nat.le_of_dvd (by norm_num) h'
    have hp2' : p = 2 := le_antisymm hle hp.two_le
    subst hp2'
    norm_num at hp2
  have hne : ∀ t : ZMod p, 1 + t ^ 2 ≠ 0 := by
    intro t h
    apply hns
    exact ⟨t, by linear_combination (-1 : ZMod p) * h⟩
  have hcirc : ∀ t : ZMod p, ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 = 1 := by
    intro t
    linear_combination ((1 + t ^ 2) * (1 + t ^ 2)⁻¹ + 1) * mul_inv_cancel₀ (hne t)
  have hfst : ∀ t : ZMod p, 1 + (1 - t ^ 2) / (1 + t ^ 2) = 2 * (1 + t ^ 2)⁻¹ := by
    intro t
    linear_combination (-1 : ZMod p) * mul_inv_cancel₀ (hne t)
  have hfst' : ∀ t : ZMod p, 1 + (1 - t ^ 2) / (1 + t ^ 2) ≠ 0 := by
    intro t
    rw [hfst]
    exact mul_ne_zero h2 (inv_ne_zero (hne t))
  have hinv : ∀ t : ZMod p, (2 * t / (1 + t ^ 2)) / (1 + (1 - t ^ 2) / (1 + t ^ 2)) = t := by
    intro t
    rw [div_eq_iff (hfst' t)]
    linear_combination t * mul_inv_cancel₀ (hne t)
  let φ : Option (ZMod p) → {ab : ZMod p × ZMod p // ab.1 ^ 2 + ab.2 ^ 2 = 1} := fun o =>
    o.elim ⟨(-1, 0), by norm_num⟩ (fun t => ⟨((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)), hcirc t⟩)
  have hbij : Function.Bijective φ := by
    constructor
    · intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some t =>
          exfalso
          have h1 := congrArg (fun z => 1 + z.1.1) hxy
          change 1 + (-1 : ZMod p) = 1 + (1 - t ^ 2) / (1 + t ^ 2) at h1
          exact hfst' t (by rw [← h1]; ring)
      | some s =>
        cases y with
        | none =>
          exfalso
          have h1 := congrArg (fun z => 1 + z.1.1) hxy
          change 1 + (1 - s ^ 2) / (1 + s ^ 2) = 1 + (-1 : ZMod p) at h1
          exact hfst' s (by rw [h1]; ring)
        | some t =>
          have h1 := congrArg (fun z => z.1.2 / (1 + z.1.1)) hxy
          change (2 * s / (1 + s ^ 2)) / (1 + (1 - s ^ 2) / (1 + s ^ 2))
            = (2 * t / (1 + t ^ 2)) / (1 + (1 - t ^ 2) / (1 + t ^ 2)) at h1
          rw [hinv, hinv] at h1
          rw [h1]
    · rintro ⟨⟨a, b⟩, hab⟩
      by_cases ha : a = -1
      · have hb2 : b ^ 2 = 0 := by
          change a ^ 2 + b ^ 2 = 1 at hab
          rw [ha] at hab
          linear_combination hab
        have hb : b = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hb2
        subst ha
        subst hb
        exact ⟨none, rfl⟩
      · have hab' : a ^ 2 + b ^ 2 = 1 := hab
        have hw : 1 + a ≠ 0 := by
          intro h
          apply ha
          linear_combination h
        refine ⟨some (b / (1 + a)), ?_⟩
        apply Subtype.ext
        have ht : b / (1 + a) * (1 + a) = b := div_mul_cancel₀ b hw
        set t := b / (1 + a)
        change ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)) = (a, b)
        have E1 : (1 + a) ^ 2 * (a * (1 + t ^ 2) - (1 - t ^ 2)) = 0 := by
          linear_combination (1 + a) * (t * (1 + a) + b) * ht + (1 + a) * hab'
        have E2 : (1 + a) * (2 * t - b * (1 + t ^ 2)) = 0 := by
          linear_combination (-t * (t * (1 + a) + b) + (1 + a) * (1 + t ^ 2)) * ht - t * hab'
        have F1 := (mul_eq_zero.1 E1).resolve_left (pow_ne_zero 2 hw)
        have F2 := (mul_eq_zero.1 E2).resolve_left hw
        refine Prod.ext ?_ ?_
        · change (1 - t ^ 2) / (1 + t ^ 2) = a
          rw [div_eq_iff (hne t)]
          linear_combination -F1
        · change 2 * t / (1 + t ^ 2) = b
          rw [div_eq_iff (hne t)]
          linear_combination F2
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Finite.card_option, Nat.card_eq_fintype_card,
    ZMod.card]
