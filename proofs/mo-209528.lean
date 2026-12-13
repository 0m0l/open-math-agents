import OMAStatements.S_mo_209528
import Mathlib.Logic.Equiv.Defs

/-!
# Proof of MathOverflow 209528

1. Concrete rank-6 noncommutative witness: the symmetric group `S_3`, its group fusion
   ring `Z[S_3]`, and the pointed fusion category `Vec_{S_3}`.
2. Concrete non-pointed rank-2 witness: the Fibonacci fusion ring.
3. Ranks `r ≤ 4`: direct elementary proof via Frobenius reciprocity and associativity.
4. Rank `r = 5`: elementary rational linear algebra on `Q^5` using the Casimir element
   `Omega = ∑ b_i b_i^*`, proving `dim Z(A) = 2`, rational integrality of its two
   eigenvalues `λ₁, λ₂`, the Diophantine equation `(λ₁ - 1)(λ₂ - 4) = 4`, and ruling out
   the only two non-equal solutions `(2, 8)` and `(3, 6)`.
-/

namespace MO209528Proof

open OMA.S_mo_209528

/-! ### Part 1: Concrete Witnesses (`S_3` and Fibonacci) -/

/-- Multiplication table of `S_3` on `Fin 6`:
`0 = e, 1 = r, 2 = r^2, 3 = s, 4 = sr, 5 = sr^2` with `r^3 = e, s^2 = e, rs = sr^2`. -/
def s3Mul (a b : Fin 6) : Fin 6 :=
  match a.val, b.val with
  | 0, _ => b
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 0 | 1, 3 => 5 | 1, 4 => 3 | 1, 5 => 4
  | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 4 | 2, 4 => 5 | 2, 5 => 3
  | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 5 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2
  | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 3 | 4, 3 => 2 | 4, 4 => 0 | 4, 5 => 1
  | 5, 0 => 5 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 0
  | _, _ => 0

def s3Inv (a : Fin 6) : Fin 6 :=
  match a.val with
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 5
  | _ => 0

def s3Group : FinGroup 6 where
  one := 0
  mul := s3Mul
  inv := s3Inv
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

theorem s3_ring_noncomm : ¬ IsCommutative (groupFusionRing s3Group) := by
  intro h
  have h1 := h 1 3 5
  revert h1
  decide

theorem s3_vec_noncomm :
    tensorObj s3Group (simpleObj (1 : Fin 6)) (simpleObj (3 : Fin 6)) ≠
    tensorObj s3Group (simpleObj (3 : Fin 6)) (simpleObj (1 : Fin 6)) := by
  intro h
  have h1 : tensorObj s3Group (simpleObj (1 : Fin 6)) (simpleObj (3 : Fin 6)) 5 =
      tensorObj s3Group (simpleObj (3 : Fin 6)) (simpleObj (1 : Fin 6)) 5 :=
    congrFun h 5
  revert h1
  decide

/-- The Fibonacci fusion ring of rank 2 (`1` and `τ` with `τ^2 = 1 + τ`). -/
def fibN (i j k : Fin 2) : Nat :=
  match i.val, j.val, k.val with
  | 0, 0, 0 => 1 | 0, 1, 1 => 1 | 1, 0, 1 => 1
  | 1, 1, 0 => 1 | 1, 1, 1 => 1
  | _, _, _ => 0

def fibRing : FusionRing 2 where
  unit := 0
  dual := id
  N := fibN
  dual_dual := by decide
  dual_unit := by decide
  unit_left := by decide
  unit_right := by decide
  assoc := by decide
  dual_unit_coeff := by decide
  anti_inv := by decide

theorem fib_nonpointed : finSum 2 (fun k => fibRing.N 1 1 k) ≥ 2 := by
  decide

/-! ### Part 2: Basic `finSum`, Frobenius Reciprocity, and Ranks `r ≤ 4` -/

theorem finSum_zero (n : Nat) (f : Fin n → Nat) (hf : ∀ i, f i = 0) :
    finSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _), hf]

theorem finSum_congr {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _), h]

theorem finSum_single {n : Nat} (f : Fin n → Nat) (p : Fin n)
    (hp : ∀ x, x ≠ p → f x = 0) : finSum n f = f p := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    simp only [finSum]
    by_cases hpn : p.val = n
    · have hp_eq : p = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hpn
      rw [finSum_zero n _ (fun x => hp ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ (by
        intro heq
        have : x.val = n := (congrArg Fin.val heq).trans hpn
        exact Nat.ne_of_lt x.isLt this))]
      rw [Nat.zero_add, hp_eq]
    · have hlt : p.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt) hpn
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 := hp ⟨n, Nat.lt_succ_self n⟩ (by
        intro heq; exact hpn (congrArg Fin.val heq).symm)
      rw [hlast, Nat.add_zero]
      exact ih (fun x => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) ⟨p.val, hlt⟩ (fun x hx => by
        apply hp; intro heq; apply hx
        exact Fin.ext (show x.val = p.val from congrArg Fin.val heq))

theorem finSum_eq_zero_iff {n : Nat} (f : Fin n → Nat) :
    finSum n f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ n ih =>
    simp only [finSum]
    constructor
    · intro h i
      have h1 : finSum n (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = 0 := by omega
      have h2 : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by omega
      by_cases hi : i.val = n
      · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
        rw [this]; exact h2
      · have hlt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hi
        exact (ih _).mp h1 ⟨i.val, hlt⟩
    · intro h
      rw [(ih _).mpr (fun j => h _), h]

theorem dual_inj {r : Nat} (R : FusionRing r) {a b : Fin r}
    (h : R.dual a = R.dual b) : a = b := by
  have := congrArg R.dual h
  rw [R.dual_dual, R.dual_dual] at this
  exact this

theorem comm_of_all_self_dual {r : Nat} (R : FusionRing r)
    (h : ∀ i, R.dual i = i) : IsCommutative R := by
  intro i j k
  have h1 := R.anti_inv j i k
  rw [h i, h j, h k] at h1
  exact h1

/-- Frobenius reciprocity: `N_{i,j}^k = N_{j, k^*}^{i^*}`. -/
theorem frob_right {r : Nat} (R : FusionRing r) (i j k : Fin r) :
    R.N i j k = R.N j (R.dual k) (R.dual i) := by
  have hass := R.assoc i j (R.dual k) R.unit
  have hL : finSum r (fun m => R.N i j m * R.N m (R.dual k) R.unit) = R.N i j k := by
    rw [finSum_single _ k (fun m hm => by
      rw [R.dual_unit_coeff, R.dual_dual]
      simp [hm])]
    rw [R.dual_unit_coeff, R.dual_dual]
    simp
  have hR : finSum r (fun m => R.N j (R.dual k) m * R.N i m R.unit) = R.N j (R.dual k) (R.dual i) := by
    rw [finSum_single _ (R.dual i) (fun m hm => by
      rw [R.dual_unit_coeff]
      have hne : i ≠ R.dual m := by
        intro heq; apply hm
        have := congrArg R.dual heq
        rw [R.dual_dual] at this; exact this.symm
      simp [hne])]
    rw [R.dual_unit_coeff, R.dual_dual]
    simp
  rw [hL, hR] at hass
  exact hass

/-- Frobenius reciprocity: `N_{i,j}^k = N_{k^*, i}^{j^*}`. -/
theorem frob_left {r : Nat} (R : FusionRing r) (i j k : Fin r) :
    R.N i j k = R.N (R.dual k) i (R.dual j) := by
  have h1 := frob_right R i j k
  have h2 := frob_right R j (R.dual k) (R.dual i)
  rw [R.dual_dual] at h2
  exact h1.trans h2

theorem comm_x_xdual_on_self {r : Nat} (R : FusionRing r) (x : Fin r) :
    R.N x (R.dual x) R.unit = R.N (R.dual x) x R.unit ∧
    R.N x (R.dual x) x = R.N (R.dual x) x x ∧
    R.N x (R.dual x) (R.dual x) = R.N (R.dual x) x (R.dual x) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [R.dual_unit_coeff, R.dual_unit_coeff, R.dual_dual]; simp
  · have h1 := frob_right R x (R.dual x) x
    have h2 := frob_left R (R.dual x) x x
    exact h1.trans h2.symm
  · have h1 := frob_left R x (R.dual x) (R.dual x)
    have h2 := frob_right R (R.dual x) x (R.dual x)
    rw [R.dual_dual] at h1 h2
    exact h1.trans h2.symm

theorem comm_rank_le_3 {r : Nat} (R : FusionRing r) (hr : r ≤ 3) : IsCommutative R := by
  by_cases hall : ∀ i, R.dual i = i
  · exact comm_of_all_self_dual R hall
  · have hex : ∃ x : Fin r, R.dual x ≠ x := by
      cases r with
      | zero => exact False.elim (hall (fun i => Fin.elim0 i))
      | succ r' =>
        by_cases h0 : R.dual ⟨0, Nat.zero_lt_succ _⟩ ≠ ⟨0, Nat.zero_lt_succ _⟩
        · exact ⟨⟨0, Nat.zero_lt_succ _⟩, h0⟩
        · cases r' with
          | zero =>
            exfalso; apply hall; intro i
            have hi : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by omega)
            rw [hi]; exact Decidable.of_not_not h0
          | succ r'' =>
            by_cases h1 : R.dual ⟨1, by omega⟩ ≠ ⟨1, by omega⟩
            · exact ⟨⟨1, by omega⟩, h1⟩
            · cases r'' with
              | zero =>
                exfalso; apply hall; intro i
                have hi : i.val = 0 ∨ i.val = 1 := by omega
                rcases hi with h | h
                · have : i = ⟨0, by omega⟩ := Fin.ext h
                  rw [this]; exact Decidable.of_not_not h0
                · have : i = ⟨1, by omega⟩ := Fin.ext h
                  rw [this]; exact Decidable.of_not_not h1
              | succ r''' =>
                by_cases h2 : R.dual ⟨2, by omega⟩ ≠ ⟨2, by omega⟩
                · exact ⟨⟨2, by omega⟩, h2⟩
                · exfalso; apply hall; intro i
                  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
                  rcases hi with h | h | h
                  · have : i = ⟨0, by omega⟩ := Fin.ext h
                    rw [this]; exact Decidable.of_not_not h0
                  · have : i = ⟨1, by omega⟩ := Fin.ext h
                    rw [this]; exact Decidable.of_not_not h1
                  · have : i = ⟨2, by omega⟩ := Fin.ext h
                    rw [this]; exact Decidable.of_not_not h2
    rcases hex with ⟨x, hx⟩
    have hx_ne_u : x ≠ R.unit := fun h => hx (by rw [h, R.dual_unit])
    have hdx_ne_u : R.dual x ≠ R.unit := fun h => hx_ne_u (dual_inj R (by rw [h, R.dual_unit]))
    have hcov : ∀ z : Fin r, z = R.unit ∨ z = x ∨ z = R.dual x := by
      intro z
      by_cases h1 : z = R.unit
      · exact Or.inl h1
      · by_cases h2 : z = x
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : z = R.dual x
          · exact Or.inr (Or.inr h3)
          · exfalso
            have hv1 : z.val ≠ R.unit.val := fun h => h1 (Fin.ext h)
            have hv2 : z.val ≠ x.val := fun h => h2 (Fin.ext h)
            have hv3 : z.val ≠ (R.dual x).val := fun h => h3 (Fin.ext h)
            have hv4 : x.val ≠ R.unit.val := fun h => hx_ne_u (Fin.ext h)
            have hv5 : (R.dual x).val ≠ R.unit.val := fun h => hdx_ne_u (Fin.ext h)
            have hv6 : (R.dual x).val ≠ x.val := fun h => hx (Fin.ext h)
            omega
    intro i j k
    have hxx := comm_x_xdual_on_self R x
    rcases hcov i with rfl | rfl | rfl <;> rcases hcov j with rfl | rfl | rfl
    · rfl
    · rw [R.unit_left, R.unit_right]
    · rw [R.unit_left, R.unit_right]
    · rw [R.unit_left, R.unit_right]
    · rfl
    · rcases hcov k with rfl | rfl | rfl
      · exact hxx.1
      · exact hxx.2.1
      · exact hxx.2.2
    · rw [R.unit_left, R.unit_right]
    · rcases hcov k with rfl | rfl | rfl
      · exact hxx.1.symm
      · exact hxx.2.1.symm
      · exact hxx.2.2.symm
    · rfl

theorem comm_rank_4 (R : FusionRing 4) : IsCommutative R := by
  by_cases hall : ∀ i, R.dual i = i
  · exact comm_of_all_self_dual R hall
  · have hex : ∃ x : Fin 4, R.dual x ≠ x := by
      by_cases h0 : R.dual 0 ≠ 0
      · exact ⟨0, h0⟩
      · by_cases h1 : R.dual 1 ≠ 1
        · exact ⟨1, h1⟩
        · by_cases h2 : R.dual 2 ≠ 2
          · exact ⟨2, h2⟩
          · by_cases h3 : R.dual 3 ≠ 3
            · exact ⟨3, h3⟩
            · exfalso; apply hall; intro i
              match i with
              | ⟨0, _⟩ => exact Decidable.of_not_not h0
              | ⟨1, _⟩ => exact Decidable.of_not_not h1
              | ⟨2, _⟩ => exact Decidable.of_not_not h2
              | ⟨3, _⟩ => exact Decidable.of_not_not h3
    rcases hex with ⟨x, hx⟩
    have hx_ne_u : x ≠ R.unit := fun h => hx (by rw [h, R.dual_unit])
    have hdx_ne_u : R.dual x ≠ R.unit := fun h => hx_ne_u (dual_inj R (by rw [h, R.dual_unit]))
    -- Find the unique 4th element y ∉ {unit, x, dual x}
    have hy_ex : ∃ y : Fin 4, y ≠ R.unit ∧ y ≠ x ∧ y ≠ R.dual x := by
      by_cases h0 : (0 : Fin 4) ≠ R.unit ∧ (0 : Fin 4) ≠ x ∧ (0 : Fin 4) ≠ R.dual x
      · exact ⟨0, h0⟩
      · by_cases h1 : (1 : Fin 4) ≠ R.unit ∧ (1 : Fin 4) ≠ x ∧ (1 : Fin 4) ≠ R.dual x
        · exact ⟨1, h1⟩
        · by_cases h2 : (2 : Fin 4) ≠ R.unit ∧ (2 : Fin 4) ≠ x ∧ (2 : Fin 4) ≠ R.dual x
          · exact ⟨2, h2⟩
          · by_cases h3 : (3 : Fin 4) ≠ R.unit ∧ (3 : Fin 4) ≠ x ∧ (3 : Fin 4) ≠ R.dual x
            · exact ⟨3, h3⟩
            · exfalso
              have hv4 : x.val ≠ R.unit.val := fun h => hx_ne_u (Fin.ext h)
              have hv5 : (R.dual x).val ≠ R.unit.val := fun h => hdx_ne_u (Fin.ext h)
              have hv6 : (R.dual x).val ≠ x.val := fun h => hx (Fin.ext h)
              have f0 : R.unit.val = 0 ∨ x.val = 0 ∨ (R.dual x).val = 0 := by
                by_contra hc; apply h0
                refine ⟨fun h => hc (Or.inl (congrArg Fin.val h).symm),
                        fun h => hc (Or.inr (Or.inl (congrArg Fin.val h).symm)),
                        fun h => hc (Or.inr (Or.inr (congrArg Fin.val h).symm))⟩
              have f1 : R.unit.val = 1 ∨ x.val = 1 ∨ (R.dual x).val = 1 := by
                by_contra hc; apply h1
                refine ⟨fun h => hc (Or.inl (congrArg Fin.val h).symm),
                        fun h => hc (Or.inr (Or.inl (congrArg Fin.val h).symm)),
                        fun h => hc (Or.inr (Or.inr (congrArg Fin.val h).symm))⟩
              have f2 : R.unit.val = 2 ∨ x.val = 2 ∨ (R.dual x).val = 2 := by
                by_contra hc; apply h2
                refine ⟨fun h => hc (Or.inl (congrArg Fin.val h).symm),
                        fun h => hc (Or.inr (Or.inl (congrArg Fin.val h).symm)),
                        fun h => hc (Or.inr (Or.inr (congrArg Fin.val h).symm))⟩
              have f3 : R.unit.val = 3 ∨ x.val = 3 ∨ (R.dual x).val = 3 := by
                by_contra hc; apply h3
                refine ⟨fun h => hc (Or.inl (congrArg Fin.val h).symm),
                        fun h => hc (Or.inr (Or.inl (congrArg Fin.val h).symm)),
                        fun h => hc (Or.inr (Or.inr (congrArg Fin.val h).symm))⟩
              omega
    rcases hy_ex with ⟨y, hy_u, hy_x, hy_dx⟩
    have hcov : ∀ z : Fin 4, z = R.unit ∨ z = x ∨ z = R.dual x ∨ z = y := by
      intro z
      by_cases h1 : z = R.unit
      · exact Or.inl h1
      · by_cases h2 : z = x
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : z = R.dual x
          · exact Or.inr (Or.inr (Or.inl h3))
          · by_cases h4 : z = y
            · exact Or.inr (Or.inr (Or.inr h4))
            · exfalso
              have : z.val ≠ R.unit.val := fun h => h1 (Fin.ext h)
              have : z.val ≠ x.val := fun h => h2 (Fin.ext h)
              have : z.val ≠ (R.dual x).val := fun h => h3 (Fin.ext h)
              have : z.val ≠ y.val := fun h => h4 (Fin.ext h)
              have : x.val ≠ R.unit.val := fun h => hx_ne_u (Fin.ext h)
              have : (R.dual x).val ≠ R.unit.val := fun h => hdx_ne_u (Fin.ext h)
              have : (R.dual x).val ≠ x.val := fun h => hx (Fin.ext h)
              have : y.val ≠ R.unit.val := fun h => hy_u (Fin.ext h)
              have : y.val ≠ x.val := fun h => hy_x (Fin.ext h)
              have : y.val ≠ (R.dual x).val := fun h => hy_dx (Fin.ext h)
              omega
    have hdy : R.dual y = y := by
      rcases hcov (R.dual y) with h | h | h | h
      · exact False.elim (hy_u (dual_inj R (h.trans R.dual_unit.symm)))
      · exact False.elim (hy_dx (dual_inj R (by rw [h, R.dual_dual])))
      · exact False.elim (hy_x (dual_inj R h))
      · exact h
    -- Prove a = N x y x = N (dual x) x y equals b = N y x x = N x (dual x) y
    have ha_eq : R.N x y x = R.N (R.dual x) x y := by
      have hf := frob_right R (R.dual x) x y
      rw [hdy, R.dual_dual] at hf
      exact hf.symm
    have hb_eq : R.N y x x = R.N x (R.dual x) y := by
      have hf := frob_left R x (R.dual x) y
      rw [hdy, R.dual_dual] at hf
      exact hf.symm
    -- Expand finSum 4 f as f unit + f x + f (dual x) + f y
    have hsum4 : ∀ f : Fin 4 → Nat,
        finSum 4 f = f R.unit + f x + f (R.dual x) + f y := by
      intro f
      have hperm : ∀ (a b c d : Fin 4),
          a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          f 0 + f 1 + f 2 + f 3 = f a + f b + f c + f d := by
        intro a b c d hab hac had hbc hbd hcd
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
          match a with | ⟨0,_⟩ => simp | ⟨1,_⟩ => simp | ⟨2,_⟩ => simp | ⟨3,_⟩ => simp
        have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by
          match b with | ⟨0,_⟩ => simp | ⟨1,_⟩ => simp | ⟨2,_⟩ => simp | ⟨3,_⟩ => simp
        have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
          match c with | ⟨0,_⟩ => simp | ⟨1,_⟩ => simp | ⟨2,_⟩ => simp | ⟨3,_⟩ => simp
        have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
          match d with | ⟨0,_⟩ => simp | ⟨1,_⟩ => simp | ⟨2,_⟩ => simp | ⟨3,_⟩ => simp
        rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl | rfl <;>
        rcases hd with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl had
              | exact absurd rfl hbc | exact absurd rfl hbd | exact absurd rfl hcd
              | omega
      have h0 : finSum 4 f = f 0 + f 1 + f 2 + f 3 := by
        simp only [finSum, Nat.zero_add]; rfl
      rw [h0]
      exact hperm R.unit x (R.dual x) y
        hx_ne_u.symm hdx_ne_u.symm hy_u.symm hx.symm hy_x.symm hy_dx.symm
    -- Associativity (x * dual x) * x = x * (dual x * x) at coeff x gives b*b = a*a
    have hba : R.N y x x = R.N x y x := by
      have hass := R.assoc x (R.dual x) x x
      rw [hsum4, hsum4] at hass
      have hxx := comm_x_xdual_on_self R x
      rw [R.unit_left, R.unit_right] at hass
      rw [hxx.1, hxx.2.1, hxx.2.2, ← ha_eq, ← hb_eq] at hass
      have hsq : R.N y x x * R.N y x x = R.N x y x * R.N x y x := by omega
      -- Since in Nat, b * b = a * a → b = a
      by_cases hlt : R.N y x x < R.N x y x
      · have : R.N y x x * R.N y x x < R.N x y x * R.N x y x :=
          Nat.mul_lt_mul_of_lt_of_lt hlt hlt
        omega
      · by_cases hgt : R.N x y x < R.N y x x
        · have : R.N x y x * R.N x y x < R.N y x x * R.N y x x :=
            Nat.mul_lt_mul_of_lt_of_lt hgt hgt
          omega
        · omega
    -- Now every pair (i, j) commutes!
    have hxy_comm : ∀ k, R.N x y k = R.N y x k := by
      intro k
      rcases hcov k with rfl | rfl | rfl | rfl
      · rw [R.dual_unit_coeff, R.dual_unit_coeff, hdy]
        simp [hy_x.symm, hy_dx]
      · exact hba.symm
      · have h1 := frob_right R x y (R.dual x)
        rw [R.dual_dual] at h1
        exact h1
      · have h1 := frob_right R x k k
        rw [hdy] at h1
        have h2 := frob_left R k x k
        rw [hdy] at h2
        exact h1.trans h2.symm
    have hdxy_comm : ∀ k, R.N (R.dual x) y k = R.N y (R.dual x) k := by
      intro k
      have h1 := R.anti_inv (R.dual x) y k
      have h2 := R.anti_inv y (R.dual x) k
      rw [hdy, R.dual_dual] at h1 h2
      rw [← h1, ← h2]
      exact (hxy_comm (R.dual k)).symm
    have hxx_comm : ∀ k, R.N x (R.dual x) k = R.N (R.dual x) x k := by
      intro k
      have hxx := comm_x_xdual_on_self R x
      rcases hcov k with rfl | rfl | rfl | rfl
      · exact hxx.1
      · exact hxx.2.1
      · exact hxx.2.2
      · rw [← hb_eq, ← ha_eq]; exact hba
    intro i j k
    rcases hcov i with rfl | rfl | rfl | rfl <;> rcases hcov j with rfl | rfl | rfl | rfl
    · rfl
    · rw [R.unit_left, R.unit_right]
    · rw [R.unit_left, R.unit_right]
    · rw [R.unit_left, R.unit_right]
    · rw [R.unit_left, R.unit_right]
    · rfl
    · exact hxx_comm k
    · exact hxy_comm k
    · rw [R.unit_left, R.unit_right]
    · exact (hxx_comm k).symm
    · rfl
    · exact hdxy_comm k
    · rw [R.unit_left, R.unit_right]
    · exact (hxy_comm k).symm
    · exact (hdxy_comm k).symm
    · rfl


end MO209528Proof

/-! ### Part 3: Rational Algebra `V5 := Fin 5 → Rat` and the Casimir Element `Omega` -/

namespace MO209528Proof

open OMA.S_mo_209528

def sumFin : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem q_add_zero (a : Rat) : a + 0 = a := by
  have := Rat.add_comm a 0
  rw [this]; exact Rat.zero_add a

theorem q_mul_zero (a : Rat) : a * 0 = 0 := by
  have := Rat.mul_comm a 0
  rw [this]; exact Rat.zero_mul a

theorem q_mul_one (a : Rat) : a * 1 = a := by
  have := Rat.mul_comm a 1
  rw [this]; exact Rat.one_mul a

theorem q_sub_self (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

theorem q_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, q_add_zero]

theorem q_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-b) b, Rat.add_neg_cancel, q_add_zero]

theorem q_neg_add_cancel (a : Rat) : -a + a = 0 := by
  rw [Rat.add_comm, Rat.add_neg_cancel]

theorem q_sub_eq_zero {a b : Rat} (h : a - b = 0) : a = b := by
  have h1 : a - b + b = 0 + b := congrArg (fun x => x + b) h
  rw [q_sub_add_cancel, Rat.zero_add] at h1
  exact h1

theorem q_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

theorem q_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

theorem q_div_mul_cancel (a b : Rat) (hb : b ≠ 0) : a / b * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm b⁻¹ b, Rat.mul_inv_cancel b hb, q_mul_one]

theorem q_mul_div_cancel (a b : Rat) (hb : b ≠ 0) : b * (a / b) = a := by
  rw [Rat.mul_comm, q_div_mul_cancel a b hb]

theorem q_mul_eq_zero {a b : Rat} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 := congrArg (fun x => a⁻¹ * x) h
    rw [← Rat.mul_assoc, Rat.mul_comm a⁻¹ a, Rat.mul_inv_cancel a ha, Rat.one_mul, q_mul_zero] at h1
    exact h1

theorem q_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have hneg : 0 ≤ -a := by
      have hlt : a ≤ 0 := (@Rat.le_total a 0).resolve_right h
      have := (Rat.le_iff_sub_nonneg a 0).mp hlt
      rw [Rat.sub_eq_add_neg, Rat.zero_add] at this
      exact this
    have hmul : 0 ≤ (-a) * (-a) := Rat.mul_nonneg hneg hneg
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hmul
    exact hmul

theorem q_add_eq_zero_of_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have hb_le : b ≤ 0 := by
    have h1 : 0 - b = a := by
      rw [Rat.sub_eq_add_neg, Rat.zero_add]
      have h2 := congrArg (fun x => x + -b) hab
      rw [Rat.add_assoc, Rat.add_neg_cancel, q_add_zero, Rat.zero_add] at h2
      exact h2.symm
    exact (Rat.le_iff_sub_nonneg b 0).mpr (by rw [h1]; exact ha)
  have hb0 : b = 0 := Rat.le_antisymm hb_le hb
  rw [hb0, q_add_zero] at hab
  exact ⟨hab, hb0⟩

theorem sumFin_zero (n : Nat) (f : Fin n → Rat) (hf : ∀ i, f i = 0) : sumFin n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _), hf, Rat.zero_add]

theorem sumFin_congr {n : Nat} (f g : Fin n → Rat) (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _), h]

theorem sumFin_add {n : Nat} (f g : Fin n → Rat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin, Rat.zero_add]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    rw [Rat.add_assoc, ← Rat.add_assoc (sumFin n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        Rat.add_comm (sumFin n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        Rat.add_assoc, ← Rat.add_assoc]

theorem sumFin_sub {n : Nat} (f g : Fin n → Rat) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => simp [sumFin, q_sub_self]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]
    rw [Rat.add_assoc, ← Rat.add_assoc (-sumFin n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        Rat.add_comm (-sumFin n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        Rat.add_assoc, ← Rat.add_assoc]

theorem sumFin_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin, q_mul_zero]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), ← Rat.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Rat) (c : Rat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin, Rat.zero_mul]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), ← Rat.add_mul]

theorem sumFin_swap {n m : Nat} (f : Fin n → Fin m → Rat) :
    sumFin n (fun i => sumFin m (fun j => f i j)) =
    sumFin m (fun j => sumFin n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumFin]
    symm
    exact sumFin_zero m _ (fun _ => rfl)
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← sumFin_add]

theorem sumFin_single {n : Nat} (f : Fin n → Rat) (p : Fin n)
    (hp : ∀ x, x ≠ p → f x = 0) : sumFin n f = f p := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    simp only [sumFin]
    by_cases hpn : p.val = n
    · have hp_eq : p = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hpn
      rw [sumFin_zero n _ (fun x => hp ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ (by
        intro heq
        have : x.val = n := (congrArg Fin.val heq).trans hpn
        exact Nat.ne_of_lt x.isLt this))]
      rw [Rat.zero_add, hp_eq]
    · have hlt : p.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt) hpn
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 := hp ⟨n, Nat.lt_succ_self n⟩ (by
        intro heq; exact hpn (congrArg Fin.val heq).symm)
      rw [hlast, q_add_zero]
      exact ih (fun x => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) ⟨p.val, hlt⟩ (fun x hx => by
        apply hp; intro heq; apply hx
        exact Fin.ext (show x.val = p.val from congrArg Fin.val heq))

theorem sumFin_involution {n : Nat} (σ : Fin n → Fin n) (hσ : ∀ i, σ (σ i) = i)
    (f : Fin n → Rat) : sumFin n (fun i => f (σ i)) = sumFin n f := by
  have h1 : ∀ i, f (σ i) = sumFin n (fun j => if σ i = j then f j else 0) := by
    intro i
    rw [sumFin_single _ (σ i) (fun x hx => by simp [Ne.symm hx])]
    simp
  rw [sumFin_congr _ _ h1, sumFin_swap]
  apply sumFin_congr
  intro j
  rw [sumFin_single _ (σ j) (fun x hx => by
    have hne : σ x ≠ j := by
      intro heq; apply hx
      have := congrArg σ heq
      rw [hσ] at this; exact this
    simp [hne])]
  rw [hσ]
  simp

theorem sumFin_nonneg {n : Nat} (f : Fin n → Rat) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    simp only [sumFin]
    exact Rat.add_nonneg (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _)) (hf _)

theorem sumFin_eq_zero_of_nonneg {n : Nat} (f : Fin n → Rat) (hf : ∀ i, 0 ≤ f i)
    (hsum : sumFin n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [sumFin] at hsum
    have hprev : 0 ≤ sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
      sumFin_nonneg _ (fun i => hf _)
    have hboth := q_add_eq_zero_of_nonneg hprev (hf ⟨n, Nat.lt_succ_self n⟩) hsum
    intro i
    by_cases hi : i.val = n
    · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
      rw [this]; exact hboth.2
    · have hlt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hi
      exact ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (fun j => hf _) hboth.1 ⟨i.val, hlt⟩

theorem finSum_natCast {n : Nat} (f : Fin n → Nat) :
    ((finSum n f : Nat) : Rat) = sumFin n (fun i => (f i : Rat)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, sumFin, Rat.natCast_add]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

/-- Vector space `Q^5` carrying the rational algebra `R ⊗ Q` for `R : FusionRing 5`. -/
abbrev V5 := Fin 5 → Rat

def vZero : V5 := fun _ => 0
def vBasis (i : Fin 5) : V5 := fun k => if k = i then 1 else 0
def vAdd (u v : V5) : V5 := fun k => u k + v k
def vSub (u v : V5) : V5 := fun k => u k - v k
def vNeg (u : V5) : V5 := fun k => -u k
def vSmul (c : Rat) (u : V5) : V5 := fun k => c * u k

def vOne (R : FusionRing 5) : V5 := vBasis R.unit
def vStar (R : FusionRing 5) (u : V5) : V5 := fun k => u (R.dual k)
def vTau (R : FusionRing 5) (u : V5) : Rat := u R.unit

def vMul (R : FusionRing 5) (u v : V5) : V5 :=
  fun k => sumFin 5 (fun i => sumFin 5 (fun j => u i * v j * (R.N i j k : Rat)))

def vComm (R : FusionRing 5) (u v : V5) : V5 := vSub (vMul R u v) (vMul R v u)

def vOmega (R : FusionRing 5) : V5 :=
  fun k => sumFin 5 (fun i => (R.N i (R.dual i) k : Rat))

def vTraceL (R : FusionRing 5) (z : V5) : Rat :=
  sumFin 5 (fun i => vMul R z (vBasis i) i)

theorem vAdd_comm (u v : V5) : vAdd u v = vAdd v u := by
  funext k; exact Rat.add_comm (u k) (v k)

theorem vAdd_assoc (u v w : V5) : vAdd (vAdd u v) w = vAdd u (vAdd v w) := by
  funext k; exact Rat.add_assoc (u k) (v k) (w k)

theorem vZero_add (u : V5) : vAdd vZero u = u := by
  funext k; exact Rat.zero_add (u k)

theorem vAdd_zero (u : V5) : vAdd u vZero = u := by
  funext k; exact q_add_zero (u k)

theorem vSub_self (u : V5) : vSub u u = vZero := by
  funext k; exact q_sub_self (u k)

theorem vSub_eq_zero {u v : V5} (h : vSub u v = vZero) : u = v := by
  funext k; exact q_sub_eq_zero (congrFun h k)

theorem vMul_add (R : FusionRing 5) (u v w : V5) :
    vMul R u (vAdd v w) = vAdd (vMul R u v) (vMul R u w) := by
  funext k
  simp only [vMul, vAdd]
  rw [← sumFin_add]
  apply sumFin_congr; intro i
  rw [← sumFin_add]
  apply sumFin_congr; intro j
  rw [Rat.mul_add, Rat.add_mul]

theorem vAdd_mul (R : FusionRing 5) (u v w : V5) :
    vMul R (vAdd u v) w = vAdd (vMul R u w) (vMul R v w) := by
  funext k
  simp only [vMul, vAdd]
  rw [← sumFin_add]
  apply sumFin_congr; intro i
  rw [← sumFin_add]
  apply sumFin_congr; intro j
  rw [Rat.add_mul, Rat.add_mul]

theorem vMul_sub (R : FusionRing 5) (u v w : V5) :
    vMul R u (vSub v w) = vSub (vMul R u v) (vMul R u w) := by
  funext k
  simp only [vMul, vSub]
  rw [← sumFin_sub]
  apply sumFin_congr; intro i
  rw [← sumFin_sub]
  apply sumFin_congr; intro j
  rw [q_mul_sub, q_sub_mul]

theorem vSub_mul (R : FusionRing 5) (u v w : V5) :
    vMul R (vSub u v) w = vSub (vMul R u w) (vMul R v w) := by
  funext k
  simp only [vMul, vSub]
  rw [← sumFin_sub]
  apply sumFin_congr; intro i
  rw [← sumFin_sub]
  apply sumFin_congr; intro j
  rw [q_sub_mul, q_sub_mul]

theorem vSmul_mul (R : FusionRing 5) (c : Rat) (u v : V5) :
    vMul R (vSmul c u) v = vSmul c (vMul R u v) := by
  funext k
  simp only [vMul, vSmul]
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro i
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro j
  rw [Rat.mul_assoc, Rat.mul_assoc, ← Rat.mul_assoc (u i) (v j)]

theorem vMul_smul (R : FusionRing 5) (c : Rat) (u v : V5) :
    vMul R u (vSmul c v) = vSmul c (vMul R u v) := by
  funext k
  simp only [vMul, vSmul]
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro i
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro j
  rw [← Rat.mul_assoc (u i) c (v j), Rat.mul_comm (u i) c, Rat.mul_assoc c (u i) (v j),
      Rat.mul_assoc c (u i * v j)]

theorem vMul_zero (R : FusionRing 5) (u : V5) : vMul R u vZero = vZero := by
  funext k; simp only [vMul, vZero]
  exact sumFin_zero 5 _ (fun i => sumFin_zero 5 _ (fun j => by rw [q_mul_zero, Rat.zero_mul]))

theorem vZero_mul (R : FusionRing 5) (u : V5) : vMul R vZero u = vZero := by
  funext k; simp only [vMul, vZero]
  exact sumFin_zero 5 _ (fun i => sumFin_zero 5 _ (fun j => by rw [Rat.zero_mul, Rat.zero_mul]))

theorem vOne_mul (R : FusionRing 5) (u : V5) : vMul R (vOne R) u = u := by
  funext k
  simp only [vMul, vOne, vBasis]
  rw [sumFin_single _ R.unit (fun i hi => by
    simp [hi]; exact sumFin_zero 5 _ (fun j => by simp))]
  simp only [↓reduceIte, Rat.one_mul]
  rw [sumFin_single _ k (fun j hj => by rw [R.unit_left]; simp [hj, q_mul_zero])]
  rw [R.unit_left]; simp [q_mul_one]

theorem vMul_one (R : FusionRing 5) (u : V5) : vMul R u (vOne R) = u := by
  funext k
  simp only [vMul, vOne, vBasis]
  rw [sumFin_single _ k (fun i hi => by
    rw [sumFin_single _ R.unit (fun j hj => by simp [hj, q_mul_zero, Rat.zero_mul])]
    simp only [↓reduceIte, q_mul_one]
    rw [R.unit_right]; simp [hi, q_mul_zero])]
  rw [sumFin_single _ R.unit (fun j hj => by simp [hj, q_mul_zero, Rat.zero_mul])]
  simp only [↓reduceIte, q_mul_one]
  rw [R.unit_right]; simp [q_mul_one]

theorem vMul_assoc (R : FusionRing 5) (u v w : V5) :
    vMul R (vMul R u v) w = vMul R u (vMul R v w) := by
  funext l
  simp only [vMul]
  -- Expand LHS: ∑ m, (∑ i, ∑ j, u i * v j * N i j m) * w k * N m k l
  have hL : sumFin 5 (fun m => sumFin 5 (fun k =>
      sumFin 5 (fun i => sumFin 5 (fun j => u i * v j * (R.N i j m : Rat))) * w k * (R.N m k l : Rat))) =
      sumFin 5 (fun i => sumFin 5 (fun j => sumFin 5 (fun k =>
        u i * v j * w k * sumFin 5 (fun m => (R.N i j m : Rat) * (R.N m k l : Rat))))) := by
    have h1 : ∀ m, sumFin 5 (fun k =>
        sumFin 5 (fun i => sumFin 5 (fun j => u i * v j * (R.N i j m : Rat))) * w k * (R.N m k l : Rat)) =
        sumFin 5 (fun i => sumFin 5 (fun j => sumFin 5 (fun k =>
          u i * v j * w k * ((R.N i j m : Rat) * (R.N m k l : Rat))))) := by
      intro m
      have h2 : ∀ k : Fin 5,
          sumFin 5 (fun i => sumFin 5 (fun j => u i * v j * (R.N i j m : Rat))) * w k * (R.N m k l : Rat) =
          sumFin 5 (fun i => sumFin 5 (fun j => u i * v j * w k * ((R.N i j m : Rat) * (R.N m k l : Rat)))) := by
        intro k
        rw [← sumFin_mul_right, ← sumFin_mul_right]
        apply sumFin_congr; intro i
        rw [← sumFin_mul_right, ← sumFin_mul_right]
        apply sumFin_congr; intro j
        rw [Rat.mul_assoc (u i * v j), Rat.mul_assoc (u i * v j),
            Rat.mul_assoc (R.N i j m : Rat), Rat.mul_comm (R.N i j m : Rat) (w k * (R.N m k l : Rat)),
            Rat.mul_assoc (w k), Rat.mul_comm (R.N m k l : Rat) (R.N i j m : Rat),
            ← Rat.mul_assoc (u i * v j) (w k)]
      rw [sumFin_congr _ _ h2, sumFin_swap]
      apply sumFin_congr; intro i
      rw [sumFin_swap]
    rw [sumFin_congr _ _ h1, sumFin_swap]
    apply sumFin_congr; intro i
    rw [sumFin_swap]
    apply sumFin_congr; intro j
    rw [sumFin_swap]
    apply sumFin_congr; intro k
    rw [sumFin_mul_left]
  have hR : sumFin 5 (fun i => sumFin 5 (fun m =>
      u i * sumFin 5 (fun j => sumFin 5 (fun k => v j * w k * (R.N j k m : Rat))) * (R.N i m l : Rat))) =
      sumFin 5 (fun i => sumFin 5 (fun j => sumFin 5 (fun k =>
        u i * v j * w k * sumFin 5 (fun m => (R.N j k m : Rat) * (R.N i m l : Rat))))) := by
    apply sumFin_congr; intro i
    have h1 : ∀ m, u i * sumFin 5 (fun j => sumFin 5 (fun k => v j * w k * (R.N j k m : Rat))) * (R.N i m l : Rat) =
        sumFin 5 (fun j => sumFin 5 (fun k => u i * v j * w k * ((R.N j k m : Rat) * (R.N i m l : Rat)))) := by
      intro m
      rw [← sumFin_mul_left, ← sumFin_mul_right]
      apply sumFin_congr; intro j
      rw [← sumFin_mul_left, ← sumFin_mul_right]
      apply sumFin_congr; intro k
      rw [Rat.mul_assoc (u i) _ (R.N i m l : Rat), Rat.mul_assoc (v j * w k), ← Rat.mul_assoc (u i) (v j * w k), ← Rat.mul_assoc (u i) (v j) (w k)]
    rw [sumFin_congr _ _ h1, sumFin_swap]
    apply sumFin_congr; intro j
    rw [sumFin_swap]
    apply sumFin_congr; intro k
    rw [sumFin_mul_left]
  rw [hL, hR]
  apply sumFin_congr; intro i
  apply sumFin_congr; intro j
  apply sumFin_congr; intro k
  have hass : sumFin 5 (fun m => (R.N i j m : Rat) * (R.N m k l : Rat)) =
      sumFin 5 (fun m => (R.N j k m : Rat) * (R.N i m l : Rat)) := by
    have hnat := R.assoc i j k l
    have hq := congrArg (fun x : Nat => (x : Rat)) hnat
    rw [finSum_natCast, finSum_natCast] at hq
    simp only [Rat.natCast_mul] at hq
    exact hq
  rw [hass]

theorem vTau_mul (R : FusionRing 5) (u v : V5) :
    vTau R (vMul R u v) = sumFin 5 (fun i => u i * v (R.dual i)) := by
  simp only [vTau, vMul]
  apply sumFin_congr; intro i
  rw [sumFin_single _ (R.dual i) (fun j hj => by
    rw [R.dual_unit_coeff]
    have hne : i ≠ R.dual j := by
      intro h; apply hj
      have := congrArg R.dual h
      rw [R.dual_dual] at this; exact this.symm
    simp [hne, q_mul_zero])]
  rw [R.dual_unit_coeff, R.dual_dual]
  simp [q_mul_one]

theorem vTau_mul_comm (R : FusionRing 5) (u v : V5) :
    vTau R (vMul R u v) = vTau R (vMul R v u) := by
  rw [vTau_mul, vTau_mul]
  rw [← sumFin_involution R.dual R.dual_dual (fun i => v i * u (R.dual i))]
  apply sumFin_congr; intro i
  rw [R.dual_dual, Rat.mul_comm]

theorem vTau_mul_star (R : FusionRing 5) (u : V5) :
    vTau R (vMul R u (vStar R u)) = sumFin 5 (fun i => u i * u i) := by
  rw [vTau_mul]
  apply sumFin_congr; intro i
  simp only [vStar, R.dual_dual]

theorem vTau_mul_star_nonneg (R : FusionRing 5) (u : V5) :
    0 ≤ vTau R (vMul R u (vStar R u)) := by
  rw [vTau_mul_star]
  exact sumFin_nonneg _ (fun i => q_sq_nonneg (u i))

theorem vTau_mul_star_eq_zero (R : FusionRing 5) {u : V5}
    (h : vTau R (vMul R u (vStar R u)) = 0) : u = vZero := by
  rw [vTau_mul_star] at h
  have hall := sumFin_eq_zero_of_nonneg _ (fun i => q_sq_nonneg (u i)) h
  funext i
  rcases q_mul_eq_zero (hall i) with h0 | h0 <;> exact h0

theorem vTau_mul_eq_zero_imp (R : FusionRing 5) {u : V5}
    (h : ∀ v, vTau R (vMul R u v) = 0) : u = vZero :=
  vTau_mul_star_eq_zero R (h (vStar R u))

theorem vStar_mul (R : FusionRing 5) (u v : V5) :
    vStar R (vMul R u v) = vMul R (vStar R v) (vStar R u) := by
  funext k
  simp only [vStar, vMul]
  rw [sumFin_swap]
  rw [← sumFin_involution R.dual R.dual_dual]
  apply sumFin_congr; intro i
  rw [← sumFin_involution R.dual R.dual_dual]
  apply sumFin_congr; intro j
  have ha := R.anti_inv (R.dual j) (R.dual i) (R.dual k)
  rw [R.dual_dual, R.dual_dual, R.dual_dual] at ha
  rw [← ha, Rat.mul_comm (u (R.dual j)) (v (R.dual i))]

theorem vStar_star (R : FusionRing 5) (u : V5) : vStar R (vStar R u) = u := by
  funext k; simp [vStar, R.dual_dual]

theorem vTau_comm_adj (R : FusionRing 5) (u v w : V5) :
    vTau R (vMul R (vComm R u v) w) = vTau R (vMul R u (vComm R v w)) := by
  simp only [vComm, vSub_mul, vMul_sub, vTau, vSub]
  have h1 : vTau R (vMul R (vMul R u v) w) = vTau R (vMul R u (vMul R v w)) := by
    rw [vMul_assoc]
  have h2 : vTau R (vMul R (vMul R v u) w) = vTau R (vMul R u (vMul R w v)) := by
    rw [vTau_mul_comm R (vMul R v u) w, ← vMul_assoc, vTau_mul_comm R (vMul R w v) u]
  simp only [vTau] at h1 h2
  rw [h1, h2]

theorem vMul_basis (R : FusionRing 5) (i j : Fin 5) :
    vMul R (vBasis i) (vBasis j) = fun k => (R.N i j k : Rat) := by
  funext k
  simp only [vMul, vBasis]
  rw [sumFin_single _ i (fun x hx => by
    simp [hx]; exact sumFin_zero 5 _ (fun y => by simp))]
  simp only [↓reduceIte, Rat.one_mul]
  rw [sumFin_single _ j (fun y hy => by simp [hy, Rat.zero_mul])]
  simp [Rat.one_mul]

theorem vOmega_eq_sum (R : FusionRing 5) (k : Fin 5) :
    vOmega R k = sumFin 5 (fun i => vMul R (vBasis i) (vBasis (R.dual i)) k) := by
  simp only [vOmega, vMul_basis]

theorem vOmega_star (R : FusionRing 5) : vStar R (vOmega R) = vOmega R := by
  funext k
  simp only [vStar, vOmega]
  apply sumFin_congr; intro i
  have ha := R.anti_inv i (R.dual i) k
  rw [R.dual_dual] at ha
  rw [ha]

theorem vTau_Omega (R : FusionRing 5) : vTau R (vOmega R) = 5 := by
  simp only [vTau, vOmega]
  have h : ∀ i : Fin 5, (R.N i (R.dual i) R.unit : Rat) = 1 := by
    intro i; rw [R.dual_unit_coeff, R.dual_dual]; simp
  rw [sumFin_congr _ _ h]
  simp only [sumFin, Rat.zero_add]
  have h1 : (1 : Rat) = ((1 : Nat) : Rat) := rfl
  rw [h1, ← Rat.natCast_add, ← Rat.natCast_add, ← Rat.natCast_add, ← Rat.natCast_add]
  rfl

theorem vOmega_central (R : FusionRing 5) (v : V5) :
    vMul R (vOmega R) v = vMul R v (vOmega R) := by
    funext l
    simp only [vMul, vOmega]
    -- LHS = ∑ m, (∑ i, N i i* m) * v j * N m j l
    -- Swap and use Frobenius reciprocity:
    -- For each j: ∑ m, (∑ i, N i i* m) * N m j l = ∑ i, ∑ m, N i i* m * N m j l
    --   = ∑ i, ∑ m, N i* j m * N i m l  (by assoc i i* j l)
    --   = ∑ i, ∑ m, N j l* m * ... wait: let's check RHS!
    -- RHS = ∑ j, ∑ m, v j * (∑ i, N i i* m) * N j m l
    -- Compare for fixed j, l:
    -- LHS_j = ∑ m, (∑ i, N i i* m) * N m j l
    -- RHS_j = ∑ m, (∑ i, N i i* m) * N j m l
    have hcoeff : ∀ j : Fin 5,
        sumFin 5 (fun m => sumFin 5 (fun i => (R.N i (R.dual i) m : Rat)) * v j * (R.N m j l : Rat)) =
        sumFin 5 (fun m => v j * sumFin 5 (fun i => (R.N i (R.dual i) m : Rat)) * (R.N j m l : Rat)) := by
      intro j
      -- Factor out v j
      have hL1 : sumFin 5 (fun m => sumFin 5 (fun i => (R.N i (R.dual i) m : Rat)) * v j * (R.N m j l : Rat)) =
          v j * sumFin 5 (fun i => sumFin 5 (fun m => (R.N i (R.dual i) m : Rat) * (R.N m j l : Rat))) := by
        rw [← sumFin_mul_left]
        have hstep : ∀ m : Fin 5,
            sumFin 5 (fun i => (R.N i (R.dual i) m : Rat)) * v j * (R.N m j l : Rat) =
            sumFin 5 (fun i => v j * ((R.N i (R.dual i) m : Rat) * (R.N m j l : Rat))) := by
          intro m
          rw [← sumFin_mul_right, ← sumFin_mul_right]
          apply sumFin_congr; intro i
          rw [Rat.mul_comm _ (v j), Rat.mul_assoc]
        rw [sumFin_congr _ _ hstep, sumFin_swap]
        apply sumFin_congr; intro i
        rw [sumFin_mul_left]
      have hR1 : sumFin 5 (fun m => v j * sumFin 5 (fun i => (R.N i (R.dual i) m : Rat)) * (R.N j m l : Rat)) =
          v j * sumFin 5 (fun i => sumFin 5 (fun m => (R.N i (R.dual i) m : Rat) * (R.N j m l : Rat))) := by
        rw [← sumFin_mul_left]
        have hstep : ∀ m : Fin 5,
            v j * sumFin 5 (fun i => (R.N i (R.dual i) m : Rat)) * (R.N j m l : Rat) =
            sumFin 5 (fun i => v j * ((R.N i (R.dual i) m : Rat) * (R.N j m l : Rat))) := by
          intro m
          rw [← sumFin_mul_left, ← sumFin_mul_right]
          apply sumFin_congr; intro i
          rw [Rat.mul_assoc]
        rw [sumFin_congr _ _ hstep, sumFin_swap]
        apply sumFin_congr; intro i
        rw [sumFin_mul_left]
      rw [hL1, hR1]
      congr 1
      -- Now prove ∑ i, ∑ m, N i i* m * N m j l = ∑ i, ∑ m, N i i* m * N j m l
      have hA : ∀ i : Fin 5,
          sumFin 5 (fun m => (R.N i (R.dual i) m : Rat) * (R.N m j l : Rat)) =
          sumFin 5 (fun m => (R.N (R.dual i) j m : Rat) * (R.N i m l : Rat)) := by
        intro i
        have hq := congrArg (fun x : Nat => (x : Rat)) (R.assoc i (R.dual i) j l)
        rw [finSum_natCast, finSum_natCast] at hq
        simp only [Rat.natCast_mul] at hq
        exact hq
      have hB : ∀ i : Fin 5,
          sumFin 5 (fun m => (R.N i (R.dual i) m : Rat) * (R.N j m l : Rat)) =
          sumFin 5 (fun m => (R.N j i m : Rat) * (R.N m (R.dual i) l : Rat)) := by
        intro i
        have hq := congrArg (fun x : Nat => (x : Rat)) (R.assoc j i (R.dual i) l)
        rw [finSum_natCast, finSum_natCast] at hq
        simp only [Rat.natCast_mul] at hq
        exact hq.symm
      rw [sumFin_congr _ _ hA, sumFin_congr _ _ hB]
      -- LHS = ∑ i, ∑ m, N (dual i) j m * N i m l
      -- Reindex inner m ↦ dual m, apply frob_right, then swap (i, m)
      have hre : ∀ i : Fin 5,
          sumFin 5 (fun m => (R.N (R.dual i) j m : Rat) * (R.N i m l : Rat)) =
          sumFin 5 (fun m => (R.N j m i : Rat) * (R.N i (R.dual m) l : Rat)) := by
        intro i
        rw [← sumFin_involution R.dual R.dual_dual]
        apply sumFin_congr; intro m
        have hf := frob_right R (R.dual i) j (R.dual m)
        rw [R.dual_dual, R.dual_dual] at hf
        rw [hf]
      rw [sumFin_congr _ _ hre, sumFin_swap]
    rw [sumFin_swap]
    apply sumFin_congr; intro j
    exact hcoeff j

theorem vTraceL_eq_tau_Omega (R : FusionRing 5) (z : V5) :
    vTraceL R z = vTau R (vMul R z (vOmega R)) := by
  simp only [vTraceL, vTau_mul, vOmega]
  -- LHS = ∑ i, (z * b_i) i = ∑ i, ∑ j, z j * N j i i
  -- RHS = ∑ j, z j * ∑ i, N i (dual i) (dual j)
  have hL : sumFin 5 (fun i => vMul R z (vBasis i) i) =
      sumFin 5 (fun j => z j * sumFin 5 (fun i => (R.N j i i : Rat))) := by
    have h1 : ∀ i : Fin 5, vMul R z (vBasis i) i =
        sumFin 5 (fun j => z j * (R.N j i i : Rat)) := by
      intro i
      simp only [vMul, vBasis]
      apply sumFin_congr; intro j
      rw [sumFin_single _ i (fun k hk => by simp [hk, q_mul_zero, Rat.zero_mul])]
      simp [q_mul_one]
    rw [sumFin_congr _ _ h1, sumFin_swap]
    apply sumFin_congr; intro j
    rw [sumFin_mul_left]
  rw [hL]
  apply sumFin_congr; intro j
  congr 1
  apply sumFin_congr; intro i
  -- Goal: N j i i = N i (dual i) (dual j)
  have hf := frob_right R j i i
  exact congrArg (fun x : Nat => (x : Rat)) hf

end MO209528Proof

/-! ### Part 4: Elementary Rational Linear Algebra and Spectral Splitting of `Omega` -/

namespace MO209528Proof

open OMA.S_mo_209528

def linDep (n m : Nat) (v : Fin m → Fin n → Rat) : Prop :=
  ∃ c : Fin m → Rat, (∃ j : Fin m, c j ≠ 0) ∧ ∀ i : Fin n, sumFin m (fun j => c j * v j i) = 0

def inSpan {n m : Nat} (v : Fin m → Fin n → Rat) (x : Fin n → Rat) : Prop :=
  ∃ c : Fin m → Rat, ∀ i : Fin n, sumFin m (fun j => c j * v j i) = x i

def finSkip {m : Nat} (j0 : Fin (m + 1)) (k : Fin m) : Fin (m + 1) :=
  if k.val < j0.val then ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  else ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

theorem finSkip_ne {m : Nat} (j0 : Fin (m + 1)) (k : Fin m) : finSkip j0 k ≠ j0 := by
  simp only [finSkip]
  split
  · next h => intro heq; exact Nat.ne_of_lt h (congrArg Fin.val heq)
  · next h => intro heq; have hval : k.val + 1 = j0.val := congrArg Fin.val heq; omega

theorem finSkip_inj {m : Nat} (j0 : Fin (m + 1)) {k1 k2 : Fin m}
    (h : finSkip j0 k1 = finSkip j0 k2) : k1 = k2 := by
  simp only [finSkip] at h
  split at h <;> split at h
  · exact Fin.ext (by injection h)
  · exfalso; have hv : k1.val = k2.val + 1 := congrArg Fin.val h; omega
  · exfalso; have hv : k1.val + 1 = k2.val := congrArg Fin.val h; omega
  · have hv : k1.val + 1 = k2.val + 1 := congrArg Fin.val h; exact Fin.ext (by omega)

theorem sumFin_split_at {m : Nat} (j0 : Fin (m + 1)) (f : Fin (m + 1) → Rat) :
    sumFin (m + 1) f = f j0 + sumFin m (fun k => f (finSkip j0 k)) := by
  -- Express both sides via indicator sums over Fin (m + 1)
  have hL : sumFin (m + 1) f =
      f j0 + sumFin (m + 1) (fun j => if j = j0 then 0 else f j) := by
    have h1 : ∀ j : Fin (m + 1),
        f j = (if j = j0 then f j else 0) + (if j = j0 then 0 else f j) := by
      intro j; by_cases hj : j = j0
      · simp [hj, q_add_zero]
      · simp [hj, Rat.zero_add]
    rw [sumFin_congr _ _ h1, sumFin_add]
    congr 1
    rw [sumFin_single _ j0 (fun x hx => by simp [hx])]
    simp
  rw [hL]; congr 1
  -- Show sumFin (m + 1) (if j = j0 then 0 else f j) = sumFin m (fun k => f (finSkip j0 k))
  have h2 : ∀ k : Fin m,
      f (finSkip j0 k) = sumFin (m + 1) (fun j => if j = finSkip j0 k then f j else 0) := by
    intro k
    rw [sumFin_single _ (finSkip j0 k) (fun x hx => by simp [hx])]
    simp
  rw [sumFin_congr _ _ h2, sumFin_swap]
  apply sumFin_congr; intro j
  by_cases hj : j = j0
  · subst hj
    simp only [↓reduceIte]
    symm
    exact sumFin_zero m _ (fun k => by simp [(finSkip_ne j k).symm])
  · simp only [hj, ↓reduceIte]
    -- Find unique k : Fin m with finSkip j0 k = j
    have hk_ex : ∃ k : Fin m, finSkip j0 k = j := by
      by_cases hlt : j.val < j0.val
      · refine ⟨⟨j.val, by omega⟩, ?_⟩
        simp only [finSkip, hlt, ↓reduceIte]
      · have hgt : j0.val < j.val := by
          have : j.val ≠ j0.val := fun h => hj (Fin.ext h)
          omega
        refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
        have hnot : ¬ (j.val - 1 < j0.val) := by omega
        simp only [finSkip, hnot, ↓reduceIte]
        apply Fin.ext; simp; omega
    rcases hk_ex with ⟨k0, hk0⟩
    symm
    rw [sumFin_single _ k0 (fun k hk => by
      have hne : j ≠ finSkip j0 k := by
        intro heq; apply hk; exact finSkip_inj j0 (hk0.trans heq).symm
      simp [hne])]
    simp [hk0]

/-- Any `n + 1` vectors in `Fin n → Rat` are linearly dependent (Gaussian elimination). -/
theorem linDep_of_gt : ∀ (n : Nat) (v : Fin (n + 1) → Fin n → Rat), linDep n (n + 1) v
  | 0, _ => ⟨fun _ => 1, ⟨0, by decide⟩, fun i => Fin.elim0 i⟩
  | n + 1, v => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    by_cases hall : ∀ j : Fin (n + 2), v j last = 0
    · -- Restrict first n + 1 vectors to Fin n
      let v' : Fin (n + 1) → Fin n → Rat :=
        fun j i => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      rcases linDep_of_gt n v' with ⟨c', ⟨j0, hj0⟩, hc'⟩
      refine ⟨fun j => if h : j.val < n + 1 then c' ⟨j.val, h⟩ else 0,
              ⟨⟨j0.val, Nat.lt_succ_of_lt j0.isLt⟩, by simp [j0.isLt, hj0]⟩, ?_⟩
      intro i
      change sumFin (n + 1) (fun j => (if h : j.val < n + 1 then c' ⟨j.val, h⟩ else 0) * v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ i) +
        (if h : n + 1 < n + 1 then c' ⟨n + 1, h⟩ else 0) * v ⟨n + 1, Nat.lt_succ_self _⟩ i = 0
      have hlast_term : (if h : n + 1 < n + 1 then c' ⟨n + 1, h⟩ else 0) * v ⟨n + 1, Nat.lt_succ_self _⟩ i = 0 := by
        simp [Rat.zero_mul]
      rw [hlast_term, q_add_zero]
      by_cases hi : i.val = n
      · have hi_eq : i = last := Fin.ext hi
        rw [hi_eq]
        exact sumFin_zero (n + 1) _ (fun j => by rw [hall, q_mul_zero])
      · have hlt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hi
        have hcongr : sumFin (n + 1) (fun j =>
            (if h : j.val < n + 1 then c' ⟨j.val, h⟩ else 0) * v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ i) =
            sumFin (n + 1) (fun j => c' j * v' j ⟨i.val, hlt⟩) := by
          apply sumFin_congr; intro j
          simp only [j.isLt, ↓reduceDIte, v']
        rw [hcongr]
        exact hc' ⟨i.val, hlt⟩
    · -- Find j0 with v j0 last ≠ 0 constructively over Fin (n + 2)
      have hex : ∃ j0 : Fin (n + 2), v j0 last ≠ 0 := by
        have hfind : ∀ (k : Nat) (hk : k ≤ n + 2),
            (∃ j : Fin k, v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ last ≠ 0) ∨
            (∀ j : Fin k, v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ last = 0) := by
          intro k
          induction k with
          | zero => intro _; exact Or.inr (fun j => Fin.elim0 j)
          | succ k ih =>
            intro hk
            rcases ih (Nat.le_of_succ_le hk) with ⟨j, hj⟩ | hprev
            · exact Or.inl ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩
            · by_cases hlast : v ⟨k, hk⟩ last ≠ 0
              · exact Or.inl ⟨⟨k, Nat.lt_succ_self k⟩, hlast⟩
              · right; intro j
                by_cases hj : j.val = k
                · have : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ : Fin (n + 2)) = ⟨k, hk⟩ := Fin.ext hj
                  rw [this]; exact Decidable.of_not_not hlast
                · have hlt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hj
                  exact hprev ⟨j.val, hlt⟩
        rcases hfind (n + 2) (Nat.le_refl _) with ⟨j, hj⟩ | hzero
        · exact ⟨j, hj⟩
        · exact False.elim (hall hzero)
      rcases hex with ⟨j0, hj0⟩
      let piv := v j0 last
      let α : Fin (n + 1) → Rat := fun k => v (finSkip j0 k) last / piv
      let w : Fin (n + 1) → Fin n → Rat :=
        fun k i => v (finSkip j0 k) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ -
                   α k * v j0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      rcases linDep_of_gt n w with ⟨d, ⟨k0, hk0⟩, hd⟩
      let c0 : Rat := -(sumFin (n + 1) (fun k => d k * α k))
      let c : Fin (n + 2) → Rat := fun j =>
        if hj : j = j0 then c0
        else if hlt : j.val < j0.val then d ⟨j.val, by omega⟩
        else d ⟨j.val - 1, by
          have hne : j.val ≠ j0.val := fun h => hj (Fin.ext h)
          omega⟩
      have hc_j0 : c j0 = c0 := by simp [c]
      have hc_skip : ∀ k : Fin (n + 1), c (finSkip j0 k) = d k := by
        intro k
        have hne := finSkip_ne j0 k
        change (if hj : finSkip j0 k = j0 then c0
          else if hlt : (finSkip j0 k).val < j0.val then d ⟨(finSkip j0 k).val, by omega⟩
          else d ⟨(finSkip j0 k).val - 1, by
            have hne' : (finSkip j0 k).val ≠ j0.val := fun h => hj (Fin.ext h)
            omega⟩) = d k
        rw [dif_neg hne]
        by_cases hlt : k.val < j0.val
        · have hval : (finSkip j0 k).val = k.val := by simp [finSkip, hlt]
          rw [dif_pos (by omega)]
          congr 1; exact Fin.ext hval
        · have hval : (finSkip j0 k).val = k.val + 1 := by simp [finSkip, hlt]
          rw [dif_neg (by omega)]
          congr 1; apply Fin.ext; simp [hval]
      refine ⟨c, ⟨finSkip j0 k0, by rw [hc_skip]; exact hk0⟩, ?_⟩
      intro i
      rw [sumFin_split_at j0]
      rw [hc_j0, sumFin_congr _ _ (fun k => by rw [hc_skip])]
      by_cases hi : i.val = n
      · have hi_eq : i = last := Fin.ext hi
        rw [hi_eq]
        have h1 : ∀ k : Fin (n + 1), d k * v (finSkip j0 k) last = d k * α k * piv := by
          intro k
          simp only [α]
          rw [Rat.mul_assoc, q_div_mul_cancel _ _ hj0]
        rw [sumFin_congr _ _ h1, sumFin_mul_right]
        simp only [c0, piv, Rat.neg_mul]
        exact q_neg_add_cancel _
      · have hlt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hi
        have hdi := hd ⟨i.val, hlt⟩
        simp only [w] at hdi
        have hsub : sumFin (n + 1) (fun k => d k * (v (finSkip j0 k) i - α k * v j0 i)) = 0 := by
          exact hdi
        have hexp : sumFin (n + 1) (fun k => d k * (v (finSkip j0 k) i - α k * v j0 i)) =
            sumFin (n + 1) (fun k => d k * v (finSkip j0 k) i) -
            (sumFin (n + 1) (fun k => d k * α k)) * v j0 i := by
          rw [← sumFin_mul_right, ← sumFin_sub]
          apply sumFin_congr; intro k
          rw [q_mul_sub, Rat.mul_assoc]
        rw [hexp] at hsub
        have heq := q_sub_eq_zero hsub
        simp only [c0, Rat.neg_mul]
        rw [heq, q_neg_add_cancel]

/-- Finite choice over `Fin k` (100% constructive, zero `Classical.choice`). -/
theorem fin_choice {α : Type} : ∀ (k : Nat) (P : Fin k → α → Prop),
    (∀ j : Fin k, ∃ a : α, P j a) → ∃ f : Fin k → α, ∀ j : Fin k, P j (f j)
  | 0, _, _ => ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | k + 1, P, h => by
    rcases fin_choice k (fun j a => P ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ a)
      (fun j => h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) with ⟨f', hf'⟩
    rcases h ⟨k, Nat.lt_succ_self k⟩ with ⟨a0, ha0⟩
    refine ⟨fun j => if hj : j.val < k then f' ⟨j.val, hj⟩ else a0, ?_⟩
    intro j
    by_cases hj : j.val < k
    · simp only [hj, ↓reduceDIte]
      exact hf' ⟨j.val, hj⟩
    · simp only [hj, ↓reduceDIte]
      have hjeq : j = ⟨k, Nat.lt_succ_self k⟩ := by apply Fin.ext; simp; omega
      rw [hjeq]; exact ha0

def finSnoc {n m : Nat} (v : Fin m → Fin n → Rat) (x : Fin n → Rat) : Fin (m + 1) → Fin n → Rat :=
  fun j => if h : j.val < m then v ⟨j.val, h⟩ else x

theorem sumFin_snoc {n m : Nat} (c : Fin (m + 1) → Rat) (v : Fin m → Fin n → Rat)
    (x : Fin n → Rat) (i : Fin n) :
    sumFin (m + 1) (fun j => c j * finSnoc v x j i) =
    sumFin m (fun j => c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * v j i) +
    c ⟨m, Nat.lt_succ_self m⟩ * x i := by
  simp only [sumFin, finSnoc]
  congr 1
  · apply sumFin_congr; intro j; simp [j.isLt]
  · simp

theorem extend_indep {n m : Nat} {v : Fin m → Fin n → Rat} {x : Fin n → Rat}
    (hind : ¬ linDep n m v) (hnsp : ¬ inSpan v x) :
    ¬ linDep n (m + 1) (finSnoc v x) := by
  intro ⟨c, ⟨j0, hj0⟩, hc⟩
  by_cases hlast : c ⟨m, Nat.lt_succ_self m⟩ = 0
  · apply hind
    refine ⟨fun j => c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_, ?_⟩
    · have hne : j0.val < m := by
        by_contra hge
        have : j0 = ⟨m, Nat.lt_succ_self m⟩ := by apply Fin.ext; simp; omega
        rw [this] at hj0; exact hj0 hlast
      exact ⟨⟨j0.val, hne⟩, hj0⟩
    · intro i
      have hi := hc i
      rw [sumFin_snoc, hlast, Rat.zero_mul, q_add_zero] at hi
      exact hi
  · apply hnsp
    let cm := c ⟨m, Nat.lt_succ_self m⟩
    refine ⟨fun j => -(c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ / cm), ?_⟩
    intro i
    have hi := hc i
    rw [sumFin_snoc] at hi
    have hmul : sumFin m (fun j => -(c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ / cm) * v j i) * cm =
        x i * cm := by
      rw [← sumFin_mul_right]
      have h1 : sumFin m (fun j => -(c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ / cm) * v j i * cm) =
          -(sumFin m (fun j => c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * v j i)) := by
        have hneg : ∀ j : Fin m,
            -(c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ / cm) * v j i * cm =
            (-1 : Rat) * (c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * v j i) := by
          intro j
          rw [Rat.neg_mul, Rat.neg_mul, Rat.mul_assoc, Rat.mul_comm (v j i) cm,
              ← Rat.mul_assoc, q_div_mul_cancel _ _ hlast, Rat.neg_mul, Rat.one_mul]
        rw [sumFin_congr _ _ hneg, sumFin_mul_left, Rat.neg_mul, Rat.one_mul]
      rw [h1]
      have h2 := congrArg (fun t => t - sumFin m (fun j => c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * v j i)) hi
      rw [Rat.add_comm, q_add_sub_cancel, Rat.sub_eq_add_neg, Rat.zero_add] at h2
      rw [Rat.mul_comm (x i) cm]
      exact h2.symm
    have hinv := congrArg (fun t => t * cm⁻¹) hmul
    rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel cm hlast, q_mul_one, q_mul_one] at hinv
    exact hinv

theorem span_of_five_indep {v : Fin 5 → V5} (hind : ¬ linDep 5 5 v) (x : V5) :
    inSpan v x := by
  by_contra hnsp
  exact extend_indep hind hnsp (linDep_of_gt 5 (finSnoc v x))

/-- Find the first index `j : Fin m` satisfying a decidable predicate `P`. -/
def findFin : {m : Nat} → (P : Fin m → Bool) → Option (Fin m)
  | 0, _ => none
  | m + 1, P =>
    match findFin (fun j : Fin m => P ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) with
    | some j => some ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    | none => if P ⟨m, Nat.lt_succ_self m⟩ then some ⟨m, Nat.lt_succ_self m⟩ else none

theorem findFin_some : ∀ {m : Nat} {P : Fin m → Bool} {j : Fin m},
    findFin P = some j → P j = true
  | 0, _, _, h => by simp [findFin] at h
  | m + 1, P, j, h => by
    simp only [findFin] at h
    cases hf : findFin (fun k : Fin m => P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) with
    | some k =>
      rw [hf] at h
      have hj : j = ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := (Option.some.inj h).symm
      rw [hj]; exact @findFin_some m (fun k => P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) k hf
    | none =>
      rw [hf] at h
      by_cases hp : P ⟨m, Nat.lt_succ_self m⟩ = true
      · simp only [hp, ↓reduceIte] at h
        have hj : j = ⟨m, Nat.lt_succ_self m⟩ := (Option.some.inj h).symm
        rw [hj]; exact hp
      · simp only [hp, ↓reduceIte] at h
        simp at h

theorem findFin_none : ∀ {m : Nat} {P : Fin m → Bool},
    findFin P = none → ∀ j : Fin m, P j = false
  | 0, _, _, j => Fin.elim0 j
  | m + 1, P, h, j => by
    simp only [findFin] at h
    cases hf : findFin (fun k : Fin m => P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) with
    | some k => rw [hf] at h; simp at h
    | none =>
      rw [hf] at h
      by_cases hp : P ⟨m, Nat.lt_succ_self m⟩ = true
      · simp [hp] at h
      · have hpf : P ⟨m, Nat.lt_succ_self m⟩ = false := Bool.eq_false_iff.mpr hp
        by_cases hj : j.val = m
        · have : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hj
          rw [this]; exact hpf
        · have hlt : j.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hj
          exact findFin_none hf ⟨j.val, hlt⟩

/-- Constructive Gaussian elimination deciding `inSpan v x` over `Rat`. -/
def solveSpan : (n m : Nat) → (Fin m → Fin n → Rat) → (Fin n → Rat) → Option (Fin m → Rat)
  | 0, _, _, _ => some (fun _ => 0)
  | n + 1, 0, _, x => if x ⟨n, Nat.lt_succ_self n⟩ == 0 then
      match solveSpan n 0 (fun j => Fin.elim0 j) (fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
      | some _ => some (fun j => Fin.elim0 j)
      | none => none
    else none
  | n + 1, m + 1, v, x =>
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    match findFin (fun j : Fin (m + 1) => !(v j last == 0)) with
    | none =>
      if x last == 0 then
        solveSpan n (m + 1)
          (fun j i => v j ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      else none
    | some j0 =>
      let piv := v j0 last
      let α : Fin m → Rat := fun k => v (finSkip j0 k) last / piv
      let β : Rat := x last / piv
      let w : Fin m → Fin n → Rat :=
        fun k i => v (finSkip j0 k) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ -
                   α k * v j0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let y : Fin n → Rat :=
        fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ -
                 β * v j0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      match solveSpan n m w y with
      | none => none
      | some d =>
        let c0 : Rat := β - sumFin m (fun k => d k * α k)
        some (fun j =>
          if hj : j = j0 then c0
          else if hlt : j.val < j0.val then d ⟨j.val, by omega⟩
          else d ⟨j.val - 1, by
            have hne : j.val ≠ j0.val := fun h => hj (Fin.ext h)
            omega⟩)

theorem solveSpan_sound : ∀ (n m : Nat) (v : Fin m → Fin n → Rat) (x : Fin n → Rat)
    (c : Fin m → Rat), solveSpan n m v x = some c →
    ∀ i : Fin n, sumFin m (fun j => c j * v j i) = x i
  | 0, _, _, _, _, _, i => Fin.elim0 i
  | n + 1, 0, v, x, c, h, i => by
    simp only [solveSpan] at h
    by_cases hx : (x ⟨n, Nat.lt_succ_self n⟩ == 0) = true
    · simp only [hx, ↓reduceIte] at h
      have hx0 : x ⟨n, Nat.lt_succ_self n⟩ = 0 := beq_iff_eq.mp hx
      cases hs : solveSpan n 0 (fun j => Fin.elim0 j) (fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
      | none => rw [hs] at h; simp at h
      | some d =>
        by_cases hi : i.val = n
        · have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
          rw [this, hx0]; rfl
        · have hlt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hi
          have ih := solveSpan_sound n 0 (fun j => Fin.elim0 j)
            (fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) d hs ⟨i.val, hlt⟩
          exact ih
    · simp [hx] at h
  | n + 1, m + 1, v, x, c, h, i => by
    simp only [solveSpan] at h
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    cases hf : findFin (fun j : Fin (m + 1) => !(v j last == 0)) with
    | none =>
      rw [hf] at h
      have hall : ∀ j : Fin (m + 1), v j last = 0 := by
        intro j
        have hfj := findFin_none hf j
        simp only [Bool.not_eq_false'] at hfj
        exact beq_iff_eq.mp hfj
      by_cases hx : (x ⟨n, Nat.lt_succ_self n⟩ == 0) = true
      · simp only [hx, ↓reduceIte] at h
        have hx0 : x last = 0 := beq_iff_eq.mp hx
        by_cases hi : i.val = n
        · have : i = last := Fin.ext hi
          rw [this, hx0]
          exact sumFin_zero (m + 1) _ (fun j => by rw [hall j, q_mul_zero])
        · have hlt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hi
          exact solveSpan_sound n (m + 1) _ _ c h ⟨i.val, hlt⟩
      · simp only [hx, ↓reduceIte] at h; simp at h
    | some j0 =>
      rw [hf] at h
      have hj0 : v j0 last ≠ 0 := by
        have hfj := findFin_some hf
        simp only [Bool.not_eq_true'] at hfj
        exact beq_eq_false_iff_ne.mp hfj
      let piv := v j0 last
      let α : Fin m → Rat := fun k => v (finSkip j0 k) last / piv
      let β : Rat := x last / piv
      let w : Fin m → Fin n → Rat :=
        fun k i => v (finSkip j0 k) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ -
                   α k * v j0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let y : Fin n → Rat :=
        fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ -
                 β * v j0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      dsimp only at h
      change (match solveSpan n m w y with
        | none => none
        | some d => some (fun j =>
          if hj : j = j0 then β - sumFin m (fun k => d k * α k)
          else if hlt : j.val < j0.val then d ⟨j.val, by omega⟩
          else d ⟨j.val - 1, by have hne : j.val ≠ j0.val := fun h => hj (Fin.ext h); omega⟩)) = some c at h
      cases hs : solveSpan n m w y with
      | none => rw [hs] at h; simp at h
      | some d =>
        rw [hs] at h
        have hc : c = (fun j =>
          if hj : j = j0 then β - sumFin m (fun k => d k * α k)
          else if hlt : j.val < j0.val then d ⟨j.val, by omega⟩
          else d ⟨j.val - 1, by have hne : j.val ≠ j0.val := fun h => hj (Fin.ext h); omega⟩) :=
          (Option.some.inj h).symm
        have hc_j0 : c j0 = β - sumFin m (fun k => d k * α k) := by rw [hc]; simp
        have hc_skip : ∀ k : Fin m, c (finSkip j0 k) = d k := by
          intro k
          have hne := finSkip_ne j0 k
          rw [hc]; dsimp only
          rw [dif_neg hne]
          by_cases hlt : k.val < j0.val
          · have hval : (finSkip j0 k).val = k.val := by simp [finSkip, hlt]
            rw [dif_pos (by omega)]
            congr 1; exact Fin.ext hval
          · have hval : (finSkip j0 k).val = k.val + 1 := by simp [finSkip, hlt]
            rw [dif_neg (by omega)]
            congr 1; apply Fin.ext; simp [hval]
        rw [sumFin_split_at j0, hc_j0]
        have hsk : sumFin m (fun k => c (finSkip j0 k) * v (finSkip j0 k) i) =
            sumFin m (fun k => d k * v (finSkip j0 k) i) :=
          sumFin_congr _ _ (fun k => by rw [hc_skip])
        rw [hsk]
        by_cases hi : i.val = n
        · have : i = last := Fin.ext hi
          rw [this]
          have h1 : ∀ k : Fin m, d k * v (finSkip j0 k) last = d k * α k * piv := by
            intro k; simp only [α]; rw [Rat.mul_assoc, q_div_mul_cancel _ _ hj0]
          rw [sumFin_congr _ _ h1, sumFin_mul_right, q_sub_mul]
          simp only [β, piv]
          rw [q_div_mul_cancel _ _ hj0, q_sub_add_cancel]
        · have hlt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hi
          have ih := solveSpan_sound n m w y d hs ⟨i.val, hlt⟩
          simp only [w, y] at ih
          have hexp : sumFin m (fun k => d k * (v (finSkip j0 k) i - α k * v j0 i)) =
              sumFin m (fun k => d k * v (finSkip j0 k) i) -
              (sumFin m (fun k => d k * α k)) * v j0 i := by
            rw [← sumFin_mul_right, ← sumFin_sub]
            apply sumFin_congr; intro k; rw [q_mul_sub, Rat.mul_assoc]
          rw [hexp] at ih
          rw [q_sub_mul]
          -- Goal: β * v j0 i - (∑ d k * α k) * v j0 i + ∑ d k * v (skip j0 k) i = x i
          rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-(sumFin m (fun k => d k * α k) * v j0 i)),
              ← Rat.sub_eq_add_neg, ih, Rat.add_comm, q_sub_add_cancel]

theorem solveSpan_complete : ∀ (n m : Nat) (v : Fin m → Fin n → Rat) (x : Fin n → Rat),
    inSpan v x → solveSpan n m v x ≠ none
  | 0, _, _, _, _ => by simp [solveSpan]
  | n + 1, 0, v, x, ⟨c, hc⟩ => by
    simp only [solveSpan]
    have hxlast : x ⟨n, Nat.lt_succ_self n⟩ = 0 := (hc ⟨n, Nat.lt_succ_self n⟩).symm
    have hbeq : (x ⟨n, Nat.lt_succ_self n⟩ == 0) = true := beq_iff_eq.mpr hxlast
    simp only [hbeq, ↓reduceIte]
    have hprev : inSpan (fun j : Fin 0 => Fin.elim0 j) (fun i : Fin n => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
      ⟨c, fun i => hc ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩
    have hne := solveSpan_complete n 0 _ _ hprev
    cases hs : solveSpan n 0 (fun j => Fin.elim0 j) (fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
    | none => exact False.elim (hne hs)
    | some _ => simp
  | n + 1, m + 1, v, x, ⟨c, hc⟩ => by
    simp only [solveSpan]
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    cases hf : findFin (fun j : Fin (m + 1) => !(v j last == 0)) with
    | none =>
      have hall : ∀ j : Fin (m + 1), v j last = 0 := by
        intro j
        have hfj := findFin_none hf j
        simp only [Bool.not_eq_false'] at hfj
        exact beq_iff_eq.mp hfj
      have hx0 : x last = 0 := by
        rw [← hc last]
        exact sumFin_zero (m + 1) _ (fun j => by rw [hall j, q_mul_zero])
      have hbeq : (x ⟨n, Nat.lt_succ_self n⟩ == 0) = true := beq_iff_eq.mpr hx0
      simp only [hbeq, ↓reduceIte]
      exact solveSpan_complete n (m + 1) _ _ ⟨c, fun i => hc ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩
    | some j0 =>
      have hj0 : v j0 last ≠ 0 := by
        have hfj := findFin_some hf
        simp only [Bool.not_eq_true'] at hfj
        exact beq_eq_false_iff_ne.mp hfj
      let piv := v j0 last
      let α : Fin m → Rat := fun k => v (finSkip j0 k) last / piv
      let β : Rat := x last / piv
      let w : Fin m → Fin n → Rat :=
        fun k i => v (finSkip j0 k) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ -
                   α k * v j0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let y : Fin n → Rat :=
        fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ -
                 β * v j0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hwy : inSpan w y := by
        refine ⟨fun k => c (finSkip j0 k), fun i => ?_⟩
        simp only [w, y]
        have hlast := hc last
        rw [sumFin_split_at j0] at hlast
        have hcj0 : c j0 = β - sumFin m (fun k => c (finSkip j0 k) * α k) := by
          have h1 : ∀ k : Fin m, c (finSkip j0 k) * v (finSkip j0 k) last = c (finSkip j0 k) * α k * piv := by
            intro k; simp only [α]; rw [Rat.mul_assoc, q_div_mul_cancel _ _ hj0]
          rw [sumFin_congr _ _ h1, sumFin_mul_right] at hlast
          have h2 := congrArg (fun t => (t - sumFin m (fun k => c (finSkip j0 k) * α k) * piv) / piv) hlast
          rw [q_add_sub_cancel] at h2
          have h3 : c j0 * piv / piv = c j0 := by
            rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel piv hj0, q_mul_one]
          have h4 : (x last - sumFin m (fun k => c (finSkip j0 k) * α k) * piv) / piv =
              β - sumFin m (fun k => c (finSkip j0 k) * α k) := by
            rw [Rat.div_def, q_sub_mul, ← Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel piv hj0, q_mul_one]
          rw [h3, h4] at h2
          exact h2
        have hi := hc ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        rw [sumFin_split_at j0, hcj0] at hi
        have hexp : sumFin m (fun k => c (finSkip j0 k) * (v (finSkip j0 k) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ -
            α k * v j0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
            sumFin m (fun k => c (finSkip j0 k) * v (finSkip j0 k) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) -
            (sumFin m (fun k => c (finSkip j0 k) * α k)) * v j0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
          rw [← sumFin_mul_right, ← sumFin_sub]
          apply sumFin_congr; intro k; rw [q_mul_sub, Rat.mul_assoc]
        rw [hexp]
        rw [q_sub_mul] at hi
        have hsub := congrArg (fun t => t - β * v j0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hi
        rw [Rat.sub_eq_add_neg (β * _), Rat.add_assoc, Rat.add_comm (β * _),
            q_add_sub_cancel, Rat.add_comm, ← Rat.sub_eq_add_neg] at hsub
        exact hsub
      have hne := solveSpan_complete n m w y hwy
      change (match solveSpan n m w y with
        | none => none
        | some d => some (fun j =>
          if hj : j = j0 then β - sumFin m (fun k => d k * α k)
          else if hlt : j.val < j0.val then d ⟨j.val, by omega⟩
          else d ⟨j.val - 1, by have hne' : j.val ≠ j0.val := fun h => hj (Fin.ext h); omega⟩)) ≠ none
      cases hs : solveSpan n m w y with
      | none => exact False.elim (hne hs)
      | some _ => simp

def decInSpan {n m : Nat} (v : Fin m → Fin n → Rat) (x : Fin n → Rat) : Decidable (inSpan v x) :=
  match h : solveSpan n m v x with
  | some c => isTrue ⟨c, solveSpan_sound n m v x c h⟩
  | none => isFalse (fun hsp => solveSpan_complete n m v x hsp h)

theorem not_all_basis_inSpan {m : Nat} (hm : m < 5) (v : Fin m → V5) :
    ∃ k : Fin 5, ¬ inSpan v (vBasis k) := by
  haveI : ∀ k : Fin 5, Decidable (inSpan v (vBasis k)) := fun k => decInSpan v (vBasis k)
  by_cases h0 : ¬ inSpan v (vBasis 0)
  · exact ⟨0, h0⟩
  · by_cases h1 : ¬ inSpan v (vBasis 1)
    · exact ⟨1, h1⟩
    · by_cases h2 : ¬ inSpan v (vBasis 2)
      · exact ⟨2, h2⟩
      · by_cases h3 : ¬ inSpan v (vBasis 3)
        · exact ⟨3, h3⟩
        · by_cases h4 : ¬ inSpan v (vBasis 4)
          · exact ⟨4, h4⟩
          · exfalso
            have hall : ∀ k : Fin 5, inSpan v (vBasis k) := by
              intro k
              match k with
              | ⟨0, _⟩ => exact Decidable.of_not_not h0
              | ⟨1, _⟩ => exact Decidable.of_not_not h1
              | ⟨2, _⟩ => exact Decidable.of_not_not h2
              | ⟨3, _⟩ => exact Decidable.of_not_not h3
              | ⟨4, _⟩ => exact Decidable.of_not_not h4
            rcases fin_choice (m + 1) (fun j (c : Fin m → Rat) => ∀ i : Fin 5, sumFin m (fun r => c r * v r i) = vBasis ⟨j.val, by omega⟩ i)
              (fun j => hall ⟨j.val, by omega⟩) with ⟨M, hM⟩
            rcases linDep_of_gt m M with ⟨d, ⟨j0, hj0⟩, hd⟩
            -- ∑ j, d j * vBasis j = ∑ r, (∑ j, d j * M j r) * v r = 0
            have hzero : sumFin (m + 1) (fun j => d j * vBasis ⟨j.val, by omega⟩ ⟨j0.val, by omega⟩) = 0 := by
              have h1 : ∀ j : Fin (m + 1),
                  d j * vBasis ⟨j.val, by omega⟩ ⟨j0.val, by omega⟩ =
                  sumFin m (fun r => d j * M j r * v r ⟨j0.val, by omega⟩) := by
                intro j
                rw [← hM j ⟨j0.val, by omega⟩, ← sumFin_mul_left]
                apply sumFin_congr; intro r; rw [Rat.mul_assoc]
              rw [sumFin_congr _ _ h1, sumFin_swap]
              exact sumFin_zero m _ (fun r => by
                rw [sumFin_mul_right, hd r, Rat.zero_mul])
            rw [sumFin_single _ j0 (fun j hj => by
              simp only [vBasis]
              have hne : (⟨j0.val, by omega⟩ : Fin 5) ≠ ⟨j.val, by omega⟩ := by
                intro heq; apply hj; exact Fin.ext (congrArg Fin.val heq).symm
              simp [hne, q_mul_zero])] at hzero
            simp only [vBasis, ↓reduceIte, q_mul_one] at hzero
            exact hj0 hzero

end MO209528Proof

/-! ### Part 4b: Center Codimension Lemma, Quadratic Splitting of `Omega`, and Block Dimensions -/

namespace MO209528Proof

open OMA.S_mo_209528

theorem vComm_of_central (R : FusionRing 5) {z x : V5}
    (hz : ∀ y, vMul R z y = vMul R y z) : vComm R z x = vZero := by
  simp only [vComm, hz x, vSub_self]

theorem vMul_linear_comb (R : FusionRing 5) {m : Nat} (c : Fin m → Rat) (v : Fin m → V5) (w : V5) :
    vMul R (fun i => sumFin m (fun j => c j * v j i)) w =
    fun k => sumFin m (fun j => c j * vMul R (v j) w k) := by
  funext k
  simp only [vMul]
  have h1 : ∀ i : Fin 5,
      sumFin 5 (fun j => sumFin m (fun r => c r * v r i) * w j * (R.N i j k : Rat)) =
      sumFin m (fun r => sumFin 5 (fun j => c r * (v r i * w j * (R.N i j k : Rat)))) := by
    intro i
    have h2 : ∀ j : Fin 5,
        sumFin m (fun r => c r * v r i) * w j * (R.N i j k : Rat) =
        sumFin m (fun r => c r * (v r i * w j * (R.N i j k : Rat))) := by
      intro j
      rw [← sumFin_mul_right, ← sumFin_mul_right]
      apply sumFin_congr; intro r
      rw [Rat.mul_assoc, Rat.mul_assoc, ← Rat.mul_assoc (v r i) (w j)]
    rw [sumFin_congr _ _ h2, sumFin_swap]
  rw [sumFin_congr _ _ h1, sumFin_swap]
  apply sumFin_congr; intro r
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro i
  rw [sumFin_mul_left]

theorem vMul_linear_comb_right (R : FusionRing 5) {m : Nat} (w : V5) (c : Fin m → Rat) (v : Fin m → V5) :
    vMul R w (fun i => sumFin m (fun j => c j * v j i)) =
    fun k => sumFin m (fun j => c j * vMul R w (v j) k) := by
  funext k
  simp only [vMul]
  have h1 : ∀ i : Fin 5,
      sumFin 5 (fun j => w i * sumFin m (fun r => c r * v r j) * (R.N i j k : Rat)) =
      sumFin m (fun r => sumFin 5 (fun j => c r * (w i * v r j * (R.N i j k : Rat)))) := by
    intro i
    have h2 : ∀ j : Fin 5,
        w i * sumFin m (fun r => c r * v r j) * (R.N i j k : Rat) =
        sumFin m (fun r => c r * (w i * v r j * (R.N i j k : Rat))) := by
      intro j
      rw [← sumFin_mul_left, ← sumFin_mul_right]
      apply sumFin_congr; intro r
      rw [← Rat.mul_assoc (w i) (c r) (v r j), Rat.mul_comm (w i) (c r),
          Rat.mul_assoc (c r) (w i) (v r j), Rat.mul_assoc (c r)]
    rw [sumFin_congr _ _ h2, sumFin_swap]
  rw [sumFin_congr _ _ h1, sumFin_swap]
  apply sumFin_congr; intro r
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro i
  rw [sumFin_mul_left]

/-- Key 10-line commutativity lemma: in any self-dual central idempotent block `B = e * V5`,
if every element of `B` lies in `Z(B) + Q*u + Q*v`, then `B` is commutative. -/
theorem ideal_comm_of_center_codim_le_2 (R : FusionRing 5) (e : V5)
    (he_idemp : vMul R e e = e) (he_star : vStar R e = e)
    (he_cent : ∀ x, vMul R e x = vMul R x e)
    (u v : V5) (hu : vMul R e u = u) (hv : vMul R e v = v)
    (hspan : ∀ x, vMul R e x = x →
      ∃ z : V5, ∃ α β : Rat,
        (vMul R e z = z) ∧
        (∀ y, vMul R e y = y → vMul R z y = vMul R y z) ∧
        x = vAdd z (vAdd (vSmul α u) (vSmul β v))) :
    ∀ x y, vMul R e x = x → vMul R e y = y → vMul R x y = vMul R y x := by
  let w := vComm R u v
  have hw_e : vMul R e w = w := by
    simp only [w, vComm, vMul_sub, ← vMul_assoc, hu, hv]
  have hcomm_prop : ∀ x y, vMul R e x = x → vMul R e y = y →
      ∃ γ : Rat, vComm R x y = vSmul γ w := by
    intro x y hx hy
    rcases hspan x hx with ⟨zx, αx, βx, _, hzx, rfl⟩
    rcases hspan y hy with ⟨zy, αy, βy, _, hzy, rfl⟩
    refine ⟨αx * βy - βx * αy, ?_⟩
    -- Even cleaner: check coordinate-by-coordinate after expanding!
    have hcomm_add_l : ∀ a b c : V5, vComm R (vAdd a b) c = vAdd (vComm R a c) (vComm R b c) := by
      intro a b c; funext k; simp only [vComm, vAdd_mul, vMul_add, vAdd, vSub]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      rw [Rat.add_assoc, ← Rat.add_assoc (vMul R b c k), Rat.add_comm (vMul R b c k),
          Rat.add_assoc, ← Rat.add_assoc]
    have hcomm_add_r : ∀ a b c : V5, vComm R a (vAdd b c) = vAdd (vComm R a b) (vComm R a c) := by
      intro a b c; funext k; simp only [vComm, vAdd_mul, vMul_add, vAdd, vSub]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      rw [Rat.add_assoc, ← Rat.add_assoc (vMul R a c k), Rat.add_comm (vMul R a c k),
          Rat.add_assoc, ← Rat.add_assoc]
    have hcomm_smul_l : ∀ (c : Rat) (a b : V5), vComm R (vSmul c a) b = vSmul c (vComm R a b) := by
      intro c a b; funext k; simp only [vComm, vSmul_mul, vMul_smul, vSmul, vSub, q_mul_sub]
    have hcomm_smul_r : ∀ (c : Rat) (a b : V5), vComm R a (vSmul c b) = vSmul c (vComm R a b) := by
      intro c a b; funext k; simp only [vComm, vSmul_mul, vMul_smul, vSmul, vSub, q_mul_sub]
    have hcomm_self : ∀ a : V5, vComm R a a = vZero := by
      intro a; simp only [vComm, vSub_self]
    have hcomm_anti : ∀ a b : V5, vComm R b a = vNeg (vComm R a b) := by
      intro a b; funext k; simp only [vComm, vNeg, vSub, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
    have hzx0 : vComm R zx (vAdd zy (vAdd (vSmul αy u) (vSmul βy v))) = vZero := by
      simp only [vComm, hzx _ hy, vSub_self]
    have hzy_u : vComm R u zy = vZero := by
      simp only [vComm, (hzy u hu).symm, vSub_self]
    have hzy_v : vComm R v zy = vZero := by
      simp only [vComm, (hzy v hv).symm, vSub_self]
    rw [hcomm_add_l, hzx0, vZero_add, hcomm_add_l, hcomm_add_r, hcomm_add_r,
        hcomm_add_r, hcomm_add_r, hcomm_smul_l, hcomm_smul_l, hcomm_smul_l, hcomm_smul_l,
        hcomm_smul_l, hcomm_smul_l, hcomm_smul_r, hcomm_smul_r, hcomm_smul_r, hcomm_smul_r,
        hzy_u, hzy_v, hcomm_self u, hcomm_self v, hcomm_anti u v]
    funext k
    simp only [vAdd, vSmul, vNeg, vZero, w]
    rw [q_mul_zero, q_mul_zero, q_mul_zero, q_mul_zero, q_mul_zero, q_mul_zero,
        Rat.zero_add, Rat.zero_add, Rat.zero_add, q_add_zero,
        Rat.mul_neg, Rat.mul_neg, ← Rat.mul_assoc, ← Rat.mul_assoc,
        ← Rat.sub_eq_add_neg, q_sub_mul]
  by_cases hw0 : w = vZero
  · intro x y hx hy
    rcases hcomm_prop x y hx hy with ⟨γ, hγ⟩
    apply vSub_eq_zero
    change vComm R x y = vZero
    rw [hγ, hw0]
    funext k; simp [vSmul, vZero, q_mul_zero]
  · -- w ≠ 0: build central hyperplane H = {h ∈ B | tau(h * w) = 0}
    let w0 := vStar R w
    let c := vTau R (vMul R w0 w)
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hw0
      apply vTau_mul_star_eq_zero R
      rw [vTau_mul_comm]; exact hc0
    have hw0_e : vMul R e w0 = w0 := by
      have h1 := congrArg (vStar R) hw_e
      rw [vStar_mul, he_star] at h1
      rw [he_cent]; exact h1
    -- Show every x ∈ B decomposes as h + δ • w0 with h central in B
    have hdecomp : ∀ x, vMul R e x = x →
        ∃ h : V5, ∃ δ : Rat,
          (∀ y, vMul R e y = y → vMul R h y = vMul R y h) ∧
          x = vAdd h (vSmul δ w0) := by
      intro x hx
      let δ := vTau R (vMul R x w) / c
      let h := vSub x (vSmul δ w0)
      have hh_e : vMul R e h = h := by
        simp only [h, vMul_sub, vMul_smul, hx, hw0_e]
      have hh_orth : vTau R (vMul R h w) = 0 := by
        simp only [h, vSub_mul, vSmul_mul, vTau, vSub, vSmul]
        change vTau R (vMul R x w) - δ * c = 0
        simp only [δ]
        rw [q_div_mul_cancel _ _ hc_ne, q_sub_self]
      have hh_cent : ∀ y, vMul R e y = y → vMul R h y = vMul R y h := by
        intro y hy
        apply vSub_eq_zero
        apply vTau_mul_eq_zero_imp R
        intro t
        have hte : vMul R e (vMul R e t) = vMul R e t := by rw [← vMul_assoc, he_idemp]
        have hstep1 : vTau R (vMul R (vComm R h y) t) = vTau R (vMul R (vComm R h y) (vMul R e t)) := by
          have hhy_e : vMul R (vComm R h y) e = vComm R h y := by
            simp only [vComm, vSub_mul]
            rw [vMul_assoc, ← he_cent, hy, vMul_assoc, ← he_cent, hh_e]
          rw [← vMul_assoc, hhy_e]
        change vTau R (vMul R (vComm R h y) t) = 0
        rw [hstep1, vTau_comm_adj]
        rcases hcomm_prop y (vMul R e t) hy hte with ⟨γ, hγ⟩
        rw [hγ, vMul_smul]
        change γ * vTau R (vMul R h w) = 0
        rw [hh_orth, q_mul_zero]
      refine ⟨h, δ, hh_cent, ?_⟩
      funext k; simp only [h, vAdd, vSub, vSmul, q_sub_add_cancel]
    intro x y hx hy
    rcases hdecomp x hx with ⟨hx0, δx, hcx, rfl⟩
    rcases hdecomp y hy with ⟨hy0, δy, hcy, rfl⟩
    have hhx_e : vMul R e hx0 = hx0 := by
      have := hx
      simp only [vMul_add, vMul_smul, hw0_e] at this
      funext k
      have hk := congrFun this k
      simp only [vAdd] at hk
      have hsub := congrArg (fun t => t - vSmul δx w0 k) hk
      rw [q_add_sub_cancel, q_add_sub_cancel] at hsub
      exact hsub
    have hhy_e : vMul R e hy0 = hy0 := by
      have := hy
      simp only [vMul_add, vMul_smul, hw0_e] at this
      funext k
      have hk := congrFun this k
      simp only [vAdd] at hk
      have hsub := congrArg (fun t => t - vSmul δy w0 k) hk
      rw [q_add_sub_cancel, q_add_sub_cancel] at hsub
      exact hsub
    simp only [vAdd_mul, vMul_add, vSmul_mul, vMul_smul]
    rw [hcx hy0 hhy_e, hcx w0 hw0_e, (hcy w0 hw0_e).symm]
    funext k; simp only [vAdd, vSmul, Rat.mul_add]
    rw [← Rat.mul_assoc δy δx, Rat.mul_comm δy δx, Rat.mul_assoc δx δy]
    rw [Rat.add_assoc (vMul R hy0 hx0 k), Rat.add_assoc (vMul R hy0 hx0 k),
        ← Rat.add_assoc (δx * vMul R hy0 w0 k), Rat.add_comm (δx * vMul R hy0 w0 k) (δy * vMul R w0 hx0 k),
        Rat.add_assoc (δy * vMul R w0 hx0 k)]

/-- No involution on `Fin 5` can be fixed-point-free (5 is odd). -/
theorem no_fpf_involution_fin5 (f : Fin 5 → Fin 5)
    (hinv : ∀ y, f (f y) = y) (hfix : ∀ y, f y ≠ y) : False := by
  have hmem : ∀ z : Fin 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by
    intro z; match z with
    | ⟨0,_⟩ => simp | ⟨1,_⟩ => simp | ⟨2,_⟩ => simp | ⟨3,_⟩ => simp | ⟨4,_⟩ => simp
  have hfinj : ∀ a b, f a = f b → a = b := by
    intro a b h; have := congrArg f h; rw [hinv, hinv] at this; exact this
  have hno3 : ∀ (a b c : Fin 5), a ≠ b → a ≠ c → b ≠ c →
      (f a = a ∨ f a = b ∨ f a = c) → (f b = a ∨ f b = b ∨ f b = c) → (f c = a ∨ f c = b ∨ f c = c) →
      False := by
    intro a b c hab hac hbc ha hb hc
    rcases ha with ha | ha | ha
    · exact hfix a ha
    · have hba : f b = a := by rw [← ha]; exact hinv a
      rcases hc with hc | hc | hc
      · exact hbc (ha.symm.trans (by rw [← hc]; exact hinv c))
      · exact hac (hba.symm.trans (by rw [← hc]; exact hinv c))
      · exact hfix c hc
    · have hca : f c = a := by rw [← ha]; exact hinv a
      rcases hb with hb | hb | hb
      · exact hbc ((by rw [← hb]; exact hinv b : f a = b).symm.trans ha)
      · exact hfix b hb
      · exact hab (hca.symm.trans (by rw [← hb]; exact hinv b))
  have hclo : ∀ (p q a b c : Fin 5), f p = q → f q = p →
      (∀ z : Fin 5, z = p ∨ z = q ∨ z = a ∨ z = b ∨ z = c) →
      ∀ y, y ≠ p → y ≠ q → f y = a ∨ f y = b ∨ f y = c := by
    intro p q a b c hpq hqp hcov y hyp hyq
    rcases hcov (f y) with h | h | h | h | h
    · exact False.elim (hyq (hfinj y q (h.trans hqp.symm)))
    · exact False.elim (hyp (hfinj y p (h.trans hpq.symm)))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases hmem (f 0) with h | h | h | h | h
  · exact hfix 0 h
  · have h10 : f 1 = 0 := by rw [← h]; exact hinv 0
    exact hno3 2 3 4 (by decide) (by decide) (by decide)
      (hclo 0 1 2 3 4 h h10 hmem 2 (by decide) (by decide))
      (hclo 0 1 2 3 4 h h10 hmem 3 (by decide) (by decide))
      (hclo 0 1 2 3 4 h h10 hmem 4 (by decide) (by decide))
  · have h20 : f 2 = 0 := by rw [← h]; exact hinv 0
    exact hno3 1 3 4 (by decide) (by decide) (by decide)
      (hclo 0 2 1 3 4 h h20 (fun z => by rcases hmem z with rfl|rfl|rfl|rfl|rfl <;> simp) 1 (by decide) (by decide))
      (hclo 0 2 1 3 4 h h20 (fun z => by rcases hmem z with rfl|rfl|rfl|rfl|rfl <;> simp) 3 (by decide) (by decide))
      (hclo 0 2 1 3 4 h h20 (fun z => by rcases hmem z with rfl|rfl|rfl|rfl|rfl <;> simp) 4 (by decide) (by decide))
  · have h30 : f 3 = 0 := by rw [← h]; exact hinv 0
    exact hno3 1 2 4 (by decide) (by decide) (by decide)
      (hclo 0 3 1 2 4 h h30 (fun z => by rcases hmem z with rfl|rfl|rfl|rfl|rfl <;> simp) 1 (by decide) (by decide))
      (hclo 0 3 1 2 4 h h30 (fun z => by rcases hmem z with rfl|rfl|rfl|rfl|rfl <;> simp) 2 (by decide) (by decide))
      (hclo 0 3 1 2 4 h h30 (fun z => by rcases hmem z with rfl|rfl|rfl|rfl|rfl <;> simp) 4 (by decide) (by decide))
  · have h40 : f 4 = 0 := by rw [← h]; exact hinv 0
    exact hno3 1 2 3 (by decide) (by decide) (by decide)
      (hclo 0 4 1 2 3 h h40 (fun z => by rcases hmem z with rfl|rfl|rfl|rfl|rfl <;> simp) 1 (by decide) (by decide))
      (hclo 0 4 1 2 3 h h40 (fun z => by rcases hmem z with rfl|rfl|rfl|rfl|rfl <;> simp) 2 (by decide) (by decide))
      (hclo 0 4 1 2 3 h h40 (fun z => by rcases hmem z with rfl|rfl|rfl|rfl|rfl <;> simp) 3 (by decide) (by decide))

/-- Every group of order 5 is abelian (cyclic). -/
theorem pigeonhole_fin : ∀ (n : Nat) (f : Fin (n + 1) → Fin n),
    ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, by decide⟩)
  | n + 1, f => by
    cases h1 : findFin (fun i : Fin (n + 2) => decide (f i = Fin.last n)) with
    | none =>
      let g : Fin (n + 1) → Fin n := fun i =>
        ⟨(f i.castSucc).val, by
          have hne : f i.castSucc ≠ Fin.last n := by
            intro heq
            have hspec := findFin_none h1 i.castSucc
            simp [heq] at hspec
          have hlt := (f i.castSucc).isLt
          have hval : (f i.castSucc).val ≠ n := fun hv => hne (Fin.ext hv)
          omega⟩
      rcases pigeonhole_fin n g with ⟨i, j, hij, hfg⟩
      refine ⟨i.castSucc, j.castSucc, fun h => hij (Fin.ext (by have := congrArg Fin.val h; exact this)), ?_⟩
      exact Fin.ext (by have := congrArg Fin.val hfg; exact this)
    | some i0 =>
      have hi0 : f i0 = Fin.last n := of_decide_eq_true (findFin_some h1)
      cases h2 : findFin (fun j : Fin (n + 1) => decide (f (finSkip i0 j) = Fin.last n)) with
      | some j0 =>
        have hj0 : f (finSkip i0 j0) = Fin.last n := of_decide_eq_true (findFin_some h2)
        exact ⟨i0, finSkip i0 j0, (finSkip_ne i0 j0).symm, hi0.trans hj0.symm⟩
      | none =>
        let g : Fin (n + 1) → Fin n := fun j =>
          ⟨(f (finSkip i0 j)).val, by
            have hne : f (finSkip i0 j) ≠ Fin.last n := by
              intro heq
              have hspec := findFin_none h2 j
              simp [heq] at hspec
            have hlt := (f (finSkip i0 j)).isLt
            have hval : (f (finSkip i0 j)).val ≠ n := fun hv => hne (Fin.ext hv)
            omega⟩
        rcases pigeonhole_fin n g with ⟨i, j, hij, hfg⟩
        refine ⟨finSkip i0 i, finSkip i0 j, fun h => hij (finSkip_inj i0 h), ?_⟩
        exact Fin.ext (by have := congrArg Fin.val hfg; exact this)

def gpow (e : Fin 5) (m : Fin 5 → Fin 5 → Fin 5) (x : Fin 5) : Nat → Fin 5
  | 0 => e
  | k + 1 => m x (gpow e m x k)

theorem group5_comm (e : Fin 5) (m : Fin 5 → Fin 5 → Fin 5) (inv : Fin 5 → Fin 5)
    (hm_assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (hm_one_l : ∀ a, m e a = a) (hm_one_r : ∀ a, m a e = a)
    (hm_inv_l : ∀ a, m (inv a) a = e) (hm_inv_r : ∀ a, m a (inv a) = e) :
    ∀ a b, m a b = m b a := by
  have hm_cancel_l : ∀ a b c, m a b = m a c → b = c := by
    intro a b c h
    have h1 := congrArg (m (inv a)) h
    rw [← hm_assoc, ← hm_assoc, hm_inv_l, hm_one_l, hm_one_l] at h1
    exact h1
  have hno_ord2 : ∀ g : Fin 5, g ≠ e → m g g ≠ e := by
    intro g hg hgg
    apply no_fpf_involution_fin5 (fun y => m y g)
    · intro y; rw [hm_assoc, hgg, hm_one_r]
    · intro y hy; exact hg (hm_cancel_l y g e (by rw [hm_one_r]; exact hy))
  have hx_ex : ∃ x : Fin 5, x ≠ e := by
    by_cases h0 : (0 : Fin 5) ≠ e
    · exact ⟨0, h0⟩
    · exact ⟨1, fun h => h0 (by rw [← h]; decide)⟩
  rcases hx_ex with ⟨x, hx⟩
  let pow := gpow e m x
  have hpow0 : pow 0 = e := rfl
  have hpow1 : pow 1 = x := hm_one_r x
  have hpow_add : ∀ a b, m (pow a) (pow b) = pow (a + b) := by
    intro a b
    induction a with
    | zero =>
      change m e (pow b) = pow (0 + b)
      rw [hm_one_l, Nat.zero_add]
    | succ a ih =>
      have hsucc : a + 1 + b = (a + b) + 1 := by omega
      rw [hsucc]
      change m (m x (pow a)) (pow b) = m x (pow (a + b))
      rw [hm_assoc, ih]
  have hx2 : pow 2 ≠ e := by
    have : pow 2 = m x x := by change m x (m x e) = m x x; rw [hm_one_r]
    rw [this]; exact hno_ord2 x hx
  have hx4 : pow 4 ≠ e := by
    intro h4
    exact hno_ord2 (pow 2) hx2 (by rw [hpow_add]; exact h4)
  have hx3 : pow 3 ≠ e := by
    intro h3
    have hy_ex : ∃ y : Fin 5, y ≠ pow 0 ∧ y ≠ pow 1 ∧ y ≠ pow 2 := by
      cases hf : findFin (fun y : Fin 5 => decide (y ≠ pow 0 ∧ y ≠ pow 1 ∧ y ≠ pow 2)) with
      | some y =>
        exact ⟨y, of_decide_eq_true (findFin_some hf)⟩
      | none =>
        exfalso
        let g : Fin 4 → Fin 3 := fun i =>
          if (⟨i.val, by omega⟩ : Fin 5) = pow 0 then 0
          else if (⟨i.val, by omega⟩ : Fin 5) = pow 1 then 1
          else 2
        rcases pigeonhole_fin 3 g with ⟨i, j, hij, hfg⟩
        have hmem : ∀ z : Fin 5, z = pow 0 ∨ z = pow 1 ∨ z = pow 2 := by
          intro z
          have hspec := findFin_none hf z
          by_cases c0 : z = pow 0
          · exact Or.inl c0
          · by_cases c1 : z = pow 1
            · exact Or.inr (Or.inl c1)
            · by_cases c2 : z = pow 2
              · exact Or.inr (Or.inr c2)
              · exfalso; simp [c0, c1, c2] at hspec
        have hsame : (⟨i.val, by omega⟩ : Fin 5) = ⟨j.val, by omega⟩ := by
          dsimp [g] at hfg
          by_cases hi0 : (⟨i.val, by omega⟩ : Fin 5) = pow 0
          · by_cases hj0 : (⟨j.val, by omega⟩ : Fin 5) = pow 0
            · rw [hi0, hj0]
            · simp [hi0, hj0] at hfg; split at hfg <;> simp at hfg
          · by_cases hj0 : (⟨j.val, by omega⟩ : Fin 5) = pow 0
            · simp [hi0, hj0] at hfg; split at hfg <;> simp at hfg
            · by_cases hi1 : (⟨i.val, by omega⟩ : Fin 5) = pow 1
              · by_cases hj1 : (⟨j.val, by omega⟩ : Fin 5) = pow 1
                · rw [hi1, hj1]
                · simp [hi0, hj0, hi1, hj1] at hfg; split at hfg <;> simp at hfg
              · by_cases hj1 : (⟨j.val, by omega⟩ : Fin 5) = pow 1
                · simp [hi0, hj0, hi1, hj1] at hfg; split at hfg <;> simp at hfg
                · have hi2 : (⟨i.val, by omega⟩ : Fin 5) = pow 2 := by
                    rcases hmem ⟨i.val, by omega⟩ with h | h | h
                    · exact absurd h hi0
                    · exact absurd h hi1
                    · exact h
                  have hj2 : (⟨j.val, by omega⟩ : Fin 5) = pow 2 := by
                    rcases hmem ⟨j.val, by omega⟩ with h | h | h
                    · exact absurd h hj0
                    · exact absurd h hj1
                    · exact h
                  rw [hi2, hj2]
        exact hij (Fin.ext (by have := congrArg Fin.val hsame; exact this))
    rcases hy_ex with ⟨y, hy0, hy1, hy2⟩
    have hdisj : ∀ (a b : Nat), a < 3 → b < 3 → m y (pow a) ≠ pow b := by
      intro a b ha hb heq
      have h1 := congrArg (fun t => m t (pow (3 - a))) heq
      rw [hm_assoc, hpow_add, hpow_add] at h1
      have ha3 : a + (3 - a) = 3 := by omega
      rw [ha3, h3, hm_one_r] at h1
      have hmod : ∀ n : Nat, pow (n + 3) = pow n := by
        intro n; rw [← hpow_add, h3, hm_one_r]
      have hcase : b + (3 - a) = 0 ∨ b + (3 - a) = 1 ∨ b + (3 - a) = 2 ∨
                   b + (3 - a) = 3 ∨ b + (3 - a) = 4 ∨ b + (3 - a) = 5 := by omega
      rcases hcase with h | h | h | h | h | h
      · rw [h] at h1; exact hy0 h1
      · rw [h] at h1; exact hy1 h1
      · rw [h] at h1; exact hy2 h1
      · rw [h, h3] at h1; exact hy0 h1
      · rw [h, hmod 1] at h1; exact hy1 h1
      · rw [h, hmod 2] at h1; exact hy2 h1
    have hp_ne : ∀ a b : Nat, a < 3 → b < 3 → a ≠ b → pow a ≠ pow b := by
      intro a b ha hb hab
      have hp01 : pow 0 ≠ pow 1 := by rw [hpow0, hpow1]; exact hx.symm
      have hp02 : pow 0 ≠ pow 2 := by rw [hpow0]; exact hx2.symm
      have hp12 : pow 1 ≠ pow 2 := fun h => hp01 (hm_cancel_l x (pow 0) (pow 1) h)
      have hcase : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨
                   (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp01
      · exact hp01.symm
      · exact hp02
      · exact hp02.symm
      · exact hp12
      · exact hp12.symm
    let f6 : Fin 6 → Fin 5 := fun k =>
      if k.val < 3 then pow k.val else m y (pow (k.val - 3))
    rcases pigeonhole_fin 5 f6 with ⟨i, j, hij, hfeq⟩
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    dsimp [f6] at hfeq
    split at hfeq <;> split at hfeq
    · rename_i hi hj; exact hp_ne i.val j.val hi hj hne hfeq
    · rename_i hi hj; exact hdisj (j.val - 3) i.val (by omega) hi hfeq.symm
    · rename_i hi hj; exact hdisj (i.val - 3) j.val (by omega) hj hfeq
    · rename_i hi hj
      exact hp_ne (i.val - 3) (j.val - 3) (by omega) (by omega) (by omega) (hm_cancel_l y _ _ hfeq)
  have hpow_ne : ∀ a b : Nat, a < b → b < 5 → pow a ≠ pow b := by
    intro a b hab hb heq
    have hdiff : pow (b - a) = e := by
      have h1 : m (pow a) (pow (b - a)) = m (pow a) e := by
        rw [hpow_add, hm_one_r]
        have : a + (b - a) = b := by omega
        rw [this]; exact heq.symm
      exact hm_cancel_l (pow a) (pow (b - a)) e h1
    have hd : b - a = 1 ∨ b - a = 2 ∨ b - a = 3 ∨ b - a = 4 := by omega
    rcases hd with h | h | h | h
    · rw [h, hpow1] at hdiff; exact hx hdiff
    · rw [h] at hdiff; exact hx2 hdiff
    · rw [h] at hdiff; exact hx3 hdiff
    · rw [h] at hdiff; exact hx4 hdiff
  have hsurj : ∀ z : Fin 5, ∃ k : Nat, pow k = z := by
    intro z
    cases hf : findFin (fun k : Fin 5 => decide (pow k.val = z)) with
    | some k => exact ⟨k.val, of_decide_eq_true (findFin_some hf)⟩
    | none =>
      exfalso
      let f6 : Fin 6 → Fin 5 := fun k =>
        if h : k.val < 5 then pow k.val else z
      rcases pigeonhole_fin 5 f6 with ⟨i, j, hij, hfeq⟩
      have hne_z : ∀ k : Fin 5, pow k.val ≠ z := by
        intro k heq
        have hspec := findFin_none hf k
        simp [heq] at hspec
      dsimp [f6] at hfeq
      split at hfeq <;> split at hfeq
      · rename_i hi hj
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        by_cases hlt : i.val < j.val
        · exact hpow_ne i.val j.val hlt hj hfeq
        · exact hpow_ne j.val i.val (by omega) hi hfeq.symm
      · rename_i hi _; exact hne_z ⟨i.val, hi⟩ hfeq
      · rename_i _ hj; exact hne_z ⟨j.val, hj⟩ hfeq.symm
      · exact hij (Fin.ext (by omega))
  intro a b
  rcases hsurj a with ⟨ka, rfl⟩
  rcases hsurj b with ⟨kb, rfl⟩
  rw [hpow_add, hpow_add, Nat.add_comm]

/-- If `Omega = 5 • 1`, then `R` is a group ring of a group of order 5, hence commutative. -/
theorem comm_of_omega_eq_5_one (R : FusionRing 5) (hOm : vOmega R = vSmul 5 (vOne R)) :
    IsCommutative R := by
  have hdd : ∀ i k : Fin 5, k ≠ R.unit → R.N i (R.dual i) k = 0 := by
    intro i k hk
    have hOmk := congrFun hOm k
    simp only [vOmega, vSmul, vOne, vBasis, hk, ↓reduceIte, q_mul_zero] at hOmk
    have hall := sumFin_eq_zero_of_nonneg (fun j => (R.N j (R.dual j) k : Rat))
      (fun j => Rat.natCast_le_natCast.mpr (Nat.zero_le _)) hOmk i
    have hnat : ((R.N i (R.dual i) k : Int) : Rat) = ((0 : Int) : Rat) := hall
    have hint := Rat.intCast_inj.mp hnat
    omega
  have hsum_sq : ∀ i j : Fin 5, sumFin 5 (fun k => (R.N i j k : Rat) * (R.N i j k : Rat)) = 1 := by
    intro i j
    have h1 := vTau_mul_star R (vMul R (vBasis i) (vBasis j))
    have h2 : sumFin 5 (fun k => (R.N i j k : Rat) * (R.N i j k : Rat)) =
        sumFin 5 (fun k => vMul R (vBasis i) (vBasis j) k * vMul R (vBasis i) (vBasis j) k) := by
      rw [vMul_basis]
    rw [h2, ← h1, vStar_mul]
    have hsb : ∀ a : Fin 5, vStar R (vBasis a) = vBasis (R.dual a) := by
      intro a; funext k; simp only [vStar, vBasis]
      by_cases hk : k = R.dual a
      · subst hk; simp [R.dual_dual]
      · have hne : R.dual k ≠ a := by
          intro h; apply hk; have := congrArg R.dual h; rw [R.dual_dual] at this; exact this
        simp [hk, hne]
    rw [hsb i, hsb j, vMul_assoc, ← vMul_assoc R (vBasis j)]
    have hbb : ∀ a : Fin 5, vMul R (vBasis a) (vBasis (R.dual a)) = vOne R := by
      intro a; rw [vMul_basis]; funext k; simp only [vOne, vBasis]
      by_cases hk : k = R.unit
      · subst hk; rw [R.dual_unit_coeff, R.dual_dual]; simp
      · rw [hdd a k hk]; simp [hk]
    rw [hbb j, vOne_mul, hbb i]
    simp [vTau, vOne, vBasis]
  have hmul_ex : ∀ i j : Fin 5, ∃ k : Fin 5, R.N i j k = 1 ∧ ∀ k', k' ≠ k → R.N i j k' = 0 := by
    intro i j
    have hsq_nat : finSum 5 (fun k => R.N i j k * R.N i j k) = 1 := by
      have hq := hsum_sq i j
      have hc := finSum_natCast (fun k : Fin 5 => R.N i j k * R.N i j k)
      simp only [Rat.natCast_mul] at hc
      rw [← hc] at hq
      have h1 : ((finSum 5 (fun k => R.N i j k * R.N i j k) : Int) : Rat) = ((1 : Int) : Rat) := hq
      have hint := Rat.intCast_inj.mp h1
      omega
    have hsq5 : R.N i j 0 * R.N i j 0 + R.N i j 1 * R.N i j 1 + R.N i j 2 * R.N i j 2 +
                R.N i j 3 * R.N i j 3 + R.N i j 4 * R.N i j 4 = 1 := by
      have h' : 0 + R.N i j 0 * R.N i j 0 + R.N i j 1 * R.N i j 1 + R.N i j 2 * R.N i j 2 +
                R.N i j 3 * R.N i j 3 + R.N i j 4 * R.N i j 4 = 1 := hsq_nat
      omega
    have hle : ∀ n : Nat, n * n ≤ 1 → n = 0 ∨ n = 1 := by
      intro n hn
      match n with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
      | k + 2 => exfalso; have : 2 * 2 ≤ (k + 2) * (k + 2) := Nat.mul_le_mul (by omega) (by omega); omega
    rcases hle (R.N i j 0) (by omega) with h0 | h0 <;>
    rcases hle (R.N i j 1) (by omega) with h1 | h1 <;>
    rcases hle (R.N i j 2) (by omega) with h2 | h2 <;>
    rcases hle (R.N i j 3) (by omega) with h3 | h3 <;>
    rcases hle (R.N i j 4) (by omega) with h4 | h4
    all_goals try (exfalso; rw [h0, h1, h2, h3, h4] at hsq5; omega)
    · exact ⟨4, h4, fun k' hk' => match k' with | ⟨0,_⟩ => h0 | ⟨1,_⟩ => h1 | ⟨2,_⟩ => h2 | ⟨3,_⟩ => h3 | ⟨4,_⟩ => absurd rfl hk'⟩
    · exact ⟨3, h3, fun k' hk' => match k' with | ⟨0,_⟩ => h0 | ⟨1,_⟩ => h1 | ⟨2,_⟩ => h2 | ⟨3,_⟩ => absurd rfl hk' | ⟨4,_⟩ => h4⟩
    · exact ⟨2, h2, fun k' hk' => match k' with | ⟨0,_⟩ => h0 | ⟨1,_⟩ => h1 | ⟨2,_⟩ => absurd rfl hk' | ⟨3,_⟩ => h3 | ⟨4,_⟩ => h4⟩
    · exact ⟨1, h1, fun k' hk' => match k' with | ⟨0,_⟩ => h0 | ⟨1,_⟩ => absurd rfl hk' | ⟨2,_⟩ => h2 | ⟨3,_⟩ => h3 | ⟨4,_⟩ => h4⟩
    · exact ⟨0, h0, fun k' hk' => match k' with | ⟨0,_⟩ => absurd rfl hk' | ⟨1,_⟩ => h1 | ⟨2,_⟩ => h2 | ⟨3,_⟩ => h3 | ⟨4,_⟩ => h4⟩
  have hex2 : ∀ i : Fin 5, ∃ row : Fin 5 → Fin 5, ∀ j : Fin 5, R.N i j (row j) = 1 ∧ ∀ k', k' ≠ row j → R.N i j k' = 0 :=
    fun i => fin_choice 5 (fun j k => R.N i j k = 1 ∧ ∀ k', k' ≠ k → R.N i j k' = 0) (fun j => hmul_ex i j)
  rcases fin_choice 5 _ hex2 with ⟨m, hm⟩
  have hm_eq : ∀ i j k, R.N i j k = if m i j = k then 1 else 0 := by
    intro i j k
    by_cases h : m i j = k
    · subst h; simp [(hm i j).1]
    · simp [h, (hm i j).2 k (Ne.symm h)]
  have hm_assoc : ∀ a b c, m (m a b) c = m a (m b c) := by
    intro a b c
    have hass := R.assoc a b c (m a (m b c))
    rw [finSum_single _ (m a b) (fun x hx => by rw [hm_eq a b x]; simp [Ne.symm hx])] at hass
    rw [finSum_single _ (m b c) (fun x hx => by rw [hm_eq b c x]; simp [Ne.symm hx])] at hass
    rw [hm_eq a b (m a b), hm_eq b c (m b c), hm_eq a (m b c) (m a (m b c)), hm_eq (m a b) c (m a (m b c))] at hass
    simp only [↓reduceIte, Nat.one_mul] at hass
    by_contra hne; simp [hne] at hass
  have hm_one_l : ∀ a, m R.unit a = a := by
    intro a; have h1 := (hm R.unit a).1; rw [R.unit_left] at h1
    by_contra hne; simp [Ne.symm hne] at h1
  have hm_one_r : ∀ a, m a R.unit = a := by
    intro a; have h1 := (hm a R.unit).1; rw [R.unit_right] at h1
    by_contra hne; simp [Ne.symm hne] at h1
  have hm_inv_r : ∀ a, m a (R.dual a) = R.unit := by
    intro a; have h1 := (hm a (R.dual a)).2 R.unit
    by_contra hne; have h0 := h1 (Ne.symm hne)
    rw [R.dual_unit_coeff, R.dual_dual] at h0; simp at h0
  have hm_inv_l : ∀ a, m (R.dual a) a = R.unit := by
    intro a; have := hm_inv_r (R.dual a); rw [R.dual_dual] at this; exact this
  have hcomm := group5_comm R.unit m R.dual hm_assoc hm_one_l hm_one_r hm_inv_l hm_inv_r
  intro i j k
  rw [hm_eq i j k, hm_eq j i k, hcomm i j]


-- ============================================================
-- Part 4c: Minimal polynomial of Omega, splitting over Rat, and 1 + 4 idempotent decomposition
-- ============================================================

theorem q_inv_mul_cancel {a : Rat} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  have := q_div_mul_cancel 1 a ha
  rw [Rat.div_def, Rat.one_mul] at this
  exact this

theorem q_mul_inv_cancel {a : Rat} (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  rw [Rat.mul_comm]; exact q_inv_mul_cancel ha

theorem q_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]

theorem q_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg]; simp [Rat.add_zero]

theorem q_zero_div (a : Rat) : 0 / a = 0 := by
  rw [Rat.div_def, Rat.zero_mul]

theorem q_add_sub_assoc (a b c : Rat) : a + b - c = a + (b - c) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc]

theorem vStar_one (R : FusionRing 5) : vStar R (vOne R) = vOne R := by
  funext k; simp only [vStar, vOne, vBasis]
  by_cases hk : k = R.unit
  · subst hk; simp [R.dual_unit]
  · have hne : R.dual k ≠ R.unit := by
      intro h; apply hk; have := congrArg R.dual h; rw [R.dual_dual, R.dual_unit] at this; exact this
    simp [hk, hne]

theorem vComm_eq_zero_imp_comm (R : FusionRing 5)
    (h : ∀ x y : V5, vMul R x y = vMul R y x) : IsCommutative R := by
  intro i j k
  have h1 := congrFun (h (vBasis i) (vBasis j)) k
  rw [vMul_basis, vMul_basis] at h1
  have h2 : ((R.N i j k : Int) : Rat) = ((R.N j i k : Int) : Rat) := h1
  have hint := Rat.intCast_inj.mp h2
  omega

theorem omega_not_scalar (R : FusionRing 5) (hnc : ¬ IsCommutative R) (c : Rat) :
    vOmega R ≠ vSmul c (vOne R) := by
  intro h
  have ht : vTau R (vOmega R) = vTau R (vSmul c (vOne R)) := congrArg (vTau R) h
  rw [vTau_Omega] at ht
  simp only [vTau, vSmul, vOne, vBasis, ↓reduceIte, Rat.mul_one] at ht
  rw [← ht] at h
  exact hnc (comm_of_omega_eq_5_one R h)

theorem indep_one_omega (R : FusionRing 5) (hnc : ¬ IsCommutative R) :
    ¬ linDep 5 2 (fun k => match k with | ⟨0, _⟩ => vOne R | ⟨1, _⟩ => vOmega R) := by
  intro ⟨c, ⟨j0, hj0⟩, hsum⟩
  have hlin : ∀ k, c 0 * vOne R k + c 1 * vOmega R k = 0 := by
    intro k
    have hk := hsum k
    have h2 : sumFin 2 (fun j => c j * (match j with | ⟨0, _⟩ => vOne R | ⟨1, _⟩ => vOmega R) k) =
        c 0 * vOne R k + c 1 * vOmega R k := by
      simp only [sumFin, Rat.zero_add]; rfl
    rw [h2] at hk; exact hk
  by_cases hc1 : c 1 = 0
  · have hc0 : c 0 = 0 := by
      have hu := hlin R.unit
      simp only [hc1, Rat.zero_mul, Rat.add_zero, vOne, vBasis, ↓reduceIte, Rat.mul_one] at hu
      exact hu
    match j0 with
    | ⟨0, _⟩ => exact hj0 hc0
    | ⟨1, _⟩ => exact hj0 hc1
  · exfalso
    apply omega_not_scalar R hnc (-(c 0) / c 1)
    funext k
    have hk := hlin k
    have h1 : c 1 * vOmega R k = -(c 0 * vOne R k) := by
      have := congrArg (fun t => t - c 0 * vOne R k) hk
      rw [q_zero_sub, Rat.add_comm, q_add_sub_cancel] at this
      exact this
    simp only [vSmul]
    have h2 := congrArg (fun t => (c 1)⁻¹ * t) h1
    rw [← Rat.mul_assoc, q_inv_mul_cancel hc1, Rat.one_mul] at h2
    rw [h2, Rat.div_def, Rat.mul_comm (-(c 0)), Rat.mul_assoc, Rat.neg_mul, ← Rat.mul_neg]

theorem omega_quad (R : FusionRing 5) (hnc : ¬ IsCommutative R) :
    ∃ c1 c0 : Rat, vMul R (vOmega R) (vOmega R) = vAdd (vSmul c1 (vOmega R)) (vSmul c0 (vOne R)) := by
  let v2 : Fin 2 → V5 := fun k => match k with | ⟨0, _⟩ => vOne R | ⟨1, _⟩ => vOmega R
  have hind2 : ¬ linDep 5 2 v2 := indep_one_omega R hnc
  cases hsp : decInSpan v2 (vMul R (vOmega R) (vOmega R)) with
  | isTrue h =>
    rcases h with ⟨c, hc⟩
    refine ⟨c 1, c 0, ?_⟩
    funext k
    have hk := hc k
    have h2 : sumFin 2 (fun j => c j * v2 j k) = c 0 * vOne R k + c 1 * vOmega R k := by
      simp only [sumFin, v2, Rat.zero_add]; rfl
    rw [h2] at hk
    simp only [vAdd, vSmul]
    rw [← hk, Rat.add_comm]
  | isFalse hnot =>
    exfalso
    let v3 : Fin 3 → V5 := finSnoc v2 (vMul R (vOmega R) (vOmega R))
    have hind3 : ¬ linDep 5 3 v3 := extend_indep hind2 hnot
    rcases not_all_basis_inSpan (by decide : 3 < 5) v3 with ⟨b1, hb1⟩
    let v4 : Fin 4 → V5 := finSnoc v3 (vBasis b1)
    have hind4 : ¬ linDep 5 4 v4 := extend_indep hind3 hb1
    rcases not_all_basis_inSpan (by decide : 4 < 5) v4 with ⟨b2, hb2⟩
    let v5 : Fin 5 → V5 := finSnoc v4 (vBasis b2)
    have hind5 : ¬ linDep 5 5 v5 := extend_indep hind4 hb2
    have hcomm := ideal_comm_of_center_codim_le_2 R (vOne R)
      (vMul_one R (vOne R)) (vStar_one R)
      (fun x => (vOne_mul R x).trans (vMul_one R x).symm)
      (vBasis b1) (vBasis b2) (vOne_mul R _) (vOne_mul R _)
      (fun x _ => by
        rcases span_of_five_indep hind5 x with ⟨c, hc⟩
        let z : V5 := vAdd (vSmul (c 0) (vOne R))
          (vAdd (vSmul (c 1) (vOmega R)) (vSmul (c 2) (vMul R (vOmega R) (vOmega R))))
        refine ⟨z, c 3, c 4, vOne_mul R z, ?_, ?_⟩
        · intro y _
          simp only [z, vAdd_mul, vMul_add, vSmul_mul, vMul_smul]
          rw [vOne_mul, vMul_one, vOmega_central R y]
          have hom2 : vMul R (vMul R (vOmega R) (vOmega R)) y = vMul R y (vMul R (vOmega R) (vOmega R)) := by
            rw [vMul_assoc, vOmega_central, ← vMul_assoc, vOmega_central, vMul_assoc]
          rw [hom2]
        · funext k
          have hk := hc k
          have h5 : sumFin 5 (fun j => c j * v5 j k) =
              c 0 * vOne R k + (c 1 * vOmega R k + c 2 * vMul R (vOmega R) (vOmega R) k) +
              (c 3 * vBasis b1 k + c 4 * vBasis b2 k) := by
            simp only [sumFin, v5, v4, v3, v2, finSnoc, Rat.zero_add, Rat.add_assoc]
            rfl
          rw [h5] at hk
          simp only [z, vAdd, vSmul]
          exact hk.symm)
    apply hnc
    apply vComm_eq_zero_imp_comm R
    intro x y
    exact hcomm x y (vOne_mul R x) (vOne_mul R y)

theorem omega_splits (R : FusionRing 5) (hnc : ¬ IsCommutative R) (c1 c0 : Rat)
    (hq : vMul R (vOmega R) (vOmega R) = vAdd (vSmul c1 (vOmega R)) (vSmul c0 (vOne R))) :
    ∃ lam : Rat, lam * lam = c1 * lam + c0 := by
  by_contra hnoroot
  have hnr : ∀ lam : Rat, lam * lam ≠ c1 * lam + c0 := fun lam h => hnoroot ⟨lam, h⟩
  have hinv : ∀ a b : Rat, (a ≠ 0 ∨ b ≠ 0) →
      ∃ p q : Rat, vMul R (vAdd (vSmul p (vOne R)) (vSmul q (vOmega R)))
                          (vAdd (vSmul a (vOne R)) (vSmul b (vOmega R))) = vOne R := by
    intro a b hab
    let d : Rat := a * (a + b * c1) - b * b * c0
    have hd : d ≠ 0 := by
      intro hd0
      by_cases hb : b = 0
      · have ha : a ≠ 0 := by rcases hab with ha | hb'; exact ha; exact absurd hb hb'
        have haa : a * a = 0 := by
          have : d = a * a := by
            simp only [d, hb, Rat.zero_mul, Rat.add_zero]
            exact q_sub_zero (a * a)
          rw [← this]; exact hd0
        exact ha ((q_mul_eq_zero haa).elim id id)
      · apply hnr (-(a) / b)
        have hbb : b * b ≠ 0 := fun h => hb ((q_mul_eq_zero h).elim id id)
        have h1 : (-(a) / b) * (-(a) / b) - (c1 * (-(a) / b) + c0) = d / (b * b) := by
          simp only [d, Rat.div_def]
          have hmul : ((-a * b⁻¹) * (-a * b⁻¹) - (c1 * (-a * b⁻¹) + c0)) * (b * b) =
                      ((a * (a + b * c1) - b * b * c0) * (b * b)⁻¹) * (b * b) := by
            rw [Rat.mul_assoc _ (b * b)⁻¹ (b * b), q_inv_mul_cancel hbb, Rat.mul_one]
            rw [q_sub_mul, Rat.add_mul]
            have t1 : (-a * b⁻¹) * (-a * b⁻¹) * (b * b) = a * a := by
              have hstep1 : b⁻¹ * (b * b) = b := by rw [← Rat.mul_assoc, q_inv_mul_cancel hb, Rat.one_mul]
              calc (-a * b⁻¹) * (-a * b⁻¹) * (b * b)
                  = -a * (b⁻¹ * (-a * (b⁻¹ * (b * b)))) := by simp only [Rat.mul_assoc]
                _ = -a * (b⁻¹ * (-a * b)) := by rw [hstep1]
                _ = -a * (-a * (b⁻¹ * b)) := by
                    congr 1; rw [Rat.mul_comm (-a) b, ← Rat.mul_assoc, Rat.mul_comm (b⁻¹ * b) (-a)]
                _ = -a * -a := by rw [q_inv_mul_cancel hb, Rat.mul_one]
                _ = a * a := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
            have t2 : c1 * (-a * b⁻¹) * (b * b) = -(a * (b * c1)) := by
              calc c1 * (-a * b⁻¹) * (b * b)
                  = c1 * (-a * (b⁻¹ * (b * b))) := by simp only [Rat.mul_assoc]
                _ = c1 * (-a * b) := by rw [← Rat.mul_assoc b⁻¹ b b, q_inv_mul_cancel hb, Rat.one_mul]
                _ = -(a * (b * c1)) := by
                    rw [Rat.neg_mul, Rat.mul_neg, Rat.mul_comm c1 (a * b), Rat.mul_assoc, Rat.mul_comm b c1]
            rw [t1, t2, Rat.mul_add, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
            rw [Rat.add_assoc, Rat.mul_comm c0 (b * b)]
          have hmul2 := congrArg (fun t => t * (b * b)⁻¹) hmul
          rw [Rat.mul_assoc _ (b * b) (b * b)⁻¹, Rat.mul_assoc _ (b * b) (b * b)⁻¹,
              q_mul_inv_cancel hbb, Rat.mul_one, Rat.mul_one] at hmul2
          exact hmul2
        rw [hd0, q_zero_div] at h1
        have h2 := congrArg (fun t => t + (c1 * (-(a) / b) + c0)) h1
        rw [q_sub_add_cancel, Rat.zero_add] at h2
        exact h2
    refine ⟨(a + b * c1) / d, -b / d, ?_⟩
    rw [vAdd_mul, vMul_add, vMul_add]
    rw [vSmul_mul, vMul_smul, vSmul_mul, vMul_smul, vSmul_mul, vMul_smul, vSmul_mul, vMul_smul]
    rw [vOne_mul, vOne_mul, vMul_one, hq]
    funext k
    simp only [vAdd, vSmul, vOne]
    have hcoeff_om : (a + b * c1) / d * (b * vOmega R k) + -b / d * (a * vOmega R k) +
                     -b / d * (b * (c1 * vOmega R k)) = 0 := by
      have hfac : (a + b * c1) / d * (b * vOmega R k) + -b / d * (a * vOmega R k) +
                  -b / d * (b * (c1 * vOmega R k)) =
                  (((a + b * c1) * b + (-b) * a + (-b) * (b * c1)) * d⁻¹) * vOmega R k := by
        simp only [Rat.div_def]
        have s1 : (a + b * c1) * d⁻¹ * (b * vOmega R k) = (a + b * c1) * b * d⁻¹ * vOmega R k := by
          rw [← Rat.mul_assoc, Rat.mul_assoc (a + b * c1) d⁻¹ b, Rat.mul_comm d⁻¹ b, ← Rat.mul_assoc]
        have s2 : -b * d⁻¹ * (a * vOmega R k) = -b * a * d⁻¹ * vOmega R k := by
          rw [← Rat.mul_assoc, Rat.mul_assoc (-b) d⁻¹ a, Rat.mul_comm d⁻¹ a, ← Rat.mul_assoc]
        have s3 : -b * d⁻¹ * (b * (c1 * vOmega R k)) = -b * (b * c1) * d⁻¹ * vOmega R k := by
          rw [← Rat.mul_assoc b c1 (vOmega R k)]
          rw [← Rat.mul_assoc, Rat.mul_assoc (-b) d⁻¹ (b * c1), Rat.mul_comm d⁻¹ (b * c1), ← Rat.mul_assoc]
        rw [s1, s2, s3, ← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul]
      rw [hfac]
      have hzero : (a + b * c1) * b + -b * a + -b * (b * c1) = 0 := by
        rw [Rat.add_mul, Rat.neg_mul, Rat.neg_mul, Rat.mul_comm b a, Rat.mul_comm (b * c1) b]
        calc a * b + b * (b * c1) + -(a * b) + -(b * (b * c1))
            = (a * b + -(a * b)) + (b * (b * c1) + -(b * (b * c1))) := by
                rw [Rat.add_assoc (a * b), Rat.add_comm (b * (b * c1)) (-(a * b)),
                    ← Rat.add_assoc (a * b), Rat.add_assoc]
          _ = 0 + 0 := by rw [← Rat.sub_eq_add_neg, q_sub_self, ← Rat.sub_eq_add_neg, q_sub_self]
          _ = 0 := Rat.add_zero 0
      rw [hzero, Rat.zero_mul, Rat.zero_mul]
    have hcoeff_1 : (a + b * c1) / d * (a * vBasis R.unit k) + -b / d * (b * (c0 * vBasis R.unit k)) =
                    vBasis R.unit k := by
      have hfac : (a + b * c1) / d * (a * vBasis R.unit k) + -b / d * (b * (c0 * vBasis R.unit k)) =
                  (((a + b * c1) * a + (-b) * (b * c0)) * d⁻¹) * vBasis R.unit k := by
        simp only [Rat.div_def]
        have s1 : (a + b * c1) * d⁻¹ * (a * vBasis R.unit k) = (a + b * c1) * a * d⁻¹ * vBasis R.unit k := by
          rw [← Rat.mul_assoc, Rat.mul_assoc (a + b * c1) d⁻¹ a, Rat.mul_comm d⁻¹ a, ← Rat.mul_assoc]
        have s2 : -b * d⁻¹ * (b * (c0 * vBasis R.unit k)) = -b * (b * c0) * d⁻¹ * vBasis R.unit k := by
          rw [← Rat.mul_assoc b c0 (vBasis R.unit k)]
          rw [← Rat.mul_assoc, Rat.mul_assoc (-b) d⁻¹ (b * c0), Rat.mul_comm d⁻¹ (b * c0), ← Rat.mul_assoc]
        rw [s1, s2, ← Rat.add_mul, ← Rat.add_mul]
      rw [hfac]
      have hnum : (a + b * c1) * a + -b * (b * c0) = d := by
        simp only [d]
        rw [Rat.mul_comm (a + b * c1) a, Rat.neg_mul, ← Rat.sub_eq_add_neg, Rat.mul_assoc]
      rw [hnum, q_mul_inv_cancel hd, Rat.one_mul]
    rw [Rat.mul_add b, Rat.mul_add (-b / d)]
    calc (a + b * c1) / d * (a * vBasis R.unit k) + (a + b * c1) / d * (b * vOmega R k) +
         (-b / d * (a * vOmega R k) + (-b / d * (b * (c1 * vOmega R k)) + -b / d * (b * (c0 * vBasis R.unit k))))
        = ((a + b * c1) / d * (a * vBasis R.unit k) + -b / d * (b * (c0 * vBasis R.unit k))) +
          ((a + b * c1) / d * (b * vOmega R k) + -b / d * (a * vOmega R k) + -b / d * (b * (c1 * vOmega R k))) := by
            have hreord : ∀ u1 u2 u3 u4 u5 : Rat,
                u1 + u2 + (u3 + (u4 + u5)) = (u1 + u5) + (u2 + u3 + u4) := by
              intro u1 u2 u3 u4 u5
              simp only [Rat.add_assoc]
              congr 1
              rw [Rat.add_comm u2, Rat.add_assoc, Rat.add_comm u3, Rat.add_assoc, Rat.add_comm u4]
              simp only [Rat.add_assoc]
              congr 1
              rw [Rat.add_comm u4, Rat.add_comm u3, Rat.add_assoc, Rat.add_comm u3 u4]
            exact hreord _ _ _ _ _
      _ = vBasis R.unit k + 0 := by rw [hcoeff_1, hcoeff_om]
      _ = vBasis R.unit k := Rat.add_zero _
  have hext2 : ∀ (m : Nat) (hm : m < 5) (v : Fin m → V5),
      ¬ linDep 5 m v →
      (∀ j : Fin m, inSpan v (vMul R (vOmega R) (v j))) →
      ∃ v' : Fin (m + 2) → V5, ¬ linDep 5 (m + 2) v' ∧
        (∀ j : Fin (m + 2), inSpan v' (vMul R (vOmega R) (v' j))) := by
    intro m hm v hind hinv_v
    have hspan_om : ∀ s : V5, inSpan v s → inSpan v (vMul R (vOmega R) s) := by
      intro s ⟨c, hc⟩
      have hsc : ∀ j : Fin m, ∃ d : Fin m → Rat, ∀ k, sumFin m (fun i => d i * v i k) = vMul R (vOmega R) (v j) k :=
        fun j => hinv_v j
      rcases fin_choice m _ hsc with ⟨D, hD⟩
      refine ⟨fun i => sumFin m (fun j => c j * D j i), ?_⟩
      intro k
      have hs : s = fun t => sumFin m (fun j => c j * v j t) := funext (fun t => (hc t).symm)
      rw [hs, vMul_linear_comb_right R (vOmega R) c v]
      dsimp only
      have h1 : sumFin m (fun j => c j * vMul R (vOmega R) (v j) k) =
                sumFin m (fun j => c j * sumFin m (fun i => D j i * v i k)) := by
        apply sumFin_congr; intro j; rw [← hD j k]
      rw [h1]
      trans sumFin m (fun j => sumFin m (fun i => (c j * D j i) * v i k))
      · rw [sumFin_swap]
        apply sumFin_congr; intro i
        rw [← sumFin_mul_right]
      · apply sumFin_congr; intro j
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro i; rw [Rat.mul_assoc]
    have hspan_add : ∀ s1 s2 : V5, inSpan v s1 → inSpan v s2 → inSpan v (vAdd s1 s2) := by
      intro s1 s2 ⟨c1', h1⟩ ⟨c2', h2⟩
      refine ⟨fun i => c1' i + c2' i, fun k => ?_⟩
      simp only [vAdd, Rat.add_mul, sumFin_add, h1 k, h2 k]
    have hspan_smul : ∀ (r : Rat) (s : V5), inSpan v s → inSpan v (vSmul r s) := by
      intro r s ⟨c', hc'⟩
      refine ⟨fun i => r * c' i, fun k => ?_⟩
      simp only [vSmul]
      rw [← hc' k, ← sumFin_mul_left]
      apply sumFin_congr; intro i; rw [Rat.mul_assoc]
    rcases not_all_basis_inSpan hm v with ⟨b, hb⟩
    let x : V5 := vBasis b
    let v1 : Fin (m + 1) → V5 := finSnoc v x
    have hind1 : ¬ linDep 5 (m + 1) v1 := extend_indep hind hb
    have hnot_ox : ¬ inSpan v1 (vMul R (vOmega R) x) := by
      intro ⟨c, hc⟩
      let r : Rat := c (Fin.last m)
      let s : V5 := fun k => sumFin m (fun j => c j.castSucc * v j k)
      have hs_in : inSpan v s := ⟨fun j => c j.castSucc, fun _ => rfl⟩
      have heq : vMul R (vAdd (vSmul (-r) (vOne R)) (vSmul 1 (vOmega R))) x = s := by
        rw [vAdd_mul, vSmul_mul, vSmul_mul, vOne_mul]
        funext k
        have hk := hc k
        rw [sumFin_snoc] at hk
        simp only [vAdd, vSmul, Rat.one_mul, r, s]
        rw [← hk, Rat.neg_mul, Rat.add_comm (-(c (Fin.last m) * x k)), Rat.add_assoc]
        have hlast : c ⟨m, Nat.lt_succ_self m⟩ = c (Fin.last m) := rfl
        rw [hlast, ← Rat.sub_eq_add_neg, q_sub_self, Rat.add_zero]
        rfl
      rcases hinv (-r) 1 (Or.inr (by decide)) with ⟨p, q, hpq⟩
      have hx_eq : vBasis b = vAdd (vSmul p s) (vSmul q (vMul R (vOmega R) s)) := by
        have h1 := congrArg (vMul R (vAdd (vSmul p (vOne R)) (vSmul q (vOmega R)))) heq
        rw [← vMul_assoc, hpq, vOne_mul] at h1
        change x = _
        rw [h1, vAdd_mul, vSmul_mul, vSmul_mul, vOne_mul]
      apply hb
      rw [hx_eq]
      exact hspan_add _ _ (hspan_smul p s hs_in) (hspan_smul q _ (hspan_om s hs_in))
    let v2 : Fin (m + 2) → V5 := finSnoc v1 (vMul R (vOmega R) x)
    have hind2 : ¬ linDep 5 (m + 2) v2 := extend_indep hind1 hnot_ox
    refine ⟨v2, hind2, ?_⟩
    intro j
    by_cases hj : j.val < m
    · rcases hinv_v ⟨j.val, hj⟩ with ⟨c, hc⟩
      refine ⟨fun i => if h : i.val < m then c ⟨i.val, h⟩ else 0, fun k => ?_⟩
      have hv2j : v2 j = v ⟨j.val, hj⟩ := by
        simp only [v2, v1, finSnoc]
        have h1 : j.val < m + 1 := by omega
        simp [h1, hj]
      rw [hv2j, ← hc k]
      rw [sumFin_snoc, sumFin_snoc]
      have hne1 : ¬ (m + 1 < m) := by omega
      have hne2 : ¬ (m < m) := Nat.lt_irrefl m
      simp only [hne1, hne2, ↓reduceDIte, Rat.zero_mul, Rat.add_zero]
      apply sumFin_congr; intro i
      simp only [i.isLt, ↓reduceDIte]
    · by_cases hjm : j.val = m
      · have hv2j : v2 j = x := by
          simp only [v2, v1, finSnoc]
          have h1 : j.val < m + 1 := by omega
          simp [h1, hj]
        rw [hv2j]
        refine ⟨fun i => if i = Fin.last (m + 1) then 1 else 0, fun k => ?_⟩
        rw [sumFin_single _ (Fin.last (m + 1)) (fun i hi => by simp [hi])]
        simp only [↓reduceIte, Rat.one_mul, v2, finSnoc, Fin.last, Nat.lt_irrefl, ↓reduceDIte]
      · have hv2j : v2 j = vMul R (vOmega R) x := by
          simp only [v2, finSnoc]
          have h1 : ¬ (j.val < m + 1) := by omega
          simp [h1]
        rw [hv2j, ← vMul_assoc, hq, vAdd_mul, vSmul_mul, vSmul_mul, vOne_mul]
        refine ⟨fun i => if i.val = m then c0 else if i.val = m + 1 then c1 else 0, fun k => ?_⟩
        rw [sumFin_snoc, sumFin_snoc]
        have hzero_m : sumFin m (fun j =>
            (if j.val = m then c0 else if j.val = m + 1 then c1 else 0) * v j k) = 0 := by
          apply sumFin_zero; intro i
          have h1 : i.val ≠ m := by omega
          have h2 : i.val ≠ m + 1 := by omega
          simp [h1, h2]
        rw [hzero_m, Rat.zero_add]
        have hne_m1 : m + 1 ≠ m := by omega
        simp only [↓reduceIte, hne_m1, vAdd, vSmul]
        rw [Rat.add_comm]
  let v0 : Fin 2 → V5 := fun k => match k with | ⟨0, _⟩ => vOne R | ⟨1, _⟩ => vOmega R
  have hind0 : ¬ linDep 5 2 v0 := indep_one_omega R hnc
  have hinv0 : ∀ j : Fin 2, inSpan v0 (vMul R (vOmega R) (v0 j)) := by
    intro j
    match j with
    | ⟨0, _⟩ =>
      refine ⟨fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1, fun k => ?_⟩
      simp only [sumFin, v0, vMul_one, Rat.zero_mul, Rat.one_mul, Rat.zero_add]
    | ⟨1, _⟩ =>
      refine ⟨fun i => match i with | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1, fun k => ?_⟩
      simp only [sumFin, v0, Rat.zero_add]
      have hqk := congrFun hq k
      simp only [vAdd, vSmul] at hqk
      rw [hqk, Rat.add_comm]
  rcases hext2 2 (by decide) v0 hind0 hinv0 with ⟨v4, hind4, hinv4⟩
  rcases hext2 4 (by decide) v4 hind4 hinv4 with ⟨v6, hind6, _⟩
  exact hind6 (linDep_of_gt 5 v6)


theorem omega_two_eigs (R : FusionRing 5) (hnc : ¬ IsCommutative R) :
    ∃ lam1 lam2 : Rat, lam1 ≠ lam2 ∧
      vMul R (vSub (vOmega R) (vSmul lam1 (vOne R)))
             (vSub (vOmega R) (vSmul lam2 (vOne R))) = vZero := by
  rcases omega_quad R hnc with ⟨c1, c0, hq⟩
  rcases omega_splits R hnc c1 c0 hq with ⟨lam1, hlam1⟩
  let lam2 : Rat := c1 - lam1
  have hprod : vMul R (vSub (vOmega R) (vSmul lam1 (vOne R)))
                      (vSub (vOmega R) (vSmul lam2 (vOne R))) = vZero := by
    rw [vSub_mul, vMul_sub, vMul_sub, vSmul_mul, vMul_smul, vSmul_mul, vMul_smul]
    rw [vOne_mul, vMul_one, vOne_mul, hq]
    funext k
    simp only [vSub, vAdd, vSmul, vZero, lam2]
    have hc1 : c1 = lam1 + (c1 - lam1) := by rw [Rat.add_comm, q_sub_add_cancel]
    have hc0 : c0 = -(lam1 * (c1 - lam1)) := by
      rw [q_mul_sub, Rat.neg_sub]
      have h1 := congrArg (fun t => t - c1 * lam1) hlam1
      rw [Rat.add_comm (c1 * lam1) c0, q_add_sub_cancel] at h1
      rw [Rat.mul_comm lam1 c1, h1]
    have h_lhs : c1 * vOmega R k + c0 * vOne R k =
        lam1 * vOmega R k + (c1 - lam1) * vOmega R k + -(lam1 * ((c1 - lam1) * vOne R k)) := by
      calc c1 * vOmega R k + c0 * vOne R k
          = (lam1 + (c1 - lam1)) * vOmega R k + -(lam1 * (c1 - lam1)) * vOne R k := by rw [← hc1, ← hc0]
        _ = lam1 * vOmega R k + (c1 - lam1) * vOmega R k + -(lam1 * ((c1 - lam1) * vOne R k)) := by
            rw [Rat.add_mul, Rat.neg_mul, Rat.mul_assoc]
    rw [h_lhs]
    have halg : ∀ a b c : Rat, (a + b + -c) - b - (a - c) = 0 := by
      intro a b c
      calc (a + b + -c) - b - (a - c)
          = ((a + b) - b + -c) - (a - c) := by
              congr 1
              rw [Rat.sub_eq_add_neg (a + b + -c), Rat.add_assoc (a + b),
                  Rat.add_comm (-c) (-b), ← Rat.add_assoc (a + b), ← Rat.sub_eq_add_neg (a + b) b]
        _ = (a + -c) - (a - c) := by rw [q_add_sub_cancel]
        _ = (a - c) - (a - c) := by rw [← Rat.sub_eq_add_neg]
        _ = 0 := q_sub_self _
    exact halg (lam1 * vOmega R k) ((c1 - lam1) * vOmega R k) (lam1 * ((c1 - lam1) * vOne R k))
  refine ⟨lam1, lam2, ?_, hprod⟩
  intro heq
  rw [← heq] at hprod
  let w : V5 := vSub (vOmega R) (vSmul lam1 (vOne R))
  have hw_star : vStar R w = w := by
    funext k
    simp only [w, vStar, vSub, vSmul]
    have h1 := congrFun (vOmega_star R) k
    have h2 := congrFun (vStar_one R) k
    simp only [vStar] at h1 h2
    rw [h1, h2]
  have htau0 : vTau R (vMul R w (vStar R w)) = 0 := by
    rw [hw_star, hprod]; rfl
  have hw0 : w = vZero := vTau_mul_star_eq_zero R htau0
  exact omega_not_scalar R hnc lam1 (vSub_eq_zero hw0)

-- Greedy basis extraction from a finite list of vectors in V5
theorem inSpan_finSnoc {m : Nat} {v : Fin m → V5} {x y : V5} (h : inSpan v y) :
    inSpan (finSnoc v x) y := by
  rcases h with ⟨c, hc⟩
  refine ⟨fun i => if h : i.val < m then c ⟨i.val, h⟩ else 0, fun k => ?_⟩
  rw [sumFin_snoc]
  have hne : ¬ (m < m) := Nat.lt_irrefl m
  simp only [hne, ↓reduceDIte, Rat.zero_mul, Rat.add_zero]
  rw [← hc k]
  apply sumFin_congr; intro i
  simp only [i.isLt, ↓reduceDIte]

def extractBasis : (m : Nat) → (Fin m → V5) → Σ r : Nat, Fin r → V5
  | 0, _ => ⟨0, fun i => Fin.elim0 i⟩
  | m + 1, xs =>
    let res := extractBasis m (fun j => xs j.castSucc)
    match decInSpan res.2 (xs (Fin.last m)) with
    | isTrue _ => res
    | isFalse _ => ⟨res.1 + 1, finSnoc res.2 (xs (Fin.last m))⟩

theorem extractBasis_indep : ∀ (m : Nat) (xs : Fin m → V5),
    ¬ linDep 5 (extractBasis m xs).1 (extractBasis m xs).2
  | 0, _ => fun ⟨_, ⟨j, _⟩, _⟩ => Fin.elim0 j
  | m + 1, xs => by
    simp only [extractBasis]
    have ih := extractBasis_indep m (fun j => xs j.castSucc)
    cases h : decInSpan (extractBasis m (fun j => xs j.castSucc)).2 (xs (Fin.last m)) with
    | isTrue _ => exact ih
    | isFalse hnot => exact extend_indep ih hnot

theorem extractBasis_span : ∀ (m : Nat) (xs : Fin m → V5) (i : Fin m),
    inSpan (extractBasis m xs).2 (xs i)
  | 0, _, i => Fin.elim0 i
  | m + 1, xs, i => by
    simp only [extractBasis]
    cases h : decInSpan (extractBasis m (fun j => xs j.castSucc)).2 (xs (Fin.last m)) with
    | isTrue hin =>
      by_cases hi : i.val < m
      · have ih := extractBasis_span m (fun j => xs j.castSucc) ⟨i.val, hi⟩
        exact ih
      · have heq : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        rw [heq]; exact hin
    | isFalse _ =>
      by_cases hi : i.val < m
      · exact inSpan_finSnoc (extractBasis_span m (fun j => xs j.castSucc) ⟨i.val, hi⟩)
      · have heq : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        rw [heq]
        refine ⟨fun j => if j = Fin.last _ then 1 else 0, fun k => ?_⟩
        rw [sumFin_single _ (Fin.last _) (fun j hj => by simp [hj])]
        simp only [↓reduceIte, Rat.one_mul, finSnoc, Fin.last, Nat.lt_irrefl, ↓reduceDIte]

theorem extractBasis_mem : ∀ (m : Nat) (xs : Fin m → V5) (P : V5 → Prop)
    (_ : ∀ i, P (xs i)) (j : Fin (extractBasis m xs).1), P ((extractBasis m xs).2 j) := by
  intro m
  induction m with
  | zero => intro xs P hP j; exact Fin.elim0 j
  | succ m ih =>
    intro xs P hP
    have ih' := ih (fun j => xs j.castSucc) P (fun i => hP i.castSucc)
    simp only [extractBasis]
    cases decInSpan (extractBasis m (fun j => xs j.castSucc)).2 (xs (Fin.last m)) with
    | isTrue _ => exact ih'
    | isFalse _ =>
      intro j
      simp only [finSnoc]
      split
      · rename_i hj; exact ih' ⟨j.val, hj⟩
      · exact hP (Fin.last m)

/-- Split `sumFin (a + b)` into `sumFin a + sumFin b`. -/
theorem sumFin_add_split (a b : Nat) (f : Fin (a + b) → Rat) :
    sumFin (a + b) f = sumFin a (fun i => f ⟨i.val, by omega⟩) +
                       sumFin b (fun j => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    simp only [sumFin, Rat.add_zero]
    rfl
  | succ b ih =>
    have h1 : sumFin (a + (b + 1)) f =
        sumFin (a + b) (fun i => f ⟨i.val, by omega⟩) + f ⟨a + b, by omega⟩ := rfl
    rw [h1, ih (fun i => f ⟨i.val, by omega⟩)]
    have h2 : sumFin (b + 1) (fun j => f ⟨a + j.val, by omega⟩) =
        sumFin b (fun j => f ⟨a + j.val, by omega⟩) + f ⟨a + b, by omega⟩ := rfl
    rw [h2, Rat.add_assoc]

/-- Trace of a central idempotent equals the dimension of its image. -/
theorem idemp_decomp_dims (R : FusionRing 5) (e1 e2 : V5)
    (hsum : vAdd e1 e2 = vOne R)
    (he1_id : vMul R e1 e1 = e1) (he2_id : vMul R e2 e2 = e2)
    (h12 : vMul R e1 e2 = vZero) (h21 : vMul R e2 e1 = vZero)
    (he1_ne : e1 ≠ vZero) (he2_ne : e2 ≠ vZero) :
    ∃ k1 k2 : Nat, ∃ w1 : Fin k1 → V5, ∃ w2 : Fin k2 → V5,
      k1 ≥ 1 ∧ k2 ≥ 1 ∧ k1 + k2 = 5 ∧
      (∀ j, vMul R e1 (w1 j) = w1 j) ∧
      (∀ x, vMul R e1 x = x → inSpan w1 x) ∧
      (∀ j, vMul R e2 (w2 j) = w2 j) ∧
      (∀ x, vMul R e2 x = x → inSpan w2 x) ∧
      vTraceL R e1 = (k1 : Rat) ∧ vTraceL R e2 = (k2 : Rat) := by
  let b1 := extractBasis 5 (fun i => vMul R e1 (vBasis i))
  let b2 := extractBasis 5 (fun i => vMul R e2 (vBasis i))
  let k1 := b1.1
  let w1 := b1.2
  let k2 := b2.1
  let w2 := b2.2
  have hind1 : ¬ linDep 5 k1 w1 := extractBasis_indep 5 _
  have hind2 : ¬ linDep 5 k2 w2 := extractBasis_indep 5 _
  have hw1_e1 : ∀ j : Fin k1, vMul R e1 (w1 j) = w1 j :=
    extractBasis_mem 5 _ (fun y => vMul R e1 y = y)
      (fun i => by rw [← vMul_assoc, he1_id])
  have hw2_e2 : ∀ j : Fin k2, vMul R e2 (w2 j) = w2 j :=
    extractBasis_mem 5 _ (fun y => vMul R e2 y = y)
      (fun i => by rw [← vMul_assoc, he2_id])
  have hw1_e2 : ∀ j : Fin k1, vMul R e2 (w1 j) = vZero := fun j => by
    rw [← hw1_e1 j, ← vMul_assoc, h21, vZero_mul]
  have hw2_e1 : ∀ j : Fin k2, vMul R e1 (w2 j) = vZero := fun j => by
    rw [← hw2_e2 j, ← vMul_assoc, h12, vZero_mul]
  let w : Fin (k1 + k2) → V5 := fun p =>
    if h : p.val < k1 then w1 ⟨p.val, h⟩ else w2 ⟨p.val - k1, by omega⟩
  have hind : ¬ linDep 5 (k1 + k2) w := by
    intro ⟨c, ⟨p0, hp0⟩, hzero⟩
    -- Multiply ∑ c_p w_p = 0 on left by e1
    have hvzero : (fun k => sumFin (k1 + k2) (fun p => c p * w p k)) = vZero := funext hzero
    have he1_comb := congrArg (vMul R e1) hvzero
    rw [vMul_zero, vMul_linear_comb_right] at he1_comb
    have hc1_zero : ∀ i : Fin k1, c ⟨i.val, by omega⟩ = 0 := by
      by_contra hne
      -- Build a nonzero witness for linDep 5 k1 w1
      have hex : ∃ i : Fin k1, c ⟨i.val, by omega⟩ ≠ 0 := by
        cases hf : findFin (fun i : Fin k1 => decide (c ⟨i.val, by omega⟩ ≠ 0)) with
        | some i => exact ⟨i, of_decide_eq_true (findFin_some hf)⟩
        | none =>
          exfalso; apply hne; intro i
          have hspec := findFin_none hf i
          by_contra hi; simp [hi] at hspec
      apply hind1
      refine ⟨fun i => c ⟨i.val, by omega⟩, hex, fun k => ?_⟩
      have hk := congrFun he1_comb k
      dsimp only [vZero] at hk
      rw [sumFin_add_split] at hk
      have hpart2 : sumFin k2 (fun j => c ⟨k1 + j.val, by omega⟩ * vMul R e1 (w ⟨k1 + j.val, by omega⟩) k) = 0 := by
        apply sumFin_zero; intro j
        have hlt : ¬ (k1 + j.val < k1) := by omega
        have hsub : k1 + j.val - k1 = j.val := by omega
        simp only [w, hlt, ↓reduceDIte]
        have heq : (⟨k1 + j.val - k1, by omega⟩ : Fin k2) = j := Fin.ext hsub
        rw [heq, hw2_e1 j]; simp [vZero]
      rw [hpart2, Rat.add_zero] at hk
      rw [← hk]
      apply sumFin_congr; intro i
      simp only [w, i.isLt, ↓reduceDIte]
      rw [hw1_e1 i]
    have hc2_zero : ∀ j : Fin k2, c ⟨k1 + j.val, by omega⟩ = 0 := by
      by_contra hne
      have hex : ∃ j : Fin k2, c ⟨k1 + j.val, by omega⟩ ≠ 0 := by
        cases hf : findFin (fun j : Fin k2 => decide (c ⟨k1 + j.val, by omega⟩ ≠ 0)) with
        | some j => exact ⟨j, of_decide_eq_true (findFin_some hf)⟩
        | none =>
          exfalso; apply hne; intro j
          have hspec := findFin_none hf j
          by_contra hj; simp [hj] at hspec
      apply hind2
      refine ⟨fun j => c ⟨k1 + j.val, by omega⟩, hex, fun k => ?_⟩
      have hk := hzero k
      rw [sumFin_add_split] at hk
      have hpart1 : sumFin k1 (fun i => c ⟨i.val, by omega⟩ * w ⟨i.val, by omega⟩ k) = 0 := by
        apply sumFin_zero; intro i; rw [hc1_zero i, Rat.zero_mul]
      rw [hpart1, Rat.zero_add] at hk
      rw [← hk]
      apply sumFin_congr; intro j
      have hlt : ¬ (k1 + j.val < k1) := by omega
      have hsub : k1 + j.val - k1 = j.val := by omega
      simp only [w, hlt, ↓reduceDIte]
      have heq : (⟨k1 + j.val - k1, by omega⟩ : Fin k2) = j := Fin.ext hsub
      rw [heq]
    by_cases hp : p0.val < k1
    · exact hp0 (hc1_zero ⟨p0.val, hp⟩)
    · have hp2 : p0 = ⟨k1 + (p0.val - k1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hp2] at hp0
      exact hp0 (hc2_zero ⟨p0.val - k1, by omega⟩)
  have hspan_basis : ∀ i : Fin 5, inSpan w (vBasis i) := by
    intro i
    have hsp1 : inSpan w1 (vMul R e1 (vBasis i)) := extractBasis_span 5 (fun j => vMul R e1 (vBasis j)) i
    have hsp2 : inSpan w2 (vMul R e2 (vBasis i)) := extractBasis_span 5 (fun j => vMul R e2 (vBasis j)) i
    rcases hsp1 with ⟨c1, hc1⟩
    rcases hsp2 with ⟨c2, hc2⟩
    refine ⟨fun p => if h : p.val < k1 then c1 ⟨p.val, h⟩ else c2 ⟨p.val - k1, by omega⟩, fun k => ?_⟩
    rw [sumFin_add_split]
    have h1 : sumFin k1 (fun j => (if h : j.val < k1 then c1 ⟨j.val, h⟩ else c2 ⟨j.val - k1, by omega⟩) *
        w ⟨j.val, by omega⟩ k) = vMul R e1 (vBasis i) k := by
      rw [← hc1 k]; apply sumFin_congr; intro j; simp [w, j.isLt]
    have h2 : sumFin k2 (fun j => (if h : k1 + j.val < k1 then c1 ⟨k1 + j.val, h⟩ else c2 ⟨k1 + j.val - k1, by omega⟩) *
        w ⟨k1 + j.val, by omega⟩ k) = vMul R e2 (vBasis i) k := by
      rw [← hc2 k]; apply sumFin_congr; intro j
      have hlt : ¬ (k1 + j.val < k1) := by omega
      have hsub : k1 + j.val - k1 = j.val := by omega
      simp only [w, hlt, ↓reduceDIte]
      have heq : (⟨k1 + j.val - k1, by omega⟩ : Fin k2) = j := Fin.ext hsub
      rw [heq]
    rw [h1, h2]
    have hsum_i := congrFun (congrArg (fun t => vMul R t (vBasis i)) hsum) k
    rw [vAdd_mul, vOne_mul] at hsum_i
    exact hsum_i
  have hk_sum : k1 + k2 = 5 := by
    have hle : k1 + k2 ≤ 5 := by
      by_contra hgt
      have h6 : 6 ≤ k1 + k2 := by omega
      rcases linDep_of_gt 5 (fun i : Fin 6 => w ⟨i.val, by omega⟩) with ⟨c, ⟨j0, hj0⟩, hcz⟩
      apply hind
      refine ⟨fun p => if h : p.val < 6 then c ⟨p.val, h⟩ else 0,
              ⟨⟨j0.val, by omega⟩, by simp [j0.isLt, hj0]⟩, fun k => ?_⟩
      have hsplit : k1 + k2 = 6 + (k1 + k2 - 6) := by omega
      -- Sum over Fin (k1 + k2) splits at 6
      have hzero_rest : ∀ m (f : Fin m → Rat), (∀ i, i.val ≥ 6 → f i = 0) →
          (hm : 6 ≤ m) → sumFin m f = sumFin 6 (fun i => f ⟨i.val, by omega⟩) := by
        intro m f hf hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm6 : m < 6
          · have hm5 : m = 5 := by omega
            subst hm5; rfl
          · have hlast : f ⟨m, Nat.lt_succ_self m⟩ = 0 := hf ⟨m, Nat.lt_succ_self m⟩ (by dsimp; omega)
            have hstep : sumFin (m + 1) f = sumFin m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩ := rfl
            rw [hstep, hlast, Rat.add_zero]
            exact ih (fun i => f i.castSucc) (fun i hi => hf i.castSucc hi) (by omega)
      rw [hzero_rest (k1 + k2) _ (fun p hp => by
        have hlt : ¬ (p.val < 6) := by omega
        simp [hlt]) h6]
      rw [← hcz k]
      apply sumFin_congr; intro i; simp [i.isLt]
    have hge : 5 ≤ k1 + k2 := by
      by_contra hlt
      rcases not_all_basis_inSpan (by omega : k1 + k2 < 5) w with ⟨i, hi⟩
      exact hi (hspan_basis i)
    omega
  have hk1_pos : k1 ≥ 1 := by
    by_contra h0
    have hk10 : k1 = 0 := by omega
    apply he1_ne
    funext k
    have he1_eq : e1 = vMul R e1 (vBasis R.unit) := (vMul_one R e1).symm
    rcases extractBasis_span 5 (fun j => vMul R e1 (vBasis j)) R.unit with ⟨c, hc⟩
    have hck := hc k
    rw [← he1_eq] at hck
    have hzero : sumFin k1 (fun j => c j * w1 j k) = 0 := by
      apply sumFin_zero; intro j; exact absurd j.isLt (by omega)
    rw [hzero] at hck
    exact hck.symm
  have hk2_pos : k2 ≥ 1 := by
    by_contra h0
    have hk20 : k2 = 0 := by omega
    apply he2_ne
    funext k
    have he2_eq : e2 = vMul R e2 (vBasis R.unit) := (vMul_one R e2).symm
    rcases extractBasis_span 5 (fun j => vMul R e2 (vBasis j)) R.unit with ⟨c, hc⟩
    have hck := hc k
    rw [← he2_eq] at hck
    have hzero : sumFin k2 (fun j => c j * w2 j k) = 0 := by
      apply sumFin_zero; intro j; exact absurd j.isLt (by omega)
    rw [hzero] at hck
    exact hck.symm
  -- Express every vector x with e1*x = x in span(w1) (and similarly for e2, w2)
  have hspan_e1 : ∀ x, vMul R e1 x = x → inSpan w1 x := by
    intro x hx
    have hbasis_c : ∀ i : Fin 5, ∃ c : Fin k1 → Rat, ∀ k, sumFin k1 (fun j => c j * w1 j k) = vMul R e1 (vBasis i) k :=
      fun i => extractBasis_span 5 (fun j => vMul R e1 (vBasis j)) i
    rcases fin_choice 5 _ hbasis_c with ⟨C, hC⟩
    refine ⟨fun j => sumFin 5 (fun i => x i * C i j), fun k => ?_⟩
    have hx_decomp : x = fun t => sumFin 5 (fun i => x i * vBasis i t) := by
      funext t
      rw [sumFin_single _ t (fun i hi => by simp [vBasis, Ne.symm hi])]
      simp [vBasis]
    have hx1 : x k = vMul R e1 (fun t => sumFin 5 (fun i => x i * vBasis i t)) k := by
      rw [← hx_decomp]; exact (congrFun hx k).symm
    rw [hx1, vMul_linear_comb_right]
    dsimp only
    trans sumFin 5 (fun i => sumFin k1 (fun j => (x i * C i j) * w1 j k))
    · rw [sumFin_swap]; apply sumFin_congr; intro j; rw [← sumFin_mul_right]
    · apply sumFin_congr; intro i
      rw [← hC i k, ← sumFin_mul_left]
      apply sumFin_congr; intro j; rw [Rat.mul_assoc]
  have hspan_e2 : ∀ x, vMul R e2 x = x → inSpan w2 x := by
    intro x hx
    have hbasis_c : ∀ i : Fin 5, ∃ c : Fin k2 → Rat, ∀ k, sumFin k2 (fun j => c j * w2 j k) = vMul R e2 (vBasis i) k :=
      fun i => extractBasis_span 5 (fun j => vMul R e2 (vBasis j)) i
    rcases fin_choice 5 _ hbasis_c with ⟨C, hC⟩
    refine ⟨fun j => sumFin 5 (fun i => x i * C i j), fun k => ?_⟩
    have hx_decomp : x = fun t => sumFin 5 (fun i => x i * vBasis i t) := by
      funext t
      rw [sumFin_single _ t (fun i hi => by simp [vBasis, Ne.symm hi])]
      simp [vBasis]
    have hx2 : x k = vMul R e2 (fun t => sumFin 5 (fun i => x i * vBasis i t)) k := by
      rw [← hx_decomp]; exact (congrFun hx k).symm
    rw [hx2, vMul_linear_comb_right]
    dsimp only
    trans sumFin 5 (fun i => sumFin k2 (fun j => (x i * C i j) * w2 j k))
    · rw [sumFin_swap]; apply sumFin_congr; intro j; rw [← sumFin_mul_right]
    · apply sumFin_congr; intro i
      rw [← hC i k, ← sumFin_mul_left]
      apply sumFin_congr; intro j; rw [Rat.mul_assoc]
  -- Compute vTraceL R e1 = k1 and vTraceL R e2 = k2
  rcases fin_choice 5 _ hspan_basis with ⟨P, hP⟩
  have hdual_diag : ∀ q : Fin (k1 + k2), sumFin 5 (fun i => P i q * w q i) = 1 := by
    intro q
    have hwq_eq : ∀ k, sumFin (k1 + k2) (fun p => (sumFin 5 (fun i => w q i * P i p) - if p = q then 1 else 0) * w p k) = 0 := by
      intro k
      have h1 : sumFin (k1 + k2) (fun p => (sumFin 5 (fun i => w q i * P i p)) * w p k) = w q k := by
        trans sumFin 5 (fun i => w q i * sumFin (k1 + k2) (fun p => P i p * w p k))
        · trans sumFin 5 (fun i => sumFin (k1 + k2) (fun p => (w q i * P i p) * w p k))
          · rw [sumFin_swap]; apply sumFin_congr; intro p; rw [← sumFin_mul_right]
          · apply sumFin_congr; intro i; rw [← sumFin_mul_left]; apply sumFin_congr; intro p; rw [Rat.mul_assoc]
        · have h2 : sumFin 5 (fun i => w q i * sumFin (k1 + k2) (fun p => P i p * w p k)) =
                    sumFin 5 (fun i => w q i * vBasis i k) := by
            apply sumFin_congr; intro i; rw [hP i k]
          rw [h2, sumFin_single _ k (fun i hi => by simp [vBasis, Ne.symm hi])]
          simp [vBasis]
      have h2 : sumFin (k1 + k2) (fun p => (if p = q then 1 else 0) * w p k) = w q k := by
        rw [sumFin_single _ q (fun p hp => by simp [hp])]
        simp
      have h3 : sumFin (k1 + k2) (fun p => (sumFin 5 (fun i => w q i * P i p) - if p = q then 1 else 0) * w p k) =
                sumFin (k1 + k2) (fun p => sumFin 5 (fun i => w q i * P i p) * w p k) -
                sumFin (k1 + k2) (fun p => (if p = q then 1 else 0) * w p k) := by
        rw [← sumFin_sub]; apply sumFin_congr; intro p; exact q_sub_mul _ _ _
      rw [h3, h1, h2, q_sub_self]
    have hcoeff_zero : sumFin 5 (fun i => w q i * P i q) - 1 = 0 := by
      by_contra hne
      apply hind
      refine ⟨fun p => sumFin 5 (fun i => w q i * P i p) - if p = q then 1 else 0,
              ⟨q, by simp [hne]⟩, hwq_eq⟩
    have h1 := q_sub_eq_zero hcoeff_zero
    rw [← h1]; apply sumFin_congr; intro i; exact Rat.mul_comm _ _
  have hsum_ones : ∀ n : Nat, sumFin n (fun _ => (1 : Rat)) = (n : Rat) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hstep : sumFin (n + 1) (fun _ => (1 : Rat)) = sumFin n (fun _ => (1 : Rat)) + 1 := rfl
      rw [hstep, ih]; simp [Rat.natCast_add]
  have htr1 : vTraceL R e1 = (k1 : Rat) := by
    unfold vTraceL
    have he1_b : ∀ i : Fin 5, vMul R e1 (vBasis i) i =
        sumFin k1 (fun j => P i ⟨j.val, by omega⟩ * w ⟨j.val, by omega⟩ i) := by
      intro i
      have hbi : vMul R e1 (vBasis i) i =
          vMul R e1 (fun k => sumFin (k1 + k2) (fun p => P i p * w p k)) i := by
        congr 2; exact funext (fun k => (hP i k).symm)
      rw [hbi, vMul_linear_comb_right]
      dsimp only
      rw [sumFin_add_split]
      have hz2 : sumFin k2 (fun j => P i ⟨k1 + j.val, by omega⟩ * vMul R e1 (w ⟨k1 + j.val, by omega⟩) i) = 0 := by
        apply sumFin_zero; intro j
        have hlt : ¬ (k1 + j.val < k1) := by omega
        have hsub : k1 + j.val - k1 = j.val := by omega
        simp only [w, hlt, ↓reduceDIte]
        have heq : (⟨k1 + j.val - k1, by omega⟩ : Fin k2) = j := Fin.ext hsub
        rw [heq, hw2_e1 j]; simp [vZero]
      rw [hz2, Rat.add_zero]
      apply sumFin_congr; intro j
      simp only [w, j.isLt, ↓reduceDIte]
      rw [hw1_e1 j]
    trans sumFin 5 (fun i => sumFin k1 (fun j => P i ⟨j.val, by omega⟩ * w ⟨j.val, by omega⟩ i))
    · apply sumFin_congr; intro i; exact he1_b i
    · rw [sumFin_swap]
      trans sumFin k1 (fun _ => (1 : Rat))
      · apply sumFin_congr; intro j; exact hdual_diag ⟨j.val, by omega⟩
      · exact hsum_ones k1
  have htr2 : vTraceL R e2 = (k2 : Rat) := by
    unfold vTraceL
    have he2_b : ∀ i : Fin 5, vMul R e2 (vBasis i) i =
        sumFin k2 (fun j => P i ⟨k1 + j.val, by omega⟩ * w ⟨k1 + j.val, by omega⟩ i) := by
      intro i
      have hbi : vMul R e2 (vBasis i) i =
          vMul R e2 (fun k => sumFin (k1 + k2) (fun p => P i p * w p k)) i := by
        congr 2; exact funext (fun k => (hP i k).symm)
      rw [hbi, vMul_linear_comb_right]
      dsimp only
      rw [sumFin_add_split]
      have hz1 : sumFin k1 (fun j => P i ⟨j.val, by omega⟩ * vMul R e2 (w ⟨j.val, by omega⟩) i) = 0 := by
        apply sumFin_zero; intro j
        simp only [w, j.isLt, ↓reduceDIte]
        rw [hw1_e2 j]; simp [vZero]
      rw [hz1, Rat.zero_add]
      apply sumFin_congr; intro j
      have hlt : ¬ (k1 + j.val < k1) := by omega
      have hsub : k1 + j.val - k1 = j.val := by omega
      simp only [w, hlt, ↓reduceDIte]
      have heq : (⟨k1 + j.val - k1, by omega⟩ : Fin k2) = j := Fin.ext hsub
      rw [heq, hw2_e2 j]
    trans sumFin 5 (fun i => sumFin k2 (fun j => P i ⟨k1 + j.val, by omega⟩ * w ⟨k1 + j.val, by omega⟩ i))
    · apply sumFin_congr; intro i; exact he2_b i
    · rw [sumFin_swap]
      trans sumFin k2 (fun _ => (1 : Rat))
      · apply sumFin_congr; intro j; exact hdual_diag ⟨k1 + j.val, by omega⟩
      · exact hsum_ones k2
  exact ⟨k1, k2, w1, w2, hk1_pos, hk2_pos, hk_sum, hw1_e1, hspan_e1, hw2_e2, hspan_e2, htr1, htr2⟩

/-- Any self-dual central idempotent ideal of dimension ≤ 3 is commutative. -/
theorem ideal_comm_of_dim_le_3 (R : FusionRing 5) (e : V5)
    (he_id : vMul R e e = e) (he_star : vStar R e = e)
    (he_cent : ∀ x, vMul R e x = vMul R x e)
    (he_ne : e ≠ vZero)
    (k : Nat) (hk : k ≤ 3) (w : Fin k → V5)
    (hw_e : ∀ j, vMul R e (w j) = w j)
    (hw_span : ∀ x, vMul R e x = x → inSpan w x) :
    ∀ x y, vMul R e x = x → vMul R e y = y → vMul R x y = vMul R y x := by
  -- Express e in span(w): since e ≠ 0, some coefficient c j0 ≠ 0, so w j0 is replaced by e!
  rcases hw_span e he_id with ⟨ce, hce⟩
  have hj0_ex : ∃ j0 : Fin k, ce j0 ≠ 0 := by
    cases hf : findFin (fun j : Fin k => decide (ce j ≠ 0)) with
    | some j0 => exact ⟨j0, of_decide_eq_true (findFin_some hf)⟩
    | none =>
      exfalso; apply he_ne; funext t
      rw [← hce t]; apply sumFin_zero; intro j
      have hspec := findFin_none hf j
      by_cases hj : ce j = 0
      · rw [hj, Rat.zero_mul]
      · simp [hj] at hspec
  rcases hj0_ex with ⟨j0, hj0⟩
  -- For k ≤ 3, there are at most 2 indices other than j0; pick u, v as those 2 vectors (or vZero)
  have hk_pos : k ≥ 1 := Nat.lt_of_le_of_lt (Nat.zero_le j0.val) j0.isLt
  -- Map Fin (k - 1) to Fin k skipping j0
  let u : V5 := if h : 0 < k - 1 then w (finSkip (⟨j0.val, by omega⟩ : Fin ((k - 1) + 1)) ⟨0, h⟩ |> fun idx => ⟨idx.val, by omega⟩) else vZero
  let v : V5 := if h : 1 < k - 1 then w (finSkip (⟨j0.val, by omega⟩ : Fin ((k - 1) + 1)) ⟨1, h⟩ |> fun idx => ⟨idx.val, by omega⟩) else vZero
  have hu : vMul R e u = u := by
    dsimp only [u]; split
    · exact hw_e _
    · exact vMul_zero R e
  have hv : vMul R e v = v := by
    dsimp only [v]; split
    · exact hw_e _
    · exact vMul_zero R e
  apply ideal_comm_of_center_codim_le_2 R e he_id he_star he_cent u v hu hv
  intro x hx
  rcases hw_span x hx with ⟨cx, hcx⟩
  -- Replace w j0 using e = ∑ ce_j w_j: w j0 = (ce j0)⁻¹ • (e - ∑_{j ≠ j0} ce_j w_j)
  let α0 : Rat := cx j0 / ce j0
  -- Coefficients for other indices in Fin (k - 1)
  let coef : Fin (k - 1) → Rat := fun t =>
    let idx : Fin k := ⟨(finSkip (⟨j0.val, by omega⟩ : Fin ((k - 1) + 1)) t).val, by omega⟩
    cx idx - α0 * ce idx
  let α : Rat := if h : 0 < k - 1 then coef ⟨0, h⟩ else 0
  let β : Rat := if h : 1 < k - 1 then coef ⟨1, h⟩ else 0
  refine ⟨vSmul α0 e, α, β, by rw [vMul_smul, he_id], ?_, ?_⟩
  · intro y _; rw [vSmul_mul, vMul_smul, he_cent y]
  · funext t
    -- Split sumFin k at j0 (using k = (k - 1) + 1)
    have hsum_eq : ∀ {a b : Nat} (hab : a = b) (f : Fin a → Rat),
        sumFin a f = sumFin b (fun i => f ⟨i.val, by omega⟩) := by
      intro a b hab f; subst hab; rfl
    have hsplit : ∀ f : Fin k → Rat, sumFin k f =
        f j0 + sumFin (k - 1) (fun s => f ⟨(finSkip (⟨j0.val, by omega⟩ : Fin ((k - 1) + 1)) s).val, by omega⟩) := by
      intro f
      rw [hsum_eq (by omega : k = (k - 1) + 1) f]
      rw [sumFin_split_at (⟨j0.val, by omega⟩ : Fin ((k - 1) + 1)) (fun i => f ⟨i.val, by omega⟩)]
    have hx_t := hcx t
    have he_t := hce t
    rw [hsplit] at hx_t he_t
    have hdiff : x t - α0 * e t =
        sumFin (k - 1) (fun s => coef s * w ⟨(finSkip (⟨j0.val, by omega⟩ : Fin ((k - 1) + 1)) s).val, by omega⟩ t) := by
      rw [← hx_t, ← he_t, Rat.mul_add, ← sumFin_mul_left]
      have hcancel : cx j0 * w j0 t - α0 * (ce j0 * w j0 t) = 0 := by
        rw [← Rat.mul_assoc, q_div_mul_cancel (cx j0) (ce j0) hj0, q_sub_self]
      have hsub_add : ∀ a b c d : Rat, (a + b) - (c + d) = (a - c) + (b - d) := by
        intro a b c d
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
        congr 1; rw [Rat.add_comm b (-c + -d), Rat.add_assoc, Rat.add_comm (-d) b]
      rw [hsub_add, hcancel, Rat.zero_add, ← sumFin_sub]
      apply sumFin_congr; intro s
      simp only [coef, q_sub_mul, Rat.mul_assoc]
    have hsum_uv : sumFin (k - 1) (fun s => coef s * w ⟨(finSkip (⟨j0.val, by omega⟩ : Fin ((k - 1) + 1)) s).val, by omega⟩ t) =
        α * u t + β * v t := by
      have hk1 : k - 1 = 0 ∨ k - 1 = 1 ∨ k - 1 = 2 := by omega
      rcases hk1 with h0 | h1 | h2
      · rw [hsum_eq h0]
        simp only [sumFin, α, β, u, v, h0, Nat.lt_irrefl, ↓reduceDIte, Rat.zero_mul]
        have hlt1 : ¬ (1 < 0) := by decide
        simp only [hlt1, ↓reduceDIte, Rat.zero_mul, Rat.add_zero]
      · have hlt0 : 0 < k - 1 := by omega
        have hlt1 : ¬ (1 < k - 1) := by omega
        rw [hsum_eq h1]
        simp only [sumFin, Rat.zero_add, α, β, u, v, hlt0, hlt1, ↓reduceDIte, Rat.zero_mul, Rat.add_zero]
      · have hlt0 : 0 < k - 1 := by omega
        have hlt1 : 1 < k - 1 := by omega
        rw [hsum_eq h2]
        simp only [sumFin, Rat.zero_add, α, β, u, v, hlt0, hlt1, ↓reduceDIte]
    rw [hsum_uv] at hdiff
    simp only [vAdd, vSmul]
    have hfin := congrArg (fun z => α0 * e t + z) hdiff
    rw [Rat.add_comm (α0 * e t) (x t - α0 * e t), q_sub_add_cancel] at hfin
    exact hfin

/-- For a noncommutative rank-5 fusion ring, Omega splits as `lam1 e1 + lam2 e2`
    with `lam1 ≠ lam2`, `vTraceL e1 = 1`, `vTraceL e2 = 4`. -/
theorem omega_idemp_1_4 (R : FusionRing 5) (hnc : ¬ IsCommutative R) :
    ∃ lam1 lam2 : Rat, ∃ e1 e2 : V5,
      lam1 ≠ lam2 ∧
      vAdd e1 e2 = vOne R ∧
      vMul R e1 e1 = e1 ∧ vMul R e2 e2 = e2 ∧
      vMul R e1 e2 = vZero ∧ vMul R e2 e1 = vZero ∧
      vStar R e1 = e1 ∧ vStar R e2 = e2 ∧
      (∀ x, vMul R e1 x = vMul R x e1) ∧ (∀ x, vMul R e2 x = vMul R x e2) ∧
      vMul R (vOmega R) e1 = vSmul lam1 e1 ∧ vMul R (vOmega R) e2 = vSmul lam2 e2 ∧
      vOmega R = vAdd (vSmul lam1 e1) (vSmul lam2 e2) ∧
      e1 ≠ vZero ∧ e2 ≠ vZero ∧
      vTraceL R e1 = 1 ∧ vTraceL R e2 = 4 ∧
      (∀ x, vMul R e1 x = x → ∃ c : Rat, x = vSmul c e1) := by
  rcases omega_two_eigs R hnc with ⟨lam1, lam2, hne, hprod⟩
  have h12_ne : lam1 - lam2 ≠ 0 := fun h => hne (q_sub_eq_zero h)
  have h21_ne : lam2 - lam1 ≠ 0 := fun h => hne (q_sub_eq_zero h).symm
  let e1 : V5 := vSmul (1 / (lam1 - lam2)) (vSub (vOmega R) (vSmul lam2 (vOne R)))
  let e2 : V5 := vSmul (1 / (lam2 - lam1)) (vSub (vOmega R) (vSmul lam1 (vOne R)))
  have hsum : vAdd e1 e2 = vOne R := by
    funext k
    simp only [e1, e2, vAdd, vSmul, vSub]
    have hneg : 1 / (lam2 - lam1) = -(1 / (lam1 - lam2)) := by
      have h1 : lam2 - lam1 = -(lam1 - lam2) := by rw [Rat.neg_sub]
      rw [h1, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
      have h2 := congrArg (fun t => t * (-(lam1 - lam2))⁻¹)
        (show -(lam1 - lam2) * -(lam1 - lam2)⁻¹ = 1 by
          rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, q_mul_inv_cancel h12_ne])
      have h3 : -(lam1 - lam2)⁻¹ = (-(lam1 - lam2))⁻¹ := by
        have hinv := q_inv_mul_cancel h21_ne
        rw [h1] at hinv
        have hmul := congrArg (fun t => t * (lam1 - lam2)⁻¹) hinv
        rw [Rat.one_mul, Rat.mul_assoc, Rat.neg_mul, q_mul_inv_cancel h12_ne, Rat.mul_neg, Rat.mul_one] at hmul
        have hmul2 := congrArg (fun t => -t) hmul
        rw [Rat.neg_neg] at hmul2
        exact hmul2.symm
      exact h3.symm
    rw [hneg, Rat.neg_mul, ← Rat.sub_eq_add_neg, ← q_mul_sub]
    have hsub : (vOmega R k - lam2 * vOne R k) - (vOmega R k - lam1 * vOne R k) = (lam1 - lam2) * vOne R k := by
      have haux : ∀ a b c : Rat, (a - b) - (a - c) = c - b := by
        intro a b c
        calc (a - b) - (a - c) = (a + -b) + (-a + c) := by simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
          _ = (a + -a) + (c + -b) := by
              rw [Rat.add_assoc, Rat.add_comm (-b), Rat.add_assoc, Rat.add_comm c (-b), ← Rat.add_assoc]
          _ = 0 + (c - b) := by rw [← Rat.sub_eq_add_neg, q_sub_self, ← Rat.sub_eq_add_neg]
          _ = c - b := Rat.zero_add _
      rw [haux, q_sub_mul]
    rw [hsub, ← Rat.mul_assoc, q_div_mul_cancel 1 (lam1 - lam2) h12_ne, Rat.one_mul]
  have he1_cent : ∀ x, vMul R e1 x = vMul R x e1 := by
    intro x
    simp only [e1, vSmul_mul, vMul_smul, vSub_mul, vMul_sub, vOne_mul, vMul_one, vOmega_central R x]
  have he2_cent : ∀ x, vMul R e2 x = vMul R x e2 := by
    intro x
    simp only [e2, vSmul_mul, vMul_smul, vSub_mul, vMul_sub, vOne_mul, vMul_one, vOmega_central R x]
  have he1_star : vStar R e1 = e1 := by
    funext k; simp only [e1, vStar, vSmul, vSub]
    have h1 := congrFun (vOmega_star R) k; have h2 := congrFun (vStar_one R) k
    simp only [vStar] at h1 h2; rw [h1, h2]
  have he2_star : vStar R e2 = e2 := by
    funext k; simp only [e2, vStar, vSmul, vSub]
    have h1 := congrFun (vOmega_star R) k; have h2 := congrFun (vStar_one R) k
    simp only [vStar] at h1 h2; rw [h1, h2]
  have h12 : vMul R e1 e2 = vZero := by
    simp only [e1, e2, vSmul_mul, vMul_smul]
    have hcomm_fac : vMul R (vSub (vOmega R) (vSmul lam2 (vOne R))) (vSub (vOmega R) (vSmul lam1 (vOne R))) =
                     vMul R (vSub (vOmega R) (vSmul lam1 (vOne R))) (vSub (vOmega R) (vSmul lam2 (vOne R))) := by
      rw [vSub_mul, vMul_sub, vMul_sub, vSub_mul, vMul_sub, vMul_sub]
      rw [vSmul_mul, vMul_smul, vSmul_mul, vMul_smul, vSmul_mul, vMul_smul, vSmul_mul, vMul_smul]
      rw [vOne_mul, vMul_one, vOne_mul]
      funext k; simp only [vSub, vSmul]
      have hcomm_sub : ∀ a b c d : Rat, (a - b) - (c - d) = (a - c) - (b - d) := by
        intro a b c d
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_assoc]
        congr 1; rw [Rat.add_comm (-b), Rat.add_assoc, Rat.add_comm d (-b)]
      have hmul_eq : lam2 * (lam1 * vOne R k) = lam1 * (lam2 * vOne R k) := by
        rw [← Rat.mul_assoc, Rat.mul_comm lam2 lam1, Rat.mul_assoc]
      rw [hmul_eq]; exact hcomm_sub _ _ _ _
    rw [hcomm_fac, hprod]; funext k; simp [vSmul, vZero]
  have h21 : vMul R e2 e1 = vZero := by rw [← he1_cent e2, h12]
  have he1_id : vMul R e1 e1 = e1 := by
    have h := congrArg (vMul R e1) hsum
    rw [vMul_add, vMul_one, h12, vAdd_zero] at h; exact h
  have he2_id : vMul R e2 e2 = e2 := by
    have h := congrArg (vMul R e2) hsum
    rw [vMul_add, vMul_one, h21, vZero_add] at h; exact h
  have hom_e1 : vMul R (vOmega R) e1 = vSmul lam1 e1 := by
    have h : vMul R (vSub (vOmega R) (vSmul lam1 (vOne R))) e1 = vZero := by
      simp only [e1, vMul_smul]
      rw [hprod]; funext k; simp [vSmul, vZero]
    rw [vSub_mul, vSmul_mul, vOne_mul] at h
    exact vSub_eq_zero h
  have hom_e2 : vMul R (vOmega R) e2 = vSmul lam2 e2 := by
    have h : vMul R (vSub (vOmega R) (vSmul lam2 (vOne R))) e2 = vZero := by
      simp only [e2, vMul_smul]
      have hcomm_fac : vMul R (vSub (vOmega R) (vSmul lam2 (vOne R))) (vSub (vOmega R) (vSmul lam1 (vOne R))) = vZero := by
        have h1 : vMul R e1 e2 = vZero := h12
        simp only [e1, e2, vSmul_mul, vMul_smul] at h1
        funext k
        have hk := congrFun h1 k
        simp only [vSmul, vZero] at hk
        have hne1 : 1 / (lam1 - lam2) ≠ 0 := by
          intro hz; have := q_div_mul_cancel 1 (lam1 - lam2) h12_ne; rw [hz, Rat.zero_mul] at this; exact absurd this (by decide)
        have hne2 : 1 / (lam2 - lam1) ≠ 0 := by
          intro hz; have := q_div_mul_cancel 1 (lam2 - lam1) h21_ne; rw [hz, Rat.zero_mul] at this; exact absurd this (by decide)
        rcases q_mul_eq_zero hk with h0 | h0
        · exact absurd h0 hne2
        · rcases q_mul_eq_zero h0 with h0' | h0'
          · exact absurd h0' hne1
          · exact h0'
      rw [hcomm_fac]; funext k; simp [vSmul, vZero]
    rw [vSub_mul, vSmul_mul, vOne_mul] at h
    exact vSub_eq_zero h
  have hom_eq : vOmega R = vAdd (vSmul lam1 e1) (vSmul lam2 e2) := by
    have h := congrArg (vMul R (vOmega R)) hsum
    rw [vMul_add, vMul_one, hom_e1, hom_e2] at h; exact h.symm
  have he1_ne : e1 ≠ vZero := by
    intro h0
    apply omega_not_scalar R hnc lam2
    rw [hom_eq, h0]; funext k; simp [vAdd, vSmul, vZero]
    have h2 := congrFun hsum k; rw [h0] at h2; simp [vAdd, vZero] at h2; rw [Rat.zero_add] at h2 ⊢; rw [h2]
  have he2_ne : e2 ≠ vZero := by
    intro h0
    apply omega_not_scalar R hnc lam1
    rw [hom_eq, h0]; funext k; simp [vAdd, vSmul, vZero]
    have h1 := congrFun hsum k; rw [h0] at h1; simp [vAdd, vZero] at h1; rw [Rat.add_zero] at h1 ⊢; rw [h1]
  rcases idemp_decomp_dims R e1 e2 hsum he1_id he2_id h12 h21 he1_ne he2_ne with
    ⟨k1, k2, w1, w2, hk1, hk2, hksum, hw1_e, hw1_sp, hw2_e, hw2_sp, htr1, htr2⟩
  -- Cannot have both k1 ≤ 3 and k2 ≤ 3, since then both ideals are commutative, hence V5 is commutative
  have hnot_both : ¬ (k1 ≤ 3 ∧ k2 ≤ 3) := by
    intro ⟨h1, h2⟩
    have hc1 := ideal_comm_of_dim_le_3 R e1 he1_id he1_star he1_cent he1_ne k1 h1 w1 hw1_e hw1_sp
    have hc2 := ideal_comm_of_dim_le_3 R e2 he2_id he2_star he2_cent he2_ne k2 h2 w2 hw2_e hw2_sp
    apply hnc; apply vComm_eq_zero_imp_comm R; intro x y
    have hx_dec : x = vAdd (vMul R e1 x) (vMul R e2 x) := by
      have h := congrArg (fun t => vMul R t x) hsum; rw [vAdd_mul, vOne_mul] at h; exact h.symm
    have hy_dec : y = vAdd (vMul R e1 y) (vMul R e2 y) := by
      have h := congrArg (fun t => vMul R t y) hsum; rw [vAdd_mul, vOne_mul] at h; exact h.symm
    have hdecomp_mul : ∀ a b : V5, vMul R a b =
        vAdd (vMul R (vMul R e1 a) (vMul R e1 b)) (vMul R (vMul R e2 a) (vMul R e2 b)) := by
      intro a b
      have ha : a = vAdd (vMul R e1 a) (vMul R e2 a) := by
        have h := congrArg (fun t => vMul R t a) hsum; rw [vAdd_mul, vOne_mul] at h; exact h.symm
      have hb : b = vAdd (vMul R e1 b) (vMul R e2 b) := by
        have h := congrArg (fun t => vMul R t b) hsum; rw [vAdd_mul, vOne_mul] at h; exact h.symm
      have h1 : vMul R a b = vMul R (vAdd (vMul R e1 a) (vMul R e2 a)) (vAdd (vMul R e1 b) (vMul R e2 b)) := by
        rw [← ha, ← hb]
      rw [h1, vAdd_mul, vMul_add, vMul_add]
      have hz12 : vMul R (vMul R e1 a) (vMul R e2 b) = vZero := by
        rw [vMul_assoc, ← vMul_assoc R a e2 b, ← he2_cent a, ← vMul_assoc R e1 (vMul R e2 a) b,
            ← vMul_assoc R e1 e2 a, h12, vZero_mul, vZero_mul]
      have hz21 : vMul R (vMul R e2 a) (vMul R e1 b) = vZero := by
        rw [vMul_assoc, ← vMul_assoc R a e1 b, ← he1_cent a, ← vMul_assoc R e2 (vMul R e1 a) b,
            ← vMul_assoc R e2 e1 a, h21, vZero_mul, vZero_mul]
      rw [hz12, hz21, vAdd_zero, vZero_add]
    have hxy := hdecomp_mul x y
    have hyx := hdecomp_mul y x
    rw [hxy, hyx]
    rw [hc1 (vMul R e1 x) (vMul R e1 y) (by rw [← vMul_assoc, he1_id]) (by rw [← vMul_assoc, he1_id])]
    rw [hc2 (vMul R e2 x) (vMul R e2 y) (by rw [← vMul_assoc, he2_id]) (by rw [← vMul_assoc, he2_id])]
  have hcase : (k1 = 1 ∧ k2 = 4) ∨ (k1 = 4 ∧ k2 = 1) := by omega
  rcases hcase with ⟨hk1_1, hk2_4⟩ | ⟨hk1_4, hk2_1⟩
  · refine ⟨lam1, lam2, e1, e2, hne, hsum, he1_id, he2_id, h12, h21, he1_star, he2_star,
            he1_cent, he2_cent, hom_e1, hom_e2, hom_eq, he1_ne, he2_ne, ?_, ?_, ?_⟩
    · rw [htr1, hk1_1]; rfl
    · rw [htr2, hk2_4]; rfl
    · intro x hx
      rcases hw1_sp e1 he1_id with ⟨ce, hce⟩
      rcases hw1_sp x hx with ⟨cx, hcx⟩
      have hce0 : ce ⟨0, by omega⟩ ≠ 0 := by
        intro h0; apply he1_ne; funext t; rw [← hce t]
        apply sumFin_zero; intro j
        have : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [this, h0, Rat.zero_mul]
      refine ⟨cx ⟨0, by omega⟩ / ce ⟨0, by omega⟩, ?_⟩
      funext t
      have hxt := hcx t; have het := hce t
      have hsum1 : ∀ (m : Nat) (hm : m = 1) (f : Fin m → Rat), sumFin m f = f ⟨0, by omega⟩ := by
        intro m hm f; subst hm; simp [sumFin, Rat.zero_add]
      have hsum1 := hsum1 k1 hk1_1
      rw [hsum1] at hxt het
      simp only [vSmul]
      rw [← hxt, ← het, ← Rat.mul_assoc, q_div_mul_cancel _ _ hce0]
  · refine ⟨lam2, lam1, e2, e1, hne.symm, by rw [vAdd_comm]; exact hsum,
            he2_id, he1_id, h21, h12, he2_star, he1_star,
            he2_cent, he1_cent, hom_e2, hom_e1, by rw [vAdd_comm]; exact hom_eq,
            he2_ne, he1_ne, ?_, ?_, ?_⟩
    · rw [htr2, hk2_1]; rfl
    · rw [htr1, hk1_4]; rfl
    · intro x hx
      rcases hw2_sp e2 he2_id with ⟨ce, hce⟩
      rcases hw2_sp x hx with ⟨cx, hcx⟩
      have hce0 : ce ⟨0, by omega⟩ ≠ 0 := by
        intro h0; apply he2_ne; funext t; rw [← hce t]
        apply sumFin_zero; intro j
        have : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [this, h0, Rat.zero_mul]
      refine ⟨cx ⟨0, by omega⟩ / ce ⟨0, by omega⟩, ?_⟩
      funext t
      have hxt := hcx t; have het := hce t
      have hsum1 : ∀ (m : Nat) (hm : m = 1) (f : Fin m → Rat), sumFin m f = f ⟨0, by omega⟩ := by
        intro m hm f; subst hm; simp [sumFin, Rat.zero_add]
      have hsum1 := hsum1 k2 hk2_1
      rw [hsum1] at hxt het
      simp only [vSmul]
      rw [← hxt, ← het, ← Rat.mul_assoc, q_div_mul_cancel _ _ hce0]


-- ============================================================
-- Part 5: Integrality of eigenvalues, (2,8) & (3,6) elimination, Rank 5 commutativity, and Main
-- ============================================================

def intSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => intSum n (fun i => f i.castSucc) + f (Fin.last n)

theorem intSum_cast {n : Nat} (f : Fin n → Int) :
    ((intSum n f : Int) : Rat) = sumFin n (fun i => (f i : Rat)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum, sumFin, Rat.intCast_add]
    rw [ih]
    rfl

theorem q_eq_intCast (q : Rat) (h : q.den = 1) : q = (q.num : Rat) := by
  cases q with
  | mk' num den den_nz reduced =>
    dsimp only at h
    subst h
    rfl

theorem q_mul_den (q : Rat) : q * (q.den : Rat) = (q.num : Rat) := by
  have h1 : q = (q.num : Rat) / ((q.den : Int) : Rat) :=
    (Rat.num_divInt_den q).symm.trans (Rat.divInt_eq_div q.num q.den)
  have hden_ne : ((q.den : Int) : Rat) ≠ 0 := by
    intro h0
    have h0' : ((q.den : Int) : Rat) = ((0 : Int) : Rat) := h0
    have hint := Rat.intCast_inj.mp h0'
    have hpos := q.den_pos
    omega
  have h2 : (q.den : Rat) = ((q.den : Int) : Rat) := rfl
  rw [h2]
  calc q * ((q.den : Int) : Rat)
      = ((q.num : Rat) / ((q.den : Int) : Rat)) * ((q.den : Int) : Rat) := by rw [← h1]
    _ = (q.num : Rat) := q_div_mul_cancel _ _ hden_ne

def matPowVec (M : Fin 5 → Fin 5 → Int) (w : Fin 5 → Int) : Nat → Fin 5 → Int
  | 0 => w
  | n + 1 => fun i => intSum 5 (fun j => M i j * matPowVec M w n j)

def qPow (a : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => a * qPow a n

def intPow (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => a * intPow a n

theorem intPow_cast (a : Int) (n : Nat) : ((intPow a n : Int) : Rat) = qPow (a : Rat) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [intPow, qPow, Rat.intCast_mul, ih]

theorem natPow_gt (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : 2 ^ (n + 1) = 2 ^ n * 2 := rfl
    omega

theorem natPow_mono {a b : Nat} (hab : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih => exact Nat.mul_le_mul ih hab

theorem intPow_natAbs (a : Int) (n : Nat) : (intPow a n).natAbs = a.natAbs ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intPow, Int.natAbs_mul, ih]
    rw [Nat.pow_succ, Nat.mul_comm]

/-- Any rational eigenvalue of an integer 5×5 matrix is an integer (`lam.den = 1`). -/
theorem rat_eigenval_int (M : Fin 5 → Fin 5 → Int) (lam : Rat) (v : V5)
    (hv : v ≠ vZero)
    (heig : ∀ i : Fin 5, sumFin 5 (fun j => (M i j : Rat) * v j) = lam * v i) :
    lam.den = 1 := by
  -- Clear denominators of v into an integer vector w
  let D : Nat := (v 0).den * (v 1).den * (v 2).den * (v 3).den * (v 4).den
  have hD_pos : 0 < D := by
    have h0 := (v 0).den_pos; have h1 := (v 1).den_pos; have h2 := (v 2).den_pos
    have h3 := (v 3).den_pos; have h4 := (v 4).den_pos
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h0 h1) h2) h3) h4
  have hD_dvd : ∀ i : Fin 5, (v i).den ∣ D := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      match i with
      | ⟨0, _⟩ => exact Or.inl rfl
      | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
      | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
      | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact ⟨(v 1).den * (v 2).den * (v 3).den * (v 4).den, by simp only [D, Nat.mul_assoc]⟩
    · exact ⟨(v 0).den * (v 2).den * (v 3).den * (v 4).den, by
        simp only [D, Nat.mul_assoc]
        rw [← Nat.mul_assoc (v 0).den (v 1).den, Nat.mul_comm (v 0).den (v 1).den, Nat.mul_assoc]⟩
    · exact ⟨(v 0).den * (v 1).den * (v 3).den * (v 4).den, by
        simp only [D]
        rw [Nat.mul_comm ((v 0).den * (v 1).den) (v 2).den]
        simp only [Nat.mul_assoc]⟩
    · exact ⟨(v 0).den * (v 1).den * (v 2).den * (v 4).den, by
        simp only [D]
        rw [Nat.mul_comm ((v 0).den * (v 1).den * (v 2).den) (v 3).den, Nat.mul_assoc]⟩
    · exact ⟨(v 0).den * (v 1).den * (v 2).den * (v 3).den, by
        simp only [D]; rw [Nat.mul_comm]⟩
  let w : Fin 5 → Int := fun i => (v i).num * ((D / (v i).den : Nat) : Int)
  have hw_cast : ∀ i : Fin 5, (w i : Rat) = (D : Rat) * v i := by
    intro i
    have hdvd := hD_dvd i
    have hmul : (v i).den * (D / (v i).den) = D := Nat.mul_div_cancel' hdvd
    have hmul_q : ((v i).den : Rat) * ((D / (v i).den : Nat) : Rat) = (D : Rat) := by
      rw [← Rat.natCast_mul, hmul]
    simp only [w, Rat.intCast_mul]
    have hnat : (((D / (v i).den : Nat) : Int) : Rat) = ((D / (v i).den : Nat) : Rat) := rfl
    rw [hnat, ← q_mul_den (v i), Rat.mul_assoc, hmul_q, Rat.mul_comm]
  -- Find i0 with w i0 ≠ 0
  have hi0_ex : ∃ i0 : Fin 5, w i0 ≠ 0 := by
    cases hf : findFin (fun i : Fin 5 => decide (w i ≠ 0)) with
    | some i0 => exact ⟨i0, of_decide_eq_true (findFin_some hf)⟩
    | none =>
      exfalso; apply hv; funext i
      have hspec := findFin_none hf i
      have hwi : w i = 0 := by by_contra hne; simp [hne] at hspec
      have h1 := hw_cast i
      rw [hwi] at h1
      have hD_ne : (D : Rat) ≠ 0 := by
        intro h0; have : ((D : Int) : Rat) = ((0 : Int) : Rat) := h0
        have := Rat.intCast_inj.mp this; omega
      rcases q_mul_eq_zero h1.symm with h0 | h0
      · exact absurd h0 hD_ne
      · exact h0
  rcases hi0_ex with ⟨i0, hi0⟩
  -- Prove by induction: (matPowVec M w n i : Rat) = qPow lam n * (w i : Rat)
  have hpow : ∀ (n : Nat) (i : Fin 5), ((matPowVec M w n i : Int) : Rat) = qPow lam n * (w i : Rat) := by
    intro n
    induction n with
    | zero => intro i; simp [matPowVec, qPow, Rat.one_mul]
    | succ n ih =>
      intro i
      simp only [matPowVec, intSum_cast, qPow]
      trans sumFin 5 (fun j => (M i j : Rat) * (qPow lam n * (w j : Rat)))
      · apply sumFin_congr; intro j; rw [Rat.intCast_mul, ih j]
      · trans qPow lam n * sumFin 5 (fun j => (M i j : Rat) * ((D : Rat) * v j))
        · rw [← sumFin_mul_left]; apply sumFin_congr; intro j
          rw [hw_cast j, ← Rat.mul_assoc, Rat.mul_comm (M i j : Rat) (qPow lam n), Rat.mul_assoc]
        · trans qPow lam n * ((D : Rat) * sumFin 5 (fun j => (M i j : Rat) * v j))
          · congr 1; rw [← sumFin_mul_left]; apply sumFin_congr; intro j
            rw [← Rat.mul_assoc, Rat.mul_comm (M i j : Rat) (D : Rat), Rat.mul_assoc]
          · rw [heig i, hw_cast i]
            have h4 : ∀ a b c d : Rat, a * (b * (c * d)) = c * a * (b * d) := by
              intro a b c d
              rw [Rat.mul_comm c a, Rat.mul_assoc, ← Rat.mul_assoc b c d, Rat.mul_comm b c,
                  Rat.mul_assoc c b d]
            exact h4 (qPow lam n) (D : Rat) lam (v i)
  -- For every n, lam.den^n ∣ (w i0).natAbs
  have hq_den_all : ∀ n : Nat, qPow lam n * qPow (lam.den : Rat) n = qPow (lam.num : Rat) n := by
    intro n
    induction n with
    | zero => simp [qPow]
    | succ n ih =>
      simp only [qPow]
      have h4 : ∀ a b c d : Rat, (a * b) * (c * d) = (a * c) * (b * d) := by
        intro a b c d
        rw [Rat.mul_assoc a b (c * d), ← Rat.mul_assoc b c d, Rat.mul_comm b c,
            Rat.mul_assoc c b d, ← Rat.mul_assoc a c (b * d)]
      rw [h4, q_mul_den lam, ih]
  have hdvd_all : ∀ n : Nat, lam.den ^ n ∣ (w i0).natAbs := by
    intro n
    have hq_den := hq_den_all n
    have h1 := hpow n i0
    have hmul := congrArg (fun t => t * qPow (lam.den : Rat) n) h1
    have h_lhs : ((matPowVec M w n i0 : Int) : Rat) * qPow (lam.den : Rat) n =
                 ((matPowVec M w n i0 * intPow (lam.den : Int) n : Int) : Rat) := by
      rw [Rat.intCast_mul, intPow_cast]; rfl
    have h_rhs : qPow lam n * (w i0 : Rat) * qPow (lam.den : Rat) n =
                 ((intPow lam.num n * w i0 : Int) : Rat) := by
      rw [Rat.mul_comm (qPow lam n) (w i0 : Rat), Rat.mul_assoc, hq_den, Rat.mul_comm,
          ← intPow_cast, ← Rat.intCast_mul]
    rw [h_lhs, h_rhs] at hmul
    have hint := Rat.intCast_inj.mp hmul
    have habs := congrArg Int.natAbs hint
    rw [Int.natAbs_mul, Int.natAbs_mul, intPow_natAbs, intPow_natAbs] at habs
    have hden_abs : (lam.den : Int).natAbs = lam.den := rfl
    rw [hden_abs] at habs
    have hdvd1 : lam.den ^ n ∣ lam.num.natAbs ^ n * (w i0).natAbs :=
      ⟨(matPowVec M w n i0).natAbs, by rw [← habs, Nat.mul_comm]⟩
    have hcop : (lam.den ^ n).Coprime (lam.num.natAbs ^ n) :=
      Nat.Coprime.pow n n lam.reduced.symm
    exact hcop.dvd_of_dvd_mul_left hdvd1
  by_contra hne1
  have hge2 : 2 ≤ lam.den := by have := lam.den_pos; omega
  have hw_pos : 0 < (w i0).natAbs := Int.natAbs_pos.mpr hi0
  have hdvd := hdvd_all (w i0).natAbs
  have hle : lam.den ^ (w i0).natAbs ≤ (w i0).natAbs := Nat.le_of_dvd hw_pos hdvd
  have h2le : 2 ^ (w i0).natAbs ≤ lam.den ^ (w i0).natAbs := natPow_mono hge2 (w i0).natAbs
  have hlt := natPow_gt (w i0).natAbs
  omega

/-- Every eigenvalue of Omega on a nonzero self-dual vector is ≥ 1. -/
theorem omega_eigenval_ge_one (R : FusionRing 5) (lam : Rat) (e : V5)
    (he_star : vStar R e = e) (he_ne : e ≠ vZero)
    (heig : vMul R (vOmega R) e = vSmul lam e) :
    (1 : Rat) ≤ lam := by
  let T : Rat := vTau R (vMul R e (vStar R e))
  have hT_nonneg : 0 ≤ T := vTau_mul_star_nonneg R e
  have hT_ne : T ≠ 0 := fun h0 => he_ne (vTau_mul_star_eq_zero R h0)
  have hT_pos : 0 < T := by
    by_contra h
    exact hT_ne (Rat.le_antisymm (Rat.not_lt.mp h) hT_nonneg)
  -- Compute lam * T = vTau ((Omega * e) * e^*) = ∑_i vTau ((b_{i^*} * e) * (b_{i^*} * e)^*)
  have hsum_eq : lam * T = sumFin 5 (fun i =>
      vTau R (vMul R (vMul R (vBasis (R.dual i)) e) (vStar R (vMul R (vBasis (R.dual i)) e)))) := by
    have h1 : lam * T = vTau R (vMul R (vMul R (vOmega R) e) (vStar R e)) := by
      rw [heig, vSmul_mul]; rfl
    rw [h1]
    have hom_comb : vOmega R = fun k => sumFin 5 (fun i => 1 * vMul R (vBasis i) (vBasis (R.dual i)) k) := by
      funext k
      rw [vOmega_eq_sum]
      apply sumFin_congr; intro i
      rw [vMul_basis, Rat.one_mul]
    have hlhs : vMul R (vMul R (vOmega R) e) (vStar R e) =
        fun k => sumFin 5 (fun i => 1 * vMul R (vMul R (vMul R (vBasis i) (vBasis (R.dual i))) e) (vStar R e) k) := by
      have h2 : vMul R (vOmega R) e =
          fun k => sumFin 5 (fun i => 1 * vMul R (vMul R (vBasis i) (vBasis (R.dual i))) e k) := by
        rw [hom_comb, vMul_linear_comb]
      rw [h2, vMul_linear_comb]
    rw [hlhs]
    simp only [vTau]
    apply sumFin_congr; intro i
    rw [Rat.one_mul]
    have hsb : vStar R (vBasis (R.dual i)) = vBasis i := by
      funext k; simp only [vStar, vBasis]
      by_cases hk : k = i
      · subst hk; simp
      · have hne : R.dual k ≠ R.dual i := fun h => hk (dual_inj R h)
        simp [hk, hne]
    calc vTau R (vMul R (vMul R (vMul R (vBasis i) (vBasis (R.dual i))) e) (vStar R e))
        = vTau R (vMul R (vBasis i) (vMul R (vMul R (vBasis (R.dual i)) e) (vStar R e))) := by
            rw [vMul_assoc R (vBasis i) (vBasis (R.dual i)) e, vMul_assoc R (vBasis i)]
      _ = vTau R (vMul R (vMul R (vMul R (vBasis (R.dual i)) e) (vStar R e)) (vBasis i)) :=
            vTau_mul_comm R _ _
      _ = vTau R (vMul R (vMul R (vBasis (R.dual i)) e) (vMul R (vStar R e) (vBasis i))) := by
            rw [vMul_assoc]
      _ = vTau R (vMul R (vMul R (vBasis (R.dual i)) e) (vStar R (vMul R (vBasis (R.dual i)) e))) := by
            rw [vStar_mul, hsb]
  -- Term at i = R.unit is T, all other terms are ≥ 0
  have hge : T ≤ lam * T := by
    rw [hsum_eq, sumFin_split_at R.unit]
    have hunit : vTau R (vMul R (vMul R (vBasis (R.dual R.unit)) e) (vStar R (vMul R (vBasis (R.dual R.unit)) e))) = T := by
      rw [R.dual_unit]
      have h1 : vMul R (vBasis R.unit) e = e := vOne_mul R e
      rw [h1]
    rw [hunit]
    have hrest : 0 ≤ sumFin 4 (fun k =>
        vTau R (vMul R (vMul R (vBasis (R.dual (finSkip R.unit k))) e)
                       (vStar R (vMul R (vBasis (R.dual (finSkip R.unit k))) e)))) :=
      sumFin_nonneg _ (fun k => vTau_mul_star_nonneg R _)
    have hadd : T + 0 ≤ T + sumFin 4 (fun k =>
        vTau R (vMul R (vMul R (vBasis (R.dual (finSkip R.unit k))) e)
                       (vStar R (vMul R (vBasis (R.dual (finSkip R.unit k))) e)))) :=
      (Rat.add_le_add_left).mpr hrest
    rw [Rat.add_zero] at hadd
    exact hadd
  -- Divide by T > 0
  by_contra hlt
  have h1 : lam < 1 := Rat.not_le.mp hlt
  have hdiff : 0 < (1 - lam) * T := by
    have h1l : 0 < 1 - lam := by
      have : lam + (-lam) < 1 + (-lam) := (Rat.add_lt_add_right).mpr h1
      rw [← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg, q_sub_self] at this
      exact this
    exact Rat.mul_pos h1l hT_pos
  have hge0 : 0 ≤ (lam - 1) * T := by
    have : T + (-T) ≤ lam * T + (-T) := (Rat.add_le_add_right).mpr hge
    rw [← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg, q_sub_self] at this
    rw [q_sub_mul, Rat.one_mul]
    exact this
  have hsum0 : (1 - lam) * T + (lam - 1) * T = 0 := by
    rw [← Rat.add_mul]
    have : (1 - lam) + (lam - 1) = 0 := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, ← Rat.add_assoc (-lam) lam,
          q_neg_add_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg, q_sub_self]
    rw [this, Rat.zero_mul]
  have hpos_sum : 0 < (1 - lam) * T + (lam - 1) * T := by
    have h1' : (1 - lam) * T + 0 ≤ (1 - lam) * T + (lam - 1) * T :=
      (Rat.add_le_add_left).mpr hge0
    rw [Rat.add_zero] at h1'
    by_contra h
    exact (Rat.not_le.mpr hdiff) (Rat.le_trans h1' (Rat.not_lt.mp h))
  rw [hsum0] at hpos_sum
  exact Rat.lt_irrefl hpos_sum

/-- Helper: integer matrix of left multiplication by an integer vector `z : Fin 5 → Int`. -/
theorem leftMul_int_matrix (R : FusionRing 5) (z : Fin 5 → Int) (v : V5) (i : Fin 5) :
    vMul R (fun k => (z k : Rat)) v i =
    sumFin 5 (fun j => (intSum 5 (fun a => z a * (R.N a j i : Int)) : Rat) * v j) := by
  simp only [vMul]
  rw [sumFin_swap]
  apply sumFin_congr; intro j
  rw [intSum_cast, ← sumFin_mul_right]
  apply sumFin_congr; intro a
  rw [Rat.intCast_mul, Rat.mul_assoc, Rat.mul_comm (v j), ← Rat.mul_assoc]
  rfl

/-- Every fusion ring of rank 5 is commutative. -/
theorem comm_rank_5 (R : FusionRing 5) : IsCommutative R := by
  by_contra hnc
  rcases omega_idemp_1_4 R hnc with
    ⟨lam1, lam2, e1, e2, hne, hsum, he1_id, he2_id, h12, h21, he1_star, he2_star,
     he1_cent, he2_cent, hom_e1, hom_e2, hom_eq, he1_ne, he2_ne, htr1, htr2, he1_1d⟩
  -- Both lam1 and lam2 are integers ≥ 1
  let omZ : Fin 5 → Int := fun k => (finSum 5 (fun i => R.N i (R.dual i) k) : Int)
  have homZ_cast : (fun k => (omZ k : Rat)) = vOmega R := by
    funext k; simp only [omZ, vOmega]
    have hc := finSum_natCast (fun i : Fin 5 => R.N i (R.dual i) k)
    exact hc
  have hlam1_den : lam1.den = 1 := by
    apply rat_eigenval_int (fun i j => intSum 5 (fun a => omZ a * (R.N a j i : Int))) lam1 e1 he1_ne
    intro i
    have h1 := leftMul_int_matrix R omZ e1 i
    rw [homZ_cast, hom_e1] at h1
    exact h1.symm
  have hlam2_den : lam2.den = 1 := by
    apply rat_eigenval_int (fun i j => intSum 5 (fun a => omZ a * (R.N a j i : Int))) lam2 e2 he2_ne
    intro i
    have h1 := leftMul_int_matrix R omZ e2 i
    rw [homZ_cast, hom_e2] at h1
    exact h1.symm
  let a : Int := lam1.num
  let b : Int := lam2.num
  have hlam1_eq : lam1 = (a : Rat) := q_eq_intCast lam1 hlam1_den
  have hlam2_eq : lam2 = (b : Rat) := q_eq_intCast lam2 hlam2_den
  have ha_ge1 : 1 ≤ a := by
    have h := omega_eigenval_ge_one R lam1 e1 he1_star he1_ne hom_e1
    rw [hlam1_eq] at h
    exact Rat.intCast_le_intCast.mp h
  have hb_ge1 : 1 ≤ b := by
    have h := omega_eigenval_ge_one R lam2 e2 he2_star he2_ne hom_e2
    rw [hlam2_eq] at h
    exact Rat.intCast_le_intCast.mp h
  have hab_ne : a ≠ b := fun h => hne (by rw [hlam1_eq, hlam2_eq, h])
  -- Trace equation: 1 = lam1 * vTau e1, 4 = lam2 * vTau e2, vTau e1 + vTau e2 = 1
  have htau1 : lam1 * vTau R e1 = 1 := by
    have h := vTraceL_eq_tau_Omega R e1
    rw [htr1, he1_cent (vOmega R), hom_e1] at h
    exact h.symm
  have htau2 : lam2 * vTau R e2 = 4 := by
    have h := vTraceL_eq_tau_Omega R e2
    rw [htr2, he2_cent (vOmega R), hom_e2] at h
    exact h.symm
  have htau_sum : vTau R e1 + vTau R e2 = 1 := by
    have h := congrFun hsum R.unit
    simp only [vAdd, vOne, vBasis, ↓reduceIte] at h
    exact h
  have hab_eq : b + 4 * a = a * b := by
    have hq : lam2 + 4 * lam1 = lam1 * lam2 := by
      have h1 := congrArg (fun t => lam1 * lam2 * t) htau_sum
      rw [Rat.mul_one, Rat.mul_add] at h1
      have t1 : lam1 * lam2 * vTau R e1 = lam2 := by
        rw [Rat.mul_comm lam1 lam2, Rat.mul_assoc, htau1, Rat.mul_one]
      have t2 : lam1 * lam2 * vTau R e2 = 4 * lam1 := by
        rw [Rat.mul_assoc, htau2, Rat.mul_comm]
      rw [t1, t2] at h1
      exact h1
    rw [hlam1_eq, hlam2_eq] at hq
    have hq' : ((b + 4 * a : Int) : Rat) = ((a * b : Int) : Rat) := by
      simp only [Rat.intCast_add, Rat.intCast_mul]; exact hq
    exact Rat.intCast_inj.mp hq'
  -- Only (a, b) = (2, 8) or (3, 6) are possible!
  have hab_cases : (a = 2 ∧ b = 8) ∨ (a = 3 ∧ b = 6) := by
    have hprod4 : (a - 1) * (b - 4) = 4 := by
      have : (a - 1) * (b - 4) = a * b - 4 * a - b + 4 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
        omega
      omega
    have ha_le5 : a ≤ 5 := by
      by_contra hgt
      have hge6 : 6 ≤ a := by omega
      by_cases hb4 : b ≤ 4
      · have h1 : b - 4 ≤ 0 := by omega
        have h2 : (a - 1) * (b - 4) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) h1
        omega
      · have h1 : 1 ≤ b - 4 := by omega
        have h2 : 5 * 1 ≤ (a - 1) * (b - 4) := Int.mul_le_mul (by omega) h1 (by omega) (by omega)
        omega
    have ha_cases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
    rcases ha_cases with ha | ha | ha | ha | ha
    · rw [ha] at hprod4; omega
    · rw [ha] at hprod4; exact Or.inl ⟨ha, by omega⟩
    · rw [ha] at hprod4; exact Or.inr ⟨ha, by omega⟩
    · rw [ha] at hprod4; omega
    · rw [ha] at hprod4; omega
  -- Extract the integer character chi : Fin 5 → Int on the 1D ideal e1 V5
  have hchi_ex : ∀ i : Fin 5, ∃ c : Int, vMul R (vBasis i) e1 = vSmul (c : Rat) e1 := by
    intro i
    have hmem : vMul R e1 (vMul R (vBasis i) e1) = vMul R (vBasis i) e1 := by
      rw [← vMul_assoc, he1_cent (vBasis i), vMul_assoc, he1_id]
    rcases he1_1d (vMul R (vBasis i) e1) hmem with ⟨cq, hcq⟩
    have hden : cq.den = 1 := by
      apply rat_eigenval_int (fun r c => intSum 5 (fun s => (if s = i then (1 : Int) else 0) * (R.N s c r : Int))) cq e1 he1_ne
      intro k
      let zi : Fin 5 → Int := fun s => if s = i then 1 else 0
      have h1 := leftMul_int_matrix R zi e1 k
      have hbi : (fun s => (zi s : Rat)) = vBasis i := by
        funext s; dsimp only [zi, vBasis]; split <;> rfl
      rw [hbi, hcq] at h1
      exact h1.symm
    exact ⟨cq.num, by rw [← q_eq_intCast cq hden]; exact hcq⟩
  rcases fin_choice 5 _ hchi_ex with ⟨chi, hchi⟩
  have hchi_unit : chi R.unit = 1 := by
    have h1 := hchi R.unit
    change vMul R (vOne R) e1 = vSmul (chi R.unit : Rat) e1 at h1
    rw [vOne_mul] at h1
    have hdiff : vSmul ((chi R.unit : Rat) - 1) e1 = vZero := by
      funext k
      have hk := congrFun h1 k
      simp only [vSmul] at hk
      simp only [vSmul, vZero, q_sub_mul, Rat.one_mul]
      rw [← hk, q_sub_self]
    by_contra hne1
    have hne_q : (chi R.unit : Rat) - 1 ≠ 0 := fun h0 => by
      have h2 := q_sub_eq_zero h0
      exact hne1 (Rat.intCast_inj.mp h2)
    apply he1_ne; funext k
    have hk := congrFun hdiff k
    simp only [vSmul, vZero] at hk
    exact (q_mul_eq_zero hk).elim (fun h => absurd h hne_q) id
  have hchi_dual : ∀ i : Fin 5, chi (R.dual i) = chi i := by
    intro i
    have h1 := congrArg (vStar R) (hchi i)
    rw [vStar_mul, he1_star, he1_cent] at h1
    have hsb : vStar R (vBasis i) = vBasis (R.dual i) := by
      funext k; simp only [vStar, vBasis]
      by_cases hk : k = R.dual i
      · subst hk; simp [R.dual_dual]
      · have hne' : R.dual k ≠ i := fun h => hk (by rw [← h, R.dual_dual])
        simp [hk, hne']
    have hstar_smul : vStar R (vSmul (chi i : Rat) e1) = vSmul (chi i : Rat) e1 := by
      funext k; simp only [vStar, vSmul]
      have hk := congrFun he1_star k; simp only [vStar] at hk; rw [hk]
    rw [hsb, hstar_smul, hchi (R.dual i)] at h1
    by_contra hneq
    have hne_q : (chi (R.dual i) : Rat) - (chi i : Rat) ≠ 0 := fun h0 =>
      hneq (Rat.intCast_inj.mp (q_sub_eq_zero h0))
    apply he1_ne; funext k
    have hk := congrFun h1 k; simp only [vSmul] at hk
    have h0 : ((chi (R.dual i) : Rat) - (chi i : Rat)) * e1 k = 0 := by
      rw [q_sub_mul, hk, q_sub_self]
    exact (q_mul_eq_zero h0).elim (fun h => absurd h hne_q) id
  have hchi_mul : ∀ i j : Fin 5, intSum 5 (fun k => (R.N i j k : Int) * chi k) = chi i * chi j := by
    intro i j
    have h1 : vMul R (vMul R (vBasis i) (vBasis j)) e1 = vSmul ((chi i * chi j : Int) : Rat) e1 := by
      rw [vMul_assoc, hchi j, vMul_smul, hchi i]
      funext k; simp only [vSmul, Rat.intCast_mul, ← Rat.mul_assoc, Rat.mul_comm (chi i : Rat) (chi j : Rat)]
    have h2 : vMul R (vMul R (vBasis i) (vBasis j)) e1 =
              vSmul ((intSum 5 (fun k => (R.N i j k : Int) * chi k) : Int) : Rat) e1 := by
      have hbij : vMul R (vBasis i) (vBasis j) = fun t => sumFin 5 (fun k => (R.N i j k : Rat) * vBasis k t) := by
        funext t; rw [vMul_basis, sumFin_single _ t (fun k hk => by simp [vBasis, Ne.symm hk])]; simp [vBasis]
      rw [hbij, vMul_linear_comb]
      funext t; simp only [vSmul, intSum_cast, ← sumFin_mul_right]
      apply sumFin_congr; intro k
      rw [hchi k]; simp only [vSmul, Rat.intCast_mul, Rat.mul_assoc]
      rfl
    have heq := h2.symm.trans h1
    by_contra hneq
    have hne_q : ((intSum 5 (fun k => (R.N i j k : Int) * chi k) : Int) : Rat) - ((chi i * chi j : Int) : Rat) ≠ 0 :=
      fun h0 => hneq (Rat.intCast_inj.mp (q_sub_eq_zero h0))
    apply he1_ne; funext k
    have hk := congrFun heq k; simp only [vSmul] at hk
    have h0 : (((intSum 5 (fun k => (R.N i j k : Int) * chi k) : Int) : Rat) - ((chi i * chi j : Int) : Rat)) * e1 k = 0 := by
      rw [q_sub_mul, hk, q_sub_self]
    exact (q_mul_eq_zero h0).elim (fun h => absurd h hne_q) id
  -- Formula for e1 k: (a : Rat) * e1 k = (chi k : Rat)
  have he1_formula : ∀ k : Fin 5, (a : Rat) * e1 k = (chi k : Rat) := by
    intro k
    have h1 := congrArg (vTau R) (hchi (R.dual k))
    have hlhs : vTau R (vMul R (vBasis (R.dual k)) e1) = e1 k := by
      rw [vTau_mul, sumFin_single _ (R.dual k) (fun j hj => by simp [vBasis, hj])]
      simp [vBasis, R.dual_dual]
    rw [hlhs] at h1
    have h2 : (a : Rat) * e1 k = (a : Rat) * ((chi (R.dual k) : Rat) * vTau R e1) := by
      rw [h1]; rfl
    rw [h2, Rat.mul_comm (chi (R.dual k) : Rat), ← Rat.mul_assoc, ← hlam1_eq, htau1, Rat.one_mul, hchi_dual k]
  -- Norm: intSum 5 (fun k => chi k * chi k) = a
  have hchi_sq_sum : intSum 5 (fun k => chi k * chi k) = a := by
    have h1 := congrFun he1_id R.unit
    have htau_id : vTau R (vMul R e1 e1) = vTau R e1 := h1
    rw [vTau_mul] at htau_id
    have hmul := congrArg (fun t => (a : Rat) * ((a : Rat) * t)) htau_id
    have hrhs : (a : Rat) * ((a : Rat) * vTau R e1) = (a : Rat) := by
      rw [← hlam1_eq, htau1, Rat.mul_one]
    have hlhs' : (a : Rat) * ((a : Rat) * sumFin 5 (fun i => e1 i * e1 (R.dual i))) =
                 ((intSum 5 (fun k => chi k * chi k) : Int) : Rat) := by
      rw [intSum_cast, ← sumFin_mul_left, ← sumFin_mul_left]
      apply sumFin_congr; intro i
      rw [Rat.intCast_mul]
      have h4 : ∀ p x y : Rat, p * (p * (x * y)) = (p * x) * (p * y) := by
        intro p x y
        rw [Rat.mul_assoc p x (p * y), ← Rat.mul_assoc x p y, Rat.mul_comm x p, Rat.mul_assoc p x y]
      calc (a : Rat) * ((a : Rat) * (e1 i * e1 (R.dual i)))
          = ((a : Rat) * e1 i) * ((a : Rat) * e1 (R.dual i)) := h4 (a : Rat) (e1 i) (e1 (R.dual i))
        _ = (chi i : Rat) * (chi (R.dual i) : Rat) := by rw [he1_formula i, he1_formula (R.dual i)]
        _ = (chi i : Rat) * (chi i : Rat) := by rw [hchi_dual i]
    rw [hlhs', hrhs] at hmul
    exact Rat.intCast_inj.mp hmul
  -- Formula for Omega: for k ≠ R.unit, a * omZ k = (a - b) * chi k
  have hom_chi : ∀ k : Fin 5, k ≠ R.unit → a * omZ k = (a - b) * chi k := by
    intro k hk
    have h1 := congrFun hom_eq k
    have he2k : e2 k = -(e1 k) := by
      have hs := congrFun hsum k
      simp only [vAdd, vOne, vBasis, hk, ↓reduceIte] at hs
      have := congrArg (fun t => t - e1 k) hs
      rw [q_zero_sub, Rat.add_comm, q_add_sub_cancel] at this
      exact this
    simp only [vAdd, vSmul, he2k] at h1
    have h2 : (a : Rat) * vOmega R k = ((a - b) : Rat) * ((a : Rat) * e1 k) := by
      rw [h1, hlam1_eq, hlam2_eq, Rat.mul_neg, ← Rat.sub_eq_add_neg, ← q_sub_mul]
      calc (a : Rat) * (((a : Rat) - (b : Rat)) * e1 k)
          = ((a : Rat) * ((a : Rat) - (b : Rat))) * e1 k := (Rat.mul_assoc _ _ _).symm
        _ = (((a : Rat) - (b : Rat)) * (a : Rat)) * e1 k := by rw [Rat.mul_comm (a : Rat)]
        _ = ((a : Rat) - (b : Rat)) * ((a : Rat) * e1 k) := Rat.mul_assoc _ _ _
    rw [he1_formula k, ← homZ_cast] at h2
    have h3 : ((a * omZ k : Int) : Rat) = (((a - b) * chi k : Int) : Rat) := by
      simp only [Rat.intCast_mul, Rat.intCast_sub]; exact h2
    exact Rat.intCast_inj.mp h3
  -- Since a < b and omZ k ≥ 0, chi k ≤ 0 for all k ≠ R.unit!
  have ha_lt_b : a < b := by rcases hab_cases with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
  have int_sq_nonneg : ∀ x : Int, 0 ≤ x * x := by
    intro x
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hchi_nonpos : ∀ k : Fin 5, k ≠ R.unit → chi k ≤ 0 := by
    intro k hk
    have h1 := hom_chi k hk
    have hom_nn : 0 ≤ omZ k := Int.natCast_nonneg _
    have hmul_nn : 0 ≤ a * omZ k := Int.mul_nonneg (by omega) hom_nn
    rw [h1] at hmul_nn
    by_contra hpos
    have hgt : 1 ≤ chi k := by omega
    have hneg : (a - b) * chi k < 0 := Int.mul_neg_of_neg_of_pos (by omega) (by omega)
    omega
  -- Also chi k ≥ -1 for all k (since ∑ chi^2 = a ≤ 3 and chi unit^2 = 1)
  have hchi_ge_neg1 : ∀ k : Fin 5, -1 ≤ chi k := by
    intro k
    by_cases hku : k = R.unit
    · rw [hku, hchi_unit]; omega
    · by_contra hlt
      have hle2 : chi k ≤ -2 := by omega
      have hsq4 : 4 ≤ chi k * chi k := by
        have h1 : 2 ≤ -chi k := by omega
        have h2 : 2 * 2 ≤ (-chi k) * (-chi k) := Int.mul_le_mul h1 h1 (by omega) (by omega)
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h2
        omega
      -- intSum 5 (chi^2) ≥ chi R.unit^2 + chi k^2 ≥ 1 + 4 = 5 > a
      have hsum_ge : ∀ (n : Nat) (f : Fin n → Int) (p : Fin n), (∀ i, 0 ≤ f i) → f p ≤ intSum n f := by
        intro n f p hf
        induction n with
        | zero => exact Fin.elim0 p
        | succ n ih =>
          simp only [intSum]
          by_cases hp : p.val < n
          · have h1 := ih (fun i => f i.castSucc) ⟨p.val, hp⟩ (fun i => hf i.castSucc)
            have h2 := hf (Fin.last n)
            have hpeq : (⟨p.val, hp⟩ : Fin n).castSucc = p := Fin.ext rfl
            rw [hpeq] at h1; omega
          · have hpeq : p = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
            rw [hpeq]
            have hnn : ∀ m (g : Fin m → Int), (∀ i, 0 ≤ g i) → 0 ≤ intSum m g := by
              intro m g hg; induction m with
              | zero => exact Int.le_refl 0
              | succ m ih' => simp only [intSum]; have := ih' (fun i => g i.castSucc) (fun i => hg i.castSucc); have := hg (Fin.last m); omega
            have h0 := hnn n (fun i => f i.castSucc) (fun i => hf i.castSucc)
            omega
      have h4le : chi k * chi k ≤ intSum 5 (fun i => chi i * chi i) :=
        hsum_ge 5 (fun i => chi i * chi i) k (fun i => int_sq_nonneg (chi i))
      rw [hchi_sq_sum] at h4le
      rcases hab_cases with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
  -- Helper: expand intSum 5 into 5 explicit terms
  have hintSum5 : ∀ f : Fin 5 → Int, intSum 5 f = f 0 + f 1 + f 2 + f 3 + f 4 := by
    intro f; simp only [intSum, Int.zero_add]; rfl
  -- Now split into Case (2, 8) and Case (3, 6)
  rcases hab_cases with ⟨ha2, hb8⟩ | ⟨ha3, hb6⟩
  · -- CASE (a, b) = (2, 8): exactly one i0 ≠ R.unit has chi i0 = -1, others have chi = 0
    have hi0_ex : ∃ i0 : Fin 5, i0 ≠ R.unit ∧ chi i0 = -1 ∧ ∀ j : Fin 5, j ≠ R.unit → j ≠ i0 → chi j = 0 := by
      have hsq := hchi_sq_sum; rw [ha2, hintSum5] at hsq
      have hch : ∀ k : Fin 5, k = R.unit → chi k = 1 := fun k hk => by rw [hk, hchi_unit]
      have hcn : ∀ k : Fin 5, k ≠ R.unit → chi k = 0 ∨ chi k = -1 := fun k hk => by
        have h1 := hchi_nonpos k hk; have h2 := hchi_ge_neg1 k; omega
      -- Find the unique k with chi k = -1
      cases hf : findFin (fun k : Fin 5 => decide (chi k = -1)) with
      | none =>
        exfalso
        have h0 : ∀ k : Fin 5, k ≠ R.unit → chi k = 0 := by
          intro k hk
          rcases hcn k hk with h | h
          · exact h
          · have hs := findFin_none hf k; simp [h] at hs
        have hsq_term : ∀ k : Fin 5, chi k * chi k = if k = R.unit then 1 else 0 := by
          intro k; by_cases hk : k = R.unit
          · rw [hk, hchi_unit]; simp
          · rw [h0 k hk]; simp [hk]
        rw [hsq_term 0, hsq_term 1, hsq_term 2, hsq_term 3, hsq_term 4] at hsq
        have hu5 : R.unit = 0 ∨ R.unit = 1 ∨ R.unit = 2 ∨ R.unit = 3 ∨ R.unit = 4 := by
          match R.unit with
          | ⟨0,_⟩ => exact Or.inl rfl | ⟨1,_⟩ => exact Or.inr (Or.inl rfl)
          | ⟨2,_⟩ => exact Or.inr (Or.inr (Or.inl rfl))
          | ⟨3,_⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          | ⟨4,_⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        rcases hu5 with hu | hu | hu | hu | hu <;> rw [hu] at hsq <;> simp at hsq
      | some i0 =>
        have hi0_val : chi i0 = -1 := of_decide_eq_true (findFin_some hf)
        have hi0_ne : i0 ≠ R.unit := fun h => by rw [h, hchi_unit] at hi0_val; omega
        refine ⟨i0, hi0_ne, hi0_val, fun j hju hji0 => ?_⟩
        rcases hcn j hju with hj0 | hj1
        · exact hj0
        · exfalso
          -- Now R.unit, i0, j are 3 distinct elements with chi^2 = 1, so sum ≥ 3 > 2!
          have hnn : ∀ k : Fin 5, 0 ≤ chi k * chi k := fun k => int_sq_nonneg (chi k)
          have hu_sq : chi R.unit * chi R.unit = 1 := by rw [hchi_unit]; decide
          have hi_sq : chi i0 * chi i0 = 1 := by rw [hi0_val]; decide
          have hj_sq : chi j * chi j = 1 := by rw [hj1]; decide
          have hterm : ∀ k : Fin 5, (if k = R.unit ∨ k = i0 ∨ k = j then (1 : Int) else 0) ≤ chi k * chi k := by
            intro k; split
            · rename_i hm; rcases hm with rfl | rfl | rfl
              · rw [hu_sq]; exact Int.le_refl 1
              · rw [hi_sq]; exact Int.le_refl 1
              · rw [hj_sq]; exact Int.le_refl 1
            · exact hnn k
          have t0 := hterm 0; have t1 := hterm 1; have t2 := hterm 2; have t3 := hterm 3; have t4 := hterm 4
          have hdec : ∀ (p q r : Fin 5), p ≠ q → r ≠ q → r ≠ p →
              (if (0 : Fin 5) = q ∨ (0 : Fin 5) = p ∨ (0 : Fin 5) = r then (1 : Int) else 0) +
              (if (1 : Fin 5) = q ∨ (1 : Fin 5) = p ∨ (1 : Fin 5) = r then (1 : Int) else 0) +
              (if (2 : Fin 5) = q ∨ (2 : Fin 5) = p ∨ (2 : Fin 5) = r then (1 : Int) else 0) +
              (if (3 : Fin 5) = q ∨ (3 : Fin 5) = p ∨ (3 : Fin 5) = r then (1 : Int) else 0) +
              (if (4 : Fin 5) = q ∨ (4 : Fin 5) = p ∨ (4 : Fin 5) = r then (1 : Int) else 0) = 3 := by decide
          have h3le := hdec i0 R.unit j hi0_ne hju hji0
          omega
    rcases hi0_ex with ⟨i0, hi0_ne, hchi_i0, hchi_other⟩
    have hi0_dual : R.dual i0 = i0 := by
      have hd := hchi_dual i0; rw [hchi_i0] at hd
      by_contra hne'
      have hdu : R.dual i0 ≠ R.unit := fun h => hi0_ne (by have := congrArg R.dual h; rw [R.dual_dual, R.dual_unit] at this; exact this)
      have h0 := hchi_other (R.dual i0) hdu hne'
      omega
    -- Values of omZ k: omZ i0 = 3, omZ j = 0 for j ∉ {R.unit, i0}
    have hom_i0 : omZ i0 = 3 := by
      have h := hom_chi i0 hi0_ne; rw [ha2, hb8, hchi_i0] at h; omega
    have hom_other : ∀ j : Fin 5, j ≠ R.unit → j ≠ i0 → omZ j = 0 := by
      intro j hju hji0
      have h := hom_chi j hju; rw [ha2, hb8, hchi_other j hju hji0] at h; omega
    -- Hence R.N x (R.dual x) j = 0 for all x and all j ∉ {R.unit, i0}
    have hN_xx_other : ∀ x j : Fin 5, j ≠ R.unit → j ≠ i0 → R.N x (R.dual x) j = 0 := by
      intro x j hju hji0
      have h0 := hom_other j hju hji0
      dsimp only [omZ] at h0
      have hnat : finSum 5 (fun i => R.N i (R.dual i) j) = 0 := by omega
      have h5 : R.N 0 (R.dual 0) j + R.N 1 (R.dual 1) j + R.N 2 (R.dual 2) j +
                R.N 3 (R.dual 3) j + R.N 4 (R.dual 4) j = 0 := by
        have h' : 0 + R.N 0 (R.dual 0) j + R.N 1 (R.dual 1) j + R.N 2 (R.dual 2) j +
                  R.N 3 (R.dual 3) j + R.N 4 (R.dual 4) j = 0 := hnat
        omega
      have hx5 : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
        match x with
        | ⟨0,_⟩ => exact Or.inl rfl | ⟨1,_⟩ => exact Or.inr (Or.inl rfl)
        | ⟨2,_⟩ => exact Or.inr (Or.inr (Or.inl rfl))
        | ⟨3,_⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | ⟨4,_⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      rcases hx5 with rfl | rfl | rfl | rfl | rfl <;> omega
    -- For j ∉ {R.unit, i0}, chi(j) * chi(dual j) = 0 gives R.N j (R.dual j) i0 = 1
    have hN_jj_i0 : ∀ j : Fin 5, j ≠ R.unit → j ≠ i0 → R.N j (R.dual j) i0 = 1 := by
      intro j hju hji0
      have hmul := hchi_mul j (R.dual j)
      rw [hchi_dual j, hchi_other j hju hji0] at hmul
      have hterm : ∀ k : Fin 5, (R.N j (R.dual j) k : Int) * chi k =
          if k = R.unit then 1 else if k = i0 then -(R.N j (R.dual j) i0 : Int) else 0 := by
        intro k
        by_cases hku : k = R.unit
        · subst hku; rw [R.dual_unit_coeff, R.dual_dual, hchi_unit]; simp
        · by_cases hki : k = i0
          · subst hki; rw [hchi_i0]; simp [hku]
          · rw [hchi_other k hku hki]; simp [hku, hki]
      rw [hintSum5, hterm 0, hterm 1, hterm 2, hterm 3, hterm 4] at hmul
      have hsum_val : ∀ (u i : Fin 5) (c : Int), u ≠ i →
          (if (0 : Fin 5) = u then (1 : Int) else if (0 : Fin 5) = i then -c else 0) +
          (if (1 : Fin 5) = u then (1 : Int) else if (1 : Fin 5) = i then -c else 0) +
          (if (2 : Fin 5) = u then (1 : Int) else if (2 : Fin 5) = i then -c else 0) +
          (if (3 : Fin 5) = u then (1 : Int) else if (3 : Fin 5) = i then -c else 0) +
          (if (4 : Fin 5) = u then (1 : Int) else if (4 : Fin 5) = i then -c else 0) = 1 - c := by
        intro u i c hui
        match u, i with
        | ⟨0,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ | ⟨4,_⟩, ⟨4,_⟩ => exact absurd rfl hui
        | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩ | ⟨0,_⟩, ⟨4,_⟩
        | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩ | ⟨1,_⟩, ⟨4,_⟩
        | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨3,_⟩ | ⟨2,_⟩, ⟨4,_⟩
        | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨4,_⟩
        | ⟨4,_⟩, ⟨0,_⟩ | ⟨4,_⟩, ⟨1,_⟩ | ⟨4,_⟩, ⟨2,_⟩ | ⟨4,_⟩, ⟨3,_⟩ => simp; omega
      rw [hsum_val R.unit i0 (R.N j (R.dual j) i0 : Int) hi0_ne.symm] at hmul
      omega
    -- Hence R.N i0 i0 i0 = 0 (since omZ i0 = 3 and the 3 other elements each contribute 1)
    have hN_i0_i0_i0 : R.N i0 i0 i0 = 0 := by
      have hom_i0' := hom_i0; dsimp only [omZ] at hom_i0'
      have hnat : finSum 5 (fun x => R.N x (R.dual x) i0) = 3 := by omega
      have h5 : R.N 0 (R.dual 0) i0 + R.N 1 (R.dual 1) i0 + R.N 2 (R.dual 2) i0 +
                R.N 3 (R.dual 3) i0 + R.N 4 (R.dual 4) i0 = 3 := by
        have h' : 0 + R.N 0 (R.dual 0) i0 + R.N 1 (R.dual 1) i0 + R.N 2 (R.dual 2) i0 +
                  R.N 3 (R.dual 3) i0 + R.N 4 (R.dual 4) i0 = 3 := hnat
        omega
      have hval : ∀ x : Fin 5, R.N x (R.dual x) i0 =
          if x = R.unit then 0 else if x = i0 then R.N i0 i0 i0 else 1 := by
        intro x
        by_cases hxu : x = R.unit
        · subst hxu; rw [R.unit_left]; simp [hi0_ne.symm, R.dual_unit]
        · by_cases hxi : x = i0
          · subst hxi; rw [hi0_dual]; simp [hxu]
          · rw [hN_jj_i0 x hxu hxi]; simp [hxu, hxi]
      rw [hval 0, hval 1, hval 2, hval 3, hval 4] at h5
      have hsum5 : ∀ (u i : Fin 5) (c : Nat), u ≠ i →
          (if (0 : Fin 5) = u then 0 else if (0 : Fin 5) = i then c else 1) +
          (if (1 : Fin 5) = u then 0 else if (1 : Fin 5) = i then c else 1) +
          (if (2 : Fin 5) = u then 0 else if (2 : Fin 5) = i then c else 1) +
          (if (3 : Fin 5) = u then 0 else if (3 : Fin 5) = i then c else 1) +
          (if (4 : Fin 5) = u then 0 else if (4 : Fin 5) = i then c else 1) = c + 3 := by
        intro u i c hui
        match u, i with
        | ⟨0,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ | ⟨4,_⟩, ⟨4,_⟩ => exact absurd rfl hui
        | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩ | ⟨0,_⟩, ⟨4,_⟩
        | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩ | ⟨1,_⟩, ⟨4,_⟩
        | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨3,_⟩ | ⟨2,_⟩, ⟨4,_⟩
        | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨4,_⟩
        | ⟨4,_⟩, ⟨0,_⟩ | ⟨4,_⟩, ⟨1,_⟩ | ⟨4,_⟩, ⟨2,_⟩ | ⟨4,_⟩, ⟨3,_⟩ => simp <;> omega
      rw [hsum5 R.unit i0 (R.N i0 i0 i0) hi0_ne.symm] at h5
      omega
    -- Therefore b_{i0} * b_{i0} = 1!
    have hbi0_sq : vMul R (vBasis i0) (vBasis i0) = vOne R := by
      rw [vMul_basis]; funext k; simp only [vOne, vBasis]
      by_cases hku : k = R.unit
      · subst hku; rw [R.dual_unit_coeff, hi0_dual]; simp
      · by_cases hki : k = i0
        · subst hki; rw [hN_i0_i0_i0]; simp [hku]
        · have h0 := hN_xx_other i0 k hku hki; rw [hi0_dual] at h0; rw [h0]; simp [hku]
    -- Hence for j ∉ {R.unit, i0}, b_{i0} * b_j = b_j = b_j * b_{i0}
    have hN_i0_j : ∀ j k : Fin 5, j ≠ R.unit → j ≠ i0 → R.N i0 j k = if k = j then 1 else 0 := by
      intro j k hju hji0
      -- ∑_t (R.N i0 j t)^2 = vTau ((b_{i0} b_j)(b_{i0} b_j)^*) = vTau (b_j b_j^*) = 1
      have hsq1 : finSum 5 (fun t => R.N i0 j t * R.N i0 j t) = 1 := by
        have hq : sumFin 5 (fun t => (R.N i0 j t : Rat) * (R.N i0 j t : Rat)) = 1 := by
          have h1 := vTau_mul_star R (vMul R (vBasis i0) (vBasis j))
          have h2 : sumFin 5 (fun t => (R.N i0 j t : Rat) * (R.N i0 j t : Rat)) =
              sumFin 5 (fun t => vMul R (vBasis i0) (vBasis j) t * vMul R (vBasis i0) (vBasis j) t) := by
            rw [vMul_basis]
          rw [h2, ← h1, vStar_mul]
          have hsb : ∀ a : Fin 5, vStar R (vBasis a) = vBasis (R.dual a) := by
            intro a; funext t; simp only [vStar, vBasis]
            by_cases ht : t = R.dual a
            · subst ht; simp [R.dual_dual]
            · have hne' : R.dual t ≠ a := fun h => ht (by rw [← h, R.dual_dual])
              simp [ht, hne']
          rw [hsb i0, hsb j, hi0_dual]
          rw [vTau_mul_comm R (vMul R (vBasis i0) (vBasis j)) (vMul R (vBasis (R.dual j)) (vBasis i0))]
          rw [vMul_assoc R (vBasis (R.dual j)) (vBasis i0) (vMul R (vBasis i0) (vBasis j))]
          rw [← vMul_assoc R (vBasis i0) (vBasis i0) (vBasis j), hbi0_sq, vOne_mul]
          rw [vMul_basis]; simp only [vTau, R.dual_unit_coeff, R.dual_dual, ↓reduceIte]; rfl
        have hc := finSum_natCast (fun t : Fin 5 => R.N i0 j t * R.N i0 j t)
        simp only [Rat.natCast_mul] at hc; rw [← hc] at hq
        have h1 : ((finSum 5 (fun t => R.N i0 j t * R.N i0 j t) : Int) : Rat) = ((1 : Int) : Rat) := hq
        have hint := Rat.intCast_inj.mp h1; omega
      have hdiag : R.N i0 j j = 1 := by
        have hf2 : R.N i0 j j = R.N j (R.dual j) i0 := by
          have h := frob_left R j (R.dual j) i0
          rw [hi0_dual, R.dual_dual] at h
          exact h.symm
        rw [hf2, hN_jj_i0 j hju hji0]
      by_cases hkj : k = j
      · subst hkj; simp [hdiag]
      · simp only [hkj, ↓reduceIte]
        have h5 : R.N i0 j 0 * R.N i0 j 0 + R.N i0 j 1 * R.N i0 j 1 + R.N i0 j 2 * R.N i0 j 2 +
                  R.N i0 j 3 * R.N i0 j 3 + R.N i0 j 4 * R.N i0 j 4 = 1 := by
          have h' : 0 + R.N i0 j 0 * R.N i0 j 0 + R.N i0 j 1 * R.N i0 j 1 + R.N i0 j 2 * R.N i0 j 2 +
                    R.N i0 j 3 * R.N i0 j 3 + R.N i0 j 4 * R.N i0 j 4 = 1 := hsq1
          omega
        have hsq_zero : R.N i0 j k * R.N i0 j k = 0 := by
          have hj5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
            match j with
            | ⟨0,_⟩ => exact Or.inl rfl | ⟨1,_⟩ => exact Or.inr (Or.inl rfl)
            | ⟨2,_⟩ => exact Or.inr (Or.inr (Or.inl rfl))
            | ⟨3,_⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            | ⟨4,_⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
            match k with
            | ⟨0,_⟩ => exact Or.inl rfl | ⟨1,_⟩ => exact Or.inr (Or.inl rfl)
            | ⟨2,_⟩ => exact Or.inr (Or.inr (Or.inl rfl))
            | ⟨3,_⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            | ⟨4,_⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          rcases hj5 with rfl | rfl | rfl | rfl | rfl <;>
          rcases hk5 with rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hkj | (rw [hdiag] at h5; omega)
        exact (Nat.mul_eq_zero.mp hsq_zero).elim id id
    have hN_j_i0 : ∀ j k : Fin 5, j ≠ R.unit → j ≠ i0 → R.N j i0 k = if k = j then 1 else 0 := by
      intro j k hju hji0
      have ha_inv : R.N j i0 k = R.N i0 (R.dual j) (R.dual k) := by
        calc R.N j i0 k = R.N (R.dual i0) (R.dual j) (R.dual k) := (R.anti_inv j i0 k).symm
          _ = R.N i0 (R.dual j) (R.dual k) := by rw [hi0_dual]
      rw [ha_inv]
      have hdu : R.dual j ≠ R.unit := fun h => hju (by have := congrArg R.dual h; rw [R.dual_dual, R.dual_unit] at this; exact this)
      have hdi : R.dual j ≠ i0 := fun h => hji0 (by have := congrArg R.dual h; rw [R.dual_dual, hi0_dual] at this; exact this)
      rw [hN_i0_j (R.dual j) (R.dual k) hdu hdi]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hne' : R.dual k ≠ R.dual j := fun h => hkj (dual_inj R h)
        simp [hkj, hne']
    -- Now prove R is commutative, contradicting hnc!
    apply hnc
    -- If all elements are self-dual, comm_of_all_self_dual finishes immediately
    cases hsd : findFin (fun x : Fin 5 => decide (R.dual x ≠ x)) with
    | none =>
      apply comm_of_all_self_dual R
      intro x; by_contra hne'
      have hs := findFin_none hsd x; simp [hne'] at hs
    | some x =>
      have hx_nsd : R.dual x ≠ x := of_decide_eq_true (findFin_some hsd)
      have hx_ne_u : x ≠ R.unit := fun h => hx_nsd (by rw [h, R.dual_unit])
      have hx_ne_i0 : x ≠ i0 := fun h => hx_nsd (by rw [h, hi0_dual])
      have hdx_ne_u : R.dual x ≠ R.unit := fun h => hx_ne_u (by have := congrArg R.dual h; rw [R.dual_dual, R.dual_unit] at this; exact this)
      have hdx_ne_i0 : R.dual x ≠ i0 := fun h => hx_ne_i0 (by have := congrArg R.dual h; rw [R.dual_dual, hi0_dual] at this; exact this)
      -- The 5th element y is distinct from R.unit, i0, x, R.dual x, and must be self-dual!
      have hy_ex : ∃ y : Fin 5, y ≠ R.unit ∧ y ≠ i0 ∧ y ≠ x ∧ y ≠ R.dual x := by
        cases hf : findFin (fun y : Fin 5 => decide (y ≠ R.unit ∧ y ≠ i0 ∧ y ≠ x ∧ y ≠ R.dual x)) with
        | some y => exact ⟨y, of_decide_eq_true (findFin_some hf)⟩
        | none =>
          exfalso
          have hmem : ∀ z : Fin 5, z = R.unit ∨ z = i0 ∨ z = x ∨ z = R.dual x := by
            intro z; by_contra hn
            have hs := findFin_none hf z
            have h1 : z ≠ R.unit := fun h => hn (Or.inl h)
            have h2 : z ≠ i0 := fun h => hn (Or.inr (Or.inl h))
            have h3 : z ≠ x := fun h => hn (Or.inr (Or.inr (Or.inl h)))
            have h4 : z ≠ R.dual x := fun h => hn (Or.inr (Or.inr (Or.inr h)))
            simp [h1, h2, h3, h4] at hs
          let g : Fin 5 → Fin 4 := fun z =>
            if z = R.unit then 0 else if z = i0 then 1 else if z = x then 2 else 3
          rcases pigeonhole_fin 4 g with ⟨p, q, hpq, hgeq⟩
          dsimp [g] at hgeq
          have hsame : p = q := by
            by_cases pu : p = R.unit <;> by_cases qu : q = R.unit
            · rw [pu, qu]
            · rw [if_pos pu, if_neg qu] at hgeq
              split at hgeq
              · exact absurd hgeq (by decide)
              · split at hgeq <;> exact absurd hgeq (by decide)
            · rw [if_neg pu, if_pos qu] at hgeq
              split at hgeq
              · exact absurd hgeq (by decide)
              · split at hgeq <;> exact absurd hgeq (by decide)
            · rw [if_neg pu, if_neg qu] at hgeq
              by_cases pi : p = i0 <;> by_cases qi : q = i0
              · rw [pi, qi]
              · rw [if_pos pi, if_neg qi] at hgeq
                split at hgeq <;> exact absurd hgeq (by decide)
              · rw [if_neg pi, if_pos qi] at hgeq
                split at hgeq <;> exact absurd hgeq (by decide)
              · rw [if_neg pi, if_neg qi] at hgeq
                by_cases px : p = x <;> by_cases qx : q = x
                · rw [px, qx]
                · rw [if_pos px, if_neg qx] at hgeq
                  exact absurd hgeq (by decide)
                · rw [if_neg px, if_pos qx] at hgeq
                  exact absurd hgeq (by decide)
                · have hp4 : p = R.dual x := by
                    rcases hmem p with h | h | h | h
                    · exact absurd h pu
                    · exact absurd h pi
                    · exact absurd h px
                    · exact h
                  have hq4 : q = R.dual x := by
                    rcases hmem q with h | h | h | h
                    · exact absurd h qu
                    · exact absurd h qi
                    · exact absurd h qx
                    · exact h
                  rw [hp4, hq4]
          exact hpq hsame
      rcases hy_ex with ⟨y, hy_u, hy_i0, hy_x, hy_dx⟩
      have hall5 : ∀ z : Fin 5, z = R.unit ∨ z = i0 ∨ z = x ∨ z = R.dual x ∨ z = y := by
        intro z
        by_cases h1 : z = R.unit; · exact Or.inl h1
        by_cases h2 : z = i0; · exact Or.inr (Or.inl h2)
        by_cases h3 : z = x; · exact Or.inr (Or.inr (Or.inl h3))
        by_cases h4 : z = R.dual x; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        by_cases h5 : z = y; · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
        exfalso
        let f6 : Fin 6 → Fin 5 := fun k => match k with
          | ⟨0,_⟩ => R.unit | ⟨1,_⟩ => i0 | ⟨2,_⟩ => x | ⟨3,_⟩ => R.dual x | ⟨4,_⟩ => y | ⟨5,_⟩ => z
        rcases pigeonhole_fin 5 f6 with ⟨p, q, hpq, hfeq⟩
        have hne_pair : ∀ (a b : Fin 6), a ≠ b → f6 a ≠ f6 b := by
          intro a b hab
          match a, b with
          | ⟨0,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ | ⟨4,_⟩, ⟨4,_⟩ | ⟨5,_⟩, ⟨5,_⟩ => exact absurd rfl hab
          | ⟨0,_⟩, ⟨1,_⟩ => exact hi0_ne.symm | ⟨1,_⟩, ⟨0,_⟩ => exact hi0_ne
          | ⟨0,_⟩, ⟨2,_⟩ => exact hx_ne_u.symm | ⟨2,_⟩, ⟨0,_⟩ => exact hx_ne_u
          | ⟨0,_⟩, ⟨3,_⟩ => exact hdx_ne_u.symm | ⟨3,_⟩, ⟨0,_⟩ => exact hdx_ne_u
          | ⟨0,_⟩, ⟨4,_⟩ => exact hy_u.symm | ⟨4,_⟩, ⟨0,_⟩ => exact hy_u
          | ⟨0,_⟩, ⟨5,_⟩ => exact Ne.symm h1 | ⟨5,_⟩, ⟨0,_⟩ => exact h1
          | ⟨1,_⟩, ⟨2,_⟩ => exact hx_ne_i0.symm | ⟨2,_⟩, ⟨1,_⟩ => exact hx_ne_i0
          | ⟨1,_⟩, ⟨3,_⟩ => exact hdx_ne_i0.symm | ⟨3,_⟩, ⟨1,_⟩ => exact hdx_ne_i0
          | ⟨1,_⟩, ⟨4,_⟩ => exact hy_i0.symm | ⟨4,_⟩, ⟨1,_⟩ => exact hy_i0
          | ⟨1,_⟩, ⟨5,_⟩ => exact Ne.symm h2 | ⟨5,_⟩, ⟨1,_⟩ => exact h2
          | ⟨2,_⟩, ⟨3,_⟩ => exact hx_nsd.symm | ⟨3,_⟩, ⟨2,_⟩ => exact hx_nsd
          | ⟨2,_⟩, ⟨4,_⟩ => exact hy_x.symm | ⟨4,_⟩, ⟨2,_⟩ => exact hy_x
          | ⟨2,_⟩, ⟨5,_⟩ => exact Ne.symm h3 | ⟨5,_⟩, ⟨2,_⟩ => exact h3
          | ⟨3,_⟩, ⟨4,_⟩ => exact hy_dx.symm | ⟨4,_⟩, ⟨3,_⟩ => exact hy_dx
          | ⟨3,_⟩, ⟨5,_⟩ => exact Ne.symm h4 | ⟨5,_⟩, ⟨3,_⟩ => exact h4
          | ⟨4,_⟩, ⟨5,_⟩ => exact Ne.symm h5 | ⟨5,_⟩, ⟨4,_⟩ => exact h5
        exact hne_pair p q hpq hfeq
      have hy_dual : R.dual y = y := by
        rcases hall5 (R.dual y) with h | h | h | h | h
        · exfalso; exact hy_u (by have := congrArg R.dual h; rw [R.dual_dual, R.dual_unit] at this; exact this)
        · exfalso; exact hy_i0 (by have := congrArg R.dual h; rw [R.dual_dual, hi0_dual] at this; exact this)
        · exfalso; exact hy_dx (by have := congrArg R.dual h; rw [R.dual_dual] at this; exact this)
        · exfalso; exact hy_x (by have := congrArg R.dual h; rw [R.dual_dual, R.dual_dual] at this; exact this)
        · exact h
      -- Show R.N x y k = R.N y x k for all k ∈ {R.unit, i0, x, R.dual x, y}
      have hxy_comm : ∀ k : Fin 5, R.N x y k = R.N y x k := by
        intro k
        rcases hall5 k with hk | hk | hk | hk | hk
        · rw [hk, R.dual_unit_coeff, R.dual_unit_coeff, hy_dual]; simp [hy_x.symm, hy_dx]
        · rw [hk]
          have h1 : R.N x y i0 = 0 := by
            rw [frob_left R x y i0, hi0_dual, hy_dual, hN_i0_j x y hx_ne_u hx_ne_i0]; simp [hy_x]
          have h2 : R.N y x i0 = 0 := by
            rw [frob_right R y x i0, hi0_dual, hy_dual, hN_j_i0 x y hx_ne_u hx_ne_i0]; simp [hy_x]
          rw [h1, h2]
        · rw [hk]
          have h1 : R.N x y x = 0 := by
            rw [frob_left R x y x, hy_dual]
            have := hN_xx_other (R.dual x) y hy_u hy_i0; rw [R.dual_dual] at this; exact this
          have h2 : R.N y x x = 0 := by
            rw [frob_right R y x x, hy_dual]
            exact hN_xx_other x y hy_u hy_i0
          rw [h1, h2]
        · rw [hk]
          have h := frob_left R y x (R.dual x)
          rw [R.dual_dual] at h
          exact h.symm
        · rw [hk]
          have h1 : R.N x y y = 0 := by
            rw [frob_right R x y y, hy_dual]
            have := hN_xx_other y (R.dual x) hdx_ne_u hdx_ne_i0; rw [hy_dual] at this; exact this
          have h2 : R.N y x y = 0 := by
            rw [frob_left R y x y, hy_dual]
            have := hN_xx_other y (R.dual x) hdx_ne_u hdx_ne_i0; rw [hy_dual] at this; exact this
          rw [h1, h2]
      have hdxy_comm : ∀ k : Fin 5, R.N (R.dual x) y k = R.N y (R.dual x) k := by
        intro k
        calc R.N (R.dual x) y k = R.N (R.dual y) (R.dual (R.dual x)) (R.dual k) := (R.anti_inv (R.dual x) y k).symm
          _ = R.N y x (R.dual k) := by rw [hy_dual, R.dual_dual]
          _ = R.N x y (R.dual k) := (hxy_comm (R.dual k)).symm
          _ = R.N (R.dual y) (R.dual x) (R.dual (R.dual k)) := (R.anti_inv x y (R.dual k)).symm
          _ = R.N y (R.dual x) k := by rw [hy_dual, R.dual_dual]
      have hxdx_comm : ∀ k : Fin 5, R.N x (R.dual x) k = R.N (R.dual x) x k := by
        intro k
        by_cases hku : k = R.unit
        · subst hku; rw [R.dual_unit_coeff, R.dual_unit_coeff, R.dual_dual]; simp
        · by_cases hki : k = i0
          · subst hki
            have h1 := hN_jj_i0 x hx_ne_u hx_ne_i0
            have h2 := hN_jj_i0 (R.dual x) hdx_ne_u hdx_ne_i0
            rw [R.dual_dual] at h2; rw [h1, h2]
          · have h1 := hN_xx_other x k hku hki
            have h2 := hN_xx_other (R.dual x) k hku hki
            rw [R.dual_dual] at h2; rw [h1, h2]
      -- Now check all pairs (p, q) ∈ {R.unit, i0, x, R.dual x, y}²
      intro p q k
      rcases hall5 p with hp | hp | hp | hp | hp
      · rw [hp, R.unit_left, R.unit_right]
      · rcases hall5 q with hq | hq | hq | hq | hq
        · rw [hp, hq, R.unit_left, R.unit_right]
        · rw [hp, hq]
        · rw [hp, hq, hN_i0_j x k hx_ne_u hx_ne_i0, hN_j_i0 x k hx_ne_u hx_ne_i0]
        · rw [hp, hq, hN_i0_j (R.dual x) k hdx_ne_u hdx_ne_i0, hN_j_i0 (R.dual x) k hdx_ne_u hdx_ne_i0]
        · rw [hp, hq, hN_i0_j y k hy_u hy_i0, hN_j_i0 y k hy_u hy_i0]
      · rcases hall5 q with hq | hq | hq | hq | hq
        · rw [hp, hq, R.unit_left, R.unit_right]
        · rw [hp, hq, hN_j_i0 x k hx_ne_u hx_ne_i0, hN_i0_j x k hx_ne_u hx_ne_i0]
        · rw [hp, hq]
        · rw [hp, hq]; exact hxdx_comm k
        · rw [hp, hq]; exact hxy_comm k
      · rcases hall5 q with hq | hq | hq | hq | hq
        · rw [hp, hq, R.unit_left, R.unit_right]
        · rw [hp, hq, hN_j_i0 (R.dual x) k hdx_ne_u hdx_ne_i0, hN_i0_j (R.dual x) k hdx_ne_u hdx_ne_i0]
        · rw [hp, hq]; exact (hxdx_comm k).symm
        · rw [hp, hq]
        · rw [hp, hq]; exact hdxy_comm k
      · rcases hall5 q with hq | hq | hq | hq | hq
        · rw [hp, hq, R.unit_left, R.unit_right]
        · rw [hp, hq, hN_j_i0 y k hy_u hy_i0, hN_i0_j y k hy_u hy_i0]
        · rw [hp, hq]; exact (hxy_comm k).symm
        · rw [hp, hq]; exact (hdxy_comm k).symm
        · rw [hp, hq]
  · -- CASE (a, b) = (3, 6): exactly two distinct i1, i2 ≠ R.unit have chi = -1, and two have chi = 0
    have htwo : ∃ i1 i2 j1 : Fin 5,
        i1 ≠ R.unit ∧ i2 ≠ R.unit ∧ i1 ≠ i2 ∧
        chi i1 = -1 ∧ chi i2 = -1 ∧ chi j1 = 0 ∧
        (∀ k : Fin 5, k ≠ R.unit → k ≠ i1 → k ≠ i2 → chi k = 0) := by
      have hsq := hchi_sq_sum; rw [ha3, hintSum5] at hsq
      have hcn : ∀ k : Fin 5, k ≠ R.unit → chi k = 0 ∨ chi k = -1 := fun k hk => by
        have h1 := hchi_nonpos k hk; have h2 := hchi_ge_neg1 k; omega
      cases hf1 : findFin (fun k : Fin 5 => decide (chi k = -1)) with
      | none =>
        exfalso
        have hsq_t : ∀ k : Fin 5, chi k * chi k = if k = R.unit then 1 else 0 := by
          intro k; by_cases hk : k = R.unit
          · rw [hk, hchi_unit]; simp
          · rcases hcn k hk with h | h
            · rw [h]; simp [hk]
            · have hs := findFin_none hf1 k; simp [h] at hs
        rw [hsq_t 0, hsq_t 1, hsq_t 2, hsq_t 3, hsq_t 4] at hsq
        have hu5 : R.unit = 0 ∨ R.unit = 1 ∨ R.unit = 2 ∨ R.unit = 3 ∨ R.unit = 4 := by
          match R.unit with
          | ⟨0,_⟩ => exact Or.inl rfl | ⟨1,_⟩ => exact Or.inr (Or.inl rfl)
          | ⟨2,_⟩ => exact Or.inr (Or.inr (Or.inl rfl))
          | ⟨3,_⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          | ⟨4,_⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        rcases hu5 with hu | hu | hu | hu | hu <;> rw [hu] at hsq <;> simp at hsq
      | some i1 =>
        have hi1_val : chi i1 = -1 := of_decide_eq_true (findFin_some hf1)
        have hi1_u : i1 ≠ R.unit := fun h => by rw [h, hchi_unit] at hi1_val; omega
        cases hf2 : findFin (fun k : Fin 5 => decide (k ≠ i1 ∧ chi k = -1)) with
        | none =>
          exfalso
          have hsq_t : ∀ k : Fin 5, chi k * chi k = if k = R.unit ∨ k = i1 then 1 else 0 := by
            intro k; by_cases hku : k = R.unit
            · rw [hku, hchi_unit]; simp
            · by_cases hki : k = i1
              · rw [hki, hi1_val]; simp
              · rcases hcn k hku with h | h
                · rw [h]; simp [hku, hki]
                · have hs := findFin_none hf2 k; simp [hki, h] at hs
          rw [hsq_t 0, hsq_t 1, hsq_t 2, hsq_t 3, hsq_t 4] at hsq
          have hsum2 : ∀ (u i : Fin 5), u ≠ i →
              (if (0 : Fin 5) = u ∨ (0 : Fin 5) = i then (1 : Int) else 0) +
              (if (1 : Fin 5) = u ∨ (1 : Fin 5) = i then (1 : Int) else 0) +
              (if (2 : Fin 5) = u ∨ (2 : Fin 5) = i then (1 : Int) else 0) +
              (if (3 : Fin 5) = u ∨ (3 : Fin 5) = i then (1 : Int) else 0) +
              (if (4 : Fin 5) = u ∨ (4 : Fin 5) = i then (1 : Int) else 0) = 2 := by decide
          rw [hsum2 R.unit i1 hi1_u.symm] at hsq; omega
        | some i2 =>
          have hi2_spec := of_decide_eq_true (findFin_some hf2)
          have hi2_ne1 : i2 ≠ i1 := hi2_spec.1
          have hi2_val : chi i2 = -1 := hi2_spec.2
          have hi2_u : i2 ≠ R.unit := fun h => by rw [h, hchi_unit] at hi2_val; omega
          have hrest0 : ∀ k : Fin 5, k ≠ R.unit → k ≠ i1 → k ≠ i2 → chi k = 0 := by
            intro k hku hki1 hki2
            rcases hcn k hku with h | h
            · exact h
            · exfalso
              have hnn : ∀ t : Fin 5, 0 ≤ chi t * chi t := fun t => int_sq_nonneg (chi t)
              have hterm : ∀ t : Fin 5,
                  (if t = R.unit then (1 : Int) else 0) + (if t = i1 then 1 else 0) +
                  (if t = i2 then 1 else 0) + (if t = k then 1 else 0) ≤ chi t * chi t := by
                intro t
                by_cases h1 : t = R.unit
                · subst h1; simp [hi1_u.symm, hi2_u.symm, hku.symm, hchi_unit]
                · by_cases h2 : t = i1
                  · subst h2; simp [h1, hi2_ne1.symm, hki1.symm, hi1_val]
                  · by_cases h3 : t = i2
                    · subst h3; simp [h1, h2, hki2.symm, hi2_val]
                    · by_cases h4 : t = k
                      · subst h4; simp [h1, h2, h3, h]
                      · simp only [h1, h2, h3, h4, ↓reduceIte]; have := hnn t; omega
              have t0 := hterm 0; have t1 := hterm 1; have t2 := hterm 2; have t3 := hterm 3; have t4 := hterm 4
              have hs1 : ∀ p : Fin 5,
                  (if (0 : Fin 5) = p then (1 : Int) else 0) + (if (1 : Fin 5) = p then 1 else 0) +
                  (if (2 : Fin 5) = p then 1 else 0) + (if (3 : Fin 5) = p then 1 else 0) +
                  (if (4 : Fin 5) = p then 1 else 0) = 1 := by decide
              have s0 := hs1 R.unit; have s1 := hs1 i1; have s2 := hs1 i2; have s3 := hs1 k
              omega
          -- Pick j1 ∉ {R.unit, i1, i2}
          cases hf3 : findFin (fun k : Fin 5 => decide (k ≠ R.unit ∧ k ≠ i1 ∧ k ≠ i2)) with
          | some j1 =>
            have hj1 := of_decide_eq_true (findFin_some hf3)
            exact ⟨i1, i2, j1, hi1_u, hi2_u, hi2_ne1.symm, hi1_val, hi2_val,
                   hrest0 j1 hj1.1 hj1.2.1 hj1.2.2, hrest0⟩
          | none =>
            exfalso
            have hsum3 : ∀ (a b c : Fin 5), ∃ d : Fin 5, d ≠ a ∧ d ≠ b ∧ d ≠ c := by decide
            rcases hsum3 R.unit i1 i2 with ⟨d, hd1, hd2, hd3⟩
            have hs := findFin_none hf3 d; simp [hd1, hd2, hd3] at hs
    rcases htwo with ⟨i1, i2, j1, hi1_u, hi2_u, hi12_ne, hchi_i1, hchi_i2, hchi_j1, hchi_rest⟩
    -- Step 1: Show R.dual i1 = i2 using chi(i1) * chi(i2) = 1
    have hdual_12 : R.dual i1 = i2 := by
      have hmul := hchi_mul i1 i2
      rw [hchi_i1, hchi_i2] at hmul
      have hle_u : intSum 5 (fun k => (R.N i1 i2 k : Int) * chi k) ≤ (R.N i1 i2 R.unit : Int) := by
        rw [hintSum5]
        have hterm : ∀ k : Fin 5, (R.N i1 i2 k : Int) * chi k ≤ if k = R.unit then (R.N i1 i2 R.unit : Int) else 0 := by
          intro k; by_cases hku : k = R.unit
          · subst hku; rw [hchi_unit]; simp
          · simp only [hku, ↓reduceIte]
            exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (hchi_nonpos k hku)
        have t0 := hterm 0; have t1 := hterm 1; have t2 := hterm 2; have t3 := hterm 3; have t4 := hterm 4
        have hsum_u : ∀ (u : Fin 5) (c : Int),
            (if (0 : Fin 5) = u then c else 0) + (if (1 : Fin 5) = u then c else 0) +
            (if (2 : Fin 5) = u then c else 0) + (if (3 : Fin 5) = u then c else 0) +
            (if (4 : Fin 5) = u then c else 0) = c := by
          intro u c; match u with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => simp
        have hsu := hsum_u R.unit (R.N i1 i2 R.unit : Int)
        omega
      rw [hmul] at hle_u
      have hpos : 1 ≤ R.N i1 i2 R.unit := by omega
      rw [R.dual_unit_coeff] at hpos
      by_contra hne'
      have hne2 : i1 ≠ R.dual i2 := fun h => hne' (by rw [h, R.dual_dual])
      simp [hne2] at hpos
    -- Step 2: By anti_inv, R.N j1 (R.dual j1) i1 = R.N j1 (R.dual j1) i2
    have heq_12 : R.N j1 (R.dual j1) i1 = R.N j1 (R.dual j1) i2 := by
      have h := R.anti_inv j1 (R.dual j1) i1
      rw [R.dual_dual, hdual_12] at h
      exact h.symm
    -- Step 3: 0 = chi(j1) * chi(dual j1) = 1 - R.N j1 (dual j1) i1 - R.N j1 (dual j1) i2 = 1 - 2 * c, impossible!
    have hmul := hchi_mul j1 (R.dual j1)
    rw [hchi_dual j1, hchi_j1] at hmul
    have hterm : ∀ k : Fin 5, (R.N j1 (R.dual j1) k : Int) * chi k =
        if k = R.unit then 1
        else if k = i1 then -(R.N j1 (R.dual j1) i1 : Int)
        else if k = i2 then -(R.N j1 (R.dual j1) i2 : Int)
        else 0 := by
      intro k
      by_cases hku : k = R.unit
      · subst hku; rw [R.dual_unit_coeff, R.dual_dual, hchi_unit]; simp
      · by_cases hki1 : k = i1
        · subst hki1; rw [hchi_i1]; simp [hku]
        · by_cases hki2 : k = i2
          · subst hki2; rw [hchi_i2]; simp [hku, hki1]
          · rw [hchi_rest k hku hki1 hki2]; simp [hku, hki1, hki2]
    rw [hintSum5, hterm 0, hterm 1, hterm 2, hterm 3, hterm 4, heq_12] at hmul
    have hsum_3 : ∀ (u a b : Fin 5) (c : Int), a ≠ u → b ≠ u → b ≠ a →
        (if (0 : Fin 5) = u then (1 : Int) else if (0 : Fin 5) = a then -c else if (0 : Fin 5) = b then -c else 0) +
        (if (1 : Fin 5) = u then (1 : Int) else if (1 : Fin 5) = a then -c else if (1 : Fin 5) = b then -c else 0) +
        (if (2 : Fin 5) = u then (1 : Int) else if (2 : Fin 5) = a then -c else if (2 : Fin 5) = b then -c else 0) +
        (if (3 : Fin 5) = u then (1 : Int) else if (3 : Fin 5) = a then -c else if (3 : Fin 5) = b then -c else 0) +
        (if (4 : Fin 5) = u then (1 : Int) else if (4 : Fin 5) = a then -c else if (4 : Fin 5) = b then -c else 0) =
        1 - 2 * c := by
      intro u a b c hau hbu hba
      -- Split into three separate indicator sums
      have h1 : ∀ (x : Fin 5),
          (if x = u then (1 : Int) else if x = a then -c else if x = b then -c else 0) =
          (if x = u then 1 else 0) + (if x = a then -c else 0) + (if x = b then -c else 0) := by
        intro x
        by_cases xu : x = u
        · subst xu; simp [hau.symm, hbu.symm]
        · by_cases xa : x = a
          · subst xa; simp [xu, hba.symm]
          · by_cases xb : x = b
            · subst xb; simp [xu, xa]
            · simp [xu, xa, xb]
      have hs : ∀ (p : Fin 5) (v : Int),
          (if (0 : Fin 5) = p then v else 0) + (if (1 : Fin 5) = p then v else 0) +
          (if (2 : Fin 5) = p then v else 0) + (if (3 : Fin 5) = p then v else 0) +
          (if (4 : Fin 5) = p then v else 0) = v := by
        intro p v; match p with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => simp
      rw [h1 0, h1 1, h1 2, h1 3, h1 4]
      have s1 := hs u 1; have s2 := hs a (-c); have s3 := hs b (-c)
      omega
    rw [hsum_3 R.unit i1 i2 (R.N j1 (R.dual j1) i2 : Int) hi1_u hi2_u hi12_ne.symm] at hmul
    omega

theorem comm_rank_le_5 : ∀ (r : Nat), r ≤ 5 → ∀ (R : FusionRing r), IsCommutative R := by
  intro r hr R
  match r with
  | 0 => intro i; exact Fin.elim0 i
  | 1 => exact comm_rank_le_3 R (by decide)
  | 2 => exact comm_rank_le_3 R (by decide)
  | 3 => exact comm_rank_le_3 R (by decide)
  | 4 => exact comm_rank_4 R
  | 5 => exact comm_rank_5 R
  | n + 6 => omega

end MO209528Proof

theorem OMA.solution : type_of% @OMA.S_mo_209528.main :=
  ⟨MO209528Proof.comm_rank_le_5,
   ⟨MO209528Proof.s3Group, MO209528Proof.s3_ring_noncomm,
    ⟨1, 3, MO209528Proof.s3_vec_noncomm⟩⟩,
   ⟨MO209528Proof.fibRing, 1, 1, MO209528Proof.fib_nonpointed⟩⟩
