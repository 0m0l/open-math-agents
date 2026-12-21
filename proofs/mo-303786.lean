import OMAStatements.S_mo_303786
import Mathlib

-- ===== LampGroup.lean =====
/-!
# Class-2 Lamp Group and Lazy Symmetric Random Walk

Constructs the torsion-free 2-step nilpotent lamp group `LampGroup S` parameterized by a set
`S : Set ℕ` of active commutator distances, together with its canonical generators, shifted lamp
generators, central-layer commutators of bounded word length, and the lazy symmetric random walk
measure `walkStep S`.
-/

namespace MO303786

open scoped Classical

/-- Translate a finitely supported function `ℤ →₀ ℤ` right by `k`. -/
noncomputable def shift (k : ℤ) (f : ℤ →₀ ℤ) : ℤ →₀ ℤ :=
  Finsupp.equivMapDomain (Equiv.addRight k) f

@[simp]
theorem shift_apply (k : ℤ) (f : ℤ →₀ ℤ) (x : ℤ) : shift k f x = f (x - k) := by
  change Finsupp.equivMapDomain (Equiv.addRight k) f x = f (x - k)
  rw [Finsupp.equivMapDomain_apply]
  rfl

@[simp]
theorem shift_zero_int (f : ℤ →₀ ℤ) : shift 0 f = f := by
  ext x
  simp

theorem shift_shift (a b : ℤ) (f : ℤ →₀ ℤ) : shift a (shift b f) = shift (a + b) f := by
  ext x
  simp [sub_sub]

@[simp]
theorem shift_zero (k : ℤ) : shift k 0 = 0 := by
  ext x
  simp

theorem shift_add (k : ℤ) (f g : ℤ →₀ ℤ) : shift k (f + g) = shift k f + shift k g := by
  ext x
  simp

theorem shift_neg (k : ℤ) (f : ℤ →₀ ℤ) : shift k (-f) = -shift k f := by
  ext x
  simp

theorem shift_single (k i v : ℤ) : shift k (Finsupp.single i v) = Finsupp.single (i + k) v := by
  ext x
  simp only [shift_apply, Finsupp.single_apply]
  congr 1
  exact propext ⟨fun h => by omega, fun h => by omega⟩

/-- Diagonally translate a finitely supported function `(ℤ × ℤ) →₀ ℤ` by `(k, k)`. -/
noncomputable def shift2 (k : ℤ) (c : (ℤ × ℤ) →₀ ℤ) : (ℤ × ℤ) →₀ ℤ :=
  Finsupp.equivMapDomain (Equiv.prodCongr (Equiv.addRight k) (Equiv.addRight k)) c

@[simp]
theorem shift2_apply (k : ℤ) (c : (ℤ × ℤ) →₀ ℤ) (p : ℤ × ℤ) :
    shift2 k c p = c (p.1 - k, p.2 - k) := by
  change Finsupp.equivMapDomain
    (Equiv.prodCongr (Equiv.addRight k) (Equiv.addRight k)) c p = c (p.1 - k, p.2 - k)
  rw [Finsupp.equivMapDomain_apply]
  rfl

@[simp]
theorem shift2_zero_int (c : (ℤ × ℤ) →₀ ℤ) : shift2 0 c = c := by
  ext p
  simp

theorem shift2_shift2 (a b : ℤ) (c : (ℤ × ℤ) →₀ ℤ) :
    shift2 a (shift2 b c) = shift2 (a + b) c := by
  ext p
  simp [sub_sub]

@[simp]
theorem shift2_zero (k : ℤ) : shift2 k 0 = 0 := by
  ext p
  simp

theorem shift2_add (k : ℤ) (c₁ c₂ : (ℤ × ℤ) →₀ ℤ) :
    shift2 k (c₁ + c₂) = shift2 k c₁ + shift2 k c₂ := by
  ext p
  simp

theorem shift2_neg (k : ℤ) (c : (ℤ × ℤ) →₀ ℤ) : shift2 k (-c) = -shift2 k c := by
  ext p
  simp

/-- Shift-equivariant bilinear 2-cocycle supported on pairs `(i, j)` with `i < j` and
`(j - i).toNat ∈ S`. -/
noncomputable def cocycle (S : Set ℕ) (f g : ℤ →₀ ℤ) : (ℤ × ℤ) →₀ ℤ :=
  Finsupp.onFinset (f.support ×ˢ g.support)
    (fun p => if p.1 < p.2 ∧ (p.2 - p.1).toNat ∈ S then f p.1 * g p.2 else 0)
    (fun p hp => by
      simp only [Finset.mem_product, Finsupp.mem_support_iff]
      split_ifs at hp with h
      · exact ⟨left_ne_zero_of_mul hp, right_ne_zero_of_mul hp⟩
      · exact absurd rfl hp)

@[simp]
theorem cocycle_apply (S : Set ℕ) (f g : ℤ →₀ ℤ) (p : ℤ × ℤ) :
    cocycle S f g p = if p.1 < p.2 ∧ (p.2 - p.1).toNat ∈ S then f p.1 * g p.2 else 0 := by
  simp [cocycle]

@[simp]
theorem cocycle_zero_left (S : Set ℕ) (g : ℤ →₀ ℤ) : cocycle S 0 g = 0 := by
  ext p
  simp

@[simp]
theorem cocycle_zero_right (S : Set ℕ) (f : ℤ →₀ ℤ) : cocycle S f 0 = 0 := by
  ext p
  simp

theorem cocycle_add_left (S : Set ℕ) (f₁ f₂ g : ℤ →₀ ℤ) :
    cocycle S (f₁ + f₂) g = cocycle S f₁ g + cocycle S f₂ g := by
  ext p
  simp only [cocycle_apply, Finsupp.add_apply]
  split_ifs <;> ring

theorem cocycle_add_right (S : Set ℕ) (f g₁ g₂ : ℤ →₀ ℤ) :
    cocycle S f (g₁ + g₂) = cocycle S f g₁ + cocycle S f g₂ := by
  ext p
  simp only [cocycle_apply, Finsupp.add_apply]
  split_ifs <;> ring

theorem cocycle_neg_left (S : Set ℕ) (f g : ℤ →₀ ℤ) :
    cocycle S (-f) g = -cocycle S f g := by
  ext p
  simp only [cocycle_apply, Finsupp.neg_apply]
  split_ifs <;> ring

theorem cocycle_neg_right (S : Set ℕ) (f g : ℤ →₀ ℤ) :
    cocycle S f (-g) = -cocycle S f g := by
  ext p
  simp only [cocycle_apply, Finsupp.neg_apply]
  split_ifs <;> ring

theorem shift2_cocycle (S : Set ℕ) (k : ℤ) (f g : ℤ →₀ ℤ) :
    shift2 k (cocycle S f g) = cocycle S (shift k f) (shift k g) := by
  ext p
  simp only [shift2_apply, cocycle_apply, shift_apply, sub_lt_sub_iff_right,
    sub_sub_sub_cancel_right]

theorem cocycle_single_single (S : Set ℕ) (i j a b : ℤ) :
    cocycle S (Finsupp.single i a) (Finsupp.single j b) =
      if i < j ∧ (j - i).toNat ∈ S then Finsupp.single (i, j) (a * b) else 0 := by
  split_ifs with h
  · ext ⟨x, y⟩
    simp only [cocycle_apply, Finsupp.single_apply]
    by_cases hxy : (i, j) = (x, y)
    · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
      simp [h]
    · have hne : ¬ (i = x ∧ j = y) := fun h' => hxy (Prod.ext h'.1 h'.2)
      rw [if_neg hxy]
      split_ifs with h1 h2 h3
      · exfalso; exact hne ⟨h2, h3⟩
      · ring
      · ring
      · ring
      · rfl
  · ext ⟨x, y⟩
    simp only [cocycle_apply, Finsupp.single_apply, Finsupp.zero_apply]
    split_ifs with h1 h2 h3
    · exfalso; subst h2; subst h3; exact h h1
    · ring
    · ring
    · ring
    · rfl

@[simp]
theorem cocycle_single_self (S : Set ℕ) (i a b : ℤ) :
    cocycle S (Finsupp.single i a) (Finsupp.single i b) = 0 := by
  rw [cocycle_single_single]
  simp

/-- Class-2 nilpotent lamp group with active commutator distance set `S : Set ℕ`. -/
structure LampGroup (S : Set ℕ) where
  pos : ℤ
  lamp : ℤ →₀ ℤ
  comm : (ℤ × ℤ) →₀ ℤ

namespace LampGroup

variable {S : Set ℕ}

theorem ext {a b : LampGroup S} (hp : a.pos = b.pos) (hl : a.lamp = b.lamp)
    (hc : a.comm = b.comm) : a = b := by
  cases a; cases b; congr

noncomputable instance : One (LampGroup S) :=
  ⟨⟨0, 0, 0⟩⟩

noncomputable instance : Mul (LampGroup S) :=
  ⟨fun a b =>
    ⟨a.pos + b.pos,
     a.lamp + shift a.pos b.lamp,
     a.comm + shift2 a.pos b.comm + cocycle S a.lamp (shift a.pos b.lamp)⟩⟩

noncomputable instance : Inv (LampGroup S) :=
  ⟨fun a =>
    ⟨-a.pos,
     -shift (-a.pos) a.lamp,
     -shift2 (-a.pos) a.comm + cocycle S (shift (-a.pos) a.lamp) (shift (-a.pos) a.lamp)⟩⟩

@[simp] theorem one_pos : (1 : LampGroup S).pos = 0 := rfl
@[simp] theorem one_lamp : (1 : LampGroup S).lamp = 0 := rfl
@[simp] theorem one_comm : (1 : LampGroup S).comm = 0 := rfl

@[simp] theorem mul_pos (a b : LampGroup S) : (a * b).pos = a.pos + b.pos := rfl
@[simp] theorem mul_lamp (a b : LampGroup S) : (a * b).lamp = a.lamp + shift a.pos b.lamp := rfl
@[simp] theorem mul_comm_field (a b : LampGroup S) :
    (a * b).comm = a.comm + shift2 a.pos b.comm + cocycle S a.lamp (shift a.pos b.lamp) := rfl

@[simp] theorem inv_pos (a : LampGroup S) : a⁻¹.pos = -a.pos := rfl
@[simp] theorem inv_lamp (a : LampGroup S) : a⁻¹.lamp = -shift (-a.pos) a.lamp := rfl
@[simp] theorem inv_comm_field (a : LampGroup S) :
    a⁻¹.comm = -shift2 (-a.pos) a.comm +
      cocycle S (shift (-a.pos) a.lamp) (shift (-a.pos) a.lamp) := rfl

noncomputable instance : Group (LampGroup S) :=
  Group.ofLeftAxioms
    (fun a b c => by
      apply LampGroup.ext
      · simp [add_assoc]
      · simp [shift_add, shift_shift, add_assoc]
      · simp only [mul_comm_field, mul_pos, mul_lamp, shift2_add, shift2_shift2,
          shift2_cocycle, shift_add, shift_shift, cocycle_add_left, cocycle_add_right]
        abel)
    (fun a => by
      apply LampGroup.ext <;> simp)
    (fun a => by
      apply LampGroup.ext
      · simp
      · simp
      · simp [cocycle_neg_left])

theorem pos_pow (g : LampGroup S) : ∀ n : ℕ, (g ^ n).pos = n * g.pos
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, mul_pos, pos_pow g n]
      push_cast
      ring

theorem lamp_pow_of_pos_zero {g : LampGroup S} (hp : g.pos = 0) :
    ∀ n : ℕ, (g ^ n).lamp = n • g.lamp
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, mul_lamp, pos_pow, hp, mul_zero, shift_zero_int,
        lamp_pow_of_pos_zero hp n, succ_nsmul]

theorem comm_pow_of_pos_lamp_zero {g : LampGroup S} (hp : g.pos = 0) (hl : g.lamp = 0) :
    ∀ n : ℕ, (g ^ n).comm = n • g.comm
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, mul_comm_field, pos_pow, hp, mul_zero, shift2_zero_int,
        lamp_pow_of_pos_zero hp n, hl, smul_zero, cocycle_zero_left, add_zero,
        comm_pow_of_pos_lamp_zero hp hl n, succ_nsmul]

/-- Every `LampGroup S` is torsion-free. -/
theorem torsionFree (g : LampGroup S) (hg : g ≠ 1) : orderOf g = 0 := by
  rw [orderOf_eq_zero_iff, isOfFinOrder_iff_pow_eq_one]
  push Not
  intro n hn hpow
  apply hg
  have hnZ : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hpos : g.pos = 0 := by
    have h1 := congrArg LampGroup.pos hpow
    rw [pos_pow, one_pos] at h1
    exact (mul_eq_zero.mp h1).resolve_left hnZ
  have hlamp : g.lamp = 0 := by
    have h1 := congrArg LampGroup.lamp hpow
    rw [lamp_pow_of_pos_zero hpos, one_lamp] at h1
    ext x
    have hx := DFunLike.congr_fun h1 x
    simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, Finsupp.zero_apply] at hx
    exact (mul_eq_zero.mp hx).resolve_left hnZ
  have hcomm : g.comm = 0 := by
    have h1 := congrArg LampGroup.comm hpow
    rw [comm_pow_of_pos_lamp_zero hpos hlamp, one_comm] at h1
    ext p
    have hp := DFunLike.congr_fun h1 p
    simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, Finsupp.zero_apply] at hp
    exact (mul_eq_zero.mp hp).resolve_left hnZ
  exact LampGroup.ext hpos hlamp hcomm

/-- The head-shift generator `t = ⟨1, 0, 0⟩`. -/
noncomputable def genT : LampGroup S := ⟨1, 0, 0⟩

/-- The lamp-toggle generator `a = ⟨0, δ_0, 0⟩`. -/
noncomputable def genA : LampGroup S := ⟨0, Finsupp.single 0 1, 0⟩

@[simp]
theorem genT_inv : (genT : LampGroup S)⁻¹ = ⟨-1, 0, 0⟩ := by
  apply LampGroup.ext <;> simp [genT]

@[simp]
theorem genA_inv : (genA : LampGroup S)⁻¹ = ⟨0, -Finsupp.single 0 1, 0⟩ := by
  apply LampGroup.ext <;> simp [genA]

theorem mul_genT (g : LampGroup S) : g * genT = ⟨g.pos + 1, g.lamp, g.comm⟩ := by
  apply LampGroup.ext <;> simp [genT]

theorem mul_genT_inv (g : LampGroup S) : g * genT⁻¹ = ⟨g.pos - 1, g.lamp, g.comm⟩ := by
  apply LampGroup.ext <;> simp [genT, sub_eq_add_neg]

theorem mul_genA (g : LampGroup S) :
    g * genA = ⟨g.pos, g.lamp + Finsupp.single g.pos 1,
      g.comm + cocycle S g.lamp (Finsupp.single g.pos 1)⟩ := by
  apply LampGroup.ext
  · simp [genA]
  · simp [genA, shift_single]
  · simp [genA, shift_single]

theorem mul_genA_inv (g : LampGroup S) :
    g * genA⁻¹ = ⟨g.pos, g.lamp - Finsupp.single g.pos 1,
      g.comm - cocycle S g.lamp (Finsupp.single g.pos 1)⟩ := by
  apply LampGroup.ext
  · simp [genA]
  · simp [genA, shift_neg, shift_single, sub_eq_add_neg]
  · simp [genA, shift_neg, shift_single, cocycle_neg_right, sub_eq_add_neg]

theorem genT_pow_nat (n : ℕ) : (genT : LampGroup S) ^ n = ⟨(n : ℤ), 0, 0⟩ := by
  induction n with
  | zero => apply LampGroup.ext <;> simp
  | succ n ih =>
      rw [pow_succ, ih, mul_genT]
      apply LampGroup.ext <;> simp

theorem genT_zpow (k : ℤ) : (genT : LampGroup S) ^ k = ⟨k, 0, 0⟩ := by
  cases k with
  | ofNat n =>
      simpa using genT_pow_nat (S := S) n
  | negSucc n =>
      rw [zpow_negSucc, genT_pow_nat]
      apply LampGroup.ext
      · simp [Int.negSucc_eq]
      · simp
      · simp

/-- Shifted lamp generator `t^k * a * t^{-k} = ⟨0, δ_k, 0⟩`. -/
noncomputable def lampShift (k : ℤ) : LampGroup S :=
  genT ^ k * genA * (genT ^ k)⁻¹

theorem lampShift_eq (k : ℤ) : (lampShift k : LampGroup S) = ⟨0, Finsupp.single k 1, 0⟩ := by
  unfold lampShift
  rw [genT_zpow, mul_genA]
  apply LampGroup.ext <;> simp

theorem lampShift_inv_eq (k : ℤ) :
    (lampShift k : LampGroup S)⁻¹ = ⟨0, -Finsupp.single k 1, 0⟩ := by
  rw [lampShift_eq]
  apply LampGroup.ext <;> simp

/-- Commutator of shifted lamps `[t^i a t^{-i}, t^j a t^{-j}]`. -/
noncomputable def commGen (i j : ℤ) : LampGroup S :=
  lampShift i * lampShift j * (lampShift i)⁻¹ * (lampShift j)⁻¹

theorem commGen_eq {i j : ℤ} (hij : i < j) (hS : (j - i).toNat ∈ S) :
    (commGen i j : LampGroup S) = ⟨0, 0, Finsupp.single (i, j) 1⟩ := by
  unfold commGen
  rw [lampShift_inv_eq i, lampShift_inv_eq j, lampShift_eq i, lampShift_eq j]
  have hji : ¬ j < i := not_lt.mpr (le_of_lt hij)
  have h1 : cocycle S (Finsupp.single i 1) (Finsupp.single j 1) = Finsupp.single (i, j) 1 := by
    rw [cocycle_single_single, if_pos ⟨hij, hS⟩, mul_one]
  have h2 : cocycle S (Finsupp.single j 1) (Finsupp.single i 1) = 0 := by
    rw [cocycle_single_single, if_neg (fun h => hji h.1)]
  apply LampGroup.ext
  · simp
  · simp
  · simp only [mul_comm_field, mul_pos, mul_lamp, add_zero, shift2_zero_int, shift_zero_int,
      cocycle_add_left, cocycle_neg_right, cocycle_neg_left, cocycle_single_self, h1, h2,
      zero_add, add_zero, neg_zero]
    abel

/-- Canonical symmetric generating set `{t, t⁻¹, a, a⁻¹}`. -/
noncomputable def genSet (S : Set ℕ) : Finset (LampGroup S) :=
  {genT, genT⁻¹, genA, genA⁻¹}

/-- Explicit word for `lampShift k` in `genSet S`. -/
noncomputable def lampShiftWord (k : ℕ) : List (LampGroup S) :=
  List.replicate k genT ++ [genA] ++ List.replicate k genT⁻¹

/-- Explicit word for `(lampShift k)⁻¹` in `genSet S`. -/
noncomputable def lampShiftInvWord (k : ℕ) : List (LampGroup S) :=
  List.replicate k genT ++ [genA⁻¹] ++ List.replicate k genT⁻¹

/-- Explicit word for `commGen i j` in `genSet S`. -/
noncomputable def commGenWord (i j : ℕ) : List (LampGroup S) :=
  lampShiftWord i ++ lampShiftWord j ++ lampShiftInvWord i ++ lampShiftInvWord j

theorem lampShiftWord_prod (k : ℕ) :
    (lampShiftWord (S := S) k).prod = lampShift (k : ℤ) := by
  simp only [lampShiftWord, List.prod_append, List.prod_replicate, List.prod_cons,
    List.prod_nil, mul_one, lampShift, zpow_natCast, inv_pow, mul_assoc]

theorem lampShiftInvWord_prod (k : ℕ) :
    (lampShiftInvWord (S := S) k).prod = (lampShift (k : ℤ))⁻¹ := by
  simp only [lampShiftInvWord, List.prod_append, List.prod_replicate, List.prod_cons,
    List.prod_nil, mul_one, lampShift, zpow_natCast, mul_inv_rev, inv_inv, inv_pow, mul_assoc]

theorem commGenWord_prod (i j : ℕ) :
    (commGenWord (S := S) i j).prod = commGen (i : ℤ) (j : ℤ) := by
  simp [commGenWord, commGen, lampShiftWord_prod, lampShiftInvWord_prod, mul_assoc]

theorem lampShiftWord_mem (k : ℕ) :
    ∀ s ∈ lampShiftWord (S := S) k, s ∈ genSet S := by
  intro s hs
  simp only [lampShiftWord, List.mem_append, List.mem_replicate, List.mem_singleton] at hs
  simp only [genSet, Finset.mem_insert, Finset.mem_singleton]
  rcases hs with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
  · left; rfl
  · right; right; left; rfl
  · right; left; rfl

theorem lampShiftInvWord_mem (k : ℕ) :
    ∀ s ∈ lampShiftInvWord (S := S) k, s ∈ genSet S := by
  intro s hs
  simp only [lampShiftInvWord, List.mem_append, List.mem_replicate, List.mem_singleton] at hs
  simp only [genSet, Finset.mem_insert, Finset.mem_singleton]
  rcases hs with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
  · left; rfl
  · right; right; right; rfl
  · right; left; rfl

theorem commGenWord_mem (i j : ℕ) :
    ∀ s ∈ commGenWord (S := S) i j, s ∈ genSet S := by
  intro s hs
  simp only [commGenWord, List.mem_append] at hs
  rcases hs with ((h | h) | h) | h
  · exact lampShiftWord_mem i s h
  · exact lampShiftWord_mem j s h
  · exact lampShiftInvWord_mem i s h
  · exact lampShiftInvWord_mem j s h

theorem commGenWord_length (i j : ℕ) :
    (commGenWord (S := S) i j).length = 4 * i + 4 * j + 4 := by
  simp only [commGenWord, lampShiftWord, lampShiftInvWord, List.length_append,
    List.length_replicate, List.length_singleton]
  omega

/-- Embedding of the abelian commutator layer `((ℤ × ℤ) →₀ ℤ)` into `LampGroup S`. -/
noncomputable def commEmb (c : (ℤ × ℤ) →₀ ℤ) : LampGroup S := ⟨0, 0, c⟩

@[simp]
theorem commEmb_zero : (commEmb 0 : LampGroup S) = 1 := rfl

theorem commEmb_add (c₁ c₂ : (ℤ × ℤ) →₀ ℤ) :
    (commEmb (c₁ + c₂) : LampGroup S) = commEmb c₁ * commEmb c₂ := by
  apply LampGroup.ext <;> simp [commEmb]

theorem commEmb_injective : Function.Injective (commEmb (S := S)) := by
  intro c₁ c₂ h
  exact congrArg LampGroup.comm h

theorem commEmb_single {i j : ℤ} (hij : i < j) (hS : (j - i).toNat ∈ S) :
    (commEmb (Finsupp.single (i, j) 1) : LampGroup S) = commGen i j :=
  (commGen_eq hij hS).symm

theorem genT_ne_one : (genT : LampGroup S) ≠ 1 := by
  intro h; have := congrArg LampGroup.pos h; norm_num [genT] at this

theorem genT_inv_ne_one : (genT : LampGroup S)⁻¹ ≠ 1 := by
  intro h; have := congrArg LampGroup.pos h; norm_num [genT] at this

theorem genA_ne_one : (genA : LampGroup S) ≠ 1 := by
  intro h; have := DFunLike.congr_fun (congrArg LampGroup.lamp h) 0; norm_num [genA] at this

theorem genA_inv_ne_one : (genA : LampGroup S)⁻¹ ≠ 1 := by
  intro h; have := DFunLike.congr_fun (congrArg LampGroup.lamp h) 0; norm_num [genA] at this

theorem genT_ne_genT_inv : (genT : LampGroup S) ≠ genT⁻¹ := by
  intro h; have := congrArg LampGroup.pos h; norm_num [genT] at this

theorem genT_ne_genA : (genT : LampGroup S) ≠ genA := by
  intro h; have := congrArg LampGroup.pos h; norm_num [genT, genA] at this

theorem genT_ne_genA_inv : (genT : LampGroup S) ≠ genA⁻¹ := by
  intro h; have := congrArg LampGroup.pos h; norm_num [genT, genA] at this

theorem genT_inv_ne_genA : (genT : LampGroup S)⁻¹ ≠ genA := by
  intro h; have := congrArg LampGroup.pos h; norm_num [genT, genA] at this

theorem genT_inv_ne_genA_inv : (genT : LampGroup S)⁻¹ ≠ genA⁻¹ := by
  intro h; have := congrArg LampGroup.pos h; norm_num [genT, genA] at this

theorem genA_ne_genA_inv : (genA : LampGroup S) ≠ genA⁻¹ := by
  intro h; have := DFunLike.congr_fun (congrArg LampGroup.lamp h) 0; norm_num [genA] at this

/-- Lazy symmetric random walk step measure on `LampGroup S`:
`μ_S = (99/100) δ_1 + (1/400) (δ_t + δ_{t⁻¹} + δ_a + δ_{a⁻¹})`. -/
noncomputable def walkStep (S : Set ℕ) : MonoidAlgebra ℝ (LampGroup S) :=
  MonoidAlgebra.single (1 : LampGroup S) (99 / 100 : ℝ) +
    MonoidAlgebra.single genT (1 / 400 : ℝ) +
    MonoidAlgebra.single genT⁻¹ (1 / 400 : ℝ) +
    MonoidAlgebra.single genA (1 / 400 : ℝ) +
    MonoidAlgebra.single genA⁻¹ (1 / 400 : ℝ)

/-- `k`-step return probability `(μ_S ^ k)(1)`. -/
noncomputable def returnProb (S : Set ℕ) (k : ℕ) : ℝ :=
  (walkStep S ^ k).coeff 1

end LampGroup

section AlgebraHelpers

variable {G : Type*} [Group G]

theorem monoidAlgebra_induction {P : MonoidAlgebra ℝ G → Prop} (f : MonoidAlgebra ℝ G)
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsingle : ∀ x c, P (MonoidAlgebra.single x c)) : P f := by
  have heq : MonoidAlgebra.ofCoeff f.coeff = f := MonoidAlgebra.ofCoeff_coeff f
  rw [← heq]
  induction f.coeff using Finsupp.induction_linear with
  | zero => simpa using h0
  | add u v hu hv => simpa using hadd _ _ hu hv
  | single x c => simpa using hsingle x c

theorem coeff_mul_single (f : MonoidAlgebra ℝ G) (s : G) (c : ℝ) (g : G) :
    (f * MonoidAlgebra.single s c).coeff g = f.coeff (g * s⁻¹) * c := by
  refine monoidAlgebra_induction (P := fun f =>
    (f * MonoidAlgebra.single s c).coeff g = f.coeff (g * s⁻¹) * c) f ?_ ?_ ?_
  · simp
  · intro a b ha hb
    simp [add_mul, ha, hb]
  · intro x r
    rw [MonoidAlgebra.single_mul_single]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : x * s = g
    · have h' : x = g * s⁻¹ := eq_mul_inv_of_mul_eq h
      rw [if_pos h, if_pos h']
    · have h' : x ≠ g * s⁻¹ := fun hx => h (by rw [hx, inv_mul_cancel_right])
      rw [if_neg h, if_neg h', zero_mul]

theorem coeff_single_mul (x : G) (r : ℝ) (h : MonoidAlgebra ℝ G) (g : G) :
    (MonoidAlgebra.single x r * h).coeff g = r * h.coeff (x⁻¹ * g) := by
  refine monoidAlgebra_induction (P := fun h =>
    (MonoidAlgebra.single x r * h).coeff g = r * h.coeff (x⁻¹ * g)) h ?_ ?_ ?_
  · simp
  · intro a b ha hb
    simp [mul_add, ha, hb]
  · intro y c
    rw [MonoidAlgebra.single_mul_single]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hxy : x * y = g
    · have h' : y = x⁻¹ * g := eq_inv_mul_of_mul_eq hxy
      rw [if_pos hxy, if_pos h']
    · have h' : y ≠ x⁻¹ * g := fun hy => hxy (by rw [hy, mul_inv_cancel_left])
      rw [if_neg hxy, if_neg h', mul_zero]

theorem coeff_mul_eq_sum (f h : MonoidAlgebra ℝ G) (g : G) :
    (f * h).coeff g = f.coeff.sum (fun x a => a * h.coeff (x⁻¹ * g)) := by
  refine monoidAlgebra_induction (P := fun f =>
    (f * h).coeff g = f.coeff.sum (fun x a => a * h.coeff (x⁻¹ * g))) f ?_ ?_ ?_
  · simp
  · intro a b ha hb
    simp only [add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb]
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  · intro x r
    rw [coeff_single_mul, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]

theorem sum_mul_single (f : MonoidAlgebra ℝ G) (s : G) (c : ℝ) (φ : G → ℝ) :
    (f * MonoidAlgebra.single s c).coeff.sum (fun g v => v * φ g) =
      c * f.coeff.sum (fun g v => v * φ (g * s)) := by
  refine monoidAlgebra_induction (P := fun f =>
    (f * MonoidAlgebra.single s c).coeff.sum (fun g v => v * φ g) =
      c * f.coeff.sum (fun g v => v * φ (g * s))) f ?_ ?_ ?_
  · simp
  · intro a b ha hb
    simp only [add_mul, MonoidAlgebra.coeff_add]
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      ha, hb, mul_add]
  · intro x r
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _),
      Finsupp.sum_single_index (zero_mul _)]
    ring

/-- Group-inversion involution `(rev f)(g) = f(g⁻¹)` on `MonoidAlgebra ℝ G`. -/
noncomputable def rev (f : MonoidAlgebra ℝ G) : MonoidAlgebra ℝ G :=
  MonoidAlgebra.ofCoeff (Finsupp.equivMapDomain (Equiv.inv G) f.coeff)

@[simp]
theorem rev_coeff (f : MonoidAlgebra ℝ G) (g : G) : (rev f).coeff g = f.coeff g⁻¹ := by
  simp only [rev, MonoidAlgebra.coeff_ofCoeff, Finsupp.equivMapDomain_apply]
  rfl

@[simp]
theorem rev_zero : rev (0 : MonoidAlgebra ℝ G) = 0 := by
  ext g; simp

@[simp]
theorem rev_add (a b : MonoidAlgebra ℝ G) : rev (a + b) = rev a + rev b := by
  ext g; simp

@[simp]
theorem rev_single (x : G) (r : ℝ) :
    rev (MonoidAlgebra.single x r) = MonoidAlgebra.single x⁻¹ r := by
  ext g
  simp only [rev_coeff, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  congr 1
  exact propext (inv_eq_iff_eq_inv (a := x) (b := g)).symm

theorem rev_mul (a b : MonoidAlgebra ℝ G) : rev (a * b) = rev b * rev a := by
  refine monoidAlgebra_induction (P := fun a => rev (a * b) = rev b * rev a) a ?_ ?_ ?_
  · simp
  · intro u v hu hv
    simp [add_mul, mul_add, hu, hv]
  · intro x r
    refine monoidAlgebra_induction (P := fun b =>
      rev (MonoidAlgebra.single x r * b) = rev b * rev (MonoidAlgebra.single x r)) b ?_ ?_ ?_
    · simp
    · intro u v hu hv
      simp [mul_add, add_mul, hu, hv]
    · intro y c
      rw [MonoidAlgebra.single_mul_single, rev_single, rev_single, rev_single,
        MonoidAlgebra.single_mul_single, mul_inv_rev, mul_comm r c]

theorem rev_pow (f : MonoidAlgebra ℝ G) : ∀ n : ℕ, rev (f ^ n) = rev f ^ n
  | 0 => by
      change rev (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1
      simp
  | n + 1 => by
      rw [pow_succ, rev_mul, rev_pow f n, ← pow_succ']

end AlgebraHelpers

namespace LampGroup

variable {S : Set ℕ}

theorem coeff_mul_walkStep (f : MonoidAlgebra ℝ (LampGroup S)) (g : LampGroup S) :
    (f * walkStep S).coeff g =
      (99 / 100 : ℝ) * f.coeff g +
      (1 / 400 : ℝ) * (f.coeff (g * genT⁻¹) + f.coeff (g * genT) +
        f.coeff (g * genA⁻¹) + f.coeff (g * genA)) := by
  unfold walkStep
  simp only [mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_single,
    inv_one, mul_one, inv_inv]
  ring

theorem rev_walkStep : rev (walkStep S) = walkStep S := by
  unfold walkStep
  simp only [rev_add, rev_single, inv_one, inv_inv]
  abel

theorem walkStep_pow_coeff_inv (k : ℕ) (g : LampGroup S) :
    (walkStep S ^ k).coeff g⁻¹ = (walkStep S ^ k).coeff g := by
  have h : rev (walkStep S ^ k) = walkStep S ^ k := by
    rw [rev_pow, rev_walkStep]
  have hg := congrArg (fun u => u.coeff g) h
  simpa only [rev_coeff] using hg

theorem walkStep_pow_coeff_nonneg : ∀ (k : ℕ) (g : LampGroup S), 0 ≤ (walkStep S ^ k).coeff g
  | 0, g => by
      change 0 ≤ (MonoidAlgebra.single (1 : LampGroup S) (1 : ℝ)).coeff g
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> norm_num
  | k + 1, g => by
      rw [pow_succ, coeff_mul_walkStep]
      have h0 := walkStep_pow_coeff_nonneg k g
      have h1 := walkStep_pow_coeff_nonneg k (g * genT⁻¹)
      have h2 := walkStep_pow_coeff_nonneg k (g * genT)
      have h3 := walkStep_pow_coeff_nonneg k (g * genA⁻¹)
      have h4 := walkStep_pow_coeff_nonneg k (g * genA)
      linarith

theorem walkStep_pow_coeff_sum :
    ∀ k : ℕ, (walkStep S ^ k).coeff.sum (fun _ v => v) = 1
  | 0 => by
      change (MonoidAlgebra.single (1 : LampGroup S) (1 : ℝ)).coeff.sum (fun _ v => v) = 1
      rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]
  | k + 1 => by
      rw [pow_succ]
      have hih := walkStep_pow_coeff_sum k
      set f := walkStep S ^ k
      have hsum : ∀ s (c : ℝ),
          (f * MonoidAlgebra.single s c).coeff.sum (fun _ v => v) =
            c * f.coeff.sum (fun _ v => v) := by
        intro s c
        simpa only [mul_one] using sum_mul_single f s c (fun _ => (1 : ℝ))
      unfold walkStep
      simp only [mul_add, MonoidAlgebra.coeff_add]
      repeat rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      rw [hsum 1, hsum genT, hsum genT⁻¹, hsum genA, hsum genA⁻¹, hih]
      norm_num

theorem returnProb_two_mul (k : ℕ) :
    returnProb S (2 * k) =
      ∑ g ∈ (walkStep S ^ k).coeff.support, ((walkStep S ^ k).coeff g) ^ 2 := by
  unfold returnProb
  rw [two_mul, pow_add, coeff_mul_eq_sum]
  simp only [mul_one, walkStep_pow_coeff_inv, Finsupp.sum, sq]

theorem returnProb_ge_pow (k : ℕ) : (99 / 100 : ℝ) ^ k ≤ returnProb S k := by
  induction k with
  | zero =>
      unfold returnProb
      change (99 / 100 : ℝ) ^ 0 ≤ (MonoidAlgebra.single (1 : LampGroup S) (1 : ℝ)).coeff 1
      simp
  | succ k ih =>
      unfold returnProb at ih ⊢
      rw [pow_succ, pow_succ, coeff_mul_walkStep]
      have h1 := walkStep_pow_coeff_nonneg (S := S) k (1 * genT⁻¹)
      have h2 := walkStep_pow_coeff_nonneg (S := S) k (1 * genT)
      have h3 := walkStep_pow_coeff_nonneg (S := S) k (1 * genA⁻¹)
      have h4 := walkStep_pow_coeff_nonneg (S := S) k (1 * genA)
      nlinarith

theorem returnProb_pos (k : ℕ) : 0 < returnProb S k :=
  lt_of_lt_of_le (by positivity) (returnProb_ge_pow k)

theorem returnProb_le_one (k : ℕ) : returnProb S k ≤ 1 := by
  unfold returnProb
  rw [← walkStep_pow_coeff_sum (S := S) k, Finsupp.sum]
  by_cases h1 : (1 : LampGroup S) ∈ (walkStep S ^ k).coeff.support
  · exact Finset.single_le_sum (fun g _ => walkStep_pow_coeff_nonneg k g) h1
  · rw [Finsupp.notMem_support_iff.mp h1]
    exact Finset.sum_nonneg (fun g _ => walkStep_pow_coeff_nonneg k g)

end LampGroup

end MO303786

-- ===== ReturnLower.lean =====
/-!
# Box-Confined Return Probability Lower Bound

When `S : Set ℕ` has a gap `(L₁, 2 * L]` (`∀ d, L₁ < d → d ≤ 2 * L → d ∉ S`), restricting the
lazy symmetric walk on `LampGroup S` to the head-position box `|g.pos| ≤ L` preserves mass via
the exact 1D discrete sine eigenfunction while trapping the support inside a finite box of size
`(2 * L + 1) * (2 * n + 1)^(2 * L + 1) * (2 * n^2 + 1)^((2 * L + 1) * L₁)`. Cauchy-Schwarz then
yields an explicit lower bound on `returnProb S (2 * n)`.
-/

namespace MO303786

open scoped Classical

namespace LampGroup

variable {S : Set ℕ}

/-- Restrict a measure on `LampGroup S` to elements with `|g.pos| ≤ L`. -/
noncomputable def restrictBox (L : ℕ) (f : MonoidAlgebra ℝ (LampGroup S)) :
    MonoidAlgebra ℝ (LampGroup S) :=
  MonoidAlgebra.ofCoeff (f.coeff.filter (fun g => |g.pos| ≤ (L : ℤ)))

@[simp]
theorem restrictBox_coeff (L : ℕ) (f : MonoidAlgebra ℝ (LampGroup S)) (g : LampGroup S) :
    (restrictBox L f).coeff g = if |g.pos| ≤ (L : ℤ) then f.coeff g else 0 := by
  simp [restrictBox, Finsupp.filter_apply]

/-- Box-confined `k`-step sub-probability distribution `q_k` killed outside `|g.pos| ≤ L`. -/
noncomputable def boxWalk (S : Set ℕ) (L : ℕ) : ℕ → MonoidAlgebra ℝ (LampGroup S)
  | 0 => 1
  | k + 1 => restrictBox L (boxWalk S L k * walkStep S)

theorem boxWalk_coeff_nonneg (L : ℕ) :
    ∀ (k : ℕ) (g : LampGroup S), 0 ≤ (boxWalk S L k).coeff g
  | 0, g => by
      change 0 ≤ (MonoidAlgebra.single (1 : LampGroup S) (1 : ℝ)).coeff g
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> norm_num
  | k + 1, g => by
      simp only [boxWalk, restrictBox_coeff]
      split_ifs
      · rw [coeff_mul_walkStep]
        have h0 := boxWalk_coeff_nonneg L k g
        have h1 := boxWalk_coeff_nonneg L k (g * genT⁻¹)
        have h2 := boxWalk_coeff_nonneg L k (g * genT)
        have h3 := boxWalk_coeff_nonneg L k (g * genA⁻¹)
        have h4 := boxWalk_coeff_nonneg L k (g * genA)
        linarith
      · exact le_rfl

theorem boxWalk_coeff_le (L : ℕ) :
    ∀ (k : ℕ) (g : LampGroup S), (boxWalk S L k).coeff g ≤ (walkStep S ^ k).coeff g
  | 0, g => le_rfl
  | k + 1, g => by
      simp only [boxWalk, restrictBox_coeff]
      split_ifs
      · rw [pow_succ, coeff_mul_walkStep, coeff_mul_walkStep]
        have h0 := boxWalk_coeff_le L k g
        have h1 := boxWalk_coeff_le L k (g * genT⁻¹)
        have h2 := boxWalk_coeff_le L k (g * genT)
        have h3 := boxWalk_coeff_le L k (g * genA⁻¹)
        have h4 := boxWalk_coeff_le L k (g * genA)
        linarith
      · exact walkStep_pow_coeff_nonneg (k + 1) g

theorem boxWalk_pos_le (L : ℕ) :
    ∀ (k : ℕ) (g : LampGroup S), (boxWalk S L k).coeff g ≠ 0 → |g.pos| ≤ (L : ℤ)
  | 0, g, hg => by
      change (MonoidAlgebra.single (1 : LampGroup S) (1 : ℝ)).coeff g ≠ 0 at hg
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hg
      split_ifs at hg with h
      · subst h; simp
      · exact absurd rfl hg
  | k + 1, g, hg => by
      simp only [boxWalk, restrictBox_coeff] at hg
      split_ifs at hg with h
      · exact h
      · exact absurd rfl hg

/-- Discrete 1D Dirichlet sine eigenfunction on `[-L, L]`, extended by `0` outside. -/
noncomputable def eigV (L : ℕ) (x : ℤ) : ℝ :=
  if |x| ≤ (L : ℤ) then
    Real.sin (Real.pi * ((x + (L : ℤ) + 1 : ℤ) : ℝ) / (2 * (L : ℝ) + 2))
  else 0

theorem eigV_zero (L : ℕ) : eigV L 0 = 1 := by
  unfold eigV
  rw [if_pos (by simp)]
  have hden : (2 * (L : ℝ) + 2) ≠ 0 := by positivity
  have harg : Real.pi * (((0 : ℤ) + (L : ℤ) + 1 : ℤ) : ℝ) / (2 * (L : ℝ) + 2) = Real.pi / 2 := by
    push_cast
    field_simp
    ring
  rw [harg, Real.sin_pi_div_two]

theorem eigV_le_one (L : ℕ) (x : ℤ) : eigV L x ≤ 1 := by
  unfold eigV
  split_ifs
  · exact Real.sin_le_one _
  · norm_num

theorem eigV_eq_sin_of_le (L : ℕ) {x : ℤ} (hx : |x| ≤ (L : ℤ) + 1) :
    eigV L x = Real.sin (Real.pi * ((x + (L : ℤ) + 1 : ℤ) : ℝ) / (2 * (L : ℝ) + 2)) := by
  unfold eigV
  split_ifs with h
  · rfl
  · have hcases : x = (L : ℤ) + 1 ∨ x = -((L : ℤ) + 1) := by
      have h1 : -((L : ℤ) + 1) ≤ x ∧ x ≤ (L : ℤ) + 1 := abs_le.mp hx
      have h2 : ¬ (-(L : ℤ) ≤ x ∧ x ≤ (L : ℤ)) := fun h' => h (abs_le.mpr h')
      omega
    rcases hcases with rfl | rfl
    · have hden : (2 * (L : ℝ) + 2) ≠ 0 := by positivity
      have harg : Real.pi * ((((L : ℤ) + 1) + (L : ℤ) + 1 : ℤ) : ℝ) / (2 * (L : ℝ) + 2) =
          Real.pi := by
        push_cast
        field_simp
        ring
      rw [harg, Real.sin_pi]
    · have harg : Real.pi * ((-((L : ℤ) + 1) + (L : ℤ) + 1 : ℤ) : ℝ) / (2 * (L : ℝ) + 2) = 0 := by
        push_cast
        ring
      rw [harg, Real.sin_zero]

/-- Eigenvalue associated with `eigV L` under the lazy walk. -/
noncomputable def eigLam (L : ℕ) : ℝ :=
  1 - (1 / 200 : ℝ) * (1 - Real.cos (Real.pi / (2 * (L : ℝ) + 2)))

theorem eigV_step (L : ℕ) {x : ℤ} (hx : |x| ≤ (L : ℤ)) :
    (99 / 100 : ℝ) * eigV L x +
      (1 / 400 : ℝ) * (eigV L (x + 1) + eigV L (x - 1) + eigV L x + eigV L x) =
      eigLam L * eigV L x := by
  have hx0 : |x| ≤ (L : ℤ) + 1 := le_trans hx (by omega)
  have hxp : |x + 1| ≤ (L : ℤ) + 1 := by
    have := abs_le.mp hx
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hxm : |x - 1| ≤ (L : ℤ) + 1 := by
    have := abs_le.mp hx
    exact abs_le.mpr ⟨by omega, by omega⟩
  rw [eigV_eq_sin_of_le L hx0, eigV_eq_sin_of_le L hxp, eigV_eq_sin_of_le L hxm]
  set α : ℝ := Real.pi * ((x + (L : ℤ) + 1 : ℤ) : ℝ) / (2 * (L : ℝ) + 2)
  set θ : ℝ := Real.pi / (2 * (L : ℝ) + 2)
  have hp : Real.pi * ((x + 1 + (L : ℤ) + 1 : ℤ) : ℝ) / (2 * (L : ℝ) + 2) = α + θ := by
    simp only [α, θ]
    push_cast
    ring
  have hm : Real.pi * ((x - 1 + (L : ℤ) + 1 : ℤ) : ℝ) / (2 * (L : ℝ) + 2) = α - θ := by
    simp only [α, θ]
    push_cast
    ring
  rw [hp, hm, Real.sin_add, Real.sin_sub]
  unfold eigLam
  ring

theorem eigLam_ge (L : ℕ) : 1 - 1 / ((2 * (L : ℝ) + 2) ^ 2) ≤ eigLam L := by
  unfold eigLam
  set θ : ℝ := Real.pi / (2 * (L : ℝ) + 2)
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    have h3 : 2 * (θ / 2) = θ := by ring
    rw [h3] at h1
    nlinarith
  have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    have habs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsq := sq_le_sq.mpr habs
    simpa [sq_abs] using hsq
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < 4 / (2 * (L : ℝ) + 2) := by
    exact div_lt_div_of_pos_right Real.pi_lt_four (by positivity)
  have hθ_sq : θ ^ 2 ≤ 16 / (2 * (L : ℝ) + 2) ^ 2 := by
    have hrw : (16 : ℝ) / (2 * (L : ℝ) + 2) ^ 2 = (4 / (2 * (L : ℝ) + 2)) ^ 2 := by
      rw [div_pow]
      norm_num
    rw [hrw]
    exact pow_le_pow_left₀ (le_of_lt hθ_pos) (le_of_lt hθ_lt) 2
  have h1 : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by nlinarith
  have hden_pos : (0 : ℝ) < 1 / (2 * (L : ℝ) + 2) ^ 2 := by positivity
  have h2 : (1 / 200 : ℝ) * (1 - Real.cos θ) ≤ 1 / (2 * (L : ℝ) + 2) ^ 2 := by
    have h16 : (16 : ℝ) / (2 * (L : ℝ) + 2) ^ 2 = 16 * (1 / (2 * (L : ℝ) + 2) ^ 2) := by ring
    linarith
  linarith

/-- Eigenfunction-weighted mass of `boxWalk S L k`. -/
noncomputable def weightedMass (S : Set ℕ) (L k : ℕ) : ℝ :=
  (boxWalk S L k).coeff.sum (fun g v => v * eigV L g.pos)

theorem sum_restrictBox_eigV (L : ℕ) (f : MonoidAlgebra ℝ (LampGroup S)) :
    (restrictBox L f).coeff.sum (fun g v => v * eigV L g.pos) =
      f.coeff.sum (fun g v => v * eigV L g.pos) := by
  have hsub : (restrictBox L f).coeff.support ⊆ f.coeff.support := by
    intro g hg
    rw [Finsupp.mem_support_iff] at hg ⊢
    rw [restrictBox_coeff] at hg
    split_ifs at hg
    · exact hg
    · exact absurd rfl hg
  rw [Finsupp.sum_of_support_subset _ hsub (fun g v => v * eigV L g.pos) (fun _ _ => zero_mul _),
    Finsupp.sum]
  refine Finset.sum_congr rfl ?_
  intro g _
  rw [restrictBox_coeff]
  split_ifs with h
  · rfl
  · simp [eigV, h]

theorem weightedMass_succ (L k : ℕ) :
    weightedMass S L (k + 1) = eigLam L * weightedMass S L k := by
  unfold weightedMass
  change (restrictBox L (boxWalk S L k * walkStep S)).coeff.sum (fun g v => v * eigV L g.pos) = _
  rw [sum_restrictBox_eigV]
  unfold walkStep
  simp only [mul_add, MonoidAlgebra.coeff_add]
  repeat rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  rw [sum_mul_single, sum_mul_single, sum_mul_single, sum_mul_single, sum_mul_single]
  simp only [mul_one, mul_genT, mul_genT_inv, mul_genA, mul_genA_inv, Finsupp.sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro g hg
  have hpos : |g.pos| ≤ (L : ℤ) := boxWalk_pos_le L k g (Finsupp.mem_support_iff.mp hg)
  have hstep := eigV_step L hpos
  have hcomb :
      (99 / 100 : ℝ) * ((boxWalk S L k).coeff g * eigV L g.pos) +
        (1 / 400 : ℝ) * ((boxWalk S L k).coeff g * eigV L (g.pos + 1)) +
        (1 / 400 : ℝ) * ((boxWalk S L k).coeff g * eigV L (g.pos - 1)) +
        (1 / 400 : ℝ) * ((boxWalk S L k).coeff g * eigV L g.pos) +
        (1 / 400 : ℝ) * ((boxWalk S L k).coeff g * eigV L g.pos) =
        (boxWalk S L k).coeff g * ((99 / 100 : ℝ) * eigV L g.pos +
          (1 / 400 : ℝ) * (eigV L (g.pos + 1) + eigV L (g.pos - 1) +
            eigV L g.pos + eigV L g.pos)) := by ring
  rw [hcomb, hstep]
  ring

theorem weightedMass_eq (L : ℕ) : ∀ n : ℕ, weightedMass S L n = eigLam L ^ n
  | 0 => by
      unfold weightedMass
      change (MonoidAlgebra.single (1 : LampGroup S) (1 : ℝ)).coeff.sum
        (fun g v => v * eigV L g.pos) = 1
      rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _), one_mul,
        one_pos, eigV_zero]
  | n + 1 => by
      rw [weightedMass_succ, weightedMass_eq L n, pow_succ']

theorem boxWalk_sum_ge (L n : ℕ) :
    (1 - 1 / ((2 * (L : ℝ) + 2) ^ 2)) ^ n ≤ (boxWalk S L n).coeff.sum (fun _ v => v) := by
  have hbase_nn : 0 ≤ 1 - 1 / ((2 * (L : ℝ) + 2) ^ 2) := by
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have h4 : (4 : ℝ) ≤ (2 * (L : ℝ) + 2) ^ 2 := by nlinarith
    have hle : 1 / ((2 * (L : ℝ) + 2) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  calc (1 - 1 / ((2 * (L : ℝ) + 2) ^ 2)) ^ n
      ≤ eigLam L ^ n := pow_le_pow_left₀ hbase_nn (eigLam_ge L) n
    _ = weightedMass S L n := (weightedMass_eq L n).symm
    _ ≤ (boxWalk S L n).coeff.sum (fun _ v => v) := by
        unfold weightedMass
        simp only [Finsupp.sum]
        refine Finset.sum_le_sum ?_
        intro g _
        have hnn := boxWalk_coeff_nonneg (S := S) L n g
        nlinarith [eigV_le_one L g.pos]

/-- Explicit finite-box invariant satisfied by the support of `boxWalk S L n` when `S` has
no elements in `(L₁, 2 * L]`. -/
def InBox (L₁ L n : ℕ) (g : LampGroup S) : Prop :=
  |g.pos| ≤ (L : ℤ) ∧
  (∀ i : ℤ, g.lamp i ≠ 0 → |i| ≤ (L : ℤ)) ∧
  (∀ i : ℤ, |g.lamp i| ≤ (n : ℤ)) ∧
  (∀ p : ℤ × ℤ, g.comm p ≠ 0 →
    |p.1| ≤ (L : ℤ) ∧ |p.2| ≤ (L : ℤ) ∧ p.1 < p.2 ∧ p.2 - p.1 ≤ (L₁ : ℤ)) ∧
  (∀ p : ℤ × ℤ, |g.comm p| ≤ ((n * n : ℕ) : ℤ))

theorem inBox_step_one {L₁ L n : ℕ} {h : LampGroup S} (hh : InBox L₁ L n h) :
    InBox L₁ L (n + 1) h := by
  rcases hh with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, h2, fun i => le_trans (h3 i) (by omega), h4, fun p => le_trans (h5 p) ?_⟩
  have hsq : n * n ≤ (n + 1) * (n + 1) := by nlinarith
  exact_mod_cast hsq

theorem inBox_step_genT {L₁ L n : ℕ} {h : LampGroup S} (hh : InBox L₁ L n h)
    (hpos : |(h * genT).pos| ≤ (L : ℤ)) : InBox L₁ L (n + 1) (h * genT) := by
  rcases hh with ⟨_, h2, h3, h4, h5⟩
  rw [mul_genT]
  refine ⟨by simpa [mul_genT] using hpos, h2, fun i => le_trans (h3 i) (by omega), h4,
    fun p => le_trans (h5 p) ?_⟩
  have hsq : n * n ≤ (n + 1) * (n + 1) := by nlinarith
  exact_mod_cast hsq

theorem inBox_step_genT_inv {L₁ L n : ℕ} {h : LampGroup S} (hh : InBox L₁ L n h)
    (hpos : |(h * genT⁻¹).pos| ≤ (L : ℤ)) : InBox L₁ L (n + 1) (h * genT⁻¹) := by
  rcases hh with ⟨_, h2, h3, h4, h5⟩
  have hpos' : |h.pos - 1| ≤ (L : ℤ) := by
    rw [mul_genT_inv] at hpos
    exact hpos
  rw [mul_genT_inv]
  refine ⟨hpos', h2, fun i => le_trans (h3 i) (by omega), h4,
    fun p => le_trans (h5 p) ?_⟩
  have hsq : n * n ≤ (n + 1) * (n + 1) := by nlinarith
  exact_mod_cast hsq

theorem inBox_step_genA_aux {L₁ L n : ℕ} (hgap : ∀ d, L₁ < d → d ≤ 2 * L → d ∉ S)
    {h : LampGroup S} (hh : InBox L₁ L n h) (sgn : ℤ) (hsgn : |sgn| = 1) :
    InBox L₁ L (n + 1)
      (⟨h.pos, h.lamp + sgn • Finsupp.single h.pos 1,
       h.comm + sgn • cocycle S h.lamp (Finsupp.single h.pos 1)⟩ : LampGroup S) := by
  rcases hh with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply] at hi
    by_cases hih : h.pos = i
    · rw [← hih]; exact h1
    · rw [if_neg hih, mul_zero, add_zero] at hi
      exact h2 i hi
  · intro i
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    have htri := abs_add_le (h.lamp i) (sgn * if h.pos = i then (1 : ℤ) else 0)
    have hbound : |sgn * if h.pos = i then (1 : ℤ) else 0| ≤ 1 := by
      rw [abs_mul, hsgn, one_mul]
      split_ifs <;> norm_num
    have := h3 i
    omega
  · intro p hp
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, cocycle_apply,
      Finsupp.single_apply] at hp
    by_cases hc : h.comm p ≠ 0
    · exact h4 p hc
    · push Not at hc
      rw [hc, zero_add] at hp
      split_ifs at hp with hcond hp2
      · have hlp1 : h.lamp p.1 ≠ 0 := by
          intro hz
          rw [hz, zero_mul, mul_zero] at hp
          exact hp rfl
        have hp1L : |p.1| ≤ (L : ℤ) := h2 p.1 hlp1
        have hp2L : |p.2| ≤ (L : ℤ) := by rw [← hp2]; exact h1
        have hdiff_pos : 0 < p.2 - p.1 := sub_pos.mpr hcond.1
        have hdiff_le : p.2 - p.1 ≤ 2 * (L : ℤ) := by
          have := abs_le.mp hp1L
          have := abs_le.mp hp2L
          omega
        have hnat_le : (p.2 - p.1).toNat ≤ 2 * L := by omega
        have hnat_not_gt : ¬ L₁ < (p.2 - p.1).toNat := fun hgt =>
          hgap _ hgt hnat_le hcond.2
        have hdiff_L1 : p.2 - p.1 ≤ (L₁ : ℤ) := by omega
        exact ⟨hp1L, hp2L, hcond.1, hdiff_L1⟩
      · simp at hp
      · simp at hp
  · intro p
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, cocycle_apply,
      Finsupp.single_apply]
    have htri := abs_add_le (h.comm p)
      (sgn * if p.1 < p.2 ∧ (p.2 - p.1).toNat ∈ S then
        h.lamp p.1 * if h.pos = p.2 then 1 else 0 else 0)
    have hinc : |sgn * if p.1 < p.2 ∧ (p.2 - p.1).toNat ∈ S then
        h.lamp p.1 * if h.pos = p.2 then 1 else 0 else 0| ≤ (n : ℤ) := by
      rw [abs_mul, hsgn, one_mul]
      split_ifs
      · simpa only [mul_one] using h3 p.1
      · simp
      · simp
    have h5p := h5 p
    have hsq : ((n * n : ℕ) : ℤ) + (n : ℤ) ≤ (((n + 1) * (n + 1) : ℕ) : ℤ) := by
      push_cast; nlinarith
    linarith

theorem boxWalk_inBox {L₁ L : ℕ} (hgap : ∀ d, L₁ < d → d ≤ 2 * L → d ∉ S) :
    ∀ (n : ℕ) (g : LampGroup S), (boxWalk S L n).coeff g ≠ 0 → InBox L₁ L n g
  | 0, g, hg => by
      change (MonoidAlgebra.single (1 : LampGroup S) (1 : ℝ)).coeff g ≠ 0 at hg
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hg
      split_ifs at hg with h
      · subst h
        refine ⟨by simp, fun i hi => by simp at hi, fun i => by simp,
          fun p hp => by simp at hp, fun p => by simp⟩
      · exact absurd rfl hg
  | n + 1, g, hg => by
      simp only [boxWalk, restrictBox_coeff] at hg
      split_ifs at hg with hpos
      · rw [coeff_mul_walkStep] at hg
        by_cases h0 : (boxWalk S L n).coeff g ≠ 0
        · exact inBox_step_one (boxWalk_inBox hgap n g h0)
        by_cases h1 : (boxWalk S L n).coeff (g * genT⁻¹) ≠ 0
        · have heq : (g * genT⁻¹) * genT = g := inv_mul_cancel_right g genT
          rw [← heq]
          exact inBox_step_genT (boxWalk_inBox hgap n _ h1) (by rwa [heq])
        by_cases h2 : (boxWalk S L n).coeff (g * genT) ≠ 0
        · have heq : (g * genT) * genT⁻¹ = g := mul_inv_cancel_right g genT
          rw [← heq]
          exact inBox_step_genT_inv (boxWalk_inBox hgap n _ h2) (by rwa [heq])
        by_cases h3 : (boxWalk S L n).coeff (g * genA⁻¹) ≠ 0
        · have heq : (g * genA⁻¹) * genA = g := inv_mul_cancel_right g genA
          rw [← heq, mul_genA]
          have hstep := inBox_step_genA_aux hgap (boxWalk_inBox hgap n _ h3) 1 (by norm_num)
          simpa only [one_smul] using hstep
        by_cases h4 : (boxWalk S L n).coeff (g * genA) ≠ 0
        · have heq : (g * genA) * genA⁻¹ = g := mul_inv_cancel_right g genA
          rw [← heq, mul_genA_inv]
          have hstep := inBox_step_genA_aux hgap (boxWalk_inBox hgap n _ h4) (-1) (by norm_num)
          simpa only [neg_smul, one_smul, sub_eq_add_neg] using hstep
        push Not at h0 h1 h2 h3 h4
        rw [h0, h1, h2, h3, h4] at hg
        norm_num at hg
      · exact absurd rfl hg

theorem boxWalk_support_card_le {L₁ L : ℕ} (hgap : ∀ d, L₁ < d → d ≤ 2 * L → d ∉ S) (n : ℕ) :
    (boxWalk S L n).coeff.support.card ≤
      (2 * L + 1) * (2 * n + 1) ^ (2 * L + 1) * (2 * n ^ 2 + 1) ^ ((2 * L + 1) * L₁) := by
  let I_L : Finset ℤ := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let P_box : Finset (ℤ × ℤ) :=
    (I_L ×ˢ I_L).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 ≤ (L₁ : ℤ))
  let V_lamp : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  let V_comm : Finset ℤ := Finset.Icc (-((n * n : ℕ) : ℤ)) ((n * n : ℕ) : ℤ)
  have hIL_card : I_L.card = 2 * L + 1 := by
    simp only [I_L, Int.card_Icc]
    omega
  have hVl_card : V_lamp.card = 2 * n + 1 := by
    simp only [V_lamp, Int.card_Icc]
    omega
  have hVc_card : V_comm.card = 2 * n ^ 2 + 1 := by
    simp only [V_comm, Int.card_Icc]
    have : n ^ 2 = n * n := sq n
    omega
  have hP_card : P_box.card ≤ (2 * L + 1) * L₁ := by
    let T : Finset (ℤ × ℤ) := I_L ×ˢ Finset.Icc (1 : ℤ) (L₁ : ℤ)
    have hT_card : T.card = (2 * L + 1) * L₁ := by
      simp only [T, Finset.card_product, hIL_card, Int.card_Icc]
      congr 1
      omega
    rw [← hT_card]
    refine Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => (p.1, p.2 - p.1)) ?_ ?_
    · intro p hp
      simp only [P_box, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      simp only [T, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
      exact ⟨hp.1.1, by omega, hp.2.2⟩
    · intro p _ q _ hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext hpq.1 (by omega)
  let enc : {g // g ∈ (boxWalk S L n).coeff.support} →
      ({x // x ∈ I_L} × ({i // i ∈ I_L} → {v // v ∈ V_lamp}) ×
        ({p // p ∈ P_box} → {v // v ∈ V_comm})) := fun ⟨g, hg⟩ =>
    have hb := boxWalk_inBox hgap n g (Finsupp.mem_support_iff.mp hg)
    (⟨g.pos, Finset.mem_Icc.mpr (abs_le.mp hb.1)⟩,
     fun i => ⟨g.lamp i.1, Finset.mem_Icc.mpr (abs_le.mp (hb.2.2.1 i.1))⟩,
     fun p => ⟨g.comm p.1, Finset.mem_Icc.mpr (abs_le.mp (hb.2.2.2.2 p.1))⟩)
  have henc_inj : Function.Injective enc := by
    intro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ heq
    have hb₁ := boxWalk_inBox hgap n g₁ (Finsupp.mem_support_iff.mp hg₁)
    have hb₂ := boxWalk_inBox hgap n g₂ (Finsupp.mem_support_iff.mp hg₂)
    have hpos : g₁.pos = g₂.pos := by
      have := congrArg (fun t => t.1.1) heq
      exact this
    have hlamp : g₁.lamp = g₂.lamp := by
      ext i
      by_cases hi : i ∈ I_L
      · exact congrArg (fun t => (t.2.1 ⟨i, hi⟩).1) heq
      · have h1 : g₁.lamp i = 0 := by
          by_contra hne
          exact hi (Finset.mem_Icc.mpr (abs_le.mp (hb₁.2.1 i hne)))
        have h2 : g₂.lamp i = 0 := by
          by_contra hne
          exact hi (Finset.mem_Icc.mpr (abs_le.mp (hb₂.2.1 i hne)))
        rw [h1, h2]
    have hcomm : g₁.comm = g₂.comm := by
      ext p
      by_cases hp : p ∈ P_box
      · exact congrArg (fun t => (t.2.2 ⟨p, hp⟩).1) heq
      · have h1 : g₁.comm p = 0 := by
          by_contra hne
          have h4 := hb₁.2.2.2.1 p hne
          exact hp (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr (abs_le.mp h4.1), Finset.mem_Icc.mpr (abs_le.mp h4.2.1)⟩,
            h4.2.2.1, h4.2.2.2⟩)
        have h2 : g₂.comm p = 0 := by
          by_contra hne
          have h4 := hb₂.2.2.2.1 p hne
          exact hp (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr (abs_le.mp h4.1), Finset.mem_Icc.mpr (abs_le.mp h4.2.1)⟩,
            h4.2.2.1, h4.2.2.2⟩)
        rw [h1, h2]
    exact Subtype.ext (LampGroup.ext hpos hlamp hcomm)
  have hcard := Fintype.card_le_of_injective enc henc_inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, hIL_card, hVl_card,
    hVc_card] at hcard
  have hpow : (2 * n ^ 2 + 1) ^ P_box.card ≤ (2 * n ^ 2 + 1) ^ ((2 * L + 1) * L₁) :=
    Nat.pow_le_pow_right (by omega) hP_card
  calc (boxWalk S L n).coeff.support.card
      ≤ (2 * L + 1) * ((2 * n + 1) ^ (2 * L + 1) * (2 * n ^ 2 + 1) ^ P_box.card) := hcard
    _ = (2 * L + 1) * (2 * n + 1) ^ (2 * L + 1) * (2 * n ^ 2 + 1) ^ P_box.card := by ring
    _ ≤ (2 * L + 1) * (2 * n + 1) ^ (2 * L + 1) *
          (2 * n ^ 2 + 1) ^ ((2 * L + 1) * L₁) :=
        Nat.mul_le_mul_left _ hpow

/-- Rational-algebraic return probability lower bound under a spectral gap `(L₁, 2 * L]` in `S`. -/
theorem returnProb_lower {L₁ L : ℕ} (hgap : ∀ d, L₁ < d → d ≤ 2 * L → d ∉ S) (n : ℕ) :
    (1 - 1 / ((2 * (L : ℝ) + 2) ^ 2)) ^ (2 * n) /
      ((2 * (L : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ (2 * L + 1) *
        (2 * (n : ℝ) ^ 2 + 1) ^ ((2 * L + 1) * L₁)) ≤
      returnProb S (2 * n) := by
  have hden_pos :
      0 < (2 * (L : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ (2 * L + 1) *
        (2 * (n : ℝ) ^ 2 + 1) ^ ((2 * L + 1) * L₁) := by positivity
  rw [div_le_iff₀ hden_pos]
  have hbase_nn : 0 ≤ 1 - 1 / ((2 * (L : ℝ) + 2) ^ 2) := by
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have h4 : (4 : ℝ) ≤ (2 * (L : ℝ) + 2) ^ 2 := by nlinarith
    have hle : 1 / ((2 * (L : ℝ) + 2) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hsum_ge := boxWalk_sum_ge (S := S) L n
  have hcs := sq_sum_le_card_mul_sum_sq (s := (boxWalk S L n).coeff.support)
    (f := fun g => (boxWalk S L n).coeff g)
  have hcard_r : ((boxWalk S L n).coeff.support.card : ℝ) ≤
      (2 * (L : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ (2 * L + 1) *
        (2 * (n : ℝ) ^ 2 + 1) ^ ((2 * L + 1) * L₁) := by
    exact_mod_cast boxWalk_support_card_le hgap n
  have hl2_le :
      ∑ g ∈ (boxWalk S L n).coeff.support, ((boxWalk S L n).coeff g) ^ 2 ≤
        returnProb S (2 * n) := by
    rw [returnProb_two_mul]
    have hsub : (boxWalk S L n).coeff.support ⊆ (walkStep S ^ n).coeff.support := by
      intro g hg
      rw [Finsupp.mem_support_iff] at hg ⊢
      have hnn := boxWalk_coeff_nonneg (S := S) L n g
      have hle := boxWalk_coeff_le (S := S) L n g
      have hpos : 0 < (boxWalk S L n).coeff g := lt_of_le_of_ne hnn (Ne.symm hg)
      linarith
    calc ∑ g ∈ (boxWalk S L n).coeff.support, ((boxWalk S L n).coeff g) ^ 2
        ≤ ∑ g ∈ (boxWalk S L n).coeff.support, ((walkStep S ^ n).coeff g) ^ 2 := by
            refine Finset.sum_le_sum fun g _ => ?_
            exact pow_le_pow_left₀ (boxWalk_coeff_nonneg L n g) (boxWalk_coeff_le L n g) 2
      _ ≤ ∑ g ∈ (walkStep S ^ n).coeff.support, ((walkStep S ^ n).coeff g) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hsum_sq :
      (1 - 1 / ((2 * (L : ℝ) + 2) ^ 2)) ^ (2 * n) ≤
        ((boxWalk S L n).coeff.sum (fun _ v => v)) ^ 2 := by
    rw [mul_comm 2 n, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hbase_nn n) hsum_ge 2
  have hsum_nn : 0 ≤ ∑ g ∈ (boxWalk S L n).coeff.support, ((boxWalk S L n).coeff g) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc (1 - 1 / ((2 * (L : ℝ) + 2) ^ 2)) ^ (2 * n)
      ≤ ((boxWalk S L n).coeff.sum (fun _ v => v)) ^ 2 := hsum_sq
    _ ≤ ((boxWalk S L n).coeff.support.card : ℝ) *
          ∑ g ∈ (boxWalk S L n).coeff.support, ((boxWalk S L n).coeff g) ^ 2 := hcs
    _ ≤ ((2 * (L : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ (2 * L + 1) *
          (2 * (n : ℝ) ^ 2 + 1) ^ ((2 * L + 1) * L₁)) * returnProb S (2 * n) :=
        mul_le_mul hcard_r hl2_le hsum_nn (le_of_lt hden_pos)
    _ = returnProb S (2 * n) *
          ((2 * (L : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ (2 * L + 1) *
            (2 * (n : ℝ) ^ 2 + 1) ^ ((2 * L + 1) * L₁)) := mul_comm _ _

/-- Exponential-form lower bound on `returnProb S (2 * n)` under a gap `(L₁, 2 * L]`. -/
theorem returnProb_lower_exp {L₁ L n : ℕ} (hL₁ : 1 ≤ L₁) (hL : 10 ≤ L) (hLn : L ≤ n)
    (hgap : ∀ d, L₁ < d → d ≤ 2 * L → d ∉ S) :
    Real.exp (-((n : ℝ) / (L : ℝ) ^ 2 + 10 * (L : ℝ) * (L₁ : ℝ) * Real.log (3 * (n : ℝ)))) ≤
      returnProb S (2 * n) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 : Real.exp (-((n : ℝ) / (L : ℝ) ^ 2)) ≤
      (1 - 1 / ((2 * (L : ℝ) + 2) ^ 2)) ^ (2 * n) := by
    set x : ℝ := 1 / ((2 * (L : ℝ) + 2) ^ 2)
    have hx_nn : 0 ≤ x := by positivity
    have hx_le : x ≤ 1 / 2 := by
      have h4 : (4 : ℝ) ≤ (2 * (L : ℝ) + 2) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hstep : Real.exp (-2 * x) ≤ 1 - x := by
      have h1x : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
      have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by
        linarith [Real.add_one_le_exp (2 * x)]
      have hmul : 1 ≤ (1 - x) * Real.exp (2 * x) :=
        le_trans h1x (mul_le_mul_of_nonneg_left hexp (by linarith))
      have hpos : 0 < Real.exp (2 * x) := Real.exp_pos _
      rw [show (-2 : ℝ) * x = -(2 * x) by ring, Real.exp_neg]
      rw [inv_le_iff_one_le_mul₀' hpos]
      simpa [mul_comm] using hmul
    have hpow : Real.exp (-2 * x) ^ (2 * n) ≤ (1 - x) ^ (2 * n) :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hstep (2 * n)
    rw [← Real.exp_nat_mul] at hpow
    refine le_trans ?_ hpow
    apply Real.exp_le_exp.mpr
    have hden : 4 * (L : ℝ) ^ 2 ≤ (2 * (L : ℝ) + 2) ^ 2 := by nlinarith
    have hx_bound : 4 * x ≤ 1 / (L : ℝ) ^ 2 := by
      simp only [x]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hprod : ((2 * n : ℕ) : ℝ) * (2 * x) = (n : ℝ) * (4 * x) := by push_cast; ring
    have hprod_le : (n : ℝ) * (4 * x) ≤ (n : ℝ) / (L : ℝ) ^ 2 := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hx_bound (le_of_lt hn_pos)
    linarith
  have hden_le :
      (2 * (L : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ (2 * L + 1) *
        (2 * (n : ℝ) ^ 2 + 1) ^ ((2 * L + 1) * L₁) ≤
        Real.exp (10 * (L : ℝ) * (L₁ : ℝ) * Real.log (3 * (n : ℝ))) := by
    have h3n_ge1 : (1 : ℝ) ≤ 3 * (n : ℝ) := by
      have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hL hLn
      linarith
    have h3n_pos : (0 : ℝ) < 3 * (n : ℝ) := by linarith
    have hA : 2 * (L : ℝ) + 1 ≤ 3 * (n : ℝ) := by
      have : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLn
      have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hL hLn
      linarith
    have hB : 2 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) := by
      have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hL hLn
      linarith
    have hC : 2 * (n : ℝ) ^ 2 + 1 ≤ (3 * (n : ℝ)) ^ 2 := by
      have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hL hLn
      nlinarith
    have hprod :
        (2 * (L : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ (2 * L + 1) *
          (2 * (n : ℝ) ^ 2 + 1) ^ ((2 * L + 1) * L₁) ≤
          (3 * (n : ℝ)) ^ (1 + (2 * L + 1) + 2 * ((2 * L + 1) * L₁)) := by
      have h1' : (2 * (n : ℝ) + 1) ^ (2 * L + 1) ≤ (3 * (n : ℝ)) ^ (2 * L + 1) :=
        pow_le_pow_left₀ (by positivity) hB _
      have h2' : (2 * (n : ℝ) ^ 2 + 1) ^ ((2 * L + 1) * L₁) ≤
          ((3 * (n : ℝ)) ^ 2) ^ ((2 * L + 1) * L₁) :=
        pow_le_pow_left₀ (by positivity) hC _
      rw [← pow_mul] at h2'
      calc (2 * (L : ℝ) + 1) * (2 * (n : ℝ) + 1) ^ (2 * L + 1) *
            (2 * (n : ℝ) ^ 2 + 1) ^ ((2 * L + 1) * L₁)
          ≤ (3 * (n : ℝ)) * (3 * (n : ℝ)) ^ (2 * L + 1) *
              (3 * (n : ℝ)) ^ (2 * ((2 * L + 1) * L₁)) := by
            gcongr
        _ = (3 * (n : ℝ)) ^ (1 + (2 * L + 1) + 2 * ((2 * L + 1) * L₁)) := by
            simp only [pow_add, pow_one]
    have hexp_nat : 1 + (2 * L + 1) + 2 * ((2 * L + 1) * L₁) ≤ 10 * L * L₁ := by
      have h1L : 2 * L + 1 ≤ 3 * L := by omega
      have h2L : 1 + (2 * L + 1) ≤ 3 * L := by omega
      nlinarith
    have hpow_le : (3 * (n : ℝ)) ^ (1 + (2 * L + 1) + 2 * ((2 * L + 1) * L₁)) ≤
        (3 * (n : ℝ)) ^ (10 * L * L₁) :=
      pow_le_pow_right₀ h3n_ge1 hexp_nat
    have hpow_exp : (3 * (n : ℝ)) ^ (10 * L * L₁) =
        Real.exp (10 * (L : ℝ) * (L₁ : ℝ) * Real.log (3 * (n : ℝ))) := by
      conv_lhs => rw [← Real.exp_log h3n_pos]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    exact le_trans hprod (hpow_exp ▸ hpow_le)
  have hlow := returnProb_lower (S := S) hgap n
  refine le_trans ?_ hlow
  rw [neg_add, Real.exp_add,
    show Real.exp (-(10 * (L : ℝ) * (L₁ : ℝ) * Real.log (3 * (n : ℝ)))) =
      (Real.exp (10 * (L : ℝ) * (L₁ : ℝ) * Real.log (3 * (n : ℝ))))⁻¹ from Real.exp_neg _,
    ← div_eq_mul_inv]
  exact div_le_div₀ (le_trans (le_of_lt (Real.exp_pos _)) h1) h1 (by positivity) hden_le

end LampGroup

end MO303786

-- ===== ReturnUpper.lean =====
/-!
# Isoperimetric Return Probability Upper Bound

When `S : Set ℕ` contains a full interval `(L₁, L₂]` (`4 * L₁ + 4 ≤ L₂`, `100 ≤ L₂`), the abelian
commutator rectangle of rank `m * m` yields an explicit edge-isoperimetric bound on `LampGroup S`
via an inductive `ℤ^D` edge-isoperimetric inequality. Combining this with the Dirichlet energy
identity, truncation, discrete coarea, Cauchy-Schwarz, and a quadratic telescoping recurrence
yields an explicit stretched-exponential upper bound on `returnProb S (2 * n)`.
-/

namespace MO303786

open scoped Classical

section LatticeIsoperimetric

/-- Elementary log inequality `1 ≤ t - log t / log 2` for `t ∈ (0, 1]`. -/
theorem one_le_sub_log_div_log_two {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    1 ≤ t - Real.log t / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hlt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
  have hmul : t - 1 ≤ (t - 1) * Real.log 2 := by nlinarith
  have hdiv : Real.log t / Real.log 2 ≤ t - 1 := by
    rw [div_le_iff₀ hlog2_pos]
    linarith
  linarith

/-- Edge-isoperimetric inequality on `ℤ^D`: for every nonempty finite `B ⊆ ℤ^D`,
`∑_{j : Fin D} |{x ∈ B | x + e_j ∉ B}| ≥ |B| * (D - log₂ |B|)`. -/
theorem zd_edge_isoperimetric :
    ∀ (D : ℕ) (B : Finset (Fin D → ℤ)), B.Nonempty →
      (B.card : ℝ) * ((D : ℝ) - Real.log (B.card : ℝ) / Real.log 2) ≤
        ∑ j : Fin D,
          ((B.filter (fun x => Function.update x j (x j + 1) ∉ B)).card : ℝ)
  | 0, B, hB => by
      have hcard : B.card = 1 := by
        have hsub : B = {Fin.elim0} := by
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro _; ext i; exact i.elim0
          · intro hx
            subst hx
            rcases hB with ⟨y, hy⟩
            have hy0 : y = Fin.elim0 := by ext i; exact i.elim0
            rwa [← hy0]
        simp [hsub]
      simp [hcard]
  | D + 1, B, hB => by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      let Z : Finset ℤ := B.image (fun x => x (Fin.last D))
      have hZ_ne : Z.Nonempty := hB.image _
      let fiber : ℤ → Finset (Fin (D + 1) → ℤ) :=
        fun z => B.filter (fun x => x (Fin.last D) = z)
      let proj : ℤ → Finset (Fin D → ℤ) :=
        fun z => (fiber z).image Fin.init
      have hproj_card : ∀ z, (proj z).card = (fiber z).card := by
        intro z
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        simp only [fiber, Finset.mem_coe, Finset.mem_filter] at hx hy
        ext i
        refine Fin.lastCases ?_ ?_ i
        · rw [hx.2, hy.2]
        · intro j
          have := congrFun hxy j
          simpa [Fin.init] using this
      have hB_card_sum : B.card = ∑ z ∈ Z, (proj z).card := by
        have hpart : B.card = ∑ z ∈ Z, (fiber z).card := by
          simpa [Z, fiber] using
            (Finset.card_eq_sum_card_image (f := fun x : Fin (D + 1) → ℤ => x (Fin.last D)) B)
        rw [hpart]
        exact Finset.sum_congr rfl (fun z _ => (hproj_card z).symm)
      have hproj_ne : ∀ z ∈ Z, (proj z).Nonempty := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        exact ⟨Fin.init x, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩⟩
      -- Bound on the first D coordinates via IH on each fiber.
      have hinit_bdry : ∀ j : Fin D,
          (B.filter (fun x => Function.update x j.castSucc (x j.castSucc + 1) ∉ B)).card =
            ∑ z ∈ Z, ((proj z).filter (fun y => Function.update y j (y j + 1) ∉ proj z)).card := by
        intro j
        have hsplit :
            (B.filter (fun x => Function.update x j.castSucc (x j.castSucc + 1) ∉ B)).card =
              ∑ z ∈ Z,
                ((fiber z).filter (fun x =>
                  Function.update x j.castSucc (x j.castSucc + 1) ∉ B)).card := by
          have hsub : (B.filter (fun x =>
              Function.update x j.castSucc (x j.castSucc + 1) ∉ B)).image
                (fun x => x (Fin.last D)) ⊆ Z :=
            Finset.image_subset_image (Finset.filter_subset _ _)
          rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x (Fin.last D)) (t := Z)
            (fun x hx => Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩)]
          refine Finset.sum_congr rfl fun z _ => ?_
          congr 1
          ext x
          simp only [fiber, Finset.mem_filter]
          tauto
        rw [hsplit]
        refine Finset.sum_congr rfl fun z _ => ?_
        refine Finset.card_bij (fun x _ => Fin.init x) ?_ ?_ ?_
        · intro x hx
          simp only [fiber, Finset.mem_filter] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
            ⟨x, Finset.mem_filter.mpr hx.1, rfl⟩, ?_⟩
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨w, hw, hw_init⟩
          simp only [fiber, Finset.mem_filter] at hw
          have heq : w = Function.update x j.castSucc (x j.castSucc + 1) := by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · rw [hw.2, Function.update_of_ne (Fin.castSucc_ne_last j).symm, hx.1.2]
            · intro k
              have hk := congrFun hw_init k
              simpa [Fin.init, Function.update_apply] using hk
          rw [heq] at hw
          exact hx.2 hw.1
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [fiber, Finset.mem_filter] at hx₁ hx₂
          ext i
          refine Fin.lastCases ?_ ?_ i
          · rw [hx₁.1.2, hx₂.1.2]
          · intro k
            have := congrFun heq k
            simpa [Fin.init] using this
        · intro y hy
          simp only [Finset.mem_filter] at hy
          rcases Finset.mem_image.mp hy.1 with ⟨x, hx, rfl⟩
          simp only [fiber, Finset.mem_filter] at hx
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr hx, ?_⟩, rfl⟩
          intro hmem
          apply hy.2
          refine Finset.mem_image.mpr ⟨Function.update x j.castSucc (x j.castSucc + 1), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
            rw [Function.update_of_ne (Fin.castSucc_ne_last j).symm, hx.2]
          · ext k
            simp [Fin.init, Function.update_apply]
      -- Pick a slice z₀ maximizing |(proj z).card|.
      obtain ⟨z₀, hz₀Z, hz₀_max⟩ := Finset.exists_max_image Z (fun z => (proj z).card) hZ_ne
      -- Bound on the last coordinate: at least (proj z₀).card.
      have hlast_ge : (proj z₀).card ≤
          (B.filter (fun x => Function.update x (Fin.last D) (x (Fin.last D) + 1) ∉ B)).card := by
        let col : (Fin D → ℤ) → Finset ℤ :=
          fun y => (B.filter (fun x => Fin.init x = y)).image (fun x => x (Fin.last D))
        have hcol_ne : ∀ y ∈ proj z₀, (col y).Nonempty := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          simp only [fiber, Finset.mem_filter] at hx
          exact ⟨x (Fin.last D), Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx.1, rfl⟩, rfl⟩⟩
        let top : (Fin D → ℤ) → Fin (D + 1) → ℤ := fun y =>
          if hy : y ∈ proj z₀ then Fin.snoc y ((col y).max' (hcol_ne y hy))
          else Fin.snoc y 0
        refine Finset.card_le_card_of_injOn top ?_ ?_
        · intro y hy
          have hy' : y ∈ proj z₀ := Finset.mem_coe.mp hy
          simp only [Finset.mem_coe, top, dif_pos hy']
          set zmax := (col y).max' (hcol_ne y hy')
          have hzmax_mem : zmax ∈ col y := Finset.max'_mem _ _
          rcases Finset.mem_image.mp hzmax_mem with ⟨x, hx, hxz⟩
          simp only [Finset.mem_filter] at hx
          let snoc_yz : Fin (D + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) y zmax
          have hx_eq : snoc_yz = x := by
            simp only [snoc_yz]
            rw [← hx.2, ← hxz]
            exact Fin.snoc_init_self x
          refine Finset.mem_filter.mpr ⟨show snoc_yz ∈ B from hx_eq.symm ▸ hx.1, ?_⟩
          intro hmem
          have hinit_upd : Fin.init (Function.update snoc_yz (Fin.last D)
              (snoc_yz (Fin.last D) + 1)) = y := by
            ext k
            simp [snoc_yz, Fin.init]
          have hlast_upd : Function.update snoc_yz (Fin.last D)
              (snoc_yz (Fin.last D) + 1) (Fin.last D) = zmax + 1 := by
            simp [snoc_yz]
          have hmem_col : zmax + 1 ∈ col y := by
            refine Finset.mem_image.mpr
              ⟨Function.update snoc_yz (Fin.last D) (snoc_yz (Fin.last D) + 1),
               Finset.mem_filter.mpr ⟨hmem, hinit_upd⟩, hlast_upd⟩
          have hle := Finset.le_max' (col y) (zmax + 1) hmem_col
          omega
        · intro y₁ hy₁ y₂ hy₂ heq
          have hy₁' : y₁ ∈ proj z₀ := Finset.mem_coe.mp hy₁
          have hy₂' : y₂ ∈ proj z₀ := Finset.mem_coe.mp hy₂
          simp only [top, dif_pos hy₁', dif_pos hy₂'] at heq
          have := congrArg Fin.init heq
          simpa using this
      -- Combine the first D coordinates and the last coordinate.
      rw [Fin.sum_univ_castSucc]
      have hfirst_sum :
          ∑ j : Fin D,
            ((B.filter (fun x => Function.update x j.castSucc (x j.castSucc + 1) ∉ B)).card : ℝ) ≥
          ∑ z ∈ Z, ((proj z).card : ℝ) * ((D : ℝ) - Real.log ((proj z).card : ℝ) / Real.log 2) := by
        have heq :
            ∑ j : Fin D,
              ((B.filter (fun x =>
                Function.update x j.castSucc (x j.castSucc + 1) ∉ B)).card : ℝ) =
            ∑ z ∈ Z, ∑ j : Fin D,
              (((proj z).filter (fun y => Function.update y j (y j + 1) ∉ proj z)).card : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          exact_mod_cast hinit_bdry j
        rw [heq]
        exact Finset.sum_le_sum fun z hz => zd_edge_isoperimetric D (proj z) (hproj_ne z hz)
      have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
      have hz0_pos : (0 : ℝ) < ((proj z₀).card : ℝ) := by
        exact_mod_cast (hproj_ne z₀ hz₀Z).card_pos
      have hz0_le_B : ((proj z₀).card : ℝ) ≤ (B.card : ℝ) := by
        have hle : (proj z₀).card ≤ B.card := by
          rw [hB_card_sum]
          exact Finset.single_le_sum (f := fun z => (proj z).card)
            (fun _ _ => Nat.zero_le _) hz₀Z
        exact_mod_cast hle
      have ht0 : 0 < ((proj z₀).card : ℝ) / (B.card : ℝ) := div_pos hz0_pos hB_pos
      have ht1 : ((proj z₀).card : ℝ) / (B.card : ℝ) ≤ 1 := (div_le_one hB_pos).mpr hz0_le_B
      have hkey := one_le_sub_log_div_log_two ht0 ht1
      have hlog_div :
          Real.log (((proj z₀).card : ℝ) / (B.card : ℝ)) =
            Real.log ((proj z₀).card : ℝ) - Real.log (B.card : ℝ) :=
        Real.log_div (ne_of_gt hz0_pos) (ne_of_gt hB_pos)
      rw [hlog_div] at hkey
      have hkey_mul :
          (B.card : ℝ) * (1 - Real.log (B.card : ℝ) / Real.log 2) ≤
            ((proj z₀).card : ℝ) - (B.card : ℝ) * (Real.log ((proj z₀).card : ℝ) / Real.log 2) := by
        have hm := mul_le_mul_of_nonneg_left hkey (le_of_lt hB_pos)
        have h1 : (B.card : ℝ) * (((proj z₀).card : ℝ) / (B.card : ℝ)) = ((proj z₀).card : ℝ) :=
          mul_div_cancel₀ _ (ne_of_gt hB_pos)
        have h2 : (B.card : ℝ) * (((proj z₀).card : ℝ) / (B.card : ℝ) -
            (Real.log ((proj z₀).card : ℝ) - Real.log (B.card : ℝ)) / Real.log 2) =
            ((proj z₀).card : ℝ) - (B.card : ℝ) * (Real.log ((proj z₀).card : ℝ) / Real.log 2) +
            (B.card : ℝ) * (Real.log (B.card : ℝ) / Real.log 2) := by
          rw [mul_sub, h1, sub_div, mul_sub]
          ring
        linarith
      have hsum_proj_r : ∑ z ∈ Z, ((proj z).card : ℝ) = (B.card : ℝ) := by
        exact_mod_cast hB_card_sum.symm
      have hsum_lower :
          (B.card : ℝ) * ((D : ℝ) - Real.log ((proj z₀).card : ℝ) / Real.log 2) ≤
            ∑ z ∈ Z, ((proj z).card : ℝ) * ((D : ℝ) - Real.log ((proj z).card : ℝ) / Real.log 2) := by
        calc (B.card : ℝ) * ((D : ℝ) - Real.log ((proj z₀).card : ℝ) / Real.log 2)
            = ∑ z ∈ Z, ((proj z).card : ℝ) * ((D : ℝ) - Real.log ((proj z₀).card : ℝ) / Real.log 2) := by
                rw [← Finset.sum_mul, hsum_proj_r]
          _ ≤ ∑ z ∈ Z, ((proj z).card : ℝ) * ((D : ℝ) - Real.log ((proj z).card : ℝ) / Real.log 2) := by
                refine Finset.sum_le_sum fun z hz => ?_
                have hz_pos : (0 : ℝ) < ((proj z).card : ℝ) := by
                  exact_mod_cast (hproj_ne z hz).card_pos
                have hz_le : ((proj z).card : ℝ) ≤ ((proj z₀).card : ℝ) := by
                  exact_mod_cast hz₀_max z hz
                have hlog_le : Real.log ((proj z).card : ℝ) ≤ Real.log ((proj z₀).card : ℝ) :=
                  Real.log_le_log hz_pos hz_le
                have hdiv_le : Real.log ((proj z).card : ℝ) / Real.log 2 ≤
                    Real.log ((proj z₀).card : ℝ) / Real.log 2 :=
                  div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2_pos)
                exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hz_pos)
      have hlast_r : ((proj z₀).card : ℝ) ≤
          ((B.filter (fun x => Function.update x (Fin.last D) (x (Fin.last D) + 1) ∉ B)).card : ℝ) := by
        exact_mod_cast hlast_ge
      push_cast
      linarith

end LatticeIsoperimetric

namespace LampGroup

variable {S : Set ℕ}

/-- Triangle inequality for right-multiplication edge boundaries in any group. -/
theorem boundary_mul_le {G : Type*} [Group G] (A : Finset G) (u v : G) :
    (A.filter (fun g => g * (u * v) ∉ A)).card ≤
      (A.filter (fun g => g * u ∉ A)).card + (A.filter (fun g => g * v ∉ A)).card := by
  let E₁ := A.filter (fun g => g * u ∉ A)
  let E₂ := A.filter (fun g => g * u ∈ A ∧ (g * u) * v ∉ A)
  have hsub : A.filter (fun g => g * (u * v) ∉ A) ⊆ E₁ ∪ E₂ := by
    intro g hg
    simp only [Finset.mem_filter] at hg
    simp only [Finset.mem_union, E₁, E₂, Finset.mem_filter]
    by_cases hgu : g * u ∈ A
    · right
      exact ⟨hg.1, hgu, by simpa [mul_assoc] using hg.2⟩
    · left
      exact ⟨hg.1, hgu⟩
  have hE₂ : E₂.card ≤ (A.filter (fun g => g * v ∉ A)).card := by
    refine Finset.card_le_card_of_injOn (fun g => g * u) ?_ ?_
    · intro g hg
      simp only [E₂, Finset.mem_coe, Finset.mem_filter] at hg
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hg.2.1, hg.2.2⟩)
    · intro g₁ _ g₂ _ h
      exact mul_right_cancel h
  calc (A.filter (fun g => g * (u * v) ∉ A)).card
      ≤ (E₁ ∪ E₂).card := Finset.card_le_card hsub
    _ ≤ E₁.card + E₂.card := Finset.card_union_le _ _
    _ ≤ E₁.card + (A.filter (fun g => g * v ∉ A)).card := Nat.add_le_add_left hE₂ _

/-- Right-boundary of a word product is bounded by word length times the generator boundary sum. -/
theorem word_boundary_le {G : Type*} [Group G] (gen : Finset G) (A : Finset G) :
    ∀ l : List G, (∀ s ∈ l, s ∈ gen) →
      (A.filter (fun g => g * l.prod ∉ A)).card ≤
        l.length * ∑ s ∈ gen, (A.filter (fun g => g * s ∉ A)).card
  | [], _ => by
      simp
  | s :: t, hmem => by
      have hs : s ∈ gen := hmem s (List.mem_cons_self ..)
      have ht : ∀ x ∈ t, x ∈ gen := fun x hx => hmem x (List.mem_cons_of_mem _ hx)
      have h1 := boundary_mul_le A s t.prod
      have h2 := word_boundary_le gen A t ht
      have h3 : (A.filter (fun g => g * s ∉ A)).card ≤
          ∑ r ∈ gen, (A.filter (fun g => g * r ∉ A)).card :=
        Finset.single_le_sum (f := fun r => (A.filter (fun g => g * r ∉ A)).card)
          (fun _ _ => Nat.zero_le _) hs
      simp only [List.prod_cons, List.length_cons]
      have hmul : (t.length + 1) * ∑ r ∈ gen, (A.filter (fun g => g * r ∉ A)).card =
          (∑ r ∈ gen, (A.filter (fun g => g * r ∉ A)).card) +
          t.length * ∑ r ∈ gen, (A.filter (fun g => g * r ∉ A)).card := by ring
      rw [hmul]
      exact le_trans h1 (Nat.add_le_add h3 h2)

/-- Coordinate projection of `g.comm` onto the `g.pos`-shifted rectangle
`[g.pos, g.pos + m) × [g.pos + 3*m, g.pos + 4*m)`. -/
noncomputable def rectCoord (m : ℕ) (g : LampGroup S) : Fin (m * m) → ℤ := fun k =>
  let ij := finProdFinEquiv.symm k
  g.comm (g.pos + (ij.1.1 : ℤ), g.pos + ((3 * m + ij.2.1 : ℕ) : ℤ))

/-- Complement of the `g.pos`-shifted rectangle in `LampGroup S`. -/
noncomputable def rectBase (m : ℕ) (g : LampGroup S) : LampGroup S :=
  ⟨g.pos, g.lamp,
   g.comm.filter (fun p =>
     ¬ (g.pos ≤ p.1 ∧ p.1 < g.pos + (m : ℤ) ∧
        g.pos + (3 * m : ℕ) ≤ p.2 ∧ p.2 < g.pos + (4 * m : ℕ)))⟩

theorem rectBase_coord_injective (m : ℕ) {g₁ g₂ : LampGroup S}
    (hb : rectBase m g₁ = rectBase m g₂) (hc : rectCoord m g₁ = rectCoord m g₂) :
    g₁ = g₂ := by
  have hpos : g₁.pos = g₂.pos := by
    simpa [rectBase] using congrArg LampGroup.pos hb
  have hlamp : g₁.lamp = g₂.lamp := by
    simpa [rectBase] using congrArg LampGroup.lamp hb
  have hcomm : g₁.comm = g₂.comm := by
    ext ⟨x, y⟩
    by_cases hrect :
        g₁.pos ≤ x ∧ x < g₁.pos + (m : ℤ) ∧
        g₁.pos + (3 * m : ℕ) ≤ y ∧ y < g₁.pos + (4 * m : ℕ)
    · let i : ℕ := (x - g₁.pos).toNat
      let j : ℕ := (y - g₁.pos - (3 * m : ℕ)).toNat
      have hi : i < m := by omega
      have hj : j < m := by omega
      let k : Fin (m * m) := finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩)
      have hk := congrFun hc k
      simp only [rectCoord, k, Equiv.symm_apply_apply] at hk
      have hx : g₁.pos + (i : ℤ) = x := by omega
      have hy : g₁.pos + ((3 * m + j : ℕ) : ℤ) = y := by push_cast; omega
      rw [← hpos, hx, hy] at hk
      exact hk
    · have hbase_xy := DFunLike.congr_fun (congrArg LampGroup.comm hb) (x, y)
      simp only [rectBase, Finsupp.filter_apply] at hbase_xy
      rw [← hpos] at hbase_xy
      rw [if_pos hrect, if_pos hrect] at hbase_xy
      exact hbase_xy
  exact LampGroup.ext hpos hlamp hcomm

theorem rectBase_mul_commGen {m : ℕ} (g : LampGroup S) (i j : Fin m)
    (hS : (((3 * m + j.1 : ℕ) : ℤ) - (i.1 : ℤ)).toNat ∈ S) :
    rectBase m (g * commGen (i.1 : ℤ) ((3 * m + j.1 : ℕ) : ℤ)) = rectBase m g := by
  have hij : (i.1 : ℤ) < ((3 * m + j.1 : ℕ) : ℤ) := by
    have := i.2
    omega
  rw [commGen_eq hij hS]
  refine LampGroup.ext (by simp [rectBase]) (by simp [rectBase]) ?_
  ext ⟨x, y⟩
  simp only [rectBase, mul_comm_field, mul_pos, add_zero, shift_zero, cocycle_zero_right,
    Finsupp.filter_apply, Finsupp.add_apply, shift2_apply, Finsupp.single_apply]
  by_cases hrect :
      g.pos ≤ x ∧ x < g.pos + (m : ℤ) ∧
      g.pos + (3 * m : ℕ) ≤ y ∧ y < g.pos + (4 * m : ℕ)
  · rw [if_neg (not_not.mpr hrect), if_neg (not_not.mpr hrect)]
  · rw [if_pos hrect, if_pos hrect, if_neg, add_zero]
    intro h2
    rcases Prod.mk.inj h2 with ⟨hx, hy⟩
    have hi := i.2
    have hj := j.2
    apply hrect
    refine ⟨by omega, by omega, by push_cast; omega, by push_cast; omega⟩

theorem rectCoord_mul_commGen {m : ℕ} (g : LampGroup S) (k : Fin (m * m))
    (hS : (((3 * m + (finProdFinEquiv.symm k).2.1 : ℕ) : ℤ) -
      ((finProdFinEquiv.symm k).1.1 : ℤ)).toNat ∈ S) :
    rectCoord m (g * commGen ((finProdFinEquiv.symm k).1.1 : ℤ)
        ((3 * m + (finProdFinEquiv.symm k).2.1 : ℕ) : ℤ)) =
      Function.update (rectCoord m g) k (rectCoord m g k + 1) := by
  set ij := finProdFinEquiv.symm k
  have hij : (ij.1.1 : ℤ) < ((3 * m + ij.2.1 : ℕ) : ℤ) := by
    have := ij.1.2
    omega
  rw [commGen_eq hij hS]
  ext k'
  simp only [rectCoord, mul_comm_field, mul_pos, add_zero, shift_zero, cocycle_zero_right,
    Finsupp.add_apply, shift2_apply, Finsupp.single_apply, Function.update_apply]
  set ij' := finProdFinEquiv.symm k'
  by_cases hkk : k' = k
  · subst hkk
    rw [if_pos rfl, if_pos (Prod.ext (by simp [ij, ij']) (by simp [ij, ij']))]
  · rw [if_neg hkk, if_neg, add_zero]
    intro heq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    have h1' : ij.1 = ij'.1 := Fin.ext (by omega)
    have h2' : ij.2 = ij'.2 := Fin.ext (by push_cast at h2; omega)
    have hij_eq : ij = ij' := Prod.ext h1' h2'
    exact hkk (finProdFinEquiv.symm.injective hij_eq.symm)

/-- Edge-isoperimetric inequality on `LampGroup S` when `(L₁, L₂] ⊆ S`. -/
theorem lampGroup_edge_isoperimetric {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 100 ≤ L₂)
    (h4 : 4 * L₁ + 4 ≤ L₂) (hinc : ∀ d, L₁ < d → d ≤ L₂ → d ∈ S)
    {A : Finset (LampGroup S)} (hA : A.Nonempty)
    {M : ℝ} (hAM : (A.card : ℝ) ≤ M) (hM : Real.log M / Real.log 2 ≤ (L₂ : ℝ) ^ 2 / 100) :
    (A.card : ℝ) / (48 * Real.sqrt (18 * ((L₁ : ℝ) ^ 2 + Real.log M + 1))) ≤
      ∑ s ∈ genSet S, ((A.filter (fun g => g * s ∉ A)).card : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hA_ge1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by linarith
  have hM_ge1 : (1 : ℝ) ≤ M := le_trans hA_ge1 hAM
  have hlogA_nn : 0 ≤ Real.log (A.card : ℝ) := Real.log_nonneg hA_ge1
  have hlogA_le_M : Real.log (A.card : ℝ) ≤ Real.log M := Real.log_le_log hA_pos hAM
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM_ge1
  let log2A : ℝ := Real.log (A.card : ℝ) / Real.log 2
  have hlog2A_nn : 0 ≤ log2A := div_nonneg hlogA_nn (le_of_lt hlog2_pos)
  have hlog2A_le : log2A ≤ (L₂ : ℝ) ^ 2 / 100 :=
    le_trans (div_le_div_of_nonneg_right hlogA_le_M (le_of_lt hlog2_pos)) hM
  let m : ℕ := max (L₁ + 1) (Nat.ceil (Real.sqrt (2 * log2A + 2)))
  have hm_ge_L1 : L₁ + 1 ≤ m := le_max_left _ _
  have hm_pos : 1 ≤ m := by omega
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_sq_ge : 2 * log2A + 2 ≤ (m : ℝ) ^ 2 := by
    have hceil : Real.sqrt (2 * log2A + 2) ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right (L₁ + 1) _)
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hceil
    rw [Real.mul_self_sqrt (by linarith)] at hsq
    simpa [sq] using hsq
  have h4m_le_L2 : 4 * m ≤ L₂ := by
    by_cases hcase : L₁ + 1 ≥ Nat.ceil (Real.sqrt (2 * log2A + 2))
    · have hm_eq : m = L₁ + 1 := max_eq_left hcase
      omega
    · have hm_eq : m = Nat.ceil (Real.sqrt (2 * log2A + 2)) := max_eq_right (le_of_not_ge hcase)
      have hL2_r : (100 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast hL₂
      have harg : 2 * log2A + 2 ≤ ((L₂ : ℝ) / 7) ^ 2 := by nlinarith
      have hsqrt : Real.sqrt (2 * log2A + 2) ≤ (L₂ : ℝ) / 7 := by
        calc Real.sqrt (2 * log2A + 2)
            ≤ Real.sqrt (((L₂ : ℝ) / 7) ^ 2) := Real.sqrt_le_sqrt harg
          _ = (L₂ : ℝ) / 7 := Real.sqrt_sq (by linarith)
      have hm_lt : (m : ℝ) < (L₂ : ℝ) / 7 + 1 := by
        rw [hm_eq]
        have := Nat.ceil_lt_add_one (Real.sqrt_nonneg (2 * log2A + 2))
        linarith
      have h4m_r : (4 * m : ℝ) ≤ (L₂ : ℝ) := by linarith
      exact_mod_cast h4m_r
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt (18 * ((L₁ : ℝ) ^ 2 + Real.log M + 1)) := by
    have hL1_r : (1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL₁
    have hm_le : (m : ℝ) ≤ (L₁ : ℝ) + 1 + (Real.sqrt (2 * log2A + 2) + 1) := by
      have h1 : (L₁ + 1 : ℝ) ≤ (L₁ : ℝ) + 1 + (Real.sqrt (2 * log2A + 2) + 1) := by
        linarith [Real.sqrt_nonneg (2 * log2A + 2)]
      have h2 : (Nat.ceil (Real.sqrt (2 * log2A + 2)) : ℝ) ≤
          (L₁ : ℝ) + 1 + (Real.sqrt (2 * log2A + 2) + 1) := by
        have := Nat.ceil_lt_add_one (Real.sqrt_nonneg (2 * log2A + 2))
        linarith
      have : (m : ℝ) = max ((L₁ + 1 : ℕ) : ℝ) ((Nat.ceil (Real.sqrt (2 * log2A + 2)) : ℕ) : ℝ) := by
        simp [m]
      rw [this]
      exact max_le (by push_cast; exact h1) h2
    have hlog2A_le2 : log2A ≤ 2 * Real.log M := by
      calc log2A = Real.log (A.card : ℝ) / Real.log 2 := rfl
        _ ≤ Real.log M / Real.log 2 := div_le_div_of_nonneg_right hlogA_le_M (le_of_lt hlog2_pos)
        _ ≤ Real.log M / (1 / 2) := by
            by_cases h0 : Real.log M = 0
            · simp [h0]
            · exact div_le_div_of_nonneg_left hlogM_nn (by norm_num) (le_of_lt hlog2_gt_half)
        _ = 2 * Real.log M := by ring
    have hsq_le : (m : ℝ) ^ 2 ≤ 18 * ((L₁ : ℝ) ^ 2 + Real.log M + 1) := by
      have hsq_s : (Real.sqrt (2 * log2A + 2)) ^ 2 = 2 * log2A + 2 :=
        Real.sq_sqrt (by linarith)
      have h1 : (m : ℝ) ^ 2 ≤ ((L₁ : ℝ) + 2 + Real.sqrt (2 * log2A + 2)) ^ 2 := by
        have hm_le' : (m : ℝ) ≤ (L₁ : ℝ) + 2 + Real.sqrt (2 * log2A + 2) := by linarith
        nlinarith [Real.sqrt_nonneg (2 * log2A + 2)]
      have h2 : ((L₁ : ℝ) + 2 + Real.sqrt (2 * log2A + 2)) ^ 2 ≤
          2 * ((L₁ : ℝ) + 2) ^ 2 + 2 * (Real.sqrt (2 * log2A + 2)) ^ 2 := by
        nlinarith [sq_nonneg ((L₁ : ℝ) + 2 - Real.sqrt (2 * log2A + 2))]
      nlinarith
    calc (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq (le_of_lt hm_r_pos)).symm
      _ ≤ Real.sqrt (18 * ((L₁ : ℝ) ^ 2 + Real.log M + 1)) := Real.sqrt_le_sqrt hsq_le
  -- Active commutator generators for each k : Fin (m * m).
  have hS_mem : ∀ k : Fin (m * m),
      (((3 * m + (finProdFinEquiv.symm k).2.1 : ℕ) : ℤ) -
        ((finProdFinEquiv.symm k).1.1 : ℤ)).toNat ∈ S := by
    intro k
    have hi := (finProdFinEquiv.symm k).1.2
    have hj := (finProdFinEquiv.symm k).2.2
    apply hinc
    · omega
    · omega
  let w : Fin (m * m) → LampGroup S := fun k =>
    commGen ((finProdFinEquiv.symm k).1.1 : ℤ) ((3 * m + (finProdFinEquiv.symm k).2.1 : ℕ) : ℤ)
  -- Partition A by rectBase m.
  let bases : Finset (LampGroup S) := A.image (rectBase m)
  let fiber : LampGroup S → Finset (LampGroup S) := fun b => A.filter (fun g => rectBase m g = b)
  let proj : LampGroup S → Finset (Fin (m * m) → ℤ) := fun b => (fiber b).image (rectCoord m)
  have hproj_card : ∀ b, (proj b).card = (fiber b).card := by
    intro b
    apply Finset.card_image_of_injOn
    intro g₁ hg₁ g₂ hg₂ hcoord
    simp only [fiber, Finset.mem_coe, Finset.mem_filter] at hg₁ hg₂
    exact rectBase_coord_injective m (hg₁.2.trans hg₂.2.symm) hcoord
  have hA_card_sum : A.card = ∑ b ∈ bases, (proj b).card := by
    have hpart : A.card = ∑ b ∈ bases, (fiber b).card := by
      simpa [bases, fiber] using (Finset.card_eq_sum_card_image (f := rectBase m) A)
    rw [hpart]
    exact Finset.sum_congr rfl (fun b _ => (hproj_card b).symm)
  have hproj_ne : ∀ b ∈ bases, (proj b).Nonempty := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨g, hg, rfl⟩
    exact ⟨rectCoord m g, Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, rfl⟩, rfl⟩⟩
  -- For each k : Fin (m * m), relate right-boundary of A by w k to coordinate boundaries of proj b.
  have hbdry_eq : ∀ k : Fin (m * m),
      (A.filter (fun g => g * w k ∉ A)).card =
        ∑ b ∈ bases,
          ((proj b).filter (fun x => Function.update x k (x k + 1) ∉ proj b)).card := by
    intro k
    have hsplit : (A.filter (fun g => g * w k ∉ A)).card =
        ∑ b ∈ bases, ((fiber b).filter (fun g => g * w k ∉ A)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := rectBase m) (t := bases)
        (fun g hg => Finset.mem_image.mpr ⟨g, (Finset.mem_filter.mp hg).1, rfl⟩)]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1; ext g; simp only [fiber, Finset.mem_filter]; tauto
    rw [hsplit]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.card_bij (fun g _ => rectCoord m g) ?_ ?_ ?_
    · intro g hg
      simp only [fiber, Finset.mem_filter] at hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨g, Finset.mem_filter.mpr hg.1, rfl⟩, ?_⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨h, hh, hcoord⟩
      simp only [fiber, Finset.mem_filter] at hh
      have hbase_gw : rectBase m (g * w k) = b := by
        rw [← hg.1.2]
        exact rectBase_mul_commGen g _ _ (hS_mem k)
      have hcoord_gw : rectCoord m (g * w k) = Function.update (rectCoord m g) k
          (rectCoord m g k + 1) := rectCoord_mul_commGen g k (hS_mem k)
      have heq : h = g * w k :=
        rectBase_coord_injective m (hh.2.trans hbase_gw.symm) (hcoord.trans hcoord_gw.symm)
      rw [heq] at hh
      exact hg.2 hh.1
    · intro g₁ hg₁ g₂ hg₂ hcoord
      simp only [fiber, Finset.mem_filter] at hg₁ hg₂
      exact rectBase_coord_injective m (hg₁.1.2.trans hg₂.1.2.symm) hcoord
    · intro x hx
      simp only [Finset.mem_filter] at hx
      rcases Finset.mem_image.mp hx.1 with ⟨g, hg, rfl⟩
      simp only [fiber, Finset.mem_filter] at hg
      refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr hg, ?_⟩, rfl⟩
      intro hmem
      apply hx.2
      refine Finset.mem_image.mpr ⟨g * w k, ?_, rectCoord_mul_commGen g k (hS_mem k)⟩
      refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      rw [← hg.2]
      exact rectBase_mul_commGen g _ _ (hS_mem k)
  -- Lower bound on ∑ k |∂(A, w k)| via zd_edge_isoperimetric on each fiber.
  have hsum_wk_ge :
      (A.card : ℝ) * (((m * m : ℕ) : ℝ) / 2) ≤
        ∑ k : Fin (m * m), ((A.filter (fun g => g * w k ∉ A)).card : ℝ) := by
    have heq :
        ∑ k : Fin (m * m), ((A.filter (fun g => g * w k ∉ A)).card : ℝ) =
        ∑ b ∈ bases, ∑ k : Fin (m * m),
          (((proj b).filter (fun x => Function.update x k (x k + 1) ∉ proj b)).card : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact_mod_cast hbdry_eq k
    rw [heq]
    have hsum_proj_r : ∑ b ∈ bases, ((proj b).card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast hA_card_sum.symm
    calc (A.card : ℝ) * (((m * m : ℕ) : ℝ) / 2)
        = ∑ b ∈ bases, ((proj b).card : ℝ) * (((m * m : ℕ) : ℝ) / 2) := by
            rw [← Finset.sum_mul, hsum_proj_r]
      _ ≤ ∑ b ∈ bases, ((proj b).card : ℝ) *
            (((m * m : ℕ) : ℝ) - Real.log ((proj b).card : ℝ) / Real.log 2) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hb_pos : (0 : ℝ) < ((proj b).card : ℝ) := by
              exact_mod_cast (hproj_ne b hb).card_pos
            have hb_le : ((proj b).card : ℝ) ≤ (A.card : ℝ) := by
              have : (proj b).card ≤ A.card := by
                rw [hA_card_sum]
                exact Finset.single_le_sum (f := fun b => (proj b).card)
                  (fun _ _ => Nat.zero_le _) hb
              exact_mod_cast this
            have hlog_le : Real.log ((proj b).card : ℝ) / Real.log 2 ≤ log2A :=
              div_le_div_of_nonneg_right (Real.log_le_log hb_pos hb_le) (le_of_lt hlog2_pos)
            have hmm : (((m * m : ℕ) : ℝ)) = (m : ℝ) ^ 2 := by push_cast; ring
            exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hb_pos)
      _ ≤ ∑ b ∈ bases, ∑ k : Fin (m * m),
            (((proj b).filter (fun x => Function.update x k (x k + 1) ∉ proj b)).card : ℝ) :=
            Finset.sum_le_sum fun b hb => zd_edge_isoperimetric (m * m) (proj b) (hproj_ne b hb)
  -- Upper bound on ∑ k |∂(A, w k)| via word length ≤ 24 * m.
  have hsum_wk_le :
      ∑ k : Fin (m * m), ((A.filter (fun g => g * w k ∉ A)).card : ℝ) ≤
        (((m * m : ℕ) : ℝ)) * (24 * (m : ℝ)) *
          ∑ s ∈ genSet S, ((A.filter (fun g => g * s ∉ A)).card : ℝ) := by
    have hterm : ∀ k : Fin (m * m),
        ((A.filter (fun g => g * w k ∉ A)).card : ℝ) ≤
          (24 * (m : ℝ)) * ∑ s ∈ genSet S, ((A.filter (fun g => g * s ∉ A)).card : ℝ) := by
      intro k
      set ij := finProdFinEquiv.symm k
      have hprod : (commGenWord (S := S) ij.1.1 (3 * m + ij.2.1)).prod = w k := by
        simpa [w, ij] using commGenWord_prod (S := S) ij.1.1 (3 * m + ij.2.1)
      have hlen : (commGenWord (S := S) ij.1.1 (3 * m + ij.2.1)).length ≤ 24 * m := by
        rw [commGenWord_length]
        have hi := ij.1.2
        have hj := ij.2.2
        omega
      have hwb := word_boundary_le (genSet S) A (commGenWord (S := S) ij.1.1 (3 * m + ij.2.1))
        (commGenWord_mem _ _)
      rw [hprod] at hwb
      have hnat : (A.filter (fun g => g * w k ∉ A)).card ≤
          (24 * m) * ∑ s ∈ genSet S, (A.filter (fun g => g * s ∉ A)).card :=
        le_trans hwb (Nat.mul_le_mul_right _ hlen)
      exact_mod_cast hnat
    calc ∑ k : Fin (m * m), ((A.filter (fun g => g * w k ∉ A)).card : ℝ)
        ≤ ∑ _k : Fin (m * m),
            (24 * (m : ℝ)) * ∑ s ∈ genSet S, ((A.filter (fun g => g * s ∉ A)).card : ℝ) :=
            Finset.sum_le_sum (fun k _ => hterm k)
      _ = (((m * m : ℕ) : ℝ)) * ((24 * (m : ℝ)) *
            ∑ s ∈ genSet S, ((A.filter (fun g => g * s ∉ A)).card : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (((m * m : ℕ) : ℝ)) * (24 * (m : ℝ)) *
            ∑ s ∈ genSet S, ((A.filter (fun g => g * s ∉ A)).card : ℝ) := by ring
  -- Cancel m * m > 0 and replace m by √(18 * (L₁² + log M + 1)).
  have hmm_pos : (0 : ℝ) < (((m * m : ℕ) : ℝ)) := by positivity
  have hgen_ge_m :
      (A.card : ℝ) / (48 * (m : ℝ)) ≤
        ∑ s ∈ genSet S, ((A.filter (fun g => g * s ∉ A)).card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hcomb := le_trans hsum_wk_ge hsum_wk_le
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt (18 * ((L₁ : ℝ) ^ 2 + Real.log M + 1)) := by
    apply Real.sqrt_pos.mpr
    have : (1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL₁
    nlinarith
  refine le_trans ?_ hgen_ge_m
  exact div_le_div_of_nonneg_left (le_of_lt hA_pos) (by positivity) (by linarith)

/-- `μ_S²` has nonnegative coefficients. -/
theorem walkStep_sq_coeff_nonneg (g : LampGroup S) :
    0 ≤ (walkStep S * walkStep S).coeff g := by
  simpa [sq] using walkStep_pow_coeff_nonneg (S := S) 2 g

/-- `μ_S²` has total mass `1`. -/
theorem walkStep_sq_coeff_sum :
    (walkStep S * walkStep S).coeff.sum (fun _ v => v) = 1 := by
  simpa [sq] using walkStep_pow_coeff_sum (S := S) 2

/-- Coefficient of `walkStep S` at `1` is `99 / 100`. -/
theorem walkStep_coeff_one : (walkStep S).coeff 1 = 99 / 100 := by
  unfold walkStep
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, if_true, if_neg (genT_ne_one (S := S)),
    if_neg (genT_inv_ne_one (S := S)), if_neg (genA_ne_one (S := S)),
    if_neg (genA_inv_ne_one (S := S))]
  norm_num

/-- Coefficient of `walkStep S` at every `s ∈ genSet S` is `1 / 400`. -/
theorem walkStep_coeff_gen {s : LampGroup S} (hs : s ∈ genSet S) :
    (walkStep S).coeff s = 1 / 400 := by
  simp only [genSet, Finset.mem_insert, Finset.mem_singleton] at hs
  unfold walkStep
  rcases hs with rfl | rfl | rfl | rfl
  · simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, if_true, if_neg (genT_ne_one (S := S)).symm,
      if_neg (genT_ne_genT_inv (S := S)).symm, if_neg (genT_ne_genA (S := S)).symm,
      if_neg (genT_ne_genA_inv (S := S)).symm]
    norm_num
  · simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, if_true, if_neg (genT_inv_ne_one (S := S)).symm,
      if_neg (genT_ne_genT_inv (S := S)), if_neg (genT_inv_ne_genA (S := S)).symm,
      if_neg (genT_inv_ne_genA_inv (S := S)).symm]
    norm_num
  · simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, if_true, if_neg (genA_ne_one (S := S)).symm,
      if_neg (genT_ne_genA (S := S)), if_neg (genT_inv_ne_genA (S := S)),
      if_neg (genA_ne_genA_inv (S := S)).symm]
    norm_num
  · simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, if_true, if_neg (genA_inv_ne_one (S := S)).symm,
      if_neg (genT_ne_genA_inv (S := S)), if_neg (genT_inv_ne_genA_inv (S := S)),
      if_neg (genA_ne_genA_inv (S := S))]
    norm_num

/-- Coefficient of `μ_S²` at every `s ∈ genSet S` is at least `1 / 250`. -/
theorem walkStep_sq_coeff_ge_gen {s : LampGroup S} (hs : s ∈ genSet S) :
    (1 / 250 : ℝ) ≤ (walkStep S * walkStep S).coeff s := by
  have hs_ne_one : s ≠ 1 := by
    simp only [genSet, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact genT_ne_one
    · exact genT_inv_ne_one
    · exact genA_ne_one
    · exact genA_inv_ne_one
  rw [coeff_mul_eq_sum, Finsupp.sum]
  have h1_mem : (1 : LampGroup S) ∈ (walkStep S).coeff.support := by
    rw [Finsupp.mem_support_iff, walkStep_coeff_one]; norm_num
  have hs_mem : s ∈ (walkStep S).coeff.support := by
    rw [Finsupp.mem_support_iff, walkStep_coeff_gen hs]; norm_num
  have hpair_sub : ({1, s} : Finset (LampGroup S)) ⊆ (walkStep S).coeff.support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1_mem
    · exact hs_mem
  have hterm_nn : ∀ x ∈ (walkStep S).coeff.support,
      0 ≤ (walkStep S).coeff x * (walkStep S).coeff (x⁻¹ * s) := fun x _ =>
    mul_nonneg (by simpa using walkStep_pow_coeff_nonneg (S := S) 1 x)
      (by simpa using walkStep_pow_coeff_nonneg (S := S) 1 (x⁻¹ * s))
  calc (1 / 250 : ℝ)
      ≤ (walkStep S).coeff 1 * (walkStep S).coeff (1⁻¹ * s) +
        (walkStep S).coeff s * (walkStep S).coeff (s⁻¹ * s) := by
          rw [inv_one, one_mul, inv_mul_cancel, walkStep_coeff_one, walkStep_coeff_gen hs]
          norm_num
    _ = ∑ x ∈ ({1, s} : Finset (LampGroup S)),
          (walkStep S).coeff x * (walkStep S).coeff (x⁻¹ * s) := by
          rw [Finset.sum_pair hs_ne_one.symm]
    _ ≤ ∑ x ∈ (walkStep S).coeff.support,
          (walkStep S).coeff x * (walkStep S).coeff (x⁻¹ * s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun x hx _ => hterm_nn x hx)

/-- Exact Dirichlet energy identity for `returnProb S (2 * k) - returnProb S (2 * (k + 1))`. -/
theorem returnProb_sub_eq_dirichlet (k : ℕ) :
    returnProb S (2 * k) - returnProb S (2 * (k + 1)) =
      (1 / 2 : ℝ) * ∑ s ∈ (walkStep S * walkStep S).coeff.support,
        (walkStep S * walkStep S).coeff s *
          ∑ x ∈ (walkStep S ^ k).coeff.support ∪
            (walkStep S ^ k).coeff.support.image (· * s⁻¹),
            ((walkStep S ^ k).coeff x - (walkStep S ^ k).coeff (x * s)) ^ 2 := by
  set f := walkStep S ^ k
  set μ₂ := walkStep S * walkStep S
  have h2k2 : returnProb S (2 * (k + 1)) = (f * (μ₂ * f)).coeff 1 := by
    unfold returnProb
    have hpow : walkStep S ^ (2 * (k + 1)) = f * (μ₂ * f) := by
      simp only [f, μ₂]
      rw [show 2 * (k + 1) = k + (2 + k) by omega, pow_add, pow_add, sq]
    rw [hpow]
  have hinner :
      returnProb S (2 * (k + 1)) =
        ∑ s ∈ μ₂.coeff.support, μ₂.coeff s *
          ∑ x ∈ f.coeff.support, f.coeff x * f.coeff (x * s) := by
    rw [h2k2, coeff_mul_eq_sum, Finsupp.sum]
    have hstep : ∀ x ∈ f.coeff.support,
        f.coeff x * (μ₂ * f).coeff (x⁻¹ * 1) =
          ∑ s ∈ μ₂.coeff.support, μ₂.coeff s * (f.coeff x * f.coeff (x * s)) := by
      intro x _
      rw [mul_one, coeff_mul_eq_sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hinv : f.coeff (s⁻¹ * x⁻¹) = f.coeff (x * s) := by
        rw [← mul_inv_rev]
        exact walkStep_pow_coeff_inv k (x * s)
      rw [hinv]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
  have hdiff_s : ∀ s : LampGroup S,
      ∑ x ∈ f.coeff.support ∪ f.coeff.support.image (· * s⁻¹),
          (f.coeff x - f.coeff (x * s)) ^ 2 =
        2 * (∑ x ∈ f.coeff.support, (f.coeff x) ^ 2 -
          ∑ x ∈ f.coeff.support, f.coeff x * f.coeff (x * s)) := by
    intro s
    set U := f.coeff.support ∪ f.coeff.support.image (· * s⁻¹)
    have h1 : ∑ x ∈ U, (f.coeff x) ^ 2 = ∑ x ∈ f.coeff.support, (f.coeff x) ^ 2 := by
      symm
      refine Finset.sum_subset Finset.subset_union_left ?_
      intro x _ hx
      simp [Finsupp.notMem_support_iff.mp hx]
    have h2 : ∑ x ∈ U, (f.coeff (x * s)) ^ 2 = ∑ x ∈ f.coeff.support, (f.coeff x) ^ 2 := by
      have h2a : ∑ x ∈ U, (f.coeff (x * s)) ^ 2 =
          ∑ x ∈ f.coeff.support.image (· * s⁻¹), (f.coeff (x * s)) ^ 2 := by
        symm
        refine Finset.sum_subset Finset.subset_union_right ?_
        intro x _ hx
        have hxs : x * s ∉ f.coeff.support := fun hmem =>
          hx (Finset.mem_image.mpr ⟨x * s, hmem, by simp⟩)
        simp [Finsupp.notMem_support_iff.mp hxs]
      rw [h2a, Finset.sum_image (fun a _ b _ h => mul_right_cancel h)]
      refine Finset.sum_congr rfl fun y _ => by simp
    have h3 : ∑ x ∈ U, f.coeff x * f.coeff (x * s) =
        ∑ x ∈ f.coeff.support, f.coeff x * f.coeff (x * s) := by
      symm
      refine Finset.sum_subset Finset.subset_union_left ?_
      intro x _ hx
      simp [Finsupp.notMem_support_iff.mp hx]
    have hexp : ∑ x ∈ U, (f.coeff x - f.coeff (x * s)) ^ 2 =
        (∑ x ∈ U, (f.coeff x) ^ 2) - 2 * (∑ x ∈ U, f.coeff x * f.coeff (x * s)) +
          (∑ x ∈ U, (f.coeff (x * s)) ^ 2) := by
      have hterm : ∀ x ∈ U, (f.coeff x - f.coeff (x * s)) ^ 2 =
          (f.coeff x) ^ 2 - 2 * (f.coeff x * f.coeff (x * s)) + (f.coeff (x * s)) ^ 2 := by
        intro x _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
    rw [hexp, h1, h2, h3]
    ring
  rw [hinner]
  have hp_eq : returnProb S (2 * k) =
      ∑ s ∈ μ₂.coeff.support, μ₂.coeff s * ∑ x ∈ f.coeff.support, (f.coeff x) ^ 2 := by
    rw [← Finset.sum_mul]
    have hsum1 : ∑ s ∈ μ₂.coeff.support, μ₂.coeff s = 1 := by
      simpa [Finsupp.sum] using walkStep_sq_coeff_sum (S := S)
    rw [hsum1, one_mul, returnProb_two_mul]
  rw [hp_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_sub, hdiff_s s]
  ring

theorem returnProb_even_antitone (k : ℕ) :
    returnProb S (2 * (k + 1)) ≤ returnProb S (2 * k) := by
  have h := returnProb_sub_eq_dirichlet (S := S) k
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ s ∈ (walkStep S * walkStep S).coeff.support,
      (walkStep S * walkStep S).coeff s *
        ∑ x ∈ (walkStep S ^ k).coeff.support ∪
          (walkStep S ^ k).coeff.support.image (· * s⁻¹),
          ((walkStep S ^ k).coeff x - (walkStep S ^ k).coeff (x * s)) ^ 2 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ => ?_)
    exact mul_nonneg (walkStep_sq_coeff_nonneg s) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

theorem returnProb_even_mono {j k : ℕ} (hjk : j ≤ k) :
    returnProb S (2 * k) ≤ returnProb S (2 * j) := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (returnProb_even_antitone _) ih

/-- Lower bound on `p_k - p_{k+1}` by `(1 / 500)` times the generator Dirichlet energy over a
single common support `W`. -/
theorem returnProb_sub_ge_gen_energy (k : ℕ) :
    (1 / 500 : ℝ) *
      ∑ s ∈ genSet S,
        ∑ x ∈ (walkStep S ^ k).coeff.support ∪
          (genSet S).biUnion (fun r => (walkStep S ^ k).coeff.support.image (· * r⁻¹)),
          ((walkStep S ^ k).coeff x - (walkStep S ^ k).coeff (x * s)) ^ 2 ≤
      returnProb S (2 * k) - returnProb S (2 * (k + 1)) := by
  rw [returnProb_sub_eq_dirichlet]
  set f := walkStep S ^ k
  set μ₂ := walkStep S * walkStep S
  set W := f.coeff.support ∪ (genSet S).biUnion (fun r => f.coeff.support.image (· * r⁻¹))
  have hsub_gen : genSet S ⊆ μ₂.coeff.support := by
    intro s hs
    rw [Finsupp.mem_support_iff]
    have hge := walkStep_sq_coeff_ge_gen hs
    linarith
  have hU_eq_W : ∀ s ∈ genSet S,
      ∑ x ∈ W, (f.coeff x - f.coeff (x * s)) ^ 2 =
        ∑ x ∈ f.coeff.support ∪ f.coeff.support.image (· * s⁻¹),
          (f.coeff x - f.coeff (x * s)) ^ 2 := by
    intro s hs
    symm
    refine Finset.sum_subset ?_ ?_
    · exact Finset.union_subset_union_right
        (Finset.subset_biUnion_of_mem (fun r => f.coeff.support.image (· * r⁻¹)) hs)
    · intro x _ hx
      simp only [Finset.mem_union, not_or] at hx
      have h1 : f.coeff x = 0 := Finsupp.notMem_support_iff.mp hx.1
      have h2 : f.coeff (x * s) = 0 := by
        apply Finsupp.notMem_support_iff.mp
        intro hmem
        exact hx.2 (Finset.mem_image.mpr ⟨x * s, hmem, by simp⟩)
      simp [h1, h2]
  calc (1 / 500 : ℝ) * ∑ s ∈ genSet S, ∑ x ∈ W, (f.coeff x - f.coeff (x * s)) ^ 2
      = (1 / 2 : ℝ) * ∑ s ∈ genSet S,
          (1 / 250 : ℝ) * ∑ x ∈ f.coeff.support ∪ f.coeff.support.image (· * s⁻¹),
            (f.coeff x - f.coeff (x * s)) ^ 2 := by
        rw [← Finset.mul_sum]
        have : (1 / 2 : ℝ) * (1 / 250 : ℝ) = 1 / 500 := by norm_num
        rw [← mul_assoc, this]
        congr 1
        exact Finset.sum_congr rfl fun s hs => hU_eq_W s hs
    _ ≤ (1 / 2 : ℝ) * ∑ s ∈ genSet S,
          μ₂.coeff s * ∑ x ∈ f.coeff.support ∪ f.coeff.support.image (· * s⁻¹),
            (f.coeff x - f.coeff (x * s)) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_right (walkStep_sq_coeff_ge_gen hs)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ (1 / 2 : ℝ) * ∑ s ∈ μ₂.coeff.support,
          μ₂.coeff s * ∑ x ∈ f.coeff.support ∪ f.coeff.support.image (· * s⁻¹),
            (f.coeff x - f.coeff (x * s)) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub_gen fun s _ _ => ?_
        exact mul_nonneg (walkStep_sq_coeff_nonneg s) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- One-step decay inequality from truncation + discrete coarea + Cheeger. -/
theorem returnProb_step_decay {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 100 ≤ L₂)
    (h4 : 4 * L₁ + 4 ≤ L₂) (hinc : ∀ d, L₁ < d → d ≤ L₂ → d ∈ S) (k : ℕ)
    (hlog_ok : Real.log (4 / returnProb S (2 * k)) / Real.log 2 ≤ (L₂ : ℝ) ^ 2 / 100) :
    (1 / 2000000000 : ℝ) / ((L₁ : ℝ) ^ 2 + Real.log (4 / returnProb S (2 * k)) + 1) *
        returnProb S (2 * k) ≤
      returnProb S (2 * k) - returnProb S (2 * (k + 1)) := by
  set f := walkStep S ^ k
  set p := returnProb S (2 * k)
  have hp_pos : 0 < p := returnProb_pos (2 * k)
  have hp_le1 : p ≤ 1 := returnProb_le_one (2 * k)
  set M : ℝ := 4 / p
  have hM_ge4 : 4 ≤ M := by
    simp only [M]
    rw [le_div_iff₀ hp_pos]
    linarith
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  set D_val : ℝ := 18 * ((L₁ : ℝ) ^ 2 + Real.log M + 1)
  have hD_pos : 0 < D_val := by
    have : (1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL₁
    nlinarith
  -- Truncated function g(x) = max (f(x) - p / 4) 0.
  let g : LampGroup S → ℝ := fun x => max (f.coeff x - p / 4) 0
  have hg_nn : ∀ x, 0 ≤ g x := fun x => le_max_right _ _
  have hg_le_f : ∀ x, g x ≤ f.coeff x := fun x =>
    max_le (by linarith) (walkStep_pow_coeff_nonneg k x)
  have hg_zero_of_notMem : ∀ x, x ∉ f.coeff.support → g x = 0 := by
    intro x hx
    have hfx : f.coeff x = 0 := Finsupp.notMem_support_iff.mp hx
    simp only [g, hfx]
    exact max_eq_right (by linarith)
  let Gsupp : Finset (LampGroup S) := f.coeff.support.filter (fun x => 0 < g x)
  have hGsupp_card : (Gsupp.card : ℝ) ≤ M := by
    have h1 : (Gsupp.card : ℝ) * (p / 4) ≤ ∑ x ∈ Gsupp, f.coeff x := by
      calc (Gsupp.card : ℝ) * (p / 4)
          = ∑ _x ∈ Gsupp, (p / 4) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ Gsupp, f.coeff x := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hgx : 0 < g x := (Finset.mem_filter.mp hx).2
            have hsub : 0 < f.coeff x - p / 4 := by
              by_contra hle
              push Not at hle
              have : g x = 0 := max_eq_right hle
              linarith
            linarith
    have h2 : ∑ x ∈ Gsupp, f.coeff x ≤ 1 := by
      calc ∑ x ∈ Gsupp, f.coeff x
          ≤ ∑ x ∈ f.coeff.support, f.coeff x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun x _ _ => walkStep_pow_coeff_nonneg k x)
        _ = 1 := by simpa [Finsupp.sum] using walkStep_pow_coeff_sum (S := S) k
    simp only [M]
    rw [le_div_iff₀ hp_pos]
    linarith
  have hg_l2_ge : p / 2 ≤ ∑ x ∈ f.coeff.support, (g x) ^ 2 := by
    have hdiff : ∑ x ∈ f.coeff.support, ((f.coeff x) ^ 2 - (g x) ^ 2) ≤ p / 2 := by
      calc ∑ x ∈ f.coeff.support, ((f.coeff x) ^ 2 - (g x) ^ 2)
          ≤ ∑ x ∈ f.coeff.support, (p / 2) * f.coeff x := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hfg : f.coeff x - g x ≤ p / 4 := by
              have : f.coeff x - p / 4 ≤ g x := le_max_left _ _
              linarith
            have hsum_le : f.coeff x + g x ≤ 2 * f.coeff x := by linarith [hg_le_f x]
            have hnn1 : 0 ≤ f.coeff x - g x := by linarith [hg_le_f x]
            have hnn2 : 0 ≤ f.coeff x + g x := by linarith [hg_nn x, hg_le_f x]
            nlinarith
        _ = (p / 2) * ∑ x ∈ f.coeff.support, f.coeff x := (Finset.mul_sum ..).symm
        _ = p / 2 := by
            have hsum1 : ∑ x ∈ f.coeff.support, f.coeff x = 1 := by
              simpa [Finsupp.sum] using walkStep_pow_coeff_sum (S := S) k
            rw [hsum1, mul_one]
    have hfl2 : ∑ x ∈ f.coeff.support, (f.coeff x) ^ 2 = p := (returnProb_two_mul k).symm
    rw [Finset.sum_sub_distrib, hfl2] at hdiff
    linarith
  -- Common ambient support W.
  set W : Finset (LampGroup S) :=
    f.coeff.support ∪ (genSet S).biUnion (fun r => f.coeff.support.image (· * r⁻¹))
  have hGsupp_sub_W : Gsupp ⊆ W :=
    Finset.Subset.trans (Finset.filter_subset _ _) Finset.subset_union_left
  -- Distinct squared values V = image(g^2) ∪ {0}, sorted as v : Fin V.card ↪o ℝ.
  let V : Finset ℝ := insert 0 (Gsupp.image (fun x => (g x) ^ 2))
  have h0_mem_V : (0 : ℝ) ∈ V := Finset.mem_insert_self _ _
  have hV_pos : 0 < V.card := Finset.card_pos.mpr ⟨0, h0_mem_V⟩
  let N : ℕ := V.card - 1
  have hVN : V.card = N + 1 := (Nat.sub_add_cancel hV_pos).symm
  let v : Fin (N + 1) ↪o ℝ := V.orderEmbOfFin hVN
  have hv_mem : ∀ i : Fin (N + 1), v i ∈ V := fun i => Finset.orderEmbOfFin_mem V hVN i
  have hv_nonneg : ∀ y ∈ V, 0 ≤ y := by
    intro y hy
    simp only [V, Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨x, _, rfl⟩
    · exact le_rfl
    · exact sq_nonneg _
  have hv0 : v 0 = 0 := by
    have h0_ge : 0 ≤ v 0 := hv_nonneg _ (hv_mem 0)
    have h0_ex : ∃ i : Fin (N + 1), v i = 0 := by
      have hrange : Set.range v = (V : Set ℝ) := Finset.range_orderEmbOfFin V hVN
      have : (0 : ℝ) ∈ Set.range v := hrange.symm ▸ h0_mem_V
      exact this
    rcases h0_ex with ⟨i, hi⟩
    have hle : v 0 ≤ v i := v.monotone (Fin.zero_le i)
    linarith
  have hgx_sq_mem_V : ∀ x, (g x) ^ 2 ∈ V := by
    intro x
    by_cases hx : x ∈ Gsupp
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    · have hgx0 : g x = 0 := by
        by_cases hfs : x ∈ f.coeff.support
        · simp only [Gsupp, Finset.mem_filter] at hx
          have hle : g x ≤ 0 := not_lt.mp (fun hlt => hx ⟨hfs, hlt⟩)
          exact le_antisymm hle (hg_nn x)
        · exact hg_zero_of_notMem x hfs
      simp [hgx0, h0_mem_V]
  have hgx_idx : ∀ x, ∃ idx : Fin (N + 1), (g x) ^ 2 = v idx := by
    intro x
    have hrange : Set.range v = (V : Set ℝ) := Finset.range_orderEmbOfFin V hVN
    have : (g x) ^ 2 ∈ Set.range v := hrange.symm ▸ hgx_sq_mem_V x
    rcases this with ⟨idx, hidx⟩
    exact ⟨idx, hidx.symm⟩
  -- Superlevel sets A_r = {x ∈ Gsupp | v r.succ ≤ (g x)^2}.
  let A_lvl : Fin N → Finset (LampGroup S) :=
    fun r => Gsupp.filter (fun x => v r.succ ≤ (g x) ^ 2)
  have hA_ne : ∀ r : Fin N, (A_lvl r).Nonempty := by
    intro r
    have hpos : 0 < v r.succ := by
      rw [← hv0]
      exact v.strictMono (Fin.succ_pos r)
    have hmem := hv_mem r.succ
    simp only [V, Finset.mem_insert, Finset.mem_image] at hmem
    rcases hmem with h0 | ⟨x, hx, hgx⟩
    · linarith
    · exact ⟨x, Finset.mem_filter.mpr ⟨hx, le_of_eq hgx.symm⟩⟩
  have hA_card_le_M : ∀ r : Fin N, ((A_lvl r).card : ℝ) ≤ M := fun r =>
    le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hGsupp_card
  have hmem_A_iff : ∀ (r : Fin N) (x : LampGroup S), x ∈ A_lvl r ↔ v r.succ ≤ (g x) ^ 2 := by
    intro r x
    have hpos : 0 < v r.succ := by
      rw [← hv0]
      exact v.strictMono (Fin.succ_pos r)
    simp only [A_lvl, Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · intro hle
      have hgx_pos : 0 < g x := by
        have hsq : 0 < (g x) ^ 2 := lt_of_lt_of_le hpos hle
        nlinarith [hg_nn x]
      have hfs : x ∈ f.coeff.support := by
        by_contra hnot
        have := hg_zero_of_notMem x hnot
        linarith
      exact ⟨Finset.mem_filter.mpr ⟨hfs, hgx_pos⟩, hle⟩
  -- Telescoping helper on Fin N.
  have htelescope : ∀ idx : Fin (N + 1),
      ∑ r : Fin N, (if r.succ ≤ idx then v r.succ - v r.castSucc else 0) = v idx - v 0 := by
    intro idx
    have hgen : ∀ (m : ℕ) (hm : m ≤ N),
        ∑ r : Fin N, (if r.1 < m then v r.succ - v r.castSucc else 0) =
          v ⟨m, Nat.lt_succ_of_le hm⟩ - v 0 := by
      intro m
      induction m with
      | zero =>
          intro _
          simp
      | succ m ih =>
          intro hm
          have hmlt : m < N := Nat.lt_of_succ_le hm
          let r0 : Fin N := ⟨m, hmlt⟩
          have hstep : ∀ r : Fin N,
              (if r.1 < m + 1 then v r.succ - v r.castSucc else 0) =
                (if r.1 < m then v r.succ - v r.castSucc else 0) +
                (if r = r0 then v r0.succ - v r0.castSucc else 0) := by
            intro r
            by_cases h1 : r.1 < m
            · have h2 : r.1 < m + 1 := Nat.lt_succ_of_lt h1
              have h3 : r ≠ r0 := fun heq => by subst heq; exact Nat.lt_irrefl m h1
              simp [h1, h2, h3]
            · by_cases h2 : r = r0
              · subst h2
                simp [r0]
              · have h3 : ¬ r.1 < m + 1 := by
                  intro hlt
                  apply h2
                  exact Fin.ext (show r.1 = m by omega)
                simp [h1, h2, h3]
          simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          rw [ih (Nat.le_of_succ_le hm)]
          have hr0_cast : r0.castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ := rfl
          have hr0_succ : r0.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
          rw [hr0_cast, hr0_succ]
          ring
    have hidx_le : idx.1 ≤ N := Nat.le_of_lt_succ idx.2
    have hcond : ∀ r : Fin N, (r.succ ≤ idx) ↔ (r.1 < idx.1) := by
      intro r
      simp [Fin.le_iff_val_le_val, Fin.val_succ]
    simp_rw [hcond]
    simpa using hgen idx.1 hidx_le
  -- Coarea identity 1: ∑_x (g x)^2 = ∑_r (v r.succ - v r.castSucc) * |A_r|.
  have hcoarea_mass :
      ∑ x ∈ f.coeff.support, (g x) ^ 2 =
        ∑ r : Fin N, (v r.succ - v r.castSucc) * ((A_lvl r).card : ℝ) := by
    have hpoint : ∀ x ∈ f.coeff.support,
        (g x) ^ 2 = ∑ r : Fin N, if x ∈ A_lvl r then v r.succ - v r.castSucc else 0 := by
      intro x _
      rcases hgx_idx x with ⟨idx, hidx⟩
      rw [hidx]
      have hcond : ∀ r : Fin N, (x ∈ A_lvl r) ↔ r.succ ≤ idx := by
        intro r
        rw [hmem_A_iff, hidx]
        exact v.le_iff_le
      simp_rw [hcond]
      rw [htelescope idx, hv0, sub_zero]
    rw [Finset.sum_congr rfl hpoint, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_filter]
    have hfilt : f.coeff.support.filter (fun x => x ∈ A_lvl r) = A_lvl r := by
      ext x
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hx
      exact (Finset.mem_filter.mp (Finset.filter_subset _ _ hx)).1
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Coarea lower bound 2: for each s ∈ genSet S,
  -- ∑ x ∈ W, |(g x)^2 - (g (x * s))^2| ≥ ∑ r, (v r.succ - v r.castSucc) * |∂(A_r, s)|.
  have hcoarea_grad : ∀ s ∈ genSet S,
      ∑ r : Fin N, (v r.succ - v r.castSucc) *
          (((A_lvl r).filter (fun x => x * s ∉ A_lvl r)).card : ℝ) ≤
        ∑ x ∈ W, |(g x) ^ 2 - (g (x * s)) ^ 2| := by
    intro s _
    have hpoint : ∀ x ∈ W,
        ∑ r : Fin N, (if x ∈ A_lvl r ∧ x * s ∉ A_lvl r then v r.succ - v r.castSucc else 0) ≤
          |(g x) ^ 2 - (g (x * s)) ^ 2| := by
      intro x _
      rcases hgx_idx x with ⟨idx₁, hidx₁⟩
      rcases hgx_idx (x * s) with ⟨idx₂, hidx₂⟩
      rw [hidx₁, hidx₂]
      by_cases hle : idx₂ ≤ idx₁
      · have hcond : ∀ r : Fin N,
            (if x ∈ A_lvl r ∧ x * s ∉ A_lvl r then v r.succ - v r.castSucc else 0) =
              (if r.succ ≤ idx₁ then v r.succ - v r.castSucc else 0) -
              (if r.succ ≤ idx₂ then v r.succ - v r.castSucc else 0) := by
          intro r
          have h1 : x ∈ A_lvl r ↔ r.succ ≤ idx₁ := by
            rw [hmem_A_iff, hidx₁]; exact v.le_iff_le
          have h2 : x * s ∈ A_lvl r ↔ r.succ ≤ idx₂ := by
            rw [hmem_A_iff, hidx₂]; exact v.le_iff_le
          simp only [h1, h2]
          by_cases hr₂ : r.succ ≤ idx₂
          · have hr₁ : r.succ ≤ idx₁ := le_trans hr₂ hle
            simp [hr₁, hr₂]
          · by_cases hr₁ : r.succ ≤ idx₁
            · simp [hr₁, hr₂]
            · simp [hr₁, hr₂]
        simp_rw [hcond, Finset.sum_sub_distrib, htelescope]
        have hv_le : v idx₂ ≤ v idx₁ := v.monotone hle
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hlt : idx₁ < idx₂ := not_le.mp hle
        have hzero : ∀ r : Fin N, ¬ (x ∈ A_lvl r ∧ x * s ∉ A_lvl r) := by
          intro r ⟨h1, h2⟩
          rw [hmem_A_iff, hidx₁, v.le_iff_le] at h1
          rw [hmem_A_iff, hidx₂, v.le_iff_le] at h2
          exact h2 (le_trans h1 (le_of_lt hlt))
        simp [hzero, abs_nonneg]
    calc ∑ r : Fin N, (v r.succ - v r.castSucc) *
            (((A_lvl r).filter (fun x => x * s ∉ A_lvl r)).card : ℝ)
        = ∑ r : Fin N, ∑ x ∈ W,
            if x ∈ A_lvl r ∧ x * s ∉ A_lvl r then v r.succ - v r.castSucc else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hfilt : W.filter (fun x => x ∈ A_lvl r ∧ x * s ∉ A_lvl r) =
              (A_lvl r).filter (fun x => x * s ∉ A_lvl r) := by
            ext x
            simp only [Finset.mem_filter]
            constructor
            · intro h; exact ⟨h.2.1, h.2.2⟩
            · intro h
              have hxW : x ∈ W := hGsupp_sub_W (Finset.filter_subset _ _ h.1)
              exact ⟨hxW, h.1, h.2⟩
          rw [hfilt]
      _ = ∑ x ∈ W, ∑ r : Fin N,
            if x ∈ A_lvl r ∧ x * s ∉ A_lvl r then v r.succ - v r.castSucc else 0 :=
          Finset.sum_comm
      _ ≤ ∑ x ∈ W, |(g x) ^ 2 - (g (x * s)) ^ 2| := Finset.sum_le_sum hpoint
  -- Apply lampGroup_edge_isoperimetric to every level set A_lvl r.
  have hl1_grad_ge :
      p / (96 * Real.sqrt D_val) ≤
        ∑ s ∈ genSet S, ∑ x ∈ W, |(g x) ^ 2 - (g (x * s)) ^ 2| := by
    have hstep1 :
        ∑ r : Fin N, (v r.succ - v r.castSucc) *
            (((A_lvl r).card : ℝ) / (48 * Real.sqrt D_val)) ≤
          ∑ r : Fin N, (v r.succ - v r.castSucc) *
            ∑ s ∈ genSet S, (((A_lvl r).filter (fun x => x * s ∉ A_lvl r)).card : ℝ) := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hdv : 0 ≤ v r.succ - v r.castSucc :=
        sub_nonneg.mpr (v.monotone (Fin.castSucc_le_succ r))
      exact mul_le_mul_of_nonneg_left
        (lampGroup_edge_isoperimetric hL₁ hL₂ h4 hinc (hA_ne r) (hA_card_le_M r) hlog_ok) hdv
    have hstep2 :
        ∑ r : Fin N, (v r.succ - v r.castSucc) *
            ∑ s ∈ genSet S, (((A_lvl r).filter (fun x => x * s ∉ A_lvl r)).card : ℝ) ≤
          ∑ s ∈ genSet S, ∑ x ∈ W, |(g x) ^ 2 - (g (x * s)) ^ 2| := by
      have hswap :
          ∑ r : Fin N, (v r.succ - v r.castSucc) *
              ∑ s ∈ genSet S, (((A_lvl r).filter (fun x => x * s ∉ A_lvl r)).card : ℝ) =
            ∑ s ∈ genSet S, ∑ r : Fin N, (v r.succ - v r.castSucc) *
              (((A_lvl r).filter (fun x => x * s ∉ A_lvl r)).card : ℝ) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [hswap]
      exact Finset.sum_le_sum fun s hs => hcoarea_grad s hs
    have hstep0 :
        p / (96 * Real.sqrt D_val) ≤
          ∑ r : Fin N, (v r.succ - v r.castSucc) *
            (((A_lvl r).card : ℝ) / (48 * Real.sqrt D_val)) := by
      have hfactor :
          ∑ r : Fin N, (v r.succ - v r.castSucc) *
              (((A_lvl r).card : ℝ) / (48 * Real.sqrt D_val)) =
            (∑ r : Fin N, (v r.succ - v r.castSucc) * ((A_lvl r).card : ℝ)) /
              (48 * Real.sqrt D_val) := by
        simp_rw [← mul_div_assoc, ← Finset.sum_div]
      rw [hfactor, ← hcoarea_mass]
      have hpos : 0 < 48 * Real.sqrt D_val := by positivity
      calc p / (96 * Real.sqrt D_val)
          = (p / 2) / (48 * Real.sqrt D_val) := by ring
        _ ≤ (∑ x ∈ f.coeff.support, (g x) ^ 2) / (48 * Real.sqrt D_val) :=
            div_le_div_of_nonneg_right hg_l2_ge (le_of_lt hpos)
    exact le_trans hstep0 (le_trans hstep1 hstep2)
  -- Cauchy-Schwarz on |(g x)^2 - (g (x * s))^2| = |g x - g (x * s)| * (g x + g (x * s)).
  have hcs :
      (∑ s ∈ genSet S, ∑ x ∈ W, |(g x) ^ 2 - (g (x * s)) ^ 2|) ^ 2 ≤
        (∑ s ∈ genSet S, ∑ x ∈ W, (g x - g (x * s)) ^ 2) *
          (∑ s ∈ genSet S, ∑ x ∈ W, (g x + g (x * s)) ^ 2) := by
    have hprod := Finset.sum_mul_sq_le_sq_mul_sq (genSet S ×ˢ W)
      (fun p => |g p.2 - g (p.2 * p.1)|) (fun p => g p.2 + g (p.2 * p.1))
    simp only [Finset.sum_product] at hprod
    have hlhs :
        ∑ s ∈ genSet S, ∑ x ∈ W, |(g x) ^ 2 - (g (x * s)) ^ 2| =
          ∑ s ∈ genSet S, ∑ x ∈ W, |g x - g (x * s)| * (g x + g (x * s)) := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => ?_
      have hfac : (g x) ^ 2 - (g (x * s)) ^ 2 = (g x - g (x * s)) * (g x + g (x * s)) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (hg_nn x) (hg_nn (x * s)))]
    have hrhs1 :
        ∑ s ∈ genSet S, ∑ x ∈ W, |g x - g (x * s)| ^ 2 =
          ∑ s ∈ genSet S, ∑ x ∈ W, (g x - g (x * s)) ^ 2 := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => sq_abs _
    rw [hlhs, ← hrhs1]
    exact hprod
  -- Bound the second Cauchy-Schwarz factor by 16 * p.
  have hsec_le : ∑ s ∈ genSet S, ∑ x ∈ W, (g x + g (x * s)) ^ 2 ≤ 16 * p := by
    have hper_s : ∀ s ∈ genSet S, ∑ x ∈ W, (g x + g (x * s)) ^ 2 ≤ 4 * p := by
      intro s hs
      have h1 : ∑ x ∈ W, (g x + g (x * s)) ^ 2 ≤
          2 * ∑ x ∈ W, (g x) ^ 2 + 2 * ∑ x ∈ W, (g (x * s)) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (g x - g (x * s))]
      have hp_l2 : ∑ x ∈ f.coeff.support, (f.coeff x) ^ 2 = p := (returnProb_two_mul k).symm
      have h2 : ∑ x ∈ W, (g x) ^ 2 ≤ p := by
        have hsub : ∑ x ∈ W, (g x) ^ 2 = ∑ x ∈ f.coeff.support, (g x) ^ 2 := by
          symm
          refine Finset.sum_subset Finset.subset_union_left fun x _ hx => ?_
          simp [hg_zero_of_notMem x hx]
        rw [hsub, ← hp_l2]
        refine Finset.sum_le_sum fun x _ =>
          pow_le_pow_left₀ (hg_nn x) (hg_le_f x) 2
      have h3 : ∑ x ∈ W, (g (x * s)) ^ 2 ≤ p := by
        have hsub : ∑ x ∈ W, (g (x * s)) ^ 2 =
            ∑ x ∈ f.coeff.support.image (· * s⁻¹), (g (x * s)) ^ 2 := by
          symm
          refine Finset.sum_subset
            (Finset.Subset.trans
              (Finset.subset_biUnion_of_mem (fun r => f.coeff.support.image (· * r⁻¹)) hs)
              Finset.subset_union_right) ?_
          intro x _ hx
          have hxs : x * s ∉ f.coeff.support := fun hmem =>
            hx (Finset.mem_image.mpr ⟨x * s, hmem, by simp⟩)
          simp [hg_zero_of_notMem (x * s) hxs]
        rw [hsub, Finset.sum_image (fun a _ b _ h => mul_right_cancel h), ← hp_l2]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [inv_mul_cancel_right]
        exact pow_le_pow_left₀ (hg_nn y) (hg_le_f y) 2
      linarith
    have hcard_gen : (genSet S).card ≤ 4 := by
      unfold genSet
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right
          (le_trans (Finset.card_insert_le _ _)
            (Nat.add_le_add_right
              (le_trans (Finset.card_insert_le _ _) (by simp)) 1)) 1)
    calc ∑ s ∈ genSet S, ∑ x ∈ W, (g x + g (x * s)) ^ 2
        ≤ ∑ _s ∈ genSet S, (4 * p) := Finset.sum_le_sum hper_s
      _ = ((genSet S).card : ℝ) * (4 * p) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (4 * p) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_gen) (by linarith)
      _ = 16 * p := by ring
  -- Contraction of Dirichlet energy from f to g.
  have hcontract :
      ∑ s ∈ genSet S, ∑ x ∈ W, (g x - g (x * s)) ^ 2 ≤
        ∑ s ∈ genSet S, ∑ x ∈ W, (f.coeff x - f.coeff (x * s)) ^ 2 := by
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun x _ => ?_
    have habs : |g x - g (x * s)| ≤ |f.coeff x - f.coeff (x * s)| := by
      simp only [g]
      have h1 : max (f.coeff x - p / 4) 0 - max (f.coeff (x * s) - p / 4) 0 ≤
          |f.coeff x - f.coeff (x * s)| := by
        have hle := le_abs_self (f.coeff x - f.coeff (x * s))
        rcases max_cases (f.coeff x - p / 4) 0 with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rcases max_cases (f.coeff (x * s) - p / 4) 0 with ⟨h', _⟩ | ⟨h', _⟩ <;>
          linarith [abs_nonneg (f.coeff x - f.coeff (x * s))]
      have h2 : max (f.coeff (x * s) - p / 4) 0 - max (f.coeff x - p / 4) 0 ≤
          |f.coeff x - f.coeff (x * s)| := by
        have hle := neg_le_abs (f.coeff x - f.coeff (x * s))
        rcases max_cases (f.coeff x - p / 4) 0 with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rcases max_cases (f.coeff (x * s) - p / 4) 0 with ⟨h', _⟩ | ⟨h', _⟩ <;>
          linarith [abs_nonneg (f.coeff x - f.coeff (x * s))]
      exact abs_le.mpr ⟨by linarith, h1⟩
    simpa [sq_abs] using sq_le_sq.mpr habs
  -- Combine everything!
  have hEg_nn : 0 ≤ ∑ s ∈ genSet S, ∑ x ∈ W, (g x - g (x * s)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq_l1 :
      (p / (96 * Real.sqrt D_val)) ^ 2 ≤
        (∑ s ∈ genSet S, ∑ x ∈ W, (g x - g (x * s)) ^ 2) * (16 * p) := by
    calc (p / (96 * Real.sqrt D_val)) ^ 2
        ≤ (∑ s ∈ genSet S, ∑ x ∈ W, |(g x) ^ 2 - (g (x * s)) ^ 2|) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hl1_grad_ge 2
      _ ≤ (∑ s ∈ genSet S, ∑ x ∈ W, (g x - g (x * s)) ^ 2) *
            (∑ s ∈ genSet S, ∑ x ∈ W, (g x + g (x * s)) ^ 2) := hcs
      _ ≤ (∑ s ∈ genSet S, ∑ x ∈ W, (g x - g (x * s)) ^ 2) * (16 * p) :=
          mul_le_mul_of_nonneg_left hsec_le hEg_nn
  have hEg_ge : p / (16 * 96 ^ 2 * D_val) ≤
      ∑ s ∈ genSet S, ∑ x ∈ W, (g x - g (x * s)) ^ 2 := by
    have hD_sq : (96 * Real.sqrt D_val) ^ 2 = 96 ^ 2 * D_val := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hD_pos)]
    have h16p_pos : 0 < 16 * p := by linarith
    rw [div_pow, hD_sq] at hsq_l1
    rw [div_le_iff₀ (by positivity)]
    have hmul : p ^ 2 / (96 ^ 2 * D_val) * (96 ^ 2 * D_val) = p ^ 2 :=
      div_mul_cancel₀ _ (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right hsq_l1 (le_of_lt (show 0 < 96 ^ 2 * D_val by positivity))
    rw [hmul] at hmul2
    nlinarith
  have hgen_e := returnProb_sub_ge_gen_energy (S := S) k
  have hfinal_num :
      (1 / 2000000000 : ℝ) / ((L₁ : ℝ) ^ 2 + Real.log M + 1) * p ≤
        (1 / 500 : ℝ) * (p / (16 * 96 ^ 2 * D_val)) := by
    simp only [D_val]
    have hpos1 : 0 < (L₁ : ℝ) ^ 2 + Real.log M + 1 := by
      have : (1 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL₁
      nlinarith
    have hconst : (1 / 2000000000 : ℝ) ≤ (1 / 500 : ℝ) / (16 * 96 ^ 2 * 18) := by norm_num
    have hrewrite :
        (1 / 500 : ℝ) * (p / (16 * 96 ^ 2 * (18 * ((L₁ : ℝ) ^ 2 + Real.log M + 1)))) =
          ((1 / 500 : ℝ) / (16 * 96 ^ 2 * 18)) / ((L₁ : ℝ) ^ 2 + Real.log M + 1) * p := by
      field_simp
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hconst (le_of_lt hpos1)) (le_of_lt hp_pos)
  exact le_trans hfinal_num (le_trans (mul_le_mul_of_nonneg_left (le_trans hEg_ge hcontract)
    (by norm_num)) hgen_e)

/-- Stretched-exponential return probability upper bound when `(L₁, L₂] ⊆ S`. -/
theorem returnProb_upper {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 100 ≤ L₂) (h4 : 4 * L₁ + 4 ≤ L₂)
    (hinc : ∀ d, L₁ < d → d ≤ L₂ → d ∈ S) (n : ℕ) :
    returnProb S (2 * n) ≤
      4 * Real.exp ((L₁ : ℝ) ^ 2 + 1 - Real.sqrt ((n : ℝ) / 1000000000)) +
      4 * Real.exp (-Real.log 2 * (L₂ : ℝ) ^ 2 / 100) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hex : ∃ k ≤ n, (L₂ : ℝ) ^ 2 / 100 < Real.log (4 / returnProb S (2 * k)) / Real.log 2
  · rcases hex with ⟨k, hkn, hk_gt⟩
    have hmono : returnProb S (2 * n) ≤ returnProb S (2 * k) := returnProb_even_mono hkn
    have hpn_pos : 0 < returnProb S (2 * n) := returnProb_pos (2 * n)
    have hpk_pos : 0 < returnProb S (2 * k) := returnProb_pos (2 * k)
    have hdiv_le : 4 / returnProb S (2 * k) ≤ 4 / returnProb S (2 * n) :=
      div_le_div_of_nonneg_left (by norm_num) hpn_pos hmono
    have hlog_ge : Real.log 2 * (L₂ : ℝ) ^ 2 / 100 ≤ Real.log (4 / returnProb S (2 * n)) := by
      have h1 : Real.log 2 * (L₂ : ℝ) ^ 2 / 100 < Real.log (4 / returnProb S (2 * k)) := by
        rw [lt_div_iff₀ hlog2_pos] at hk_gt
        linarith
      exact le_trans (le_of_lt h1) (Real.log_le_log (div_pos (by norm_num) hpk_pos) hdiv_le)
    have hexp_le : Real.exp (Real.log 2 * (L₂ : ℝ) ^ 2 / 100) ≤ 4 / returnProb S (2 * n) := by
      calc Real.exp (Real.log 2 * (L₂ : ℝ) ^ 2 / 100)
          ≤ Real.exp (Real.log (4 / returnProb S (2 * n))) := Real.exp_le_exp.mpr hlog_ge
        _ = 4 / returnProb S (2 * n) := Real.exp_log (div_pos (by norm_num) hpn_pos)
    have hpn_le : returnProb S (2 * n) ≤ 4 * Real.exp (-Real.log 2 * (L₂ : ℝ) ^ 2 / 100) := by
      have hneg : -Real.log 2 * (L₂ : ℝ) ^ 2 / 100 = -(Real.log 2 * (L₂ : ℝ) ^ 2 / 100) := by ring
      rw [hneg, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      rw [le_div_iff₀ hpn_pos] at hexp_le
      linarith
    linarith [Real.exp_pos ((L₁ : ℝ) ^ 2 + 1 - Real.sqrt ((n : ℝ) / 1000000000))]
  · push Not at hex
    let w : ℕ → ℝ := fun k => (L₁ : ℝ) ^ 2 + Real.log (4 / returnProb S (2 * k)) + 1
    have hw_ge1 : ∀ k, 1 ≤ w k := by
      intro k
      have hpk_pos : 0 < returnProb S (2 * k) := returnProb_pos (2 * k)
      have hpk_le1 : returnProb S (2 * k) ≤ 1 := returnProb_le_one (2 * k)
      have h4_ge : 1 ≤ 4 / returnProb S (2 * k) := by
        rw [one_le_div hpk_pos]; linarith
      have hlog_nn : 0 ≤ Real.log (4 / returnProb S (2 * k)) := Real.log_nonneg h4_ge
      simp only [w]
      nlinarith
    have hw_sq_step : ∀ k < n, (w k) ^ 2 + (1 / 1000000000 : ℝ) ≤ (w (k + 1)) ^ 2 := by
      intro k hkn
      have hok := hex k (le_of_lt hkn)
      have hdec := returnProb_step_decay hL₁ hL₂ h4 hinc k hok
      set c₁ : ℝ := 1 / 2000000000
      have hwk_pos : 0 < w k := lt_of_lt_of_le (by norm_num) (hw_ge1 k)
      have hpk_pos : 0 < returnProb S (2 * k) := returnProb_pos (2 * k)
      have hpk1_pos : 0 < returnProb S (2 * (k + 1)) := returnProb_pos (2 * (k + 1))
      have hratio : returnProb S (2 * (k + 1)) ≤ (1 - c₁ / w k) * returnProb S (2 * k) := by
        have : c₁ / w k * returnProb S (2 * k) ≤
            returnProb S (2 * k) - returnProb S (2 * (k + 1)) := by
          simpa [c₁, w] using hdec
        linarith
      have hratio_exp : returnProb S (2 * (k + 1)) ≤
          Real.exp (-(c₁ / w k)) * returnProb S (2 * k) := by
        have hexp : 1 - c₁ / w k ≤ Real.exp (-(c₁ / w k)) := by
          linarith [Real.add_one_le_exp (-(c₁ / w k))]
        exact le_trans hratio (mul_le_mul_of_nonneg_right hexp (le_of_lt hpk_pos))
      have hdiv_ge : (4 / returnProb S (2 * k)) * Real.exp (c₁ / w k) ≤
          4 / returnProb S (2 * (k + 1)) := by
        rw [le_div_iff₀ hpk1_pos]
        have h1 : (4 / returnProb S (2 * k)) * Real.exp (c₁ / w k) *
            returnProb S (2 * (k + 1)) ≤
            (4 / returnProb S (2 * k)) * Real.exp (c₁ / w k) *
              (Real.exp (-(c₁ / w k)) * returnProb S (2 * k)) :=
          mul_le_mul_of_nonneg_left hratio_exp (by positivity)
        have h2 : (4 / returnProb S (2 * k)) * Real.exp (c₁ / w k) *
            (Real.exp (-(c₁ / w k)) * returnProb S (2 * k)) = 4 := by
          have hcan : Real.exp (c₁ / w k) * Real.exp (-(c₁ / w k)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          calc (4 / returnProb S (2 * k)) * Real.exp (c₁ / w k) *
                (Real.exp (-(c₁ / w k)) * returnProb S (2 * k))
              = (4 / returnProb S (2 * k) * returnProb S (2 * k)) *
                  (Real.exp (c₁ / w k) * Real.exp (-(c₁ / w k))) := by ring
            _ = 4 * 1 := by rw [div_mul_cancel₀ _ (ne_of_gt hpk_pos), hcan]
            _ = 4 := mul_one 4
        linarith
      have hlog_step : Real.log (4 / returnProb S (2 * k)) + c₁ / w k ≤
          Real.log (4 / returnProb S (2 * (k + 1))) := by
        have hlog_mul : Real.log ((4 / returnProb S (2 * k)) * Real.exp (c₁ / w k)) =
            Real.log (4 / returnProb S (2 * k)) + c₁ / w k := by
          rw [Real.log_mul (ne_of_gt (div_pos (by norm_num) hpk_pos)) (ne_of_gt (Real.exp_pos _)),
            Real.log_exp]
        rw [← hlog_mul]
        exact Real.log_le_log (by positivity) hdiv_ge
      have hw_step : w k + c₁ / w k ≤ w (k + 1) := by
        simp only [w]
        linarith
      have hsq_le : (w k + c₁ / w k) ^ 2 ≤ (w (k + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hw_step 2
      have hwk_mul : w k * (c₁ / w k) = c₁ := mul_div_cancel₀ _ (ne_of_gt hwk_pos)
      have hexp_sq : (w k + c₁ / w k) ^ 2 = (w k) ^ 2 + 2 * c₁ + (c₁ / w k) ^ 2 := by
        have : (w k + c₁ / w k) ^ 2 = (w k) ^ 2 + 2 * (w k * (c₁ / w k)) + (c₁ / w k) ^ 2 := by ring
        rw [this, hwk_mul]
      have h2c1 : 2 * c₁ = 1 / 1000000000 := by simp [c₁]; norm_num
      nlinarith [sq_nonneg (c₁ / w k)]
    have hw_sq_n : ∀ m ≤ n, (m : ℝ) / 1000000000 ≤ (w m) ^ 2 := by
      intro m
      induction m with
      | zero =>
          intro _
          simp only [Nat.cast_zero, zero_div]
          exact sq_nonneg _
      | succ m ih =>
          intro hmn
          have h1 := ih (Nat.le_of_succ_le hmn)
          have h2 := hw_sq_step m (Nat.lt_of_succ_le hmn)
          push_cast
          linarith
    have hwn_ge : Real.sqrt ((n : ℝ) / 1000000000) ≤ w n := by
      have hnn : 0 ≤ w n := le_trans (by norm_num) (hw_ge1 n)
      calc Real.sqrt ((n : ℝ) / 1000000000)
          ≤ Real.sqrt ((w n) ^ 2) := Real.sqrt_le_sqrt (hw_sq_n n le_rfl)
        _ = w n := Real.sqrt_sq hnn
    have hpn_pos : 0 < returnProb S (2 * n) := returnProb_pos (2 * n)
    have hlog_ge : Real.sqrt ((n : ℝ) / 1000000000) - ((L₁ : ℝ) ^ 2 + 1) ≤
        Real.log (4 / returnProb S (2 * n)) := by
      simp only [w] at hwn_ge
      linarith
    have hexp_le : Real.exp (Real.sqrt ((n : ℝ) / 1000000000) - ((L₁ : ℝ) ^ 2 + 1)) ≤
        4 / returnProb S (2 * n) := by
      calc Real.exp (Real.sqrt ((n : ℝ) / 1000000000) - ((L₁ : ℝ) ^ 2 + 1))
          ≤ Real.exp (Real.log (4 / returnProb S (2 * n))) := Real.exp_le_exp.mpr hlog_ge
        _ = 4 / returnProb S (2 * n) := Real.exp_log (div_pos (by norm_num) hpn_pos)
    have hpn_le : returnProb S (2 * n) ≤
        4 * Real.exp ((L₁ : ℝ) ^ 2 + 1 - Real.sqrt ((n : ℝ) / 1000000000)) := by
      have hneg : (L₁ : ℝ) ^ 2 + 1 - Real.sqrt ((n : ℝ) / 1000000000) =
          -(Real.sqrt ((n : ℝ) / 1000000000) - ((L₁ : ℝ) ^ 2 + 1)) := by ring
      rw [hneg, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      rw [le_div_iff₀ hpn_pos] at hexp_le
      linarith
    linarith [Real.exp_pos (-Real.log 2 * (L₂ : ℝ) ^ 2 / 100)]

end LampGroup

end MO303786

-- ===== Main.lean =====
/-!
# Counterexample to MathOverflow 303786

Combines two class-2 lamp groups `LampGroup S₁` and `LampGroup S₂` with alternating commutator
distance scales `scaleL m` and a central cyclic factor `Multiplicative ℤ` into a torsion-free
group `G`. The cross-term-free element `α_0 = cZ * μ₁ + sZ * μ₂` yields convolution ratios whose
Fourier representation oscillates infinitely often between `> 1 / 2` and `< -1 / 2` while moving
by `< 1 / 5` per even step, refuting convergence of `‖(β^n)(g)‖ / ‖(β^n)(1)‖`.
-/

namespace MO303786

open scoped Classical
open Filter Topology MeasureTheory

section Scales

/-- Doubly-exponential alternating scale sequence `L(0) = 2^64`, `L(m + 1) = L(m)^4`. -/
def scaleL : ℕ → ℕ
  | 0 => 2 ^ 64
  | m + 1 => (scaleL m) ^ 4

/-- Active commutator distance set for the first lamp group. -/
def S₁ : Set ℕ := {d | ∃ k : ℕ, scaleL (2 * k + 1) < d ∧ d ≤ scaleL (2 * k + 2)}

/-- Active commutator distance set for the second lamp group. -/
def S₂ : Set ℕ := {d | ∃ k : ℕ, scaleL (2 * k) < d ∧ d ≤ scaleL (2 * k + 1)}

theorem scaleL_ge : ∀ m : ℕ, 2 ^ 64 ≤ scaleL m
  | 0 => le_rfl
  | m + 1 => by
      have ih := scaleL_ge m
      have h1 : scaleL m ≤ (scaleL m) ^ 4 := by
        have hpos : 1 ≤ scaleL m := le_trans (by norm_num) ih
        calc scaleL m = scaleL m ^ 1 := (pow_one _).symm
          _ ≤ scaleL m ^ 4 := Nat.pow_le_pow_right hpos (by omega)
      exact le_trans ih h1

theorem scaleL_even : ∀ m : ℕ, 2 ∣ scaleL m
  | 0 => by
      refine ⟨2 ^ 63, ?_⟩
      norm_num [scaleL]
  | m + 1 => by
      rcases scaleL_even m with ⟨r, hr⟩
      refine ⟨8 * r ^ 4, ?_⟩
      simp only [scaleL, hr]
      ring

theorem scaleL_lt_succ (m : ℕ) : scaleL m < scaleL (m + 1) := by
  have hge := scaleL_ge m
  have h2 : 2 ≤ scaleL m := le_trans (by norm_num) hge
  simp only [scaleL]
  have hpow : scaleL m * 1 < scaleL m * (scaleL m) ^ 3 := by
    apply Nat.mul_lt_mul_of_pos_left _ (by omega)
    have : 2 ^ 3 ≤ (scaleL m) ^ 3 := Nat.pow_le_pow_left h2 3
    omega
  have heq : scaleL m * (scaleL m) ^ 3 = (scaleL m) ^ 4 := by ring
  omega

theorem scaleL_strictMono : StrictMono scaleL :=
  strictMono_nat_of_lt_succ scaleL_lt_succ

theorem S₁_gap (k : ℕ) : ∀ d, scaleL (2 * k) < d → d ≤ scaleL (2 * k + 1) → d ∉ S₁ := by
  intro d h1 h2 ⟨j, hj1, hj2⟩
  by_cases hjk : j < k
  · have hle : 2 * j + 2 ≤ 2 * k := by omega
    have hL : scaleL (2 * j + 2) ≤ scaleL (2 * k) := scaleL_strictMono.monotone hle
    omega
  · have hle : 2 * k + 1 ≤ 2 * j + 1 := by omega
    have hL : scaleL (2 * k + 1) ≤ scaleL (2 * j + 1) := scaleL_strictMono.monotone hle
    omega

theorem S₂_inc (k : ℕ) : ∀ d, scaleL (2 * k) < d → d ≤ scaleL (2 * k + 1) → d ∈ S₂ :=
  fun _ h1 h2 => ⟨k, h1, h2⟩

theorem S₂_gap (k : ℕ) : ∀ d, scaleL (2 * k + 1) < d → d ≤ scaleL (2 * k + 2) → d ∉ S₂ := by
  intro d h1 h2 ⟨j, hj1, hj2⟩
  by_cases hjk : j ≤ k
  · have hle : 2 * j + 1 ≤ 2 * k + 1 := by omega
    have hL : scaleL (2 * j + 1) ≤ scaleL (2 * k + 1) := scaleL_strictMono.monotone hle
    omega
  · have hle : 2 * k + 2 ≤ 2 * j := by omega
    have hL : scaleL (2 * k + 2) ≤ scaleL (2 * j) := scaleL_strictMono.monotone hle
    omega

theorem S₁_inc (k : ℕ) : ∀ d, scaleL (2 * k + 1) < d → d ≤ scaleL (2 * k + 2) → d ∈ S₁ :=
  fun _ h1 h2 => ⟨k, h1, h2⟩

end Scales

section ComplexAlgebra

/-- Linear induction principle on `MonoidAlgebra ℂ H`. -/
theorem monoidAlgebraC_induction {H : Type*} [Group H] {P : MonoidAlgebra ℂ H → Prop}
    (f : MonoidAlgebra ℂ H) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsingle : ∀ x c, P (MonoidAlgebra.single x c)) : P f := by
  have heq : MonoidAlgebra.ofCoeff f.coeff = f := MonoidAlgebra.ofCoeff_coeff f
  rw [← heq]
  induction f.coeff using Finsupp.induction_linear with
  | zero => simpa using h0
  | add u v hu hv => simpa using hadd _ _ hu hv
  | single x c => simpa using hsingle x c

theorem coeff_single_mul_C {H : Type*} [Group H] (x : H) (r : ℂ)
    (h : MonoidAlgebra ℂ H) (g : H) :
    (MonoidAlgebra.single x r * h).coeff g = r * h.coeff (x⁻¹ * g) := by
  refine monoidAlgebraC_induction (P := fun h =>
    (MonoidAlgebra.single x r * h).coeff g = r * h.coeff (x⁻¹ * g)) h ?_ ?_ ?_
  · simp
  · intro a b ha hb
    simp [mul_add, ha, hb]
  · intro y c
    rw [MonoidAlgebra.single_mul_single]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hxy : x * y = g
    · have h' : y = x⁻¹ * g := eq_inv_mul_of_mul_eq hxy
      rw [if_pos hxy, if_pos h']
    · have h' : y ≠ x⁻¹ * g := fun hy => hxy (by rw [hy, mul_inv_cancel_left])
      rw [if_neg hxy, if_neg h', mul_zero]

theorem coeff_mul_eq_sum_C {H : Type*} [Group H] (f h : MonoidAlgebra ℂ H) (g : H) :
    (f * h).coeff g = f.coeff.sum (fun x a => a * h.coeff (x⁻¹ * g)) := by
  refine monoidAlgebraC_induction (P := fun f =>
    (f * h).coeff g = f.coeff.sum (fun x a => a * h.coeff (x⁻¹ * g))) f ?_ ?_ ?_
  · simp
  · intro a b ha hb
    simp only [add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb]
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  · intro x r
    rw [coeff_single_mul_C, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]

theorem adj_coeff {H : Type} [Group H] (α : MonoidAlgebra ℂ H) (g : H) :
    (OMA.S_mo_303786.adj α).coeff g = star (α.coeff g⁻¹) := by
  unfold OMA.S_mo_303786.adj
  rw [MonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply]
  have hdom : Finsupp.mapDomain (fun x : H => x⁻¹) α.coeff g = α.coeff g⁻¹ := by
    have h := Finsupp.mapDomain_apply (inv_injective (G := H)) α.coeff g⁻¹
    simpa only [inv_inv] using h
  rw [hdom]

@[simp]
theorem adj_zero {H : Type} [Group H] :
    OMA.S_mo_303786.adj (0 : MonoidAlgebra ℂ H) = 0 := by
  ext g; simp [adj_coeff]

@[simp]
theorem adj_add {H : Type} [Group H] (a b : MonoidAlgebra ℂ H) :
    OMA.S_mo_303786.adj (a + b) = OMA.S_mo_303786.adj a + OMA.S_mo_303786.adj b := by
  ext g; simp [adj_coeff]

@[simp]
theorem adj_sub {H : Type} [Group H] (a b : MonoidAlgebra ℂ H) :
    OMA.S_mo_303786.adj (a - b) = OMA.S_mo_303786.adj a - OMA.S_mo_303786.adj b := by
  ext g; simp [adj_coeff]

@[simp]
theorem adj_smul {H : Type} [Group H] (c : ℂ) (a : MonoidAlgebra ℂ H) :
    OMA.S_mo_303786.adj (c • a) = star c • OMA.S_mo_303786.adj a := by
  ext g
  simp [adj_coeff]

@[simp]
theorem adj_single {H : Type} [Group H] (x : H) (c : ℂ) :
    OMA.S_mo_303786.adj (MonoidAlgebra.single x c) = MonoidAlgebra.single x⁻¹ (star c) := by
  ext g
  simp only [adj_coeff, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : x = g⁻¹
  · have h' : x⁻¹ = g := by rw [h, inv_inv]
    rw [if_pos h, if_pos h']
  · have h' : x⁻¹ ≠ g := fun heq => h (by rw [← heq, inv_inv])
    rw [if_neg h, if_neg h', star_zero]

theorem adj_mul {H : Type} [Group H] (a b : MonoidAlgebra ℂ H) :
    OMA.S_mo_303786.adj (a * b) = OMA.S_mo_303786.adj b * OMA.S_mo_303786.adj a := by
  refine monoidAlgebraC_induction (P := fun a =>
    OMA.S_mo_303786.adj (a * b) = OMA.S_mo_303786.adj b * OMA.S_mo_303786.adj a) a ?_ ?_ ?_
  · simp
  · intro u v hu hv
    simp [add_mul, mul_add, hu, hv]
  · intro x r
    refine monoidAlgebraC_induction (P := fun b =>
      OMA.S_mo_303786.adj (MonoidAlgebra.single x r * b) =
        OMA.S_mo_303786.adj b * OMA.S_mo_303786.adj (MonoidAlgebra.single x r)) b ?_ ?_ ?_
    · simp
    · intro u v hu hv
      simp [mul_add, add_mul, hu, hv]
    · intro y c
      rw [MonoidAlgebra.single_mul_single, adj_single, adj_single, adj_single,
        MonoidAlgebra.single_mul_single, mul_inv_rev, star_mul]

/-- In any torsion-free group `H`, every normalized element `α` with `(α* α)(1) = 1` automatically
satisfies `‖(α* α)(g)‖ < 1` for all `g ≠ 1`. -/
theorem strict_offdiag_of_torsionFree {H : Type} [Group H]
    (htf : ∀ g : H, g ≠ 1 → orderOf g = 0)
    (α : MonoidAlgebra ℂ H) (h1 : (OMA.S_mo_303786.adj α * α).coeff 1 = 1) :
    ∀ g : H, g ≠ 1 → ‖(OMA.S_mo_303786.adj α * α).coeff g‖ < 1 := by
  have hsupp_adj : (OMA.S_mo_303786.adj α).coeff.support = α.coeff.support.image (·⁻¹) := by
    ext y
    simp only [Finsupp.mem_support_iff, adj_coeff, Finset.mem_image]
    constructor
    · intro hy
      refine ⟨y⁻¹, ?_, inv_inv y⟩
      intro hz; apply hy; simp [hz]
    · rintro ⟨x, hx, rfl⟩
      rw [inv_inv]
      intro hstar
      apply hx
      simpa using congrArg star hstar
  have hcoeff_formula : ∀ g : H,
      (OMA.S_mo_303786.adj α * α).coeff g =
        ∑ x ∈ α.coeff.support, star (α.coeff x) * α.coeff (x * g) := by
    intro g
    rw [coeff_mul_eq_sum_C, Finsupp.sum, hsupp_adj,
      Finset.sum_image (fun a _ b _ h => inv_injective h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [adj_coeff, inv_inv]
  have hnorm_sum : ∑ x ∈ α.coeff.support, ‖α.coeff x‖ ^ 2 = 1 := by
    have h1' := hcoeff_formula 1
    rw [h1] at h1'
    have hre := congrArg Complex.re h1'
    simp only [Complex.one_re, Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_one, Complex.star_def]
    have hmul : (starRingEnd ℂ) (α.coeff x) * α.coeff x = ((‖α.coeff x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul, Complex.ofReal_re]
  have hsupp_ne : α.coeff.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hnorm_sum
    norm_num at hnorm_sum
  intro g hg
  have htri : ‖(OMA.S_mo_303786.adj α * α).coeff g‖ ≤
      ∑ x ∈ α.coeff.support, ‖α.coeff x‖ * ‖α.coeff (x * g)‖ := by
    rw [hcoeff_formula g]
    calc ‖∑ x ∈ α.coeff.support, star (α.coeff x) * α.coeff (x * g)‖
        ≤ ∑ x ∈ α.coeff.support, ‖star (α.coeff x) * α.coeff (x * g)‖ := norm_sum_le _ _
      _ = ∑ x ∈ α.coeff.support, ‖α.coeff x‖ * ‖α.coeff (x * g)‖ := by
          refine Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_star]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq α.coeff.support
    (fun x => ‖α.coeff x‖) (fun x => ‖α.coeff (x * g)‖)
  rw [hnorm_sum, one_mul] at hcs
  -- Show ∑ x ∈ supp, ‖α(x * g)‖² < 1 because supp is not closed under right-multiplication by g.
  let T : Finset H := α.coeff.support.image (· * g)
  have hnot_sub : ¬ α.coeff.support ⊆ T := by
    intro hsub
    have hcard : T.card = α.coeff.support.card :=
      Finset.card_image_of_injective _ (mul_left_injective g)
    have hTeq : α.coeff.support = T := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)
    have hclosed : ∀ x ∈ α.coeff.support, x * g ∈ α.coeff.support := by
      intro x hx
      rw [hTeq]
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rcases hsupp_ne with ⟨x₀, hx₀⟩
    have hpow_mem : ∀ n : ℕ, x₀ * g ^ n ∈ α.coeff.support := by
      intro n
      induction n with
      | zero => simpa using hx₀
      | succ n ih =>
          rw [pow_succ, ← mul_assoc]
          exact hclosed _ ih
    let f_orb : Fin (α.coeff.support.card + 1) → {x // x ∈ α.coeff.support} :=
      fun n => ⟨x₀ * g ^ n.1, hpow_mem n.1⟩
    have hlt_card : Fintype.card {x // x ∈ α.coeff.support} <
        Fintype.card (Fin (α.coeff.support.card + 1)) := by
      simp
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f_orb hlt_card
    have hval : x₀ * g ^ i.1 = x₀ * g ^ j.1 := congrArg Subtype.val heq
    have hgp : g ^ i.1 = g ^ j.1 := mul_left_cancel hval
    have hfin : IsOfFinOrder g := by
      rw [isOfFinOrder_iff_pow_eq_one]
      by_cases hlt : i.1 < j.1
      · refine ⟨j.1 - i.1, by omega, ?_⟩
        have hsplit : g ^ j.1 = g ^ i.1 * g ^ (j.1 - i.1) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        rw [hsplit] at hgp
        have hmul : g ^ i.1 * 1 = g ^ i.1 * g ^ (j.1 - i.1) := by rwa [mul_one]
        exact (mul_left_cancel hmul).symm
      · have hgt : j.1 < i.1 := by
          have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          omega
        refine ⟨i.1 - j.1, by omega, ?_⟩
        have hsplit : g ^ i.1 = g ^ j.1 * g ^ (i.1 - j.1) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        rw [hsplit] at hgp
        have hmul : g ^ j.1 * g ^ (i.1 - j.1) = g ^ j.1 * 1 := by rwa [mul_one]
        exact mul_left_cancel hmul
    exact (orderOf_eq_zero_iff.mp (htf g hg)) hfin
  obtain ⟨y₀, hy₀_supp, hy₀_notT⟩ := Finset.not_subset.mp hnot_sub
  have hshift_lt : ∑ x ∈ α.coeff.support, ‖α.coeff (x * g)‖ ^ 2 < 1 := by
    have h1_eq : ∑ x ∈ α.coeff.support, ‖α.coeff (x * g)‖ ^ 2 =
        ∑ y ∈ T, ‖α.coeff y‖ ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ h => mul_right_cancel h)]
    have h2_eq : ∑ y ∈ T, ‖α.coeff y‖ ^ 2 = ∑ y ∈ α.coeff.support ∩ T, ‖α.coeff y‖ ^ 2 := by
      symm
      refine Finset.sum_subset Finset.inter_subset_right fun y _ hy => ?_
      have hns : y ∉ α.coeff.support := fun hs => hy (Finset.mem_inter.mpr ⟨hs, ‹_›⟩)
      simp [Finsupp.notMem_support_iff.mp hns]
    have hsub_erase : α.coeff.support ∩ T ⊆ α.coeff.support.erase y₀ := by
      intro y hy
      rw [Finset.mem_inter] at hy
      refine Finset.mem_erase.mpr ⟨?_, hy.1⟩
      rintro rfl
      exact hy₀_notT hy.2
    have h3_le : ∑ y ∈ α.coeff.support ∩ T, ‖α.coeff y‖ ^ 2 ≤
        ∑ y ∈ α.coeff.support.erase y₀, ‖α.coeff y‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_erase (fun _ _ _ => sq_nonneg _)
    have h4_eq : ∑ y ∈ α.coeff.support.erase y₀, ‖α.coeff y‖ ^ 2 + ‖α.coeff y₀‖ ^ 2 = 1 := by
      rw [Finset.sum_erase_add _ _ hy₀_supp, hnorm_sum]
    have hy0_pos : 0 < ‖α.coeff y₀‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hy₀_supp))
    linarith
  have hsq_lt : ‖(OMA.S_mo_303786.adj α * α).coeff g‖ ^ 2 < 1 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    linarith
  nlinarith [norm_nonneg ((OMA.S_mo_303786.adj α * α).coeff g)]

end ComplexAlgebra

section CounterexampleGroup

/-- Target torsion-free product group `G = LampGroup S₁ × LampGroup S₂ × Multiplicative ℤ`. -/
abbrev TargetG : Type := LampGroup S₁ × LampGroup S₂ × Multiplicative ℤ

theorem targetG_torsionFree (g : TargetG) (hg : g ≠ 1) : orderOf g = 0 := by
  rw [orderOf_eq_zero_iff, isOfFinOrder_iff_pow_eq_one]
  push Not
  intro n hn hpow
  apply hg
  rcases g with ⟨g₁, g₂, g₃⟩
  have h1 : g₁ ^ n = 1 := congrArg Prod.fst hpow
  have h2 : g₂ ^ n = 1 := congrArg (fun x => x.2.1) hpow
  have h3 : g₃ ^ n = 1 := congrArg (fun x => x.2.2) hpow
  have hg1 : g₁ = 1 := by
    by_contra hne
    exact (orderOf_eq_zero_iff.mp (LampGroup.torsionFree g₁ hne))
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, h1⟩)
  have hg2 : g₂ = 1 := by
    by_contra hne
    exact (orderOf_eq_zero_iff.mp (LampGroup.torsionFree g₂ hne))
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, h2⟩)
  have hg3 : g₃ = 1 := by
    have hadd : Multiplicative.toAdd (g₃ ^ n) = 0 := by rw [h3]; rfl
    rw [toAdd_pow, nsmul_eq_mul] at hadd
    have hnZ : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hz : Multiplicative.toAdd g₃ = 0 := (mul_eq_zero.mp hadd).resolve_left hnZ
    exact Multiplicative.toAdd.injective hz
  exact Prod.ext hg1 (Prod.ext hg2 hg3)

/-- Real-to-complex group algebra embedding along a group homomorphism `φ : H →* TargetG`. -/
noncomputable def embR {H : Type} [Group H] (φ : H →* TargetG)
    (f : MonoidAlgebra ℝ H) : MonoidAlgebra ℂ TargetG :=
  MonoidAlgebra.ofCoeff
    (Finsupp.mapDomain φ (f.coeff.mapRange ((↑) : ℝ → ℂ) Complex.ofReal_zero))

theorem embR_zero {H : Type} [Group H] (φ : H →* TargetG) : embR φ 0 = 0 := by
  ext g; simp [embR]

theorem embR_add {H : Type} [Group H] (φ : H →* TargetG) (a b : MonoidAlgebra ℝ H) :
    embR φ (a + b) = embR φ a + embR φ b := by
  ext g
  simp only [embR, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_ofCoeff]
  rw [Finsupp.mapRange_add (fun _ _ => Complex.ofReal_add _ _), Finsupp.mapDomain_add]

theorem embR_single {H : Type} [Group H] (φ : H →* TargetG) (x : H) (r : ℝ) :
    embR φ (MonoidAlgebra.single x r) = MonoidAlgebra.single (φ x) (r : ℂ) := by
  ext g
  simp [embR, MonoidAlgebra.coeff_single, Finsupp.mapRange_single, Finsupp.mapDomain_single]

theorem embR_one {H : Type} [Group H] (φ : H →* TargetG) : embR φ 1 = 1 := by
  change embR φ (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1
  rw [embR_single, map_one, Complex.ofReal_one]

theorem embR_mul {H : Type} [Group H] (φ : H →* TargetG) (a b : MonoidAlgebra ℝ H) :
    embR φ (a * b) = embR φ a * embR φ b := by
  refine monoidAlgebra_induction (P := fun a => embR φ (a * b) = embR φ a * embR φ b) a ?_ ?_ ?_
  · simp [embR_zero]
  · intro u v hu hv
    simp [add_mul, embR_add, hu, hv]
  · intro x r
    refine monoidAlgebra_induction (P := fun b =>
      embR φ (MonoidAlgebra.single x r * b) = embR φ (MonoidAlgebra.single x r) * embR φ b)
      b ?_ ?_ ?_
    · simp [embR_zero]
    · intro u v hu hv
      simp [mul_add, embR_add, hu, hv]
    · intro y c
      rw [MonoidAlgebra.single_mul_single, embR_single, embR_single, embR_single,
        MonoidAlgebra.single_mul_single, map_mul, Complex.ofReal_mul]

theorem embR_pow {H : Type} [Group H] (φ : H →* TargetG) (a : MonoidAlgebra ℝ H) :
    ∀ n : ℕ, embR φ (a ^ n) = embR φ a ^ n
  | 0 => by simp [embR_one]
  | n + 1 => by rw [pow_succ, pow_succ, embR_mul, embR_pow φ a n]

theorem adj_embR {H : Type} [Group H] (φ : H →* TargetG) (a : MonoidAlgebra ℝ H) :
    OMA.S_mo_303786.adj (embR φ a) = embR φ (rev a) := by
  refine monoidAlgebra_induction (P := fun a =>
    OMA.S_mo_303786.adj (embR φ a) = embR φ (rev a)) a ?_ ?_ ?_
  · simp [embR_zero]
  · intro u v hu hv
    simp [embR_add, hu, hv]
  · intro x r
    rw [embR_single, adj_single, rev_single, embR_single, map_inv, Complex.star_def,
      Complex.conj_ofReal]

/-- Canonical factor inclusions into `TargetG`. -/
noncomputable def hom1 : LampGroup S₁ →* TargetG :=
  { toFun := fun g₁ => (g₁, 1, 1)
    map_one' := rfl
    map_mul' := fun _ _ => Prod.ext rfl (Prod.ext (one_mul 1).symm (one_mul 1).symm) }

noncomputable def hom2 : LampGroup S₂ →* TargetG :=
  { toFun := fun g₂ => (1, g₂, 1)
    map_one' := rfl
    map_mul' := fun _ _ => Prod.ext (one_mul 1).symm (Prod.ext rfl (one_mul 1).symm) }

noncomputable def homZ : Multiplicative ℤ →* TargetG :=
  { toFun := fun g₃ => (1, 1, g₃)
    map_one' := rfl
    map_mul' := fun _ _ => Prod.ext (one_mul 1).symm (Prod.ext (one_mul 1).symm rfl) }

/-- Complex group algebra embedding along `homZ`. -/
noncomputable def embZ (p : MonoidAlgebra ℂ (Multiplicative ℤ)) : MonoidAlgebra ℂ TargetG :=
  MonoidAlgebra.ofCoeff (Finsupp.mapDomain homZ p.coeff)

theorem embZ_zero : embZ 0 = 0 := by ext g; simp [embZ]

theorem embZ_add (a b : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    embZ (a + b) = embZ a + embZ b := by
  ext g; simp [embZ, MonoidAlgebra.coeff_add, Finsupp.mapDomain_add]

theorem embZ_smul (c : ℂ) (a : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    embZ (c • a) = c • embZ a := by
  ext g; simp [embZ, Finsupp.mapDomain_smul]

theorem embZ_single (x : Multiplicative ℤ) (c : ℂ) :
    embZ (MonoidAlgebra.single x c) = MonoidAlgebra.single (homZ x) c := by
  ext g; simp [embZ, MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]

theorem embZ_one : embZ 1 = 1 := by
  change embZ (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1
  rw [embZ_single, map_one]

theorem embZ_mul (a b : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    embZ (a * b) = embZ a * embZ b := by
  refine monoidAlgebraC_induction (P := fun a => embZ (a * b) = embZ a * embZ b) a ?_ ?_ ?_
  · simp [embZ_zero]
  · intro u v hu hv; simp [add_mul, embZ_add, hu, hv]
  · intro x r
    refine monoidAlgebraC_induction (P := fun b =>
      embZ (MonoidAlgebra.single x r * b) = embZ (MonoidAlgebra.single x r) * embZ b) b ?_ ?_ ?_
    · simp [embZ_zero]
    · intro u v hu hv; simp [mul_add, embZ_add, hu, hv]
    · intro y c
      rw [MonoidAlgebra.single_mul_single, embZ_single, embZ_single, embZ_single,
        MonoidAlgebra.single_mul_single, map_mul]

theorem embZ_pow (a : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    ∀ n : ℕ, embZ (a ^ n) = embZ a ^ n
  | 0 => by simp [embZ_one]
  | n + 1 => by rw [pow_succ, pow_succ, embZ_mul, embZ_pow a n]

theorem adj_embZ (a : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    OMA.S_mo_303786.adj (embZ a) = embZ (OMA.S_mo_303786.adj a) := by
  refine monoidAlgebraC_induction (P := fun a =>
    OMA.S_mo_303786.adj (embZ a) = embZ (OMA.S_mo_303786.adj a)) a ?_ ?_ ?_
  · simp [embZ_zero]
  · intro u v hu hv; simp [embZ_add, hu, hv]
  · intro x r; rw [embZ_single, adj_single, adj_single, embZ_single, map_inv]

theorem embZ_comm_emb1 (p : MonoidAlgebra ℂ (Multiplicative ℤ))
    (f : MonoidAlgebra ℝ (LampGroup S₁)) :
    embZ p * embR hom1 f = embR hom1 f * embZ p := by
  refine monoidAlgebraC_induction (P := fun p => embZ p * embR hom1 f = embR hom1 f * embZ p)
    p ?_ ?_ ?_
  · simp [embZ_zero]
  · intro u v hu hv; simp [embZ_add, add_mul, mul_add, hu, hv]
  · intro x r
    refine monoidAlgebra_induction (P := fun f =>
      embZ (MonoidAlgebra.single x r) * embR hom1 f =
        embR hom1 f * embZ (MonoidAlgebra.single x r)) f ?_ ?_ ?_
    · simp [embR_zero]
    · intro u v hu hv; simp [embR_add, add_mul, mul_add, hu, hv]
    · intro y c
      rw [embZ_single, embR_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, mul_comm r (c : ℂ)]
      congr 1
      ext <;> simp [homZ, hom1]

theorem embZ_comm_emb2 (p : MonoidAlgebra ℂ (Multiplicative ℤ))
    (f : MonoidAlgebra ℝ (LampGroup S₂)) :
    embZ p * embR hom2 f = embR hom2 f * embZ p := by
  refine monoidAlgebraC_induction (P := fun p => embZ p * embR hom2 f = embR hom2 f * embZ p)
    p ?_ ?_ ?_
  · simp [embZ_zero]
  · intro u v hu hv; simp [embZ_add, add_mul, mul_add, hu, hv]
  · intro x r
    refine monoidAlgebra_induction (P := fun f =>
      embZ (MonoidAlgebra.single x r) * embR hom2 f =
        embR hom2 f * embZ (MonoidAlgebra.single x r)) f ?_ ?_ ?_
    · simp [embR_zero]
    · intro u v hu hv; simp [embR_add, add_mul, mul_add, hu, hv]
    · intro y c
      rw [embZ_single, embR_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, mul_comm r (c : ℂ)]
      congr 1
      ext <;> simp [homZ, hom2]

theorem emb1_comm_emb2 (f₁ : MonoidAlgebra ℝ (LampGroup S₁))
    (f₂ : MonoidAlgebra ℝ (LampGroup S₂)) :
    embR hom1 f₁ * embR hom2 f₂ = embR hom2 f₂ * embR hom1 f₁ := by
  refine monoidAlgebra_induction (P := fun f₁ =>
    embR hom1 f₁ * embR hom2 f₂ = embR hom2 f₂ * embR hom1 f₁) f₁ ?_ ?_ ?_
  · simp [embR_zero]
  · intro u v hu hv; simp [embR_add, add_mul, mul_add, hu, hv]
  · intro x r
    refine monoidAlgebra_induction (P := fun f₂ =>
      embR hom1 (MonoidAlgebra.single x r) * embR hom2 f₂ =
        embR hom2 f₂ * embR hom1 (MonoidAlgebra.single x r)) f₂ ?_ ?_ ?_
    · simp [embR_zero]
    · intro u v hu hv; simp [embR_add, add_mul, mul_add, hu, hv]
    · intro y c
      rw [embR_single, embR_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, mul_comm (r : ℂ) (c : ℂ)]
      congr 1
      ext <;> simp [hom1, hom2]

theorem embZ_emb1_emb2_coeff (p : MonoidAlgebra ℂ (Multiplicative ℤ))
    (f₁ : MonoidAlgebra ℝ (LampGroup S₁)) (f₂ : MonoidAlgebra ℝ (LampGroup S₂))
    (g₁ : LampGroup S₁) (g₂ : LampGroup S₂) (g₃ : Multiplicative ℤ) :
    (embZ p * embR hom1 f₁ * embR hom2 f₂).coeff (g₁, g₂, g₃) =
      p.coeff g₃ * (f₁.coeff g₁ : ℂ) * (f₂.coeff g₂ : ℂ) := by
  refine monoidAlgebraC_induction (P := fun p =>
    (embZ p * embR hom1 f₁ * embR hom2 f₂).coeff (g₁, g₂, g₃) =
      p.coeff g₃ * (f₁.coeff g₁ : ℂ) * (f₂.coeff g₂ : ℂ)) p ?_ ?_ ?_
  · simp [embZ_zero]
  · intro u v hu hv
    simp only [embZ_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, hu, hv]
  · intro z c
    refine monoidAlgebra_induction (P := fun f₁ =>
      (embZ (MonoidAlgebra.single z c) * embR hom1 f₁ * embR hom2 f₂).coeff (g₁, g₂, g₃) =
        (MonoidAlgebra.single z c).coeff g₃ * (f₁.coeff g₁ : ℂ) * (f₂.coeff g₂ : ℂ)) f₁ ?_ ?_ ?_
    · simp [embR_zero]
    · intro u v hu hv
      simp only [embR_add, mul_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, hu, hv,
        Complex.ofReal_add]
    · intro x r
      refine monoidAlgebra_induction (P := fun f₂ =>
        (embZ (MonoidAlgebra.single z c) * embR hom1 (MonoidAlgebra.single x r) * embR hom2 f₂).coeff
          (g₁, g₂, g₃) =
        (MonoidAlgebra.single z c).coeff g₃ * ((MonoidAlgebra.single x r).coeff g₁ : ℂ) *
          (f₂.coeff g₂ : ℂ)) f₂ ?_ ?_ ?_
      · simp [embR_zero]
      · intro u v hu hv
        simp only [embR_add, mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hu, hv,
          Complex.ofReal_add]
      · intro y s
        rw [embZ_single, embR_single, embR_single, MonoidAlgebra.single_mul_single,
          MonoidAlgebra.single_mul_single]
        have hmul : homZ z * hom1 x * hom2 y = (x, y, z) :=
          Prod.ext (by simp [homZ, hom1, hom2])
            (Prod.ext (by simp [homZ, hom1, hom2]) (by simp [homZ, hom1, hom2]))
        rw [hmul]
        simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases h1 : x = g₁ <;> by_cases h2 : y = g₂ <;> by_cases h3 : z = g₃
        · subst h1; subst h2; subst h3; simp
        · rw [if_neg (fun h => h3 (congrArg (fun t => t.2.2) h)), if_neg h3]; simp
        · rw [if_neg (fun h => h2 (congrArg (fun t => t.2.1) h)), if_neg h2]; simp
        · rw [if_neg (fun h => h2 (congrArg (fun t => t.2.1) h)), if_neg h2]; simp
        · rw [if_neg (fun h => h1 (congrArg Prod.fst h)), if_neg h1]; simp
        · rw [if_neg (fun h => h1 (congrArg Prod.fst h)), if_neg h1]; simp
        · rw [if_neg (fun h => h1 (congrArg Prod.fst h)), if_neg h1]; simp
        · rw [if_neg (fun h => h1 (congrArg Prod.fst h)), if_neg h1]; simp

/-- Trigonometric factors `cZ = (1 + z)/2` and `sZ = (1 - z)/2` on `Multiplicative ℤ`. -/
noncomputable def zUnit (k : ℤ) : MonoidAlgebra ℂ (Multiplicative ℤ) :=
  MonoidAlgebra.single (Multiplicative.ofAdd k) 1

noncomputable def cZ₀ : MonoidAlgebra ℂ (Multiplicative ℤ) :=
  ((1 / 2 : ℝ) : ℂ) • (zUnit 0 + zUnit 1)

noncomputable def sZ₀ : MonoidAlgebra ℂ (Multiplicative ℤ) :=
  ((1 / 2 : ℝ) : ℂ) • (zUnit 0 - zUnit 1)

noncomputable def C₂ : MonoidAlgebra ℂ (Multiplicative ℤ) :=
  OMA.S_mo_303786.adj cZ₀ * cZ₀

noncomputable def S₂_alg : MonoidAlgebra ℂ (Multiplicative ℤ) :=
  OMA.S_mo_303786.adj sZ₀ * sZ₀

theorem zUnit_mul (a b : ℤ) : zUnit a * zUnit b = zUnit (a + b) := by
  unfold zUnit
  rw [MonoidAlgebra.single_mul_single, mul_one, ← ofAdd_add]

theorem adj_zUnit (a : ℤ) : OMA.S_mo_303786.adj (zUnit a) = zUnit (-a) := by
  unfold zUnit
  rw [adj_single, star_one, ← ofAdd_neg]

theorem cross_terms_cancel :
    OMA.S_mo_303786.adj cZ₀ * sZ₀ + OMA.S_mo_303786.adj sZ₀ * cZ₀ = 0 := by
  unfold cZ₀ sZ₀
  simp only [adj_smul, adj_add, adj_sub, adj_zUnit, Complex.star_def, Complex.conj_ofReal,
    smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, sub_mul, mul_add, mul_sub, zUnit_mul,
    smul_add, smul_sub]
  norm_num
  abel

theorem C₂_comm_S₂ : C₂ * S₂_alg = S₂_alg * C₂ := by
  unfold C₂ S₂_alg cZ₀ sZ₀
  simp only [adj_smul, adj_add, adj_sub, adj_zUnit, Complex.star_def, Complex.conj_ofReal,
    smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, sub_mul, mul_add, mul_sub, zUnit_mul,
    smul_add, smul_sub]
  norm_num
  abel

/-- Unnormalized counterexample element `α₀ = cZ₀ * μ₁ + sZ₀ * μ₂` and its square `β₀ = α₀* α₀`. -/
noncomputable def α₀ : MonoidAlgebra ℂ TargetG :=
  embZ cZ₀ * embR hom1 (LampGroup.walkStep S₁) +
    embZ sZ₀ * embR hom2 (LampGroup.walkStep S₂)

noncomputable def β₀ : MonoidAlgebra ℂ TargetG :=
  OMA.S_mo_303786.adj α₀ * α₀

theorem β₀_eq :
    β₀ = embZ C₂ * embR hom1 (LampGroup.walkStep S₁ ^ 2) +
      embZ S₂_alg * embR hom2 (LampGroup.walkStep S₂ ^ 2) := by
  unfold β₀ α₀ C₂ S₂_alg
  simp only [adj_add, adj_mul, adj_embZ, adj_embR, LampGroup.rev_walkStep, add_mul, mul_add]
  have h1 : embR hom1 (LampGroup.walkStep S₁) * embZ (OMA.S_mo_303786.adj cZ₀) *
      (embZ cZ₀ * embR hom1 (LampGroup.walkStep S₁)) =
      embZ (OMA.S_mo_303786.adj cZ₀ * cZ₀) * embR hom1 (LampGroup.walkStep S₁ ^ 2) := by
    rw [embZ_mul, sq, embR_mul, ← embZ_comm_emb1 (OMA.S_mo_303786.adj cZ₀)]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc (embR hom1 (LampGroup.walkStep S₁)) (embZ cZ₀), ← embZ_comm_emb1 cZ₀]
    simp only [mul_assoc]
  have h2 : embR hom2 (LampGroup.walkStep S₂) * embZ (OMA.S_mo_303786.adj sZ₀) *
      (embZ sZ₀ * embR hom2 (LampGroup.walkStep S₂)) =
      embZ (OMA.S_mo_303786.adj sZ₀ * sZ₀) * embR hom2 (LampGroup.walkStep S₂ ^ 2) := by
    rw [embZ_mul, sq, embR_mul, ← embZ_comm_emb2 (OMA.S_mo_303786.adj sZ₀)]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc (embR hom2 (LampGroup.walkStep S₂)) (embZ sZ₀), ← embZ_comm_emb2 sZ₀]
    simp only [mul_assoc]
  have hcross1 : embR hom1 (LampGroup.walkStep S₁) * embZ (OMA.S_mo_303786.adj cZ₀) *
      (embZ sZ₀ * embR hom2 (LampGroup.walkStep S₂)) =
      embZ (OMA.S_mo_303786.adj cZ₀ * sZ₀) * embR hom1 (LampGroup.walkStep S₁) *
        embR hom2 (LampGroup.walkStep S₂) := by
    rw [embZ_mul, ← embZ_comm_emb1 (OMA.S_mo_303786.adj cZ₀)]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc (embR hom1 (LampGroup.walkStep S₁)) (embZ sZ₀), ← embZ_comm_emb1 sZ₀]
    simp only [mul_assoc]
  have hcross2 : embR hom2 (LampGroup.walkStep S₂) * embZ (OMA.S_mo_303786.adj sZ₀) *
      (embZ cZ₀ * embR hom1 (LampGroup.walkStep S₁)) =
      embZ (OMA.S_mo_303786.adj sZ₀ * cZ₀) * embR hom1 (LampGroup.walkStep S₁) *
        embR hom2 (LampGroup.walkStep S₂) := by
    rw [embZ_mul, ← embZ_comm_emb2 (OMA.S_mo_303786.adj sZ₀)]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc (embR hom2 (LampGroup.walkStep S₂)) (embZ cZ₀), ← embZ_comm_emb2 cZ₀,
      mul_assoc, emb1_comm_emb2]
  rw [h1, h2, hcross1, hcross2]
  set T1 := embZ (OMA.S_mo_303786.adj cZ₀ * cZ₀) * embR hom1 (LampGroup.walkStep S₁ ^ 2)
  set T2 := embZ (OMA.S_mo_303786.adj sZ₀ * sZ₀) * embR hom2 (LampGroup.walkStep S₂ ^ 2)
  set K1 := embZ (OMA.S_mo_303786.adj cZ₀ * sZ₀) * embR hom1 (LampGroup.walkStep S₁) *
    embR hom2 (LampGroup.walkStep S₂)
  set K2 := embZ (OMA.S_mo_303786.adj sZ₀ * cZ₀) * embR hom1 (LampGroup.walkStep S₁) *
    embR hom2 (LampGroup.walkStep S₂)
  have hsum_zero : K1 + K2 = 0 := by
    simp only [K1, K2]
    rw [← add_mul, ← add_mul, ← embZ_add, cross_terms_cancel, embZ_zero, zero_mul, zero_mul]
  rw [add_assoc T1 K2 (K1 + T2), ← add_assoc K2 K1 T2, add_comm K2 K1, hsum_zero, zero_add]

theorem β₀_pow_coeff (n : ℕ) (m : ℤ) :
    (β₀ ^ n).coeff (1, 1, Multiplicative.ofAdd m) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) *
          (C₂ ^ k * S₂_alg ^ (n - k)).coeff (Multiplicative.ofAdd m) *
          (LampGroup.returnProb S₁ (2 * k) : ℂ) *
          (LampGroup.returnProb S₂ (2 * (n - k)) : ℂ) := by
  let X : MonoidAlgebra ℂ TargetG := embZ C₂ * embR hom1 (LampGroup.walkStep S₁ ^ 2)
  let Y : MonoidAlgebra ℂ TargetG := embZ S₂_alg * embR hom2 (LampGroup.walkStep S₂ ^ 2)
  have hcomm : Commute X Y := by
    change X * Y = Y * X
    simp only [X, Y]
    calc embZ C₂ * embR hom1 (LampGroup.walkStep S₁ ^ 2) *
          (embZ S₂_alg * embR hom2 (LampGroup.walkStep S₂ ^ 2))
        = embZ C₂ * (embR hom1 (LampGroup.walkStep S₁ ^ 2) * embZ S₂_alg) *
            embR hom2 (LampGroup.walkStep S₂ ^ 2) := by simp only [mul_assoc]
      _ = embZ C₂ * (embZ S₂_alg * embR hom1 (LampGroup.walkStep S₁ ^ 2)) *
            embR hom2 (LampGroup.walkStep S₂ ^ 2) := by rw [← embZ_comm_emb1]
      _ = embZ (C₂ * S₂_alg) * (embR hom1 (LampGroup.walkStep S₁ ^ 2) *
            embR hom2 (LampGroup.walkStep S₂ ^ 2)) := by rw [embZ_mul]; simp only [mul_assoc]
      _ = embZ (S₂_alg * C₂) * (embR hom2 (LampGroup.walkStep S₂ ^ 2) *
            embR hom1 (LampGroup.walkStep S₁ ^ 2)) := by rw [C₂_comm_S₂, emb1_comm_emb2]
      _ = embZ S₂_alg * (embZ C₂ * embR hom2 (LampGroup.walkStep S₂ ^ 2)) *
            embR hom1 (LampGroup.walkStep S₁ ^ 2) := by rw [embZ_mul]; simp only [mul_assoc]
      _ = embZ S₂_alg * (embR hom2 (LampGroup.walkStep S₂ ^ 2) * embZ C₂) *
            embR hom1 (LampGroup.walkStep S₁ ^ 2) := by rw [embZ_comm_emb2]
      _ = embZ S₂_alg * embR hom2 (LampGroup.walkStep S₂ ^ 2) *
          (embZ C₂ * embR hom1 (LampGroup.walkStep S₁ ^ 2)) := by simp only [mul_assoc]
  rw [β₀_eq]
  change ((X + Y) ^ n).coeff (1, 1, Multiplicative.ofAdd m) = _
  rw [hcomm.add_pow, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hXpow : X ^ k = embZ (C₂ ^ k) * embR hom1 (LampGroup.walkStep S₁ ^ (2 * k)) := by
    have hcx : Commute (embZ C₂) (embR hom1 (LampGroup.walkStep S₁ ^ 2)) := embZ_comm_emb1 _ _
    simp only [X]
    rw [hcx.mul_pow, ← embZ_pow, ← embR_pow, ← pow_mul]
  have hYpow : Y ^ (n - k) =
      embZ (S₂_alg ^ (n - k)) * embR hom2 (LampGroup.walkStep S₂ ^ (2 * (n - k))) := by
    have hcy : Commute (embZ S₂_alg) (embR hom2 (LampGroup.walkStep S₂ ^ 2)) := embZ_comm_emb2 _ _
    simp only [Y]
    rw [hcy.mul_pow, ← embZ_pow, ← embR_pow, ← pow_mul]
  have hterm_eq : X ^ k * Y ^ (n - k) =
      embZ (C₂ ^ k * S₂_alg ^ (n - k)) * embR hom1 (LampGroup.walkStep S₁ ^ (2 * k)) *
        embR hom2 (LampGroup.walkStep S₂ ^ (2 * (n - k))) := by
    rw [hXpow, hYpow, embZ_mul]
    calc embZ (C₂ ^ k) * embR hom1 (LampGroup.walkStep S₁ ^ (2 * k)) *
          (embZ (S₂_alg ^ (n - k)) * embR hom2 (LampGroup.walkStep S₂ ^ (2 * (n - k))))
        = embZ (C₂ ^ k) * (embR hom1 (LampGroup.walkStep S₁ ^ (2 * k)) * embZ (S₂_alg ^ (n - k))) *
            embR hom2 (LampGroup.walkStep S₂ ^ (2 * (n - k))) := by simp only [mul_assoc]
      _ = embZ (C₂ ^ k) * (embZ (S₂_alg ^ (n - k)) * embR hom1 (LampGroup.walkStep S₁ ^ (2 * k))) *
            embR hom2 (LampGroup.walkStep S₂ ^ (2 * (n - k))) := by rw [← embZ_comm_emb1]
      _ = embZ (C₂ ^ k) * embZ (S₂_alg ^ (n - k)) *
            embR hom1 (LampGroup.walkStep S₁ ^ (2 * k)) *
            embR hom2 (LampGroup.walkStep S₂ ^ (2 * (n - k))) := by simp only [mul_assoc]
  rw [hterm_eq]
  have hnat_mul :
      (embZ (C₂ ^ k * S₂_alg ^ (n - k)) * embR hom1 (LampGroup.walkStep S₁ ^ (2 * k)) *
        embR hom2 (LampGroup.walkStep S₂ ^ (2 * (n - k)))) *
      (Nat.choose n k : MonoidAlgebra ℂ TargetG) =
      (Nat.choose n k : ℂ) •
        (embZ (C₂ ^ k * S₂_alg ^ (n - k)) * embR hom1 (LampGroup.walkStep S₁ ^ (2 * k)) *
          embR hom2 (LampGroup.walkStep S₂ ^ (2 * (n - k)))) := by
    rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hnat_mul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, embZ_emb1_emb2_coeff]
  unfold LampGroup.returnProb
  ring

end CounterexampleGroup

section FourierRepresentation

/-- Fourier evaluation `p ↦ ∑_k p(k) e^{i k θ}` on `MonoidAlgebra ℂ (Multiplicative ℤ)`. -/
noncomputable def evalZ (θ : ℝ) (p : MonoidAlgebra ℂ (Multiplicative ℤ)) : ℂ :=
  p.coeff.sum (fun g c => c * Complex.exp (Complex.I * ((Multiplicative.toAdd g : ℤ) : ℂ) * (θ : ℂ)))

@[simp]
theorem evalZ_zero (θ : ℝ) : evalZ θ 0 = 0 := by simp [evalZ]

@[simp]
theorem evalZ_add (θ : ℝ) (a b : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    evalZ θ (a + b) = evalZ θ a + evalZ θ b := by
  simp only [evalZ, MonoidAlgebra.coeff_add]
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]

@[simp]
theorem evalZ_sub (θ : ℝ) (a b : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    evalZ θ (a - b) = evalZ θ a - evalZ θ b := by
  have h := evalZ_add θ (a - b) b
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

@[simp]
theorem evalZ_smul (θ : ℝ) (r : ℂ) (a : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    evalZ θ (r • a) = r * evalZ θ a := by
  refine monoidAlgebraC_induction (P := fun a => evalZ θ (r • a) = r * evalZ θ a) a ?_ ?_ ?_
  · simp
  · intro u v hu hv; simp [smul_add, mul_add, hu, hv]
  · intro x c
    have hsm : r • MonoidAlgebra.single x c = MonoidAlgebra.single x (r * c) := by
      ext g; simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, mul_ite]
    rw [hsm, evalZ, evalZ, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    ring

@[simp]
theorem evalZ_single (θ : ℝ) (x : Multiplicative ℤ) (c : ℂ) :
    evalZ θ (MonoidAlgebra.single x c) =
      c * Complex.exp (Complex.I * ((Multiplicative.toAdd x : ℤ) : ℂ) * (θ : ℂ)) := by
  simp [evalZ, MonoidAlgebra.coeff_single]

theorem evalZ_one (θ : ℝ) : evalZ θ 1 = 1 := by
  change evalZ θ (MonoidAlgebra.single 1 1) = 1
  simp [evalZ_single]

theorem evalZ_mul (θ : ℝ) (a b : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    evalZ θ (a * b) = evalZ θ a * evalZ θ b := by
  refine monoidAlgebraC_induction (P := fun a => evalZ θ (a * b) = evalZ θ a * evalZ θ b) a ?_ ?_ ?_
  · simp
  · intro u v hu hv; simp [add_mul, hu, hv]
  · intro x r
    refine monoidAlgebraC_induction (P := fun b =>
      evalZ θ (MonoidAlgebra.single x r * b) = evalZ θ (MonoidAlgebra.single x r) * evalZ θ b)
      b ?_ ?_ ?_
    · simp
    · intro u v hu hv; simp [mul_add, hu, hv]
    · intro y c
      rw [MonoidAlgebra.single_mul_single, evalZ_single, evalZ_single, evalZ_single, toAdd_mul]
      have hexp :
          Complex.exp (Complex.I * (((Multiplicative.toAdd x + Multiplicative.toAdd y : ℤ) : ℂ)) *
              (θ : ℂ)) =
            Complex.exp (Complex.I * ((Multiplicative.toAdd x : ℤ) : ℂ) * (θ : ℂ)) *
              Complex.exp (Complex.I * ((Multiplicative.toAdd y : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring

theorem evalZ_pow (θ : ℝ) (a : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    ∀ n : ℕ, evalZ θ (a ^ n) = evalZ θ a ^ n
  | 0 => by simp [evalZ_one]
  | n + 1 => by rw [pow_succ, pow_succ, evalZ_mul, evalZ_pow θ a n]

theorem evalZ_C₂ (θ : ℝ) : evalZ θ C₂ = ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by
  unfold C₂ cZ₀
  rw [evalZ_mul]
  have hc : evalZ θ (((1 / 2 : ℝ) : ℂ) • (zUnit 0 + zUnit 1)) =
      (1 / 2 : ℂ) * (1 + Complex.exp (Complex.I * (θ : ℂ))) := by
    simp [zUnit]
    ring
  have hac : evalZ θ (OMA.S_mo_303786.adj (((1 / 2 : ℝ) : ℂ) • (zUnit 0 + zUnit 1))) =
      (1 / 2 : ℂ) * (1 + Complex.exp (-(Complex.I * (θ : ℂ)))) := by
    rw [adj_smul, adj_add, adj_zUnit, adj_zUnit]
    simp [zUnit]
    ring
  rw [hc, hac]
  have hcos : Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * ((Real.cos θ : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := mul_comm _ _
    rw [h1]
    ring
  have hprod :
      (1 / 2 : ℂ) * (1 + Complex.exp (-(Complex.I * (θ : ℂ)))) *
        ((1 / 2 : ℂ) * (1 + Complex.exp (Complex.I * (θ : ℂ)))) =
      (1 + ((Real.cos θ : ℝ) : ℂ)) / 2 := by
    have hmul1 : Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc (1 / 2 : ℂ) * (1 + Complex.exp (-(Complex.I * (θ : ℂ)))) *
          ((1 / 2 : ℂ) * (1 + Complex.exp (Complex.I * (θ : ℂ))))
        = (1 / 4 : ℂ) * (1 + (Complex.exp (Complex.I * (θ : ℂ)) +
            Complex.exp (-(Complex.I * (θ : ℂ)))) +
            Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ))) := by ring
      _ = (1 / 4 : ℂ) * (1 + 2 * ((Real.cos θ : ℝ) : ℂ) + 1) := by rw [hcos, hmul1]
      _ = (1 + ((Real.cos θ : ℝ) : ℂ)) / 2 := by ring
  rw [hprod]
  have hhalf : (1 + Real.cos θ) / 2 = Real.cos (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  rw [← hhalf]
  push_cast
  rfl

theorem evalZ_S₂_alg (θ : ℝ) : evalZ θ S₂_alg = ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
  unfold S₂_alg sZ₀
  rw [evalZ_mul]
  have hs : evalZ θ (((1 / 2 : ℝ) : ℂ) • (zUnit 0 - zUnit 1)) =
      (1 / 2 : ℂ) * (1 - Complex.exp (Complex.I * (θ : ℂ))) := by
    simp [zUnit]
  have has : evalZ θ (OMA.S_mo_303786.adj (((1 / 2 : ℝ) : ℂ) • (zUnit 0 - zUnit 1))) =
      (1 / 2 : ℂ) * (1 - Complex.exp (-(Complex.I * (θ : ℂ)))) := by
    rw [adj_smul, adj_sub, adj_zUnit, adj_zUnit]
    simp [zUnit]
  rw [hs, has]
  have hcos : Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * ((Real.cos θ : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := mul_comm _ _
    rw [h1]
    ring
  have hprod :
      (1 / 2 : ℂ) * (1 - Complex.exp (-(Complex.I * (θ : ℂ)))) *
        ((1 / 2 : ℂ) * (1 - Complex.exp (Complex.I * (θ : ℂ)))) =
      (1 - ((Real.cos θ : ℝ) : ℂ)) / 2 := by
    have hmul1 : Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc (1 / 2 : ℂ) * (1 - Complex.exp (-(Complex.I * (θ : ℂ)))) *
          ((1 / 2 : ℂ) * (1 - Complex.exp (Complex.I * (θ : ℂ))))
        = (1 / 4 : ℂ) * (1 - (Complex.exp (Complex.I * (θ : ℂ)) +
            Complex.exp (-(Complex.I * (θ : ℂ)))) +
            Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ))) := by ring
      _ = (1 / 4 : ℂ) * (1 - 2 * ((Real.cos θ : ℝ) : ℂ) + 1) := by rw [hcos, hmul1]
      _ = (1 - ((Real.cos θ : ℝ) : ℂ)) / 2 := by ring
  rw [hprod]
  have hhalf : (1 - Real.cos θ) / 2 = Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith
  rw [← hhalf]
  push_cast
  rfl

theorem integral_exp_int_mul (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) / (Complex.I * (k : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * (t : ℂ)) (Complex.I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (k : ℂ))
      have h2 := h1.cexp.div_const (Complex.I * (k : ℂ))
      simpa [mul_div_cancel_right₀ _ hne] using h2
    have hint : IntervalIntegrable
        (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable
        _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

theorem coeff_eq_fourier (p : MonoidAlgebra ℂ (Multiplicative ℤ)) (m : ℤ) :
    p.coeff (Multiplicative.ofAdd m) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          evalZ θ p * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  refine monoidAlgebraC_induction (P := fun p =>
    p.coeff (Multiplicative.ofAdd m) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          evalZ θ p * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) p ?_ ?_ ?_
  · simp
  · intro a b ha hb
    have hcont : ∀ q : MonoidAlgebra ℂ (Multiplicative ℤ),
        IntervalIntegrable
          (fun θ : ℝ => evalZ θ q * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)))
          volume 0 (2 * Real.pi) := by
      intro q
      have hc1 : Continuous (fun θ : ℝ => evalZ θ q) := by
        unfold evalZ Finsupp.sum
        refine continuous_finsetSum _ fun g _ => ?_
        exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
      exact (hc1.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, evalZ_add, add_mul]
    rw [intervalIntegral.integral_add (hcont a) (hcont b), mul_add, ha, hb]
  · intro x c
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, evalZ_single]
    have hmul_exp : ∀ θ : ℝ,
        c * Complex.exp (Complex.I * ((Multiplicative.toAdd x : ℤ) : ℂ) * (θ : ℂ)) *
          Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
        c * Complex.exp (Complex.I * (((Multiplicative.toAdd x - m : ℤ) : ℂ)) * (θ : ℂ)) := by
      intro θ
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [hmul_exp]
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul (Multiplicative.toAdd x - m)]
    by_cases hxm : x = Multiplicative.ofAdd m
    · rw [hxm, toAdd_ofAdd, sub_self, if_pos rfl, if_pos rfl]
      field_simp [h2pi_ne]
    · have hne : Multiplicative.toAdd x - m ≠ 0 := by
        intro h0
        apply hxm
        have h1 : Multiplicative.toAdd x = m := sub_eq_zero.mp h0
        exact Multiplicative.toAdd.injective (by simpa using h1)
      rw [if_neg hxm, if_neg hne, mul_zero, mul_zero]

/-- Real spectral integrand `f_n(θ)` for a pair of active distance sets `(A, B)`. -/
noncomputable def fPair (A B : Set ℕ) (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (Nat.choose n k : ℝ) * Real.cos (θ / 2) ^ (2 * k) * Real.sin (θ / 2) ^ (2 * (n - k)) *
      LampGroup.returnProb A (2 * k) * LampGroup.returnProb B (2 * (n - k))

theorem fPair_continuous (A B : Set ℕ) (n : ℕ) : Continuous (fPair A B n) := by
  unfold fPair
  refine continuous_finsetSum _ fun k _ => ?_
  have h1 : Continuous (fun θ : ℝ => Real.cos (θ / 2) ^ (2 * k)) :=
    (Real.continuous_cos.comp (continuous_id.div_const 2)).pow _
  have h2 : Continuous (fun θ : ℝ => Real.sin (θ / 2) ^ (2 * (n - k))) :=
    (Real.continuous_sin.comp (continuous_id.div_const 2)).pow _
  exact (((continuous_const.mul h1).mul h2).mul continuous_const).mul continuous_const

theorem fPair_nonneg (A B : Set ℕ) (n : ℕ) (θ : ℝ) : 0 ≤ fPair A B n θ := by
  unfold fPair
  refine Finset.sum_nonneg fun k _ => ?_
  have h1 : 0 ≤ Real.cos (θ / 2) ^ (2 * k) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have h2 : 0 ≤ Real.sin (θ / 2) ^ (2 * (n - k)) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) (n - k)
  have h3 := le_of_lt (LampGroup.returnProb_pos (S := A) (2 * k))
  have h4 := le_of_lt (LampGroup.returnProb_pos (S := B) (2 * (n - k)))
  positivity

theorem fPair_pos_zero (A B : Set ℕ) (n : ℕ) : 0 < fPair A B n 0 := by
  unfold fPair
  have hn_mem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hterm :
      (Nat.choose n n : ℝ) * Real.cos (0 / 2) ^ (2 * n) * Real.sin (0 / 2) ^ (2 * (n - n)) *
        LampGroup.returnProb A (2 * n) * LampGroup.returnProb B (2 * (n - n)) ≤
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * Real.cos (0 / 2) ^ (2 * k) * Real.sin (0 / 2) ^ (2 * (n - k)) *
          LampGroup.returnProb A (2 * k) * LampGroup.returnProb B (2 * (n - k)) := by
    refine Finset.single_le_sum (f := fun k =>
      (Nat.choose n k : ℝ) * Real.cos (0 / 2) ^ (2 * k) * Real.sin (0 / 2) ^ (2 * (n - k)) *
        LampGroup.returnProb A (2 * k) * LampGroup.returnProb B (2 * (n - k))) ?_ hn_mem
    intro k _
    have h1 : 0 ≤ Real.cos (0 / 2) ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
    have h2 : 0 ≤ Real.sin (0 / 2) ^ (2 * (n - k)) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) (n - k)
    have h3 := le_of_lt (LampGroup.returnProb_pos (S := A) (2 * k))
    have h4 := le_of_lt (LampGroup.returnProb_pos (S := B) (2 * (n - k)))
    positivity
  have hval :
      (Nat.choose n n : ℝ) * Real.cos (0 / 2) ^ (2 * n) * Real.sin (0 / 2) ^ (2 * (n - n)) *
        LampGroup.returnProb A (2 * n) * LampGroup.returnProb B (2 * (n - n)) =
      LampGroup.returnProb A (2 * n) := by
    have hb0 : LampGroup.returnProb B 0 = 1 := by
      unfold LampGroup.returnProb
      change (MonoidAlgebra.single (1 : LampGroup B) (1 : ℝ)).coeff 1 = 1
      simp [MonoidAlgebra.coeff_single]
    simp [hb0]
  rw [hval] at hterm
  exact lt_of_lt_of_le (LampGroup.returnProb_pos (S := A) (2 * n)) hterm

theorem fPair_integral_pos (A B : Set ℕ) (n : ℕ) :
    0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), fPair A B n θ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  exact intervalIntegral.integral_pos h2pi (fPair_continuous A B n).continuousOn
    (fun θ _ => fPair_nonneg A B n θ)
    ⟨0, Set.left_mem_Icc.mpr (le_of_lt h2pi), fPair_pos_zero A B n⟩

theorem β₀_pow_coeff_one (n : ℕ) :
    (β₀ ^ n).coeff (1, 1, Multiplicative.ofAdd 0) =
      (((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), fPair S₁ S₂ n θ : ℝ) : ℂ) := by
  rw [β₀_pow_coeff n 0]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℂ) *
        (C₂ ^ k * S₂_alg ^ (n - k)).coeff (Multiplicative.ofAdd 0) *
        (LampGroup.returnProb S₁ (2 * k) : ℂ) *
        (LampGroup.returnProb S₂ (2 * (n - k)) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((Nat.choose n k : ℝ) * Real.cos (θ / 2) ^ (2 * k) *
            Real.sin (θ / 2) ^ (2 * (n - k)) *
            LampGroup.returnProb S₁ (2 * k) * LampGroup.returnProb S₂ (2 * (n - k)) : ℝ) : ℂ) := by
    intro k _
    rw [coeff_eq_fourier]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      evalZ_mul, evalZ_pow, evalZ_C₂, evalZ_S₂_alg]
    have hpow : ∀ θ : ℝ,
        ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) ^ k * ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) ^ (n - k) =
          ((Real.cos (θ / 2) ^ (2 * k) * Real.sin (θ / 2) ^ (2 * (n - k)) : ℝ) : ℂ) := by
      intro θ
      push_cast
      rw [pow_mul, pow_mul]
    simp_rw [hpow]
    have hconst_pull :
        ∀ (a : ℂ) (g : ℝ → ℂ),
          a * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ =
            ∫ θ in (0 : ℝ)..(2 * Real.pi), a * g θ :=
      fun a g => (intervalIntegral.integral_const_mul a g).symm
    have hrearr :
        (Nat.choose n k : ℂ) *
          ((1 / (2 * Real.pi : ℂ)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((Real.cos (θ / 2) ^ (2 * k) * Real.sin (θ / 2) ^ (2 * (n - k)) : ℝ) : ℂ)) *
          (LampGroup.returnProb S₁ (2 * k) : ℂ) *
          (LampGroup.returnProb S₂ (2 * (n - k)) : ℂ) =
        (1 / (2 * Real.pi : ℂ)) *
          (((Nat.choose n k : ℂ) * (LampGroup.returnProb S₁ (2 * k) : ℂ) *
            (LampGroup.returnProb S₂ (2 * (n - k)) : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((Real.cos (θ / 2) ^ (2 * k) * Real.sin (θ / 2) ^ (2 * (n - k)) : ℝ) : ℂ)) := by
      ring
    rw [hrearr, hconst_pull]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rw [← intervalIntegral.integral_finsetSum]
  · simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    congr 1
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    unfold fPair
    push_cast
    rfl
  · intro k _
    have hcont : Continuous (fun θ : ℝ =>
        (((Nat.choose n k : ℝ) * Real.cos (θ / 2) ^ (2 * k) *
          Real.sin (θ / 2) ^ (2 * (n - k)) *
          LampGroup.returnProb S₁ (2 * k) * LampGroup.returnProb S₂ (2 * (n - k)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((((continuous_const.mul ((Real.continuous_cos.comp (continuous_id.div_const 2)).pow _)).mul
          ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow _)).mul
          continuous_const).mul continuous_const))
    exact hcont.intervalIntegrable _ _

theorem integral_sin_fPair_zero (n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * fPair S₁ S₂ n θ = 0 := by
  have hsym : ∀ θ : ℝ,
      Real.sin (2 * Real.pi - θ) * fPair S₁ S₂ n (2 * Real.pi - θ) =
        -(Real.sin θ * fPair S₁ S₂ n θ) := by
    intro θ
    have hsin : Real.sin (2 * Real.pi - θ) = -Real.sin θ := by
      rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
    have hf : fPair S₁ S₂ n (2 * Real.pi - θ) = fPair S₁ S₂ n θ := by
      unfold fPair
      refine Finset.sum_congr rfl fun k _ => ?_
      have harg : (2 * Real.pi - θ) / 2 = Real.pi - θ / 2 := by ring
      rw [harg, Real.cos_pi_sub, Real.sin_pi_sub]
      have hsq : (-Real.cos (θ / 2)) ^ (2 * k) = Real.cos (θ / 2) ^ (2 * k) := by
        rw [pow_mul, neg_sq, ← pow_mul]
      rw [hsq]
    rw [hsin, hf]
    ring
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun θ => Real.sin θ * fPair S₁ S₂ n θ) (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  simp only [sub_self, sub_zero] at hcomp
  have hneg :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.sin (2 * Real.pi - θ) * fPair S₁ S₂ n (2 * Real.pi - θ) =
      -(∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * fPair S₁ S₂ n θ) := by
    simp_rw [hsym]
    exact intervalIntegral.integral_neg
  linarith

theorem β₀_pow_coeff_z (n : ℕ) :
    (β₀ ^ n).coeff (1, 1, Multiplicative.ofAdd 1) =
      (((1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * fPair S₁ S₂ n θ : ℝ) : ℂ) := by
  rw [β₀_pow_coeff n 1]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℂ) *
        (C₂ ^ k * S₂_alg ^ (n - k)).coeff (Multiplicative.ofAdd 1) *
        (LampGroup.returnProb S₁ (2 * k) : ℂ) *
        (LampGroup.returnProb S₂ (2 * (n - k)) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((Nat.choose n k : ℝ) * Real.cos (θ / 2) ^ (2 * k) *
            Real.sin (θ / 2) ^ (2 * (n - k)) *
            LampGroup.returnProb S₁ (2 * k) * LampGroup.returnProb S₂ (2 * (n - k)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (θ : ℂ)) := by
    intro k _
    rw [coeff_eq_fourier]
    simp only [Int.cast_one, mul_one, evalZ_mul, evalZ_pow, evalZ_C₂, evalZ_S₂_alg]
    have hpow : ∀ θ : ℝ,
        ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) ^ k * ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) ^ (n - k) =
          ((Real.cos (θ / 2) ^ (2 * k) * Real.sin (θ / 2) ^ (2 * (n - k)) : ℝ) : ℂ) := by
      intro θ
      push_cast
      rw [pow_mul, pow_mul]
    simp_rw [hpow]
    have hrearr :
        (Nat.choose n k : ℂ) *
          ((1 / (2 * Real.pi : ℂ)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((Real.cos (θ / 2) ^ (2 * k) * Real.sin (θ / 2) ^ (2 * (n - k)) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (θ : ℂ))) *
          (LampGroup.returnProb S₁ (2 * k) : ℂ) *
          (LampGroup.returnProb S₂ (2 * (n - k)) : ℂ) =
        (1 / (2 * Real.pi : ℂ)) *
          (((Nat.choose n k : ℂ) * (LampGroup.returnProb S₁ (2 * k) : ℂ) *
            (LampGroup.returnProb S₂ (2 * (n - k)) : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((Real.cos (θ / 2) ^ (2 * k) * Real.sin (θ / 2) ^ (2 * (n - k)) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (θ : ℂ))) := by
      ring
    rw [hrearr, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rw [← intervalIntegral.integral_finsetSum]
  · have hsum_eq : ∀ θ : ℝ,
        (∑ k ∈ Finset.range (n + 1),
          (((Nat.choose n k : ℝ) * Real.cos (θ / 2) ^ (2 * k) *
            Real.sin (θ / 2) ^ (2 * (n - k)) *
            LampGroup.returnProb S₁ (2 * k) * LampGroup.returnProb S₂ (2 * (n - k)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (θ : ℂ))) =
        ((Real.cos θ * fPair S₁ S₂ n θ : ℝ) : ℂ) -
          Complex.I * ((Real.sin θ * fPair S₁ S₂ n θ : ℝ) : ℂ) := by
      intro θ
      rw [← Finset.sum_mul]
      have hf_cast :
          ∑ k ∈ Finset.range (n + 1),
            (((Nat.choose n k : ℝ) * Real.cos (θ / 2) ^ (2 * k) *
              Real.sin (θ / 2) ^ (2 * (n - k)) *
              LampGroup.returnProb S₁ (2 * k) * LampGroup.returnProb S₂ (2 * (n - k)) : ℝ) : ℂ) =
            ((fPair S₁ S₂ n θ : ℝ) : ℂ) := by
        unfold fPair
        push_cast
        rfl
      rw [hf_cast]
      have hexp_euler : Complex.exp (-Complex.I * (θ : ℂ)) =
          ((Real.cos θ : ℝ) : ℂ) - Complex.I * ((Real.sin θ : ℝ) : ℂ) := by
        have h1 : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, Complex.exp_mul_I]
        simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
          Complex.ofReal_sin]
        ring
      rw [hexp_euler]
      push_cast
      ring
    rw [intervalIntegral.integral_congr (fun θ _ => hsum_eq θ)]
    have hc1 : IntervalIntegrable (fun θ : ℝ => ((Real.cos θ * fPair S₁ S₂ n θ : ℝ) : ℂ))
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_ofReal.comp (Real.continuous_cos.mul (fPair_continuous S₁ S₂ n))).intervalIntegrable
        _ _
    have hc2 : IntervalIntegrable
        (fun θ : ℝ => Complex.I * ((Real.sin θ * fPair S₁ S₂ n θ : ℝ) : ℂ))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_sin.mul (fPair_continuous S₁ S₂ n)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      integral_sin_fPair_zero n, Complex.ofReal_zero, mul_zero, sub_zero]
    push_cast
    rfl
  · intro k _
    have hcont : Continuous (fun θ : ℝ =>
        (((Nat.choose n k : ℝ) * Real.cos (θ / 2) ^ (2 * k) *
          Real.sin (θ / 2) ^ (2 * (n - k)) *
          LampGroup.returnProb S₁ (2 * k) * LampGroup.returnProb S₂ (2 * (n - k)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (θ : ℂ))) :=
      (Complex.continuous_ofReal.comp
        (((((continuous_const.mul ((Real.continuous_cos.comp (continuous_id.div_const 2)).pow _)).mul
          ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow _)).mul
          continuous_const).mul continuous_const))).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    exact hcont.intervalIntegrable _ _

/-- Signed Fourier ratio `r_n(A, B) = (∫ cos θ * f_n(θ)) / (∫ f_n(θ))`. -/
noncomputable def signedRatio (A B : Set ℕ) (n : ℕ) : ℝ :=
  (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * fPair A B n θ) /
    (∫ θ in (0 : ℝ)..(2 * Real.pi), fPair A B n θ)

end FourierRepresentation

section EvenStepContinuity

/-- Real-algebra embedding along a group homomorphism `φ : H₁ →* H₂`. -/
noncomputable def embRR {H₁ H₂ : Type*} [Group H₁] [Group H₂] (φ : H₁ →* H₂)
    (f : MonoidAlgebra ℝ H₁) : MonoidAlgebra ℝ H₂ :=
  MonoidAlgebra.ofCoeff (Finsupp.mapDomain φ f.coeff)

theorem embRR_zero {H₁ H₂ : Type*} [Group H₁] [Group H₂] (φ : H₁ →* H₂) : embRR φ 0 = 0 := by
  ext g; simp [embRR]

theorem embRR_add {H₁ H₂ : Type*} [Group H₁] [Group H₂] (φ : H₁ →* H₂)
    (a b : MonoidAlgebra ℝ H₁) : embRR φ (a + b) = embRR φ a + embRR φ b := by
  ext g; simp [embRR, MonoidAlgebra.coeff_add, Finsupp.mapDomain_add]

theorem embRR_single {H₁ H₂ : Type*} [Group H₁] [Group H₂] (φ : H₁ →* H₂) (x : H₁) (r : ℝ) :
    embRR φ (MonoidAlgebra.single x r) = MonoidAlgebra.single (φ x) r := by
  ext g; simp [embRR, MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]

theorem embRR_one {H₁ H₂ : Type*} [Group H₁] [Group H₂] (φ : H₁ →* H₂) : embRR φ 1 = 1 := by
  change embRR φ (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1
  rw [embRR_single, map_one]

theorem embRR_mul {H₁ H₂ : Type*} [Group H₁] [Group H₂] (φ : H₁ →* H₂)
    (a b : MonoidAlgebra ℝ H₁) : embRR φ (a * b) = embRR φ a * embRR φ b := by
  refine monoidAlgebra_induction (P := fun a => embRR φ (a * b) = embRR φ a * embRR φ b) a ?_ ?_ ?_
  · simp [embRR_zero]
  · intro u v hu hv; simp [add_mul, embRR_add, hu, hv]
  · intro x r
    refine monoidAlgebra_induction (P := fun b =>
      embRR φ (MonoidAlgebra.single x r * b) = embRR φ (MonoidAlgebra.single x r) * embRR φ b)
      b ?_ ?_ ?_
    · simp [embRR_zero]
    · intro u v hu hv; simp [mul_add, embRR_add, hu, hv]
    · intro y c
      rw [MonoidAlgebra.single_mul_single, embRR_single, embRR_single, embRR_single,
        MonoidAlgebra.single_mul_single, map_mul]

theorem embRR_pow {H₁ H₂ : Type*} [Group H₁] [Group H₂] (φ : H₁ →* H₂)
    (a : MonoidAlgebra ℝ H₁) : ∀ n : ℕ, embRR φ (a ^ n) = embRR φ a ^ n
  | 0 => by simp [embRR_one]
  | n + 1 => by rw [pow_succ, pow_succ, embRR_mul, embRR_pow φ a n]

theorem rev_embRR {H₁ H₂ : Type*} [Group H₁] [Group H₂] (φ : H₁ →* H₂)
    (a : MonoidAlgebra ℝ H₁) : rev (embRR φ a) = embRR φ (rev a) := by
  refine monoidAlgebra_induction (P := fun a => rev (embRR φ a) = embRR φ (rev a)) a ?_ ?_ ?_
  · simp [embRR_zero]
  · intro u v hu hv; simp [embRR_add, hu, hv]
  · intro x r; rw [embRR_single, rev_single, rev_single, embRR_single, map_inv]

theorem embRR_coeff_sum {H₁ H₂ : Type*} [Group H₁] [Group H₂] (φ : H₁ →* H₂)
    (a : MonoidAlgebra ℝ H₁) :
    (embRR φ a).coeff.sum (fun _ v => v) = a.coeff.sum (fun _ v => v) := by
  refine monoidAlgebra_induction (P := fun a =>
    (embRR φ a).coeff.sum (fun _ v => v) = a.coeff.sum (fun _ v => v)) a ?_ ?_ ?_
  · simp [embRR_zero]
  · intro u v hu hv
    rw [embRR_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hu, hv]
  · intro x r
    rw [embRR_single, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]

/-- Even-step sandwich `0.92 * f_n(2m, θ) ≤ f_n(2m + 2, θ) ≤ f_n(2m, θ)` via Cauchy-Schwarz
on the real product group `LampGroup A × LampGroup B`. -/
theorem fPair_even_step (A B : Set ℕ) (m : ℕ) (θ : ℝ) :
    (92 / 100 : ℝ) * fPair A B (2 * m) θ ≤ fPair A B (2 * m + 2) θ ∧
      fPair A B (2 * m + 2) θ ≤ fPair A B (2 * m) θ := by
  let H := LampGroup A × LampGroup B
  let φ₁ : LampGroup A →* H :=
    { toFun := fun x => (x, 1)
      map_one' := rfl
      map_mul' := fun _ _ => Prod.ext rfl (one_mul 1).symm }
  let φ₂ : LampGroup B →* H :=
    { toFun := fun y => (1, y)
      map_one' := rfl
      map_mul' := fun _ _ => Prod.ext (one_mul 1).symm rfl }
  have hcomm_emb : ∀ (u : MonoidAlgebra ℝ (LampGroup A)) (v : MonoidAlgebra ℝ (LampGroup B)),
      embRR φ₁ u * embRR φ₂ v = embRR φ₂ v * embRR φ₁ u := by
    intro u v
    refine monoidAlgebra_induction (P := fun u =>
      embRR φ₁ u * embRR φ₂ v = embRR φ₂ v * embRR φ₁ u) u ?_ ?_ ?_
    · simp [embRR_zero]
    · intro a b ha hb; simp [embRR_add, add_mul, mul_add, ha, hb]
    · intro x r
      refine monoidAlgebra_induction (P := fun v =>
        embRR φ₁ (MonoidAlgebra.single x r) * embRR φ₂ v =
          embRR φ₂ v * embRR φ₁ (MonoidAlgebra.single x r)) v ?_ ?_ ?_
      · simp [embRR_zero]
      · intro a b ha hb; simp [embRR_add, add_mul, mul_add, ha, hb]
      · intro y c
        rw [embRR_single, embRR_single, MonoidAlgebra.single_mul_single,
          MonoidAlgebra.single_mul_single, mul_comm r c]
        congr 1
        exact Prod.ext (by change x * 1 = 1 * x; simp) (by change 1 * y = y * 1; simp)
  have hcoeff_prod : ∀ (u : MonoidAlgebra ℝ (LampGroup A)) (v : MonoidAlgebra ℝ (LampGroup B))
      (x : LampGroup A) (y : LampGroup B),
      (embRR φ₁ u * embRR φ₂ v).coeff (x, y) = u.coeff x * v.coeff y := by
    intro u v x y
    refine monoidAlgebra_induction (P := fun u =>
      (embRR φ₁ u * embRR φ₂ v).coeff (x, y) = u.coeff x * v.coeff y) u ?_ ?_ ?_
    · simp [embRR_zero]
    · intro a b ha hb; simp [embRR_add, add_mul, ha, hb]
    · intro g₁ r
      refine monoidAlgebra_induction (P := fun v =>
        (embRR φ₁ (MonoidAlgebra.single g₁ r) * embRR φ₂ v).coeff (x, y) =
          (MonoidAlgebra.single g₁ r).coeff x * v.coeff y) v ?_ ?_ ?_
      · simp [embRR_zero]
      · intro a b ha hb; simp [embRR_add, mul_add, ha, hb]
      · intro g₂ c
        rw [embRR_single, embRR_single, MonoidAlgebra.single_mul_single]
        have hmul : φ₁ g₁ * φ₂ g₂ = (g₁, g₂) :=
          Prod.ext (by change g₁ * 1 = g₁; simp) (by change 1 * g₂ = g₂; simp)
        rw [hmul]
        simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hx : g₁ = x <;> by_cases hy : g₂ = y
        · subst hx; subst hy; simp
        · rw [if_neg (fun h => hy (congrArg Prod.snd h)), if_neg hy, mul_zero]
        · rw [if_neg (fun h => hx (congrArg Prod.fst h)), if_neg hx, zero_mul]
        · rw [if_neg (fun h => hx (congrArg Prod.fst h)), if_neg hx, zero_mul]
  let p : ℝ := Real.cos (θ / 2) ^ 2
  let q : ℝ := Real.sin (θ / 2) ^ 2
  have hp_nn : 0 ≤ p := sq_nonneg _
  have hq_nn : 0 ≤ q := sq_nonneg _
  have hpq : p + q = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  let M₁ : MonoidAlgebra ℝ H := embRR φ₁ (LampGroup.walkStep A ^ 2)
  let M₂ : MonoidAlgebra ℝ H := embRR φ₂ (LampGroup.walkStep B ^ 2)
  let opA : MonoidAlgebra ℝ H := p • M₁ + q • M₂
  -- Verify (opA ^ n).coeff 1 = fPair A B n θ.
  have hopA_pow : ∀ n : ℕ, (opA ^ n).coeff 1 = fPair A B n θ := by
    intro n
    have hcomm_pq : Commute (p • M₁) (q • M₂) := by
      change (p • M₁) * (q • M₂) = (q • M₂) * (p • M₁)
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm p q, M₁, M₂, hcomm_emb]
    change ((p • M₁ + q • M₂) ^ n).coeff 1 = fPair A B n θ
    rw [hcomm_pq.add_pow, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    unfold fPair
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_pow, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hnat : (p ^ k * q ^ (n - k)) • (M₁ ^ k * M₂ ^ (n - k)) *
        (Nat.choose n k : MonoidAlgebra ℝ H) =
        ((Nat.choose n k : ℝ) * p ^ k * q ^ (n - k)) • (M₁ ^ k * M₂ ^ (n - k)) := by
      rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      ring
    rw [hnat, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    simp only [M₁, M₂, ← embRR_pow, ← pow_mul]
    change _ * (embRR φ₁ (LampGroup.walkStep A ^ (2 * k)) *
        embRR φ₂ (LampGroup.walkStep B ^ (2 * (n - k)))).coeff (1, 1) = _
    rw [hcoeff_prod]
    simp only [p, q, pow_mul, LampGroup.returnProb]
    ring
  -- opA is symmetric, nonnegative, total mass 1, and opA(1) ≥ 98/100.
  have hrev_opA : rev opA = opA := by
    have hrev_smul : ∀ (c : ℝ) (u : MonoidAlgebra ℝ H), rev (c • u) = c • rev u := by
      intro c u; ext g; simp
    simp only [opA, rev_add, hrev_smul, M₁, M₂, rev_embRR, rev_pow, LampGroup.rev_walkStep]
  have hopA_nn : ∀ h : H, 0 ≤ opA.coeff h := by
    intro h
    have hM1 : 0 ≤ M₁.coeff h := by
      have : M₁.coeff h = (embRR φ₁ (LampGroup.walkStep A ^ 2) * embRR φ₂ 1).coeff h := by
        rw [embRR_one, mul_one]
      rw [this, show h = (h.1, h.2) from rfl, hcoeff_prod]
      exact mul_nonneg (LampGroup.walkStep_pow_coeff_nonneg 2 h.1)
        (by simpa using LampGroup.walkStep_pow_coeff_nonneg (S := B) 0 h.2)
    have hM2 : 0 ≤ M₂.coeff h := by
      have : M₂.coeff h = (embRR φ₁ 1 * embRR φ₂ (LampGroup.walkStep B ^ 2)).coeff h := by
        rw [embRR_one, one_mul]
      rw [this, show h = (h.1, h.2) from rfl, hcoeff_prod]
      exact mul_nonneg (by simpa using LampGroup.walkStep_pow_coeff_nonneg (S := A) 0 h.1)
        (LampGroup.walkStep_pow_coeff_nonneg 2 h.2)
    simp only [opA, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hp_nn hM1) (mul_nonneg hq_nn hM2)
  have hopA_sum : opA.coeff.sum (fun _ v => v) = 1 := by
    have hsmul_sum : ∀ (c : ℝ) (u : MonoidAlgebra ℝ H),
        (c • u).coeff.sum (fun _ v => v) = c * u.coeff.sum (fun _ v => v) := by
      intro c u
      refine monoidAlgebra_induction (P := fun u =>
        (c • u).coeff.sum (fun _ v => v) = c * u.coeff.sum (fun _ v => v)) u ?_ ?_ ?_
      · simp
      · intro a b ha hb
        rw [smul_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ha, hb, mul_add]
      · intro x r
        have hsm : c • MonoidAlgebra.single x r = MonoidAlgebra.single x (c * r) := by
          ext g; simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, mul_ite]
        rw [hsm, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    simp only [opA, MonoidAlgebra.coeff_add]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hsmul_sum, hsmul_sum]
    simp only [M₁, M₂, embRR_coeff_sum, LampGroup.walkStep_pow_coeff_sum, mul_one, hpq]
  have hopA_one : (98 / 100 : ℝ) ≤ opA.coeff 1 := by
    have h1A : (98 / 100 : ℝ) ≤ LampGroup.returnProb A 2 := by
      have := LampGroup.returnProb_ge_pow (S := A) 2
      norm_num at this ⊢
      linarith
    have h1B : (98 / 100 : ℝ) ≤ LampGroup.returnProb B 2 := by
      have := LampGroup.returnProb_ge_pow (S := B) 2
      norm_num at this ⊢
      linarith
    have hM1_1 : M₁.coeff 1 = LampGroup.returnProb A 2 := by
      have : M₁.coeff (1, 1) = (embRR φ₁ (LampGroup.walkStep A ^ 2) * embRR φ₂ 1).coeff (1, 1) := by
        rw [embRR_one, mul_one]
      change M₁.coeff (1, 1) = _
      rw [this, hcoeff_prod]
      have h1_1 : (1 : MonoidAlgebra ℝ (LampGroup B)).coeff 1 = 1 := by
        change (MonoidAlgebra.single (1 : LampGroup B) (1 : ℝ)).coeff 1 = 1
        simp [MonoidAlgebra.coeff_single]
      rw [h1_1, mul_one]; rfl
    have hM2_1 : M₂.coeff 1 = LampGroup.returnProb B 2 := by
      have : M₂.coeff (1, 1) = (embRR φ₁ 1 * embRR φ₂ (LampGroup.walkStep B ^ 2)).coeff (1, 1) := by
        rw [embRR_one, one_mul]
      change M₂.coeff (1, 1) = _
      rw [this, hcoeff_prod]
      have h1_1 : (1 : MonoidAlgebra ℝ (LampGroup A)).coeff 1 = 1 := by
        change (MonoidAlgebra.single (1 : LampGroup A) (1 : ℝ)).coeff 1 = 1
        simp [MonoidAlgebra.coeff_single]
      rw [h1_1, one_mul]; rfl
    simp only [opA, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, hM1_1, hM2_1]
    nlinarith
  -- Set v = opA ^ m; express f(2m), f(2m+1), f(2m+2) as ‖v‖₂², ⟨v*opA, v⟩, ‖v*opA‖₂².
  set v : MonoidAlgebra ℝ H := opA ^ m
  have hrev_v : rev v = v := by rw [rev_pow, hrev_opA]
  have hrev_vA : rev (v * opA) = v * opA := by
    rw [rev_mul, hrev_opA, hrev_v]
    simp only [v, ← pow_succ, ← pow_succ']
  have hv_inv : ∀ x : H, v.coeff x⁻¹ = v.coeff x := fun x => by
    simpa [rev_coeff] using congrArg (fun u => u.coeff x) hrev_v
  have hvA_inv : ∀ x : H, (v * opA).coeff x⁻¹ = (v * opA).coeff x := fun x => by
    simpa [rev_coeff] using congrArg (fun u => u.coeff x) hrev_vA
  have hf2m : fPair A B (2 * m) θ = ∑ x ∈ v.coeff.support, (v.coeff x) ^ 2 := by
    rw [← hopA_pow (2 * m), two_mul, pow_add]
    change (v * v).coeff 1 = _
    rw [coeff_mul_eq_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun x _ => by rw [mul_one, hv_inv, sq]
  have hf2m2 : fPair A B (2 * m + 2) θ = ∑ x ∈ (v * opA).coeff.support, ((v * opA).coeff x) ^ 2 := by
    rw [← hopA_pow (2 * m + 2)]
    have hpow : opA ^ (2 * m + 2) = (v * opA) * (v * opA) := by
      simp only [v]
      rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, pow_add, pow_succ]
    rw [hpow, coeff_mul_eq_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun x _ => by rw [mul_one, hvA_inv, sq]
  have hf2m1 : fPair A B (2 * m + 1) θ = ∑ x ∈ (v * opA).coeff.support, (v * opA).coeff x * v.coeff x := by
    rw [← hopA_pow (2 * m + 1)]
    have hpow : opA ^ (2 * m + 1) = (v * opA) * v := by
      simp only [v]
      rw [show 2 * m + 1 = (m + 1) + m by omega, pow_add, pow_succ]
    rw [hpow, coeff_mul_eq_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun x _ => by rw [mul_one, hv_inv]
  -- Upper bound: ‖v * opA‖₂² ≤ ‖v‖₂².
  have hshift_l2_le : ∀ (T : Finset H) (y : H),
      ∑ x ∈ T, (v.coeff (y⁻¹ * x)) ^ 2 ≤ ∑ z ∈ v.coeff.support, (v.coeff z) ^ 2 := by
    intro T y
    have himg : ∑ x ∈ T, (v.coeff (y⁻¹ * x)) ^ 2 =
        ∑ z ∈ T.image (fun x => y⁻¹ * x), (v.coeff z) ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ h => mul_left_cancel h)]
    rw [himg]
    have hinter : ∑ z ∈ T.image (fun x => y⁻¹ * x), (v.coeff z) ^ 2 =
        ∑ z ∈ T.image (fun x => y⁻¹ * x) ∩ v.coeff.support, (v.coeff z) ^ 2 := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun z hz hni => ?_
      have hns : z ∉ v.coeff.support := fun hs => hni (Finset.mem_inter.mpr ⟨hz, hs⟩)
      simp [Finsupp.notMem_support_iff.mp hns]
    rw [hinter]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun _ _ _ => sq_nonneg _)
  have hcomm_vA : v * opA = opA * v := by simp only [v, ← pow_succ, ← pow_succ']
  have hopA_sum' : ∑ y ∈ opA.coeff.support, opA.coeff y = 1 := by
    simpa [Finsupp.sum] using hopA_sum
  have hupper : fPair A B (2 * m + 2) θ ≤ fPair A B (2 * m) θ := by
    rw [hf2m2, hf2m]
    let U := (v * opA).coeff.support
    have hpoint : ∀ x ∈ U, ((v * opA).coeff x) ^ 2 ≤
        ∑ y ∈ opA.coeff.support, opA.coeff y * (v.coeff (y⁻¹ * x)) ^ 2 := by
      intro x _
      have hvAx : (v * opA).coeff x =
          ∑ y ∈ opA.coeff.support,
            Real.sqrt (opA.coeff y) * (Real.sqrt (opA.coeff y) * v.coeff (y⁻¹ * x)) := by
        rw [hcomm_vA, coeff_mul_eq_sum, Finsupp.sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hopA_nn y)]
      rw [hvAx]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq opA.coeff.support
        (fun y => Real.sqrt (opA.coeff y))
        (fun y => Real.sqrt (opA.coeff y) * v.coeff (y⁻¹ * x))
      have h1 : ∑ y ∈ opA.coeff.support, (Real.sqrt (opA.coeff y)) ^ 2 = 1 := by
        calc ∑ y ∈ opA.coeff.support, (Real.sqrt (opA.coeff y)) ^ 2
            = ∑ y ∈ opA.coeff.support, opA.coeff y :=
              Finset.sum_congr rfl fun y _ => Real.sq_sqrt (hopA_nn y)
          _ = 1 := hopA_sum'
      have h2 : ∑ y ∈ opA.coeff.support, (Real.sqrt (opA.coeff y) * v.coeff (y⁻¹ * x)) ^ 2 =
          ∑ y ∈ opA.coeff.support, opA.coeff y * (v.coeff (y⁻¹ * x)) ^ 2 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_pow, Real.sq_sqrt (hopA_nn y)]
      rw [h1, one_mul, h2] at hcs
      exact hcs
    calc ∑ x ∈ U, ((v * opA).coeff x) ^ 2
        ≤ ∑ x ∈ U, ∑ y ∈ opA.coeff.support, opA.coeff y * (v.coeff (y⁻¹ * x)) ^ 2 :=
          Finset.sum_le_sum hpoint
      _ = ∑ y ∈ opA.coeff.support, opA.coeff y * ∑ x ∈ U, (v.coeff (y⁻¹ * x)) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum ..).symm
      _ ≤ ∑ y ∈ opA.coeff.support, opA.coeff y * ∑ z ∈ v.coeff.support, (v.coeff z) ^ 2 := by
          refine Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hshift_l2_le U y) (hopA_nn y)
      _ = ∑ z ∈ v.coeff.support, (v.coeff z) ^ 2 := by
          rw [← Finset.sum_mul, hopA_sum', one_mul]
  -- Lower bound: (96/100) ‖v‖₂² ≤ ⟨v * opA, v⟩ and Cauchy-Schwarz.
  have hlower : (92 / 100 : ℝ) * fPair A B (2 * m) θ ≤ fPair A B (2 * m + 2) θ := by
    have h1_mem : (1 : H) ∈ opA.coeff.support := by
      rw [Finsupp.mem_support_iff]; linarith
    have hinner_ge : (96 / 100 : ℝ) * fPair A B (2 * m) θ ≤ fPair A B (2 * m + 1) θ := by
      have hf2m1_alt : fPair A B (2 * m + 1) θ =
          ∑ y ∈ opA.coeff.support, opA.coeff y *
            ∑ x ∈ v.coeff.support, v.coeff x * v.coeff (y⁻¹ * x) := by
        rw [← hopA_pow (2 * m + 1)]
        have hpow : opA ^ (2 * m + 1) = v * (opA * v) := by
          simp only [v]
          rw [show 2 * m + 1 = m + (1 + m) by omega, pow_add, pow_add, pow_one]
        rw [hpow, coeff_mul_eq_sum, Finsupp.sum]
        have hterm : ∀ x ∈ v.coeff.support,
            v.coeff x * (opA * v).coeff (x⁻¹ * 1) =
              ∑ y ∈ opA.coeff.support, opA.coeff y * (v.coeff x * v.coeff (y⁻¹ * x)) := by
          intro x _
          rw [mul_one, ← hcomm_vA, hvA_inv, hcomm_vA, coeff_mul_eq_sum, Finsupp.sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum ..).symm
      rw [hf2m1_alt, hf2m]
      set N2 := ∑ x ∈ v.coeff.support, (v.coeff x) ^ 2
      have hN2_nn : 0 ≤ N2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hy_ge : ∀ y ∈ opA.coeff.support, -N2 ≤ ∑ x ∈ v.coeff.support, v.coeff x * v.coeff (y⁻¹ * x) := by
        intro y _
        have h1 : -(1 / 2 : ℝ) * ∑ x ∈ v.coeff.support, ((v.coeff x) ^ 2 + (v.coeff (y⁻¹ * x)) ^ 2) ≤
            ∑ x ∈ v.coeff.support, v.coeff x * v.coeff (y⁻¹ * x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => by
            nlinarith [sq_nonneg (v.coeff x + v.coeff (y⁻¹ * x))]
        have h2 : ∑ x ∈ v.coeff.support, ((v.coeff x) ^ 2 + (v.coeff (y⁻¹ * x)) ^ 2) ≤ 2 * N2 := by
          rw [Finset.sum_add_distrib]
          linarith [hshift_l2_le v.coeff.support y]
        linarith
      rw [← Finset.add_sum_erase _ _ h1_mem]
      have h1_term : opA.coeff 1 * ∑ x ∈ v.coeff.support, v.coeff x * v.coeff (1⁻¹ * x) =
          opA.coeff 1 * N2 := by
        congr 1
        refine Finset.sum_congr rfl fun x _ => by simp [sq]
      have hrest_ge : -(∑ y ∈ opA.coeff.support.erase 1, opA.coeff y) * N2 ≤
          ∑ y ∈ opA.coeff.support.erase 1, opA.coeff y *
            ∑ x ∈ v.coeff.support, v.coeff x * v.coeff (y⁻¹ * x) := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun y hy => ?_
        have hy_mem : y ∈ opA.coeff.support := Finset.mem_of_mem_erase hy
        have := mul_le_mul_of_nonneg_left (hy_ge y hy_mem) (hopA_nn y)
        linarith
      have herase_sum : ∑ y ∈ opA.coeff.support.erase 1, opA.coeff y = 1 - opA.coeff 1 := by
        have := Finset.add_sum_erase _ (fun y => opA.coeff y) h1_mem
        linarith
      rw [h1_term]
      rw [herase_sum] at hrest_ge
      nlinarith
    have hcs_step : (fPair A B (2 * m + 1) θ) ^ 2 ≤
        fPair A B (2 * m + 2) θ * fPair A B (2 * m) θ := by
      rw [hf2m1, hf2m2, hf2m]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (v * opA).coeff.support
        (fun x => (v * opA).coeff x) (fun x => v.coeff x)
      have hv_sub : ∑ x ∈ (v * opA).coeff.support, (v.coeff x) ^ 2 ≤
          ∑ x ∈ v.coeff.support, (v.coeff x) ^ 2 := by
        simpa using hshift_l2_le (v * opA).coeff.support 1
      exact le_trans hcs (mul_le_mul_of_nonneg_left hv_sub (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hf2m_nn : 0 ≤ fPair A B (2 * m) θ := fPair_nonneg A B (2 * m) θ
    have hf2m2_nn : 0 ≤ fPair A B (2 * m + 2) θ := fPair_nonneg A B (2 * m + 2) θ
    by_cases h0 : fPair A B (2 * m) θ = 0
    · rw [h0, mul_zero]; exact hf2m2_nn
    · have hf2m_pos : 0 < fPair A B (2 * m) θ := lt_of_le_of_ne hf2m_nn (Ne.symm h0)
      have hsq_ge : ((96 / 100 : ℝ) * fPair A B (2 * m) θ) ^ 2 ≤ (fPair A B (2 * m + 1) θ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinner_ge 2
      nlinarith
  exact ⟨hlower, hupper⟩

/-- Even-step continuity of the signed Fourier ratio: `|r_{2m+2} - r_{2m}| < 1 / 5`. -/
theorem signedRatio_even_step (A B : Set ℕ) (m : ℕ) :
    |signedRatio A B (2 * m + 2) - signedRatio A B (2 * m)| < 1 / 5 := by
  unfold signedRatio
  set I₀ := ∫ θ in (0 : ℝ)..(2 * Real.pi), fPair A B (2 * m) θ
  set I₁ := ∫ θ in (0 : ℝ)..(2 * Real.pi), fPair A B (2 * m + 2) θ
  set J₀ := ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * fPair A B (2 * m) θ
  set J₁ := ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * fPair A B (2 * m + 2) θ
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hI0_pos : 0 < I₀ := fPair_integral_pos A B (2 * m)
  have hI1_pos : 0 < I₁ := fPair_integral_pos A B (2 * m + 2)
  have hc0 : IntervalIntegrable (fPair A B (2 * m)) volume 0 (2 * Real.pi) :=
    (fPair_continuous A B (2 * m)).intervalIntegrable _ _
  have hc1 : IntervalIntegrable (fPair A B (2 * m + 2)) volume 0 (2 * Real.pi) :=
    (fPair_continuous A B (2 * m + 2)).intervalIntegrable _ _
  have hcc0 : IntervalIntegrable (fun θ => Real.cos θ * fPair A B (2 * m) θ) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.mul (fPair_continuous A B (2 * m))).intervalIntegrable _ _
  have hcc1 : IntervalIntegrable (fun θ => Real.cos θ * fPair A B (2 * m + 2) θ) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.mul (fPair_continuous A B (2 * m + 2))).intervalIntegrable _ _
  have hI1_ge : (92 / 100 : ℝ) * I₀ ≤ I₁ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on h2pi (hc0.const_mul _) hc1
      fun θ _ => (fPair_even_step A B m θ).1
  have hI1_le : I₁ ≤ I₀ :=
    intervalIntegral.integral_mono_on h2pi hc1 hc0 fun θ _ => (fPair_even_step A B m θ).2
  have hJ0_abs : |J₀| ≤ I₀ := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi
      (f := fun θ => Real.cos θ * fPair A B (2 * m) θ)
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ * fPair A B (2 * m) θ| ≤ I₀ := by
      refine intervalIntegral.integral_mono_on h2pi (hcc0.abs) hc0 fun θ _ => ?_
      rw [abs_mul, abs_of_nonneg (fPair_nonneg A B (2 * m) θ)]
      nlinarith [Real.abs_cos_le_one θ, fPair_nonneg A B (2 * m) θ]
    exact le_trans h1 h2
  have hJdiff : |J₁ - J₀| ≤ (8 / 100 : ℝ) * I₀ := by
    have hsub_int : J₁ - J₀ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.cos θ * (fPair A B (2 * m + 2) θ - fPair A B (2 * m) θ) := by
      rw [← intervalIntegral.integral_sub hcc1 hcc0]
      refine intervalIntegral.integral_congr fun θ _ => by ring
    rw [hsub_int]
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi
      (f := fun θ => Real.cos θ * (fPair A B (2 * m + 2) θ - fPair A B (2 * m) θ))
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        |Real.cos θ * (fPair A B (2 * m + 2) θ - fPair A B (2 * m) θ)| ≤
        (8 / 100 : ℝ) * I₀ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on h2pi
        ((Real.continuous_cos.mul ((fPair_continuous A B (2 * m + 2)).sub
          (fPair_continuous A B (2 * m)))).abs.intervalIntegrable _ _)
        (hc0.const_mul _) fun θ _ => ?_
      have hstep := fPair_even_step A B m θ
      have habs_diff : |fPair A B (2 * m + 2) θ - fPair A B (2 * m) θ| ≤
          (8 / 100 : ℝ) * fPair A B (2 * m) θ := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      rw [abs_mul]
      calc |Real.cos θ| * |fPair A B (2 * m + 2) θ - fPair A B (2 * m) θ|
          ≤ 1 * ((8 / 100 : ℝ) * fPair A B (2 * m) θ) :=
            mul_le_mul (Real.abs_cos_le_one θ) habs_diff (abs_nonneg _) zero_le_one
        _ = (8 / 100 : ℝ) * fPair A B (2 * m) θ := one_mul _
    exact le_trans h1 h2
  have hsplit : J₁ / I₁ - J₀ / I₀ = (J₁ - J₀) / I₁ + J₀ * (I₀ - I₁) / (I₀ * I₁) := by
    field_simp
    ring
  rw [hsplit]
  have htri := abs_add_le ((J₁ - J₀) / I₁) (J₀ * (I₀ - I₁) / (I₀ * I₁))
  have ht1 : |(J₁ - J₀) / I₁| ≤ (8 / 100 : ℝ) * I₀ / ((92 / 100 : ℝ) * I₀) := by
    rw [abs_div, abs_of_pos hI1_pos]
    exact div_le_div₀ (by positivity) hJdiff (by positivity) hI1_ge
  have ht2 : |J₀ * (I₀ - I₁) / (I₀ * I₁)| ≤ (8 / 100 : ℝ) * I₀ / ((92 / 100 : ℝ) * I₀) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hI0_pos hI1_pos),
      show |I₀ - I₁| = I₀ - I₁ from abs_of_nonneg (sub_nonneg.mpr hI1_le)]
    have hnum : |J₀| * (I₀ - I₁) ≤ I₀ * ((8 / 100 : ℝ) * I₀) :=
      mul_le_mul hJ0_abs (by linarith) (by linarith) (le_of_lt hI0_pos)
    have hden : I₀ * ((92 / 100 : ℝ) * I₀) ≤ I₀ * I₁ :=
      mul_le_mul_of_nonneg_left hI1_ge (le_of_lt hI0_pos)
    have hle := div_le_div₀ (by positivity) hnum (by positivity) hden
    have hcan : I₀ * ((8 / 100 : ℝ) * I₀) / (I₀ * ((92 / 100 : ℝ) * I₀)) =
        (8 / 100 : ℝ) * I₀ / ((92 / 100 : ℝ) * I₀) := by
      field_simp
    linarith
  have hval : (8 / 100 : ℝ) * I₀ / ((92 / 100 : ℝ) * I₀) = 2 / 23 := by
    field_simp
    norm_num
  linarith

end EvenStepContinuity

section Oscillation

/-- Swap symmetry `signedRatio A B n = -signedRatio B A n` via `θ ↦ θ + π`. -/
theorem signedRatio_swap (A B : Set ℕ) (n : ℕ) :
    signedRatio A B n = -signedRatio B A n := by
  have hf_shift : ∀ θ : ℝ, fPair A B n (θ + Real.pi) = fPair B A n θ := by
    intro θ
    unfold fPair
    rw [← Finset.sum_range_reflect]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n - (n - k) = k := Nat.sub_sub_self hkn
    have hchoose : Nat.choose n (n - k) = Nat.choose n k := Nat.choose_symm hkn
    have harg : (θ + Real.pi) / 2 = θ / 2 + Real.pi / 2 := by ring
    rw [harg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, hchoose, hsub]
    have hneg : (-Real.sin (θ / 2)) ^ (2 * (n - k)) = Real.sin (θ / 2) ^ (2 * (n - k)) := by
      rw [pow_mul, neg_sq, ← pow_mul]
    rw [hneg]
    ring
  have hf_per : Function.Periodic (fPair A B n) (2 * Real.pi) := by
    intro θ
    unfold fPair
    refine Finset.sum_congr rfl fun k _ => ?_
    have harg : (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi := by ring
    rw [harg, Real.cos_add_pi, Real.sin_add_pi]
    have h1 : (-Real.cos (θ / 2)) ^ (2 * k) = Real.cos (θ / 2) ^ (2 * k) := by
      rw [pow_mul, neg_sq, ← pow_mul]
    have h2 : (-Real.sin (θ / 2)) ^ (2 * (n - k)) = Real.sin (θ / 2) ^ (2 * (n - k)) := by
      rw [pow_mul, neg_sq, ← pow_mul]
    rw [h1, h2]
  have hcf_per : Function.Periodic (fun θ => Real.cos θ * fPair A B n θ) (2 * Real.pi) := by
    intro θ
    simp [Real.cos_add_two_pi, hf_per θ]
  have hden_eq :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), fPair B A n θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), fPair A B n θ := by
    have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), fPair B A n θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), fPair A B n (θ + Real.pi) :=
      intervalIntegral.integral_congr fun θ _ => (hf_shift θ).symm
    rw [h1, intervalIntegral.integral_comp_add_right (fPair A B n) Real.pi]
    have hper := hf_per.intervalIntegral_add_eq (t := Real.pi) (s := 0)
    simpa [zero_add, add_comm] using hper
  have hnum_eq :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * fPair B A n θ =
        -(∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * fPair A B n θ) := by
    have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * fPair B A n θ =
        -(∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ + Real.pi) * fPair A B n (θ + Real.pi)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [Real.cos_add_pi, hf_shift θ]
      ring
    rw [h1, intervalIntegral.integral_comp_add_right
      (fun θ => Real.cos θ * fPair A B n θ) Real.pi]
    congr 1
    have hper := hcf_per.intervalIntegral_add_eq (t := Real.pi) (s := 0)
    simpa [zero_add, add_comm] using hper
  unfold signedRatio
  rw [hnum_eq, hden_eq, neg_div, neg_neg]

/-- Rational Chernoff bound for the binomial lower tail `j < n / 64` when `1 / 16 ≤ q ≤ 1`. -/
theorem binomial_lower_tail {q : ℝ} (hq_lo : 1 / 16 ≤ q) (hq_hi : q ≤ 1) (n : ℕ) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j < n / 64),
        (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) ≤
      (1 / 2 : ℝ) ^ (n / 64) := by
  have hq_nn : 0 ≤ q := by linarith
  have h1q_nn : 0 ≤ 1 - q := by linarith
  have hterm : ∀ j ∈ (Finset.range (n + 1)).filter (fun j => j < n / 64),
      (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) ≤
        (2 : ℝ) ^ (n / 64) * ((Nat.choose n j : ℝ) * (q / 2) ^ j * (1 - q) ^ (n - j)) := by
    intro j hj
    have hjlt : j < n / 64 := (Finset.mem_filter.mp hj).2
    have hpow2 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (n / 64) :=
      pow_le_pow_right₀ (by norm_num) (le_of_lt hjlt)
    have hrew : (2 : ℝ) ^ (n / 64) * ((Nat.choose n j : ℝ) * (q / 2) ^ j * (1 - q) ^ (n - j)) =
        ((2 : ℝ) ^ (n / 64) / (2 : ℝ) ^ j) *
          ((Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j)) := by
      rw [div_pow]
      ring
    rw [hrew]
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n / 64) / (2 : ℝ) ^ j := by
      rw [one_le_div (by positivity)]
      exact hpow2
    have hnn : 0 ≤ (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) := by positivity
    nlinarith
  have hfull :
      ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℝ) * (q / 2) ^ j * (1 - q) ^ (n - j) =
        (1 - q / 2) ^ n := by
    rw [show (1 - q / 2 : ℝ) = (q / 2) + (1 - q) by ring, add_pow]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hbase : 1 - q / 2 ≤ 31 / 32 := by linarith
  have h31 : (2 : ℝ) * (31 / 32 : ℝ) ^ 64 ≤ 1 / 2 := by norm_num
  have hmod : n = 64 * (n / 64) + n % 64 := (Nat.div_add_mod n 64).symm
  calc ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j < n / 64),
          (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j)
      ≤ ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j < n / 64),
          (2 : ℝ) ^ (n / 64) * ((Nat.choose n j : ℝ) * (q / 2) ^ j * (1 - q) ^ (n - j)) :=
        Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ (n / 64) *
          ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j < n / 64),
            (Nat.choose n j : ℝ) * (q / 2) ^ j * (1 - q) ^ (n - j) := (Finset.mul_sum ..).symm
    _ ≤ (2 : ℝ) ^ (n / 64) *
          ∑ j ∈ Finset.range (n + 1),
            (Nat.choose n j : ℝ) * (q / 2) ^ j * (1 - q) ^ (n - j) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = (2 : ℝ) ^ (n / 64) * (1 - q / 2) ^ n := by rw [hfull]
    _ ≤ (2 : ℝ) ^ (n / 64) * (31 / 32 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hbase n) (by positivity)
    _ ≤ (2 : ℝ) ^ (n / 64) * ((31 / 32 : ℝ) ^ 64) ^ (n / 64) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        conv_lhs => rw [hmod]
        rw [pow_add, pow_mul]
        have hrem : (31 / 32 : ℝ) ^ (n % 64) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (31 / 32) ^ 64) (n / 64)]
    _ = ((2 : ℝ) * (31 / 32 : ℝ) ^ 64) ^ (n / 64) := (mul_pow _ _ _).symm
    _ ≤ (1 / 2 : ℝ) ^ (n / 64) := pow_le_pow_left₀ (by positivity) h31 _

/-- Pointwise upper bound on `fPair S_a S_b n θ` away from `θ = 0` (`θ ∈ [π/6, 2π - π/6]`). -/
theorem fPair_bad_pointwise (S_a S_b : Set ℕ) {L₁ L₂ : ℕ}
    (hL₁ : 1 ≤ L₁) (hL₂ : 100 ≤ L₂) (h4 : 4 * L₁ + 4 ≤ L₂)
    (hinc : ∀ d, L₁ < d → d ≤ L₂ → d ∈ S_b) (n : ℕ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (Real.pi / 6) (2 * Real.pi - Real.pi / 6)) :
    fPair S_a S_b n θ ≤
      (1 / 2 : ℝ) ^ (n / 64) +
      4 * Real.exp ((L₁ : ℝ) ^ 2 + 1 - Real.sqrt (((n / 64 : ℕ) : ℝ) / 1000000000)) +
      4 * Real.exp (-Real.log 2 * (L₂ : ℝ) ^ 2 / 100) := by
  set q : ℝ := Real.sin (θ / 2) ^ 2
  have hq_hi : q ≤ 1 := by
    have habs : |Real.sin (θ / 2)| ≤ |(1 : ℝ)| := by simpa using Real.abs_sin_le_one (θ / 2)
    simpa [q, sq_abs] using sq_le_sq.mpr habs
  have hq_lo : 1 / 16 ≤ q := by
    have hsin_ge : 1 / 4 ≤ Real.sin (θ / 2) := by
      have hpi12 : Real.pi / 12 ≤ θ / 2 := by linarith [hθ.1]
      have h11pi12 : θ / 2 ≤ Real.pi - Real.pi / 12 := by linarith [hθ.2]
      have hsin_pi12 : 1 / 4 ≤ Real.sin (Real.pi / 12) := by
        have h2 := Real.sin_two_mul (Real.pi / 12)
        rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.sin_pi_div_six] at h2
        have hcos_le : Real.cos (Real.pi / 12) ≤ 1 := Real.cos_le_one _
        have hsin_nn : 0 ≤ Real.sin (Real.pi / 12) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        nlinarith
      by_cases hmid : θ / 2 ≤ Real.pi / 2
      · exact le_trans hsin_pi12 (Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) hmid hpi12)
      · have hsym : Real.sin (θ / 2) = Real.sin (Real.pi - θ / 2) := (Real.sin_pi_sub _).symm
        rw [hsym]
        exact le_trans hsin_pi12 (Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) (by linarith) (by linarith))
    have hsq := pow_le_pow_left₀ (by norm_num) hsin_ge 2
    norm_num at hsq
    exact hsq
  have h1q : Real.cos (θ / 2) ^ 2 = 1 - q := by linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hq_nn : 0 ≤ q := by linarith
  have h1q_nn : 0 ≤ 1 - q := by linarith
  have hf_rew : fPair S_a S_b n θ =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) *
          LampGroup.returnProb S_a (2 * (n - j)) * LampGroup.returnProb S_b (2 * j) := by
    unfold fPair
    rw [← Finset.sum_range_reflect]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.sub_sub_self hjn, Nat.choose_symm hjn, pow_mul, pow_mul, h1q]
    ring
  rw [hf_rew]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun j => j < n / 64)]
  have hpart1 :
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j < n / 64),
        (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) *
          LampGroup.returnProb S_a (2 * (n - j)) * LampGroup.returnProb S_b (2 * j) ≤
      (1 / 2 : ℝ) ^ (n / 64) := by
    refine le_trans ?_ (binomial_lower_tail hq_lo hq_hi n)
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := LampGroup.returnProb_le_one (S := S_a) (2 * (n - j))
    have h2 := LampGroup.returnProb_le_one (S := S_b) (2 * j)
    have h3 := le_of_lt (LampGroup.returnProb_pos (S := S_a) (2 * (n - j)))
    have h4 := le_of_lt (LampGroup.returnProb_pos (S := S_b) (2 * j))
    have hnn : 0 ≤ (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) := by positivity
    calc (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) *
          LampGroup.returnProb S_a (2 * (n - j)) * LampGroup.returnProb S_b (2 * j)
        ≤ (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hnn) h2 h4 (mul_nonneg hnn zero_le_one)
      _ = (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) := by ring
  set U_up : ℝ := 4 * Real.exp ((L₁ : ℝ) ^ 2 + 1 - Real.sqrt (((n / 64 : ℕ) : ℝ) / 1000000000)) +
    4 * Real.exp (-Real.log 2 * (L₂ : ℝ) ^ 2 / 100)
  have hU_nn : 0 ≤ U_up := by positivity
  have hpart2 :
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j => ¬ j < n / 64),
        (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) *
          LampGroup.returnProb S_a (2 * (n - j)) * LampGroup.returnProb S_b (2 * j) ≤
      U_up := by
    have hterm_le : ∀ j ∈ (Finset.range (n + 1)).filter (fun j => ¬ j < n / 64),
        (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) *
          LampGroup.returnProb S_a (2 * (n - j)) * LampGroup.returnProb S_b (2 * j) ≤
        ((Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j)) * U_up := by
      intro j hj
      have hjge : n / 64 ≤ j := not_lt.mp (Finset.mem_filter.mp hj).2
      have hp_b : LampGroup.returnProb S_b (2 * j) ≤ U_up :=
        le_trans (LampGroup.returnProb_even_mono hjge)
          (LampGroup.returnProb_upper hL₁ hL₂ h4 hinc (n / 64))
      have h1 := LampGroup.returnProb_le_one (S := S_a) (2 * (n - j))
      have h4' := le_of_lt (LampGroup.returnProb_pos (S := S_b) (2 * j))
      have hnn : 0 ≤ (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) := by positivity
      calc (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) *
            LampGroup.returnProb S_a (2 * (n - j)) * LampGroup.returnProb S_b (2 * j)
          ≤ (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) * 1 * U_up :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hnn) hp_b h4' (mul_nonneg hnn zero_le_one)
        _ = ((Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j)) * U_up := by ring
    have hsum_bin : ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) = 1 := by
      have h := add_pow q (1 - q) n
      rw [add_sub_cancel, one_pow] at h
      calc ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j)
          = ∑ j ∈ Finset.range (n + 1), q ^ j * (1 - q) ^ (n - j) * (Nat.choose n j : ℝ) :=
            Finset.sum_congr rfl fun j _ => by ring
        _ = 1 := h.symm
    calc ∑ j ∈ (Finset.range (n + 1)).filter (fun j => ¬ j < n / 64),
          (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) *
            LampGroup.returnProb S_a (2 * (n - j)) * LampGroup.returnProb S_b (2 * j)
        ≤ ∑ j ∈ (Finset.range (n + 1)).filter (fun j => ¬ j < n / 64),
            ((Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j)) * U_up :=
          Finset.sum_le_sum hterm_le
      _ = (∑ j ∈ (Finset.range (n + 1)).filter (fun j => ¬ j < n / 64),
            (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j)) * U_up := (Finset.sum_mul ..).symm
      _ ≤ (∑ j ∈ Finset.range (n + 1),
            (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j)) * U_up := by
          refine mul_le_mul_of_nonneg_right ?_ hU_nn
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = U_up := by rw [hsum_bin, one_mul]
  linarith

/-- Lower bound on the good-region integral `∫_0^(π/6) f + ∫_(2π - π/6)^(2π) f` under a gap. -/
theorem Igood_ge_of_gap (S_a S_b : Set ℕ) {A : ℕ}
    (hA : 2 ^ 64 ≤ A) (hA_even : 2 ∣ A)
    (hgap : ∀ d, A < d → d ≤ A ^ 4 → d ∉ S_a) :
    Real.exp (-(160 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) ≤
      (∫ θ in (0 : ℝ)..(Real.pi / 6), fPair S_a S_b ((A ^ 4 / 2) ^ 3) θ) +
      (∫ θ in (2 * Real.pi - Real.pi / 6)..(2 * Real.pi),
        fPair S_a S_b ((A ^ 4 / 2) ^ 3) θ) := by
  set Lbox : ℕ := A ^ 4 / 2
  set n : ℕ := Lbox ^ 3
  have hA4_even : 2 ∣ A ^ 4 := by
    rcases hA_even with ⟨r, hr⟩
    exact ⟨8 * r ^ 4, by rw [hr]; ring⟩
  have h2Lbox : 2 * Lbox = A ^ 4 := Nat.mul_div_cancel' hA4_even
  have hA_r : (2 : ℝ) ^ 64 ≤ (A : ℝ) := by exact_mod_cast hA
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith [show (0 : ℝ) < (2 : ℝ) ^ 64 by norm_num]
  have hsqrtA_ge : (2 : ℝ) ^ 32 ≤ Real.sqrt (A : ℝ) := by
    have hsq : ((2 : ℝ) ^ 32) ^ 2 ≤ (A : ℝ) := by norm_num at hA_r ⊢; linarith
    calc (2 : ℝ) ^ 32 = Real.sqrt (((2 : ℝ) ^ 32) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (A : ℝ) := Real.sqrt_le_sqrt hsq
  have hLbox_r : (Lbox : ℝ) = (A : ℝ) ^ 4 / 2 := by
    have : (2 : ℝ) * (Lbox : ℝ) = (A : ℝ) ^ 4 := by exact_mod_cast h2Lbox
    linarith
  have hn_r : (n : ℝ) = (A : ℝ) ^ 12 / 8 := by
    have : (n : ℝ) = (Lbox : ℝ) ^ 3 := by exact_mod_cast rfl
    rw [this, hLbox_r]
    ring
  have hLbox_ge10 : 10 ≤ Lbox := by
    have h1 : 20 ≤ A ^ 4 := by
      have : 20 ≤ A := le_trans (by norm_num) hA
      calc 20 ≤ A := this
        _ = A ^ 1 := (pow_one A).symm
        _ ≤ A ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hLbox_le_n : Lbox ≤ n := by
    calc Lbox = Lbox ^ 1 := (pow_one Lbox).symm
      _ ≤ Lbox ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hA_ge1 : 1 ≤ A := le_trans (by norm_num) hA
  have hp_low : Real.exp (-(150 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) ≤
      LampGroup.returnProb S_a (2 * n) := by
    have hgap' : ∀ d, A < d → d ≤ 2 * Lbox → d ∉ S_a := by
      rw [h2Lbox]; exact hgap
    have hbase := LampGroup.returnProb_lower_exp (S := S_a) hA_ge1 hLbox_ge10 hLbox_le_n hgap'
    refine le_trans ?_ hbase
    apply Real.exp_le_exp.mpr
    have hlog3n : Real.log (3 * (n : ℝ)) ≤ 24 * Real.sqrt (A : ℝ) := by
      have h3n_le : 3 * (n : ℝ) ≤ (A : ℝ) ^ 12 := by rw [hn_r]; nlinarith [pow_nonneg (le_of_lt hA_pos) 12]
      have h3n_pos : 0 < 3 * (n : ℝ) := by rw [hn_r]; positivity
      have hlogA : Real.log (A : ℝ) ≤ 2 * Real.sqrt (A : ℝ) := by
        have hsq : Real.log (A : ℝ) = 2 * Real.log (Real.sqrt (A : ℝ)) := by
          conv_lhs => rw [← Real.sq_sqrt (le_of_lt hA_pos)]
          rw [Real.log_pow]
          push_cast
          ring
        rw [hsq]
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hA_pos)]
      calc Real.log (3 * (n : ℝ))
          ≤ Real.log ((A : ℝ) ^ 12) := Real.log_le_log h3n_pos h3n_le
        _ = 12 * Real.log (A : ℝ) := by rw [Real.log_pow]; push_cast; ring
        _ ≤ 24 * Real.sqrt (A : ℝ) := by linarith
    have hdiv_eq : (n : ℝ) / (Lbox : ℝ) ^ 2 = (Lbox : ℝ) := by
      have hL_ne : (Lbox : ℝ) ≠ 0 := by positivity
      have hn_eq : (n : ℝ) = (Lbox : ℝ) ^ 3 := by exact_mod_cast rfl
      rw [hn_eq]
      field_simp
    have hterm1 : (n : ℝ) / (Lbox : ℝ) ^ 2 ≤ (A : ℝ) ^ 5 * Real.sqrt (A : ℝ) := by
      rw [hdiv_eq, hLbox_r]
      have hA_ge1_r : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge1
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (A : ℝ) := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 32 by norm_num]
      have hA4_nn : 0 ≤ (A : ℝ) ^ 4 := by positivity
      have hA5 : (A : ℝ) ^ 4 ≤ (A : ℝ) ^ 5 := by
        rw [pow_succ]; nlinarith
      nlinarith
    have hterm2 : 10 * (Lbox : ℝ) * (A : ℝ) * Real.log (3 * (n : ℝ)) ≤
        120 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ) := by
      have hLA : 10 * (Lbox : ℝ) * (A : ℝ) = 5 * (A : ℝ) ^ 5 := by rw [hLbox_r]; ring
      rw [hLA]
      have hnn : 0 ≤ 5 * (A : ℝ) ^ 5 := by positivity
      nlinarith
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by rw [hn_r]; positivity
  have h2nd_nn : 0 ≤ ∫ θ in (2 * Real.pi - Real.pi / 6)..(2 * Real.pi), fPair S_a S_b n θ :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun θ _ => fPair_nonneg S_a S_b n θ)
  set δ : ℝ := 1 / Real.sqrt (n : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_pi6 : δ ≤ Real.pi / 6 := by
    have hn_ge100 : (100 : ℝ) ≤ (n : ℝ) := by
      rw [hn_r]
      have hA_ge4 : (4 : ℝ) ≤ (A : ℝ) := by linarith [show (4 : ℝ) ≤ (2 : ℝ) ^ 64 by norm_num]
      have : (4 : ℝ) ^ 12 ≤ (A : ℝ) ^ 12 := pow_le_pow_left₀ (by norm_num) hA_ge4 12
      norm_num at this
      linarith
    have hsqrt_ge10 : (10 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      calc (10 : ℝ) = Real.sqrt (10 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hδ_le : δ ≤ 1 / 10 := by
      simp only [δ]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hsqrt_ge10
    linarith [Real.pi_gt_three]
  have hsub_int : ∫ θ in (0 : ℝ)..δ, fPair S_a S_b n θ ≤
      ∫ θ in (0 : ℝ)..(Real.pi / 6), fPair S_a S_b n θ := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((fPair_continuous S_a S_b n).intervalIntegrable (μ := volume) 0 δ)
      ((fPair_continuous S_a S_b n).intervalIntegrable (μ := volume) δ (Real.pi / 6))
    have htail_nn : 0 ≤ ∫ θ in δ..(Real.pi / 6), fPair S_a S_b n θ :=
      intervalIntegral.integral_nonneg hδ_le_pi6 (fun θ _ => fPair_nonneg S_a S_b n θ)
    linarith
  have hpoint : ∀ θ ∈ Set.Icc (0 : ℝ) δ,
      (1 / 2 : ℝ) * LampGroup.returnProb S_a (2 * n) ≤ fPair S_a S_b n θ := by
    intro θ hθ
    have hcos_ge : 1 - 1 / (8 * (n : ℝ)) ≤ Real.cos (θ / 2) := by
      have hcos_eq : 1 - Real.cos (θ / 2) = 2 * Real.sin (θ / 4) ^ 2 := by
        have h1 := Real.cos_two_mul (θ / 4)
        have h2 := Real.sin_sq_add_cos_sq (θ / 4)
        rw [show 2 * (θ / 4) = θ / 2 by ring] at h1
        nlinarith
      have hsin_le : Real.sin (θ / 4) ^ 2 ≤ (θ / 4) ^ 2 := by
        have habs : |Real.sin (θ / 4)| ≤ |θ / 4| := Real.abs_sin_le_abs
        simpa [sq_abs] using sq_le_sq.mpr habs
      have hθ_sq : θ ^ 2 ≤ 1 / (n : ℝ) := by
        have h1 := pow_le_pow_left₀ hθ.1 hθ.2 2
        simpa [δ, div_pow, Real.sq_sqrt (le_of_lt hn_pos)] using h1
      have h1 : 1 - Real.cos (θ / 2) ≤ θ ^ 2 / 8 := by nlinarith
      have h2 : θ ^ 2 / 8 ≤ 1 / (8 * (n : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have := (le_div_iff₀ hn_pos).mp hθ_sq
        linarith
      linarith
    have hpow_ge : (1 / 2 : ℝ) ≤ Real.cos (θ / 2) ^ (2 * n) := by
      have hbase_ge : 1 - 1 / (8 * (n : ℝ)) ≥ 0 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hle : 1 / (8 * (n : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        linarith
      have hbern : 1 - ((2 * n : ℕ) : ℝ) * (1 / (8 * (n : ℝ))) ≤
          (1 - 1 / (8 * (n : ℝ))) ^ (2 * n) := by
        have h := one_add_mul_le_pow (a := -(1 / (8 * (n : ℝ)))) (by linarith) (2 * n)
        rw [show (1 : ℝ) - 1 / (8 * (n : ℝ)) = 1 + -(1 / (8 * (n : ℝ))) by ring]
        linarith
      have hval : ((2 * n : ℕ) : ℝ) * (1 / (8 * (n : ℝ))) = 1 / 4 := by
        push_cast; field_simp; ring
      have hmon : (1 - 1 / (8 * (n : ℝ))) ^ (2 * n) ≤ Real.cos (θ / 2) ^ (2 * n) :=
        pow_le_pow_left₀ hbase_ge hcos_ge (2 * n)
      linarith
    have hkn : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have hsingle :
        (Nat.choose n n : ℝ) * Real.cos (θ / 2) ^ (2 * n) * Real.sin (θ / 2) ^ (2 * (n - n)) *
          LampGroup.returnProb S_a (2 * n) * LampGroup.returnProb S_b (2 * (n - n)) ≤
        fPair S_a S_b n θ := by
      unfold fPair
      refine Finset.single_le_sum (f := fun k =>
        (Nat.choose n k : ℝ) * Real.cos (θ / 2) ^ (2 * k) * Real.sin (θ / 2) ^ (2 * (n - k)) *
          LampGroup.returnProb S_a (2 * k) * LampGroup.returnProb S_b (2 * (n - k))) ?_ hkn
      intro k _
      have h1 : 0 ≤ Real.cos (θ / 2) ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
      have h2 : 0 ≤ Real.sin (θ / 2) ^ (2 * (n - k)) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) (n - k)
      have h3 := le_of_lt (LampGroup.returnProb_pos (S := S_a) (2 * k))
      have h4 := le_of_lt (LampGroup.returnProb_pos (S := S_b) (2 * (n - k)))
      positivity
    have hb0 : LampGroup.returnProb S_b 0 = 1 := by
      unfold LampGroup.returnProb
      change (MonoidAlgebra.single (1 : LampGroup S_b) (1 : ℝ)).coeff 1 = 1
      simp [MonoidAlgebra.coeff_single]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, mul_zero, pow_zero, mul_one,
      hb0] at hsingle
    have hp_pos := LampGroup.returnProb_pos (S := S_a) (2 * n)
    nlinarith
  have hint_ge : δ * ((1 / 2 : ℝ) * LampGroup.returnProb S_a (2 * n)) ≤
      ∫ θ in (0 : ℝ)..δ, fPair S_a S_b n θ := by
    have hconst := intervalIntegral.integral_const ((1 / 2 : ℝ) * LampGroup.returnProb S_a (2 * n))
      (a := (0 : ℝ)) (b := δ)
    simp only [sub_zero, smul_eq_mul] at hconst
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (le_of_lt hδ_pos)
      intervalIntegrable_const ((fPair_continuous S_a S_b n).intervalIntegrable _ _) hpoint
  have hδ_exp : Real.exp (-(10 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) ≤ δ * (1 / 2 : ℝ) := by
    have hinv : 2 * Real.sqrt (n : ℝ) ≤ Real.exp (10 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ)) := by
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ (A : ℝ) ^ 6 := by
        have hn_le : (n : ℝ) ≤ ((A : ℝ) ^ 6) ^ 2 := by rw [hn_r]; nlinarith [pow_nonneg (le_of_lt hA_pos) 12]
        calc Real.sqrt (n : ℝ) ≤ Real.sqrt (((A : ℝ) ^ 6) ^ 2) := Real.sqrt_le_sqrt hn_le
          _ = (A : ℝ) ^ 6 := Real.sqrt_sq (by positivity)
      have h1 : 2 * (A : ℝ) ^ 6 ≤ Real.exp (10 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ)) := by
        have hlog : Real.log (2 * (A : ℝ) ^ 6) ≤ 10 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ) := by
          have h2A6 : 2 * (A : ℝ) ^ 6 ≤ (A : ℝ) ^ 7 := by
            rw [pow_succ]; nlinarith [pow_nonneg (le_of_lt hA_pos) 6,
              show (2 : ℝ) ≤ (A : ℝ) by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 64 by norm_num]]
          have hlogA : Real.log (A : ℝ) ≤ 2 * Real.sqrt (A : ℝ) := by
            conv_lhs => rw [← Real.sq_sqrt (le_of_lt hA_pos)]
            rw [Real.log_pow]; push_cast
            linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hA_pos)]
          have hA5_ge : (10 : ℝ) ≤ (A : ℝ) ^ 5 := by
            have hA10 : (10 : ℝ) ≤ (A : ℝ) := by linarith [show (10 : ℝ) ≤ (2 : ℝ) ^ 64 by norm_num]
            calc (10 : ℝ) ≤ (A : ℝ) := hA10
              _ = (A : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (A : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by omega)
          calc Real.log (2 * (A : ℝ) ^ 6)
              ≤ Real.log ((A : ℝ) ^ 7) := Real.log_le_log (by positivity) h2A6
            _ = 7 * Real.log (A : ℝ) := by rw [Real.log_pow]; push_cast; ring
            _ ≤ 14 * Real.sqrt (A : ℝ) := by linarith
            _ ≤ 10 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ) := by nlinarith [Real.sqrt_nonneg (A : ℝ)]
        calc 2 * (A : ℝ) ^ 6 = Real.exp (Real.log (2 * (A : ℝ) ^ 6)) :=
              (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (10 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ)) := Real.exp_le_exp.mpr hlog
      linarith
    rw [Real.exp_neg]
    have hrew : δ * (1 / 2 : ℝ) = (2 * Real.sqrt (n : ℝ))⁻¹ := by
      simp only [δ]; field_simp
    rw [hrew]
    exact inv_anti₀ (by positivity) hinv
  have hmul : Real.exp (-(160 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) ≤
      δ * ((1 / 2 : ℝ) * LampGroup.returnProb S_a (2 * n)) := by
    have hexp_eq : Real.exp (-(160 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) =
        Real.exp (-(10 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) *
          Real.exp (-(150 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq, ← mul_assoc]
    exact mul_le_mul hδ_exp hp_low (le_of_lt (Real.exp_pos _)) (by positivity)
  linarith

/-- Upper bound on the bad-region integral `∫_(π/6)^(2π - π/6) f` under an inclusion. -/
theorem Ibad_le_of_inc (S_a S_b : Set ℕ) {A : ℕ}
    (hA : 2 ^ 64 ≤ A) (hA_even : 2 ∣ A)
    (hinc : ∀ d, A < d → d ≤ A ^ 4 → d ∈ S_b) :
    ∫ θ in (Real.pi / 6)..(2 * Real.pi - Real.pi / 6), fPair S_a S_b ((A ^ 4 / 2) ^ 3) θ ≤
      (1 / 8 : ℝ) * Real.exp (-(160 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) := by
  set Lbox : ℕ := A ^ 4 / 2
  set n : ℕ := Lbox ^ 3
  have hA4_even : 2 ∣ A ^ 4 := by
    rcases hA_even with ⟨r, hr⟩
    exact ⟨8 * r ^ 4, by rw [hr]; ring⟩
  have h2Lbox : 2 * Lbox = A ^ 4 := Nat.mul_div_cancel' hA4_even
  have hA_r : (2 : ℝ) ^ 64 ≤ (A : ℝ) := by exact_mod_cast hA
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith [show (0 : ℝ) < (2 : ℝ) ^ 64 by norm_num]
  have hsqrtA_ge : (2 : ℝ) ^ 32 ≤ Real.sqrt (A : ℝ) := by
    have hsq : ((2 : ℝ) ^ 32) ^ 2 ≤ (A : ℝ) := by norm_num at hA_r ⊢; linarith
    calc (2 : ℝ) ^ 32 = Real.sqrt (((2 : ℝ) ^ 32) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (A : ℝ) := Real.sqrt_le_sqrt hsq
  have hLbox_r : (Lbox : ℝ) = (A : ℝ) ^ 4 / 2 := by
    have : (2 : ℝ) * (Lbox : ℝ) = (A : ℝ) ^ 4 := by exact_mod_cast h2Lbox
    linarith
  have hn_r : (n : ℝ) = (A : ℝ) ^ 12 / 8 := by
    have : (n : ℝ) = (Lbox : ℝ) ^ 3 := by exact_mod_cast rfl
    rw [this, hLbox_r]
    ring
  have hA_ge1 : 1 ≤ A := le_trans (by norm_num) hA
  have hA4_ge100 : 100 ≤ A ^ 4 := by
    have : 100 ≤ A := le_trans (by norm_num) hA
    calc 100 ≤ A := this
      _ = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h4A : 4 * A + 4 ≤ A ^ 4 := by
    have h10 : 10 ≤ A := le_trans (by norm_num) hA
    have h1 : 10 * A ≤ A * A := Nat.mul_le_mul_right A h10
    have h2 : A * A ≤ A ^ 4 := by
      have : A * A = A ^ 2 := (sq A).symm
      rw [this]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpt_bad : ∀ θ ∈ Set.Icc (Real.pi / 6) (2 * Real.pi - Real.pi / 6),
      fPair S_a S_b n θ ≤
        (1 / 2 : ℝ) ^ (n / 64) +
        4 * Real.exp ((A : ℝ) ^ 2 + 1 - Real.sqrt (((n / 64 : ℕ) : ℝ) / 1000000000)) +
        4 * Real.exp (-Real.log 2 * ((A ^ 4 : ℕ) : ℝ) ^ 2 / 100) :=
    fun _ hθ => fPair_bad_pointwise S_a S_b hA_ge1 hA4_ge100 h4A hinc n hθ
  have hE_key : (A : ℝ) ^ 6 / 1000000 ≥ 2000 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ) := by
    have hA6 : (A : ℝ) ^ 6 = (A : ℝ) ^ 5 * (Real.sqrt (A : ℝ) * Real.sqrt (A : ℝ)) := by
      rw [Real.mul_self_sqrt (le_of_lt hA_pos), ← pow_succ]
    rw [hA6]
    have hsqrt_big : (2000000000 : ℝ) ≤ Real.sqrt (A : ℝ) := by
      linarith [hsqrtA_ge, show (2000000000 : ℝ) ≤ (2 : ℝ) ^ 32 by norm_num]
    have hnn : 0 ≤ (A : ℝ) ^ 5 * Real.sqrt (A : ℝ) := by positivity
    nlinarith
  have hE_pos : 1000 ≤ (A : ℝ) ^ 5 * Real.sqrt (A : ℝ) := by
    have hA5 : (1000 : ℝ) ≤ (A : ℝ) ^ 5 := by
      have : (1000 : ℝ) ≤ (A : ℝ) := by linarith [show (1000 : ℝ) ≤ (2 : ℝ) ^ 64 by norm_num]
      calc (1000 : ℝ) ≤ (A : ℝ) := this
        _ = (A : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (A : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by omega)
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (A : ℝ) := by
      linarith [hsqrtA_ge, show (1 : ℝ) ≤ (2 : ℝ) ^ 32 by norm_num]
    nlinarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hdiv64_ge : (A : ℝ) ^ 12 / 1000 ≤ ((n / 64 : ℕ) : ℝ) := by
    have h1 : (n : ℝ) - 64 ≤ 64 * ((n / 64 : ℕ) : ℝ) := by
      have hnat : n ≤ 64 * (n / 64) + 64 := by omega
      have hcast : (n : ℝ) ≤ 64 * ((n / 64 : ℕ) : ℝ) + 64 := by exact_mod_cast hnat
      linarith
    rw [hn_r] at h1
    have hA12_big : (64000 : ℝ) ≤ (A : ℝ) ^ 12 := by
      have hA2 : (10 : ℝ) ≤ (A : ℝ) := by linarith [show (10 : ℝ) ≤ (2 : ℝ) ^ 64 by norm_num]
      have : (10 : ℝ) ^ 12 ≤ (A : ℝ) ^ 12 := pow_le_pow_left₀ (by norm_num) hA2 12
      norm_num at this
      linarith
    linarith
  have hterm1_le : (1 / 2 : ℝ) ^ (n / 64) ≤
      Real.exp (-(200 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) := by
    have heq : (1 / 2 : ℝ) ^ (n / 64) = Real.exp (-(((n / 64 : ℕ) : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
    rw [heq]
    apply Real.exp_le_exp.mpr
    have hA12_ge : (A : ℝ) ^ 6 ≤ (A : ℝ) ^ 12 :=
      pow_le_pow_right₀ (by exact_mod_cast hA_ge1) (by omega)
    have hmul_log : ((n / 64 : ℕ) : ℝ) * (1 / 2) ≤ ((n / 64 : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hlog2_gt) (Nat.cast_nonneg _)
    linarith
  have hterm2_le :
      4 * Real.exp ((A : ℝ) ^ 2 + 1 - Real.sqrt (((n / 64 : ℕ) : ℝ) / 1000000000)) ≤
        4 * Real.exp (-(200 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hsqrt_ge : (A : ℝ) ^ 6 / 1000000 ≤ Real.sqrt (((n / 64 : ℕ) : ℝ) / 1000000000) := by
      have harg : ((A : ℝ) ^ 6 / 1000000) ^ 2 ≤ ((n / 64 : ℕ) : ℝ) / 1000000000 := by
        have : ((A : ℝ) ^ 6 / 1000000) ^ 2 = (A : ℝ) ^ 12 / 1000000000000 := by ring
        rw [this]
        linarith
      calc (A : ℝ) ^ 6 / 1000000 = Real.sqrt (((A : ℝ) ^ 6 / 1000000) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (((n / 64 : ℕ) : ℝ) / 1000000000) := Real.sqrt_le_sqrt harg
    have hA2_le : (A : ℝ) ^ 2 + 1 ≤ (A : ℝ) ^ 5 * Real.sqrt (A : ℝ) := by
      have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge1
      have hA25 : (A : ℝ) ^ 2 ≤ (A : ℝ) ^ 5 := pow_le_pow_right₀ hA1 (by omega)
      have hA5_ge1 : (1 : ℝ) ≤ (A : ℝ) ^ 5 := one_le_pow₀ hA1
      have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (A : ℝ) := by
        linarith [hsqrtA_ge, show (2 : ℝ) ≤ (2 : ℝ) ^ 32 by norm_num]
      have h2A5 : (A : ℝ) ^ 5 * 2 ≤ (A : ℝ) ^ 5 * Real.sqrt (A : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt2 (pow_nonneg (le_of_lt hA_pos) 5)
      linarith
    linarith
  have hterm3_le :
      4 * Real.exp (-Real.log 2 * ((A ^ 4 : ℕ) : ℝ) ^ 2 / 100) ≤
        4 * Real.exp (-(200 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hA8 : (((A ^ 4 : ℕ) : ℝ)) ^ 2 = (A : ℝ) ^ 8 := by push_cast; ring
    rw [hA8]
    have hA8_ge : (A : ℝ) ^ 6 ≤ (A : ℝ) ^ 8 :=
      pow_le_pow_right₀ (by exact_mod_cast hA_ge1) (by omega)
    have hmul_log : (1 / 2 : ℝ) * (A : ℝ) ^ 8 ≤ Real.log 2 * (A : ℝ) ^ 8 :=
      mul_le_mul_of_nonneg_right (le_of_lt hlog2_gt) (pow_nonneg (le_of_lt hA_pos) 8)
    linarith
  have hconst_le :
      (2 * Real.pi - Real.pi / 6 - Real.pi / 6) *
        (9 * Real.exp (-(200 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ)))) ≤
      (1 / 8 : ℝ) * Real.exp (-(160 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) := by
    have hlen : 2 * Real.pi - Real.pi / 6 - Real.pi / 6 ≤ 8 := by linarith [Real.pi_lt_four]
    have hgap_exp : 576 * Real.exp (-(200 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) ≤
        Real.exp (-(160 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) := by
      have hrew : Real.exp (-(160 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) =
          Real.exp (40 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ)) *
            Real.exp (-(200 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
      have hlin := Real.add_one_le_exp (40 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))
      linarith
    have hexp_pos : 0 < Real.exp (-(200 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) := Real.exp_pos _
    have hmul : (2 * Real.pi - Real.pi / 6 - Real.pi / 6) *
        (9 * Real.exp (-(200 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ)))) ≤
        8 * (9 * Real.exp (-(200 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ)))) :=
      mul_le_mul_of_nonneg_right hlen (by linarith)
    linarith
  have hbd_int :
      ∫ θ in (Real.pi / 6)..(2 * Real.pi - Real.pi / 6), fPair S_a S_b n θ ≤
      (2 * Real.pi - Real.pi / 6 - Real.pi / 6) *
        (9 * Real.exp (-(200 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ)))) := by
    have hconst := intervalIntegral.integral_const
      (9 * Real.exp (-(200 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))))
      (a := Real.pi / 6) (b := 2 * Real.pi - Real.pi / 6)
    simp only [smul_eq_mul] at hconst
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((fPair_continuous S_a S_b n).intervalIntegrable _ _) intervalIntegrable_const ?_
    intro θ hθ
    have hpt := hpt_bad θ hθ
    linarith
  exact le_trans hbd_int hconst_le

/-- Core dominance theorem: when `S_a` has a gap on `(A, A^4]` and `S_b` contains `(A, A^4]`
with `2^64 ≤ A` and `2 ∣ A`, the signed Fourier ratio at `n = (A^4 / 2)^3` exceeds `1 / 2`. -/
theorem signedRatio_gt_half_of_gap_inc (S_a S_b : Set ℕ) {A : ℕ}
    (hA : 2 ^ 64 ≤ A) (hA_even : 2 ∣ A)
    (hgap : ∀ d, A < d → d ≤ A ^ 4 → d ∉ S_a)
    (hinc : ∀ d, A < d → d ≤ A ^ 4 → d ∈ S_b) :
    1 / 2 < signedRatio S_a S_b ((A ^ 4 / 2) ^ 3) := by
  set n : ℕ := (A ^ 4 / 2) ^ 3
  set I_good := (∫ θ in (0 : ℝ)..(Real.pi / 6), fPair S_a S_b n θ) +
    (∫ θ in (2 * Real.pi - Real.pi / 6)..(2 * Real.pi), fPair S_a S_b n θ)
  set I_bad := ∫ θ in (Real.pi / 6)..(2 * Real.pi - Real.pi / 6), fPair S_a S_b n θ
  have hIgood_ge : Real.exp (-(160 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) ≤ I_good :=
    Igood_ge_of_gap S_a S_b hA hA_even hgap
  have hIbad_le : I_bad ≤ (1 / 8 : ℝ) * Real.exp (-(160 * (A : ℝ) ^ 5 * Real.sqrt (A : ℝ))) :=
    Ibad_le_of_inc S_a S_b hA hA_even hinc
  have hIbad_le_good : I_bad ≤ (1 / 8 : ℝ) * I_good := by linarith
  have hIgood_pos : 0 < I_good := lt_of_lt_of_le (Real.exp_pos _) hIgood_ge
  have hItot_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), fPair S_a S_b n θ = I_good + I_bad := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((fPair_continuous S_a S_b n).intervalIntegrable (μ := volume) 0 (Real.pi / 6))
      ((fPair_continuous S_a S_b n).intervalIntegrable (μ := volume)
        (Real.pi / 6) (2 * Real.pi - Real.pi / 6))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((fPair_continuous S_a S_b n).intervalIntegrable (μ := volume)
        0 (2 * Real.pi - Real.pi / 6))
      ((fPair_continuous S_a S_b n).intervalIntegrable (μ := volume)
        (2 * Real.pi - Real.pi / 6) (2 * Real.pi))
    linarith
  have hcos_good1 : (3 / 4 : ℝ) * (∫ θ in (0 : ℝ)..(Real.pi / 6), fPair S_a S_b n θ) ≤
      ∫ θ in (0 : ℝ)..(Real.pi / 6), Real.cos θ * fPair S_a S_b n θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by positivity)
      (((fPair_continuous S_a S_b n).intervalIntegrable _ _).const_mul _)
      ((Real.continuous_cos.mul (fPair_continuous S_a S_b n)).intervalIntegrable _ _) ?_
    intro θ hθ
    have hcos_ge : 3 / 4 ≤ Real.cos θ := by
      have h1 : Real.cos (Real.pi / 6) ≤ Real.cos θ :=
        Real.strictAntiOn_cos.antitoneOn ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ.2
      rw [Real.cos_pi_div_six] at h1
      have hsqrt3 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
        calc (3 / 2 : ℝ) = Real.sqrt ((3 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
      linarith
    exact mul_le_mul_of_nonneg_right hcos_ge (fPair_nonneg S_a S_b n θ)
  have hcos_good2 :
      (3 / 4 : ℝ) * (∫ θ in (2 * Real.pi - Real.pi / 6)..(2 * Real.pi), fPair S_a S_b n θ) ≤
      ∫ θ in (2 * Real.pi - Real.pi / 6)..(2 * Real.pi), Real.cos θ * fPair S_a S_b n θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (((fPair_continuous S_a S_b n).intervalIntegrable _ _).const_mul _)
      ((Real.continuous_cos.mul (fPair_continuous S_a S_b n)).intervalIntegrable _ _) ?_
    intro θ hθ
    have hcos_ge : 3 / 4 ≤ Real.cos θ := by
      have hsym : Real.cos θ = Real.cos (2 * Real.pi - θ) := by
        rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
      rw [hsym]
      have h1 : Real.cos (Real.pi / 6) ≤ Real.cos (2 * Real.pi - θ) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hθ.2], by linarith [hθ.1, Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [hθ.1])
      rw [Real.cos_pi_div_six] at h1
      have hsqrt3 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
        calc (3 / 2 : ℝ) = Real.sqrt ((3 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
      linarith
    exact mul_le_mul_of_nonneg_right hcos_ge (fPair_nonneg S_a S_b n θ)
  have hcos_bad : -I_bad ≤
      ∫ θ in (Real.pi / 6)..(2 * Real.pi - Real.pi / 6), Real.cos θ * fPair S_a S_b n θ := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((fPair_continuous S_a S_b n).intervalIntegrable _ _).neg
      ((Real.continuous_cos.mul (fPair_continuous S_a S_b n)).intervalIntegrable _ _) ?_
    intro θ _
    nlinarith [Real.neg_one_le_cos θ, fPair_nonneg S_a S_b n θ]
  have hJ_eq :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * fPair S_a S_b n θ =
        (∫ θ in (0 : ℝ)..(Real.pi / 6), Real.cos θ * fPair S_a S_b n θ) +
        (∫ θ in (Real.pi / 6)..(2 * Real.pi - Real.pi / 6), Real.cos θ * fPair S_a S_b n θ) +
        (∫ θ in (2 * Real.pi - Real.pi / 6)..(2 * Real.pi), Real.cos θ * fPair S_a S_b n θ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((Real.continuous_cos.mul (fPair_continuous S_a S_b n)).intervalIntegrable
        (μ := volume) 0 (Real.pi / 6))
      ((Real.continuous_cos.mul (fPair_continuous S_a S_b n)).intervalIntegrable
        (μ := volume) (Real.pi / 6) (2 * Real.pi - Real.pi / 6))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((Real.continuous_cos.mul (fPair_continuous S_a S_b n)).intervalIntegrable
        (μ := volume) 0 (2 * Real.pi - Real.pi / 6))
      ((Real.continuous_cos.mul (fPair_continuous S_a S_b n)).intervalIntegrable
        (μ := volume) (2 * Real.pi - Real.pi / 6) (2 * Real.pi))
    dsimp only [Pi.mul_apply] at h1 h2
    linarith
  unfold signedRatio
  rw [lt_div_iff₀ (fPair_integral_pos S_a S_b n)]
  linarith

end Oscillation

section DisproofAssembly

/-- Normalization constant `b0 = (β₀)(1) = (1/2) p₁(2) + (1/2) p₂(2) > 0`. -/
noncomputable def normConst : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), fPair S₁ S₂ 1 θ

theorem normConst_pos : 0 < normConst :=
  mul_pos (by positivity) (fPair_integral_pos S₁ S₂ 1)

theorem β₀_coeff_one_eq : β₀.coeff 1 = (normConst : ℂ) := by
  have h := β₀_pow_coeff_one 1
  rw [pow_one] at h
  exact h

/-- Normalized counterexample element `α = (1 / √b0) • α₀`. -/
noncomputable def αNorm : MonoidAlgebra ℂ TargetG :=
  ((1 / Real.sqrt normConst : ℝ) : ℂ) • α₀

theorem adj_αNorm_mul :
    OMA.S_mo_303786.adj αNorm * αNorm = ((1 / normConst : ℝ) : ℂ) • β₀ := by
  unfold αNorm β₀
  rw [adj_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  have hpos := normConst_pos
  rw [← Complex.ofReal_mul]
  congr 1
  rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hpos)]

theorem αNorm_beta_one : (OMA.S_mo_303786.adj αNorm * αNorm).coeff 1 = 1 := by
  rw [adj_αNorm_mul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, β₀_coeff_one_eq,
    ← Complex.ofReal_mul, one_div_mul_cancel (ne_of_gt normConst_pos), Complex.ofReal_one]

theorem αNorm_support_card_ge_two : 2 ≤ αNorm.coeff.support.card := by
  let g₁ : TargetG := (LampGroup.genT, 1, 1)
  let g₂ : TargetG := (1, LampGroup.genT, 1)
  have hne : g₁ ≠ g₂ := by
    intro h
    exact LampGroup.genT_ne_one (congrArg Prod.fst h)
  have hcZ0 : cZ₀.coeff 1 = ((1 / 2 : ℝ) : ℂ) := by
    unfold cZ₀ zUnit
    change (((1 / 2 : ℝ) : ℂ) • (MonoidAlgebra.single (Multiplicative.ofAdd (0 : ℤ)) (1 : ℂ) +
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℂ))).coeff (Multiplicative.ofAdd 0) = _
    simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single]
  have hsZ0 : sZ₀.coeff 1 = ((1 / 2 : ℝ) : ℂ) := by
    unfold sZ₀ zUnit
    change (((1 / 2 : ℝ) : ℂ) • (MonoidAlgebra.single (Multiplicative.ofAdd (0 : ℤ)) (1 : ℂ) -
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℂ))).coeff (Multiplicative.ofAdd 0) = _
    simp [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single]
  have hα0_g1 : α₀.coeff g₁ ≠ 0 := by
    unfold α₀
    have ht1 : (embZ cZ₀ * embR hom1 (LampGroup.walkStep S₁)).coeff g₁ =
        ((1 / 800 : ℝ) : ℂ) := by
      have hmul : embZ cZ₀ * embR hom1 (LampGroup.walkStep S₁) =
          embZ cZ₀ * embR hom1 (LampGroup.walkStep S₁) * embR hom2 1 := by
        rw [embR_one, mul_one]
      rw [hmul, embZ_emb1_emb2_coeff, hcZ0,
        LampGroup.walkStep_coeff_gen (by simp [LampGroup.genSet])]
      have h1 : (1 : MonoidAlgebra ℝ (LampGroup S₂)).coeff 1 = 1 := by
        change (MonoidAlgebra.single (1 : LampGroup S₂) (1 : ℝ)).coeff 1 = 1
        simp [MonoidAlgebra.coeff_single]
      rw [h1]
      push_cast
      norm_num
    have ht2 : (embZ sZ₀ * embR hom2 (LampGroup.walkStep S₂)).coeff g₁ = 0 := by
      have hmul : embZ sZ₀ * embR hom2 (LampGroup.walkStep S₂) =
          embZ sZ₀ * embR hom1 1 * embR hom2 (LampGroup.walkStep S₂) := by
        rw [embR_one, mul_one]
      rw [hmul, embZ_emb1_emb2_coeff]
      have h1 : (1 : MonoidAlgebra ℝ (LampGroup S₁)).coeff LampGroup.genT = 0 := by
        change (MonoidAlgebra.single (1 : LampGroup S₁) (1 : ℝ)).coeff LampGroup.genT = 0
        simp [MonoidAlgebra.coeff_single, (LampGroup.genT_ne_one (S := S₁)).symm]
      rw [h1]
      simp
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, ht1, ht2, add_zero]
    norm_num
  have hα0_g2 : α₀.coeff g₂ ≠ 0 := by
    unfold α₀
    have ht1 : (embZ cZ₀ * embR hom1 (LampGroup.walkStep S₁)).coeff g₂ = 0 := by
      have hmul : embZ cZ₀ * embR hom1 (LampGroup.walkStep S₁) =
          embZ cZ₀ * embR hom1 (LampGroup.walkStep S₁) * embR hom2 1 := by
        rw [embR_one, mul_one]
      rw [hmul, embZ_emb1_emb2_coeff]
      have h1 : (1 : MonoidAlgebra ℝ (LampGroup S₂)).coeff LampGroup.genT = 0 := by
        change (MonoidAlgebra.single (1 : LampGroup S₂) (1 : ℝ)).coeff LampGroup.genT = 0
        simp [MonoidAlgebra.coeff_single, (LampGroup.genT_ne_one (S := S₂)).symm]
      rw [h1]
      simp
    have ht2 : (embZ sZ₀ * embR hom2 (LampGroup.walkStep S₂)).coeff g₂ =
        ((1 / 800 : ℝ) : ℂ) := by
      have hmul : embZ sZ₀ * embR hom2 (LampGroup.walkStep S₂) =
          embZ sZ₀ * embR hom1 1 * embR hom2 (LampGroup.walkStep S₂) := by
        rw [embR_one, mul_one]
      rw [hmul, embZ_emb1_emb2_coeff, hsZ0,
        LampGroup.walkStep_coeff_gen (by simp [LampGroup.genSet])]
      have h1 : (1 : MonoidAlgebra ℝ (LampGroup S₁)).coeff 1 = 1 := by
        change (MonoidAlgebra.single (1 : LampGroup S₁) (1 : ℝ)).coeff 1 = 1
        simp [MonoidAlgebra.coeff_single]
      rw [h1]
      push_cast
      norm_num
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, ht1, ht2, zero_add]
    norm_num
  have hscale_ne : ((1 / Real.sqrt normConst : ℝ) : ℂ) ≠ 0 := by
    have hpos := normConst_pos
    exact_mod_cast (by positivity : (0 : ℝ) < 1 / Real.sqrt normConst).ne'
  have hg1_mem : g₁ ∈ αNorm.coeff.support := by
    rw [Finsupp.mem_support_iff, αNorm, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_ne_zero hscale_ne hα0_g1
  have hg2_mem : g₂ ∈ αNorm.coeff.support := by
    rw [Finsupp.mem_support_iff, αNorm, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_ne_zero hscale_ne hα0_g2
  have hpair : ({g₁, g₂} : Finset TargetG) ⊆ αNorm.coeff.support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hg1_mem
    · exact hg2_mem
  calc 2 = ({g₁, g₂} : Finset TargetG).card := (Finset.card_pair hne).symm
    _ ≤ αNorm.coeff.support.card := Finset.card_le_card hpair

theorem ratio_eq_abs_signedRatio (n : ℕ) :
    ‖((OMA.S_mo_303786.adj αNorm * αNorm) ^ n).coeff (1, 1, Multiplicative.ofAdd 1)‖ /
      ‖((OMA.S_mo_303786.adj αNorm * αNorm) ^ n).coeff 1‖ =
      |signedRatio S₁ S₂ n| := by
  rw [adj_αNorm_mul, smul_pow]
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]
  have hc_pos : 0 < ‖(((1 / normConst : ℝ) : ℂ) ^ n)‖ := by
    have hnc := normConst_pos
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    positivity
  rw [mul_div_mul_left _ _ (ne_of_gt hc_pos)]
  have h1 : (β₀ ^ n).coeff 1 =
      (((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), fPair S₁ S₂ n θ : ℝ) : ℂ) :=
    β₀_pow_coeff_one n
  rw [h1, β₀_pow_coeff_z n, Complex.norm_real, Complex.norm_real]
  simp only [Real.norm_eq_abs, abs_mul]
  have h2pi_pos : 0 < |(1 / (2 * Real.pi) : ℝ)| := by positivity
  rw [mul_div_mul_left _ _ (ne_of_gt h2pi_pos),
    abs_of_pos (fPair_integral_pos S₁ S₂ n)]
  unfold signedRatio
  rw [abs_div, abs_of_pos (fPair_integral_pos S₁ S₂ n)]

/-- Main disproof helper: `|signedRatio S₁ S₂ n|` does not converge as `n → ∞`. -/
theorem not_tendsto_abs_signedRatio :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => |signedRatio S₁ S₂ n|) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  rw [Metric.tendsto_atTop] at hL
  obtain ⟨N₀, hN₀⟩ := hL (1 / 10) (by norm_num)
  -- Pick k so large that n₁ = (scaleL (2k+1) / 2)^3 ≥ N₀.
  have hscale_unb : ∀ M : ℕ, ∃ k : ℕ, M ≤ (scaleL (2 * k + 1) / 2) ^ 3 := by
    intro M
    refine ⟨M, ?_⟩
    have h1 : 2 * M + 1 ≤ scaleL (2 * M + 1) := scaleL_strictMono.id_le _
    have h2 : M ≤ scaleL (2 * M + 1) / 2 := by omega
    calc M ≤ scaleL (2 * M + 1) / 2 := h2
      _ = (scaleL (2 * M + 1) / 2) ^ 1 := (pow_one _).symm
      _ ≤ (scaleL (2 * M + 1) / 2) ^ 3 := by
          have hpos : 1 ≤ scaleL (2 * M + 1) / 2 := by
            have := scaleL_ge (2 * M + 1)
            have : 2 ≤ scaleL (2 * M + 1) := le_trans (by norm_num) this
            omega
          exact Nat.pow_le_pow_right hpos (by omega)
  obtain ⟨k, hk⟩ := hscale_unb N₀
  let n₁ : ℕ := (scaleL (2 * k + 1) / 2) ^ 3
  let n₂ : ℕ := (scaleL (2 * k + 2) / 2) ^ 3
  -- Both n₁ and n₂ are even.
  have hhalf_even : ∀ t : ℕ, 2 ∣ scaleL (t + 1) / 2 := by
    intro t
    rcases scaleL_even t with ⟨r, hr⟩
    refine ⟨4 * r ^ 4, ?_⟩
    have h4 : scaleL (t + 1) = 16 * r ^ 4 := by simp only [scaleL, hr]; ring
    rw [h4]
    omega
  have hn1_even : 2 ∣ n₁ := by
    rcases hhalf_even (2 * k) with ⟨r, hr⟩
    exact ⟨4 * r ^ 3, by simp only [n₁, hr]; ring⟩
  have hn2_even : 2 ∣ n₂ := by
    rcases hhalf_even (2 * k + 1) with ⟨r, hr⟩
    exact ⟨4 * r ^ 3, by simp only [n₂, hr]; ring⟩
  set m₁ : ℕ := n₁ / 2
  set m₂ : ℕ := n₂ / 2
  have hm1_eq : 2 * m₁ = n₁ := Nat.mul_div_cancel' hn1_even
  have hm2_eq : 2 * m₂ = n₂ := Nat.mul_div_cancel' hn2_even
  have hr1 : 1 / 2 < signedRatio S₁ S₂ (2 * m₁) := by
    rw [hm1_eq]
    have hL_eq : scaleL (2 * k + 1) = (scaleL (2 * k)) ^ 4 := rfl
    change 1 / 2 < signedRatio S₁ S₂ ((scaleL (2 * k + 1) / 2) ^ 3)
    rw [hL_eq]
    exact signedRatio_gt_half_of_gap_inc S₁ S₂ (scaleL_ge (2 * k)) (scaleL_even (2 * k))
      (S₁_gap k) (S₂_inc k)
  have hr2 : signedRatio S₁ S₂ (2 * m₂) < -(1 / 2) := by
    rw [hm2_eq, signedRatio_swap]
    have hL_eq : scaleL (2 * k + 2) = (scaleL (2 * k + 1)) ^ 4 := rfl
    have hpos : 1 / 2 < signedRatio S₂ S₁ ((scaleL (2 * k + 2) / 2) ^ 3) := by
      rw [hL_eq]
      exact signedRatio_gt_half_of_gap_inc S₂ S₁ (scaleL_ge (2 * k + 1)) (scaleL_even (2 * k + 1))
        (S₂_gap k) (S₁_inc k)
    linarith
  have hm1_lt_m2 : m₁ < m₂ := by
    have hltL : scaleL (2 * k + 1) < scaleL (2 * k + 2) := scaleL_lt_succ _
    rcases scaleL_even (2 * k + 1) with ⟨a, ha⟩
    rcases scaleL_even (2 * k + 2) with ⟨b, hb⟩
    have hab : a < b := by omega
    have h1 : scaleL (2 * k + 1) / 2 = a := by omega
    have h2 : scaleL (2 * k + 2) / 2 = b := by omega
    have hn_lt : n₁ < n₂ := by
      simp only [n₁, n₂, h1, h2]
      exact Nat.pow_lt_pow_left hab (by norm_num)
    omega
  -- Pick the largest m ∈ [m₁, m₂] with signedRatio S₁ S₂ (2 * m) ≥ 0.
  let P : Finset ℕ := (Finset.Icc m₁ m₂).filter (fun m => 0 ≤ signedRatio S₁ S₂ (2 * m))
  have hP_ne : P.Nonempty := ⟨m₁, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hm1_lt_m2⟩, by linarith⟩⟩
  set mstar : ℕ := P.max' hP_ne
  have hmstar_mem : mstar ∈ P := Finset.max'_mem P hP_ne
  have hmstar_Icc : m₁ ≤ mstar ∧ mstar ≤ m₂ := Finset.mem_Icc.mp (Finset.mem_filter.mp hmstar_mem).1
  have hmstar_ge0 : 0 ≤ signedRatio S₁ S₂ (2 * mstar) := (Finset.mem_filter.mp hmstar_mem).2
  have hmstar_lt_m2 : mstar < m₂ := by
    by_contra hge
    have heq : mstar = m₂ := by omega
    rw [heq] at hmstar_ge0
    linarith
  have hnext_neg : signedRatio S₁ S₂ (2 * (mstar + 1)) < 0 := by
    by_contra hnn
    push Not at hnn
    have hmem_next : mstar + 1 ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnn⟩
    have hle := Finset.le_max' P (mstar + 1) hmem_next
    omega
  have hstep := signedRatio_even_step S₁ S₂ mstar
  have h2m_succ : 2 * (mstar + 1) = 2 * mstar + 2 := by omega
  rw [h2m_succ] at hnext_neg
  have hmstar_lt_fifth : |signedRatio S₁ S₂ (2 * mstar)| < 1 / 5 := by
    rw [abs_of_nonneg hmstar_ge0]
    have hdiff := (abs_lt.mp hstep).1
    linarith
  have hd1 := hN₀ (2 * m₁) (by omega)
  have hd2 := hN₀ (2 * mstar) (by omega)
  rw [Real.dist_eq] at hd1 hd2
  have h1_abs : 1 / 2 < |signedRatio S₁ S₂ (2 * m₁)| := by
    rw [abs_of_pos (by linarith)]; exact hr1
  have htri : abs (|signedRatio S₁ S₂ (2 * m₁)| - |signedRatio S₁ S₂ (2 * mstar)|) < 1 / 5 := by
    have h1 := abs_lt.mp hd1
    have h2 := abs_lt.mp hd2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hgap_abs : (1 / 2 : ℝ) - 1 / 5 <
      abs (|signedRatio S₁ S₂ (2 * m₁)| - |signedRatio S₁ S₂ (2 * mstar)|) := by
    rw [abs_of_pos (by linarith)]
    linarith
  linarith

end DisproofAssembly

end MO303786

/-- Disproof of MathOverflow 303786. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303786.main) := by
  intro hmain
  let g_z : MO303786.TargetG := (1, 1, Multiplicative.ofAdd 1)
  have hg_ne : g_z ≠ 1 := by
    intro h
    have h3 := congrArg (fun x : MO303786.TargetG => x.2.2) h
    have hadd := congrArg Multiplicative.toAdd h3
    norm_num [g_z] at hadd
  have hlim := hmain MO303786.TargetG MO303786.targetG_torsionFree MO303786.αNorm
    MO303786.αNorm_support_card_ge_two MO303786.αNorm_beta_one
    (MO303786.strict_offdiag_of_torsionFree MO303786.targetG_torsionFree
      MO303786.αNorm MO303786.αNorm_beta_one)
    g_z hg_ne
  apply MO303786.not_tendsto_abs_signedRatio
  rcases hlim with ⟨L, hL⟩
  refine ⟨L, ?_⟩
  simpa only [g_z, MO303786.ratio_eq_abs_signedRatio] using hL
