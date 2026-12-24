import OMAStatements.S_mo_487456
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_487456_R1

open OMA.S_mo_487456 (MoufangLoop Generates Admissible)

/-- In the associative commutative case, three generators of exponent dividing six
suffice to give at most `6^3` elements. -/
def H1 : Prop :=
  ∀ (L : Type) [MoufangLoop L], Admissible L →
    (∀ x y z : L, (x * y) * z = x * (y * z)) →
    (∀ x y : L, x * y = y * x) → Nonempty (L ↪ Fin 216)

/-- A uniform size bound for the associative, noncommutative remainder. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (L : Type) [MoufangLoop L], Admissible L →
    (∀ x y z : L, (x * y) * z = x * (y * z)) →
    (∃ x y : L, x * y ≠ y * x) → Nonempty (L ↪ Fin B)

/-- A uniform size bound for the nonassociative remainder. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ (L : Type) [MoufangLoop L], Admissible L →
    (∃ x y z : L, (x * y) * z ≠ x * (y * z)) → Nonempty (L ↪ Fin B)

theorem abelian_bound : H1 := by
  intro L ml hL ha hc
  letI : CommMonoid L := { ml.toMulOneClass with mul_assoc := ha, mul_comm := hc }
  obtain ⟨⟨a, b, c, hgen⟩, hord⟩ := hL
  have h6 (x : L) : x ^ (6 : ℕ) = 1 := by
    rcases hord x with h | h
    · rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, pow_two, h, one_pow]
    · rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul,
        show x ^ (3 : ℕ) = (x * x) * x by rw [pow_succ, pow_two], h, one_pow]
  let S : Set L := {x | ∃ i j k : ℕ, a ^ i * b ^ j * c ^ k = x}
  have h1 : (1 : L) ∈ S := ⟨0, 0, 0, by simp⟩
  have haS : a ∈ S := ⟨1, 0, 0, by simp⟩
  have hbS : b ∈ S := ⟨0, 1, 0, by simp⟩
  have hcS : c ∈ S := ⟨0, 0, 1, by simp⟩
  have hmul (x y : L) (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S := by
    obtain ⟨i, j, k, rfl⟩ := hx
    obtain ⟨p, q, r, rfl⟩ := hy
    exact ⟨i + p, j + q, k + r, by simp only [pow_add]; ac_rfl⟩
  have hp (x : L) (hx : x ∈ S) (n : ℕ) : x ^ n ∈ S := by
    induction n with
    | zero => simpa only [pow_zero] using h1
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hx
  have hl (x y z : L) (hx : x ∈ S) (hz : z ∈ S) (h : x * y = z) : y ∈ S := by
    have hy : x ^ (5 : ℕ) * z = y := (ml.leftBijective x).1 (calc
      x * (x ^ (5 : ℕ) * z) = (x ^ (5 : ℕ) * x) * z := by ac_rfl
      _ = z := by rw [← pow_succ, h6, one_mul]
      _ = x * y := h.symm)
    rw [← hy]
    exact hmul _ _ (hp x hx 5) hz
  have hr (x y z : L) (hy : y ∈ S) (hz : z ∈ S) (h : x * y = z) : x ∈ S := by
    have hx : z * y ^ (5 : ℕ) = x := (ml.rightBijective y).1 (calc
      (z * y ^ (5 : ℕ)) * y = z * (y ^ (5 : ℕ) * y) := mul_assoc _ _ _
      _ = z := by rw [← pow_succ, h6, mul_one]
      _ = x * y := h.symm)
    rw [← hx]
    exact hmul _ _ hz (hp y hy 5)
  have hS := hgen S h1 haS hbS hcS hmul hl hr
  let f : Fin 6 × Fin 6 × Fin 6 → L := fun t => a ^ t.1.val * b ^ t.2.1.val * c ^ t.2.2.val
  have hmod (x : L) (n : ℕ) : x ^ (n % 6) = x ^ n :=
    pow_eq_pow_of_modEq (Nat.mod_mod n 6) (h6 x)
  have hf : Function.Surjective f := by
    intro x
    have hx : x ∈ S := by rw [hS]; exact Set.mem_univ x
    obtain ⟨i, j, k, he⟩ := hx
    refine ⟨(⟨i % 6, Nat.mod_lt _ (by decide)⟩, ⟨j % 6, Nat.mod_lt _ (by decide)⟩,
      ⟨k % 6, Nat.mod_lt _ (by decide)⟩), ?_⟩
    change a ^ (i % 6) * b ^ (j % 6) * c ^ (k % 6) = x
    rwa [hmod, hmod, hmod]
  letI : Finite L := Finite.of_surjective f hf
  letI : Fintype L := Fintype.ofFinite L
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_surjective f hf

/-- Relabeling a loop transports its generation and element-order conditions. -/
private theorem transport (L K : Type) [ml : MoufangLoop L] (e : L ≃ K)
    (h : Admissible L) :
    ∃ m : MoufangLoop K, letI : MoufangLoop K := m
      Admissible K ∧ ∀ x y : L, e (x * y) = e x * e y := by
  let m : MoufangLoop K :=
    { one := e 1
      mul := fun x y => e (e.symm x * e.symm y)
      one_mul := by
        intro x
        change e (e.symm (e 1) * e.symm x) = x
        simp
      mul_one := by
        intro x
        change e (e.symm x * e.symm (e 1)) = x
        simp
      leftBijective := fun x =>
        e.bijective.comp ((ml.leftBijective (e.symm x)).comp e.symm.bijective)
      rightBijective := fun x =>
        e.bijective.comp ((ml.rightBijective (e.symm x)).comp e.symm.bijective)
      moufang := by
        intro x y z
        change e (e.symm (e (e.symm x * e.symm y)) * e.symm (e (e.symm z * e.symm x))) =
          e (e.symm (e (e.symm x * e.symm (e (e.symm y * e.symm z)))) * e.symm x)
        simp only [Equiv.symm_apply_apply, ml.moufang] }
  letI : MoufangLoop K := m
  have he1 : e 1 = 1 := rfl
  have hem (x y : L) : e (x * y) = e x * e y := by
    change e (x * y) = e (e.symm (e x) * e.symm (e y))
    simp only [Equiv.symm_apply_apply]
  refine ⟨m, ⟨?_, ?_⟩, hem⟩
  · obtain ⟨a, b, c, hgen⟩ := h.1
    refine ⟨e a, e b, e c, ?_⟩
    intro S h1 ha hb hc hmul hl hr
    have hpre : e ⁻¹' S = Set.univ := by
      refine hgen (e ⁻¹' S) ?_ ha hb hc ?_ ?_ ?_
      · change e 1 ∈ S
        rwa [he1]
      · intro x y hx hy
        change e (x * y) ∈ S
        rw [hem]
        exact hmul _ _ hx hy
      · intro x y z hx hz hxy
        exact hl (e x) (e y) (e z) hx hz ((hem x y).symm.trans (congrArg e hxy))
      · intro x y z hy hz hxy
        exact hr (e x) (e y) (e z) hy hz ((hem x y).symm.trans (congrArg e hxy))
    apply Set.eq_univ_of_forall
    intro k
    have hk : e.symm k ∈ e ⁻¹' S := by rw [hpre]; exact Set.mem_univ _
    change e (e.symm k) ∈ S at hk
    simpa only [Equiv.apply_symm_apply] using hk
  · intro x
    rcases h.2 (e.symm x) with hh | hh
    · left
      simpa only [hem, he1, Equiv.apply_symm_apply] using congrArg e hh
    · right
      simpa only [hem, he1, Equiv.apply_symm_apply] using congrArg e hh

/-- At a fixed size bound there are only finitely many multiplication tables.
Keep just the tables admitting an admissible loop structure. -/
private theorem finite_tables (B : ℕ)
    (hB : ∀ (L : Type) [MoufangLoop L], Admissible L → Nonempty (L ↪ Fin B)) :
    ∃ (count : ℕ) (rep : Fin count → Type) (loop : ∀ i, MoufangLoop (rep i)),
      (∀ i, @Admissible (rep i) (loop i)) ∧
      ∀ (L : Type) [MoufangLoop L], Admissible L →
        ∃ (i : Fin count) (e : L ≃ rep i),
          letI : MoufangLoop (rep i) := loop i
          ∀ x y : L, e (x * y) = e x * e y := by
  classical
  let Table := Σ k : Fin (B + 1), Fin k.val → Fin k.val → Fin k.val
  let Good := {t : Table // ∃ m : MoufangLoop (Fin t.1.val),
    @Admissible _ m ∧ ∀ x y, m.toMulOneClass.toMul.mul x y = t.2 x y}
  letI : Finite Good := Subtype.finite
  letI : Fintype Good := Fintype.ofFinite Good
  let idx := (Fintype.equivFin Good).symm
  let rep : Fin (Fintype.card Good) → Type := fun i => Fin (idx i).1.1.val
  let loop (i : Fin (Fintype.card Good)) : MoufangLoop (rep i) := Classical.choose (idx i).2
  refine ⟨Fintype.card Good, rep, loop, fun i => (Classical.choose_spec (idx i).2).1, ?_⟩
  intro L ml hL
  suffices ∃ (s : Good) (e : L ≃ Fin s.1.1.val),
      ∀ x y : L, e (x * y) = s.1.2 (e x) (e y) by
    obtain ⟨s, e, he⟩ := this
    obtain ⟨i, rfl⟩ := idx.surjective s
    refine ⟨i, e, ?_⟩
    intro x y
    change e (x * y) = (loop i).toMulOneClass.toMul.mul (e x) (e y)
    rw [(Classical.choose_spec (idx i).2).2]
    exact he x y
  obtain ⟨emb⟩ := hB L hL
  letI : Finite L := Finite.of_injective emb emb.injective
  letI : Fintype L := Fintype.ofFinite L
  have hle : Fintype.card L ≤ B := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective emb emb.injective
  let k : Fin (B + 1) := ⟨Fintype.card L, Nat.lt_succ_of_le hle⟩
  let e : L ≃ Fin k.val := Fintype.equivFin L
  obtain ⟨m, hm, he⟩ := transport L (Fin k.val) e hL
  let t : Good := ⟨⟨k, m.toMulOneClass.toMul.mul⟩, ⟨m, hm, fun _ _ => rfl⟩⟩
  exact ⟨t, e, he⟩

/-- Take a common size bound for the three disjoint cases, then enumerate tables. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_487456.main := by
  classical
  intro h1 h2 h3
  obtain ⟨B₂, h₂⟩ := h2
  obtain ⟨B₃, h₃⟩ := h3
  apply finite_tables (216 + B₂ + B₃)
  intro L m hL
  by_cases ha : ∀ x y z : L, (x * y) * z = x * (y * z)
  · by_cases hc : ∀ x y : L, x * y = y * x
    · obtain ⟨e⟩ := h1 L hL ha hc
      exact ⟨e.trans (Fin.castLEEmb (by omega))⟩
    · push Not at hc
      obtain ⟨e⟩ := h₂ L hL ha hc
      exact ⟨e.trans (Fin.castLEEmb (by omega))⟩
  · push Not at ha
    obtain ⟨e⟩ := h₃ L hL ha
    exact ⟨e.trans (Fin.castLEEmb (by omega))⟩

end OMA.R_mo_487456_R1
