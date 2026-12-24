import OMAReductions.R_oeis_a394083_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Step oeis-a394083.R1.H3.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a394083.R1.H3.R1.H3.R1.H1.R1
-- Credit: @doncan-orozco

/-! The complement of the n-cycle for n % 36 = 1. A triangular rotation system of K_n minus four
paths comes from a cyclic pattern on a ring with four further vertices, one added handle and a few edge
flips; deleting four disjoint edges leaves the cycle complement with the required number of faces.
The small orders are given as tables. -/

namespace Cyc4P3
section
namespace PathDefs

/-- Adjacency in the complement of the path on Fin n. -/
def adj (n : ℕ) (i j : Fin n) : Prop :=
  i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val

open Classical in
/-- A rotation system: at each vertex a cyclic permutation whose support is exactly the neighbours. -/
def IsRot (n : ℕ) (σ : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ v, (σ v).IsCycle ∧ (σ v).support = Finset.univ.filter (fun u => adj n v u)

/-- Darts (ordered adjacent pairs). -/
abbrev Dart (n : ℕ) := {p : Fin n × Fin n // adj n p.1 p.2}

/-- Number of faces: orbits of the face-tracing map (u,v) ↦ (v, σ_v u) on darts. -/
noncomputable def faces (n : ℕ) (σ : Fin n → Equiv.Perm (Fin n)) : ℕ :=
  Nat.card (Quot (fun p q : Dart n => q.1 = (p.1.2, σ p.1.2 p.1.1)))

/-- Genus: least g such that some rotation system has 2V - D + 2F = 4 - 4g (D = number of darts). -/
noncomputable def genus (n : ℕ) : ℕ :=
  sInf {g : ℕ | ∃ σ : Fin n → Equiv.Perm (Fin n), IsRot n σ ∧
    2 * (n : ℤ) - (Nat.card (Dart n) : ℤ) + 2 * (faces n σ : ℤ) = 4 - 4 * (g : ℤ)}

end PathDefs

namespace CycBridge
open Equiv OMA.S_oeis_a394083

theorem next_eq {n i : ℕ} (hi : i < n) :
    (i + 1) % n = if i + 1 < n then i + 1 else 0 := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · have h : i + 1 = n := by omega
    rw [h, Nat.mod_self]

theorem dart_equiv {n : ℕ} (hn : 8 ≤ n) :
    ∃ equiv : (Fin n × Fin (n - 3)) ≃ Dart n, ∀ p, (equiv p).val.1 = p.1 := by
  let dartAt (i : Fin n) (k : Fin (n - 3)) : Dart n := by
    let j := if i.val + k.val + 2 < n then i.val + k.val + 2 else i.val + k.val + 2 - n
    have hk := k.isLt
    have hi := i.isLt
    have hj : j < n := by dsimp [j]; split <;> omega
    refine ⟨(i, ⟨j, hj⟩), ?_, ?_, ?_⟩
    · intro h
      have h' := congrArg Fin.val h
      change i.val = j at h'
      dsimp [j] at h'
      split at h' <;> omega
    · change (i.val + 1) % n ≠ j
      rw [next_eq hi]
      dsimp [j]
      split <;> split <;> omega
    · change (j + 1) % n ≠ i.val
      rw [next_eq hj]
      dsimp [j]
      split <;> split <;> omega

  let dartIndex (d : Dart n) : Fin n × Fin (n - 3) := by
    rcases d with ⟨⟨i, j⟩, hne, hij, hji⟩
    simp only at hne hij hji
    have hi := i.isLt
    have hj := j.isLt
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rw [next_eq hi] at hij
    rw [next_eq hj] at hji
    let gap := if i.val ≤ j.val then j.val - i.val else n + j.val - i.val
    have hgap : 2 ≤ gap ∧ gap ≤ n - 2 := by
      dsimp [gap]
      split at hij <;> split at hji <;> split <;> omega
    exact (i, ⟨gap - 2, by omega⟩)

  have dartAt_index (d : Dart n) :
      dartAt (dartIndex d).1 (dartIndex d).2 = d := by
    rcases d with ⟨⟨i, j⟩, hne, hij, hji⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      simp only at hne hij hji
      have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rw [next_eq hi] at hij
      rw [next_eq hj] at hji
      simp only [dartAt, dartIndex]
      split at hij <;> split at hji <;> split <;> split <;> omega

  have dartAt_injective (i : Fin n) :
      Function.Injective (dartAt i) := by
    intro k l h
    have hk := k.isLt
    have hl := l.isLt
    have hi := i.isLt
    have hs := congrArg (fun d : Dart n => d.val.2.val) h
    apply Fin.ext
    simp only [dartAt] at hs
    split at hs <;> split at hs <;> omega

  let equiv : (Fin n × Fin (n - 3)) ≃ Dart n :=
    Equiv.ofBijective (fun p => dartAt p.1 p.2) ⟨by
      rintro ⟨i, k⟩ ⟨j, l⟩ h
      have htail : i = j := congrArg (fun d : Dart n => d.val.1) h
      subst j
      exact Prod.ext rfl (dartAt_injective i h),
      fun d => ⟨dartIndex d, dartAt_index d⟩⟩
  exact ⟨equiv, fun _ => rfl⟩

theorem dart_card {n : ℕ} (hn : 8 ≤ n) : Nat.card (Dart n) = n * (n - 3) := by
  obtain ⟨equiv, _⟩ := dart_equiv hn
  rw [← Nat.card_congr equiv, Nat.card_prod, Nat.card_fin, Nat.card_fin]

end CycBridge

namespace Pth
open Equiv PathDefs
theorem l1_symm {n : ℕ} {a b : Fin n} (h : adj n a b) : adj n b a :=
  ⟨Ne.symm h.1, h.2.2, h.2.1⟩

theorem l1_card (n : ℕ) (hn : 1 ≤ n) : Nat.card (Dart n) + 3 * n = n * n + 2 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let A : Finset (Fin (m+1) × Fin (m+1)) := Finset.univ.image (fun i => (i, i))
  let B : Finset (Fin (m+1) × Fin (m+1)) := Finset.univ.image (fun i : Fin m => (i.castSucc, i.succ))
  let C : Finset (Fin (m+1) × Fin (m+1)) := Finset.univ.image (fun i : Fin m => (i.succ, i.castSucc))
  have hA : A.card = m + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).1)]; simp
  have hB : B.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.castSucc_injective _ (Prod.ext_iff.mp h).1)]; simp
  have hC : C.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.succ_injective _ (Prod.ext_iff.mp h).1)]; simp
  have hmA : ∀ p, p ∈ A ↔ p.1.val = p.2.val := by
    rintro ⟨a, b⟩
    simp only [A, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨i, rfl, rfl⟩; rfl
    · intro h; exact ⟨a, rfl, Fin.ext h⟩
  have hmB : ∀ p, p ∈ B ↔ p.1.val + 1 = p.2.val := by
    rintro ⟨a, b⟩
    simp only [B, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨i, rfl, rfl⟩; simp
    · intro h
      have hb := b.isLt
      exact ⟨⟨a.val, by omega⟩, Fin.ext rfl, Fin.ext h⟩
  have hmC : ∀ p, p ∈ C ↔ p.2.val + 1 = p.1.val := by
    rintro ⟨a, b⟩
    simp only [C, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨i, rfl, rfl⟩; simp
    · intro h
      have ha := a.isLt
      exact ⟨⟨b.val, by omega⟩, Fin.ext h, Fin.ext rfl⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [hmA] at h1; rw [hmB] at h2; omega
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [Finset.mem_union, hmA, hmB] at h1; rw [hmC] at h2; omega
  have hnot : Finset.univ.filter (fun p : Fin (m+1) × Fin (m+1) => ¬ adj (m+1) p.1 p.2) = A ∪ B ∪ C := by
    ext p
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union, hmA, hmB, hmC]
    simp only [Finset.mem_univ, true_and, adj, ne_eq, Fin.ext_iff]
    omega
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (m+1) × Fin (m+1)))) (fun p => adj (m+1) p.1 p.2)
  rw [hnot, Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB, hA, hB, hC,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  have hD : Nat.card (Dart (m+1)) = (Finset.univ.filter (fun p : Fin (m+1) × Fin (m+1) => adj (m+1) p.1 p.2)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hD]
  omega

theorem l1_faces (n : ℕ) (σ : Fin n → Perm (Fin n)) (h : IsRot n σ) :
    3 * faces n σ ≤ Nat.card (Dart n) ∧
      ((∀ u v, adj n u v → σ (σ v u) v = u) → 3 * faces n σ = Nat.card (Dart n)) := by
  classical
  have hmem : ∀ v u, σ v u ≠ u ↔ adj n v u := by
    intro v u
    rw [← Equiv.Perm.mem_support, (h v).2]; simp
  have hstep : ∀ p : Dart n, adj n p.1.2 (σ p.1.2 p.1.1) := by
    intro p
    have h1 : σ p.1.2 p.1.1 ≠ p.1.1 := (hmem _ _).2 (l1_symm p.2)
    exact (hmem _ _).1 (fun e => h1 ((σ p.1.2).injective e))
  let f0 : Dart n → Dart n := fun p => ⟨(p.1.2, σ p.1.2 p.1.1), hstep p⟩
  have finj : Function.Injective f0 := by
    intro p q e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h2 : p.1.2 = q.1.2 := e'.1
    have h3 : σ p.1.2 p.1.1 = σ q.1.2 q.1.1 := e'.2
    rw [h2] at h3
    exact Subtype.ext (Prod.ext ((σ q.1.2).injective h3) h2)
  let f : Perm (Dart n) := Equiv.ofBijective f0 (Finite.injective_iff_bijective.mp finj)
  have hf : ∀ p, f p = f0 p := fun p => rfl
  let r : Dart n → Dart n → Prop := fun p q => q.1 = (p.1.2, σ p.1.2 p.1.1)
  have hF : faces n σ = Nat.card (Quot r) := rfl
  have hpow : ∀ (k : ℕ) (x : Dart n), Quot.mk r ((f ^ k) x) = Quot.mk r x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      exact (Quot.sound (r := r) (a := x) (b := f x) rfl).symm
  have hsame : ∀ x y : Dart n, Quot.mk r x = Quot.mk r y → f.SameCycle x y := by
    intro x y e
    let L : Quot r → Quotient (Equiv.Perm.SameCycle.setoid f) :=
      Quot.lift (Quotient.mk (Equiv.Perm.SameCycle.setoid f)) (by
        intro a b hab
        apply Quotient.sound
        have : b = f a := Subtype.ext hab
        show f.SameCycle a b
        rw [this]
        exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))
    exact Quotient.exact (congrArg L e)
  have h1 : ∀ x : Dart n, f x ≠ x := by
    intro x e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h2 : x.1.2 = x.1.1 := e'.1
    exact x.2.1 h2.symm
  have h2 : ∀ x : Dart n, f (f x) ≠ x := by
    intro x e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h3 : σ x.1.2 x.1.1 = x.1.1 := e'.1
    exact (hmem _ _).2 (l1_symm x.2) h3
  let g : Quot r × Fin 3 → Dart n := fun c => (f ^ c.2.val) c.1.out
  have ginj : Function.Injective g := by
    rintro ⟨c, i⟩ ⟨d, j⟩ e
    change (f ^ i.val) c.out = (f ^ j.val) d.out at e
    have hcd : c = d := by
      have := congrArg (Quot.mk r) e
      rwa [hpow, hpow, Quot.out_eq, Quot.out_eq] at this
    subst hcd
    have hij : i = j := by
      generalize c.out = x at e
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (exfalso
           simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at e
           first
             | exact h1 x e
             | exact h1 x e.symm
             | exact h2 x e
             | exact h2 x e.symm
             | exact h1 x (f.injective e)
             | exact h1 x (f.injective e).symm)
    rw [hij]
  have hcard : Nat.card (Quot r × Fin 3) = 3 * faces n σ := by
    rw [Nat.card_prod, Nat.card_fin, hF, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [← hcard]
    exact Nat.card_le_card_of_injective g ginj
  · intro tri
    have h3 : f ^ 3 = 1 := by
      ext1 x
      have t1 := tri _ _ x.2
      have t2 := tri _ _ (hstep x)
      rw [t1] at t2
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      apply Subtype.ext
      show (σ (σ x.1.2 x.1.1) x.1.2, σ (σ (σ x.1.2 x.1.1) x.1.2) (σ x.1.2 x.1.1)) = x.1
      rw [t1]
      exact Prod.ext rfl t2
    have gsurj : Function.Surjective g := by
      intro p
      obtain ⟨k, hk⟩ := (hsame (Quot.mk r p).out p (Quot.out_eq _)).exists_nat_pow_eq
      refine ⟨(Quot.mk r p, ⟨k % 3, Nat.mod_lt _ (by omega)⟩), ?_⟩
      show (f ^ (k % 3)) (Quot.mk r p).out = p
      rw [← pow_eq_pow_mod k h3]
      exact hk
    rw [← hcard]
    exact Nat.card_eq_of_bijective g ⟨ginj, gsurj⟩

end Pth

namespace Del
open Equiv

theorem inv_pow {X : Type} (f : Perm X) (P : X → Prop) (hP : ∀ x, P (f x) ↔ P x) (i : ℕ) (x : X) : P ((f ^ i) x) ↔ P x := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih => rw [pow_succ', Perm.mul_apply, hP]; exact ih

theorem fix_mul {X : Type} (f : Perm X) {x : X} {k : ℕ} (h : (f ^ k) x = x) (j : ℕ) : (f ^ (k * j)) x = x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, h, ih]

/-- Orbits of length exactly `k` inside an invariant set. -/
theorem count_free {X : Type} [Finite X] (f : Perm X) (P : X → Prop) (hP : ∀ x, P (f x) ↔ P x) (k : ℕ) (hk : 0 < k)
    (hf : ∀ x, P x → (f ^ k) x = x) (fr : ∀ x, P x → ∀ i, 0 < i → i < k → (f ^ i) x ≠ x) :
    k * Nat.card {c : Quotient (Perm.SameCycle.setoid f) // P c.out} = Nat.card {x // P x} := by
  classical
  let S := Perm.SameCycle.setoid f
  have hpow : ∀ (i : ℕ) (x : X), Quotient.mk S ((f ^ i) x) = Quotient.mk S x := fun i x =>
    Quotient.sound ((Perm.sameCycle_pow_left).2 (Perm.SameCycle.refl _ _))
  have hout : ∀ c : Quotient S, Quotient.mk S c.out = c := Quotient.out_eq
  let g : {c : Quotient S // P c.out} × Fin k → {x // P x} := fun c => ⟨(f ^ c.2.val) c.1.1.out, (inv_pow f P hP _ _).2 c.1.2⟩
  have le : ∀ (x : X), P x → ∀ i j : ℕ, i ≤ j → j < k → (f ^ i) x = (f ^ j) x → i = j := by
    intro x hx i j h1 h2 e
    by_contra c
    apply fr x hx (j - i) (by omega) (by omega)
    apply (f ^ i).injective
    rw [← Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega, e]
  have inj : Function.Injective g := by
    rintro ⟨⟨c, hc⟩, i⟩ ⟨⟨d, hd⟩, j⟩ e
    have e : (f ^ i.val) c.out = (f ^ j.val) d.out := congrArg Subtype.val e
    have cd : c = d := by
      have := congrArg (Quotient.mk S) e
      rwa [hpow, hpow, hout, hout] at this
    subst cd
    have : i = j := by
      apply Fin.ext
      rcases Nat.le_total i.val j.val with h | h
      · exact le _ hc _ _ h j.isLt e
      · exact (le _ hc _ _ h i.isLt e.symm).symm
    rw [this]
  have sur : Function.Surjective g := by
    rintro ⟨x, hx⟩
    have sc : f.SameCycle (Quotient.mk S x).out x := Quotient.exact (hout _)
    obtain ⟨i, hi⟩ := sc.exists_nat_pow_eq
    have hc : P (Quotient.mk S x).out := by rw [← inv_pow f P hP i, hi]; exact hx
    refine ⟨(⟨_, hc⟩, ⟨i % k, Nat.mod_lt _ hk⟩), Subtype.ext ?_⟩
    show (f ^ (i % k)) _ = x
    conv_rhs => rw [← hi, ← Nat.div_add_mod i k, Nat.add_comm, pow_add, Perm.mul_apply, fix_mul f (hf _ hc)]
  have := Nat.card_eq_of_bijective g ⟨inj, sur⟩
  rw [Nat.card_prod, Nat.card_fin, Nat.mul_comm] at this
  exact this

theorem count_mix {X : Type} [Finite X] (f : Perm X) (Q : X → Prop) (hQ : ∀ x, Q (f x) ↔ Q x)
    (h1 : ∀ x, f x ≠ x) (h2 : ∀ x, f (f x) ≠ x) (h3 : ∀ x, ¬ Q x → f (f (f x)) = x) (h4 : ∀ x, Q x → f (f (f (f x))) = x) :
    12 * Nat.card (Quotient (Perm.SameCycle.setoid f)) = 4 * Nat.card X - Nat.card {x // Q x} := by
  classical
  have p1 : ∀ x, (f ^ 1) x = f x := fun x => rfl
  have p2 : ∀ x, (f ^ 2) x = f (f x) := fun x => rfl
  have p3 : ∀ x, (f ^ 3) x = f (f (f x)) := fun x => rfl
  have p4 : ∀ x, (f ^ 4) x = f (f (f (f x))) := fun x => rfl
  have a := count_free f Q hQ 4 (by omega) (fun x hx => by rw [p4]; exact h4 x hx) (by
    intro x hx i i0 i4
    interval_cases i
    · rw [p1]; exact h1 x
    · rw [p2]; exact h2 x
    · rw [p3]; intro e
      have := h4 x hx
      rw [e] at this; exact h1 x this)
  have b := count_free f (fun x => ¬ Q x) (fun x => not_congr (hQ x)) 3 (by omega) (fun x hx => by rw [p3]; exact h3 x hx) (by
    intro x hx i i0 i4
    interval_cases i
    · rw [p1]; exact h1 x
    · rw [p2]; exact h2 x)
  have c := Nat.card_congr (Equiv.sumCompl (fun c : Quotient (Perm.SameCycle.setoid f) => Q c.out))
  have d := Nat.card_congr (Equiv.sumCompl Q)
  rw [Nat.card_sum] at c d
  omega

/-- Delete a set `Dl` of pairwise disjoint edges from a triangular rotation of `A`. -/
theorem del {n : ℕ} (A Dl : Fin n → Fin n → Prop) (P : Fin n × Fin n → Prop) (hP : ∀ p, P p ↔ (A p.1 p.2 ∧ ¬ Dl p.1 p.2))
    (As : ∀ a b, A a b → A b a) (Ai : ∀ a, ¬ A a a) (Ds : ∀ a b, Dl a b → Dl b a) (DA : ∀ a b, Dl a b → A a b)
    (Du : ∀ a b c, Dl a b → Dl a c → b = c) (τ : Fin n → Perm (Fin n)) (cyc : ∀ v, (τ v).IsCycle)
    (supp : ∀ v u, τ v u ≠ u ↔ A v u) (tri : ∀ u v, A u v → τ (τ v u) v = u) (deg : ∀ v z, A v z → τ v (τ v z) ≠ z) :
    ∃ σ : Fin n → Perm (Fin n), (∀ v, (σ v).IsCycle) ∧ (∀ v u, σ v u ≠ u ↔ P (v, u)) ∧
      ∃ f : Perm {p // P p}, (∀ x, (f x).1 = (x.1.2, σ x.1.2 x.1.1)) ∧
        6 * Nat.card (Quotient (Perm.SameCycle.setoid f)) + Nat.card {p : Fin n × Fin n // Dl p.1 p.2} = 2 * Nat.card {p // P p} := by
  classical
  have ex : ∀ v, ∃ t : Perm (Fin n), t.IsCycle ∧ (∀ u, ¬ Dl v u → ¬ Dl v (τ v u) → t u = τ v u) ∧
      (∀ u, Dl v (τ v u) → t u = τ v (τ v u)) ∧ (∀ u, Dl v u → t u = u) := by
    intro v
    by_cases h : ∃ z, Dl v z
    · obtain ⟨z, hz⟩ := h
      have hA := DA _ _ hz
      refine ⟨swap z (τ v z) * τ v, (cyc v).swap_mul ((supp v z).2 hA) (deg v z hA), ?_, ?_, ?_⟩
      · intro u h1 h2
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne]
        · intro e; exact h2 (e ▸ hz)
        · intro e; exact h1 ((τ v).injective e ▸ hz)
      · intro u h
        rw [Perm.mul_apply, Du _ _ _ h hz, swap_apply_left]
      · intro u h
        rw [Perm.mul_apply, Du _ _ _ h hz, swap_apply_right]
    · exact ⟨τ v, cyc v, fun _ _ _ => rfl, fun u h' => absurd ⟨_, h'⟩ h, fun u h' => absurd ⟨_, h'⟩ h⟩
  choose σ sc s1 s2 s3 using ex
  have An : ∀ v u, A v u → A v (τ v u) := by
    intro v u h
    exact (supp v _).1 (fun e => (supp v u).2 h ((τ v).injective e))
  have ss : ∀ v u, σ v u ≠ u ↔ P (v, u) := by
    intro v u
    rw [hP]
    by_cases h : Dl v u
    · exact ⟨fun e => absurd (s3 v u h) e, fun e => absurd h e.2⟩
    · by_cases h' : Dl v (τ v u)
      · have hA : A v u := by
          by_contra c
          have : τ v u = u := by by_contra c'; exact c ((supp v u).1 c')
          rw [this] at h'; exact h h'
        rw [s2 v u h']
        exact ⟨fun _ => ⟨hA, h⟩, fun _ => deg v u hA⟩
      · rw [s1 v u h h', supp]
        exact ⟨fun e => ⟨e, h⟩, fun e => e.1⟩
  refine ⟨σ, sc, ss, ?_⟩
  have Ps : ∀ a b, P (a, b) → P (b, a) := by
    intro a b h
    rw [hP] at h ⊢
    exact ⟨As _ _ h.1, fun e => h.2 (Ds _ _ e)⟩
  have f0ok : ∀ x : {p // P p}, P (x.1.2, σ x.1.2 x.1.1) := by
    intro x
    have h := (ss _ _).2 (Ps _ _ x.2)
    exact (ss _ _).1 (fun e => h ((σ _).injective e))
  let f0 : {p // P p} → {p // P p} := fun x => ⟨_, f0ok x⟩
  have finj : Function.Injective f0 := by
    intro p q e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h2 : p.1.2 = q.1.2 := e'.1
    have h3 : σ p.1.2 p.1.1 = σ q.1.2 q.1.1 := e'.2
    rw [h2] at h3
    exact Subtype.ext (Prod.ext ((σ q.1.2).injective h3) h2)
  let f : Perm {p // P p} := Equiv.ofBijective f0 (Finite.injective_iff_bijective.mp finj)
  have hf : ∀ x, (f x).1 = (x.1.2, σ x.1.2 x.1.1) := fun x => rfl
  refine ⟨f, hf, ?_⟩
  -- the triangles before the deletion
  obtain ⟨F, hF⟩ : ∃ F : Fin n × Fin n → Fin n × Fin n, ∀ p, F p = (p.2, τ p.2 p.1) := ⟨_, fun _ => rfl⟩
  let Ap : Fin n × Fin n → Prop := fun p => A p.1 p.2
  let D : Fin n × Fin n → Prop := fun p => Dl p.1 p.2
  have FA : ∀ p, Ap p → Ap (F p) := by intro p h; rw [hF]; exact An _ _ (As _ _ h)
  have T : ∀ p, Ap p → F (F (F p)) = p := by
    rintro ⟨u, v⟩ h
    have t1 := tri u v h
    have t2 := tri v (τ v u) (An _ _ (As _ _ h))
    rw [t1] at t2
    rw [hF, hF, hF]
    simp only [t1, t2]
  have one : ∀ p, Ap p → D p → ¬ D (F p) := by
    rintro ⟨a, b⟩ h h1 h2
    rw [hF] at h2
    have : τ b a = a := Du b _ _ h2 (Ds _ _ h1)
    exact (supp b a).2 (As _ _ h) this
  have one' : ∀ p, Ap p → D p → ¬ D (F (F p)) := by
    intro p h h1 h2
    apply one _ (FA _ (FA _ h)) h2
    rw [T p h]; exact h1
  have xA : ∀ x : {p // P p}, Ap x.1 ∧ ¬ D x.1 := fun x => (hP _).1 x.2
  have g1 : ∀ x : {p // P p}, ¬ D (F x.1) → (f x).1 = F x.1 := by
    intro x h
    rw [hF] at h
    rw [hf, hF, s1 _ _ (fun e => (xA x).2 (Ds _ _ e)) h]
  have g2 : ∀ x : {p // P p}, D (F x.1) → (f x).1 = F (F x.1).swap := by
    intro x h
    rw [hF] at h
    rw [hf, hF, hF, s2 _ _ h]; rfl
  have sA : ∀ p, Ap p → Ap p.swap := fun p h => As _ _ h
  have sD : ∀ p, D p → D p.swap := fun p h => Ds _ _ h
  have c4 : ∀ x : {p // P p}, D (F x.1) → f (f (f (f x))) = x := by
    intro x h
    have hA := (xA x).1
    have e1 := g2 x h
    have yA : Ap (F x.1).swap := sA _ (FA _ hA)
    have yD : D (F x.1).swap := sD _ h
    have e2 := g1 (f x) (by rw [e1]; exact one' _ yA yD)
    rw [e1] at e2
    have e3 := g2 (f (f x)) (by rw [e2, T _ yA]; exact yD)
    rw [e2, T _ yA, Prod.swap_swap] at e3
    have e4 := g1 (f (f (f x))) (by rw [e3, T _ hA]; exact (xA x).2)
    rw [e3, T _ hA] at e4
    exact Subtype.ext e4
  let Q : {p // P p} → Prop := fun x => D (F x.1) ∨ D (F (F x.1))
  have hQ : ∀ x, Q (f x) ↔ Q x := by
    intro x
    have hA := (xA x).1
    by_cases h : D (F x.1)
    · refine ⟨fun _ => .inl h, fun _ => .inr ?_⟩
      rw [g2 x h, T _ (sA _ (FA _ hA))]; exact sD _ h
    · show D (F (f x).1) ∨ D (F (F (f x).1)) ↔ _
      rw [g1 x h, T _ hA]
      constructor
      · rintro (e | e)
        · exact .inr e
        · exact absurd e (xA x).2
      · rintro (e | e)
        · exact absurd e h
        · exact .inl e
  have key := count_mix f Q hQ
    (by
      intro x e
      have := congrArg (fun y => y.1.1) e
      simp only [hf] at this
      have h := (xA x).1
      have h' : A x.1.1 x.1.2 := h
      rw [this] at h'; exact Ai _ h')
    (by
      intro x e
      have := congrArg (fun y => y.1.1) e
      rw [show (f (f x)).1.1 = (f x).1.2 by rw [hf]] at this
      have h2 : σ x.1.2 x.1.1 = x.1.1 := by rw [hf] at this; exact this
      exact (ss _ _).2 (Ps _ _ x.2) h2)
    (by
      intro x h
      have h1 : ¬ D (F x.1) := fun e => h (.inl e)
      have h2 : ¬ D (F (F x.1)) := fun e => h (.inr e)
      have hA := (xA x).1
      have e1 := g1 x h1
      have e2 := g1 (f x) (by rw [e1]; exact h2)
      rw [e1] at e2
      have e3 := g1 (f (f x)) (by rw [e2, T _ hA]; exact (xA x).2)
      rw [e2, T _ hA] at e3
      exact Subtype.ext e3)
    (by
      intro x h
      by_cases h1 : D (F x.1)
      · exact c4 x h1
      · have h2 : D (F (F x.1)) := h.resolve_left h1
        exact f.injective (c4 (f x) (by rw [g1 x h1]; exact h2)))
  -- each deleted dart gives two darts of quadrilaterals
  have okD : ∀ d : {p : Fin n × Fin n // D p}, Ap d.1 ∧ P (F d.1) ∧ P (F (F d.1)) := by
    intro d
    have hA : Ap d.1 := DA _ _ d.2
    exact ⟨hA, (hP _).2 ⟨FA _ hA, one _ hA d.2⟩, (hP _).2 ⟨FA _ (FA _ hA), one' _ hA d.2⟩⟩
  let g : {p : Fin n × Fin n // D p} ⊕ {p : Fin n × Fin n // D p} → {x // Q x} := fun s => match s with
    | .inl d => ⟨⟨_, (okD d).2.2⟩, .inl (by show D (F (F (F d.1))); rw [T _ (okD d).1]; exact d.2)⟩
    | .inr d => ⟨⟨_, (okD d).2.1⟩, .inr (by show D (F (F (F d.1))); rw [T _ (okD d).1]; exact d.2)⟩
  have gb : Function.Bijective g := by
    constructor
    · have cr : ∀ d e : {p : Fin n × Fin n // D p}, F (F d.1) ≠ F e.1 := by
        intro d e h
        have := congrArg F h
        rw [T _ (okD d).1] at this
        exact one' _ (okD e).1 e.2 (this ▸ d.2)
      rintro (d | d) (e | e) h
      · have h : F (F d.1) = F (F e.1) := congrArg (fun z => z.1.1) h
        have := congrArg F h
        rw [T _ (okD d).1, T _ (okD e).1] at this
        rw [Subtype.ext this]
      · exact absurd (congrArg (fun z => z.1.1) h) (cr d e)
      · exact absurd (congrArg (fun z => z.1.1) h).symm (cr e d)
      · have h : F d.1 = F e.1 := congrArg (fun z => z.1.1) h
        have := congrArg (fun z => F (F z)) h
        simp only [T _ (okD d).1, T _ (okD e).1] at this
        rw [Subtype.ext this]
    · rintro ⟨x, hx⟩
      by_cases h : D (F x.1)
      · exact ⟨.inl ⟨_, h⟩, Subtype.ext (Subtype.ext (T _ (xA x).1))⟩
      · exact ⟨.inr ⟨_, hx.resolve_left h⟩, Subtype.ext (Subtype.ext (T _ (xA x).1))⟩
  have cg := Nat.card_eq_of_bijective g gb
  rw [Nat.card_sum] at cg
  have cQ : Nat.card {x // Q x} ≤ Nat.card {p // P p} := Nat.card_le_card_of_injective _ Subtype.val_injective
  have cD : Nat.card {p : Fin n × Fin n // D p} = Nat.card {p : Fin n × Fin n // Dl p.1 p.2} := rfl
  omega

/-! The four missing paths `0 … b1`, `b1+1 … b2`, `b2+1 … b3`, `b3+1 … n-1`. -/

/-- Neighbours along the numbering, but for the three steps after `b1`, `b2` and `b3`, are the missing edges. -/
def Br (b1 b2 b3 i j : ℕ) : Prop := i ≠ j ∧ (i + 1 = j → i = b1 ∨ i = b2 ∨ i = b3) ∧ (j + 1 = i → j = b1 ∨ j = b2 ∨ j = b3)

theorem deg_ok {n b1 b2 b3 : ℕ} (hn : 8 ≤ n) (τ : Fin n → Perm (Fin n)) (cyc : ∀ v, (τ v).IsCycle)
    (supp : ∀ v u, τ v u ≠ u ↔ Br b1 b2 b3 v.val u.val) (v z : Fin n) (h : Br b1 b2 b3 v.val z.val) : τ v (τ v z) ≠ z := by
  intro e
  have all : ∀ u, Br b1 b2 b3 v.val u.val → u = z ∨ u = τ v z := by
    intro u hu
    obtain ⟨i, hi⟩ := (cyc v).exists_pow_eq ((supp v z).2 h) ((supp v u).2 hu)
    have : ∀ i : ℕ, (τ v ^ i) z = z ∨ (τ v ^ i) z = τ v z := by
      intro i
      induction i with
      | zero => exact .inl rfl
      | succ i ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with ih | ih
        · exact .inr (by rw [ih])
        · exact .inl (by rw [ih, e])
    rw [← hi]; exact this i
  generalize τ v z = c at all
  have al : ∀ k, k < 8 → (k = v.val ∨ k + 1 = v.val ∨ v.val + 1 = k) ∨ k = z.val ∨ k = c.val := by
    intro k hk
    by_cases b : k = v.val ∨ k + 1 = v.val ∨ v.val + 1 = k
    · exact .inl b
    · rcases all ⟨k, by omega⟩ (by unfold Br; simp only; omega) with e | e
      · exact .inr (.inl (congrArg Fin.val e))
      · exact .inr (.inr (congrArg Fin.val e))
  have a0 := al 0 (by omega); have a1 := al 1 (by omega); have a2 := al 2 (by omega); have a3 := al 3 (by omega)
  have a4 := al 4 (by omega); have a5 := al 5 (by omega); have a6 := al 6 (by omega); have a7 := al 7 (by omega)
  omega

theorem card_list {n : ℕ} (Dl : Fin n → Fin n → Prop) (l : List (Fin n × Fin n)) (hl : l.Nodup)
    (h : ∀ p, Dl p.1 p.2 ↔ p ∈ l) : Nat.card {p : Fin n × Fin n // Dl p.1 p.2} = l.length := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun p => p ∈ l.toFinset) (fun p => by rw [h, List.mem_toFinset]))]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hl]

set_option maxHeartbeats 4000000 in
/-- The cycle complement: four more edges are deleted. -/
theorem cycle_of_br {n b1 b2 b3 : ℕ} (hn : 8 ≤ n) (hb : 1 ≤ b1 ∧ b1 + 2 ≤ b2 ∧ b2 + 2 ≤ b3 ∧ b3 + 3 ≤ n) (τ : Fin n → Perm (Fin n))
    (cyc : ∀ v, (τ v).IsCycle) (supp : ∀ v u, τ v u ≠ u ↔ Br b1 b2 b3 v.val u.val)
    (tri : ∀ u v : Fin n, Br b1 b2 b3 u.val v.val → τ (τ v u) v = u) :
    ∃ r : Perm (OMA.S_oeis_a394083.Dart n), OMA.S_oeis_a394083.IsRotation r ∧ 3 * OMA.S_oeis_a394083.faces r + 4 = n * (n - 3) := by
  let S : ℕ → ℕ → Prop := fun a b => (a = b1 ∧ b = b1 + 1) ∨ (a = b2 ∧ b = b2 + 1) ∨ (a = b3 ∧ b = b3 + 1) ∨ (a = n - 1 ∧ b = 0)
  let Dl : Fin n → Fin n → Prop := fun a b => S a.val b.val ∨ S b.val a.val
  obtain ⟨σ, sc, ss, f, hf, hc⟩ := del (fun a b : Fin n => Br b1 b2 b3 a.val b.val) Dl
    (fun e => e.1 ≠ e.2 ∧ (e.1.val + 1) % n ≠ e.2.val ∧ (e.2.val + 1) % n ≠ e.1.val)
    (by
      rintro ⟨a, b⟩
      have ha := a.isLt; have hb' := b.isLt
      show ((a ≠ b ∧ (a.val + 1) % n ≠ b.val ∧ (b.val + 1) % n ≠ a.val) ↔ (Br b1 b2 b3 a.val b.val ∧ ¬ (S a.val b.val ∨ S b.val a.val)))
      rw [CycBridge.next_eq ha, CycBridge.next_eq hb', Ne, Fin.ext_iff]
      generalize a.val = x at *
      generalize b.val = y at *
      constructor
      · rintro ⟨h1, h2, h3⟩
        have h2' : x + 1 ≠ y := by intro e; rw [if_pos (by omega)] at h2; exact h2 e
        have h3' : y + 1 ≠ x := by intro e; rw [if_pos (by omega)] at h3; exact h3 e
        refine ⟨⟨h1, fun e => absurd e h2', fun e => absurd e h3'⟩, ?_⟩
        rintro ((⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩))
        · omega
        · omega
        · omega
        · rw [if_neg (by omega)] at h2; exact h2 e2.symm
        · omega
        · omega
        · omega
        · rw [if_neg (by omega)] at h3; exact h3 e2.symm
      · rintro ⟨⟨h1, h2, h3⟩, h⟩
        refine ⟨h1, fun e => ?_, fun e => ?_⟩
        · by_cases c : ¬ x + 1 < n
          · rw [if_neg c] at e; exact h (Or.inl (Or.inr (Or.inr (Or.inr ⟨by omega, e.symm⟩))))
          · rw [if_pos (not_not.mp c)] at e
            rcases h2 e with k | k | k
            · exact h (Or.inl (Or.inl ⟨k, by omega⟩))
            · exact h (Or.inl (Or.inr (Or.inl ⟨k, by omega⟩)))
            · exact h (Or.inl (Or.inr (Or.inr (Or.inl ⟨k, by omega⟩))))
        · by_cases c : ¬ y + 1 < n
          · rw [if_neg c] at e; exact h (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, e.symm⟩))))
          · rw [if_pos (not_not.mp c)] at e
            rcases h3 e with k | k | k
            · exact h (Or.inr (Or.inl ⟨k, by omega⟩))
            · exact h (Or.inr (Or.inr (Or.inl ⟨k, by omega⟩)))
            · exact h (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, by omega⟩)))))
    (by intro a b h; unfold Br at *; omega) (by intro a h; unfold Br at h; omega)
    (by intro a b h; exact h.symm)
    (by intro a b h; have ha := a.isLt; have hb' := b.isLt; rcases h with (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩) <;> (refine ⟨?_, ?_, ?_⟩ <;> omega))
    (by intro a b c h h'; have ha := a.isLt; have hb' := b.isLt; have hc' := c.isLt; apply Fin.ext; rcases h with (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩) <;>
      rcases h' with (⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩) | (⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩) <;> omega)
    τ cyc supp tri (deg_ok hn τ cyc supp)
  have cd : Nat.card {p : Fin n × Fin n // Dl p.1 p.2} = 8 := by
    let z : ℕ → Fin n := fun k => ⟨k % n, Nat.mod_lt _ (by omega)⟩
    have hz : ∀ k, k < n → (z k).val = k := fun k hk => Nat.mod_eq_of_lt hk
    have h1 := hz b1 (by omega); have h2 := hz (b1+1) (by omega); have h3 := hz b2 (by omega)
    have h4 := hz (b2+1) (by omega); have h5 := hz (n-1) (by omega); have h6 := hz 0 (by omega); have h7 := hz b3 (by omega); have h8 := hz (b3+1) (by omega)
    refine card_list Dl [(z b1, z (b1+1)), (z (b1+1), z b1), (z b2, z (b2+1)), (z (b2+1), z b2), (z b3, z (b3+1)), (z (b3+1), z b3), (z (n-1), z 0), (z 0, z (n-1))] ?_ ?_
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.ext_iff, h1, h2, h3, h4, h5, h6, h7, h8, List.nodup_nil, not_false_eq_true, and_true]
      and_intros <;> omega
    · rintro ⟨a, b⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.ext_iff, h1, h2, h3, h4, h5, h6, h7, h8, Dl, S]
      constructor
      · rintro ((⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩)) <;> simp [e1, e2]
      · rintro (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩) <;> simp [e1, e2]
  have dc := CycBridge.dart_card hn
  -- the rotation as a permutation of darts
  have r0ok : ∀ d : OMA.S_oeis_a394083.Dart n, σ d.1.1 d.1.2 ≠ σ d.1.1 (σ d.1.1 d.1.2) := fun d e =>
    (ss _ _).2 d.2 ((σ _).injective e).symm
  let r0 : OMA.S_oeis_a394083.Dart n → OMA.S_oeis_a394083.Dart n := fun d =>
    ⟨(d.1.1, σ d.1.1 d.1.2), (ss _ _).1 (r0ok d).symm⟩
  have r0i : Function.Injective r0 := by
    intro a b e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h1 : a.1.1 = b.1.1 := e'.1
    have h2 : σ a.1.1 a.1.2 = σ b.1.1 b.1.2 := e'.2
    rw [h1] at h2
    exact Subtype.ext (Prod.ext h1 ((σ _).injective h2))
  let r : Perm (OMA.S_oeis_a394083.Dart n) := Equiv.ofBijective r0 (Finite.injective_iff_bijective.mp r0i)
  have hr : ∀ d, (r d).1 = (d.1.1, σ d.1.1 d.1.2) := fun d => rfl
  have rp : ∀ (i : ℕ) d, ((r ^ i) d).1 = (d.1.1, (σ d.1.1 ^ i) d.1.2) := by
    intro i d
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Perm.mul_apply, hr, ih, pow_succ', Perm.mul_apply]
  refine ⟨r, ⟨fun d => rfl, ?_⟩, ?_⟩
  · intro d e h
    have he : σ d.1.1 e.1.2 ≠ e.1.2 := by rw [h]; exact (ss _ _).2 e.2
    obtain ⟨i, hi⟩ := (sc d.1.1).exists_pow_eq ((ss _ _).2 d.2) he
    refine ⟨(i : ℤ), ?_⟩
    rw [zpow_natCast]
    apply Subtype.ext
    rw [rp, hi]; exact Prod.ext h rfl
  · have : r * OMA.S_oeis_a394083.reversal n = f := by
      ext1 x
      apply Subtype.ext
      rw [hf]; rfl
    have hF : OMA.S_oeis_a394083.faces r = Nat.card (Quotient (Perm.SameCycle.setoid f)) := by
      unfold OMA.S_oeis_a394083.faces; rw [this]
    rw [← hF, cd] at hc
    have dc' : Nat.card (OMA.S_oeis_a394083.Dart n) = n * (n-3) := dc
    have hc' : 6 * OMA.S_oeis_a394083.faces r + 8 = 2 * Nat.card (OMA.S_oeis_a394083.Dart n) := hc
    omega

end Del
end

section
open Equiv

/-- `σ` is a rotation system of the graph `G` all of whose faces are triangles. -/
structure TriRot {V : Type} (G : V → V → Prop) (σ : V → Perm V) : Prop where
  cyc : ∀ v, (σ v).IsCycle
  supp : ∀ v u, σ v u ≠ u ↔ G v u
  tri : ∀ u v, G u v → σ (σ v u) v = u

namespace C7

lemma ins_vals {V : Type} [DecidableEq V] (f : Perm V) {y x w : V} (h1 : f y = x) (h2 : f w = w)
    (hyx : y ≠ x) (hwx : w ≠ x) :
    (swap w x * f) y = w ∧ (swap w x * f) w = x ∧ ∀ a, a ≠ y → a ≠ w → (swap w x * f) a = f a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Perm.mul_apply, h1, swap_apply_right]
  · rw [Perm.mul_apply, h2, swap_apply_left]
  · intro a hay haw
    rw [Perm.mul_apply]
    apply swap_apply_of_ne_of_ne
    · intro e; exact haw (f.injective (e.trans h2.symm))
    · intro e; exact hay (f.injective (e.trans h1.symm))

lemma ins_cyc {V : Type} [DecidableEq V] (f : Perm V) (hf : f.IsCycle) {y x w : V} (h1 : f y = x)
    (h2 : f w = w) (hyx : y ≠ x) (hwx : w ≠ x) : (swap w x * f).IsCycle := by
  obtain ⟨gy, gw, go⟩ := ins_vals f h1 h2 hyx hwx
  set g := swap w x * f with hg
  have hfx : f x ≠ x := fun e => hyx (f.injective (h1.trans e.symm))
  have hxy : Perm.SameCycle g x y := by
    have : Perm.SameCycle g y (g (g y)) :=
      Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl g y))
    rw [gy, gw] at this
    exact this.symm
  have step : ∀ b, b ≠ w → (Perm.SameCycle g x b ↔ Perm.SameCycle g x (f b)) := by
    intro b hb
    by_cases e : b = y
    · subst e
      rw [h1]
      exact ⟨fun _ => Perm.SameCycle.refl g x, fun _ => hxy⟩
    · rw [← go b e hb]
      exact Perm.sameCycle_apply_right.symm
  have mov : ∀ i : ℤ, (f ^ i) x ≠ w := by
    intro i e
    have h3 : (f ^ i) (f x) = (f ^ i) x := by
      have : f ((f ^ i) x) = (f ^ i) x := by rw [e, h2]
      rw [← Perm.mul_apply, ← zpow_one_add, add_comm, zpow_add_one, Perm.mul_apply] at this
      exact this
    exact hfx ((f ^ i).injective h3)
  have all : ∀ i : ℤ, Perm.SameCycle g x ((f ^ i) x) := by
    intro i
    induction i using Int.induction_on with
    | zero => exact Perm.SameCycle.refl g x
    | succ n ih =>
      rw [add_comm, zpow_one_add, Perm.mul_apply]
      exact (step _ (mov _)).1 ih
    | pred n ih =>
      have e : f ((f ^ (-(n:ℤ) - 1)) x) = (f ^ (-(n:ℤ))) x := by
        rw [← Perm.mul_apply, ← zpow_one_add]
        congr 2
        ring
      apply (step _ (mov _)).2
      rw [e]
      exact ih
  refine ⟨x, ?_, ?_⟩
  · intro e
    by_cases hxw : x = y
    · exact hyx hxw.symm
    · rw [go x hxw hwx.symm] at e
      exact hfx e
  · intro b hb
    by_cases e : b = w
    · subst e
      have : Perm.SameCycle g b (g b) := Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl g b)
      rw [gw] at this
      exact this.symm
    · have hfb : f b ≠ b := by
        by_cases e' : b = y
        · subst e'; rw [h1]; exact hyx.symm
        · rw [← go b e' e]; exact hb
      obtain ⟨i, hi⟩ := hf.sameCycle hfx hfb
      rw [← hi]
      exact all i

/-! ### Edits of one rotation, on labels -/

/-- `(true, p, x, s)`: delete `x` between `p` and `s`; `(false, p, w, x)`: insert `w` between `p` and `x`. -/
abbrev Op := Bool × ℕ × ℕ × ℕ

def step (K : List (ℕ × ℕ)) : Op → List (ℕ × ℕ)
  | (true, p, x, s) => K.map fun k => if k.1 = p then (p, s) else if k.1 = x then (x, x) else k
  | (false, p, w, x) => K.map fun k => if k.1 = p then (p, w) else if k.1 = w then (w, x) else k

def okS (K : List (ℕ × ℕ)) : Op → Prop
  | (true, p, x, s) => (p, x) ∈ K ∧ (x, s) ∈ K ∧ p ≠ x ∧ p ≠ s ∧ x ≠ s
  | (false, p, w, x) => (p, x) ∈ K ∧ (w, w) ∈ K ∧ p ≠ x ∧ w ≠ x

instance (K : List (ℕ × ℕ)) (o : Op) : Decidable (okS K o) := by
  rcases o with ⟨b, p, x, s⟩
  cases b <;> (unfold okS; infer_instance)

def run : List (ℕ × ℕ) → List Op → Option (List (ℕ × ℕ))
  | K, [] => some K
  | K, o :: os => if okS K o then run (step K o) os else none

/-- `g` is one cycle, has the values `K` on labels and agrees with `h` elsewhere. -/
structure Inv {V : Type} (N : ℕ) (e : ℕ → V) (h : V → V) (K : List (ℕ × ℕ)) (g : Perm V) : Prop where
  cyc : g.IsCycle
  bd : ∀ k ∈ K, k.1 < N ∧ k.2 < N
  val : ∀ k ∈ K, g (e k.1) = e k.2
  out : ∀ u, (∀ k ∈ K, u ≠ e k.1) → g u = h u

lemma step_inv {V : Type} [DecidableEq V] {N : ℕ} {e : ℕ → V} (he : ∀ i < N, ∀ j < N, e i = e j → i = j)
    {h : V → V} {K : List (ℕ × ℕ)} {g : Perm V} (I : Inv N e h K g) (o : Op) (ok : okS K o) :
    ∃ g', Inv N e h (step K o) g' := by
  rcases o with ⟨b, p, x, s⟩
  cases b
  · obtain ⟨h1, h2, h3, h4⟩ := ok
    have bp := (I.bd _ h1).1; have bx := (I.bd _ h2).1; have bs := (I.bd _ h1).2
    simp only at bp bx bs
    have v1 := I.val _ h1; have v2 := I.val _ h2
    simp only at v1 v2
    have n1 : e p ≠ e s := fun E => h3 (he _ bp _ bs E)
    have n2 : e x ≠ e s := fun E => h4 (he _ bx _ bs E)
    obtain ⟨a1, a2, a3⟩ := ins_vals g v1 v2 n1 n2
    refine ⟨swap (e x) (e s) * g, ins_cyc g I.cyc v1 v2 n1 n2, ?_, ?_, ?_⟩
    · intro k hk
      simp only [step, List.mem_map] at hk
      obtain ⟨k0, hk0, rfl⟩ := hk
      split_ifs
      · exact ⟨bp, bx⟩
      · exact ⟨bx, bs⟩
      · exact I.bd _ hk0
    · intro k hk
      simp only [step, List.mem_map] at hk
      obtain ⟨k0, hk0, rfl⟩ := hk
      split_ifs with c1 c2
      · exact a1
      · exact a2
      · rw [a3 _ (fun E => c1 (he _ (I.bd _ hk0).1 _ bp E)) (fun E => c2 (he _ (I.bd _ hk0).1 _ bx E))]
        exact I.val _ hk0
    · intro u hu
      have key : ∀ k ∈ K, u ≠ e k.1 := by
        intro k hk
        have := hu _ (List.mem_map.2 ⟨k, hk, rfl⟩)
        split_ifs at this with c1 c2
        · rw [c1]; exact this
        · rw [c2]; exact this
        · exact this
      rw [a3 u (key _ h1) (key _ h2)]
      exact I.out u key
  · obtain ⟨h1, h2, h3, h4, h5⟩ := ok
    have bp := (I.bd _ h1).1; have bx := (I.bd _ h1).2; have bs := (I.bd _ h2).2
    simp only at bp bx bs
    have v1 := I.val _ h1; have v2 := I.val _ h2
    simp only at v1 v2
    have n1 : e p ≠ e s := fun E => h4 (he _ bp _ bs E)
    have n2 : e x ≠ e s := fun E => h5 (he _ bx _ bs E)
    have n3 : e p ≠ e x := fun E => h3 (he _ bp _ bx E)
    have a1 : (swap (e x) (e s) * g) (e p) = e s := by rw [Perm.mul_apply, v1, swap_apply_left]
    have a2 : (swap (e x) (e s) * g) (e x) = e x := by rw [Perm.mul_apply, v2, swap_apply_right]
    have a3 : ∀ a, a ≠ e p → a ≠ e x → (swap (e x) (e s) * g) a = g a := by
      intro a c1 c2
      rw [Perm.mul_apply]
      apply swap_apply_of_ne_of_ne
      · intro E; exact c1 (g.injective (E.trans v1.symm))
      · intro E; exact c2 (g.injective (E.trans v2.symm))
    have hc : (swap (e x) (e s) * g).IsCycle := by
      have c1 : g (e x) ≠ e x := by rw [v2]; exact n2.symm
      have c2 : g (g (e x)) ≠ e x := by
        intro E
        rw [v2, ← v1] at E
        exact n1 (g.injective E).symm
      have := I.cyc.swap_mul c1 c2
      rwa [v2] at this
    refine ⟨swap (e x) (e s) * g, hc, ?_, ?_, ?_⟩
    · intro k hk
      simp only [step, List.mem_map] at hk
      obtain ⟨k0, hk0, rfl⟩ := hk
      split_ifs
      · exact ⟨bp, bs⟩
      · exact ⟨bx, bx⟩
      · exact I.bd _ hk0
    · intro k hk
      simp only [step, List.mem_map] at hk
      obtain ⟨k0, hk0, rfl⟩ := hk
      split_ifs with c1 c2
      · exact a1
      · exact a2
      · rw [a3 _ (fun E => c1 (he _ (I.bd _ hk0).1 _ bp E)) (fun E => c2 (he _ (I.bd _ hk0).1 _ bx E))]
        exact I.val _ hk0
    · intro u hu
      have key : ∀ k ∈ K, u ≠ e k.1 := by
        intro k hk
        have := hu _ (List.mem_map.2 ⟨k, hk, rfl⟩)
        split_ifs at this with c1 c2
        · rw [c1]; exact this
        · rw [c2]; exact this
        · exact this
      rw [a3 u (key _ h1) (key _ h2)]
      exact I.out u key

lemma run_inv {V : Type} [DecidableEq V] {N : ℕ} {e : ℕ → V} (he : ∀ i < N, ∀ j < N, e i = e j → i = j)
    {h : V → V} (os : List Op) : ∀ {K K' : List (ℕ × ℕ)} {g : Perm V}, Inv N e h K g → run K os = some K' →
    ∃ g', Inv N e h K' g' := by
  induction os with
  | nil => intro K K' g I r; simp only [run, Option.some.injEq] at r; exact ⟨g, r ▸ I⟩
  | cons o os ih =>
    intro K K' g I r
    simp only [run] at r
    split_ifs at r with c
    obtain ⟨g', I'⟩ := step_inv he I o c
    exact ih I' r

/-! ### The patch -/

abbrev Cor := ℕ × ℕ × ℕ

def key (C : List Cor) (a b : ℕ) : Prop := ∃ t ∈ C, t.1 = a ∧ t.2.1 = b
instance (C : List Cor) (a b : ℕ) : Decidable (key C a b) := by unfold key; infer_instance

/-- Values of the rotation at `a` on its labelled neighbours before the patch. -/
def K0 (C0 C1 : List Cor) (a : ℕ) : List (ℕ × ℕ) :=
  (C0.filter fun t => t.1 = a).map (fun t => t.2) ++
  ((C1.filter fun t => t.1 = a ∧ ¬ key C0 t.1 t.2.1).map fun t => (t.2.1, t.2.1))

/-- The combinatorial conditions on the corners removed (`C0`) and added (`C1`). -/
structure Chk (N : ℕ) (C0 C1 : List Cor) (new del : List (ℕ × ℕ)) : Prop where
  b0 : ∀ t ∈ C0, t.1 < N ∧ t.2.1 < N ∧ t.2.2 < N ∧ t.2.1 ≠ t.2.2
  b1 : ∀ t ∈ C1, t.1 < N ∧ t.2.1 < N ∧ t.2.2 < N ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.1
  r0 : ∀ t ∈ C0, (t.2.1, t.2.2, t.1) ∈ C0
  r1 : ∀ t ∈ C1, (t.2.1, t.2.2, t.1) ∈ C1
  u1 : ∀ t ∈ C1, ∀ t' ∈ C1, t.1 = t'.1 → t.2.1 = t'.2.1 → t.2.2 = t'.2.2
  k3 : ∀ t ∈ C1, key C1 t.1 t.2.2 ∨ (¬ key C0 t.1 t.2.2 ∧ key C0 t.2.2 t.1)
  k4 : ∀ t ∈ C0, ¬ key C1 t.1 t.2.1 → key C0 t.2.1 t.1
  n1 : ∀ t ∈ C1, ¬ key C0 t.1 t.2.1 → (t.1, t.2.1) ∈ new
  n2 : ∀ p ∈ new, key C1 p.1 p.2 ∧ ¬ key C0 p.1 p.2
  d1 : ∀ t ∈ C0, ¬ key C1 t.1 t.2.1 → (t.1, t.2.1) ∈ del
  d2 : ∀ p ∈ del, key C0 p.1 p.2 ∧ ¬ key C1 p.1 p.2

/-- The edits `os` turn the values `K` at the label `a` into those of the patched rotation. -/
def fin (C0 C1 : List Cor) (a : ℕ) (K : List (ℕ × ℕ)) (os : List Op) : Prop :=
  match run K os with
  | none => False
  | some K' => (∀ k ∈ K', (a, k.1, k.2) ∈ C1 ∨ (k.1 = k.2 ∧ ¬ key C1 a k.1 ∧ key C0 a k.1)) ∧
      (∀ t ∈ C0, t.1 = a → t.2.1 ∈ K'.map Prod.fst) ∧ (∀ t ∈ C1, t.1 = a → t.2.1 ∈ K'.map Prod.fst)

instance (C0 C1 : List Cor) (a : ℕ) (K : List (ℕ × ℕ)) (os : List Op) : Decidable (fin C0 C1 a K os) := by
  unfold fin
  cases run K os <;> infer_instance

theorem patch {V : Type} [Finite V] [DecidableEq V] (G : V → V → Prop) (f : V → V → V)
    (Gs : ∀ v u, G v u → G u v) (Gi : ∀ v, ¬ G v v) (hG : ∀ v u, G v u → G v (f v u) ∧ f v u ≠ u ∧ f (f v u) v = u)
    (hi : ∀ v u, ¬ G v u → f v u = u) (bc : ∀ v, ∃ g : Perm V, g.IsCycle ∧ ∀ u, g u = f v u)
    (N : ℕ) (e : ℕ → V) (he : ∀ i < N, ∀ j < N, e i = e j → i = j)
    (C0 C1 : List Cor) (new del : List (ℕ × ℕ)) (ck : Chk N C0 C1 new del)
    (hold : ∀ t ∈ C0, f (e t.1) (e t.2.1) = e t.2.2) (hnew : ∀ p ∈ new, ¬ G (e p.1) (e p.2))
    (Ks : ℕ → List (ℕ × ℕ)) (hh : ∀ a < N, Ks a = K0 C0 C1 a ∨ ∃ g, Inv N e (f (e a)) (Ks a) g)
    (os : ℕ → List Op)
    (fc : ∀ a < N, fin C0 C1 a (Ks a) (os a)) :
    ∃ σ : V → Perm V, TriRot (fun v u => (G v u ∧ ∀ p ∈ del, ¬ (v = e p.1 ∧ u = e p.2)) ∨
      ∃ p ∈ new, v = e p.1 ∧ u = e p.2) σ := by
  classical
  -- the patched successor function
  have ex : ∃ F : V → V → V, (∀ t ∈ C1, F (e t.1) (e t.2.1) = e t.2.2) ∧
      (∀ t ∈ C0, ¬ key C1 t.1 t.2.1 → F (e t.1) (e t.2.1) = e t.2.1) ∧
      (∀ v u, (∀ t ∈ C1, ¬ (v = e t.1 ∧ u = e t.2.1)) → (∀ t ∈ C0, ¬ (v = e t.1 ∧ u = e t.2.1)) → F v u = f v u) := by
    refine ⟨fun v u => if h : ∃ t ∈ C1, v = e t.1 ∧ u = e t.2.1 then e h.choose.2.2
      else if ∃ t ∈ C0, v = e t.1 ∧ u = e t.2.1 then u else f v u, ?_, ?_, ?_⟩
    · intro t ht
      have h : ∃ t' ∈ C1, e t.1 = e t'.1 ∧ e t.2.1 = e t'.2.1 := ⟨t, ht, rfl, rfl⟩
      simp only [dif_pos h]
      obtain ⟨m, a, b⟩ := h.choose_spec
      have b1 := ck.b1 _ ht; have b2 := ck.b1 _ m
      rw [ck.u1 _ ht _ m (he _ b1.1 _ b2.1 a) (he _ b1.2.1 _ b2.2.1 b)]
    · intro t ht hk
      have h : ¬ ∃ t' ∈ C1, e t.1 = e t'.1 ∧ e t.2.1 = e t'.2.1 := by
        rintro ⟨t', m, a, b⟩
        have b1 := ck.b0 _ ht; have b2 := ck.b1 _ m
        exact hk ⟨t', m, (he _ b1.1 _ b2.1 a).symm, (he _ b1.2.1 _ b2.2.1 b).symm⟩
      have h' : ∃ t' ∈ C0, e t.1 = e t'.1 ∧ e t.2.1 = e t'.2.1 := ⟨t, ht, rfl, rfl⟩
      simp only [dif_neg h, if_pos h']
    · intro v u h1 h2
      have h : ¬ ∃ t' ∈ C1, v = e t'.1 ∧ u = e t'.2.1 := fun ⟨t, m, a⟩ => h1 t m a
      have h' : ¬ ∃ t' ∈ C0, v = e t'.1 ∧ u = e t'.2.1 := fun ⟨t, m, a⟩ => h2 t m a
      simp only [dif_neg h, if_neg h']
  obtain ⟨F, F1, F0, Fo⟩ := ex
  have kd : ∀ C : List Cor, ∀ v u, (∃ t ∈ C, v = e t.1 ∧ u = e t.2.1) ∨ (∀ t ∈ C, ¬ (v = e t.1 ∧ u = e t.2.1)) := by
    intro C v u
    by_cases h : ∃ t ∈ C, v = e t.1 ∧ u = e t.2.1
    · exact .inl h
    · exact .inr fun t m a => h ⟨t, m, a⟩
  have F1ne : ∀ t ∈ C1, F (e t.1) (e t.2.1) ≠ e t.2.1 := by
    intro t ht E
    have b := ck.b1 _ ht
    rw [F1 t ht] at E
    exact b.2.2.2.1 (he _ b.2.2.1 _ b.2.1 E).symm
  have G0' : ∀ t ∈ C0, G (e t.1) (e t.2.1) := by
    intro t ht
    by_contra h
    have h1 := hold _ ht
    rw [hi _ _ h] at h1
    have b := ck.b0 _ ht
    exact b.2.2.2 (he _ b.2.1 _ b.2.2.1 h1)
  have k0G : ∀ a b, key C0 a b → G (e a) (e b) := by
    rintro a b ⟨t, ht, rfl, rfl⟩; exact G0' t ht
  have finj : ∀ v u u', G v u → G v u' → f v u = f v u' → u = u' := by
    intro v u u' h h' E
    rw [← (hG _ _ h).2.2, E, (hG _ _ h').2.2]
  -- a new corner that was not an old one is a new edge
  have c1n : ∀ t ∈ C1, key C0 t.1 t.2.1 ∨ ¬ G (e t.1) (e t.2.1) := by
    intro t ht
    by_cases c : key C0 t.1 t.2.1
    · exact .inl c
    · exact .inr (hnew _ (ck.n1 _ ht c))
  -- moved points: the value moves too, and the face closes
  have M : ∀ v u, F v u ≠ u → F v (F v u) ≠ F v u ∧ F (F v u) v = u := by
    intro v u h
    rcases kd C1 v u with ⟨t, ht, rfl, rfl⟩ | k1
    · have r := ck.r1 _ (ck.r1 _ ht)
      have g3 := F1 _ r
      simp only at g3
      rw [F1 t ht]
      refine ⟨?_, g3⟩
      rcases ck.k3 _ ht with ⟨t', m, a, b⟩ | ⟨a, b⟩
      · have := F1ne _ m
        rwa [a, b] at this
      · have gg := Gs _ _ (k0G _ _ b)
        have bt := ck.b1 _ ht
        rw [Fo]
        · exact (hG _ _ gg).2.1
        · rintro t' m ⟨x, y⟩
          have bt' := ck.b1 _ m
          have ex := he _ bt.1 _ bt'.1 x
          have ey := he _ bt.2.2.1 _ bt'.2.1 y
          rcases c1n _ m with c | c
          · rw [← ex, ← ey] at c; exact a c
          · rw [← ex, ← ey] at c; exact c gg
        · rintro t' m ⟨x, y⟩
          have bt' := ck.b0 _ m
          exact a ⟨t', m, (he _ bt.1 _ bt'.1 x).symm, (he _ bt.2.2.1 _ bt'.2.1 y).symm⟩
    · rcases kd C0 v u with ⟨t, ht, rfl, rfl⟩ | k0
      · exfalso
        apply h
        exact F0 t ht (fun ⟨t', m, a, b⟩ => k1 t' m ⟨by rw [a], by rw [b]⟩)
      · have E := Fo v u k1 k0
        rw [E] at h ⊢
        have g : G v u := by by_contra c; exact h (hi _ _ c)
        obtain ⟨g1, g2, g3⟩ := hG _ _ g
        -- `(v, u)` is not an old corner, so neither is the next one
        have old : ∀ t ∈ C0, ¬ (f v u = e t.1 ∧ v = e t.2.1) := by
          rintro t m ⟨a, b⟩
          have h1 := hold _ m
          rw [← a, ← b, g3] at h1
          exact k0 _ (ck.r0 _ m) ⟨b, h1⟩
        constructor
        · rcases kd C1 v (f v u) with ⟨t, m, a, b⟩ | q1
          · rw [b, a]; exact F1ne _ m
          · rcases kd C0 v (f v u) with ⟨t, m, a, b⟩ | q0
            · exfalso
              have nk : ¬ key C1 t.1 t.2.1 := by
                rintro ⟨t', m', x, y⟩
                exact q1 t' m' ⟨by rw [a, x], by rw [b, y]⟩
              obtain ⟨t', m', x, y⟩ := ck.k4 _ m nk
              exact old t' m' ⟨by rw [b, x], by rw [a, y]⟩
            · rw [Fo _ _ q1 q0]; exact (hG _ _ g1).2.1
        · rw [Fo _ _ ?_ old]
          · exact g3
          · rintro t m ⟨a, b⟩
            rcases c1n _ m with ⟨t', m', x, y⟩ | c
            · exact old t' m' ⟨by rw [a, x], by rw [b, y]⟩
            · rw [← a, ← b] at c; exact c (Gs _ _ g1)
  have Finj : ∀ v, Function.Injective (F v) := by
    intro v u u' E
    by_cases h : F v u = u
    · by_cases h' : F v u' = u'
      · rw [← h, E, h']
      · exfalso
        have := (M _ _ h').1
        rw [← E, h] at this
        exact this h
    · by_cases h' : F v u' = u'
      · exfalso
        have := (M _ _ h).1
        rw [E, h'] at this
        exact this h'
      · rw [← (M _ _ h).2, E, (M _ _ h').2]
  have Fi : ∀ v, F v v = v := by
    intro v
    by_contra h
    rcases kd C1 v v with ⟨t, m, x, y⟩ | k1
    · have b := ck.b1 _ m
      exact b.2.2.2.2 (he _ b.1 _ b.2.1 (by rw [← x, ← y]))
    · rcases kd C0 v v with ⟨t, m, x, y⟩ | k0
      · have := G0' _ m
        rw [← x, ← y] at this
        exact Gi _ this
      · rw [Fo _ _ k1 k0] at h
        exact h (hi _ _ (Gi v))
  have Fs : ∀ v u, F v u ≠ u → F u v ≠ v := by
    intro v u h
    obtain ⟨a, b⟩ := M _ _ h
    have n1 : u ≠ v := by rintro rfl; exact h (Fi _)
    have n2 : v ≠ F v u := by intro E; rw [← E] at a; exact a (Fi v)
    have h2 : F (F v u) v ≠ v := by rw [b]; exact n1
    obtain ⟨_, d⟩ := M _ _ h2
    rw [b] at d
    have h3 : F u (F v u) ≠ F v u := by rw [d]; exact n2
    have := (M _ _ h3).1
    rwa [d] at this
  let σ : V → Perm V := fun v => Equiv.ofBijective (F v) (Finite.injective_iff_bijective.1 (Finj v))
  have hσ : ∀ v u, σ v u = F v u := fun v u => rfl
  have supp : ∀ v u, σ v u ≠ u ↔ ((G v u ∧ ∀ p ∈ del, ¬ (v = e p.1 ∧ u = e p.2)) ∨
      ∃ p ∈ new, v = e p.1 ∧ u = e p.2) := by
    intro v u
    rw [hσ]
    constructor
    · intro h
      rcases kd C1 v u with ⟨t, m, x, y⟩ | k1
      · rcases c1n _ m with c | c
        · left
          refine ⟨by rw [x, y]; exact k0G _ _ c, ?_⟩
          rintro p mp ⟨x', y'⟩
          obtain ⟨⟨t', m', a, b⟩, d⟩ := ck.d2 _ mp
          have b1 := ck.b0 _ m'; have b2 := ck.b1 _ m
          apply d
          refine ⟨t, m, ?_, ?_⟩
          · rw [← a]; exact he _ b2.1 _ b1.1 (by rw [a, ← x, x'])
          · rw [← b]; exact he _ b2.2.1 _ b1.2.1 (by rw [b, ← y, y'])
        · right
          refine ⟨(t.1, t.2.1), ck.n1 _ m (fun k => c (k0G _ _ k)), x, y⟩
      · rcases kd C0 v u with ⟨t, m, x, y⟩ | k0
        · exfalso
          apply h
          rw [x, y]
          exact F0 t m (fun ⟨t', m', a, b⟩ => k1 t' m' ⟨by rw [a, x], by rw [b, y]⟩)
        · left
          rw [Fo _ _ k1 k0] at h
          refine ⟨by by_contra c; exact h (hi _ _ c), ?_⟩
          rintro p mp ⟨x', y'⟩
          obtain ⟨⟨t', m', a, b⟩, d⟩ := ck.d2 _ mp
          exact k0 t' m' ⟨by rw [a, x'], by rw [b, y']⟩
    · rintro (⟨h, hd⟩ | ⟨p, mp, x, y⟩)
      · rcases kd C1 v u with ⟨t, m, x, y⟩ | k1
        · rw [x, y]; exact F1ne _ m
        · rcases kd C0 v u with ⟨t, m, x, y⟩ | k0
          · exact absurd ⟨x, y⟩ (hd _ (ck.d1 _ m (fun ⟨t', m', a, b⟩ => k1 t' m' ⟨by rw [a, x], by rw [b, y]⟩)))
          · rw [Fo _ _ k1 k0]; exact (hG _ _ h).2.1
      · obtain ⟨⟨t, m, a, b⟩, _⟩ := ck.n2 _ mp
        rw [x, y, ← a, ← b]; exact F1ne _ m
  refine ⟨σ, ?_, supp, ?_⟩
  · intro v
    by_cases h : ∃ a < N, v = e a
    · obtain ⟨a, ha, rfl⟩ := h
      -- the starting values
      have start : ∃ g, Inv N e (f (e a)) (Ks a) g := by
        rcases hh a ha with c | c
        · rw [c]
          obtain ⟨g, gc, gv⟩ := bc (e a)
          refine ⟨g, gc, ?_, ?_, fun u _ => gv u⟩
          · intro k hk
            simp only [K0, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hk
            rcases hk with ⟨t, ⟨m, _⟩, rfl⟩ | ⟨t, ⟨m, _⟩, rfl⟩
            · exact ⟨(ck.b0 _ m).2.1, (ck.b0 _ m).2.2.1⟩
            · exact ⟨(ck.b1 _ m).2.1, (ck.b1 _ m).2.1⟩
          · intro k hk
            simp only [K0, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hk
            rcases hk with ⟨t, ⟨m, x⟩, rfl⟩ | ⟨t, ⟨m, x, y⟩, rfl⟩
            · rw [gv, ← x]; exact hold _ m
            · rw [gv]
              have := hnew _ (ck.n1 _ m y)
              simp only [x] at this
              exact hi _ _ this
        · exact c
      obtain ⟨g, I⟩ := start
      have c := fc a ha
      unfold fin at c
      split at c
      · exact c.elim
      · rename_i K' r
        obtain ⟨c1, c2, c3⟩ := c
        obtain ⟨g', I'⟩ := run_inv he _ I r
        have : σ (e a) = g' := by
          ext u
          rw [hσ]
          by_cases hk : ∃ k ∈ K', u = e k.1
          · obtain ⟨k, m, rfl⟩ := hk
            rw [I'.val _ m]
            rcases c1 _ m with x | ⟨x, y, z⟩
            · exact F1 _ x
            · obtain ⟨t, mt, p, q⟩ := z
              rw [← x]
              have := F0 t mt (by rw [p, q]; exact y)
              rwa [p, q] at this
          · have hk' : ∀ k ∈ K', u ≠ e k.1 := fun k m E => hk ⟨k, m, E⟩
            rw [I'.out _ hk']
            apply Fo
            · rintro t m ⟨x, y⟩
              have := c3 t m (he _ ha _ (ck.b1 _ m).1 x).symm
              obtain ⟨k, mk, E⟩ := List.mem_map.1 this
              exact hk' k mk (by rw [y, E])
            · rintro t m ⟨x, y⟩
              have := c2 t m (he _ ha _ (ck.b0 _ m).1 x).symm
              obtain ⟨k, mk, E⟩ := List.mem_map.1 this
              exact hk' k mk (by rw [y, E])
        rw [this]
        exact I'.cyc
    · obtain ⟨g, gc, gv⟩ := bc v
      have : σ v = g := by
        ext u
        rw [hσ, gv]
        exact Fo _ _ (fun t m x => h ⟨_, (ck.b1 _ m).1, x.1⟩) (fun t m x => h ⟨_, (ck.b0 _ m).1, x.1⟩)
      rw [this]; exact gc
  · intro u v h
    have h' : F v u ≠ u := Fs _ _ ((supp u v).2 h)
    exact (M _ _ h').2

end C7
end

section
open Equiv
namespace C7

/-- `i + y` modulo `m`. -/
def up (m i y : ℕ) : ℕ := if i + y < m then i + y else i + y - m
/-- `k - i` modulo `m`. -/
def df (m i k : ℕ) : ℕ := if i ≤ k then k - i else k + m - i

def rots (T : List Cor) : List Cor := T ++ T.map (fun t => (t.2.1, t.2.2, t.1)) ++ T.map (fun t => (t.2.2, t.1, t.2.1))

/-- The code of the vertex at the dart `x` of the ring vertex `v`. -/
def dc (m v x : ℕ) : ℕ := if x < m then up m v x else x

/-- Values after some corners at one vertex are joined crosswise: `(b, d)` sends `b` to `d`. -/
def RW (W K : List (ℕ × ℕ)) : List (ℕ × ℕ) := K.map fun k => (k.1, (W.lookup k.1).getD k.2)

/-- The combinatorial conditions on the rewiring `W` at the label `h`. -/
def RWok (C0 : List Cor) (h : ℕ) (W : List (ℕ × ℕ)) : Prop :=
  (∀ w ∈ W, key C0 h w.1) ∧ (∀ w ∈ W, ∃ w' ∈ W, (h, w'.1, w.2) ∈ C0) ∧ (W.map Prod.fst).Nodup ∧ (W.map Prod.snd).Nodup

instance (C0 : List Cor) (h : ℕ) (W : List (ℕ × ℕ)) : Decidable (RWok C0 h W) := by unfold RWok; infer_instance

/-- Neighbours along the numbering, but for the two steps after `b1` and `b2`, are the missing edges. -/
def Br (b1 b2 b3 i j : ℕ) : Prop := i ≠ j ∧ (i + 1 = j → i = b1 ∨ i = b2 ∨ i = b3) ∧ (j + 1 = i → j = b1 ∨ j = b2 ∨ j = b3)

/-- The dart of the vertex `u` at the ring vertex `v`. -/
def xc (m v u : ℕ) : ℕ := if u < m then df m v u else u

lemma look {W : List (ℕ × ℕ)} (hn : (W.map Prod.fst).Nodup) {w : ℕ × ℕ} (hw : w ∈ W) : W.lookup w.1 = some w.2 := by
  induction W with
  | nil => simp at hw
  | cons a W ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hw with e | hw
    · subst e; simp [List.lookup]
    · have : w.1 ≠ a.1 := fun E => hn.1 (E ▸ List.mem_map_of_mem hw)
      rw [List.lookup_cons, beq_eq_false_iff_ne.2 this]; exact ih hn.2 hw

lemma look_none {W : List (ℕ × ℕ)} {b : ℕ} (h : ∀ w ∈ W, b ≠ w.1) : W.lookup b = none := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    rw [List.lookup_cons, beq_eq_false_iff_ne.2 (h a List.mem_cons_self)]
    exact ih fun w hw => h w (List.mem_cons_of_mem _ hw)

lemma mono_inj {N : ℕ} {L : ℕ → ℕ} (h : ∀ i, i + 1 < N → L i < L (i+1)) :
    ∀ i < N, ∀ j < N, L i = L j → i = j := by
  have key : ∀ d i, i + d + 1 < N → L i < L (i + d + 1) := by
    intro d
    induction d with
    | zero => intro i hi; exact h i hi
    | succ d ih => intro i hi; exact (ih i (by omega)).trans (h _ hi)
  intro i hi j hj e
  rcases Nat.lt_trichotomy i j with c | c | c
  · have := key (j - i - 1) i (by omega)
    rw [show i + (j-i-1) + 1 = j by omega] at this; omega
  · exact c
  · have := key (i - j - 1) j (by omega)
    rw [show j + (i-j-1) + 1 = i by omega] at this; omega

lemma mono_lt {N : ℕ} {L : ℕ → ℕ} (h : ∀ i, i + 1 < N → L i < L (i+1)) (i : ℕ) (hi : i < N) : L i ≤ L (N-1) := by
  have : ∀ d, d < N → L (N-1-d) ≤ L (N-1) := by
    intro d
    induction d with
    | zero => intro _; exact le_refl _
    | succ d ih =>
      intro hd
      have := h (N-1-(d+1)) (by omega)
      rw [show N-1-(d+1)+1 = N-1-d by omega] at this
      exact this.le.trans (ih (by omega))
  have := this (N-1-i) (by omega)
  rwa [show N-1-(N-1-i) = i by omega] at this

end C7
end

section
open Equiv
namespace C3
open C7

/-- Codes: `x < m` a ring vertex (or a ring difference), `m + j` the apex `j`. -/
def fB (m : ℕ) (ph D : ℕ → ℕ → ℕ) (v u : ℕ) : ℕ :=
  if v < m then
    let y := ph (v % 3) (if u < m then df m v u else u)
    if y < m then up m v y else y
  else if u < m then up m u (D (v - m) (u % 3)) else u

/-- Base graph: all pairs but ring neighbours and pairs of apexes. -/
def GB (m v u : ℕ) : Prop :=
  (v < m ∧ u < m ∧ v ≠ u ∧ v + 1 ≠ u ∧ u + 1 ≠ v ∧ ¬ (v = 0 ∧ u + 1 = m) ∧ ¬ (u = 0 ∧ v + 1 = m)) ∨
  (v < m ∧ m ≤ u) ∨ (m ≤ v ∧ u < m)

def dom (m x : ℕ) : Prop := (2 ≤ x ∧ x + 2 ≤ m) ∨ (m ≤ x ∧ x < m + 4)

/-- The face at the dart `x` of a ring vertex of parity `p` closes. -/
def FF (m : ℕ) (ph D : ℕ → ℕ → ℕ) (p x : ℕ) : Prop :=
  dom m (ph p x) ∧ ph p x ≠ x ∧
  (ph p x < m → x < m → ph ((p + ph p x) % 3) (m - ph p x) < m ∧
    (ph p x + ph ((p + ph p x) % 3) (m - ph p x) = x ∨
    ph p x + ph ((p + ph p x) % 3) (m - ph p x) = x + m)) ∧
  (ph p x < m → m ≤ x → ph ((p + ph p x) % 3) (m - ph p x) = x) ∧
  (m ≤ ph p x → x < m ∧ D (ph p x - m) p = x)

structure Bas (m : ℕ) (ph D : ℕ → ℕ → ℕ) : Prop where
  ev : m % 3 = 0
  big : 8 ≤ m
  z : ∀ p x, ¬ dom m x → ph p x = x
  F : ∀ p < 3, ∀ x, dom m x → FF m ph D p x
  A : ∀ j < 4, ∀ p < 3, 2 ≤ D j p ∧ D j p + 2 ≤ m ∧ D j p % 3 = D j 0 % 3 ∧ D j p % 3 ≠ 0 ∧ ph ((p + D j p) % 3) (m + j) = m - D j p
  S : ∀ j < 4, Nat.gcd (D j 0 + D j 1 + D j 2) m = 3
  C : ∀ p < 3, ∀ R : ℕ → ℕ → Prop, Equivalence R → (∀ x, dom m x → R x (ph p x)) →
    ∀ x y, dom m x → dom m y → R x y

/-- One face gives three rows of `FF`. -/
lemma tri3 {m : ℕ} {ph D : ℕ → ℕ → ℕ} (ev : m % 3 = 0) {p1 p2 p3 x1 y1 x2 y2 x3 y3 : ℕ}
    (h : ph p1 x1 = y1 ∧ ph p2 x2 = y2 ∧ ph p3 x3 = y3)
    (hp : p1 < 3 ∧ p2 = (p1 + x1) % 3 ∧ p3 = (p1 + y1) % 3)
    (hx : 2 ≤ x1 ∧ x1 + 2 ≤ m ∧ 2 ≤ y1 ∧ y1 + 2 ≤ m ∧ 2 ≤ x2 ∧ x2 + 2 ≤ m)
    (hr : y2 = m - x1 ∧ x3 = m - y1 ∧ y3 = m - x2 ∧ (x1 + x2 = y1 ∨ x1 + x2 = y1 + m)) :
    FF m ph D p1 x1 ∧ FF m ph D p2 x2 ∧ FF m ph D p3 x3 := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, b, c⟩ := hp
  obtain ⟨r1, r2, r3, r4⟩ := hr
  refine ⟨?_, ?_, ?_⟩
  · unfold FF
    rw [h1, ← c, ← r2, h3]
    refine ⟨.inl (by omega), by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ => by omega⟩
  · unfold FF
    have e : (p2 + y2) % 3 = p1 := by omega
    have e' : m - y2 = x1 := by omega
    rw [h2, e, e', h1]
    refine ⟨.inl (by omega), by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ => by omega⟩
  · unfold FF
    have e : (p3 + y3) % 3 = p2 := by omega
    have e' : m - y3 = x2 := by omega
    rw [h3, e, e', h2]
    refine ⟨.inl (by omega), by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ => by omega⟩

/-- The same for the face at the apex `j`. -/
lemma tri2 {m : ℕ} {ph D : ℕ → ℕ → ℕ} (ev : m % 3 = 0) {j p d p' : ℕ} (hj : j < 4)
    (h : ph p d = m + j ∧ ph p' (m + j) = m - d) (hD : D j p = d)
    (hp : p < 3 ∧ p' = (p + d) % 3) (hx : 2 ≤ d ∧ d + 2 ≤ m) :
    FF m ph D p d ∧ FF m ph D p' (m + j) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · unfold FF
    rw [h1]
    refine ⟨.inr (by omega), by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ => ⟨by omega, ?_⟩⟩
    rw [Nat.add_sub_cancel_left]; exact hD
  · unfold FF
    have e : (p' + (m - d)) % 3 = p := by omega
    have e' : m - (m - d) = d := by omega
    rw [h2, e, e', h1]
    refine ⟨.inl (by omega), by omega, fun _ _ => by omega, fun _ _ => rfl, fun _ => by omega⟩

lemma arith1 (m v u y z : ℕ) (hv : v < m) (hu : u < m) (hz : z < m) (hy : 2 ≤ y ∧ y + 2 ≤ m)
    (f : y + z = df m v u ∨ y + z = df m v u + m) : up m (up m v y) z = u := by
  unfold up df at *; split_ifs at * <;> omega

lemma arith2 (m x d : ℕ) (hx : x < m) (hd : d < m) : up m x d = (x + d) % m := by
  unfold up; split_ifs with c
  · rw [Nat.mod_eq_of_lt c]
  · rw [Nat.mod_eq_sub_mod (show m ≤ x + d by omega), Nat.mod_eq_of_lt (show x + d - m < m by omega)]

/-- `gcd = 3` from a Bezout relation with a small constant. -/
lemma gcd_three {S m : ℕ} (A B c : ℕ) (h : A*S = B*m + c ∨ B*m = A*S + c) (h1 : S % 3 = 0) (h2 : m % 3 = 0) (hc : 1 ≤ c ∧ c ≤ 48)
    (h3 : ∀ g ≤ 48, g ∣ c → 3 ∣ g → g ≠ 3 → S % g ≠ 0 ∨ m % g ≠ 0) : Nat.gcd S m = 3 := by
  have g1 := Nat.gcd_dvd_left S m
  have g2 := Nat.gcd_dvd_right S m
  have g3 : 3 ∣ Nat.gcd S m := Nat.dvd_gcd (by omega) (by omega)
  have g4 : Nat.gcd S m ∣ c := by
    rcases h with h | h
    · exact (Nat.dvd_add_right (g2.mul_left B)).1 (h ▸ g1.mul_left A)
    · exact (Nat.dvd_add_right (g1.mul_left A)).1 (h ▸ g2.mul_left B)
  have g5 := Nat.le_of_dvd (by omega) g4
  by_contra n
  rcases h3 _ (by omega) g4 g3 n with h | h
  · exact h (Nat.mod_eq_zero_of_dvd g1)
  · exact h (Nat.mod_eq_zero_of_dvd g2)

section
variable {m : ℕ} {ph D : ℕ → ℕ → ℕ} (B : Bas m ph D)
include B

lemma fB_ring {v u : ℕ} (hv : v < m) (hu : u < m) : fB m ph D v u =
    if ph (v%3) (df m v u) < m then up m v (ph (v%3) (df m v u)) else ph (v%3) (df m v u) := by
  unfold fB; simp only [if_pos hv, if_pos hu]
lemma fB_ra {v u : ℕ} (hv : v < m) (hu : m ≤ u) : fB m ph D v u =
    if ph (v%3) u < m then up m v (ph (v%3) u) else ph (v%3) u := by
  unfold fB; simp only [if_pos hv, if_neg (not_lt.2 hu)]
lemma fB_ar {v u : ℕ} (hv : m ≤ v) (hu : u < m) : fB m ph D v u = up m u (D (v - m) (u % 3)) := by
  unfold fB; simp only [if_neg (not_lt.2 hv), if_pos hu]
lemma fB_aa {v u : ℕ} (hv : m ≤ v) (hu : m ≤ u) : fB m ph D v u = u := by
  unfold fB; simp only [if_neg (not_lt.2 hv), if_neg (not_lt.2 hu)]

omit B in
lemma GB_df {v u : ℕ} (hm : 8 ≤ m) (hv : v < m) (hu : u < m) : GB m v u ↔ dom m (df m v u) := by
  unfold GB dom df; split_ifs <;> omega

omit B in
lemma GB_symm {v u : ℕ} (h : GB m v u) : GB m u v := by unfold GB at *; omega

omit B in
lemma GB_irr {v : ℕ} : ¬ GB m v v := by unfold GB; omega

lemma fB_id {v u : ℕ} (hv : v < m + 4) (hu : u < m + 4) (h : ¬ GB m v u) : fB m ph D v u = u := by
  have big := B.big
  by_cases c : v < m
  · by_cases c' : u < m
    · rw [GB_df big c c'] at h
      rw [fB_ring B c c', B.z _ _ h]
      unfold up df; split_ifs <;> omega
    · exact absurd (Or.inr (Or.inl ⟨c, by omega⟩)) h
  · by_cases c' : u < m
    · exact absurd (Or.inr (Or.inr ⟨by omega, c'⟩)) h
    · exact fB_aa B (by omega) (by omega)

/-- The rotation moves neighbours to neighbours and every face is a triangle. -/
lemma fB_tri {v u : ℕ} (hv : v < m + 4) (hu : u < m + 4) (h : GB m v u) :
    fB m ph D v u < m + 4 ∧ GB m v (fB m ph D v u) ∧ fB m ph D v u ≠ u ∧
      fB m ph D (fB m ph D v u) v = u := by
  have big := B.big; have ev := B.ev
  by_cases c : v < m
  · have hp : v % 3 < 3 := Nat.mod_lt _ (by omega)
    by_cases c' : u < m
    · have hd := (GB_df big c c').1 h
      have dl : df m v u < m := by unfold df; split_ifs <;> omega
      obtain ⟨f1, f2, f3, f4, f5⟩ := B.F _ hp _ hd
      rw [fB_ring B c c']
      set y := ph (v%3) (df m v u) with hy
      by_cases cy : y < m
      · rw [if_pos cy]
        have w : up m v y < m := by unfold up; split_ifs <;> omega
        have dy : 2 ≤ y ∧ y + 2 ≤ m := by unfold dom at f1; omega
        have g : GB m v (up m v y) := by unfold GB up; split_ifs <;> omega
        have d2 : df m (up m v y) v = m - y := by unfold df up; split_ifs <;> omega
        have p2 : up m v y % 3 = (v % 3 + y) % 3 := by unfold up; split_ifs <;> omega
        have f := f3 cy dl
        have f' := (B.F _ (Nat.mod_lt (v%3+y) (by omega)) (m - y) (.inl (by omega))).1
        refine ⟨by omega, g, ?_, ?_⟩
        · intro E; apply f2
          have : df m v (up m v y) = y := by unfold df up; split_ifs <;> omega
          rw [← this, E]
        · rw [fB_ring B w c, d2, p2]
          set z := ph ((v%3+y)%3) (m-y) with hz
          have zl : z < m := f.1
          rw [if_pos zl]
          exact arith1 m v u y z c c' zl dy f.2
      · rw [if_neg cy]
        obtain ⟨_, f⟩ := f5 (by omega)
        have : y < m + 4 := by unfold dom at f1; omega
        refine ⟨this, .inr (.inl ⟨c, by omega⟩), by omega, ?_⟩
        rw [fB_ar B (by omega) c, f]
        unfold up df; split_ifs <;> omega
    · have hd : dom m u := .inr (by omega)
      obtain ⟨f1, f2, f3, f4, f5⟩ := B.F _ hp _ hd
      rw [fB_ra B c (by omega)]
      set y := ph (v%3) u with hy
      have cy : y < m := by by_contra cy; exact absurd (f5 (by omega)).1 c'
      rw [if_pos cy]
      have w : up m v y < m := by unfold up; split_ifs <;> omega
      have dy : 2 ≤ y ∧ y + 2 ≤ m := by unfold dom at f1; omega
      have g : GB m v (up m v y) := by unfold GB up; split_ifs <;> omega
      have d2 : df m (up m v y) v = m - y := by unfold df up; split_ifs <;> omega
      have p2 : up m v y % 3 = (v % 3 + y) % 3 := by unfold up; split_ifs <;> omega
      refine ⟨by omega, g, by omega, ?_⟩
      rw [fB_ring B w c, d2, p2, f4 cy (by omega), if_neg c']
  · have c' : u < m := by unfold GB at h; omega
    have hp : u % 3 < 3 := Nat.mod_lt _ (by omega)
    obtain ⟨a1, a2, a3, _, a4⟩ := B.A (v - m) (by omega) _ hp
    rw [fB_ar B (by omega) c']
    set d := D (v-m) (u%3) with hd
    have w : up m u d < m := by unfold up; split_ifs <;> omega
    have p2 : up m u d % 3 = (u % 3 + d) % 3 := by unfold up; split_ifs <;> omega
    refine ⟨by omega, .inr (.inr ⟨by omega, w⟩), ?_, ?_⟩
    · unfold up; split_ifs <;> omega
    · rw [fB_ra B w (by omega), p2, show v = m + (v - m) by omega, a4, if_pos (by omega)]
      unfold up; split_ifs <;> omega

/-- One cycle at a ring vertex. -/
lemma cyc_ring {v : ℕ} (hv : v < m) (g : Perm (Fin (m+4))) (hg : ∀ u, (g u).val = fB m ph D v u.val) :
    g.IsCycle := by
  have big := B.big
  have hp : v % 3 < 3 := Nat.mod_lt _ (by omega)
  -- the vertex at the dart `x`
  let dc : ℕ → ℕ := fun x => if x < m then up m v x else x
  have dl : ∀ x, dom m x → dc x < m + 4 := by
    intro x hx; simp only [dc]; unfold up dom at *; split_ifs <;> omega
  have hn : 0 < m + 4 := by omega
  let pt : ℕ → Fin (m+4) := fun x => ⟨dc x % (m+4), Nat.mod_lt _ hn⟩
  have ptv : ∀ x, dom m x → (pt x).val = dc x := fun x hx => Nat.mod_eq_of_lt (dl x hx)
  have key : ∀ x, dom m x → g (pt x) = pt (ph (v%3) x) := by
    intro x hx
    have f1 := (B.F _ hp _ hx).1
    apply Fin.ext
    rw [hg, ptv x hx, ptv _ f1]
    simp only [dc]
    by_cases c : x < m
    · have w : up m v x < m := by unfold up; split_ifs <;> omega
      have : df m v (up m v x) = x := by unfold df up; split_ifs <;> omega
      rw [if_pos c, fB_ring B hv w, this]
    · rw [if_neg c, fB_ra B hv (by omega)]
  have all := B.C _ hp (fun x y => g.SameCycle (pt x) (pt y))
    ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    (fun x hx => by
      show g.SameCycle (pt x) (pt (ph (v%3) x))
      rw [← key x hx]; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
  have d2 : dom m 2 := .inl (by omega)
  refine ⟨pt 2, ?_, ?_⟩
  · rw [key 2 d2]
    intro E
    have f := B.F _ hp _ d2
    have E' := congrArg Fin.val E
    rw [ptv _ f.1, ptv _ d2] at E'
    have f1 := f.1
    have f2 := f.2.1
    simp only [dc] at E'
    unfold up dom at *; split_ifs at * <;> omega
  · intro u hu
    have hG : GB m v u.val := by
      by_contra c; apply hu; apply Fin.ext; rw [hg]; exact fB_id B (by omega) u.isLt c
    have : ∃ x, dom m x ∧ pt x = u := by
      by_cases c : u.val < m
      · refine ⟨df m v u, (GB_df big hv c).1 hG, ?_⟩
        apply Fin.ext; rw [ptv _ ((GB_df big hv c).1 hG)]
        simp only [dc]; unfold up df; split_ifs <;> omega
      · have : dom m u.val := .inr (by omega)
        refine ⟨u.val, this, ?_⟩
        apply Fin.ext; rw [ptv _ this]; simp only [dc, if_neg c]
    obtain ⟨x, hx, rfl⟩ := this
    exact all _ _ d2 hx

/-- One cycle at an apex. -/
lemma cyc_apex {v : ℕ} (hv : m ≤ v) (hv' : v < m + 4) (g : Perm (Fin (m+4)))
    (hg : ∀ u, (g u).val = fB m ph D v u.val) : g.IsCycle := by
  have big := B.big; have ev := B.ev
  have hj : v - m < 4 := by omega
  obtain ⟨a1, a2, _, a4, _⟩ := B.A _ hj 0 (by omega)
  obtain ⟨b1, b2, b3, b4, _⟩ := B.A _ hj 1 (by omega)
  obtain ⟨c1, c2, c3, c4, _⟩ := B.A _ hj 2 (by omega)
  have hS := B.S _ hj
  set d0 := D (v-m) 0
  set d1 := D (v-m) 1
  set d2 := D (v-m) 2
  have hn : 0 < m := by omega
  let pt : ℕ → Fin (m+4) := fun x => ⟨x % m, by have := Nat.mod_lt x hn; omega⟩
  have st : ∀ x r d, x % 3 = r → D (v-m) r = d → d < m → g (pt x) = pt (x + d) := by
    intro x r d hx hr hd
    apply Fin.ext
    have hl := Nat.mod_lt x hn
    have e : (x % m) % 3 = r := by rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero ev)]; exact hx
    rw [hg]
    show fB m ph D v (x % m) = (x + d) % m
    rw [fB_ar B hv hl, e, hr, Nat.add_mod x d m, Nat.mod_eq_of_lt hd]
    exact arith2 m _ d hl hd
  have s0 : ∀ x, x % 3 = 0 → g (pt x) = pt (x + d0) := fun x h => st x 0 d0 h rfl (by omega)
  have s1 : ∀ x, x % 3 = 1 → g (pt x) = pt (x + d1) := fun x h => st x 1 d1 h rfl (by omega)
  have s2 : ∀ x, x % 3 = 2 → g (pt x) = pt (x + d2) := fun x h => st x 2 d2 h rfl (by omega)
  have thr : ∀ k, g.SameCycle (pt 0) (pt (k * (d0 + d1 + d2))) := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul]
    | succ k ih =>
      have e : (k * (d0+d1+d2)) % 3 = 0 := by rw [Nat.mul_mod, show (d0+d1+d2)%3 = 0 by omega, Nat.mul_zero]
      have := Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 ih))
      rw [show (k+1) * (d0+d1+d2) = k * (d0+d1+d2) + (d0+d1+d2) by ring]
      generalize k * (d0+d1+d2) = X at *
      rcases (show d0 % 3 = 1 ∨ d0 % 3 = 2 by omega) with q | q
      · rw [s0 _ e, s1 _ (by omega), s2 _ (by omega)] at this
        rwa [show X + d0 + d1 + d2 = X + (d0+d1+d2) by ring] at this
      · rw [s0 _ e, s2 _ (by omega), s1 _ (by omega)] at this
        rwa [show X + d0 + d2 + d1 = X + (d0+d1+d2) by ring] at this
  have thr' : ∀ k, g.SameCycle (pt 0) (pt (k * (d0 + d1 + d2))) := thr
  obtain ⟨k0, _, hk0⟩ := Nat.exists_mul_mod_eq_one_of_coprime (n := (d0+d1+d2)/3) (k := m/3) (by
      have h1 : Nat.gcd ((d0+d1+d2)/3) (m/3) = 1 := by
        have := Nat.gcd_div (m := d0+d1+d2) (n := m) (k := 3) (by omega) (by omega)
        rw [this, hS]
      exact h1) (by omega)
  have k2 : (k0 * (d0+d1+d2)) % m = 3 := by
    have e1 : k0 * (d0+d1+d2) = 3 * ((d0+d1+d2)/3 * k0) := by
      have : d0 + d1 + d2 = 3 * ((d0+d1+d2)/3) := by omega
      calc k0 * (d0+d1+d2) = k0 * (3 * ((d0+d1+d2)/3)) := by rw [← this]
        _ = _ := by ring
    have e2 : m = 3 * (m/3) := by omega
    rw [e1, e2, Nat.mul_mod_mul_left, hk0]
  have evs : ∀ t, g.SameCycle (pt 0) (pt (3*t)) := by
    intro t
    have := thr (t * k0)
    have e : pt (t * k0 * (d0+d1+d2)) = pt (3*t) := by
      apply Fin.ext
      show t * k0 * (d0+d1+d2) % m = 3*t % m
      rw [mul_assoc, Nat.mul_mod, k2, Nat.mul_comm 3 t, Nat.mul_mod t 3 m, Nat.mod_eq_of_lt (show 3 < m by omega)]
    rwa [e] at this
  have ev0 : ∀ x, x % 3 = 0 → g.SameCycle (pt 0) (pt x) := fun x h => by
    have := evs (x/3); rwa [show 3 * (x/3) = x by omega] at this
  have lt0 : ∀ x, x < m → (pt x).val = x := fun x hx => Nat.mod_eq_of_lt hx
  have back : ∀ x, g.SameCycle (pt 0) (g (pt x)) → g.SameCycle (pt 0) (pt x) := fun x h => Perm.sameCycle_apply_right.1 h
  refine ⟨pt 0, ?_, ?_⟩
  · rw [s0 0 rfl]
    intro E
    have := congrArg Fin.val E
    rw [lt0 _ (by omega), lt0 _ (by omega)] at this
    omega
  · intro u hu
    have c : u.val < m := by
      by_contra c; apply hu; apply Fin.ext; rw [hg]; exact fB_aa B hv (by omega)
    have goal : ∀ x, g.SameCycle (pt 0) (pt x) := by
      intro x
      rcases (show d0 % 3 = 1 ∨ d0 % 3 = 2 by omega) with q | q
      · have h2 : ∀ y, y % 3 = 2 → g.SameCycle (pt 0) (pt y) := fun y h => back y (by rw [s2 _ h]; exact ev0 _ (by omega))
        rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h | h | h
        · exact ev0 _ h
        · exact back x (by rw [s1 _ h]; exact h2 _ (by omega))
        · exact h2 _ h
      · have h1 : ∀ y, y % 3 = 1 → g.SameCycle (pt 0) (pt y) := fun y h => back y (by rw [s1 _ h]; exact ev0 _ (by omega))
        rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h | h | h
        · exact ev0 _ h
        · exact h1 _ h
        · exact back x (by rw [s2 _ h]; exact h1 _ (by omega))
    have := goal u.val
    rwa [show pt u.val = u from Fin.ext (lt0 _ c)] at this
end
end C3
end

section
open Equiv
namespace C3.P3
open C7

def ph0 (q x : ℕ) : ℕ :=
  if x < 21*q+17 then
    if x < 9*q+10 then
      if x < 6*q+5 then
        if x < 6*q+2 then
          if 4 ≤ x ∧ x ≤ 6*q ∧ (x-(4))%2 = 0 then 9*q+10 + 1*((x-(4))/2) else
          if 5 ≤ x ∧ x ≤ 6*q+1 ∧ (x-(5))%2 = 0 then 15*q+17 + 1*((x-(5))/2) else
          if x = 3 then 6*q+5 else
          if x = 2 then 36*q+36 else
          x
        else
          if x = 6*q+2 then 36*q+30 else
          if x = 6*q+3 then 24*q+20 else
          if x = 6*q+4 then 36*q+33 else
          x
      else
        if x < 6*q+8 then
          if x = 6*q+7 then 30*q+31 else
          if x = 6*q+5 then 18*q+16 else
          if x = 6*q+6 then 21*q+19 else
          x
        else
          if 6*q+8 ≤ x ∧ x ≤ 9*q+6 ∧ ((9*q+6)-x)%1 = 0 then 36*q+29 - 2*(((9*q+6)-x)) else
          if x = 9*q+8 then 24*q+23 else
          if x = 9*q+9 then 30*q+26 else
          if x = 9*q+7 then 36*q+35 else
          x
    else
      if x < 15*q+13 then
        if x < 12*q+11 then
          if 9*q+10 ≤ x ∧ x ≤ 12*q+8 ∧ (x-(9*q+10))%1 = 0 then 5 + 2*((x-(9*q+10))) else
          if x = 12*q+9 then 6*q+6 else
          if x = 12*q+10 then 12*q+12 else
          x
        else
          if 12*q+14 ≤ x ∧ x ≤ 15*q+12 ∧ ((15*q+12)-x)%1 = 0 then 36*q+28 - 2*(((15*q+12)-x)) else
          if x = 12*q+11 then 21*q+18 else
          if x = 12*q+13 then 21*q+20 else
          if x = 12*q+12 then 12*q+9 else
          x
      else
        if x < 18*q+15 then
          if 15*q+16 ≤ x ∧ x ≤ 18*q+14 ∧ (x-(15*q+16))%1 = 0 then 4 + 2*((x-(15*q+16))) else
          if x = 15*q+15 then 27*q+26 else
          if x = 15*q+14 then 24*q+22 else
          if x = 15*q+13 then 30*q+27 else
          x
        else
          if 18*q+18 ≤ x ∧ x ≤ 21*q+16 ∧ ((21*q+16)-x)%1 = 0 then 21*q+21 + 1*(((21*q+16)-x)) else
          if x = 18*q+17 then 30*q+30 else
          if x = 18*q+16 then 12*q+13 else
          if x = 18*q+15 then 12*q+11 else
          x
  else
    if x < 27*q+27 then
      if x < 24*q+22 then
        if x < 21*q+20 then
          if x = 21*q+17 then 27*q+24 else
          if x = 21*q+19 then 9*q+9 else
          if x = 21*q+18 then 9*q+8 else
          x
        else
          if 21*q+21 ≤ x ∧ x ≤ 24*q+19 ∧ (x-(21*q+21))%1 = 0 then 21*q+17 - 1*((x-(21*q+21))) else
          if x = 24*q+21 then 36*q+31 else
          if x = 21*q+20 then 15*q+14 else
          if x = 24*q+20 then 36*q+34 else
          x
      else
        if x < 24*q+25 then
          if x = 24*q+24 then 3 else
          if x = 24*q+22 then 9*q+6 else
          if x = 24*q+23 then 15*q+15 else
          x
        else
          if 24*q+25 ≤ x ∧ x ≤ 27*q+23 ∧ ((27*q+23)-x)%1 = 0 then 27*q+27 + 1*(((27*q+23)-x)) else
          if x = 27*q+24 then 12*q+10 else
          if x = 27*q+25 then 18*q+17 else
          if x = 27*q+26 then 2 else
          x
    else
      if x < 30*q+32 then
        if x < 30*q+28 then
          if 27*q+28 ≤ x ∧ x ≤ 30*q+26 ∧ (x-(27*q+28))%1 = 0 then 27*q+23 - 1*((x-(27*q+28))) else
          if x = 30*q+27 then 6*q+3 else
          if x = 27*q+27 then 15*q+16 else
          x
        else
          if x = 30*q+30 then 24*q+24 else
          if x = 30*q+31 then 30*q+28 else
          if x = 30*q+29 then 18*q+18 else
          if x = 30*q+28 then 15*q+13 else
          x
      else
        if x < 36*q+32 then
          if 30*q+32 ≤ x ∧ x ≤ 36*q+28 ∧ ((36*q+28)-x)%2 = 0 then 9*q+5 - 1*(((36*q+28)-x)/2) else
          if 30*q+33 ≤ x ∧ x ≤ 36*q+29 ∧ ((36*q+29)-x)%2 = 0 then 15*q+12 - 1*(((36*q+29)-x)/2) else
          if x = 36*q+30 then 24*q+21 else
          if x = 36*q+31 then 27*q+25 else
          x
        else
          if x = 36*q+33 then 30*q+29 else
          if x = 36*q+34 then 6*q+4 else
          if x = 36*q+35 then 6*q+2 else
          if x = 36*q+36 then 9*q+7 else
          x

def ph1 (q x : ℕ) : ℕ :=
  if x < 21*q+17 then
    if x < 9*q+10 then
      if x < 6*q+5 then
        if x < 6*q+2 then
          if 4 ≤ x ∧ x ≤ 6*q ∧ (x-(4))%2 = 0 then 9*q+10 + 1*((x-(4))/2) else
          if 5 ≤ x ∧ x ≤ 6*q+1 ∧ (x-(5))%2 = 0 then 15*q+17 + 1*((x-(5))/2) else
          if x = 3 then 24*q+24 else
          if x = 2 then 24*q+23 else
          x
        else
          if x = 6*q+2 then 12*q+9 else
          if x = 6*q+3 then 18*q+16 else
          if x = 6*q+4 then 27*q+24 else
          x
      else
        if x < 6*q+8 then
          if x = 6*q+5 then 3 else
          if x = 6*q+6 then 24*q+21 else
          if x = 6*q+7 then 36*q+33 else
          x
        else
          if 6*q+8 ≤ x ∧ x ≤ 9*q+6 ∧ ((9*q+6)-x)%1 = 0 then 36*q+29 - 2*(((9*q+6)-x)) else
          if x = 9*q+7 then 24*q+20 else
          if x = 9*q+8 then 9*q+6 else
          if x = 9*q+9 then 15*q+13 else
          x
    else
      if x < 15*q+13 then
        if x < 12*q+11 then
          if 9*q+10 ≤ x ∧ x ≤ 12*q+8 ∧ (x-(9*q+10))%1 = 0 then 5 + 2*((x-(9*q+10))) else
          if x = 12*q+9 then 12*q+12 else
          if x = 12*q+10 then 6*q+6 else
          x
        else
          if 12*q+14 ≤ x ∧ x ≤ 15*q+12 ∧ ((15*q+12)-x)%1 = 0 then 36*q+28 - 2*(((15*q+12)-x)) else
          if x = 12*q+13 then 30*q+30 else
          if x = 12*q+11 then 27*q+25 else
          if x = 12*q+12 then 18*q+18 else
          x
      else
        if x < 18*q+15 then
          if 15*q+16 ≤ x ∧ x ≤ 18*q+14 ∧ (x-(15*q+16))%1 = 0 then 4 + 2*((x-(15*q+16))) else
          if x = 15*q+13 then 21*q+18 else
          if x = 15*q+15 then 30*q+28 else
          if x = 15*q+14 then 21*q+20 else
          x
        else
          if 18*q+18 ≤ x ∧ x ≤ 21*q+16 ∧ ((21*q+16)-x)%1 = 0 then 21*q+21 + 1*(((21*q+16)-x)) else
          if x = 18*q+17 then 24*q+22 else
          if x = 18*q+16 then 9*q+9 else
          if x = 18*q+15 then 30*q+27 else
          x
  else
    if x < 27*q+27 then
      if x < 24*q+22 then
        if x < 21*q+20 then
          if x = 21*q+17 then 12*q+11 else
          if x = 21*q+18 then 6*q+5 else
          if x = 21*q+19 then 36*q+35 else
          x
        else
          if 21*q+21 ≤ x ∧ x ≤ 24*q+19 ∧ (x-(21*q+21))%1 = 0 then 21*q+17 - 1*((x-(21*q+21))) else
          if x = 24*q+21 then 36*q+30 else
          if x = 24*q+20 then 6*q+3 else
          if x = 21*q+20 then 15*q+15 else
          x
      else
        if x < 24*q+25 then
          if x = 24*q+24 then 30*q+26 else
          if x = 24*q+23 then 15*q+14 else
          if x = 24*q+22 then 15*q+16 else
          x
        else
          if 24*q+25 ≤ x ∧ x ≤ 27*q+23 ∧ ((27*q+23)-x)%1 = 0 then 27*q+27 + 1*(((27*q+23)-x)) else
          if x = 27*q+25 then 9*q+8 else
          if x = 27*q+24 then 9*q+7 else
          if x = 27*q+26 then 36*q+36 else
          x
    else
      if x < 30*q+32 then
        if x < 30*q+28 then
          if 27*q+28 ≤ x ∧ x ≤ 30*q+26 ∧ (x-(27*q+28))%1 = 0 then 27*q+23 - 1*((x-(27*q+28))) else
          if x = 30*q+27 then 6*q+4 else
          if x = 27*q+27 then 2 else
          x
        else
          if x = 30*q+31 then 12*q+13 else
          if x = 30*q+30 then 18*q+17 else
          if x = 30*q+28 then 36*q+31 else
          if x = 30*q+29 then 36*q+34 else
          x
      else
        if x < 36*q+32 then
          if 30*q+32 ≤ x ∧ x ≤ 36*q+28 ∧ ((36*q+28)-x)%2 = 0 then 9*q+5 - 1*(((36*q+28)-x)/2) else
          if 30*q+33 ≤ x ∧ x ≤ 36*q+29 ∧ ((36*q+29)-x)%2 = 0 then 15*q+12 - 1*(((36*q+29)-x)/2) else
          if x = 36*q+30 then 6*q+2 else
          if x = 36*q+31 then 12*q+10 else
          x
        else
          if x = 36*q+33 then 30*q+29 else
          if x = 36*q+34 then 21*q+19 else
          if x = 36*q+35 then 27*q+26 else
          if x = 36*q+36 then 30*q+31 else
          x

def ph2 (q x : ℕ) : ℕ :=
  if x < 21*q+17 then
    if x < 9*q+10 then
      if x < 6*q+5 then
        if x < 6*q+2 then
          if 4 ≤ x ∧ x ≤ 6*q ∧ (x-(4))%2 = 0 then 9*q+10 + 1*((x-(4))/2) else
          if 5 ≤ x ∧ x ≤ 6*q+1 ∧ (x-(5))%2 = 0 then 15*q+17 + 1*((x-(5))/2) else
          if x = 2 then 30*q+30 else
          if x = 3 then 12*q+12 else
          x
        else
          if x = 6*q+3 then 6*q+5 else
          if x = 6*q+4 then 36*q+33 else
          if x = 6*q+2 then 36*q+36 else
          x
      else
        if x < 6*q+8 then
          if x = 6*q+5 then 21*q+20 else
          if x = 6*q+7 then 15*q+16 else
          if x = 6*q+6 then 3 else
          x
        else
          if 6*q+8 ≤ x ∧ x ≤ 9*q+6 ∧ ((9*q+6)-x)%1 = 0 then 36*q+29 - 2*(((9*q+6)-x)) else
          if x = 9*q+7 then 24*q+22 else
          if x = 9*q+8 then 21*q+19 else
          if x = 9*q+9 then 9*q+7 else
          x
    else
      if x < 15*q+13 then
        if x < 12*q+11 then
          if 9*q+10 ≤ x ∧ x ≤ 12*q+8 ∧ (x-(9*q+10))%1 = 0 then 5 + 2*((x-(9*q+10))) else
          if x = 12*q+10 then 21*q+18 else
          if x = 12*q+9 then 36*q+30 else
          x
        else
          if 12*q+14 ≤ x ∧ x ≤ 15*q+12 ∧ ((15*q+12)-x)%1 = 0 then 36*q+28 - 2*(((15*q+12)-x)) else
          if x = 12*q+13 then 18*q+16 else
          if x = 12*q+11 then 30*q+28 else
          if x = 12*q+12 then 2 else
          x
      else
        if x < 18*q+15 then
          if 15*q+16 ≤ x ∧ x ≤ 18*q+14 ∧ (x-(15*q+16))%1 = 0 then 4 + 2*((x-(15*q+16))) else
          if x = 15*q+13 then 27*q+26 else
          if x = 15*q+15 then 27*q+25 else
          if x = 15*q+14 then 36*q+34 else
          x
        else
          if 18*q+18 ≤ x ∧ x ≤ 21*q+16 ∧ ((21*q+16)-x)%1 = 0 then 21*q+21 + 1*(((21*q+16)-x)) else
          if x = 18*q+17 then 24*q+20 else
          if x = 18*q+15 then 6*q+2 else
          if x = 18*q+16 then 9*q+8 else
          x
  else
    if x < 27*q+27 then
      if x < 24*q+22 then
        if x < 21*q+20 then
          if x = 21*q+19 then 6*q+6 else
          if x = 21*q+17 then 9*q+6 else
          if x = 21*q+18 then 12*q+9 else
          x
        else
          if 21*q+21 ≤ x ∧ x ≤ 24*q+19 ∧ (x-(21*q+21))%1 = 0 then 21*q+17 - 1*((x-(21*q+21))) else
          if x = 24*q+20 then 18*q+18 else
          if x = 21*q+20 then 30*q+29 else
          if x = 24*q+21 then 24*q+24 else
          x
      else
        if x < 24*q+25 then
          if x = 24*q+22 then 6*q+4 else
          if x = 24*q+23 then 24*q+21 else
          if x = 24*q+24 then 9*q+9 else
          x
        else
          if 24*q+25 ≤ x ∧ x ≤ 27*q+23 ∧ ((27*q+23)-x)%1 = 0 then 27*q+27 + 1*(((27*q+23)-x)) else
          if x = 27*q+25 then 12*q+10 else
          if x = 27*q+26 then 18*q+17 else
          if x = 27*q+24 then 15*q+15 else
          x
    else
      if x < 30*q+32 then
        if x < 30*q+28 then
          if 27*q+28 ≤ x ∧ x ≤ 30*q+26 ∧ (x-(27*q+28))%1 = 0 then 27*q+23 - 1*((x-(27*q+28))) else
          if x = 30*q+27 then 15*q+13 else
          if x = 27*q+27 then 12*q+11 else
          x
        else
          if x = 30*q+28 then 30*q+31 else
          if x = 30*q+29 then 24*q+23 else
          if x = 30*q+30 then 30*q+27 else
          if x = 30*q+31 then 36*q+35 else
          x
      else
        if x < 36*q+32 then
          if 30*q+32 ≤ x ∧ x ≤ 36*q+28 ∧ ((36*q+28)-x)%2 = 0 then 9*q+5 - 1*(((36*q+28)-x)/2) else
          if 30*q+33 ≤ x ∧ x ≤ 36*q+29 ∧ ((36*q+29)-x)%2 = 0 then 15*q+12 - 1*(((36*q+29)-x)/2) else
          if x = 36*q+31 then 27*q+24 else
          if x = 36*q+30 then 6*q+3 else
          x
        else
          if x = 36*q+33 then 30*q+26 else
          if x = 36*q+34 then 12*q+13 else
          if x = 36*q+35 then 15*q+14 else
          if x = 36*q+36 then 36*q+31 else
          x

def ph (q p x : ℕ) : ℕ := if p = 0 then ph0 q x else if p = 1 then ph1 q x else ph2 q x

set_option maxHeartbeats 4000000 in
lemma phr0 (q x : ℕ) : ph q 0 x = ph0 q x := rfl
set_option maxHeartbeats 4000000 in
lemma phr1 (q x : ℕ) : ph q 1 x = ph1 q x := rfl
set_option maxHeartbeats 4000000 in
lemma phr2 (q x : ℕ) : ph q 2 x = ph2 q x := rfl
def D (q j p : ℕ) : ℕ :=
  if j = 0 then (if p = 0 then 6*q+4 else if p = 1 then 6*q+7 else 6*q+4)
  else if j = 1 then (if p = 0 then 24*q+20 else if p = 1 then 30*q+29 else 15*q+14)
  else if j = 2 then (if p = 0 then 9*q+7 else if p = 1 then 21*q+19 else 30*q+31)
  else if j = 3 then (if p = 0 then 2 else if p = 1 then 27*q+26 else 6*q+2)
  else 0

set_option maxHeartbeats 4000000 in
lemma z0 (q : ℕ) (hq : 2 ≤ q) (x : ℕ) (hx : ¬ dom (36*q+33) x) : ph0 q x = x := by
  unfold dom at hx
  unfold ph0
  by_cases h : x < 21*q+17
  · refine (if_pos h).trans ?_
    by_cases h : x < 9*q+10
    · refine (if_pos h).trans ?_
      by_cases h : x < 6*q+5
      · refine (if_pos h).trans ?_
        by_cases h : x < 6*q+2
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 6*q+8
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 15*q+13
      · refine (if_pos h).trans ?_
        by_cases h : x < 12*q+11
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 18*q+15
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 27*q+27
    · refine (if_pos h).trans ?_
      by_cases h : x < 24*q+22
      · refine (if_pos h).trans ?_
        by_cases h : x < 21*q+20
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 24*q+25
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 30*q+32
      · refine (if_pos h).trans ?_
        by_cases h : x < 30*q+28
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 36*q+32
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl

set_option maxHeartbeats 4000000 in
lemma z1 (q : ℕ) (hq : 2 ≤ q) (x : ℕ) (hx : ¬ dom (36*q+33) x) : ph1 q x = x := by
  unfold dom at hx
  unfold ph1
  by_cases h : x < 21*q+17
  · refine (if_pos h).trans ?_
    by_cases h : x < 9*q+10
    · refine (if_pos h).trans ?_
      by_cases h : x < 6*q+5
      · refine (if_pos h).trans ?_
        by_cases h : x < 6*q+2
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 6*q+8
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 15*q+13
      · refine (if_pos h).trans ?_
        by_cases h : x < 12*q+11
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 18*q+15
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 27*q+27
    · refine (if_pos h).trans ?_
      by_cases h : x < 24*q+22
      · refine (if_pos h).trans ?_
        by_cases h : x < 21*q+20
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 24*q+25
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 30*q+32
      · refine (if_pos h).trans ?_
        by_cases h : x < 30*q+28
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 36*q+32
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl

set_option maxHeartbeats 4000000 in
lemma z2 (q : ℕ) (hq : 2 ≤ q) (x : ℕ) (hx : ¬ dom (36*q+33) x) : ph2 q x = x := by
  unfold dom at hx
  unfold ph2
  by_cases h : x < 21*q+17
  · refine (if_pos h).trans ?_
    by_cases h : x < 9*q+10
    · refine (if_pos h).trans ?_
      by_cases h : x < 6*q+5
      · refine (if_pos h).trans ?_
        by_cases h : x < 6*q+2
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 6*q+8
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 15*q+13
      · refine (if_pos h).trans ?_
        by_cases h : x < 12*q+11
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 18*q+15
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 27*q+27
    · refine (if_pos h).trans ?_
      by_cases h : x < 24*q+22
      · refine (if_pos h).trans ?_
        by_cases h : x < 21*q+20
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 24*q+25
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 30*q+32
      · refine (if_pos h).trans ?_
        by_cases h : x < 30*q+28
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 36*q+32
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl

set_option maxHeartbeats 4000000 in
lemma l0r0 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 0 (4 + 2*j) = 9*q+10 + 1*j ∧ ph q 0 (9*q+6 - 1*j) = 36*q+29 - 2*j ∧ ph q 0 (27*q+23 - 1*j) = 27*q+27 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 4 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
set_option maxHeartbeats 4000000 in
lemma l0r1 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 1 (4 + 2*j) = 9*q+10 + 1*j ∧ ph q 1 (9*q+6 - 1*j) = 36*q+29 - 2*j ∧ ph q 1 (27*q+23 - 1*j) = 27*q+27 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 4 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
set_option maxHeartbeats 4000000 in
lemma l0r2 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 2 (4 + 2*j) = 9*q+10 + 1*j ∧ ph q 2 (9*q+6 - 1*j) = 36*q+29 - 2*j ∧ ph q 2 (27*q+23 - 1*j) = 27*q+27 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 4 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
set_option maxHeartbeats 4000000 in
lemma l0 (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-1) :
    ph q p (4 + 2*j) = 9*q+10 + 1*j ∧ ph q p (9*q+6 - 1*j) = 36*q+29 - 2*j ∧ ph q p (27*q+23 - 1*j) = 27*q+27 + 1*j := by
  interval_cases p
  · exact l0r0 q hq j hj
  · exact l0r1 q hq j hj
  · exact l0r2 q hq j hj

set_option maxHeartbeats 4000000 in
lemma l1r0 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 0 (36*q+28 - 2*j) = 9*q+5 - 1*j ∧ ph q 0 (9*q+10 + 1*j) = 5 + 2*j ∧ ph q 0 (27*q+28 + 1*j) = 27*q+23 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
set_option maxHeartbeats 4000000 in
lemma l1r1 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 1 (36*q+28 - 2*j) = 9*q+5 - 1*j ∧ ph q 1 (9*q+10 + 1*j) = 5 + 2*j ∧ ph q 1 (27*q+28 + 1*j) = 27*q+23 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
set_option maxHeartbeats 4000000 in
lemma l1r2 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 2 (36*q+28 - 2*j) = 9*q+5 - 1*j ∧ ph q 2 (9*q+10 + 1*j) = 5 + 2*j ∧ ph q 2 (27*q+28 + 1*j) = 27*q+23 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
set_option maxHeartbeats 4000000 in
lemma l1 (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-1) :
    ph q p (36*q+28 - 2*j) = 9*q+5 - 1*j ∧ ph q p (9*q+10 + 1*j) = 5 + 2*j ∧ ph q p (27*q+28 + 1*j) = 27*q+23 - 1*j := by
  interval_cases p
  · exact l1r0 q hq j hj
  · exact l1r1 q hq j hj
  · exact l1r2 q hq j hj

set_option maxHeartbeats 4000000 in
lemma l2r0 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 0 (36*q+29 - 2*j) = 15*q+12 - 1*j ∧ ph q 0 (15*q+16 + 1*j) = 4 + 2*j ∧ ph q 0 (21*q+21 + 1*j) = 21*q+17 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
set_option maxHeartbeats 4000000 in
lemma l2r1 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 1 (36*q+29 - 2*j) = 15*q+12 - 1*j ∧ ph q 1 (15*q+16 + 1*j) = 4 + 2*j ∧ ph q 1 (21*q+21 + 1*j) = 21*q+17 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
set_option maxHeartbeats 4000000 in
lemma l2r2 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 2 (36*q+29 - 2*j) = 15*q+12 - 1*j ∧ ph q 2 (15*q+16 + 1*j) = 4 + 2*j ∧ ph q 2 (21*q+21 + 1*j) = 21*q+17 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
set_option maxHeartbeats 4000000 in
lemma l2 (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-1) :
    ph q p (36*q+29 - 2*j) = 15*q+12 - 1*j ∧ ph q p (15*q+16 + 1*j) = 4 + 2*j ∧ ph q p (21*q+21 + 1*j) = 21*q+17 - 1*j := by
  interval_cases p
  · exact l2r0 q hq j hj
  · exact l2r1 q hq j hj
  · exact l2r2 q hq j hj

set_option maxHeartbeats 4000000 in
lemma l3r0 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 0 (5 + 2*j) = 15*q+17 + 1*j ∧ ph q 0 (15*q+12 - 1*j) = 36*q+28 - 2*j ∧ ph q 0 (21*q+16 - 1*j) = 21*q+21 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
set_option maxHeartbeats 4000000 in
lemma l3r1 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 1 (5 + 2*j) = 15*q+17 + 1*j ∧ ph q 1 (15*q+12 - 1*j) = 36*q+28 - 2*j ∧ ph q 1 (21*q+16 - 1*j) = 21*q+21 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
set_option maxHeartbeats 4000000 in
lemma l3r2 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 2 (5 + 2*j) = 15*q+17 + 1*j ∧ ph q 2 (15*q+12 - 1*j) = 36*q+28 - 2*j ∧ ph q 2 (21*q+16 - 1*j) = 21*q+21 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
set_option maxHeartbeats 4000000 in
lemma l3 (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-1) :
    ph q p (5 + 2*j) = 15*q+17 + 1*j ∧ ph q p (15*q+12 - 1*j) = 36*q+28 - 2*j ∧ ph q p (21*q+16 - 1*j) = 21*q+21 + 1*j := by
  interval_cases p
  · exact l3r0 q hq j hj
  · exact l3r1 q hq j hj
  · exact l3r2 q hq j hj

set_option maxHeartbeats 4000000 in
lemma l4 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (3) = 6*q+5 ∧ ph q 0 (6*q+2) = 36*q+30 ∧ ph q 2 (30*q+28) = 30*q+31 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l5 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (6*q+7) = 30*q+31 ∧ ph q 1 (24*q+24) = 30*q+26 ∧ ph q 1 (6*q+2) = 12*q+9 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l6 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (6*q+3) = 24*q+20 ∧ ph q 0 (18*q+17) = 30*q+30 ∧ ph q 2 (12*q+13) = 18*q+16 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l7 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (12*q+9) = 6*q+6 ∧ ph q 0 (30*q+30) = 24*q+24 ∧ ph q 0 (30*q+27) = 6*q+3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l8 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (6*q+3) = 18*q+16 ∧ ph q 1 (12*q+13) = 30*q+30 ∧ ph q 2 (18*q+17) = 24*q+20 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l9 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (3) = 24*q+24 ∧ ph q 1 (24*q+21) = 36*q+30 ∧ ph q 1 (12*q+9) = 12*q+12 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l10 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (30*q+31) = 12*q+13 ∧ ph q 2 (18*q+15) = 6*q+2 ∧ ph q 2 (24*q+20) = 18*q+18 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l11 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (12*q+10) = 12*q+12 ∧ ph q 1 (2) = 24*q+23 ∧ ph q 0 (24*q+21) = 36*q+31 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l12 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (12*q+11) = 21*q+18 ∧ ph q 2 (9*q+7) = 24*q+22 ∧ ph q 0 (15*q+15) = 27*q+26 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l13 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (6*q+5) = 18*q+16 ∧ ph q 2 (12*q+11) = 30*q+28 ∧ ph q 1 (18*q+17) = 24*q+22 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l14 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (12*q+13) = 21*q+20 ∧ ph q 1 (9*q+7) = 24*q+20 ∧ ph q 2 (15*q+13) = 27*q+26 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l15 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (30*q+31) = 30*q+28 ∧ ph q 1 (36*q+30) = 6*q+2 ∧ ph q 1 (6*q+5) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l16 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (18*q+16) = 12*q+13 ∧ ph q 1 (30*q+30) = 18*q+17 ∧ ph q 1 (24*q+20) = 6*q+3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l17 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (24*q+24) = 3 ∧ ph q 0 (12*q+12) = 12*q+9 ∧ ph q 0 (36*q+30) = 24*q+21 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l18 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (15*q+14) = 24*q+22 ∧ ph q 2 (9*q+8) = 21*q+19 ∧ ph q 1 (12*q+11) = 27*q+25 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l19 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (12*q+10) = 6*q+6 ∧ ph q 2 (30*q+29) = 24*q+23 ∧ ph q 1 (30*q+27) = 6*q+4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l20 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (15*q+13) = 21*q+18 ∧ ph q 2 (6*q+5) = 21*q+20 ∧ ph q 1 (15*q+15) = 30*q+28 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l21 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (9*q+8) = 24*q+23 ∧ ph q 2 (15*q+15) = 27*q+25 ∧ ph q 2 (12*q+10) = 21*q+18 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l22 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (9*q+9) = 30*q+26 ∧ ph q 0 (21*q+17) = 27*q+24 ∧ ph q 2 (6*q+7) = 15*q+16 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l23 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (6*q+6) = 21*q+19 ∧ ph q 0 (15*q+13) = 30*q+27 ∧ ph q 1 (15*q+14) = 21*q+20 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l24 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (36*q+31) = 27*q+25 ∧ ph q 1 (27*q+27) = 2 ∧ ph q 1 (9*q+8) = 9*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l25 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (24*q+22) = 9*q+6 ∧ ph q 1 (21*q+17) = 12*q+11 ∧ ph q 0 (27*q+27) = 15*q+16 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l26 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (18*q+15) = 12*q+11 ∧ ph q 0 (30*q+29) = 18*q+18 ∧ ph q 2 (24*q+22) = 6*q+4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l27 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (21*q+20) = 15*q+14 ∧ ph q 2 (30*q+27) = 15*q+13 ∧ ph q 2 (21*q+19) = 6*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l28 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (21*q+19) = 9*q+9 ∧ ph q 1 (24*q+23) = 15*q+14 ∧ ph q 0 (27*q+24) = 12*q+10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l29 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (21*q+18) = 9*q+8 ∧ ph q 0 (24*q+23) = 15*q+15 ∧ ph q 2 (27*q+25) = 12*q+10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l30 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (27*q+25) = 18*q+17 ∧ ph q 1 (27*q+25) = 9*q+8 ∧ ph q 2 (18*q+16) = 9*q+8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l31 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (27*q+26) = 2 ∧ ph q 2 (9*q+9) = 9*q+7 ∧ ph q 2 (36*q+31) = 27*q+24 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l32 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (30*q+28) = 15*q+13 ∧ ph q 1 (21*q+18) = 6*q+5 ∧ ph q 1 (21*q+20) = 15*q+15 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l33 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (24*q+22) = 15*q+16 ∧ ph q 2 (27*q+27) = 12*q+11 ∧ ph q 2 (21*q+17) = 9*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l34 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (18*q+16) = 9*q+9 ∧ ph q 2 (27*q+26) = 18*q+17 ∧ ph q 1 (27*q+24) = 9*q+7 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l35 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (6*q+4) = 27*q+24 ∧ ph q 2 (21*q+20) = 30*q+29 ∧ ph q 1 (9*q+9) = 15*q+13 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l36 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (30*q+28) = 36*q+31 ∧ ph q 2 (6*q+3) = 6*q+5 ∧ ph q 2 (2) = 30*q+30 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l37 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (6*q+6) = 24*q+21 ∧ ph q 1 (18*q+15) = 30*q+27 ∧ ph q 1 (12*q+12) = 18*q+18 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l38 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (36*q+31) = 12*q+10 ∧ ph q 2 (12*q+12) = 2 ∧ ph q 2 (24*q+23) = 24*q+21 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l39 (q : ℕ) (hq : 2 ≤ q) :
    ph q 2 (24*q+21) = 24*q+24 ∧ ph q 2 (3) = 12*q+12 ∧ ph q 2 (12*q+9) = 36*q+30 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l40 (q : ℕ) (hq : 2 ≤ q) :
    ph q 2 (6*q+6) = 3 ∧ ph q 2 (30*q+30) = 30*q+27 ∧ ph q 2 (36*q+30) = 6*q+3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l41 (q : ℕ) (hq : 2 ≤ q) :
    ph q 2 (21*q+18) = 12*q+9 ∧ ph q 2 (27*q+24) = 15*q+15 ∧ ph q 2 (24*q+24) = 9*q+9 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l42 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (6*q+4) = 36*q+33 ∧ ph q 1 (36*q+33) = 30*q+29 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l43 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (6*q+7) = 36*q+33 ∧ ph q 2 (36*q+33) = 30*q+26 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l44 (q : ℕ) (hq : 2 ≤ q) :
    ph q 2 (6*q+4) = 36*q+33 ∧ ph q 0 (36*q+33) = 30*q+29 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l45 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (24*q+20) = 36*q+34 ∧ ph q 2 (36*q+34) = 12*q+13 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l46 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (30*q+29) = 36*q+34 ∧ ph q 0 (36*q+34) = 6*q+4 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l47 (q : ℕ) (hq : 2 ≤ q) :
    ph q 2 (15*q+14) = 36*q+34 ∧ ph q 1 (36*q+34) = 21*q+19 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l48 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (9*q+7) = 36*q+35 ∧ ph q 1 (36*q+35) = 27*q+26 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l49 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (21*q+19) = 36*q+35 ∧ ph q 2 (36*q+35) = 15*q+14 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l50 (q : ℕ) (hq : 2 ≤ q) :
    ph q 2 (30*q+31) = 36*q+35 ∧ ph q 0 (36*q+35) = 6*q+2 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l51 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (2) = 36*q+36 ∧ ph q 2 (36*q+36) = 36*q+31 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l52 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (27*q+26) = 36*q+36 ∧ ph q 0 (36*q+36) = 9*q+7 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l53 (q : ℕ) (hq : 2 ≤ q) :
    ph q 2 (6*q+2) = 36*q+36 ∧ ph q 1 (36*q+36) = 30*q+31 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma f0 (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-1) :
    FF (36*q+33) (ph q) (D q) p (4 + 2*j) ∧ FF (36*q+33) (ph q) (D q) p (9*q+6 - 1*j) ∧ FF (36*q+33) (ph q) (D q) p (27*q+23 - 1*j) :=
  ⟨(tri3 (by omega) (p1 := p) (p2 := (p + (4 + 2*j)) % 3) (p3 := (p + (9*q+10 + 1*j)) % 3) ⟨(l0 q hq p hp j hj).1, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (9*q+6 - 1*j)) % 3) (p3 := (p + (36*q+29 - 2*j)) % 3) ⟨(l0 q hq p hp j hj).2.1, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (27*q+23 - 1*j)) % 3) (p3 := (p + (27*q+27 + 1*j)) % 3) ⟨(l0 q hq p hp j hj).2.2, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).1, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1⟩

set_option maxHeartbeats 4000000 in
lemma f1 (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-1) :
    FF (36*q+33) (ph q) (D q) p (36*q+28 - 2*j) ∧ FF (36*q+33) (ph q) (D q) p (9*q+10 + 1*j) ∧ FF (36*q+33) (ph q) (D q) p (27*q+28 + 1*j) :=
  ⟨(tri3 (by omega) (p1 := p) (p2 := (p + (36*q+28 - 2*j)) % 3) (p3 := (p + (9*q+5 - 1*j)) % 3) ⟨(l1 q hq p hp j hj).1, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (9*q+10 + 1*j)) % 3) (p3 := (p + (5 + 2*j)) % 3) ⟨(l1 q hq p hp j hj).2.1, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (27*q+28 + 1*j)) % 3) (p3 := (p + (27*q+23 - 1*j)) % 3) ⟨(l1 q hq p hp j hj).2.2, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).1, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1⟩

set_option maxHeartbeats 4000000 in
lemma f2 (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-1) :
    FF (36*q+33) (ph q) (D q) p (36*q+29 - 2*j) ∧ FF (36*q+33) (ph q) (D q) p (15*q+16 + 1*j) ∧ FF (36*q+33) (ph q) (D q) p (21*q+21 + 1*j) :=
  ⟨(tri3 (by omega) (p1 := p) (p2 := (p + (36*q+29 - 2*j)) % 3) (p3 := (p + (15*q+12 - 1*j)) % 3) ⟨(l2 q hq p hp j hj).1, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (15*q+16 + 1*j)) % 3) (p3 := (p + (4 + 2*j)) % 3) ⟨(l2 q hq p hp j hj).2.1, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (21*q+21 + 1*j)) % 3) (p3 := (p + (21*q+17 - 1*j)) % 3) ⟨(l2 q hq p hp j hj).2.2, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).1, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1⟩

set_option maxHeartbeats 4000000 in
lemma f3 (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-1) :
    FF (36*q+33) (ph q) (D q) p (5 + 2*j) ∧ FF (36*q+33) (ph q) (D q) p (15*q+12 - 1*j) ∧ FF (36*q+33) (ph q) (D q) p (21*q+16 - 1*j) :=
  ⟨(tri3 (by omega) (p1 := p) (p2 := (p + (5 + 2*j)) % 3) (p3 := (p + (15*q+17 + 1*j)) % 3) ⟨(l3 q hq p hp j hj).1, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (15*q+12 - 1*j)) % 3) (p3 := (p + (36*q+28 - 2*j)) % 3) ⟨(l3 q hq p hp j hj).2.1, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (21*q+16 - 1*j)) % 3) (p3 := (p + (21*q+21 + 1*j)) % 3) ⟨(l3 q hq p hp j hj).2.2, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).1, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1⟩

set_option maxHeartbeats 4000000 in
lemma f4 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (3) ∧ FF (36*q+33) (ph q) (D q) 0 (6*q+2) ∧ FF (36*q+33) (ph q) (D q) 2 (30*q+28) :=
  tri3 (by omega) (l4 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f5 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (6*q+7) ∧ FF (36*q+33) (ph q) (D q) 1 (24*q+24) ∧ FF (36*q+33) (ph q) (D q) 1 (6*q+2) :=
  tri3 (by omega) (l5 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f6 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (6*q+3) ∧ FF (36*q+33) (ph q) (D q) 0 (18*q+17) ∧ FF (36*q+33) (ph q) (D q) 2 (12*q+13) :=
  tri3 (by omega) (l6 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f7 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (12*q+9) ∧ FF (36*q+33) (ph q) (D q) 0 (30*q+30) ∧ FF (36*q+33) (ph q) (D q) 0 (30*q+27) :=
  tri3 (by omega) (l7 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f8 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (6*q+3) ∧ FF (36*q+33) (ph q) (D q) 1 (12*q+13) ∧ FF (36*q+33) (ph q) (D q) 2 (18*q+17) :=
  tri3 (by omega) (l8 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f9 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (3) ∧ FF (36*q+33) (ph q) (D q) 1 (24*q+21) ∧ FF (36*q+33) (ph q) (D q) 1 (12*q+9) :=
  tri3 (by omega) (l9 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f10 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (30*q+31) ∧ FF (36*q+33) (ph q) (D q) 2 (18*q+15) ∧ FF (36*q+33) (ph q) (D q) 2 (24*q+20) :=
  tri3 (by omega) (l10 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f11 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (12*q+10) ∧ FF (36*q+33) (ph q) (D q) 1 (2) ∧ FF (36*q+33) (ph q) (D q) 0 (24*q+21) :=
  tri3 (by omega) (l11 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f12 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (12*q+11) ∧ FF (36*q+33) (ph q) (D q) 2 (9*q+7) ∧ FF (36*q+33) (ph q) (D q) 0 (15*q+15) :=
  tri3 (by omega) (l12 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f13 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (6*q+5) ∧ FF (36*q+33) (ph q) (D q) 2 (12*q+11) ∧ FF (36*q+33) (ph q) (D q) 1 (18*q+17) :=
  tri3 (by omega) (l13 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f14 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (12*q+13) ∧ FF (36*q+33) (ph q) (D q) 1 (9*q+7) ∧ FF (36*q+33) (ph q) (D q) 2 (15*q+13) :=
  tri3 (by omega) (l14 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f15 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (30*q+31) ∧ FF (36*q+33) (ph q) (D q) 1 (36*q+30) ∧ FF (36*q+33) (ph q) (D q) 1 (6*q+5) :=
  tri3 (by omega) (l15 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f16 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (18*q+16) ∧ FF (36*q+33) (ph q) (D q) 1 (30*q+30) ∧ FF (36*q+33) (ph q) (D q) 1 (24*q+20) :=
  tri3 (by omega) (l16 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f17 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (24*q+24) ∧ FF (36*q+33) (ph q) (D q) 0 (12*q+12) ∧ FF (36*q+33) (ph q) (D q) 0 (36*q+30) :=
  tri3 (by omega) (l17 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f18 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (15*q+14) ∧ FF (36*q+33) (ph q) (D q) 2 (9*q+8) ∧ FF (36*q+33) (ph q) (D q) 1 (12*q+11) :=
  tri3 (by omega) (l18 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f19 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (12*q+10) ∧ FF (36*q+33) (ph q) (D q) 2 (30*q+29) ∧ FF (36*q+33) (ph q) (D q) 1 (30*q+27) :=
  tri3 (by omega) (l19 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f20 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (15*q+13) ∧ FF (36*q+33) (ph q) (D q) 2 (6*q+5) ∧ FF (36*q+33) (ph q) (D q) 1 (15*q+15) :=
  tri3 (by omega) (l20 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f21 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (9*q+8) ∧ FF (36*q+33) (ph q) (D q) 2 (15*q+15) ∧ FF (36*q+33) (ph q) (D q) 2 (12*q+10) :=
  tri3 (by omega) (l21 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f22 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (9*q+9) ∧ FF (36*q+33) (ph q) (D q) 0 (21*q+17) ∧ FF (36*q+33) (ph q) (D q) 2 (6*q+7) :=
  tri3 (by omega) (l22 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f23 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (6*q+6) ∧ FF (36*q+33) (ph q) (D q) 0 (15*q+13) ∧ FF (36*q+33) (ph q) (D q) 1 (15*q+14) :=
  tri3 (by omega) (l23 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f24 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (36*q+31) ∧ FF (36*q+33) (ph q) (D q) 1 (27*q+27) ∧ FF (36*q+33) (ph q) (D q) 1 (9*q+8) :=
  tri3 (by omega) (l24 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f25 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (24*q+22) ∧ FF (36*q+33) (ph q) (D q) 1 (21*q+17) ∧ FF (36*q+33) (ph q) (D q) 0 (27*q+27) :=
  tri3 (by omega) (l25 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f26 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (18*q+15) ∧ FF (36*q+33) (ph q) (D q) 0 (30*q+29) ∧ FF (36*q+33) (ph q) (D q) 2 (24*q+22) :=
  tri3 (by omega) (l26 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f27 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (21*q+20) ∧ FF (36*q+33) (ph q) (D q) 2 (30*q+27) ∧ FF (36*q+33) (ph q) (D q) 2 (21*q+19) :=
  tri3 (by omega) (l27 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f28 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (21*q+19) ∧ FF (36*q+33) (ph q) (D q) 1 (24*q+23) ∧ FF (36*q+33) (ph q) (D q) 0 (27*q+24) :=
  tri3 (by omega) (l28 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f29 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (21*q+18) ∧ FF (36*q+33) (ph q) (D q) 0 (24*q+23) ∧ FF (36*q+33) (ph q) (D q) 2 (27*q+25) :=
  tri3 (by omega) (l29 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f30 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (27*q+25) ∧ FF (36*q+33) (ph q) (D q) 1 (27*q+25) ∧ FF (36*q+33) (ph q) (D q) 2 (18*q+16) :=
  tri3 (by omega) (l30 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f31 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (27*q+26) ∧ FF (36*q+33) (ph q) (D q) 2 (9*q+9) ∧ FF (36*q+33) (ph q) (D q) 2 (36*q+31) :=
  tri3 (by omega) (l31 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f32 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (30*q+28) ∧ FF (36*q+33) (ph q) (D q) 1 (21*q+18) ∧ FF (36*q+33) (ph q) (D q) 1 (21*q+20) :=
  tri3 (by omega) (l32 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f33 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (24*q+22) ∧ FF (36*q+33) (ph q) (D q) 2 (27*q+27) ∧ FF (36*q+33) (ph q) (D q) 2 (21*q+17) :=
  tri3 (by omega) (l33 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f34 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (18*q+16) ∧ FF (36*q+33) (ph q) (D q) 2 (27*q+26) ∧ FF (36*q+33) (ph q) (D q) 1 (27*q+24) :=
  tri3 (by omega) (l34 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f35 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (6*q+4) ∧ FF (36*q+33) (ph q) (D q) 2 (21*q+20) ∧ FF (36*q+33) (ph q) (D q) 1 (9*q+9) :=
  tri3 (by omega) (l35 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f36 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (30*q+28) ∧ FF (36*q+33) (ph q) (D q) 2 (6*q+3) ∧ FF (36*q+33) (ph q) (D q) 2 (2) :=
  tri3 (by omega) (l36 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f37 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (6*q+6) ∧ FF (36*q+33) (ph q) (D q) 1 (18*q+15) ∧ FF (36*q+33) (ph q) (D q) 1 (12*q+12) :=
  tri3 (by omega) (l37 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f38 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (36*q+31) ∧ FF (36*q+33) (ph q) (D q) 2 (12*q+12) ∧ FF (36*q+33) (ph q) (D q) 2 (24*q+23) :=
  tri3 (by omega) (l38 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f39 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 2 (24*q+21) ∧ FF (36*q+33) (ph q) (D q) 2 (3) ∧ FF (36*q+33) (ph q) (D q) 2 (12*q+9) :=
  tri3 (by omega) (l39 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f40 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 2 (6*q+6) ∧ FF (36*q+33) (ph q) (D q) 2 (30*q+30) ∧ FF (36*q+33) (ph q) (D q) 2 (36*q+30) :=
  tri3 (by omega) (l40 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f41 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 2 (21*q+18) ∧ FF (36*q+33) (ph q) (D q) 2 (27*q+24) ∧ FF (36*q+33) (ph q) (D q) 2 (24*q+24) :=
  tri3 (by omega) (l41 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f42 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (6*q+4) ∧ FF (36*q+33) (ph q) (D q) 1 (36*q+33) :=
  tri2 (by omega) (j := 0) (by omega) ⟨(l42 q hq).1, (l42 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f43 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (6*q+7) ∧ FF (36*q+33) (ph q) (D q) 2 (36*q+33) :=
  tri2 (by omega) (j := 0) (by omega) ⟨(l43 q hq).1, (l43 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f44 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 2 (6*q+4) ∧ FF (36*q+33) (ph q) (D q) 0 (36*q+33) :=
  tri2 (by omega) (j := 0) (by omega) ⟨(l44 q hq).1, (l44 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f45 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (24*q+20) ∧ FF (36*q+33) (ph q) (D q) 2 (36*q+34) :=
  tri2 (by omega) (j := 1) (by omega) ⟨(l45 q hq).1, (l45 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f46 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (30*q+29) ∧ FF (36*q+33) (ph q) (D q) 0 (36*q+34) :=
  tri2 (by omega) (j := 1) (by omega) ⟨(l46 q hq).1, (l46 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f47 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 2 (15*q+14) ∧ FF (36*q+33) (ph q) (D q) 1 (36*q+34) :=
  tri2 (by omega) (j := 1) (by omega) ⟨(l47 q hq).1, (l47 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f48 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (9*q+7) ∧ FF (36*q+33) (ph q) (D q) 1 (36*q+35) :=
  tri2 (by omega) (j := 2) (by omega) ⟨(l48 q hq).1, (l48 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f49 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (21*q+19) ∧ FF (36*q+33) (ph q) (D q) 2 (36*q+35) :=
  tri2 (by omega) (j := 2) (by omega) ⟨(l49 q hq).1, (l49 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f50 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 2 (30*q+31) ∧ FF (36*q+33) (ph q) (D q) 0 (36*q+35) :=
  tri2 (by omega) (j := 2) (by omega) ⟨(l50 q hq).1, (l50 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f51 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (2) ∧ FF (36*q+33) (ph q) (D q) 2 (36*q+36) :=
  tri2 (by omega) (j := 3) (by omega) ⟨(l51 q hq).1, (l51 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f52 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (27*q+26) ∧ FF (36*q+33) (ph q) (D q) 0 (36*q+36) :=
  tri2 (by omega) (j := 3) (by omega) ⟨(l52 q hq).1, (l52 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f53 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+33) (ph q) (D q) 2 (6*q+2) ∧ FF (36*q+33) (ph q) (D q) 1 (36*q+36) :=
  tri2 (by omega) (j := 3) (by omega) ⟨(l53 q hq).1, (l53 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

end C3.P3
end

section
open Equiv
namespace C3.P3
open C7

set_option maxHeartbeats 4000000 in
/-- Every dart of a ring vertex of parity 0 lies on a ladder or in the core. -/
lemma cov0 (q : ℕ) (hq : 5 ≤ q) (P : ℕ → Prop)
    (h0_0 : ∀ j, j < 3*q-1 → P (4 + 2*j))
    (h0_1 : ∀ j, j < 3*q-1 → P (9*q+6 - 1*j))
    (h0_2 : ∀ j, j < 3*q-1 → P (27*q+23 - 1*j))
    (h1_0 : ∀ j, j < 3*q-1 → P (36*q+28 - 2*j))
    (h1_1 : ∀ j, j < 3*q-1 → P (9*q+10 + 1*j))
    (h1_2 : ∀ j, j < 3*q-1 → P (27*q+28 + 1*j))
    (h2_0 : ∀ j, j < 3*q-1 → P (36*q+29 - 2*j))
    (h2_1 : ∀ j, j < 3*q-1 → P (15*q+16 + 1*j))
    (h2_2 : ∀ j, j < 3*q-1 → P (21*q+21 + 1*j))
    (h3_0 : ∀ j, j < 3*q-1 → P (5 + 2*j))
    (h3_1 : ∀ j, j < 3*q-1 → P (15*q+12 - 1*j))
    (h3_2 : ∀ j, j < 3*q-1 → P (21*q+16 - 1*j))
    (k4_0 : P (3)) (k4_1 : P (6*q+2)) (k5_0 : P (6*q+7)) (k6_0 : P (6*q+3)) (k6_1 : P (18*q+17)) (k7_0 : P (12*q+9)) (k7_1 : P (30*q+30)) (k7_2 : P (30*q+27)) (k11_0 : P (12*q+10)) (k11_2 : P (24*q+21)) (k12_0 : P (12*q+11)) (k12_2 : P (15*q+15)) (k13_0 : P (6*q+5)) (k14_0 : P (12*q+13)) (k15_0 : P (30*q+31)) (k16_0 : P (18*q+16)) (k17_0 : P (24*q+24)) (k17_1 : P (12*q+12)) (k17_2 : P (36*q+30)) (k18_0 : P (15*q+14)) (k21_0 : P (9*q+8)) (k22_0 : P (9*q+9)) (k22_1 : P (21*q+17)) (k23_0 : P (6*q+6)) (k23_1 : P (15*q+13)) (k24_0 : P (36*q+31)) (k25_0 : P (24*q+22)) (k25_2 : P (27*q+27)) (k26_0 : P (18*q+15)) (k26_1 : P (30*q+29)) (k27_0 : P (21*q+20)) (k28_0 : P (21*q+19)) (k28_2 : P (27*q+24)) (k29_0 : P (21*q+18)) (k29_1 : P (24*q+23)) (k30_0 : P (27*q+25)) (k31_0 : P (27*q+26)) (k32_0 : P (30*q+28)) (k42_0 : P (6*q+4)) (k44_1 : P (36*q+33)) (k45_0 : P (24*q+20)) (k46_1 : P (36*q+34)) (k48_0 : P (9*q+7)) (k50_1 : P (36*q+35)) (k51_0 : P (2)) (k52_1 : P (36*q+36))
    (x : ℕ) (hx : dom (36*q+33) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 5) ∨ (5 ≤ x ∧ x < 6*q+1) ∨ (6*q+1 ≤ x ∧ x < 6*q+8) ∨ (6*q+8 ≤ x ∧ x < 9*q+7) ∨ (9*q+7 ≤ x ∧ x < 9*q+10) ∨ (9*q+10 ≤ x ∧ x < 12*q+9) ∨ (12*q+9 ≤ x ∧ x < 12*q+14) ∨ (12*q+14 ≤ x ∧ x < 15*q+13) ∨ (15*q+13 ≤ x ∧ x < 15*q+16) ∨ (15*q+16 ≤ x ∧ x < 18*q+15) ∨ (18*q+15 ≤ x ∧ x < 18*q+18) ∨ (18*q+18 ≤ x ∧ x < 21*q+17) ∨ (21*q+17 ≤ x ∧ x < 21*q+21) ∨ (21*q+21 ≤ x ∧ x < 24*q+20) ∨ (24*q+20 ≤ x ∧ x < 24*q+25) ∨ (24*q+25 ≤ x ∧ x < 27*q+24) ∨ (27*q+24 ≤ x ∧ x < 27*q+28) ∨ (27*q+28 ≤ x ∧ x < 30*q+27) ∨ (30*q+27 ≤ x ∧ x < 30*q+33) ∨ (30*q+33 ≤ x ∧ x < 36*q+29) ∨ (36*q+29 ≤ x ∧ x < 36*q+32) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 ∨ x = 4 by omega) with e | e | e
      · exact cst k51_0 (by omega)
      · exact cst k4_0 (by omega)
      · exact cst (h0_0 (0) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h0_0 ((x-(4))/2) (by omega)) (by omega)
      · exact cst (h3_0 ((x-(5))/2) (by omega)) (by omega)
      · exact cst (h0_0 ((x-(4))/2) (by omega)) (by omega)
      · exact cst (h3_0 ((x-(5))/2) (by omega)) (by omega)
    · rcases (show x = 6*q+1 ∨ x = 6*q+2 ∨ x = 6*q+3 ∨ x = 6*q+4 ∨ x = 6*q+5 ∨ x = 6*q+6 ∨ x = 6*q+7 by omega) with e | e | e | e | e | e | e
      · exact cst (h3_0 (3*q-2) (by omega)) (by omega)
      · exact cst k4_1 (by omega)
      · exact cst k6_0 (by omega)
      · exact cst k42_0 (by omega)
      · exact cst k13_0 (by omega)
      · exact cst k23_0 (by omega)
      · exact cst k5_0 (by omega)
    · exact cst (h0_1 (((9*q+6)-x)) (by omega)) (by omega)
    · rcases (show x = 9*q+7 ∨ x = 9*q+8 ∨ x = 9*q+9 by omega) with e | e | e
      · exact cst k48_0 (by omega)
      · exact cst k21_0 (by omega)
      · exact cst k22_0 (by omega)
    · exact cst (h1_1 ((x-(9*q+10))) (by omega)) (by omega)
    · rcases (show x = 12*q+9 ∨ x = 12*q+10 ∨ x = 12*q+11 ∨ x = 12*q+12 ∨ x = 12*q+13 by omega) with e | e | e | e | e
      · exact cst k7_0 (by omega)
      · exact cst k11_0 (by omega)
      · exact cst k12_0 (by omega)
      · exact cst k17_1 (by omega)
      · exact cst k14_0 (by omega)
    · exact cst (h3_1 (((15*q+12)-x)) (by omega)) (by omega)
    · rcases (show x = 15*q+13 ∨ x = 15*q+14 ∨ x = 15*q+15 by omega) with e | e | e
      · exact cst k23_1 (by omega)
      · exact cst k18_0 (by omega)
      · exact cst k12_2 (by omega)
    · exact cst (h2_1 ((x-(15*q+16))) (by omega)) (by omega)
    · rcases (show x = 18*q+15 ∨ x = 18*q+16 ∨ x = 18*q+17 by omega) with e | e | e
      · exact cst k26_0 (by omega)
      · exact cst k16_0 (by omega)
      · exact cst k6_1 (by omega)
    · exact cst (h3_2 (((21*q+16)-x)) (by omega)) (by omega)
    · rcases (show x = 21*q+17 ∨ x = 21*q+18 ∨ x = 21*q+19 ∨ x = 21*q+20 by omega) with e | e | e | e
      · exact cst k22_1 (by omega)
      · exact cst k29_0 (by omega)
      · exact cst k28_0 (by omega)
      · exact cst k27_0 (by omega)
    · exact cst (h2_2 ((x-(21*q+21))) (by omega)) (by omega)
    · rcases (show x = 24*q+20 ∨ x = 24*q+21 ∨ x = 24*q+22 ∨ x = 24*q+23 ∨ x = 24*q+24 by omega) with e | e | e | e | e
      · exact cst k45_0 (by omega)
      · exact cst k11_2 (by omega)
      · exact cst k25_0 (by omega)
      · exact cst k29_1 (by omega)
      · exact cst k17_0 (by omega)
    · exact cst (h0_2 (((27*q+23)-x)) (by omega)) (by omega)
    · rcases (show x = 27*q+24 ∨ x = 27*q+25 ∨ x = 27*q+26 ∨ x = 27*q+27 by omega) with e | e | e | e
      · exact cst k28_2 (by omega)
      · exact cst k30_0 (by omega)
      · exact cst k31_0 (by omega)
      · exact cst k25_2 (by omega)
    · exact cst (h1_2 ((x-(27*q+28))) (by omega)) (by omega)
    · rcases (show x = 30*q+27 ∨ x = 30*q+28 ∨ x = 30*q+29 ∨ x = 30*q+30 ∨ x = 30*q+31 ∨ x = 30*q+32 by omega) with e | e | e | e | e | e
      · exact cst k7_2 (by omega)
      · exact cst k32_0 (by omega)
      · exact cst k26_1 (by omega)
      · exact cst k7_1 (by omega)
      · exact cst k15_0 (by omega)
      · exact cst (h1_0 (3*q-2) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_0 (((36*q+28)-x)/2) (by omega)) (by omega)
      · exact cst (h2_0 (((36*q+29)-x)/2) (by omega)) (by omega)
      · exact cst (h1_0 (((36*q+28)-x)/2) (by omega)) (by omega)
      · exact cst (h2_0 (((36*q+29)-x)/2) (by omega)) (by omega)
    · rcases (show x = 36*q+29 ∨ x = 36*q+30 ∨ x = 36*q+31 by omega) with e | e | e
      · exact cst (h2_0 (0) (by omega)) (by omega)
      · exact cst k17_2 (by omega)
      · exact cst k24_0 (by omega)
  · rcases (show x = 36*q+33 ∨ x = 36*q+34 ∨ x = 36*q+35 ∨ x = 36*q+36 by omega) with e | e | e | e
    · exact cst k44_1 (by omega)
    · exact cst k46_1 (by omega)
    · exact cst k50_1 (by omega)
    · exact cst k52_1 (by omega)

set_option maxHeartbeats 4000000 in
lemma facts0 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (hx : dom (36*q+33) x) : FF (36*q+33) (ph q) (D q) 0 x :=
  cov0 q hq (fun x => FF (36*q+33) (ph q) (D q) 0 x)
    (fun j hj => (f0 q (by omega) 0 (by omega) (j) hj).1)
    (fun j hj => (f0 q (by omega) 0 (by omega) (j) hj).2.1)
    (fun j hj => (f0 q (by omega) 0 (by omega) (j) hj).2.2)
    (fun j hj => (f1 q (by omega) 0 (by omega) (j) hj).1)
    (fun j hj => (f1 q (by omega) 0 (by omega) (j) hj).2.1)
    (fun j hj => (f1 q (by omega) 0 (by omega) (j) hj).2.2)
    (fun j hj => (f2 q (by omega) 0 (by omega) (j) hj).1)
    (fun j hj => (f2 q (by omega) 0 (by omega) (j) hj).2.1)
    (fun j hj => (f2 q (by omega) 0 (by omega) (j) hj).2.2)
    (fun j hj => (f3 q (by omega) 0 (by omega) (j) hj).1)
    (fun j hj => (f3 q (by omega) 0 (by omega) (j) hj).2.1)
    (fun j hj => (f3 q (by omega) 0 (by omega) (j) hj).2.2)
    (f4 q (by omega)).1
    (f4 q (by omega)).2.1
    (f5 q (by omega)).1
    (f6 q (by omega)).1
    (f6 q (by omega)).2.1
    (f7 q (by omega)).1
    (f7 q (by omega)).2.1
    (f7 q (by omega)).2.2
    (f11 q (by omega)).1
    (f11 q (by omega)).2.2
    (f12 q (by omega)).1
    (f12 q (by omega)).2.2
    (f13 q (by omega)).1
    (f14 q (by omega)).1
    (f15 q (by omega)).1
    (f16 q (by omega)).1
    (f17 q (by omega)).1
    (f17 q (by omega)).2.1
    (f17 q (by omega)).2.2
    (f18 q (by omega)).1
    (f21 q (by omega)).1
    (f22 q (by omega)).1
    (f22 q (by omega)).2.1
    (f23 q (by omega)).1
    (f23 q (by omega)).2.1
    (f24 q (by omega)).1
    (f25 q (by omega)).1
    (f25 q (by omega)).2.2
    (f26 q (by omega)).1
    (f26 q (by omega)).2.1
    (f27 q (by omega)).1
    (f28 q (by omega)).1
    (f28 q (by omega)).2.2
    (f29 q (by omega)).1
    (f29 q (by omega)).2.1
    (f30 q (by omega)).1
    (f31 q (by omega)).1
    (f32 q (by omega)).1
    (f42 q (by omega)).1
    (f44 q (by omega)).2
    (f45 q (by omega)).1
    (f46 q (by omega)).2
    (f48 q (by omega)).1
    (f50 q (by omega)).2
    (f51 q (by omega)).1
    (f52 q (by omega)).2
    x hx

end C3.P3
end

section
open Equiv
namespace C3.P3
open C7

set_option maxHeartbeats 4000000 in
theorem conn0 (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (36*q+33) x → R x (ph q 0 x)) :
    ∀ y, dom (36*q+33) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 3*q-1 → R (4 + 2*j) (9*q+10 + 1*j) := by
    intro j hj
    exact cst (st (4 + 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 3*q-1 → R (9*q+6 - 1*j) (36*q+29 - 2*j) := by
    intro j hj
    exact cst (st (9*q+6 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 3*q-1 → R (27*q+23 - 1*j) (27*q+27 + 1*j) := by
    intro j hj
    exact cst (st (27*q+23 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 3*q-1 → R (36*q+28 - 2*j) (9*q+5 - 1*j) := by
    intro j hj
    exact cst (st (36*q+28 - 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 3*q-1 → R (9*q+10 + 1*j) (5 + 2*j) := by
    intro j hj
    exact cst (st (9*q+10 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 3*q-1 → R (27*q+28 + 1*j) (27*q+23 - 1*j) := by
    intro j hj
    exact cst (st (27*q+28 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 3*q-1 → R (36*q+29 - 2*j) (15*q+12 - 1*j) := by
    intro j hj
    exact cst (st (36*q+29 - 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 3*q-1 → R (15*q+16 + 1*j) (4 + 2*j) := by
    intro j hj
    exact cst (st (15*q+16 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 3*q-1 → R (21*q+21 + 1*j) (21*q+17 - 1*j) := by
    intro j hj
    exact cst (st (21*q+21 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 3*q-1 → R (5 + 2*j) (15*q+17 + 1*j) := by
    intro j hj
    exact cst (st (5 + 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 3*q-1 → R (15*q+12 - 1*j) (36*q+28 - 2*j) := by
    intro j hj
    exact cst (st (15*q+12 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 3*q-1 → R (21*q+16 - 1*j) (21*q+21 + 1*j) := by
    intro j hj
    exact cst (st (21*q+16 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 0 < 3*q-2 → R (4 + 2*(j+0)) (4 + 2*(j+1)) := by
    intro j hj
    have w0 : R (4 + 2*(j+0)) (9*q+10 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+10 + 1*(j+0)) (5 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (5 + 2*(j+0)) (15*q+17 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+17 + 1*(j+0)) (4 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G0_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (4 + 2*(0)) (4 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 0 < 3*q-2 → R (9*q+6 - 1*(j+0)) (9*q+6 - 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+6 - 1*(j+0)) (36*q+29 - 2*(j+0)) := cst (e0_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+29 - 2*(j+0)) (15*q+12 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+12 - 1*(j+0)) (36*q+28 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+28 - 2*(j+0)) (9*q+5 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G0_1_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (9*q+6 - 1*(0)) (9*q+6 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 3*q-1 → R (27*q+23 - 1*(j+1)) (27*q+23 - 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+23 - 1*(j+1)) (27*q+27 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+27 + 1*(j+1)) (27*q+23 - 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (27*q+23 - 1*(0)) (27*q+23 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < 3*q-2 → R (36*q+28 - 2*(j+0)) (36*q+28 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+28 - 2*(j+0)) (9*q+5 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+5 - 1*(j+0)) (36*q+29 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+29 - 2*(j+1)) (15*q+12 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+12 - 1*(j+1)) (36*q+28 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (36*q+28 - 2*(0)) (36*q+28 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 0 < 3*q-2 → R (9*q+10 + 1*(j+0)) (9*q+10 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+10 + 1*(j+0)) (5 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (5 + 2*(j+0)) (15*q+17 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+17 + 1*(j+0)) (4 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (4 + 2*(j+1)) (9*q+10 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G1_1_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (9*q+10 + 1*(0)) (9*q+10 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 3*q-1 → R (27*q+28 + 1*(j+1)) (27*q+28 + 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+28 + 1*(j+1)) (27*q+23 - 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+23 - 1*(j+1)) (27*q+27 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (27*q+28 + 1*(0)) (27*q+28 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 3*q-2 → R (36*q+29 - 2*(j+0)) (36*q+29 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+29 - 2*(j+0)) (15*q+12 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+12 - 1*(j+0)) (36*q+28 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+28 - 2*(j+0)) (9*q+5 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+5 - 1*(j+0)) (36*q+29 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (36*q+29 - 2*(0)) (36*q+29 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 0 < 3*q-2 → R (15*q+16 + 1*(j+0)) (15*q+16 + 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+16 + 1*(j+0)) (4 + 2*(j+0)) := cst (e2_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (4 + 2*(j+0)) (9*q+10 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+10 + 1*(j+0)) (5 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (5 + 2*(j+0)) (15*q+17 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G2_1_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (15*q+16 + 1*(0)) (15*q+16 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 1 < 3*q-1 → R (21*q+21 + 1*(j+1)) (21*q+21 + 1*(j+0)) := by
    intro j hj
    have w0 : R (21*q+21 + 1*(j+1)) (21*q+17 - 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+17 - 1*(j+1)) (21*q+21 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G2_2_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (21*q+21 + 1*(0)) (21*q+21 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 3*q-2 → R (5 + 2*(j+0)) (5 + 2*(j+1)) := by
    intro j hj
    have w0 : R (5 + 2*(j+0)) (15*q+17 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+17 + 1*(j+0)) (4 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (4 + 2*(j+1)) (9*q+10 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+10 + 1*(j+1)) (5 + 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (5 + 2*(0)) (5 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 0 < 3*q-2 → R (15*q+12 - 1*(j+0)) (15*q+12 - 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+12 - 1*(j+0)) (36*q+28 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+28 - 2*(j+0)) (9*q+5 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+5 - 1*(j+0)) (36*q+29 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+29 - 2*(j+1)) (15*q+12 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G3_1_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (15*q+12 - 1*(0)) (15*q+12 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 1 < 3*q-1 → R (21*q+16 - 1*(j+1)) (21*q+16 - 1*(j+0)) := by
    intro j hj
    have w0 : R (21*q+16 - 1*(j+1)) (21*q+21 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+21 + 1*(j+1)) (21*q+17 - 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G3_2_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (21*q+16 - 1*(0)) (21*q+16 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (36*q+36) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l51 q (by omega)).1 : R (2) (36*q+36))
  have n2 : R 2 (27*q+26) := tr n0 (hR.symm (cst (st (27*q+26) (by unfold dom; omega)) rfl (l31 q (by omega)).1 : R (27*q+26) (2)))
  have n3 : R 2 (9*q+7) := tr n1 (cst (st (36*q+36) (by unfold dom; omega)) rfl (l52 q (by omega)).2 : R (36*q+36) (9*q+7))
  have n4 : R 2 (15*q+15) := tr n2 (hR.symm (cst (st (15*q+15) (by unfold dom; omega)) rfl (l12 q (by omega)).2.2 : R (15*q+15) (27*q+26)))
  have n5 : R 2 (36*q+35) := tr n3 (cst (st (9*q+7) (by unfold dom; omega)) rfl (l48 q (by omega)).1 : R (9*q+7) (36*q+35))
  have n6 : R 2 (24*q+23) := tr n4 (hR.symm (cst (st (24*q+23) (by unfold dom; omega)) rfl (l29 q (by omega)).2.1 : R (24*q+23) (15*q+15)))
  have n7 : R 2 (6*q+2) := tr n5 (cst (st (36*q+35) (by unfold dom; omega)) rfl (l50 q (by omega)).2 : R (36*q+35) (6*q+2))
  have n8 : R 2 (9*q+8) := tr n6 (hR.symm (cst (st (9*q+8) (by unfold dom; omega)) rfl (l21 q (by omega)).1 : R (9*q+8) (24*q+23)))
  have n9 : R 2 (36*q+30) := tr n7 (cst (st (6*q+2) (by unfold dom; omega)) rfl (l4 q (by omega)).2.1 : R (6*q+2) (36*q+30))
  have n10 : R 2 (21*q+18) := tr n8 (hR.symm (cst (st (21*q+18) (by unfold dom; omega)) rfl (l29 q (by omega)).1 : R (21*q+18) (9*q+8)))
  have n11 : R 2 (24*q+21) := tr n9 (cst (st (36*q+30) (by unfold dom; omega)) rfl (l17 q (by omega)).2.2 : R (36*q+30) (24*q+21))
  have n12 : R 2 (12*q+11) := tr n10 (hR.symm (cst (st (12*q+11) (by unfold dom; omega)) rfl (l12 q (by omega)).1 : R (12*q+11) (21*q+18)))
  have n13 : R 2 (36*q+31) := tr n11 (cst (st (24*q+21) (by unfold dom; omega)) rfl (l11 q (by omega)).2.2 : R (24*q+21) (36*q+31))
  have n14 : R 2 (18*q+15) := tr n12 (hR.symm (cst (st (18*q+15) (by unfold dom; omega)) rfl (l26 q (by omega)).1 : R (18*q+15) (12*q+11)))
  have n15 : R 2 (27*q+25) := tr n13 (cst (st (36*q+31) (by unfold dom; omega)) rfl (l24 q (by omega)).1 : R (36*q+31) (27*q+25))
  have n16 : R 2 (6*q+1) := tr n14 (hR.symm (cst (e3_0 (3*q-2) (by omega)) (by omega) (by omega) : R (6*q+1) (18*q+15)))
  have n17 : R 2 (18*q+17) := tr n15 (cst (st (27*q+25) (by unfold dom; omega)) rfl (l30 q (by omega)).1 : R (27*q+25) (18*q+17))
  have n18 : R 2 (5) := tr n16 (hR.symm (cst (G3_0_0 (3*q-2) (by omega)) (by omega) (by omega) : R (5) (6*q+1)))
  have n19 : R 2 (30*q+30) := tr n17 (cst (st (18*q+17) (by unfold dom; omega)) rfl (l6 q (by omega)).2.1 : R (18*q+17) (30*q+30))
  have n20 : R 2 (9*q+10) := tr n18 (hR.symm (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (9*q+10) (5)))
  have n21 : R 2 (24*q+24) := tr n19 (cst (st (30*q+30) (by unfold dom; omega)) rfl (l7 q (by omega)).2.1 : R (30*q+30) (24*q+24))
  have n22 : R 2 (4) := tr n20 (hR.symm (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (4) (9*q+10)))
  have n23 : R 2 (3) := tr n21 (cst (st (24*q+24) (by unfold dom; omega)) rfl (l17 q (by omega)).1 : R (24*q+24) (3))
  have n24 : R 2 (15*q+16) := tr n22 (hR.symm (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (15*q+16) (4)))
  have n25 : R 2 (6*q+5) := tr n23 (cst (st (3) (by unfold dom; omega)) rfl (l4 q (by omega)).1 : R (3) (6*q+5))
  have n26 : R 2 (27*q+27) := tr n24 (hR.symm (cst (st (27*q+27) (by unfold dom; omega)) rfl (l25 q (by omega)).2.2 : R (27*q+27) (15*q+16)))
  have n27 : R 2 (18*q+16) := tr n25 (cst (st (6*q+5) (by unfold dom; omega)) rfl (l13 q (by omega)).1 : R (6*q+5) (18*q+16))
  have n28 : R 2 (27*q+23) := tr n26 (hR.symm (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (27*q+23) (27*q+27)))
  have n29 : R 2 (12*q+13) := tr n27 (cst (st (18*q+16) (by unfold dom; omega)) rfl (l16 q (by omega)).1 : R (18*q+16) (12*q+13))
  have n30 : R 2 (24*q+25) := tr n28 (cst (G0_2_0 (3*q-2) (by omega)) (by omega) (by omega) : R (27*q+23) (24*q+25))
  have n31 : R 2 (27*q+28) := tr n28 (hR.symm (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (27*q+28) (27*q+23)))
  have n32 : R 2 (21*q+20) := tr n29 (cst (st (12*q+13) (by unfold dom; omega)) rfl (l14 q (by omega)).1 : R (12*q+13) (21*q+20))
  have n33 : R 2 (30*q+26) := tr n30 (hR.symm (cst (e1_2 (3*q-2) (by omega)) (by omega) (by omega) : R (30*q+26) (24*q+25)))
  have n34 : R 2 (15*q+14) := tr n32 (cst (st (21*q+20) (by unfold dom; omega)) rfl (l27 q (by omega)).1 : R (21*q+20) (15*q+14))
  have n35 : R 2 (9*q+9) := tr n33 (hR.symm (cst (st (9*q+9) (by unfold dom; omega)) rfl (l22 q (by omega)).1 : R (9*q+9) (30*q+26)))
  have n36 : R 2 (24*q+22) := tr n34 (cst (st (15*q+14) (by unfold dom; omega)) rfl (l18 q (by omega)).1 : R (15*q+14) (24*q+22))
  have n37 : R 2 (21*q+19) := tr n35 (hR.symm (cst (st (21*q+19) (by unfold dom; omega)) rfl (l28 q (by omega)).1 : R (21*q+19) (9*q+9)))
  have n38 : R 2 (9*q+6) := tr n36 (cst (st (24*q+22) (by unfold dom; omega)) rfl (l25 q (by omega)).1 : R (24*q+22) (9*q+6))
  have n39 : R 2 (6*q+6) := tr n37 (hR.symm (cst (st (6*q+6) (by unfold dom; omega)) rfl (l23 q (by omega)).1 : R (6*q+6) (21*q+19)))
  have n40 : R 2 (6*q+8) := tr n38 (cst (G0_1_0 (3*q-2) (by omega)) (by omega) (by omega) : R (9*q+6) (6*q+8))
  have n41 : R 2 (36*q+29) := tr n38 (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (9*q+6) (36*q+29))
  have n42 : R 2 (12*q+9) := tr n39 (hR.symm (cst (st (12*q+9) (by unfold dom; omega)) rfl (l7 q (by omega)).1 : R (12*q+9) (6*q+6)))
  have n43 : R 2 (30*q+33) := tr n40 (cst (e0_1 (3*q-2) (by omega)) (by omega) (by omega) : R (6*q+8) (30*q+33))
  have n44 : R 2 (15*q+12) := tr n41 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (36*q+29) (15*q+12))
  have n45 : R 2 (12*q+12) := tr n42 (hR.symm (cst (st (12*q+12) (by unfold dom; omega)) rfl (l17 q (by omega)).2.1 : R (12*q+12) (12*q+9)))
  have n46 : R 2 (12*q+14) := tr n43 (cst (e2_0 (3*q-2) (by omega)) (by omega) (by omega) : R (30*q+33) (12*q+14))
  have n47 : R 2 (36*q+28) := tr n44 (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (15*q+12) (36*q+28))
  have n48 : R 2 (12*q+10) := tr n45 (hR.symm (cst (st (12*q+10) (by unfold dom; omega)) rfl (l11 q (by omega)).1 : R (12*q+10) (12*q+12)))
  have n49 : R 2 (30*q+32) := tr n46 (cst (e3_1 (3*q-2) (by omega)) (by omega) (by omega) : R (12*q+14) (30*q+32))
  have n50 : R 2 (27*q+24) := tr n48 (hR.symm (cst (st (27*q+24) (by unfold dom; omega)) rfl (l28 q (by omega)).2.2 : R (27*q+24) (12*q+10)))
  have n51 : R 2 (6*q+7) := tr n49 (cst (e1_0 (3*q-2) (by omega)) (by omega) (by omega) : R (30*q+32) (6*q+7))
  have n52 : R 2 (21*q+17) := tr n50 (hR.symm (cst (st (21*q+17) (by unfold dom; omega)) rfl (l22 q (by omega)).2.1 : R (21*q+17) (27*q+24)))
  have n53 : R 2 (30*q+31) := tr n51 (cst (st (6*q+7) (by unfold dom; omega)) rfl (l5 q (by omega)).1 : R (6*q+7) (30*q+31))
  have n54 : R 2 (21*q+21) := tr n52 (hR.symm (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (21*q+21) (21*q+17)))
  have n55 : R 2 (30*q+28) := tr n53 (cst (st (30*q+31) (by unfold dom; omega)) rfl (l15 q (by omega)).1 : R (30*q+31) (30*q+28))
  have n56 : R 2 (24*q+19) := tr n54 (cst (G2_2_0 (3*q-2) (by omega)) (by omega) (by omega) : R (21*q+21) (24*q+19))
  have n57 : R 2 (21*q+16) := tr n54 (hR.symm (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (21*q+16) (21*q+21)))
  have n58 : R 2 (15*q+13) := tr n55 (cst (st (30*q+28) (by unfold dom; omega)) rfl (l32 q (by omega)).1 : R (30*q+28) (15*q+13))
  have n59 : R 2 (18*q+18) := tr n56 (hR.symm (cst (e3_2 (3*q-2) (by omega)) (by omega) (by omega) : R (18*q+18) (24*q+19)))
  have n60 : R 2 (30*q+27) := tr n58 (cst (st (15*q+13) (by unfold dom; omega)) rfl (l23 q (by omega)).2.1 : R (15*q+13) (30*q+27))
  have n61 : R 2 (30*q+29) := tr n59 (hR.symm (cst (st (30*q+29) (by unfold dom; omega)) rfl (l26 q (by omega)).2.1 : R (30*q+29) (18*q+18)))
  have n62 : R 2 (6*q+3) := tr n60 (cst (st (30*q+27) (by unfold dom; omega)) rfl (l7 q (by omega)).2.2 : R (30*q+27) (6*q+3))
  have n63 : R 2 (36*q+33) := tr n61 (hR.symm (cst (st (36*q+33) (by unfold dom; omega)) rfl (l44 q (by omega)).2 : R (36*q+33) (30*q+29)))
  have n64 : R 2 (24*q+20) := tr n62 (cst (st (6*q+3) (by unfold dom; omega)) rfl (l6 q (by omega)).1 : R (6*q+3) (24*q+20))
  have n65 : R 2 (6*q+4) := tr n63 (hR.symm (cst (st (6*q+4) (by unfold dom; omega)) rfl (l42 q (by omega)).1 : R (6*q+4) (36*q+33)))
  have n66 : R 2 (36*q+34) := tr n64 (cst (st (24*q+20) (by unfold dom; omega)) rfl (l45 q (by omega)).1 : R (24*q+20) (36*q+34))
  have A0_0 : ∀ j, j < 3*q-1 → R 2 (4 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n22 (cst (G0_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_1 : ∀ j, j < 3*q-1 → R 2 (9*q+6 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n38 (cst (G0_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_2 : ∀ j, j < 3*q-1 → R 2 (27*q+23 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n28 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < 3*q-1 → R 2 (36*q+28 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n47 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < 3*q-1 → R 2 (9*q+10 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n20 (cst (G1_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_2 : ∀ j, j < 3*q-1 → R 2 (27*q+28 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n31 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 3*q-1 → R 2 (36*q+29 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n41 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < 3*q-1 → R 2 (15*q+16 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n24 (cst (G2_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_2 : ∀ j, j < 3*q-1 → R 2 (21*q+21 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n54 (cst (G2_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_0 : ∀ j, j < 3*q-1 → R 2 (5 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n18 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_1 : ∀ j, j < 3*q-1 → R 2 (15*q+12 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n44 (cst (G3_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_2 : ∀ j, j < 3*q-1 → R 2 (21*q+16 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n57 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
  exact cov0 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n23 n7 n51 n62 n17 n42 n19 n60 n48 n11 n12 n4 n25 n29 n53 n27 n21 n45 n9 n34 n8 n35 n52 n39 n58 n13 n36 n26 n14 n61 n32 n37 n50 n10 n6 n15 n2 n55 n65 n63 n64 n66 n3 n5 n0 n1

end C3.P3
end

section
open Equiv
namespace C3.P3
open C7

set_option maxHeartbeats 4000000 in
/-- Every dart of a ring vertex of parity 1 lies on a ladder or in the core. -/
lemma cov1 (q : ℕ) (hq : 5 ≤ q) (P : ℕ → Prop)
    (h0_0 : ∀ j, j < 3*q-1 → P (4 + 2*j))
    (h0_1 : ∀ j, j < 3*q-1 → P (9*q+6 - 1*j))
    (h0_2 : ∀ j, j < 3*q-1 → P (27*q+23 - 1*j))
    (h1_0 : ∀ j, j < 3*q-1 → P (36*q+28 - 2*j))
    (h1_1 : ∀ j, j < 3*q-1 → P (9*q+10 + 1*j))
    (h1_2 : ∀ j, j < 3*q-1 → P (27*q+28 + 1*j))
    (h2_0 : ∀ j, j < 3*q-1 → P (36*q+29 - 2*j))
    (h2_1 : ∀ j, j < 3*q-1 → P (15*q+16 + 1*j))
    (h2_2 : ∀ j, j < 3*q-1 → P (21*q+21 + 1*j))
    (h3_0 : ∀ j, j < 3*q-1 → P (5 + 2*j))
    (h3_1 : ∀ j, j < 3*q-1 → P (15*q+12 - 1*j))
    (h3_2 : ∀ j, j < 3*q-1 → P (21*q+16 - 1*j))
    (k5_1 : P (24*q+24)) (k5_2 : P (6*q+2)) (k8_0 : P (6*q+3)) (k8_1 : P (12*q+13)) (k9_0 : P (3)) (k9_1 : P (24*q+21)) (k9_2 : P (12*q+9)) (k10_0 : P (30*q+31)) (k11_1 : P (2)) (k13_2 : P (18*q+17)) (k14_1 : P (9*q+7)) (k15_1 : P (36*q+30)) (k15_2 : P (6*q+5)) (k16_1 : P (30*q+30)) (k16_2 : P (24*q+20)) (k18_2 : P (12*q+11)) (k19_0 : P (12*q+10)) (k19_2 : P (30*q+27)) (k20_0 : P (15*q+13)) (k20_2 : P (15*q+15)) (k23_2 : P (15*q+14)) (k24_1 : P (27*q+27)) (k24_2 : P (9*q+8)) (k25_1 : P (21*q+17)) (k28_1 : P (24*q+23)) (k30_1 : P (27*q+25)) (k32_1 : P (21*q+18)) (k32_2 : P (21*q+20)) (k33_0 : P (24*q+22)) (k34_0 : P (18*q+16)) (k34_2 : P (27*q+24)) (k35_0 : P (6*q+4)) (k35_2 : P (9*q+9)) (k36_0 : P (30*q+28)) (k37_0 : P (6*q+6)) (k37_1 : P (18*q+15)) (k37_2 : P (12*q+12)) (k38_0 : P (36*q+31)) (k42_1 : P (36*q+33)) (k43_0 : P (6*q+7)) (k46_0 : P (30*q+29)) (k47_1 : P (36*q+34)) (k48_1 : P (36*q+35)) (k49_0 : P (21*q+19)) (k52_0 : P (27*q+26)) (k53_1 : P (36*q+36))
    (x : ℕ) (hx : dom (36*q+33) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 5) ∨ (5 ≤ x ∧ x < 6*q+1) ∨ (6*q+1 ≤ x ∧ x < 6*q+8) ∨ (6*q+8 ≤ x ∧ x < 9*q+7) ∨ (9*q+7 ≤ x ∧ x < 9*q+10) ∨ (9*q+10 ≤ x ∧ x < 12*q+9) ∨ (12*q+9 ≤ x ∧ x < 12*q+14) ∨ (12*q+14 ≤ x ∧ x < 15*q+13) ∨ (15*q+13 ≤ x ∧ x < 15*q+16) ∨ (15*q+16 ≤ x ∧ x < 18*q+15) ∨ (18*q+15 ≤ x ∧ x < 18*q+18) ∨ (18*q+18 ≤ x ∧ x < 21*q+17) ∨ (21*q+17 ≤ x ∧ x < 21*q+21) ∨ (21*q+21 ≤ x ∧ x < 24*q+20) ∨ (24*q+20 ≤ x ∧ x < 24*q+25) ∨ (24*q+25 ≤ x ∧ x < 27*q+24) ∨ (27*q+24 ≤ x ∧ x < 27*q+28) ∨ (27*q+28 ≤ x ∧ x < 30*q+27) ∨ (30*q+27 ≤ x ∧ x < 30*q+33) ∨ (30*q+33 ≤ x ∧ x < 36*q+29) ∨ (36*q+29 ≤ x ∧ x < 36*q+32) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 ∨ x = 4 by omega) with e | e | e
      · exact cst k11_1 (by omega)
      · exact cst k9_0 (by omega)
      · exact cst (h0_0 (0) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h0_0 ((x-(4))/2) (by omega)) (by omega)
      · exact cst (h3_0 ((x-(5))/2) (by omega)) (by omega)
      · exact cst (h0_0 ((x-(4))/2) (by omega)) (by omega)
      · exact cst (h3_0 ((x-(5))/2) (by omega)) (by omega)
    · rcases (show x = 6*q+1 ∨ x = 6*q+2 ∨ x = 6*q+3 ∨ x = 6*q+4 ∨ x = 6*q+5 ∨ x = 6*q+6 ∨ x = 6*q+7 by omega) with e | e | e | e | e | e | e
      · exact cst (h3_0 (3*q-2) (by omega)) (by omega)
      · exact cst k5_2 (by omega)
      · exact cst k8_0 (by omega)
      · exact cst k35_0 (by omega)
      · exact cst k15_2 (by omega)
      · exact cst k37_0 (by omega)
      · exact cst k43_0 (by omega)
    · exact cst (h0_1 (((9*q+6)-x)) (by omega)) (by omega)
    · rcases (show x = 9*q+7 ∨ x = 9*q+8 ∨ x = 9*q+9 by omega) with e | e | e
      · exact cst k14_1 (by omega)
      · exact cst k24_2 (by omega)
      · exact cst k35_2 (by omega)
    · exact cst (h1_1 ((x-(9*q+10))) (by omega)) (by omega)
    · rcases (show x = 12*q+9 ∨ x = 12*q+10 ∨ x = 12*q+11 ∨ x = 12*q+12 ∨ x = 12*q+13 by omega) with e | e | e | e | e
      · exact cst k9_2 (by omega)
      · exact cst k19_0 (by omega)
      · exact cst k18_2 (by omega)
      · exact cst k37_2 (by omega)
      · exact cst k8_1 (by omega)
    · exact cst (h3_1 (((15*q+12)-x)) (by omega)) (by omega)
    · rcases (show x = 15*q+13 ∨ x = 15*q+14 ∨ x = 15*q+15 by omega) with e | e | e
      · exact cst k20_0 (by omega)
      · exact cst k23_2 (by omega)
      · exact cst k20_2 (by omega)
    · exact cst (h2_1 ((x-(15*q+16))) (by omega)) (by omega)
    · rcases (show x = 18*q+15 ∨ x = 18*q+16 ∨ x = 18*q+17 by omega) with e | e | e
      · exact cst k37_1 (by omega)
      · exact cst k34_0 (by omega)
      · exact cst k13_2 (by omega)
    · exact cst (h3_2 (((21*q+16)-x)) (by omega)) (by omega)
    · rcases (show x = 21*q+17 ∨ x = 21*q+18 ∨ x = 21*q+19 ∨ x = 21*q+20 by omega) with e | e | e | e
      · exact cst k25_1 (by omega)
      · exact cst k32_1 (by omega)
      · exact cst k49_0 (by omega)
      · exact cst k32_2 (by omega)
    · exact cst (h2_2 ((x-(21*q+21))) (by omega)) (by omega)
    · rcases (show x = 24*q+20 ∨ x = 24*q+21 ∨ x = 24*q+22 ∨ x = 24*q+23 ∨ x = 24*q+24 by omega) with e | e | e | e | e
      · exact cst k16_2 (by omega)
      · exact cst k9_1 (by omega)
      · exact cst k33_0 (by omega)
      · exact cst k28_1 (by omega)
      · exact cst k5_1 (by omega)
    · exact cst (h0_2 (((27*q+23)-x)) (by omega)) (by omega)
    · rcases (show x = 27*q+24 ∨ x = 27*q+25 ∨ x = 27*q+26 ∨ x = 27*q+27 by omega) with e | e | e | e
      · exact cst k34_2 (by omega)
      · exact cst k30_1 (by omega)
      · exact cst k52_0 (by omega)
      · exact cst k24_1 (by omega)
    · exact cst (h1_2 ((x-(27*q+28))) (by omega)) (by omega)
    · rcases (show x = 30*q+27 ∨ x = 30*q+28 ∨ x = 30*q+29 ∨ x = 30*q+30 ∨ x = 30*q+31 ∨ x = 30*q+32 by omega) with e | e | e | e | e | e
      · exact cst k19_2 (by omega)
      · exact cst k36_0 (by omega)
      · exact cst k46_0 (by omega)
      · exact cst k16_1 (by omega)
      · exact cst k10_0 (by omega)
      · exact cst (h1_0 (3*q-2) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_0 (((36*q+28)-x)/2) (by omega)) (by omega)
      · exact cst (h2_0 (((36*q+29)-x)/2) (by omega)) (by omega)
      · exact cst (h1_0 (((36*q+28)-x)/2) (by omega)) (by omega)
      · exact cst (h2_0 (((36*q+29)-x)/2) (by omega)) (by omega)
    · rcases (show x = 36*q+29 ∨ x = 36*q+30 ∨ x = 36*q+31 by omega) with e | e | e
      · exact cst (h2_0 (0) (by omega)) (by omega)
      · exact cst k15_1 (by omega)
      · exact cst k38_0 (by omega)
  · rcases (show x = 36*q+33 ∨ x = 36*q+34 ∨ x = 36*q+35 ∨ x = 36*q+36 by omega) with e | e | e | e
    · exact cst k42_1 (by omega)
    · exact cst k47_1 (by omega)
    · exact cst k48_1 (by omega)
    · exact cst k53_1 (by omega)

set_option maxHeartbeats 4000000 in
lemma facts1 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (hx : dom (36*q+33) x) : FF (36*q+33) (ph q) (D q) 1 x :=
  cov1 q hq (fun x => FF (36*q+33) (ph q) (D q) 1 x)
    (fun j hj => (f0 q (by omega) 1 (by omega) (j) hj).1)
    (fun j hj => (f0 q (by omega) 1 (by omega) (j) hj).2.1)
    (fun j hj => (f0 q (by omega) 1 (by omega) (j) hj).2.2)
    (fun j hj => (f1 q (by omega) 1 (by omega) (j) hj).1)
    (fun j hj => (f1 q (by omega) 1 (by omega) (j) hj).2.1)
    (fun j hj => (f1 q (by omega) 1 (by omega) (j) hj).2.2)
    (fun j hj => (f2 q (by omega) 1 (by omega) (j) hj).1)
    (fun j hj => (f2 q (by omega) 1 (by omega) (j) hj).2.1)
    (fun j hj => (f2 q (by omega) 1 (by omega) (j) hj).2.2)
    (fun j hj => (f3 q (by omega) 1 (by omega) (j) hj).1)
    (fun j hj => (f3 q (by omega) 1 (by omega) (j) hj).2.1)
    (fun j hj => (f3 q (by omega) 1 (by omega) (j) hj).2.2)
    (f5 q (by omega)).2.1
    (f5 q (by omega)).2.2
    (f8 q (by omega)).1
    (f8 q (by omega)).2.1
    (f9 q (by omega)).1
    (f9 q (by omega)).2.1
    (f9 q (by omega)).2.2
    (f10 q (by omega)).1
    (f11 q (by omega)).2.1
    (f13 q (by omega)).2.2
    (f14 q (by omega)).2.1
    (f15 q (by omega)).2.1
    (f15 q (by omega)).2.2
    (f16 q (by omega)).2.1
    (f16 q (by omega)).2.2
    (f18 q (by omega)).2.2
    (f19 q (by omega)).1
    (f19 q (by omega)).2.2
    (f20 q (by omega)).1
    (f20 q (by omega)).2.2
    (f23 q (by omega)).2.2
    (f24 q (by omega)).2.1
    (f24 q (by omega)).2.2
    (f25 q (by omega)).2.1
    (f28 q (by omega)).2.1
    (f30 q (by omega)).2.1
    (f32 q (by omega)).2.1
    (f32 q (by omega)).2.2
    (f33 q (by omega)).1
    (f34 q (by omega)).1
    (f34 q (by omega)).2.2
    (f35 q (by omega)).1
    (f35 q (by omega)).2.2
    (f36 q (by omega)).1
    (f37 q (by omega)).1
    (f37 q (by omega)).2.1
    (f37 q (by omega)).2.2
    (f38 q (by omega)).1
    (f42 q (by omega)).2
    (f43 q (by omega)).1
    (f46 q (by omega)).1
    (f47 q (by omega)).2
    (f48 q (by omega)).2
    (f49 q (by omega)).1
    (f52 q (by omega)).1
    (f53 q (by omega)).2
    x hx

end C3.P3
end

section
open Equiv
namespace C3.P3
open C7

set_option maxHeartbeats 4000000 in
theorem conn1 (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (36*q+33) x → R x (ph q 1 x)) :
    ∀ y, dom (36*q+33) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 3*q-1 → R (4 + 2*j) (9*q+10 + 1*j) := by
    intro j hj
    exact cst (st (4 + 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) 1 (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 3*q-1 → R (9*q+6 - 1*j) (36*q+29 - 2*j) := by
    intro j hj
    exact cst (st (9*q+6 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 1 (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 3*q-1 → R (27*q+23 - 1*j) (27*q+27 + 1*j) := by
    intro j hj
    exact cst (st (27*q+23 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 1 (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 3*q-1 → R (36*q+28 - 2*j) (9*q+5 - 1*j) := by
    intro j hj
    exact cst (st (36*q+28 - 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) 1 (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 3*q-1 → R (9*q+10 + 1*j) (5 + 2*j) := by
    intro j hj
    exact cst (st (9*q+10 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 1 (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 3*q-1 → R (27*q+28 + 1*j) (27*q+23 - 1*j) := by
    intro j hj
    exact cst (st (27*q+28 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 1 (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 3*q-1 → R (36*q+29 - 2*j) (15*q+12 - 1*j) := by
    intro j hj
    exact cst (st (36*q+29 - 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) 1 (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 3*q-1 → R (15*q+16 + 1*j) (4 + 2*j) := by
    intro j hj
    exact cst (st (15*q+16 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 1 (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 3*q-1 → R (21*q+21 + 1*j) (21*q+17 - 1*j) := by
    intro j hj
    exact cst (st (21*q+21 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 1 (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 3*q-1 → R (5 + 2*j) (15*q+17 + 1*j) := by
    intro j hj
    exact cst (st (5 + 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) 1 (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 3*q-1 → R (15*q+12 - 1*j) (36*q+28 - 2*j) := by
    intro j hj
    exact cst (st (15*q+12 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 1 (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 3*q-1 → R (21*q+16 - 1*j) (21*q+21 + 1*j) := by
    intro j hj
    exact cst (st (21*q+16 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 1 (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 0 < 3*q-2 → R (4 + 2*(j+0)) (4 + 2*(j+1)) := by
    intro j hj
    have w0 : R (4 + 2*(j+0)) (9*q+10 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+10 + 1*(j+0)) (5 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (5 + 2*(j+0)) (15*q+17 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+17 + 1*(j+0)) (4 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G0_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (4 + 2*(0)) (4 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 0 < 3*q-2 → R (9*q+6 - 1*(j+0)) (9*q+6 - 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+6 - 1*(j+0)) (36*q+29 - 2*(j+0)) := cst (e0_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+29 - 2*(j+0)) (15*q+12 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+12 - 1*(j+0)) (36*q+28 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+28 - 2*(j+0)) (9*q+5 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G0_1_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (9*q+6 - 1*(0)) (9*q+6 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 3*q-1 → R (27*q+23 - 1*(j+1)) (27*q+23 - 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+23 - 1*(j+1)) (27*q+27 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+27 + 1*(j+1)) (27*q+23 - 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (27*q+23 - 1*(0)) (27*q+23 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < 3*q-2 → R (36*q+28 - 2*(j+0)) (36*q+28 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+28 - 2*(j+0)) (9*q+5 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+5 - 1*(j+0)) (36*q+29 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+29 - 2*(j+1)) (15*q+12 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+12 - 1*(j+1)) (36*q+28 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (36*q+28 - 2*(0)) (36*q+28 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 0 < 3*q-2 → R (9*q+10 + 1*(j+0)) (9*q+10 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+10 + 1*(j+0)) (5 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (5 + 2*(j+0)) (15*q+17 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+17 + 1*(j+0)) (4 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (4 + 2*(j+1)) (9*q+10 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G1_1_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (9*q+10 + 1*(0)) (9*q+10 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 3*q-1 → R (27*q+28 + 1*(j+1)) (27*q+28 + 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+28 + 1*(j+1)) (27*q+23 - 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+23 - 1*(j+1)) (27*q+27 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (27*q+28 + 1*(0)) (27*q+28 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 3*q-2 → R (36*q+29 - 2*(j+0)) (36*q+29 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+29 - 2*(j+0)) (15*q+12 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+12 - 1*(j+0)) (36*q+28 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+28 - 2*(j+0)) (9*q+5 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+5 - 1*(j+0)) (36*q+29 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (36*q+29 - 2*(0)) (36*q+29 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 0 < 3*q-2 → R (15*q+16 + 1*(j+0)) (15*q+16 + 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+16 + 1*(j+0)) (4 + 2*(j+0)) := cst (e2_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (4 + 2*(j+0)) (9*q+10 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+10 + 1*(j+0)) (5 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (5 + 2*(j+0)) (15*q+17 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G2_1_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (15*q+16 + 1*(0)) (15*q+16 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 1 < 3*q-1 → R (21*q+21 + 1*(j+1)) (21*q+21 + 1*(j+0)) := by
    intro j hj
    have w0 : R (21*q+21 + 1*(j+1)) (21*q+17 - 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+17 - 1*(j+1)) (21*q+21 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G2_2_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (21*q+21 + 1*(0)) (21*q+21 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 3*q-2 → R (5 + 2*(j+0)) (5 + 2*(j+1)) := by
    intro j hj
    have w0 : R (5 + 2*(j+0)) (15*q+17 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+17 + 1*(j+0)) (4 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (4 + 2*(j+1)) (9*q+10 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+10 + 1*(j+1)) (5 + 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (5 + 2*(0)) (5 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 0 < 3*q-2 → R (15*q+12 - 1*(j+0)) (15*q+12 - 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+12 - 1*(j+0)) (36*q+28 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+28 - 2*(j+0)) (9*q+5 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+5 - 1*(j+0)) (36*q+29 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+29 - 2*(j+1)) (15*q+12 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G3_1_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (15*q+12 - 1*(0)) (15*q+12 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 1 < 3*q-1 → R (21*q+16 - 1*(j+1)) (21*q+16 - 1*(j+0)) := by
    intro j hj
    have w0 : R (21*q+16 - 1*(j+1)) (21*q+21 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+21 + 1*(j+1)) (21*q+17 - 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G3_2_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (21*q+16 - 1*(0)) (21*q+16 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (24*q+23) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l11 q (by omega)).2.1 : R (2) (24*q+23))
  have n2 : R 2 (27*q+27) := tr n0 (hR.symm (cst (st (27*q+27) (by unfold dom; omega)) rfl (l24 q (by omega)).2.1 : R (27*q+27) (2)))
  have n3 : R 2 (15*q+14) := tr n1 (cst (st (24*q+23) (by unfold dom; omega)) rfl (l28 q (by omega)).2.1 : R (24*q+23) (15*q+14))
  have n4 : R 2 (27*q+23) := tr n2 (hR.symm (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (27*q+23) (27*q+27)))
  have n5 : R 2 (21*q+20) := tr n3 (cst (st (15*q+14) (by unfold dom; omega)) rfl (l23 q (by omega)).2.2 : R (15*q+14) (21*q+20))
  have n6 : R 2 (24*q+25) := tr n4 (cst (G0_2_0 (3*q-2) (by omega)) (by omega) (by omega) : R (27*q+23) (24*q+25))
  have n7 : R 2 (27*q+28) := tr n4 (hR.symm (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (27*q+28) (27*q+23)))
  have n8 : R 2 (15*q+15) := tr n5 (cst (st (21*q+20) (by unfold dom; omega)) rfl (l32 q (by omega)).2.2 : R (21*q+20) (15*q+15))
  have n9 : R 2 (30*q+26) := tr n6 (hR.symm (cst (e1_2 (3*q-2) (by omega)) (by omega) (by omega) : R (30*q+26) (24*q+25)))
  have n10 : R 2 (30*q+28) := tr n8 (cst (st (15*q+15) (by unfold dom; omega)) rfl (l20 q (by omega)).2.2 : R (15*q+15) (30*q+28))
  have n11 : R 2 (24*q+24) := tr n9 (hR.symm (cst (st (24*q+24) (by unfold dom; omega)) rfl (l5 q (by omega)).2.1 : R (24*q+24) (30*q+26)))
  have n12 : R 2 (36*q+31) := tr n10 (cst (st (30*q+28) (by unfold dom; omega)) rfl (l36 q (by omega)).1 : R (30*q+28) (36*q+31))
  have n13 : R 2 (3) := tr n11 (hR.symm (cst (st (3) (by unfold dom; omega)) rfl (l9 q (by omega)).1 : R (3) (24*q+24)))
  have n14 : R 2 (12*q+10) := tr n12 (cst (st (36*q+31) (by unfold dom; omega)) rfl (l38 q (by omega)).1 : R (36*q+31) (12*q+10))
  have n15 : R 2 (6*q+5) := tr n13 (hR.symm (cst (st (6*q+5) (by unfold dom; omega)) rfl (l15 q (by omega)).2.2 : R (6*q+5) (3)))
  have n16 : R 2 (6*q+6) := tr n14 (cst (st (12*q+10) (by unfold dom; omega)) rfl (l19 q (by omega)).1 : R (12*q+10) (6*q+6))
  have n17 : R 2 (21*q+18) := tr n15 (hR.symm (cst (st (21*q+18) (by unfold dom; omega)) rfl (l32 q (by omega)).2.1 : R (21*q+18) (6*q+5)))
  have n18 : R 2 (24*q+21) := tr n16 (cst (st (6*q+6) (by unfold dom; omega)) rfl (l37 q (by omega)).1 : R (6*q+6) (24*q+21))
  have n19 : R 2 (15*q+13) := tr n17 (hR.symm (cst (st (15*q+13) (by unfold dom; omega)) rfl (l20 q (by omega)).1 : R (15*q+13) (21*q+18)))
  have n20 : R 2 (36*q+30) := tr n18 (cst (st (24*q+21) (by unfold dom; omega)) rfl (l9 q (by omega)).2.1 : R (24*q+21) (36*q+30))
  have n21 : R 2 (9*q+9) := tr n19 (hR.symm (cst (st (9*q+9) (by unfold dom; omega)) rfl (l35 q (by omega)).2.2 : R (9*q+9) (15*q+13)))
  have n22 : R 2 (6*q+2) := tr n20 (cst (st (36*q+30) (by unfold dom; omega)) rfl (l15 q (by omega)).2.1 : R (36*q+30) (6*q+2))
  have n23 : R 2 (18*q+16) := tr n21 (hR.symm (cst (st (18*q+16) (by unfold dom; omega)) rfl (l34 q (by omega)).1 : R (18*q+16) (9*q+9)))
  have n24 : R 2 (12*q+9) := tr n22 (cst (st (6*q+2) (by unfold dom; omega)) rfl (l5 q (by omega)).2.2 : R (6*q+2) (12*q+9))
  have n25 : R 2 (6*q+3) := tr n23 (hR.symm (cst (st (6*q+3) (by unfold dom; omega)) rfl (l8 q (by omega)).1 : R (6*q+3) (18*q+16)))
  have n26 : R 2 (12*q+12) := tr n24 (cst (st (12*q+9) (by unfold dom; omega)) rfl (l9 q (by omega)).2.2 : R (12*q+9) (12*q+12))
  have n27 : R 2 (24*q+20) := tr n25 (hR.symm (cst (st (24*q+20) (by unfold dom; omega)) rfl (l16 q (by omega)).2.2 : R (24*q+20) (6*q+3)))
  have n28 : R 2 (18*q+18) := tr n26 (cst (st (12*q+12) (by unfold dom; omega)) rfl (l37 q (by omega)).2.2 : R (12*q+12) (18*q+18))
  have n29 : R 2 (9*q+7) := tr n27 (hR.symm (cst (st (9*q+7) (by unfold dom; omega)) rfl (l14 q (by omega)).2.1 : R (9*q+7) (24*q+20)))
  have n30 : R 2 (21*q+16) := tr n28 (hR.symm (cst (G3_2_0 (3*q-2) (by omega)) (by omega) (by omega) : R (21*q+16) (18*q+18)))
  have n31 : R 2 (27*q+24) := tr n29 (hR.symm (cst (st (27*q+24) (by unfold dom; omega)) rfl (l34 q (by omega)).2.2 : R (27*q+24) (9*q+7)))
  have n32 : R 2 (21*q+21) := tr n30 (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (21*q+16) (21*q+21))
  have n33 : R 2 (6*q+4) := tr n31 (hR.symm (cst (st (6*q+4) (by unfold dom; omega)) rfl (l35 q (by omega)).1 : R (6*q+4) (27*q+24)))
  have n34 : R 2 (21*q+17) := tr n32 (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (21*q+21) (21*q+17))
  have n35 : R 2 (30*q+27) := tr n33 (hR.symm (cst (st (30*q+27) (by unfold dom; omega)) rfl (l19 q (by omega)).2.2 : R (30*q+27) (6*q+4)))
  have n36 : R 2 (12*q+11) := tr n34 (cst (st (21*q+17) (by unfold dom; omega)) rfl (l25 q (by omega)).2.1 : R (21*q+17) (12*q+11))
  have n37 : R 2 (18*q+15) := tr n35 (hR.symm (cst (st (18*q+15) (by unfold dom; omega)) rfl (l37 q (by omega)).2.1 : R (18*q+15) (30*q+27)))
  have n38 : R 2 (27*q+25) := tr n36 (cst (st (12*q+11) (by unfold dom; omega)) rfl (l18 q (by omega)).2.2 : R (12*q+11) (27*q+25))
  have n39 : R 2 (6*q+1) := tr n37 (hR.symm (cst (e3_0 (3*q-2) (by omega)) (by omega) (by omega) : R (6*q+1) (18*q+15)))
  have n40 : R 2 (9*q+8) := tr n38 (cst (st (27*q+25) (by unfold dom; omega)) rfl (l30 q (by omega)).2.1 : R (27*q+25) (9*q+8))
  have n41 : R 2 (5) := tr n39 (hR.symm (cst (G3_0_0 (3*q-2) (by omega)) (by omega) (by omega) : R (5) (6*q+1)))
  have n42 : R 2 (9*q+6) := tr n40 (cst (st (9*q+8) (by unfold dom; omega)) rfl (l24 q (by omega)).2.2 : R (9*q+8) (9*q+6))
  have n43 : R 2 (9*q+10) := tr n41 (hR.symm (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (9*q+10) (5)))
  have n44 : R 2 (6*q+8) := tr n42 (cst (G0_1_0 (3*q-2) (by omega)) (by omega) (by omega) : R (9*q+6) (6*q+8))
  have n45 : R 2 (36*q+29) := tr n42 (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (9*q+6) (36*q+29))
  have n46 : R 2 (4) := tr n43 (hR.symm (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (4) (9*q+10)))
  have n47 : R 2 (30*q+33) := tr n44 (cst (e0_1 (3*q-2) (by omega)) (by omega) (by omega) : R (6*q+8) (30*q+33))
  have n48 : R 2 (15*q+12) := tr n45 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (36*q+29) (15*q+12))
  have n49 : R 2 (15*q+16) := tr n46 (hR.symm (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (15*q+16) (4)))
  have n50 : R 2 (12*q+14) := tr n47 (cst (e2_0 (3*q-2) (by omega)) (by omega) (by omega) : R (30*q+33) (12*q+14))
  have n51 : R 2 (36*q+28) := tr n48 (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (15*q+12) (36*q+28))
  have n52 : R 2 (24*q+22) := tr n49 (hR.symm (cst (st (24*q+22) (by unfold dom; omega)) rfl (l33 q (by omega)).1 : R (24*q+22) (15*q+16)))
  have n53 : R 2 (30*q+32) := tr n50 (cst (e3_1 (3*q-2) (by omega)) (by omega) (by omega) : R (12*q+14) (30*q+32))
  have n54 : R 2 (18*q+17) := tr n52 (hR.symm (cst (st (18*q+17) (by unfold dom; omega)) rfl (l13 q (by omega)).2.2 : R (18*q+17) (24*q+22)))
  have n55 : R 2 (6*q+7) := tr n53 (cst (e1_0 (3*q-2) (by omega)) (by omega) (by omega) : R (30*q+32) (6*q+7))
  have n56 : R 2 (30*q+30) := tr n54 (hR.symm (cst (st (30*q+30) (by unfold dom; omega)) rfl (l16 q (by omega)).2.1 : R (30*q+30) (18*q+17)))
  have n57 : R 2 (36*q+33) := tr n55 (cst (st (6*q+7) (by unfold dom; omega)) rfl (l43 q (by omega)).1 : R (6*q+7) (36*q+33))
  have n58 : R 2 (12*q+13) := tr n56 (hR.symm (cst (st (12*q+13) (by unfold dom; omega)) rfl (l8 q (by omega)).2.1 : R (12*q+13) (30*q+30)))
  have n59 : R 2 (30*q+29) := tr n57 (cst (st (36*q+33) (by unfold dom; omega)) rfl (l42 q (by omega)).2 : R (36*q+33) (30*q+29))
  have n60 : R 2 (30*q+31) := tr n58 (hR.symm (cst (st (30*q+31) (by unfold dom; omega)) rfl (l10 q (by omega)).1 : R (30*q+31) (12*q+13)))
  have n61 : R 2 (36*q+34) := tr n59 (cst (st (30*q+29) (by unfold dom; omega)) rfl (l46 q (by omega)).1 : R (30*q+29) (36*q+34))
  have n62 : R 2 (36*q+36) := tr n60 (hR.symm (cst (st (36*q+36) (by unfold dom; omega)) rfl (l53 q (by omega)).2 : R (36*q+36) (30*q+31)))
  have n63 : R 2 (21*q+19) := tr n61 (cst (st (36*q+34) (by unfold dom; omega)) rfl (l47 q (by omega)).2 : R (36*q+34) (21*q+19))
  have n64 : R 2 (27*q+26) := tr n62 (hR.symm (cst (st (27*q+26) (by unfold dom; omega)) rfl (l52 q (by omega)).1 : R (27*q+26) (36*q+36)))
  have n65 : R 2 (36*q+35) := tr n63 (cst (st (21*q+19) (by unfold dom; omega)) rfl (l49 q (by omega)).1 : R (21*q+19) (36*q+35))
  have A0_0 : ∀ j, j < 3*q-1 → R 2 (4 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n46 (cst (G0_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_1 : ∀ j, j < 3*q-1 → R 2 (9*q+6 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n42 (cst (G0_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_2 : ∀ j, j < 3*q-1 → R 2 (27*q+23 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n4 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < 3*q-1 → R 2 (36*q+28 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n51 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < 3*q-1 → R 2 (9*q+10 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n43 (cst (G1_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_2 : ∀ j, j < 3*q-1 → R 2 (27*q+28 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n7 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 3*q-1 → R 2 (36*q+29 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n45 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < 3*q-1 → R 2 (15*q+16 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n49 (cst (G2_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_2 : ∀ j, j < 3*q-1 → R 2 (21*q+21 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n32 (cst (G2_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_0 : ∀ j, j < 3*q-1 → R 2 (5 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n41 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_1 : ∀ j, j < 3*q-1 → R 2 (15*q+12 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n48 (cst (G3_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_2 : ∀ j, j < 3*q-1 → R 2 (21*q+16 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n30 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
  exact cov1 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n11 n22 n25 n58 n13 n18 n24 n60 n0 n54 n29 n20 n15 n56 n27 n36 n14 n35 n19 n8 n3 n2 n40 n34 n1 n38 n17 n5 n52 n23 n31 n33 n21 n10 n16 n37 n26 n12 n57 n55 n59 n61 n65 n63 n64 n62

end C3.P3
end

section
open Equiv
namespace C3.P3
open C7

set_option maxHeartbeats 4000000 in
/-- Every dart of a ring vertex of parity 2 lies on a ladder or in the core. -/
lemma cov2 (q : ℕ) (hq : 5 ≤ q) (P : ℕ → Prop)
    (h0_0 : ∀ j, j < 3*q-1 → P (4 + 2*j))
    (h0_1 : ∀ j, j < 3*q-1 → P (9*q+6 - 1*j))
    (h0_2 : ∀ j, j < 3*q-1 → P (27*q+23 - 1*j))
    (h1_0 : ∀ j, j < 3*q-1 → P (36*q+28 - 2*j))
    (h1_1 : ∀ j, j < 3*q-1 → P (9*q+10 + 1*j))
    (h1_2 : ∀ j, j < 3*q-1 → P (27*q+28 + 1*j))
    (h2_0 : ∀ j, j < 3*q-1 → P (36*q+29 - 2*j))
    (h2_1 : ∀ j, j < 3*q-1 → P (15*q+16 + 1*j))
    (h2_2 : ∀ j, j < 3*q-1 → P (21*q+21 + 1*j))
    (h3_0 : ∀ j, j < 3*q-1 → P (5 + 2*j))
    (h3_1 : ∀ j, j < 3*q-1 → P (15*q+12 - 1*j))
    (h3_2 : ∀ j, j < 3*q-1 → P (21*q+16 - 1*j))
    (k4_2 : P (30*q+28)) (k6_2 : P (12*q+13)) (k8_2 : P (18*q+17)) (k10_1 : P (18*q+15)) (k10_2 : P (24*q+20)) (k12_1 : P (9*q+7)) (k13_1 : P (12*q+11)) (k14_2 : P (15*q+13)) (k18_1 : P (9*q+8)) (k19_1 : P (30*q+29)) (k20_1 : P (6*q+5)) (k21_1 : P (15*q+15)) (k21_2 : P (12*q+10)) (k22_2 : P (6*q+7)) (k26_2 : P (24*q+22)) (k27_1 : P (30*q+27)) (k27_2 : P (21*q+19)) (k29_2 : P (27*q+25)) (k30_2 : P (18*q+16)) (k31_1 : P (9*q+9)) (k31_2 : P (36*q+31)) (k33_1 : P (27*q+27)) (k33_2 : P (21*q+17)) (k34_1 : P (27*q+26)) (k35_1 : P (21*q+20)) (k36_1 : P (6*q+3)) (k36_2 : P (2)) (k38_1 : P (12*q+12)) (k38_2 : P (24*q+23)) (k39_0 : P (24*q+21)) (k39_1 : P (3)) (k39_2 : P (12*q+9)) (k40_0 : P (6*q+6)) (k40_1 : P (30*q+30)) (k40_2 : P (36*q+30)) (k41_0 : P (21*q+18)) (k41_1 : P (27*q+24)) (k41_2 : P (24*q+24)) (k43_1 : P (36*q+33)) (k44_0 : P (6*q+4)) (k45_1 : P (36*q+34)) (k47_0 : P (15*q+14)) (k49_1 : P (36*q+35)) (k50_0 : P (30*q+31)) (k51_1 : P (36*q+36)) (k53_0 : P (6*q+2))
    (x : ℕ) (hx : dom (36*q+33) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 5) ∨ (5 ≤ x ∧ x < 6*q+1) ∨ (6*q+1 ≤ x ∧ x < 6*q+8) ∨ (6*q+8 ≤ x ∧ x < 9*q+7) ∨ (9*q+7 ≤ x ∧ x < 9*q+10) ∨ (9*q+10 ≤ x ∧ x < 12*q+9) ∨ (12*q+9 ≤ x ∧ x < 12*q+14) ∨ (12*q+14 ≤ x ∧ x < 15*q+13) ∨ (15*q+13 ≤ x ∧ x < 15*q+16) ∨ (15*q+16 ≤ x ∧ x < 18*q+15) ∨ (18*q+15 ≤ x ∧ x < 18*q+18) ∨ (18*q+18 ≤ x ∧ x < 21*q+17) ∨ (21*q+17 ≤ x ∧ x < 21*q+21) ∨ (21*q+21 ≤ x ∧ x < 24*q+20) ∨ (24*q+20 ≤ x ∧ x < 24*q+25) ∨ (24*q+25 ≤ x ∧ x < 27*q+24) ∨ (27*q+24 ≤ x ∧ x < 27*q+28) ∨ (27*q+28 ≤ x ∧ x < 30*q+27) ∨ (30*q+27 ≤ x ∧ x < 30*q+33) ∨ (30*q+33 ≤ x ∧ x < 36*q+29) ∨ (36*q+29 ≤ x ∧ x < 36*q+32) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 ∨ x = 4 by omega) with e | e | e
      · exact cst k36_2 (by omega)
      · exact cst k39_1 (by omega)
      · exact cst (h0_0 (0) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h0_0 ((x-(4))/2) (by omega)) (by omega)
      · exact cst (h3_0 ((x-(5))/2) (by omega)) (by omega)
      · exact cst (h0_0 ((x-(4))/2) (by omega)) (by omega)
      · exact cst (h3_0 ((x-(5))/2) (by omega)) (by omega)
    · rcases (show x = 6*q+1 ∨ x = 6*q+2 ∨ x = 6*q+3 ∨ x = 6*q+4 ∨ x = 6*q+5 ∨ x = 6*q+6 ∨ x = 6*q+7 by omega) with e | e | e | e | e | e | e
      · exact cst (h3_0 (3*q-2) (by omega)) (by omega)
      · exact cst k53_0 (by omega)
      · exact cst k36_1 (by omega)
      · exact cst k44_0 (by omega)
      · exact cst k20_1 (by omega)
      · exact cst k40_0 (by omega)
      · exact cst k22_2 (by omega)
    · exact cst (h0_1 (((9*q+6)-x)) (by omega)) (by omega)
    · rcases (show x = 9*q+7 ∨ x = 9*q+8 ∨ x = 9*q+9 by omega) with e | e | e
      · exact cst k12_1 (by omega)
      · exact cst k18_1 (by omega)
      · exact cst k31_1 (by omega)
    · exact cst (h1_1 ((x-(9*q+10))) (by omega)) (by omega)
    · rcases (show x = 12*q+9 ∨ x = 12*q+10 ∨ x = 12*q+11 ∨ x = 12*q+12 ∨ x = 12*q+13 by omega) with e | e | e | e | e
      · exact cst k39_2 (by omega)
      · exact cst k21_2 (by omega)
      · exact cst k13_1 (by omega)
      · exact cst k38_1 (by omega)
      · exact cst k6_2 (by omega)
    · exact cst (h3_1 (((15*q+12)-x)) (by omega)) (by omega)
    · rcases (show x = 15*q+13 ∨ x = 15*q+14 ∨ x = 15*q+15 by omega) with e | e | e
      · exact cst k14_2 (by omega)
      · exact cst k47_0 (by omega)
      · exact cst k21_1 (by omega)
    · exact cst (h2_1 ((x-(15*q+16))) (by omega)) (by omega)
    · rcases (show x = 18*q+15 ∨ x = 18*q+16 ∨ x = 18*q+17 by omega) with e | e | e
      · exact cst k10_1 (by omega)
      · exact cst k30_2 (by omega)
      · exact cst k8_2 (by omega)
    · exact cst (h3_2 (((21*q+16)-x)) (by omega)) (by omega)
    · rcases (show x = 21*q+17 ∨ x = 21*q+18 ∨ x = 21*q+19 ∨ x = 21*q+20 by omega) with e | e | e | e
      · exact cst k33_2 (by omega)
      · exact cst k41_0 (by omega)
      · exact cst k27_2 (by omega)
      · exact cst k35_1 (by omega)
    · exact cst (h2_2 ((x-(21*q+21))) (by omega)) (by omega)
    · rcases (show x = 24*q+20 ∨ x = 24*q+21 ∨ x = 24*q+22 ∨ x = 24*q+23 ∨ x = 24*q+24 by omega) with e | e | e | e | e
      · exact cst k10_2 (by omega)
      · exact cst k39_0 (by omega)
      · exact cst k26_2 (by omega)
      · exact cst k38_2 (by omega)
      · exact cst k41_2 (by omega)
    · exact cst (h0_2 (((27*q+23)-x)) (by omega)) (by omega)
    · rcases (show x = 27*q+24 ∨ x = 27*q+25 ∨ x = 27*q+26 ∨ x = 27*q+27 by omega) with e | e | e | e
      · exact cst k41_1 (by omega)
      · exact cst k29_2 (by omega)
      · exact cst k34_1 (by omega)
      · exact cst k33_1 (by omega)
    · exact cst (h1_2 ((x-(27*q+28))) (by omega)) (by omega)
    · rcases (show x = 30*q+27 ∨ x = 30*q+28 ∨ x = 30*q+29 ∨ x = 30*q+30 ∨ x = 30*q+31 ∨ x = 30*q+32 by omega) with e | e | e | e | e | e
      · exact cst k27_1 (by omega)
      · exact cst k4_2 (by omega)
      · exact cst k19_1 (by omega)
      · exact cst k40_1 (by omega)
      · exact cst k50_0 (by omega)
      · exact cst (h1_0 (3*q-2) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_0 (((36*q+28)-x)/2) (by omega)) (by omega)
      · exact cst (h2_0 (((36*q+29)-x)/2) (by omega)) (by omega)
      · exact cst (h1_0 (((36*q+28)-x)/2) (by omega)) (by omega)
      · exact cst (h2_0 (((36*q+29)-x)/2) (by omega)) (by omega)
    · rcases (show x = 36*q+29 ∨ x = 36*q+30 ∨ x = 36*q+31 by omega) with e | e | e
      · exact cst (h2_0 (0) (by omega)) (by omega)
      · exact cst k40_2 (by omega)
      · exact cst k31_2 (by omega)
  · rcases (show x = 36*q+33 ∨ x = 36*q+34 ∨ x = 36*q+35 ∨ x = 36*q+36 by omega) with e | e | e | e
    · exact cst k43_1 (by omega)
    · exact cst k45_1 (by omega)
    · exact cst k49_1 (by omega)
    · exact cst k51_1 (by omega)

set_option maxHeartbeats 4000000 in
lemma facts2 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (hx : dom (36*q+33) x) : FF (36*q+33) (ph q) (D q) 2 x :=
  cov2 q hq (fun x => FF (36*q+33) (ph q) (D q) 2 x)
    (fun j hj => (f0 q (by omega) 2 (by omega) (j) hj).1)
    (fun j hj => (f0 q (by omega) 2 (by omega) (j) hj).2.1)
    (fun j hj => (f0 q (by omega) 2 (by omega) (j) hj).2.2)
    (fun j hj => (f1 q (by omega) 2 (by omega) (j) hj).1)
    (fun j hj => (f1 q (by omega) 2 (by omega) (j) hj).2.1)
    (fun j hj => (f1 q (by omega) 2 (by omega) (j) hj).2.2)
    (fun j hj => (f2 q (by omega) 2 (by omega) (j) hj).1)
    (fun j hj => (f2 q (by omega) 2 (by omega) (j) hj).2.1)
    (fun j hj => (f2 q (by omega) 2 (by omega) (j) hj).2.2)
    (fun j hj => (f3 q (by omega) 2 (by omega) (j) hj).1)
    (fun j hj => (f3 q (by omega) 2 (by omega) (j) hj).2.1)
    (fun j hj => (f3 q (by omega) 2 (by omega) (j) hj).2.2)
    (f4 q (by omega)).2.2
    (f6 q (by omega)).2.2
    (f8 q (by omega)).2.2
    (f10 q (by omega)).2.1
    (f10 q (by omega)).2.2
    (f12 q (by omega)).2.1
    (f13 q (by omega)).2.1
    (f14 q (by omega)).2.2
    (f18 q (by omega)).2.1
    (f19 q (by omega)).2.1
    (f20 q (by omega)).2.1
    (f21 q (by omega)).2.1
    (f21 q (by omega)).2.2
    (f22 q (by omega)).2.2
    (f26 q (by omega)).2.2
    (f27 q (by omega)).2.1
    (f27 q (by omega)).2.2
    (f29 q (by omega)).2.2
    (f30 q (by omega)).2.2
    (f31 q (by omega)).2.1
    (f31 q (by omega)).2.2
    (f33 q (by omega)).2.1
    (f33 q (by omega)).2.2
    (f34 q (by omega)).2.1
    (f35 q (by omega)).2.1
    (f36 q (by omega)).2.1
    (f36 q (by omega)).2.2
    (f38 q (by omega)).2.1
    (f38 q (by omega)).2.2
    (f39 q (by omega)).1
    (f39 q (by omega)).2.1
    (f39 q (by omega)).2.2
    (f40 q (by omega)).1
    (f40 q (by omega)).2.1
    (f40 q (by omega)).2.2
    (f41 q (by omega)).1
    (f41 q (by omega)).2.1
    (f41 q (by omega)).2.2
    (f43 q (by omega)).2
    (f44 q (by omega)).1
    (f45 q (by omega)).2
    (f47 q (by omega)).1
    (f49 q (by omega)).2
    (f50 q (by omega)).1
    (f51 q (by omega)).2
    (f53 q (by omega)).1
    x hx

end C3.P3
end

section
open Equiv
namespace C3.P3
open C7

set_option maxHeartbeats 4000000 in
theorem conn2 (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (36*q+33) x → R x (ph q 2 x)) :
    ∀ y, dom (36*q+33) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 3*q-1 → R (4 + 2*j) (9*q+10 + 1*j) := by
    intro j hj
    exact cst (st (4 + 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) 2 (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 3*q-1 → R (9*q+6 - 1*j) (36*q+29 - 2*j) := by
    intro j hj
    exact cst (st (9*q+6 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 2 (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 3*q-1 → R (27*q+23 - 1*j) (27*q+27 + 1*j) := by
    intro j hj
    exact cst (st (27*q+23 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 2 (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 3*q-1 → R (36*q+28 - 2*j) (9*q+5 - 1*j) := by
    intro j hj
    exact cst (st (36*q+28 - 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) 2 (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 3*q-1 → R (9*q+10 + 1*j) (5 + 2*j) := by
    intro j hj
    exact cst (st (9*q+10 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 2 (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 3*q-1 → R (27*q+28 + 1*j) (27*q+23 - 1*j) := by
    intro j hj
    exact cst (st (27*q+28 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 2 (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 3*q-1 → R (36*q+29 - 2*j) (15*q+12 - 1*j) := by
    intro j hj
    exact cst (st (36*q+29 - 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) 2 (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 3*q-1 → R (15*q+16 + 1*j) (4 + 2*j) := by
    intro j hj
    exact cst (st (15*q+16 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 2 (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 3*q-1 → R (21*q+21 + 1*j) (21*q+17 - 1*j) := by
    intro j hj
    exact cst (st (21*q+21 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 2 (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 3*q-1 → R (5 + 2*j) (15*q+17 + 1*j) := by
    intro j hj
    exact cst (st (5 + 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) 2 (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 3*q-1 → R (15*q+12 - 1*j) (36*q+28 - 2*j) := by
    intro j hj
    exact cst (st (15*q+12 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 2 (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 3*q-1 → R (21*q+16 - 1*j) (21*q+21 + 1*j) := by
    intro j hj
    exact cst (st (21*q+16 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 2 (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 0 < 3*q-2 → R (4 + 2*(j+0)) (4 + 2*(j+1)) := by
    intro j hj
    have w0 : R (4 + 2*(j+0)) (9*q+10 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+10 + 1*(j+0)) (5 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (5 + 2*(j+0)) (15*q+17 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+17 + 1*(j+0)) (4 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G0_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (4 + 2*(0)) (4 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 0 < 3*q-2 → R (9*q+6 - 1*(j+0)) (9*q+6 - 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+6 - 1*(j+0)) (36*q+29 - 2*(j+0)) := cst (e0_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+29 - 2*(j+0)) (15*q+12 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+12 - 1*(j+0)) (36*q+28 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+28 - 2*(j+0)) (9*q+5 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G0_1_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (9*q+6 - 1*(0)) (9*q+6 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 3*q-1 → R (27*q+23 - 1*(j+1)) (27*q+23 - 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+23 - 1*(j+1)) (27*q+27 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+27 + 1*(j+1)) (27*q+23 - 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (27*q+23 - 1*(0)) (27*q+23 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < 3*q-2 → R (36*q+28 - 2*(j+0)) (36*q+28 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+28 - 2*(j+0)) (9*q+5 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+5 - 1*(j+0)) (36*q+29 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+29 - 2*(j+1)) (15*q+12 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+12 - 1*(j+1)) (36*q+28 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (36*q+28 - 2*(0)) (36*q+28 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 0 < 3*q-2 → R (9*q+10 + 1*(j+0)) (9*q+10 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+10 + 1*(j+0)) (5 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (5 + 2*(j+0)) (15*q+17 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+17 + 1*(j+0)) (4 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (4 + 2*(j+1)) (9*q+10 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G1_1_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (9*q+10 + 1*(0)) (9*q+10 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 3*q-1 → R (27*q+28 + 1*(j+1)) (27*q+28 + 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+28 + 1*(j+1)) (27*q+23 - 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+23 - 1*(j+1)) (27*q+27 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (27*q+28 + 1*(0)) (27*q+28 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 3*q-2 → R (36*q+29 - 2*(j+0)) (36*q+29 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+29 - 2*(j+0)) (15*q+12 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+12 - 1*(j+0)) (36*q+28 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+28 - 2*(j+0)) (9*q+5 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+5 - 1*(j+0)) (36*q+29 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (36*q+29 - 2*(0)) (36*q+29 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 0 < 3*q-2 → R (15*q+16 + 1*(j+0)) (15*q+16 + 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+16 + 1*(j+0)) (4 + 2*(j+0)) := cst (e2_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (4 + 2*(j+0)) (9*q+10 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+10 + 1*(j+0)) (5 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (5 + 2*(j+0)) (15*q+17 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G2_1_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (15*q+16 + 1*(0)) (15*q+16 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 1 < 3*q-1 → R (21*q+21 + 1*(j+1)) (21*q+21 + 1*(j+0)) := by
    intro j hj
    have w0 : R (21*q+21 + 1*(j+1)) (21*q+17 - 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+17 - 1*(j+1)) (21*q+21 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G2_2_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (21*q+21 + 1*(0)) (21*q+21 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 3*q-2 → R (5 + 2*(j+0)) (5 + 2*(j+1)) := by
    intro j hj
    have w0 : R (5 + 2*(j+0)) (15*q+17 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+17 + 1*(j+0)) (4 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (4 + 2*(j+1)) (9*q+10 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+10 + 1*(j+1)) (5 + 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (5 + 2*(0)) (5 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 0 < 3*q-2 → R (15*q+12 - 1*(j+0)) (15*q+12 - 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+12 - 1*(j+0)) (36*q+28 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+28 - 2*(j+0)) (9*q+5 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+5 - 1*(j+0)) (36*q+29 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+29 - 2*(j+1)) (15*q+12 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G3_1_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (15*q+12 - 1*(0)) (15*q+12 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 1 < 3*q-1 → R (21*q+16 - 1*(j+1)) (21*q+16 - 1*(j+0)) := by
    intro j hj
    have w0 : R (21*q+16 - 1*(j+1)) (21*q+21 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+21 + 1*(j+1)) (21*q+17 - 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G3_2_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (21*q+16 - 1*(0)) (21*q+16 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (30*q+30) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l36 q (by omega)).2.2 : R (2) (30*q+30))
  have n2 : R 2 (12*q+12) := tr n0 (hR.symm (cst (st (12*q+12) (by unfold dom; omega)) rfl (l38 q (by omega)).2.1 : R (12*q+12) (2)))
  have n3 : R 2 (30*q+27) := tr n1 (cst (st (30*q+30) (by unfold dom; omega)) rfl (l40 q (by omega)).2.1 : R (30*q+30) (30*q+27))
  have n4 : R 2 (3) := tr n2 (hR.symm (cst (st (3) (by unfold dom; omega)) rfl (l39 q (by omega)).2.1 : R (3) (12*q+12)))
  have n5 : R 2 (15*q+13) := tr n3 (cst (st (30*q+27) (by unfold dom; omega)) rfl (l27 q (by omega)).2.1 : R (30*q+27) (15*q+13))
  have n6 : R 2 (6*q+6) := tr n4 (hR.symm (cst (st (6*q+6) (by unfold dom; omega)) rfl (l40 q (by omega)).1 : R (6*q+6) (3)))
  have n7 : R 2 (27*q+26) := tr n5 (cst (st (15*q+13) (by unfold dom; omega)) rfl (l14 q (by omega)).2.2 : R (15*q+13) (27*q+26))
  have n8 : R 2 (21*q+19) := tr n6 (hR.symm (cst (st (21*q+19) (by unfold dom; omega)) rfl (l27 q (by omega)).2.2 : R (21*q+19) (6*q+6)))
  have n9 : R 2 (18*q+17) := tr n7 (cst (st (27*q+26) (by unfold dom; omega)) rfl (l34 q (by omega)).2.1 : R (27*q+26) (18*q+17))
  have n10 : R 2 (9*q+8) := tr n8 (hR.symm (cst (st (9*q+8) (by unfold dom; omega)) rfl (l18 q (by omega)).2.1 : R (9*q+8) (21*q+19)))
  have n11 : R 2 (24*q+20) := tr n9 (cst (st (18*q+17) (by unfold dom; omega)) rfl (l8 q (by omega)).2.2 : R (18*q+17) (24*q+20))
  have n12 : R 2 (18*q+16) := tr n10 (hR.symm (cst (st (18*q+16) (by unfold dom; omega)) rfl (l30 q (by omega)).2.2 : R (18*q+16) (9*q+8)))
  have n13 : R 2 (18*q+18) := tr n11 (cst (st (24*q+20) (by unfold dom; omega)) rfl (l10 q (by omega)).2.2 : R (24*q+20) (18*q+18))
  have n14 : R 2 (12*q+13) := tr n12 (hR.symm (cst (st (12*q+13) (by unfold dom; omega)) rfl (l6 q (by omega)).2.2 : R (12*q+13) (18*q+16)))
  have n15 : R 2 (21*q+16) := tr n13 (hR.symm (cst (G3_2_0 (3*q-2) (by omega)) (by omega) (by omega) : R (21*q+16) (18*q+18)))
  have n16 : R 2 (36*q+34) := tr n14 (hR.symm (cst (st (36*q+34) (by unfold dom; omega)) rfl (l45 q (by omega)).2 : R (36*q+34) (12*q+13)))
  have n17 : R 2 (21*q+21) := tr n15 (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (21*q+16) (21*q+21))
  have n18 : R 2 (15*q+14) := tr n16 (hR.symm (cst (st (15*q+14) (by unfold dom; omega)) rfl (l47 q (by omega)).1 : R (15*q+14) (36*q+34)))
  have n19 : R 2 (21*q+17) := tr n17 (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (21*q+21) (21*q+17))
  have n20 : R 2 (36*q+35) := tr n18 (hR.symm (cst (st (36*q+35) (by unfold dom; omega)) rfl (l49 q (by omega)).2 : R (36*q+35) (15*q+14)))
  have n21 : R 2 (9*q+6) := tr n19 (cst (st (21*q+17) (by unfold dom; omega)) rfl (l33 q (by omega)).2.2 : R (21*q+17) (9*q+6))
  have n22 : R 2 (30*q+31) := tr n20 (hR.symm (cst (st (30*q+31) (by unfold dom; omega)) rfl (l50 q (by omega)).1 : R (30*q+31) (36*q+35)))
  have n23 : R 2 (6*q+8) := tr n21 (cst (G0_1_0 (3*q-2) (by omega)) (by omega) (by omega) : R (9*q+6) (6*q+8))
  have n24 : R 2 (36*q+29) := tr n21 (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (9*q+6) (36*q+29))
  have n25 : R 2 (30*q+28) := tr n22 (hR.symm (cst (st (30*q+28) (by unfold dom; omega)) rfl (l4 q (by omega)).2.2 : R (30*q+28) (30*q+31)))
  have n26 : R 2 (30*q+33) := tr n23 (cst (e0_1 (3*q-2) (by omega)) (by omega) (by omega) : R (6*q+8) (30*q+33))
  have n27 : R 2 (15*q+12) := tr n24 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (36*q+29) (15*q+12))
  have n28 : R 2 (12*q+11) := tr n25 (hR.symm (cst (st (12*q+11) (by unfold dom; omega)) rfl (l13 q (by omega)).2.1 : R (12*q+11) (30*q+28)))
  have n29 : R 2 (12*q+14) := tr n26 (cst (e2_0 (3*q-2) (by omega)) (by omega) (by omega) : R (30*q+33) (12*q+14))
  have n30 : R 2 (36*q+28) := tr n27 (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (15*q+12) (36*q+28))
  have n31 : R 2 (27*q+27) := tr n28 (hR.symm (cst (st (27*q+27) (by unfold dom; omega)) rfl (l33 q (by omega)).2.1 : R (27*q+27) (12*q+11)))
  have n32 : R 2 (30*q+32) := tr n29 (cst (e3_1 (3*q-2) (by omega)) (by omega) (by omega) : R (12*q+14) (30*q+32))
  have n33 : R 2 (27*q+23) := tr n31 (hR.symm (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (27*q+23) (27*q+27)))
  have n34 : R 2 (6*q+7) := tr n32 (cst (e1_0 (3*q-2) (by omega)) (by omega) (by omega) : R (30*q+32) (6*q+7))
  have n35 : R 2 (24*q+25) := tr n33 (cst (G0_2_0 (3*q-2) (by omega)) (by omega) (by omega) : R (27*q+23) (24*q+25))
  have n36 : R 2 (27*q+28) := tr n33 (hR.symm (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (27*q+28) (27*q+23)))
  have n37 : R 2 (15*q+16) := tr n34 (cst (st (6*q+7) (by unfold dom; omega)) rfl (l22 q (by omega)).2.2 : R (6*q+7) (15*q+16))
  have n38 : R 2 (30*q+26) := tr n35 (hR.symm (cst (e1_2 (3*q-2) (by omega)) (by omega) (by omega) : R (30*q+26) (24*q+25)))
  have n39 : R 2 (18*q+14) := tr n37 (cst (G2_1_0 (3*q-2) (by omega)) (by omega) (by omega) : R (15*q+16) (18*q+14))
  have n40 : R 2 (4) := tr n37 (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (15*q+16) (4))
  have n41 : R 2 (36*q+33) := tr n38 (hR.symm (cst (st (36*q+33) (by unfold dom; omega)) rfl (l43 q (by omega)).2 : R (36*q+33) (30*q+26)))
  have n42 : R 2 (6*q) := tr n39 (cst (e2_1 (3*q-2) (by omega)) (by omega) (by omega) : R (18*q+14) (6*q))
  have n43 : R 2 (9*q+10) := tr n40 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (4) (9*q+10))
  have n44 : R 2 (6*q+4) := tr n41 (hR.symm (cst (st (6*q+4) (by unfold dom; omega)) rfl (l44 q (by omega)).1 : R (6*q+4) (36*q+33)))
  have n45 : R 2 (12*q+8) := tr n42 (cst (e0_0 (3*q-2) (by omega)) (by omega) (by omega) : R (6*q) (12*q+8))
  have n46 : R 2 (5) := tr n43 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (9*q+10) (5))
  have n47 : R 2 (24*q+22) := tr n44 (hR.symm (cst (st (24*q+22) (by unfold dom; omega)) rfl (l26 q (by omega)).2.2 : R (24*q+22) (6*q+4)))
  have n48 : R 2 (6*q+1) := tr n45 (cst (e1_1 (3*q-2) (by omega)) (by omega) (by omega) : R (12*q+8) (6*q+1))
  have n49 : R 2 (9*q+7) := tr n47 (hR.symm (cst (st (9*q+7) (by unfold dom; omega)) rfl (l12 q (by omega)).2.1 : R (9*q+7) (24*q+22)))
  have n50 : R 2 (18*q+15) := tr n48 (cst (e3_0 (3*q-2) (by omega)) (by omega) (by omega) : R (6*q+1) (18*q+15))
  have n51 : R 2 (9*q+9) := tr n49 (hR.symm (cst (st (9*q+9) (by unfold dom; omega)) rfl (l31 q (by omega)).2.1 : R (9*q+9) (9*q+7)))
  have n52 : R 2 (6*q+2) := tr n50 (cst (st (18*q+15) (by unfold dom; omega)) rfl (l10 q (by omega)).2.1 : R (18*q+15) (6*q+2))
  have n53 : R 2 (24*q+24) := tr n51 (hR.symm (cst (st (24*q+24) (by unfold dom; omega)) rfl (l41 q (by omega)).2.2 : R (24*q+24) (9*q+9)))
  have n54 : R 2 (36*q+36) := tr n52 (cst (st (6*q+2) (by unfold dom; omega)) rfl (l53 q (by omega)).1 : R (6*q+2) (36*q+36))
  have n55 : R 2 (24*q+21) := tr n53 (hR.symm (cst (st (24*q+21) (by unfold dom; omega)) rfl (l39 q (by omega)).1 : R (24*q+21) (24*q+24)))
  have n56 : R 2 (36*q+31) := tr n54 (cst (st (36*q+36) (by unfold dom; omega)) rfl (l51 q (by omega)).2 : R (36*q+36) (36*q+31))
  have n57 : R 2 (24*q+23) := tr n55 (hR.symm (cst (st (24*q+23) (by unfold dom; omega)) rfl (l38 q (by omega)).2.2 : R (24*q+23) (24*q+21)))
  have n58 : R 2 (27*q+24) := tr n56 (cst (st (36*q+31) (by unfold dom; omega)) rfl (l31 q (by omega)).2.2 : R (36*q+31) (27*q+24))
  have n59 : R 2 (30*q+29) := tr n57 (hR.symm (cst (st (30*q+29) (by unfold dom; omega)) rfl (l19 q (by omega)).2.1 : R (30*q+29) (24*q+23)))
  have n60 : R 2 (15*q+15) := tr n58 (cst (st (27*q+24) (by unfold dom; omega)) rfl (l41 q (by omega)).2.1 : R (27*q+24) (15*q+15))
  have n61 : R 2 (21*q+20) := tr n59 (hR.symm (cst (st (21*q+20) (by unfold dom; omega)) rfl (l35 q (by omega)).2.1 : R (21*q+20) (30*q+29)))
  have n62 : R 2 (27*q+25) := tr n60 (cst (st (15*q+15) (by unfold dom; omega)) rfl (l21 q (by omega)).2.1 : R (15*q+15) (27*q+25))
  have n63 : R 2 (6*q+5) := tr n61 (hR.symm (cst (st (6*q+5) (by unfold dom; omega)) rfl (l20 q (by omega)).2.1 : R (6*q+5) (21*q+20)))
  have n64 : R 2 (12*q+10) := tr n62 (cst (st (27*q+25) (by unfold dom; omega)) rfl (l29 q (by omega)).2.2 : R (27*q+25) (12*q+10))
  have n65 : R 2 (6*q+3) := tr n63 (hR.symm (cst (st (6*q+3) (by unfold dom; omega)) rfl (l36 q (by omega)).2.1 : R (6*q+3) (6*q+5)))
  have n66 : R 2 (21*q+18) := tr n64 (cst (st (12*q+10) (by unfold dom; omega)) rfl (l21 q (by omega)).2.2 : R (12*q+10) (21*q+18))
  have n67 : R 2 (36*q+30) := tr n65 (hR.symm (cst (st (36*q+30) (by unfold dom; omega)) rfl (l40 q (by omega)).2.2 : R (36*q+30) (6*q+3)))
  have n68 : R 2 (12*q+9) := tr n66 (cst (st (21*q+18) (by unfold dom; omega)) rfl (l41 q (by omega)).1 : R (21*q+18) (12*q+9))
  have A0_0 : ∀ j, j < 3*q-1 → R 2 (4 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n40 (cst (G0_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_1 : ∀ j, j < 3*q-1 → R 2 (9*q+6 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n21 (cst (G0_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_2 : ∀ j, j < 3*q-1 → R 2 (27*q+23 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n33 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < 3*q-1 → R 2 (36*q+28 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n30 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < 3*q-1 → R 2 (9*q+10 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n43 (cst (G1_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_2 : ∀ j, j < 3*q-1 → R 2 (27*q+28 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n36 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 3*q-1 → R 2 (36*q+29 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n24 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < 3*q-1 → R 2 (15*q+16 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n37 (cst (G2_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_2 : ∀ j, j < 3*q-1 → R 2 (21*q+21 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n17 (cst (G2_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_0 : ∀ j, j < 3*q-1 → R 2 (5 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n46 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_1 : ∀ j, j < 3*q-1 → R 2 (15*q+12 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n27 (cst (G3_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_2 : ∀ j, j < 3*q-1 → R 2 (21*q+16 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n15 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
  exact cov2 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n25 n14 n9 n50 n11 n49 n28 n5 n10 n59 n63 n60 n64 n34 n47 n3 n8 n62 n12 n51 n56 n31 n19 n7 n61 n65 n0 n2 n57 n55 n4 n68 n6 n1 n67 n66 n58 n53 n41 n44 n16 n18 n20 n22 n54 n52

end C3.P3
end

section
open Equiv
namespace C3.P3
open C7

set_option maxHeartbeats 4000000 in
lemma apx (q : ℕ) (hq : 5 ≤ q) : ∀ j < 4, ∀ p < 3, 2 ≤ D q j p ∧ D q j p + 2 ≤ 36*q+33 ∧ D q j p % 3 = D q j 0 % 3 ∧ D q j p % 3 ≠ 0 ∧
    ph q ((p + D q j p) % 3) (36*q+33 + j) = 36*q+33 - D q j p := by
  intro j hj p hp
  interval_cases j <;> interval_cases p
  · have e : D q 0 0 = 6*q+4 := by unfold D; simp
    rw [e, show (0 + (6*q+4)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l42 q (by omega)).2.trans (by omega)
  · have e : D q 0 1 = 6*q+7 := by unfold D; simp
    have e0 : D q 0 0 = 6*q+4 := by unfold D; simp
    rw [e0, e, show (1 + (6*q+7)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l43 q (by omega)).2.trans (by omega)
  · have e : D q 0 2 = 6*q+4 := by unfold D; simp
    have e0 : D q 0 0 = 6*q+4 := by unfold D; simp
    rw [e0, e, show (2 + (6*q+4)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l44 q (by omega)).2.trans (by omega)
  · have e : D q 1 0 = 24*q+20 := by unfold D; simp
    rw [e, show (0 + (24*q+20)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l45 q (by omega)).2.trans (by omega)
  · have e : D q 1 1 = 30*q+29 := by unfold D; simp
    have e0 : D q 1 0 = 24*q+20 := by unfold D; simp
    rw [e0, e, show (1 + (30*q+29)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l46 q (by omega)).2.trans (by omega)
  · have e : D q 1 2 = 15*q+14 := by unfold D; simp
    have e0 : D q 1 0 = 24*q+20 := by unfold D; simp
    rw [e0, e, show (2 + (15*q+14)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l47 q (by omega)).2.trans (by omega)
  · have e : D q 2 0 = 9*q+7 := by unfold D; simp
    rw [e, show (0 + (9*q+7)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l48 q (by omega)).2.trans (by omega)
  · have e : D q 2 1 = 21*q+19 := by unfold D; simp
    have e0 : D q 2 0 = 9*q+7 := by unfold D; simp
    rw [e0, e, show (1 + (21*q+19)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l49 q (by omega)).2.trans (by omega)
  · have e : D q 2 2 = 30*q+31 := by unfold D; simp
    have e0 : D q 2 0 = 9*q+7 := by unfold D; simp
    rw [e0, e, show (2 + (30*q+31)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l50 q (by omega)).2.trans (by omega)
  · have e : D q 3 0 = 2 := by unfold D; simp
    rw [e, show (0 + (2)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l51 q (by omega)).2.trans (by omega)
  · have e : D q 3 1 = 27*q+26 := by unfold D; simp
    have e0 : D q 3 0 = 2 := by unfold D; simp
    rw [e0, e, show (1 + (27*q+26)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l52 q (by omega)).2.trans (by omega)
  · have e : D q 3 2 = 6*q+2 := by unfold D; simp
    have e0 : D q 3 0 = 2 := by unfold D; simp
    rw [e0, e, show (2 + (6*q+2)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l53 q (by omega)).2.trans (by omega)

set_option maxHeartbeats 4000000 in
lemma sums (q : ℕ) (hq : 5 ≤ q) : ∀ j < 4, Nat.gcd (D q j 0 + D q j 1 + D q j 2) (36*q+33) = 3 := by
  intro j hj
  interval_cases j
  · have e : D q 0 0 + D q 0 1 + D q 0 2 = 18*q+15 := by unfold D; simp; omega
    rw [e]; exact gcd_three 2 1 3 (by omega) (by omega) (by omega) (by omega) (fun g h1 h2 h3 h4 => by interval_cases g <;> omega)
  · have e : D q 1 0 + D q 1 1 + D q 1 2 = 69*q+63 := by unfold D; simp; omega
    rw [e]; exact gcd_three 12 23 3 (by omega) (by omega) (by omega) (by omega) (fun g h1 h2 h3 h4 => by interval_cases g <;> omega)
  · have e : D q 2 0 + D q 2 1 + D q 2 2 = 60*q+57 := by unfold D; simp; omega
    rw [e]; exact gcd_three 3 5 6 (by omega) (by omega) (by omega) (by omega) (fun g h1 h2 h3 h4 => by interval_cases g <;> omega)
  · have e : D q 3 0 + D q 3 1 + D q 3 2 = 33*q+30 := by unfold D; simp; omega
    rw [e]; exact gcd_three 12 11 3 (by omega) (by omega) (by omega) (by omega) (fun g h1 h2 h3 h4 => by interval_cases g <;> omega)

set_option maxHeartbeats 4000000 in
theorem bas (q : ℕ) (hq : 5 ≤ q) : Bas (36*q+33) (ph q) (D q) where
  ev := by omega
  big := by omega
  z := by
    intro p x hx
    unfold ph; split_ifs
    · exact z0 q (by omega) x hx
    · exact z1 q (by omega) x hx
    · exact z2 q (by omega) x hx
  F := by
    intro p hp x hx
    interval_cases p
    · exact facts0 q hq x hx
    · exact facts1 q hq x hx
    · exact facts2 q hq x hx
  A := apx q hq
  S := sums q hq
  C := by
    intro p hp R hR st x y hx hy
    interval_cases p
    · exact hR.trans (hR.symm (conn0 q hq R hR st x hx)) (conn0 q hq R hR st y hy)
    · exact hR.trans (hR.symm (conn1 q hq R hR st x hx)) (conn1 q hq R hR st y hy)
    · exact hR.trans (hR.symm (conn2 q hq R hR st x hx)) (conn2 q hq R hR st y hy)

end C3.P3
end

section
open Equiv
namespace C3
open C7

section
variable {m : ℕ} {ph D : ℕ → ℕ → ℕ}

lemma fv_rr (B : Bas m ph D) {v u d p y w : ℕ} (h : ph p d = y) (hv : v < m ∧ v % 3 = p) (hu : u < m ∧ d < m ∧ (v + d = u ∨ v + d = u + m))
    (hy : y < m ∧ w < m ∧ (v + y = w ∨ v + y = w + m)) : fB m ph D v u = w := by
  rw [fB_ring B hv.1 hu.1, hv.2, show df m v u = d by unfold df; split_ifs <;> omega, h, if_pos hy.1]
  unfold up; split_ifs <;> omega

lemma fv_ra (B : Bas m ph D) {v u d p y : ℕ} (h : ph p d = y) (hv : v < m ∧ v % 3 = p) (hu : u < m ∧ d < m ∧ (v + d = u ∨ v + d = u + m))
    (hy : m ≤ y) : fB m ph D v u = y := by
  rw [fB_ring B hv.1 hu.1, hv.2, show df m v u = d by unfold df; split_ifs <;> omega, h, if_neg (by omega)]

lemma fv_ar (B : Bas m ph D) {v u p y w : ℕ} (h : ph p u = y) (hv : v < m ∧ v % 3 = p) (hu : m ≤ u)
    (hy : y < m ∧ w < m ∧ (v + y = w ∨ v + y = w + m)) : fB m ph D v u = w := by
  rw [fB_ra B hv.1 hu, hv.2, h, if_pos hy.1]
  unfold up; split_ifs <;> omega

/-- The base system with some corners at `v` joined crosswise is one cycle at `v`. -/
lemma cyc_rew (B : Bas m ph D) {v : ℕ} (hv : v < m) (g : Perm (Fin (m+4))) (Kx : ℕ → Prop) {s : ℕ} (hs : dom m s) (ks : ¬ Kx s)
    (hg : ∀ x, dom m x → ¬ Kx x → ∀ u : Fin (m+4), u.val = dc m v x → (g u).val = fB m ph D v u.val)
    (hi : ∀ u : Fin (m+4), ¬ GB m v u.val → g u = u)
    (C : ∀ R : ℕ → ℕ → Prop, Equivalence R → (∀ x, dom m x → ¬ Kx x → R x (ph (v%3) x)) →
      (∀ x y, dom m x → dom m y → Kx x → (∀ u : Fin (m+4), u.val = dc m v x → (g u).val = dc m v y) → R x y) →
      ∀ y, dom m y → R s y) : g.IsCycle := by
  have big := B.big
  have hp : v % 3 < 3 := Nat.mod_lt _ (by omega)
  have dl : ∀ x, dom m x → dc m v x < m + 4 := by
    intro x hx; unfold dc up dom at *; split_ifs <;> omega
  have dinj : ∀ x y, dom m x → dom m y → dc m v x = dc m v y → x = y := by
    intro x y hx hy; unfold dc up dom at *; split_ifs <;> omega
  have hn : 0 < m + 4 := by omega
  let pt : ℕ → Fin (m+4) := fun x => ⟨dc m v x % (m+4), Nat.mod_lt _ hn⟩
  have ptv : ∀ x, dom m x → (pt x).val = dc m v x := fun x hx => Nat.mod_eq_of_lt (dl x hx)
  have key : ∀ x, dom m x → ¬ Kx x → g (pt x) = pt (ph (v%3) x) := by
    intro x hx n1
    have f1 := (B.F _ hp _ hx).1
    apply Fin.ext
    rw [hg x hx n1 _ (ptv x hx), ptv x hx, ptv _ f1]
    unfold dc
    by_cases c : x < m
    · have w : up m v x < m := by unfold up; split_ifs <;> omega
      have : df m v (up m v x) = x := by unfold df up; split_ifs <;> omega
      rw [if_pos c, fB_ring B hv w, this]
    · rw [if_neg c, fB_ra B hv (by omega)]
  have sc : ∀ x y, g (pt x) = pt y → g.SameCycle (pt x) (pt y) := fun x y h => by
    rw [← h]; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have all := C (fun x y => g.SameCycle (pt x) (pt y))
    ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    (fun x hx n1 => sc _ _ (key x hx n1))
    (fun x y hx hy _ h => sc _ _ (Fin.ext (by rw [h _ (ptv x hx), ptv y hy])))
  have sur : ∀ u : Fin (m+4), GB m v u.val → ∃ x, dom m x ∧ pt x = u := by
    intro u hG
    by_cases c : u.val < m
    · refine ⟨df m v u, (GB_df big hv c).1 hG, ?_⟩
      apply Fin.ext; rw [ptv _ ((GB_df big hv c).1 hG)]
      unfold dc up df; split_ifs <;> omega
    · have : dom m u.val := .inr (by omega)
      refine ⟨u.val, this, ?_⟩
      apply Fin.ext; rw [ptv _ this]; simp only [dc, if_neg c]
  refine ⟨pt s, ?_, ?_⟩
  · rw [key s hs ks]
    intro E
    have f := B.F _ hp _ hs
    have E' := congrArg Fin.val E
    rw [ptv _ f.1, ptv _ hs] at E'
    exact f.2.1 (dinj _ _ f.1 hs E')
  · intro u hu
    have hG : GB m v u.val := by by_contra c; exact hu (hi u c)
    obtain ⟨x, hx, rfl⟩ := sur u hG
    exact all _ hx

/-- Everything together: base system, rewired vertices, patch, and the numbering of the four missing paths. -/
theorem asm (B : Bas m ph D) (N : ℕ) (L : ℕ → ℕ) (hN : 0 < N) (hL : ∀ i, i + 1 < N → L i < L (i+1)) (hL' : L (N-1) < m + 4)
    (T0 T1 : List Cor) (new del : List (ℕ × ℕ)) (ck : Chk N (rots T0) (rots T1) new del)
    (hold : ∀ t ∈ T0, fB m ph D (L t.1) (L t.2.1) = L t.2.2) (hnew : ∀ p ∈ new, ¬ GB m (L p.1) (L p.2))
    (W : ℕ → List (ℕ × ℕ))
    (hW : ∀ a < N, W a = [] ∨ (L a < m ∧ RWok (rots T0) a (W a) ∧ ∃ s, dom m s ∧ (∀ w ∈ W a, s ≠ xc m (L a) (L w.1)) ∧
      ∀ R : ℕ → ℕ → Prop, Equivalence R → (∀ x, dom m x → (∀ w ∈ W a, x ≠ xc m (L a) (L w.1)) → R x (ph (L a%3) x)) →
      (∀ w ∈ W a, R (xc m (L a) (L w.1)) (xc m (L a) (L w.2))) → ∀ y, dom m y → R s y))
    (os : ℕ → List Op)
    (fc : ∀ a < N, fin (rots T0) (rots T1) a (RW (W a) (K0 (rots T0) (rots T1) a)) (os a))
    (pos : ℕ → ℕ) (hp : ∀ v < m + 4, pos v < m + 4) (hpi : ∀ v < m + 4, ∀ u < m + 4, pos v = pos u → v = u)
    (b1 b2 b3 : ℕ) (hadj : ∀ v < m + 4, ∀ u < m + 4, (((GB m v u ∧ ∀ p ∈ del, ¬ (v = L p.1 ∧ u = L p.2)) ∨
      ∃ p ∈ new, v = L p.1 ∧ u = L p.2) ↔ Br b1 b2 b3 (pos v) (pos u))) :
    ∃ τ : Fin (m+4) → Perm (Fin (m+4)), TriRot (fun i j => Br b1 b2 b3 i.val j.val) τ := by
  have hn : 0 < m + 4 := by omega
  have Lb : ∀ i < N, L i < m + 4 := fun i hi => (mono_lt hL i hi).trans_lt hL'
  let e : ℕ → Fin (m+4) := fun i => ⟨L i % (m+4), Nat.mod_lt _ hn⟩
  have ev : ∀ i < N, (e i).val = L i := fun i hi => Nat.mod_eq_of_lt (Lb i hi)
  have he : ∀ i < N, ∀ j < N, e i = e j → i = j := by
    intro i hi j hj E
    have := congrArg Fin.val E
    rw [ev i hi, ev j hj] at this
    exact mono_inj hL i hi j hj this
  let G : Fin (m+4) → Fin (m+4) → Prop := fun v u => GB m v.val u.val
  have flt : ∀ v u : Fin (m+4), fB m ph D v.val u.val < m + 4 := by
    intro v u
    by_cases h : GB m v.val u.val
    · exact (fB_tri B v.isLt u.isLt h).1
    · rw [fB_id B v.isLt u.isLt h]; exact u.isLt
  let f : Fin (m+4) → Fin (m+4) → Fin (m+4) := fun v u => ⟨fB m ph D v.val u.val, flt v u⟩
  have hG : ∀ v u, G v u → G v (f v u) ∧ f v u ≠ u ∧ f (f v u) v = u := by
    intro v u h
    obtain ⟨_, a, b, c⟩ := fB_tri B v.isLt u.isLt h
    exact ⟨a, fun E => b (congrArg Fin.val E), Fin.ext c⟩
  have hi : ∀ v u, ¬ G v u → f v u = u := fun v u h => Fin.ext (fB_id B v.isLt u.isLt h)
  have Gs : ∀ v u, G v u → G u v := fun v u h => GB_symm h
  have finj : ∀ v, Function.Injective (f v) := by
    intro v u u' E
    by_cases h : G v u <;> by_cases h' : G v u'
    · rw [← (hG _ _ h).2.2, E, (hG _ _ h').2.2]
    · rw [hi _ _ h'] at E; exact absurd (E ▸ (hG _ _ h).1) h'
    · rw [hi _ _ h] at E; exact absurd (E.symm ▸ (hG _ _ h').1) h
    · rw [hi _ _ h, hi _ _ h'] at E; exact E
  have bc : ∀ v, ∃ g : Perm (Fin (m+4)), g.IsCycle ∧ ∀ u, g u = f v u := by
    intro v
    refine ⟨Equiv.ofBijective (f v) (Finite.injective_iff_bijective.1 (finj v)), ?_, fun u => rfl⟩
    by_cases c : v.val < m
    · exact cyc_ring B c _ (fun u => rfl)
    · exact cyc_apex B (by omega) v.isLt _ (fun u => rfl)
  have hold1 : ∀ t ∈ T0, f (e t.1) (e t.2.1) = e t.2.2 ∧ G (e t.1) (e t.2.1) := by
    intro t ht
    have b := ck.b0 t (by unfold rots; simp [ht])
    have h : f (e t.1) (e t.2.1) = e t.2.2 := by
      apply Fin.ext
      show fB m ph D (e t.1).val (e t.2.1).val = (e t.2.2).val
      rw [ev _ b.1, ev _ b.2.1, ev _ b.2.2.1]; exact hold t ht
    refine ⟨h, ?_⟩
    by_contra c
    rw [hi _ _ c] at h
    exact b.2.2.2 (he _ b.2.1 _ b.2.2.1 h)
  have hold' : ∀ t ∈ rots T0, f (e t.1) (e t.2.1) = e t.2.2 := by
    intro t ht
    simp only [rots, List.mem_append, List.mem_map] at ht
    rcases ht with (ht | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · exact (hold1 t ht).1
    · obtain ⟨h, g⟩ := hold1 t ht
      obtain ⟨g1, _, g3⟩ := hG _ _ g
      rw [h] at g1 g3
      have := (hG _ _ (Gs _ _ g1)).2.2
      rwa [g3] at this
    · obtain ⟨h, g⟩ := hold1 t ht
      have := (hG _ _ g).2.2
      rwa [h] at this
  have hnew' : ∀ p ∈ new, ¬ G (e p.1) (e p.2) := by
    intro p hpn
    obtain ⟨⟨t, ht, a, b⟩, _⟩ := ck.n2 p hpn
    have bd := ck.b1 t ht
    show ¬ GB m (e p.1).val (e p.2).val
    rw [ev _ (a ▸ bd.1), ev _ (b ▸ bd.2.1)]; exact hnew p hpn
  have hh : ∀ a < N, RW (W a) (K0 (rots T0) (rots T1) a) = K0 (rots T0) (rots T1) a ∨
      ∃ g, Inv N e (f (e a)) (RW (W a) (K0 (rots T0) (rots T1) a)) g := by
    intro a ha
    rcases hW a ha with e0 | ⟨hvm, ⟨r1, r2, r3, r4⟩, s, hs, ks, C⟩
    · left; rw [e0]; unfold RW; simp [List.lookup]
    right
    have hvv := ev _ ha
    have bN : ∀ w ∈ W a, w.1 < N ∧ w.2 < N := by
      intro w hw
      obtain ⟨t, ht, _, a2⟩ := r1 w hw
      obtain ⟨w', _, h'⟩ := r2 w hw
      exact ⟨a2 ▸ (ck.b0 _ ht).2.1, (ck.b0 _ h').2.2.1⟩
    have bk : ∀ k ∈ K0 (rots T0) (rots T1) a, k.1 < N ∧ k.2 < N ∧ f (e a) (e k.1) = e k.2 := by
      intro k hk
      simp only [K0, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hk
      rcases hk with ⟨t, ⟨m', x⟩, rfl⟩ | ⟨t, ⟨m', x, y⟩, rfl⟩
      · refine ⟨(ck.b0 _ m').2.1, (ck.b0 _ m').2.2.1, ?_⟩
        rw [← x]; exact hold' _ m'
      · refine ⟨(ck.b1 _ m').2.1, (ck.b1 _ m').2.1, ?_⟩
        have := hnew' _ (ck.n1 _ m' y)
        simp only [x] at this
        exact hi _ _ this
    -- the rewired successor function
    have exF : ∃ F : Fin (m+4) → Fin (m+4), (∀ w ∈ W a, F (e w.1) = e w.2) ∧
        (∀ u, (∀ w ∈ W a, u ≠ e w.1) → F u = f (e a) u) := by
      classical
      refine ⟨fun u => if h : ∃ w ∈ W a, u = e w.1 then e h.choose.2 else f (e a) u, ?_, ?_⟩
      · intro w hw
        have h : ∃ w' ∈ W a, e w.1 = e w'.1 := ⟨w, hw, rfl⟩
        simp only [dif_pos h]
        obtain ⟨m', q⟩ := h.choose_spec
        have := he _ (bN _ hw).1 _ (bN _ m').1 q
        have l1 := look r3 hw
        rw [this, look r3 m'] at l1
        exact congrArg e (Option.some.inj l1)
      · intro u hu
        have h : ¬ ∃ w ∈ W a, u = e w.1 := fun ⟨w, hw, q⟩ => hu w hw q
        simp only [dif_neg h]
    obtain ⟨F, F1, F0⟩ := exF
    have Fc : ∀ u, (∃ w ∈ W a, u = e w.1) ∨ (∀ w ∈ W a, u ≠ e w.1) := by
      intro u
      by_cases h : ∃ w ∈ W a, u = e w.1
      · exact .inl h
      · exact .inr fun w hw q => h ⟨w, hw, q⟩
    have mix : ∀ w ∈ W a, ∀ u, (∀ w ∈ W a, u ≠ e w.1) → e w.2 ≠ f (e a) u := by
      intro w hw u hu E
      obtain ⟨w', hw', h'⟩ := r2 w hw
      have := hold' _ h'
      simp only at this
      rw [← this] at E
      exact hu w' hw' (finj _ E).symm
    have Fi : Function.Injective F := by
      intro u u' E
      rcases Fc u with ⟨w, hw, rfl⟩ | h <;> rcases Fc u' with ⟨w', hw', rfl⟩ | h'
      · rw [F1 _ hw, F1 _ hw'] at E
        have q := he _ (bN _ hw).2 _ (bN _ hw').2 E
        have := List.inj_on_of_nodup_map r4 hw hw' q
        rw [this]
      · rw [F1 _ hw, F0 _ h'] at E; exact absurd E (mix _ hw _ h')
      · rw [F1 _ hw', F0 _ h] at E; exact absurd E.symm (mix _ hw' _ h)
      · rw [F0 _ h, F0 _ h'] at E; exact finj _ E
    let g : Perm (Fin (m+4)) := Equiv.ofBijective F (Finite.injective_iff_bijective.1 Fi)
    have gF : ∀ u, g u = F u := fun u => rfl
    have GW : ∀ i, (∃ t ∈ rots T0, t.1 = a ∧ t.2.1 = i) → i < N ∧ GB m (L a) (L i) := by
      rintro i ⟨t, ht, rfl, rfl⟩
      have b := ck.b0 _ ht
      refine ⟨b.2.1, ?_⟩
      by_contra c
      have h := hold' _ ht
      have c' : ¬ G (e t.1) (e t.2.1) := by
        show ¬ GB m (e t.1).val (e t.2.1).val
        rw [ev _ b.1, ev _ b.2.1]; exact c
      rw [hi _ _ c'] at h
      exact b.2.2.2 (he _ b.2.1 _ b.2.2.1 h)
    have Xd : ∀ i, i < N → GB m (L a) (L i) → dom m (xc m (L a) (L i)) ∧ dc m (L a) (xc m (L a) (L i)) = L i := by
      intro i hi' hG'
      have big := B.big
      have l := Lb i hi'
      unfold xc
      by_cases c : L i < m
      · rw [if_pos c]
        refine ⟨(GB_df big hvm c).1 hG', ?_⟩
        unfold dc up df; split_ifs <;> omega
      · rw [if_neg c]
        exact ⟨.inr (by omega), by unfold dc; rw [if_neg c]⟩
    have GW1 : ∀ w ∈ W a, w.1 < N ∧ GB m (L a) (L w.1) := fun w hw => GW _ (r1 w hw)
    have GW2 : ∀ w ∈ W a, w.2 < N ∧ GB m (L a) (L w.2) := by
      intro w hw
      obtain ⟨w', _, h'⟩ := r2 w hw
      have b := ck.b0 _ h'
      obtain ⟨_, g1⟩ := GW _ ⟨_, h', rfl, rfl⟩
      have g2 : G (e a) (e w'.1) := by
        show GB m (e a).val (e w'.1).val
        rw [ev _ ha, ev _ b.2.1]; exact g1
      have g3 := (hG _ _ g2).1
      rw [hold' _ h'] at g3
      have g4 : GB m (e a).val (e w.2).val := g3
      rw [ev _ ha, ev _ b.2.2.1] at g4
      exact ⟨b.2.2.1, g4⟩
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · refine cyc_rew B hvm g (fun x => ∃ w ∈ W a, x = xc m (L a) (L w.1)) hs (fun ⟨w, hw, q⟩ => ks w hw q) ?_ ?_ ?_
      · intro x hx nx u hu
        rw [gF, F0]
        · show fB m ph D (e a).val u.val = _
          rw [hvv]
        · intro w hw q
          apply nx
          refine ⟨w, hw, ?_⟩
          obtain ⟨a1, a2⟩ := GW1 w hw
          obtain ⟨d1, d2⟩ := Xd _ a1 a2
          have : dc m (L a) x = dc m (L a) (xc m (L a) (L w.1)) := by rw [d2, ← hu, q, ev _ a1]
          clear * - this hx d1 hvm
          generalize xc m (L a) (L w.1) = y at *
          unfold dc up dom at *; split_ifs at * <;> omega
      · intro u hu
        rw [gF, F0]
        · exact hi _ _ (by show ¬ GB m (e a).val u.val; rw [hvv]; exact hu)
        · intro w hw q
          obtain ⟨a1, a2⟩ := GW1 w hw
          apply hu; rw [q, ev _ a1]; exact a2
      · intro R hR st al
        refine C R hR (fun x hx nx => st x hx (fun ⟨w, hw, q⟩ => nx w hw q)) ?_
        intro w hw
        obtain ⟨a1, a2⟩ := GW1 w hw
        obtain ⟨c1, c2⟩ := GW2 w hw
        obtain ⟨d1, d2⟩ := Xd _ a1 a2
        obtain ⟨d3, d4⟩ := Xd _ c1 c2
        refine al _ _ d1 d3 ⟨w, hw, rfl⟩ ?_
        intro u hu
        rw [d2] at hu
        rw [d4, show u = e w.1 from Fin.ext (by rw [hu, ev _ a1]), gF, F1 _ hw, ev _ c1]
    · intro k hk
      simp only [RW, List.mem_map] at hk
      obtain ⟨k0, hk0, rfl⟩ := hk
      refine ⟨(bk _ hk0).1, ?_⟩
      by_cases h : ∃ w ∈ W a, k0.1 = w.1
      · obtain ⟨w, hw, q⟩ := h
        simp only [q, look r3 hw, Option.getD_some]; exact (bN _ hw).2
      · simp only [look_none (fun w hw q => h ⟨w, hw, q⟩), Option.getD_none]; exact (bk _ hk0).2.1
    · intro k hk
      simp only [RW, List.mem_map] at hk
      obtain ⟨k0, hk0, rfl⟩ := hk
      by_cases h : ∃ w ∈ W a, k0.1 = w.1
      · obtain ⟨w, hw, q⟩ := h
        simp only [q, look r3 hw, Option.getD_some]; rw [gF]; exact F1 _ hw
      · obtain ⟨z1, z2, z3⟩ := bk _ hk0
        simp only [look_none (fun w hw q => h ⟨w, hw, q⟩), Option.getD_none]
        rw [gF, F0 _ (fun w hw q => h ⟨w, hw, he _ z1 _ (bN _ hw).1 q⟩)]
        exact z3
    · intro u hu
      rw [gF]
      apply F0
      intro w hw q
      obtain ⟨t, ht, a1, a2⟩ := r1 w hw
      have : t.2 ∈ K0 (rots T0) (rots T1) a := by
        simp only [K0, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact .inl ⟨t, ⟨ht, a1⟩, rfl⟩
      exact hu _ (List.mem_map.2 ⟨_, this, rfl⟩) (by rw [q, ← a2])
  obtain ⟨σ, hσ⟩ := patch G f Gs (fun v => GB_irr) hG hi bc N e he _ _ new del ck hold' hnew' _ hh os fc
  -- renumber along the missing path
  let P : Fin (m+4) → Fin (m+4) := fun v => ⟨pos v.val, hp _ v.isLt⟩
  have Pi : Function.Injective P := fun v u E => Fin.ext (hpi _ v.isLt _ u.isLt (congrArg Fin.val E))
  let E := (Equiv.ofBijective P (Finite.injective_iff_bijective.1 Pi)).symm
  have hE : ∀ i, (pos (E i).val) = i.val := by
    intro i
    have : P (E i) = i := Equiv.apply_symm_apply (Equiv.ofBijective P (Finite.injective_iff_bijective.1 Pi)) i
    exact congrArg Fin.val this
  have key : ∀ (p : Perm (Fin (m+4))) (x), E.symm.permCongrHom p x = E.symm (p (E x)) := fun p x => rfl
  have ne : ∀ (p : Perm (Fin (m+4))) (x), E.symm.permCongrHom p x ≠ x ↔ p (E x) ≠ E x := by
    intro p x
    rw [key, Ne, Ne, E.symm_apply_eq]
  have hH : ∀ i j : Fin (m+4), Br b1 b2 b3 i.val j.val ↔
      ((G (E i) (E j) ∧ ∀ p ∈ del, ¬ (E i = e p.1 ∧ E j = e p.2)) ∨ ∃ p ∈ new, E i = e p.1 ∧ E j = e p.2) := by
    intro i j
    have h := hadj _ (E i).isLt _ (E j).isLt
    rw [hE, hE] at h
    rw [← h]
    have a1 : ∀ p ∈ del, ((E i = e p.1 ∧ E j = e p.2) ↔ ((E i).val = L p.1 ∧ (E j).val = L p.2)) := by
      intro p hq
      obtain ⟨⟨t, ht, a, b⟩, _⟩ := ck.d2 p hq
      have bd := ck.b0 t ht
      rw [Fin.ext_iff, Fin.ext_iff, ev _ (a ▸ bd.1), ev _ (b ▸ bd.2.1)]
    have a2 : ∀ p ∈ new, ((E i = e p.1 ∧ E j = e p.2) ↔ ((E i).val = L p.1 ∧ (E j).val = L p.2)) := by
      intro p hq
      obtain ⟨⟨t, ht, a, b⟩, _⟩ := ck.n2 p hq
      have bd := ck.b1 t ht
      rw [Fin.ext_iff, Fin.ext_iff, ev _ (a ▸ bd.1), ev _ (b ▸ bd.2.1)]
    constructor
    · rintro (⟨g, h⟩ | ⟨p, hq, h⟩)
      · exact .inl ⟨g, fun p hq c => h p hq ((a1 p hq).1 c)⟩
      · exact .inr ⟨p, hq, (a2 p hq).2 h⟩
    · rintro (⟨g, h⟩ | ⟨p, hq, h⟩)
      · exact .inl ⟨g, fun p hq c => h p hq ((a1 p hq).2 c)⟩
      · exact .inr ⟨p, hq, (a2 p hq).1 h⟩
  refine ⟨fun i => E.symm.permCongrHom (σ (E i)), ?_, ?_, ?_⟩
  · intro v
    obtain ⟨x, hx, hc⟩ := hσ.cyc (E v)
    refine ⟨E.symm x, ?_, ?_⟩
    · rw [ne, E.apply_symm_apply]; exact hx
    · intro y hy
      rw [ne] at hy
      obtain ⟨k, hk⟩ := hc hy
      refine ⟨k, ?_⟩
      rw [← map_zpow, key, E.apply_symm_apply, hk, E.symm_apply_apply]
  · intro v u
    rw [ne]
    exact (hσ.supp _ _).trans (hH _ _).symm
  · intro u v huv
    simp only [key, E.apply_symm_apply]
    rw [hσ.tri _ _ ((hH _ _).1 huv), E.symm_apply_apply]
end
end C3
end

section
open Equiv
namespace C3
open C7

lemma Brs {b c z v u : ℕ} (h : Br b c z v u) : Br b c z u v := by unfold Br at *; omega
lemma GBs {m v u : ℕ} (h : GB m v u) : GB m u v := by unfold GB at *; omega

/-- `(a, b)` is a pair of the list, in one of the two orders. -/
def Pr (L : ℕ → ℕ) (l : List (ℕ × ℕ)) (a b : ℕ) : Prop := ∃ p ∈ l, (a = L p.1 ∧ b = L p.2) ∨ (a = L p.2 ∧ b = L p.1)

lemma Prs {L : ℕ → ℕ} {l : List (ℕ × ℕ)} {a b : ℕ} (h : Pr L l a b) : Pr L l b a := by
  obtain ⟨p, hp, h | h⟩ := h
  · exact ⟨p, hp, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨p, hp, Or.inl ⟨h.2, h.1⟩⟩

lemma Pr_iff (L : ℕ → ℕ) (l : List (ℕ × ℕ)) (a b : ℕ) :
    (∃ p ∈ l ++ l.map Prod.swap, a = L p.1 ∧ b = L p.2) ↔ Pr L l a b := by
  constructor
  · rintro ⟨p, hp, h⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact ⟨p, hp, Or.inl h⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      exact ⟨r, hr, Or.inr h⟩
  · rintro ⟨p, hp, h | h⟩
    · exact ⟨p, List.mem_append.2 (Or.inl hp), h⟩
    · exact ⟨p.swap, List.mem_append.2 (Or.inr (List.mem_map.2 ⟨p, hp, rfl⟩)), h⟩

/-- The patched graph is `K_n` without the four paths, from finite checks: `P` lists the vertices along the paths,
`J` the steps of the paths that are not between ring neighbours, `X` the pairs without an edge that are not of the form `v, v+1`. -/
theorem adj_of {m b c z : ℕ} (L pos P : ℕ → ℕ) (nh dh J X : List (ℕ × ℕ)) (hm : 3 ≤ m)
    (hp : ∀ v < m+4, pos v < m+4) (hP : ∀ v < m+4, P (pos v) = v)
    (hN : ∀ k, k+1 < m+4 → k ≠ b → k ≠ c → k ≠ z → P (k+1) = P k + 1 ∧ P k + 1 < m ∨ P k = P (k+1) + 1 ∧ P k < m ∨ (P k, P (k+1)) ∈ J)
    (hJ : ∀ p ∈ J, GB m p.1 p.2 → Pr L dh p.1 p.2)
    (h1 : ∀ p ∈ nh, Br b c z (pos (L p.1)) (pos (L p.2))) (h0 : ∀ p ∈ dh, ¬ Br b c z (pos (L p.1)) (pos (L p.2)))
    (hR : ∀ v, v+1 < m → ¬ Br b c z (pos v) (pos (v+1)) ∨ Pr L nh v (v+1))
    (hX : ∀ p ∈ X, ¬ Br b c z (pos p.1) (pos p.2) ∨ Pr L nh p.1 p.2)
    (hX1 : (0, m-1) ∈ X) (hX2 : ∀ i j, m ≤ i → i < j → j < m+4 → (i, j) ∈ X) :
    ∀ v < m+4, ∀ u < m+4, (((GB m v u ∧ ∀ p ∈ dh ++ dh.map Prod.swap, ¬ (v = L p.1 ∧ u = L p.2)) ∨
      ∃ p ∈ nh ++ nh.map Prod.swap, v = L p.1 ∧ u = L p.2) ↔ Br b c z (pos v) (pos u)) := by
  intro v hv u hu
  rw [Pr_iff]
  have hd : (∀ p ∈ dh ++ dh.map Prod.swap, ¬ (v = L p.1 ∧ u = L p.2)) ↔ ¬ Pr L dh v u := by
    rw [← Pr_iff]; push Not; rfl
  rw [hd]
  have st : ∀ v < m+4, ∀ u < m+4, GB m v u → pos v + 1 = pos u → pos v ≠ b → pos v ≠ c → pos v ≠ z → Pr L dh v u := by
    intro v hv u hu g e n1 n2 n3
    have h := hN (pos v) (by have := hp u hu; omega) n1 n2 n3
    rw [e, hP v hv, hP u hu] at h
    rcases h with h | h | h
    · exact absurd g (by unfold GB; omega)
    · exact absurd g (by unfold GB; omega)
    · exact hJ _ h g
  have ms : ∀ v < m+4, ∀ u < m+4, v < u → ¬ GB m v u → Br b c z (pos v) (pos u) → Pr L nh v u := by
    intro v hv u hu l g B
    rcases (show u = v+1 ∧ v+1 < m ∨ v = 0 ∧ u = m-1 ∨ m ≤ v by unfold GB at g; omega) with ⟨rfl, h⟩ | ⟨rfl, rfl⟩ | h
    · exact (hR v h).resolve_left (fun n => n B)
    · exact (hX _ hX1).resolve_left (fun n => n B)
    · exact (hX _ (hX2 v u h l hu)).resolve_left (fun n => n B)
  constructor
  · rintro (⟨g, d⟩ | ⟨p, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · have : v = u := by rw [← hP v hv, e, hP u hu]
        subst this; unfold GB at g; omega
      · by_contra n; push Not at n; exact d (st v hv u hu g e n.1 n.2.1 n.2.2)
      · by_contra n; push Not at n; exact d (Prs (st u hu v hv (GBs g) e n.1 n.2.1 n.2.2))
    · exact h1 p h
    · exact Brs (h1 p h)
  · intro B
    by_cases g : GB m v u
    · refine Or.inl ⟨g, ?_⟩
      rintro ⟨p, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact h0 p h B
      · exact h0 p h (Brs B)
    · right
      rcases lt_trichotomy v u with l | l | l
      · exact ms v hv u hu l g B
      · subst l; exact absurd rfl B.1
      · exact Prs (ms u hu v hv l (fun h => g (GBs h)) (Brs B))

def Xs (m : ℕ) : List (ℕ × ℕ) := [(0,m-1),(m,m+1),(m,m+2),(m,m+3),(m+1,m+2),(m+1,m+3),(m+2,m+3)]

lemma Xs2 (m : ℕ) : ∀ i j, m ≤ i → i < j → j < m+4 → (i, j) ∈ Xs m := by
  intro i j h1 h2 h3
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (h1.trans h2.le)
  have ha : a < 4 := by omega
  have hb : b < 4 := by omega
  interval_cases a <;> interval_cases b <;> first | omega | simp [Xs]

lemma nGB2 {m : ℕ} {L : ℕ → ℕ} {l : List (ℕ × ℕ)} (h : ∀ p ∈ l, ¬ GB m (L p.1) (L p.2)) :
    ∀ p ∈ l ++ l.map Prod.swap, ¬ GB m (L p.1) (L p.2) := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h p hp
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    exact fun g => h r hr (GBs g)

end C3
end

section
open Equiv
namespace C7

/-! Cheap kernel checks of `Chk` and `fin`: lists of corners become binary numbers, membership is one digit. -/
/-- `f x`, with `x` evaluated first. -/
def fc (x : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun k _ => f (k+1)) x
lemma fc_eq (x : ℕ) (f : ℕ → Bool) : fc x f = f x := by cases x <;> rfl
def bt (M x : ℕ) : Bool := Nat.beq ((M >>> x) % 2) 1
def mk : List ℕ → ℕ
  | [] => 0
  | a :: l => mk l ||| (1 <<< a)
lemma bt_eq (M x : ℕ) : bt M x = M.testBit x := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, bt, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]
lemma bt_mk (l : List ℕ) (x : ℕ) : bt (mk l) x = true ↔ x ∈ l := by
  rw [bt_eq]
  induction l with
  | nil => simp [mk]
  | cons a l ih =>
    rw [mk, Nat.testBit_or, Bool.or_eq_true, ih, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons]
    constructor <;> (rintro (h | h) <;> simp [h])
def c2 (t : Cor) : ℕ := 64*t.1 + t.2.1
def c3 (t : Cor) : ℕ := 64*(64*t.1 + t.2.1) + t.2.2
def p2 (t : ℕ × ℕ) : ℕ := 64*t.1 + t.2
/-- All entries below 64. -/
def sm : List Cor → Bool
  | [] => true
  | t :: l => (Nat.blt t.2.1 64 && Nat.blt t.2.2 64) && sm l
lemma sm_ok (C : List Cor) (h : sm C = true) : ∀ t ∈ C, t.2.1 < 64 ∧ t.2.2 < 64 := by
  induction C with
  | nil => simp
  | cons a l ih =>
    simp only [sm, Bool.and_eq_true, Nat.blt_eq] at h
    exact List.forall_mem_cons.2 ⟨h.1, ih h.2⟩
lemma key_bt {C : List Cor} (h : sm C = true) {a b : ℕ} (hb : b < 64) : bt (mk (C.map c2)) (64*a+b) = true ↔ key C a b := by
  rw [bt_mk, List.mem_map]
  refine exists_congr fun t => and_congr_right fun m => ?_
  have := (sm_ok C h t m).1
  unfold c2; omega
lemma mem_bt {C : List Cor} (h : sm C = true) {a b c : ℕ} (hb : b < 64) (hc : c < 64) :
    bt (mk (C.map c3)) (64*(64*a+b)+c) = true ↔ (a, b, c) ∈ C := by
  rw [bt_mk, List.mem_map]
  constructor
  · rintro ⟨⟨x, y, z⟩, m, e⟩
    have := sm_ok C h _ m
    simp only [c3] at e this
    obtain ⟨rfl, rfl, rfl⟩ : x = a ∧ y = b ∧ z = c := by omega
    exact m
  · exact fun m => ⟨_, m, rfl⟩
def smp : List (ℕ × ℕ) → Bool
  | [] => true
  | t :: l => Nat.blt t.2 64 && smp l
lemma pr_bt {l : List (ℕ × ℕ)} (h : smp l = true) {a b : ℕ} (hb : b < 64) : bt (mk (l.map p2)) (64*a+b) = true ↔ (a, b) ∈ l := by
  have H : ∀ t ∈ l, t.2 < 64 := by
    clear hb
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [smp, Bool.and_eq_true, Nat.blt_eq] at h
      exact List.forall_mem_cons.2 ⟨h.1, ih h.2⟩
  rw [bt_mk, List.mem_map]
  constructor
  · rintro ⟨⟨x, y⟩, m, e⟩
    have := H _ m
    simp only [p2] at e this
    obtain ⟨rfl, rfl⟩ : x = a ∧ y = b := by omega
    exact m
  · exact fun m => ⟨_, m, rfl⟩
/-- The third entries of the corners, as digits in base 64. -/
def dg : List Cor → ℕ
  | [] => 0
  | t :: l => dg l + (t.2.2 <<< (6*(64*t.1 + t.2.1)))

def chkB (N : ℕ) (C0 C1 : List Cor) (new del : List (ℕ × ℕ)) : Bool :=
  (Nat.ble N 64 && (sm C0 && (sm C1 && (smp new && smp del)))) &&
  fc (mk (C0.map c2)) fun A0 => fc (mk (C1.map c2)) fun A1 => fc (mk (C0.map c3)) fun B0 => fc (mk (C1.map c3)) fun B1 =>
  fc (mk (new.map p2)) fun P => fc (mk (del.map p2)) fun Q => fc (dg C1) fun D =>
  C0.all (fun t => (Nat.blt t.1 N && (Nat.blt t.2.1 N && (Nat.blt t.2.2 N && !Nat.beq t.2.1 t.2.2))) &&
    (bt B0 (64*(64*t.2.1 + t.2.2) + t.1) && (bt A1 (64*t.1+t.2.1) || (bt A0 (64*t.2.1+t.1) && bt Q (64*t.1+t.2.1))))) &&
  (C1.all (fun t => (Nat.blt t.1 N && (Nat.blt t.2.1 N && (Nat.blt t.2.2 N && (!Nat.beq t.2.1 t.2.2 && !Nat.beq t.1 t.2.1)))) &&
    (bt B1 (64*(64*t.2.1 + t.2.2) + t.1) && (Nat.beq ((D >>> (6*(64*t.1 + t.2.1))) % 64) t.2.2 &&
    ((bt A1 (64*t.1+t.2.2) || (!bt A0 (64*t.1+t.2.2) && bt A0 (64*t.2.2+t.1))) && (bt A0 (64*t.1+t.2.1) || bt P (64*t.1+t.2.1)))))) &&
  (new.all (fun p => bt A1 (64*p.1+p.2) && !bt A0 (64*p.1+p.2)) && del.all (fun p => bt A0 (64*p.1+p.2) && !bt A1 (64*p.1+p.2))))

theorem chk_of {N : ℕ} {C0 C1 : List Cor} {new del : List (ℕ × ℕ)} (h : chkB N C0 C1 new del = true) : Chk N C0 C1 new del := by
  simp only [chkB, fc_eq, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true] at h
  obtain ⟨⟨hN, s0, s1, sn, sd⟩, h0, h1, h2, h3⟩ := h
  have w0 := sm_ok C0 s0
  have w1 := sm_ok C1 s1
  have K0 : ∀ a b, b < 64 → (bt (mk (C0.map c2)) (64*a+b) = true ↔ key C0 a b) := fun a b hb => key_bt s0 hb
  have K1 : ∀ a b, b < 64 → (bt (mk (C1.map c2)) (64*a+b) = true ↔ key C1 a b) := fun a b hb => key_bt s1 hb
  have kb : ∀ {C : List Cor}, sm C = true → ∀ {a b}, key C a b → b < 64 := by
    rintro C s a b ⟨t, m, rfl, rfl⟩; exact (sm_ok C s t m).1
  refine ⟨fun t m => (h0 t m).1, fun t m => ?_, fun t m => ?_, fun t m => ?_, fun t m t' m' e1 e2 => ?_, fun t m => ?_, fun t m n => ?_,
    fun t m n => ?_, fun p m => ?_, fun t m n => ?_, fun p m => ?_⟩
  · exact (h1 t m).1
  · exact (mem_bt s0 (w0 t m).2 (by have := (h0 t m).1.1; omega)).1 (h0 t m).2.1
  · exact (mem_bt s1 (w1 t m).2 (by have := (h1 t m).1.1; omega)).1 (h1 t m).2.1
  · have a := (h1 t m).2.2.1; have b := (h1 t' m').2.2.1
    rw [e1, e2] at a; exact a.symm.trans b
  · have q := (h1 t m).2.2.2.1
    rw [K1 _ _ (w1 t m).2, K0 _ _ (w1 t m).2, K0 _ _ (by have := (h1 t m).1.1; omega)] at q
    exact q
  · have q := (h0 t m).2.2
    rw [K1 _ _ (w0 t m).1, K0 _ _ (by have := (h0 t m).1.1; omega)] at q
    exact (q.resolve_left n).1
  · have q := (h1 t m).2.2.2.2
    rw [K0 _ _ (w1 t m).1] at q
    exact (pr_bt sn (w1 t m).1).1 (q.resolve_left n)
  · have b : p.2 < 64 := by
      have := (pr_bt sn (a := p.1) (b := p.2 % 64) (Nat.mod_lt _ (by omega)))
      have H : ∀ (l : List (ℕ × ℕ)), smp l = true → ∀ t ∈ l, t.2 < 64 := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          intro h
          simp only [smp, Bool.and_eq_true, Nat.blt_eq] at h
          exact List.forall_mem_cons.2 ⟨h.1, ih h.2⟩
      exact H _ sn _ m
    have q := h2 p m
    rw [K1 _ _ b, K0 _ _ b] at q; exact q
  · have q := (h0 t m).2.2
    rw [K1 _ _ (w0 t m).1] at q
    exact (pr_bt sd (w0 t m).1).1 (q.resolve_left n).2
  · have b : p.2 < 64 := by
      have H : ∀ (l : List (ℕ × ℕ)), smp l = true → ∀ t ∈ l, t.2 < 64 := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          intro h
          simp only [smp, Bool.and_eq_true, Nat.blt_eq] at h
          exact List.forall_mem_cons.2 ⟨h.1, ih h.2⟩
      exact H _ sd _ m
    have q := h3 p m
    rw [K1 _ _ b, K0 _ _ b] at q; exact q

/-- `K0` with the key test as a digit. -/
def kA (a : ℕ) : List Cor → List (ℕ × ℕ)
  | [] => []
  | t :: l => bif Nat.beq t.1 a then t.2 :: kA a l else kA a l
def kB (A0 a : ℕ) : List Cor → List (ℕ × ℕ)
  | [] => []
  | t :: l => bif Nat.beq t.1 a && !bt A0 (64*a+t.2.1) then (t.2.1, t.2.1) :: kB A0 a l else kB A0 a l
lemma kA_eq (a : ℕ) (C : List Cor) : kA a C = (C.filter fun t => t.1 = a).map fun t => t.2 := by
  induction C with
  | nil => rfl
  | cons t l ih =>
    by_cases c : t.1 = a
    · rw [kA, show Nat.beq t.1 a = true by rw [Nat.beq_eq]; exact c, List.filter_cons_of_pos (by simpa using c), ih]; rfl
    · rw [kA, show Nat.beq t.1 a = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact c, List.filter_cons_of_neg (by simpa using c), ih]; rfl
lemma kB_eq {C0 : List Cor} (s : sm C0 = true) (a : ℕ) (C : List Cor) (h : sm C = true) :
    kB (mk (C0.map c2)) a C = (C.filter fun t => t.1 = a ∧ ¬ key C0 t.1 t.2.1).map fun t => (t.2.1, t.2.1) := by
  induction C with
  | nil => rfl
  | cons t l ih =>
    simp only [sm, Bool.and_eq_true, Nat.blt_eq] at h
    have e : (Nat.beq t.1 a && !bt (mk (C0.map c2)) (64*a+t.2.1)) = true ↔ t.1 = a ∧ ¬ key C0 t.1 t.2.1 := by
      rw [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', ← Bool.not_eq_true, key_bt s h.1.1]
      constructor <;> (rintro ⟨rfl, x⟩; exact ⟨rfl, x⟩)
    by_cases c : t.1 = a ∧ ¬ key C0 t.1 t.2.1
    · rw [kB, e.2 c, List.filter_cons_of_pos (by simpa using c), ih h.2]; rfl
    · rw [kB, Bool.eq_false_iff.2 (fun x => c (e.1 x)), List.filter_cons_of_neg (by simpa using c), ih h.2]; rfl

def smk : List (ℕ × ℕ) → Bool
  | [] => true
  | t :: l => (Nat.blt t.1 64 && Nat.blt t.2 64) && smk l
lemma smk_ok (l : List (ℕ × ℕ)) (h : smk l = true) : ∀ t ∈ l, t.1 < 64 ∧ t.2 < 64 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [smk, Bool.and_eq_true, Nat.blt_eq] at h
    exact List.forall_mem_cons.2 ⟨h.1, ih h.2⟩
/-- Every corner at `a` has its second entry in the set `M`. -/
def allA (M a : ℕ) : List Cor → Bool
  | [] => true
  | t :: l => (!Nat.beq t.1 a || bt M t.2.1) && allA M a l
lemma allA_ok (M a : ℕ) (C : List Cor) (h : allA M a C = true) : ∀ t ∈ C, t.1 = a → bt M t.2.1 = true := by
  induction C with
  | nil => simp
  | cons t l ih =>
    simp only [allA, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at h
    exact List.forall_mem_cons.2 ⟨fun e => h.1.resolve_left (fun n => n e), ih h.2⟩
def finB (A0 A1 B1 : ℕ) (C0 C1 : List Cor) (a : ℕ) (K : List (ℕ × ℕ)) (os : List Op) : Bool :=
  match run K os with
  | none => false
  | some K' => smk K' && (K'.all (fun k => bt B1 (64*(64*a+k.1)+k.2) || (Nat.beq k.1 k.2 && (!bt A1 (64*a+k.1) && bt A0 (64*a+k.1)))) &&
      fc (mk (K'.map Prod.fst)) fun M => allA M a C0 && allA M a C1)

theorem fin_of {N : ℕ} {C0 C1 : List Cor} {W : ℕ → List (ℕ × ℕ)} {os : ℕ → List Op}
    (h : ((sm C0 && sm C1) && fc (mk (C0.map c2)) fun A0 => fc (mk (C1.map c2)) fun A1 => fc (mk (C1.map c3)) fun B1 =>
      (List.range N).all fun a => finB A0 A1 B1 C0 C1 a (RW (W a) (kA a C0 ++ kB A0 a C1)) (os a)) = true) :
    ∀ a < N, fin C0 C1 a (RW (W a) (K0 C0 C1 a)) (os a) := by
  simp only [fc_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨s0, s1⟩, h⟩ := h
  intro a ha
  have q := h a ha
  rw [kA_eq, kB_eq s0 a C1 s1] at q
  unfold finB at q
  unfold fin K0
  generalize run _ (os a) = r at q ⊢
  cases r with
  | none => exact absurd q (by simp)
  | some K' =>
    simp only [fc_eq, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true', ← Bool.not_eq_true] at q
    obtain ⟨s, q1, q2, q3⟩ := q
    refine ⟨fun k m => ?_, fun t m e => (bt_mk _ _).1 (allA_ok _ _ _ q2 t m e), fun t m e => (bt_mk _ _).1 (allA_ok _ _ _ q3 t m e)⟩
    have b := smk_ok K' s k m
    have := q1 k m
    rwa [mem_bt s1 b.1 b.2, key_bt s1 b.1, key_bt s0 b.1] at this

end C7
end

section
open Equiv
namespace C3.P3
open C7

set_option maxHeartbeats 4000000 in
private lemma iffA {G D N A : Prop} (n : ¬ N) (d : ¬ D) (h : G ↔ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
set_option maxHeartbeats 4000000 in
private lemma iffN {G D N A : Prop} (n : N) (h : A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
set_option maxHeartbeats 4000000 in
private lemma iffD {G D N A : Prop} (d : D) (n : ¬ N) (h : ¬ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto

def L (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 3*q+3
  | 2 => 3*q+5
  | 3 => 9*q+7
  | 4 => 18*q+16
  | 5 => 18*q+22
  | 6 => 18*q+23
  | 7 => 24*q+18
  | 8 => 24*q+20
  | 9 => 24*q+27
  | 10 => 24*q+28
  | 11 => 30*q+22
  | 12 => 30*q+25
  | 13 => 30*q+26
  | 14 => 30*q+28
  | 15 => 30*q+30
  | 16 => 30*q+31
  | 17 => 36*q+33
  | 18 => 36*q+34
  | 19 => 36*q+35
  | 20 => 36*q+36
  | _ => 0

def T0 : List Cor := [(0, 3, 19), (0, 8, 18), (0, 20, 3), (1, 13, 15), (1, 16, 13), (1, 18, 3), (2, 3, 20), (2, 8, 9), (2, 10, 8), (3, 4, 8), (3, 8, 12), (3, 18, 13), (4, 7, 12), (4, 12, 14), (5, 7, 14), (6, 14, 7), (7, 8, 20), (7, 11, 17), (7, 18, 11), (8, 11, 20)]
def T1 : List Cor := [(0, 3, 18), (0, 8, 3), (0, 20, 19), (1, 13, 3), (1, 16, 15), (1, 18, 13), (2, 3, 8), (2, 8, 20), (2, 10, 9), (3, 4, 12), (3, 19, 20), (3, 20, 18), (4, 7, 14), (4, 8, 12), (5, 6, 14), (5, 7, 6), (7, 8, 11), (7, 11, 20), (7, 12, 14), (7, 18, 17), (8, 9, 10), (8, 18, 20), (11, 17, 18), (13, 15, 16)]
def nh : List (ℕ × ℕ) := [(5, 6), (9, 10), (15, 16), (17, 18), (18, 20), (19, 20)]
def dh : List (ℕ × ℕ) := []
def new := nh ++ nh.map Prod.swap
def del := dh ++ dh.map Prod.swap

def os : ℕ → List Op
  | 0 => [(true, 20, 3, 19), (false, 8, 3, 18)]
  | 1 => [(true, 16, 13, 15), (false, 18, 13, 3)]
  | 2 => [(true, 10, 8, 9), (false, 3, 8, 20)]
  | 3 => [(true, 19, 0, 20), (true, 4, 8, 12), (true, 1, 18, 13), (false, 20, 18, 2), (false, 18, 0, 2), (false, 0, 8, 2)]
  | 4 => [(true, 7, 12, 14), (false, 8, 12, 3)]
  | 5 => [(false, 7, 6, 14)]
  | 6 => [(false, 14, 5, 7)]
  | 7 => [(true, 18, 11, 17), (true, 6, 14, 5), (false, 8, 11, 20), (false, 12, 14, 4)]
  | 8 => [(true, 9, 2, 10), (true, 12, 3, 4), (true, 11, 20, 7), (false, 18, 20, 0), (false, 20, 2, 0), (false, 2, 3, 0)]
  | 9 => [(false, 2, 10, 8)]
  | 10 => [(false, 8, 9, 2)]
  | 11 => [(true, 17, 7, 18), (false, 20, 7, 8)]
  | 12 => [(true, 14, 4, 7), (false, 3, 4, 8)]
  | 13 => [(true, 15, 1, 16), (false, 3, 1, 18)]
  | 14 => [(true, 5, 7, 6), (false, 4, 7, 12)]
  | 15 => [(false, 1, 16, 13)]
  | 16 => [(false, 13, 15, 1)]
  | 17 => [(false, 7, 18, 11)]
  | 18 => [(true, 13, 3, 1), (false, 0, 3, 8), (false, 3, 20, 8), (false, 11, 17, 7)]
  | 19 => [(false, 0, 20, 3)]
  | 20 => [(true, 7, 8, 11), (false, 2, 8, 3), (false, 8, 18, 3), (false, 3, 19, 0)]
  | _ => []

set_option maxHeartbeats 4000000 in
theorem ck : Chk 21 (rots T0) (rots T1) new del := chk_of (by decide +kernel)

def W : ℕ → List (ℕ × ℕ)

  | _ => []

set_option maxHeartbeats 4000000 in
theorem fc : ∀ a < 21, fin (rots T0) (rots T1) a (RW (W a) (K0 (rots T0) (rots T1) a)) (os a) := fin_of (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma o0 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (0) (9*q+7) = 36*q+35 := by
  have h : ph q 0 (9*q+7) = 36*q+35 := by
      have h := (l48 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o1 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (0) (24*q+20) = 36*q+34 := by
  have h : ph q 0 (24*q+20) = 36*q+34 := by
      have h := (l45 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o2 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (0) (36*q+36) = 9*q+7 := by
  have h : ph q 0 (36*q+36) = 9*q+7 := by
      have h := (l52 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o3 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (3*q+3) (30*q+26) = 30*q+30 := by
  have h : ph q 0 (27*q+23) = 27*q+27 := by
      have h := (l0 q (by omega) 0 (by omega) (0) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o4 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (3*q+3) (30*q+31) = 30*q+26 := by
  have h : ph q 0 (27*q+28) = 27*q+23 := by
      have h := (l1 q (by omega) 0 (by omega) (0) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o5 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (3*q+3) (36*q+34) = 9*q+7 := by
  have h : ph q 0 (36*q+34) = 6*q+4 := by
      have h := (l46 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o6 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (3*q+5) (9*q+7) = 36*q+36 := by
  have h : ph q 2 (6*q+2) = 36*q+36 := by
      have h := (l53 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o7 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (3*q+5) (24*q+20) = 24*q+27 := by
  have h : ph q 2 (21*q+15) = 21*q+22 := by
      have h := (l3 q (by omega) 2 (by omega) (1) (by omega)).2.2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o8 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (3*q+5) (24*q+28) = 24*q+20 := by
  have h : ph q 2 (21*q+23) = 21*q+15 := by
      have h := (l2 q (by omega) 2 (by omega) (2) (by omega)).2.2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o9 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (9*q+7) (18*q+16) = 24*q+20 := by
  have h : ph q 1 (9*q+9) = 15*q+13 := by
      have h := (l35 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o10 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (9*q+7) (24*q+20) = 30*q+25 := by
  have h : ph q 1 (15*q+13) = 21*q+18 := by
      have h := (l20 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o11 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (9*q+7) (36*q+34) = 30*q+26 := by
  have h : ph q 1 (36*q+34) = 21*q+19 := by
      have h := (l47 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o12 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (18*q+16) (24*q+18) = 30*q+25 := by
  have h : ph q 1 (6*q+2) = 12*q+9 := by
      have h := (l5 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o13 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (18*q+16) (30*q+25) = 30*q+28 := by
  have h : ph q 1 (12*q+9) = 12*q+12 := by
      have h := (l9 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o14 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (18*q+22) (24*q+18) = 30*q+28 := by
  have h : ph q 1 (6*q-4) = 12*q+6 := by
      have h := (l0 q (by omega) 1 (by omega) (3*q-4) (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o15 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (18*q+23) (30*q+28) = 24*q+18 := by
  have h : ph q 2 (12*q+5) = 6*q-5 := by
      have h := (l1 q (by omega) 2 (by omega) (3*q-5) (by omega)).2.1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o16 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (24*q+18) (24*q+20) = 36*q+36 := by
  have h : ph q 0 (2) = 36*q+36 := by
      have h := (l51 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o17 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (24*q+18) (30*q+22) = 36*q+33 := by
  have h : ph q 0 (6*q+4) = 36*q+33 := by
      have h := (l42 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o18 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (24*q+18) (36*q+34) = 30*q+22 := by
  have h : ph q 0 (36*q+34) = 6*q+4 := by
      have h := (l46 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o19 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (24*q+20) (30*q+22) = 36*q+36 := by
  have h : ph q 2 (6*q+2) = 36*q+36 := by
      have h := (l53 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem hold (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : ∀ t ∈ T0, fB (36*q+33) (ph q) (D q) (L q t.1) (L q t.2.1) = L q t.2.2 :=
  List.forall_mem_cons.2 ⟨o0 q hq B,
  List.forall_mem_cons.2 ⟨o1 q hq B,
  List.forall_mem_cons.2 ⟨o2 q hq B,
  List.forall_mem_cons.2 ⟨o3 q hq B,
  List.forall_mem_cons.2 ⟨o4 q hq B,
  List.forall_mem_cons.2 ⟨o5 q hq B,
  List.forall_mem_cons.2 ⟨o6 q hq B,
  List.forall_mem_cons.2 ⟨o7 q hq B,
  List.forall_mem_cons.2 ⟨o8 q hq B,
  List.forall_mem_cons.2 ⟨o9 q hq B,
  List.forall_mem_cons.2 ⟨o10 q hq B,
  List.forall_mem_cons.2 ⟨o11 q hq B,
  List.forall_mem_cons.2 ⟨o12 q hq B,
  List.forall_mem_cons.2 ⟨o13 q hq B,
  List.forall_mem_cons.2 ⟨o14 q hq B,
  List.forall_mem_cons.2 ⟨o15 q hq B,
  List.forall_mem_cons.2 ⟨o16 q hq B,
  List.forall_mem_cons.2 ⟨o17 q hq B,
  List.forall_mem_cons.2 ⟨o18 q hq B,
  List.forall_mem_cons.2 ⟨o19 q hq B,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem hnew (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ new, ¬ GB (36*q+33) (L q p.1) (L q p.2) := nGB2 <|
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (18*q+22) (18*q+23) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (24*q+27) (24*q+28) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (30*q+30) (30*q+31) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (36*q+33) (36*q+34) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (36*q+34) (36*q+36) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (36*q+35) (36*q+36) by unfold GB; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem hL (q : ℕ) (hq : 5 ≤ q) : ∀ i, i + 1 < 21 → L q i < L q (i+1) := by
  intro i hi
  have : i < 20 := by omega
  interval_cases i
  · show 0 < 3*q+3; omega
  · show 3*q+3 < 3*q+5; omega
  · show 3*q+5 < 9*q+7; omega
  · show 9*q+7 < 18*q+16; omega
  · show 18*q+16 < 18*q+22; omega
  · show 18*q+22 < 18*q+23; omega
  · show 18*q+23 < 24*q+18; omega
  · show 24*q+18 < 24*q+20; omega
  · show 24*q+20 < 24*q+27; omega
  · show 24*q+27 < 24*q+28; omega
  · show 24*q+28 < 30*q+22; omega
  · show 30*q+22 < 30*q+25; omega
  · show 30*q+25 < 30*q+26; omega
  · show 30*q+26 < 30*q+28; omega
  · show 30*q+28 < 30*q+30; omega
  · show 30*q+30 < 30*q+31; omega
  · show 30*q+31 < 36*q+33; omega
  · show 36*q+33 < 36*q+34; omega
  · show 36*q+34 < 36*q+35; omega
  · show 36*q+35 < 36*q+36; omega

def pos (q x : ℕ) : ℕ :=
  if x = 36*q+34 then 0
  else if x = 36*q+35 then 1
  else if x = 36*q+33 then 2
  else if x = 36*q+36 then 3
  else if 0 ≤ x ∧ x ≤ 18*q+22 then 4 + (18*q+22 - x)
  else if 30*q+31 ≤ x ∧ x ≤ 36*q+32 then 18*q+27 + (36*q+32 - x)
  else if 24*q+28 ≤ x ∧ x ≤ 30*q+30 then 24*q+29 + (x - (24*q+28))
  else if 18*q+23 ≤ x ∧ x ≤ 24*q+27 then 30*q+32 + (x - (18*q+23))
  else x

/-- The vertex at the place `k` along the paths. -/
def P (q k : ℕ) : ℕ :=
  if k < 1 then 36*q+34
  else if k < 2 then 36*q+35
  else if k < 3 then 36*q+33
  else if k < 4 then 36*q+36
  else if k < 18*q+27 then 18*q+22 - (k - (4))
  else if k < 24*q+29 then 36*q+32 - (k - (18*q+27))
  else if k < 30*q+32 then 24*q+28 + (k - (24*q+29))
  else if k < 36*q+37 then 18*q+23 + (k - (30*q+32))
  else k

set_option maxHeartbeats 4000000 in
lemma pe0 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+34) : pos q x = 0 := by
  unfold pos
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe0 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 0 ≤ k ∧ k < 1) : P q k = 36*q+34 := by
  unfold P
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe1 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+35) : pos q x = 1 := by
  unfold pos
  iterate 1 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe1 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 1 ≤ k ∧ k < 2) : P q k = 36*q+35 := by
  unfold P
  iterate 1 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe2 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+33) : pos q x = 2 := by
  unfold pos
  iterate 2 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe2 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 2 ≤ k ∧ k < 3) : P q k = 36*q+33 := by
  unfold P
  iterate 2 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe3 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+36) : pos q x = 3 := by
  unfold pos
  iterate 3 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe3 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 3 ≤ k ∧ k < 4) : P q k = 36*q+36 := by
  unfold P
  iterate 3 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe4 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 0 ≤ x ∧ x ≤ 18*q+22) : pos q x = 4 + (18*q+22 - x) := by
  unfold pos
  iterate 4 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe4 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 4 ≤ k ∧ k < 18*q+27) : P q k = 18*q+22 - (k - (4)) := by
  unfold P
  iterate 4 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe5 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 30*q+31 ≤ x ∧ x ≤ 36*q+32) : pos q x = 18*q+27 + (36*q+32 - x) := by
  unfold pos
  iterate 5 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe5 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 18*q+27 ≤ k ∧ k < 24*q+29) : P q k = 36*q+32 - (k - (18*q+27)) := by
  unfold P
  iterate 5 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe6 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 24*q+28 ≤ x ∧ x ≤ 30*q+30) : pos q x = 24*q+29 + (x - (24*q+28)) := by
  unfold pos
  iterate 6 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe6 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 24*q+29 ≤ k ∧ k < 30*q+32) : P q k = 24*q+28 + (k - (24*q+29)) := by
  unfold P
  iterate 6 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe7 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 18*q+23 ≤ x ∧ x ≤ 24*q+27) : pos q x = 30*q+32 + (x - (18*q+23)) := by
  unfold pos
  iterate 7 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe7 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 30*q+32 ≤ k ∧ k < 36*q+37) : P q k = 18*q+23 + (k - (30*q+32)) := by
  unfold P
  iterate 7 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma posP (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (hx : x < 36*q+37) : pos q x < 36*q+37 ∧ P q (pos q x) = x := by
  rcases (show (x = 36*q+34) ∨ (x = 36*q+35) ∨ (x = 36*q+33) ∨ (x = 36*q+36) ∨ (0 ≤ x ∧ x ≤ 18*q+22) ∨ (30*q+31 ≤ x ∧ x ≤ 36*q+32) ∨ (24*q+28 ≤ x ∧ x ≤ 30*q+30) ∨ (18*q+23 ≤ x ∧ x ≤ 24*q+27) by omega) with h | h | h | h | h | h | h | h
  · rw [pe0 q hq x h, Pe0 q hq _ (by omega)]; omega
  · rw [pe1 q hq x h, Pe1 q hq _ (by omega)]; omega
  · rw [pe2 q hq x h, Pe2 q hq _ (by omega)]; omega
  · rw [pe3 q hq x h, Pe3 q hq _ (by omega)]; omega
  · rw [pe4 q hq x h, Pe4 q hq _ (by omega)]; omega
  · rw [pe5 q hq x h, Pe5 q hq _ (by omega)]; omega
  · rw [pe6 q hq x h, Pe6 q hq _ (by omega)]; omega
  · rw [pe7 q hq x h, Pe7 q hq _ (by omega)]; omega

def J (q : ℕ) : List (ℕ × ℕ) := [(36*q+34, 36*q+35), (36*q+35, 36*q+33), (36*q+33, 36*q+36), (0, 36*q+32)]

set_option maxHeartbeats 4000000 in
lemma hN (q : ℕ) (hq : 5 ≤ q) : ∀ k, k+1 < 36*q+37 → k ≠ 3 → k ≠ 24*q+28 → k ≠ 30*q+31 →
    P q (k+1) = P q k + 1 ∧ P q k + 1 < 36*q+33 ∨ P q k = P q (k+1) + 1 ∧ P q k < 36*q+33 ∨ (P q k, P q (k+1)) ∈ J q := by
  intro k h1 h2 h3 h4
  rcases (show (4 ≤ k ∧ k+1 < 18*q+27) ∨ (18*q+27 ≤ k ∧ k+1 < 24*q+29) ∨ (24*q+29 ≤ k ∧ k+1 < 30*q+32) ∨ (30*q+32 ≤ k ∧ k+1 < 36*q+37) ∨ k+1 = 1 ∨ k+1 = 2 ∨ k+1 = 3 ∨ k+1 = 18*q+27 by omega) with h | h | h | h | h | h | h | h
  · rw [Pe4 q hq k (by omega), Pe4 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe5 q hq k (by omega), Pe5 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe6 q hq k (by omega), Pe6 q hq (k+1) (by omega)]; left; omega
  · rw [Pe7 q hq k (by omega), Pe7 q hq (k+1) (by omega)]; left; omega
  · rw [(Pe0 q hq k (by omega)).trans (show _ = 36*q+34 by omega), (Pe1 q hq (k+1) (by omega)).trans (show _ = 36*q+35 by omega)]; right; right; exact .head _
  · rw [(Pe1 q hq k (by omega)).trans (show _ = 36*q+35 by omega), (Pe2 q hq (k+1) (by omega)).trans (show _ = 36*q+33 by omega)]; right; right; exact .tail _ (.head _)
  · rw [(Pe2 q hq k (by omega)).trans (show _ = 36*q+33 by omega), (Pe3 q hq (k+1) (by omega)).trans (show _ = 36*q+36 by omega)]; right; right; exact .tail _ (.tail _ (.head _))
  · rw [(Pe4 q hq k (by omega)).trans (show _ = 0 by omega), (Pe5 q hq (k+1) (by omega)).trans (show _ = 36*q+32 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.head _)))

set_option maxHeartbeats 4000000 in
lemma hJ (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ J q, GB (36*q+33) p.1 p.2 → Pr (L q) dh p.1 p.2 :=
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+33) (36*q+34) (36*q+35) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+33) (36*q+35) (36*q+33) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+33) (36*q+33) (36*q+36) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+33) (0) (36*q+32) from g) (by unfold GB; omega),
  List.forall_mem_nil _⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
lemma h1 (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ nh, Br (3) (24*q+28) (30*q+31) (pos q (L q p.1)) (pos q (L q p.2)) :=
  List.forall_mem_cons.2 ⟨show Br (3) (24*q+28) (30*q+31) (pos q (18*q+22)) (pos q (18*q+23)) by rw [pe4 q hq (18*q+22) (by omega), pe7 q hq (18*q+23) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3) (24*q+28) (30*q+31) (pos q (24*q+27)) (pos q (24*q+28)) by rw [pe7 q hq (24*q+27) (by omega), pe6 q hq (24*q+28) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3) (24*q+28) (30*q+31) (pos q (30*q+30)) (pos q (30*q+31)) by rw [pe6 q hq (30*q+30) (by omega), pe5 q hq (30*q+31) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3) (24*q+28) (30*q+31) (pos q (36*q+33)) (pos q (36*q+34)) by rw [pe2 q hq (36*q+33) (by omega), pe0 q hq (36*q+34) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3) (24*q+28) (30*q+31) (pos q (36*q+34)) (pos q (36*q+36)) by rw [pe0 q hq (36*q+34) (by omega), pe3 q hq (36*q+36) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3) (24*q+28) (30*q+31) (pos q (36*q+35)) (pos q (36*q+36)) by rw [pe1 q hq (36*q+35) (by omega), pe3 q hq (36*q+36) (by omega)]; unfold Br; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
lemma h0 (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ dh, ¬ Br (3) (24*q+28) (30*q+31) (pos q (L q p.1)) (pos q (L q p.2)) :=
  
  List.forall_mem_nil _

set_option maxHeartbeats 4000000 in
lemma hR (q : ℕ) (hq : 5 ≤ q) : ∀ v, v+1 < 36*q+33 → ¬ Br (3) (24*q+28) (30*q+31) (pos q v) (pos q (v+1)) ∨ Pr (L q) nh v (v+1) := by
  intro v hv
  rcases (show (0 ≤ v ∧ v < 18*q+22) ∨ v = 18*q+22 ∨ (18*q+23 ≤ v ∧ v < 24*q+27) ∨ v = 24*q+27 ∨ (24*q+28 ≤ v ∧ v < 30*q+30) ∨ v = 30*q+30 ∨ (30*q+31 ≤ v ∧ v < 36*q+32) by omega) with h | h | h | h | h | h | h
  · left; rw [pe4 q hq v (by omega), pe4 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(5, 6), by decide, Or.inl ⟨show 18*q+22 = 18*q+22 by omega, show 18*q+22+1 = 18*q+23 by omega⟩⟩
  · left; rw [pe7 q hq v (by omega), pe7 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(9, 10), by decide, Or.inl ⟨show 24*q+27 = 24*q+27 by omega, show 24*q+27+1 = 24*q+28 by omega⟩⟩
  · left; rw [pe6 q hq v (by omega), pe6 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(15, 16), by decide, Or.inl ⟨show 30*q+30 = 30*q+30 by omega, show 30*q+30+1 = 30*q+31 by omega⟩⟩
  · left; rw [pe5 q hq v (by omega), pe5 q hq (v+1) (by omega)]; unfold Br; omega

set_option maxHeartbeats 4000000 in
lemma hX (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ Xs (36*q+33), ¬ Br (3) (24*q+28) (30*q+31) (pos q p.1) (pos q p.2) ∨ Pr (L q) nh p.1 p.2 :=
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (3) (24*q+28) (30*q+31) (pos q (0)) (pos q (36*q+32)) by rw [pe4 q hq (0) (by omega), pe5 q hq (36*q+32) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(17, 18), by decide, Or.inl ⟨show 36*q+33 = 36*q+33 by omega, show 36*q+34 = 36*q+34 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (3) (24*q+28) (30*q+31) (pos q (36*q+33)) (pos q (36*q+35)) by rw [pe2 q hq (36*q+33) (by omega), pe1 q hq (36*q+35) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (3) (24*q+28) (30*q+31) (pos q (36*q+33)) (pos q (36*q+36)) by rw [pe2 q hq (36*q+33) (by omega), pe3 q hq (36*q+36) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (3) (24*q+28) (30*q+31) (pos q (36*q+34)) (pos q (36*q+35)) by rw [pe0 q hq (36*q+34) (by omega), pe1 q hq (36*q+35) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(18, 20), by decide, Or.inl ⟨show 36*q+34 = 36*q+34 by omega, show 36*q+36 = 36*q+36 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(19, 20), by decide, Or.inl ⟨show 36*q+35 = 36*q+35 by omega, show 36*q+36 = 36*q+36 by omega⟩⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
lemma pos_inj (q : ℕ) (hq : 5 ≤ q) : ∀ v < 36*q+37, ∀ u < 36*q+37, pos q v = pos q u → v = u := by
  intro v hv u hu e
  rw [← (posP q hq v hv).2, e, (posP q hq u hu).2]

set_option maxHeartbeats 4000000 in
theorem result (q : ℕ) (hq : 5 ≤ q) : ∃ τ : Fin (36*q+33+4) → Perm (Fin (36*q+33+4)),
    TriRot (fun i j => Br (3) (24*q+28) (30*q+31) i.val j.val) τ := by
  have B := bas q hq
  refine asm B 21 (L q) (by omega) (hL q hq) (show 36*q+36 < 36*q+33 + 4 by omega) T0 T1 new del ck (hold q hq B) (hnew q hq)
    W ?_ os fc (pos q) (fun v hv => (posP q hq v hv).1) (pos_inj q hq) _ _ _
    (adj_of (L q) (pos q) (P q) nh dh (J q) (Xs (36*q+33)) (by omega) (fun v hv => (posP q hq v hv).1) (fun v hv => (posP q hq v hv).2) (hN q hq) (hJ q hq) (h1 q hq) (h0 q hq)
      (hR q hq) (hX q hq) (.head _) (Xs2 _))
  intro a ha
  left; exact (show ∀ a < 21, W a = [] by decide) a ha 

end C3.P3
end

section
open Equiv
namespace C7

lemma Br_symm {b1 b2 b3 v u : ℕ} (h : Br b1 b2 b3 v u) : Br b1 b2 b3 u v := by unfold Br at *; omega

def nxt {n : ℕ} (l : List (Fin n)) (u : Fin n) : Fin n := l.getD ((l.idxOf u + 1) % l.length) u

theorem formPerm_nxt {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) (u : Fin n) (hu : u ∈ l) :
    l.formPerm u = nxt l u := by
  have hi := List.idxOf_lt_length_of_mem hu
  have h := List.formPerm_apply_getElem l hl (l.idxOf u) hi
  rw [List.getElem_idxOf] at h
  rw [h, nxt, List.getD_eq_getElem]

theorem triRot_of_table (n b1 b2 b3 : ℕ) (T : Fin n → List (Fin n))
    (nd : ∀ v, (T v).Nodup ∧ 2 ≤ (T v).length)
    (mem : ∀ v u, u ∈ T v ↔ Br b1 b2 b3 v.val u.val)
    (tri : ∀ v, ∀ u ∈ T v, nxt (T (nxt (T v) u)) v = u) :
    TriRot (fun i j : Fin n => Br b1 b2 b3 i.val j.val) (fun v => (T v).formPerm) := by
  have hs : ∀ v u, (T v).formPerm u ≠ u ↔ u ∈ T v := by
    intro v u
    rw [← Equiv.Perm.mem_support, List.support_formPerm_of_nodup _ (nd v).1, List.mem_toFinset]
    intro x hx
    have := (nd v).2
    simp [hx] at this
  refine ⟨fun v => List.isCycle_formPerm (nd v).1 (nd v).2, fun v u => ?_, fun u v h => ?_⟩
  · rw [hs, mem]
  · have hu : u ∈ T v := (mem v u).2 (Br_symm h)
    have hw : nxt (T v) u ∈ T v := by
      rw [← formPerm_nxt _ (nd v).1 _ hu]
      exact (hs v _).1 (fun e => (hs v u).2 hu ((T v).formPerm.injective e))
    have hv : v ∈ T (nxt (T v) u) := by
      rw [mem] at hw ⊢; exact Br_symm hw
    show (T ((T v).formPerm u)).formPerm v = u
    rw [formPerm_nxt _ (nd v).1 _ hu, formPerm_nxt _ (nd _).1 _ hv]
    exact tri v u hu

/-! Checks on tables of natural numbers, cheap for the kernel. -/
def ix (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => bif Nat.beq a k then 0 else ix k l + 1
def nodB : List ℕ → Bool
  | [] => true
  | a :: l => l.all (fun b => !Nat.beq a b) && nodB l
def adB (b1 b2 b3 v u : ℕ) : Bool := !Nat.beq v u && ((!Nat.beq (v+1) u || (Nat.beq v b1 || (Nat.beq v b2 || Nat.beq v b3))) && (!Nat.beq (u+1) v || (Nat.beq u b1 || (Nat.beq u b2 || Nat.beq u b3))))
def nxN (l : List ℕ) (k : ℕ) : ℕ := l.getD ((ix k l + 1) % l.length) k
def rowOK (n b1 b2 b3 : ℕ) (d : List (List ℕ)) (v : ℕ) : Bool :=
  nodB (d.getD v []) && (Nat.ble 2 (d.getD v []).length && ((d.getD v []).all (fun u => Nat.blt u n && adB b1 b2 b3 v u) &&
    (Nat.ble ((List.range n).filter (adB b1 b2 b3 v)).length (d.getD v []).length &&
      (d.getD v []).all (fun u => Nat.beq (nxN (d.getD (nxN (d.getD v []) u) []) v) u))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma nodB_ok (l : List ℕ) (h : nodB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    simp only [nodB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun m => ?_, ih h.2⟩
    have := h.1 a m
    simp at this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma adB_iff (b1 b2 b3 v u : ℕ) : adB b1 b2 b3 v u = true ↔ Br b1 b2 b3 v u := by
  unfold Br
  simp only [adB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma ix_map (n : ℕ) [NeZero n] (k : ℕ) (hk : k < n) (l : List ℕ) (hl : ∀ x ∈ l, x < n) :
    (l.map (Fin.ofNat n)).idxOf (Fin.ofNat n k) = ix k l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    rw [List.map_cons, List.idxOf_cons, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)), ix]
    by_cases c : a = k
    · subst c; simp
    · have h1 : Fin.ofNat n a ≠ Fin.ofNat n k := by
        intro e
        have := congrArg Fin.val e
        simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk] at this
        exact c this
      have h2 : Nat.beq a k = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; exact c
      rw [h2, beq_eq_false_iff_ne.2 h1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma nxt_map (n : ℕ) [NeZero n] (k : ℕ) (hk : k < n) (l : List ℕ) (hl : ∀ x ∈ l, x < n) :
    nxt (l.map (Fin.ofNat n)) (Fin.ofNat n k) = Fin.ofNat n (nxN l k) := by
  unfold nxt nxN
  rw [ix_map n k hk l hl, List.length_map, List.getD_map]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A table of numbers all of whose rows pass `rowOK` is a triangular rotation of the path complement. -/
theorem table_nat (n b1 b2 b3 : ℕ) [NeZero n] (d : List (List ℕ)) (h : ∀ v < n, rowOK n b1 b2 b3 d v = true) :
    ∃ τ : Fin n → Perm (Fin n), TriRot (fun i j => Br b1 b2 b3 i.val j.val) τ := by
  have H : ∀ v : Fin n, (d.getD v.val []).Nodup ∧ 2 ≤ (d.getD v.val []).length ∧
      (∀ u ∈ d.getD v.val [], u < n ∧ Br b1 b2 b3 v.val u) ∧
      ((List.range n).filter (adB b1 b2 b3 v)).length ≤ (d.getD v.val []).length ∧
      (∀ u ∈ d.getD v.val [], nxN (d.getD (nxN (d.getD v.val []) u) []) v.val = u) := by
    intro v
    have := h v.val v.isLt
    simp only [rowOK, Bool.and_eq_true, List.all_eq_true, adB_iff, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at this
    exact ⟨nodB_ok _ this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
  have val : ∀ k < n, (Fin.ofNat n k).val = k := fun k hk => Nat.mod_eq_of_lt hk
  have mm : ∀ v u : Fin n, u ∈ (d.getD v.val []).map (Fin.ofNat n) ↔ u.val ∈ d.getD v.val [] := by
    intro v u
    rw [List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩; rw [val k ((H v).2.2.1 k hk).1]; exact hk
    · intro hu; exact ⟨u.val, hu, Fin.ext (val _ u.isLt)⟩
  refine ⟨_, triRot_of_table n b1 b2 b3 (fun v => (d.getD v.val []).map (Fin.ofNat n)) ?_ ?_ ?_⟩
  · intro v
    refine ⟨List.Nodup.map_on ?_ (H v).1, by rw [List.length_map]; exact (H v).2.1⟩
    intro x hx y hy e
    have := congrArg Fin.val e
    rwa [val x ((H v).2.2.1 x hx).1, val y ((H v).2.2.1 y hy).1] at this
  · intro v u
    rw [mm]
    constructor
    · intro hu
      exact ((H v).2.2.1 _ hu).2
    · intro a
      have s : d.getD v.val [] ⊆ (List.range n).filter (adB b1 b2 b3 v) := by
        intro x hx
        rw [List.mem_filter, List.mem_range, adB_iff]
        exact (H v).2.2.1 x hx
      have p := (List.Nodup.subperm (H v).1 s).perm_of_length_le (H v).2.2.2.1
      rw [p.mem_iff, List.mem_filter, List.mem_range, adB_iff]
      exact ⟨u.isLt, a⟩
  · intro v u hu
    have hu' := (mm v u).1 hu
    have e : u = Fin.ofNat n u.val := Fin.ext (val _ u.isLt).symm
    have ev : v = Fin.ofNat n v.val := Fin.ext (val _ v.isLt).symm
    have b := fun x hx => ((H v).2.2.1 x hx).1
    have w : nxN (d.getD v.val []) u.val < n := by
      have pos : 0 < (d.getD v.val []).length := by have := (H v).2.1; omega
      unfold nxN
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ pos)]
      exact b _ (List.getElem_mem _)
    show nxt ((d.getD (nxt ((d.getD v.val []).map (Fin.ofNat n)) u).val []).map (Fin.ofNat n)) v = u
    have e1 : nxt ((d.getD v.val []).map (Fin.ofNat n)) u = Fin.ofNat n (nxN (d.getD v.val []) u.val) := by
      conv_lhs => rw [e]
      exact nxt_map n _ u.isLt _ b
    rw [e1, val _ w]
    have b2 := fun x hx => ((H ⟨_, w⟩).2.2.1 x hx).1
    have nm := nxt_map n _ v.isLt _ b2
    rw [← ev] at nm
    refine nm.trans (Eq.trans (congrArg (Fin.ofNat n) ?_) e.symm)
    exact (H v).2.2.2.2 _ hu'

end C7
end

section
open Equiv
namespace C7

/-! Fixed sizes: the kernel builds the whole table from the triangles of the base drawing (one per orbit), the arcs of the
four paths and the triangles of the patch, and checks it. A row is one number, the vertex after `u` is its digit `u` in base 256. -/
def dig (R u : ℕ) : ℕ := Nat.mod (Nat.shiftRight R (Nat.mul 8 u)) 256
/-- Row `w`; `G` holds the rows in groups of 16. -/
def gr (G : List ℕ) (w : ℕ) : ℕ := Nat.mod (Nat.shiftRight (List.rec (fun _ => 0) (fun a _ ih k => Nat.rec a (fun k _ => ih k) k) G (Nat.div w 16)) (Nat.mul 2048 (Nat.mod w 16))) (Nat.pow 2 2048)
/-- The neighbours of `v` as a set of bits, and their number. -/
def nb (n b1 b2 b3 v : ℕ) : ℕ := (2^n-1) ^^^ ((1 <<< v) ^^^ ((bif Nat.beq v b1 || (Nat.beq v b2 || (Nat.beq v b3 || Nat.ble n (v+1))) then 0 else 1 <<< (v+1)) ^^^
  (bif Nat.beq v 0 || (Nat.beq v (b1+1) || (Nat.beq v (b2+1) || Nat.beq v (b3+1))) then 0 else 1 <<< (v-1))))
def dn (n b1 b2 b3 v : ℕ) : ℕ := n - 1 - (bif Nat.beq v b1 || (Nat.beq v b2 || (Nat.beq v b3 || Nat.ble n (v+1))) then 0 else 1) -
  (bif Nat.beq v 0 || (Nat.beq v (b1+1) || (Nat.beq v (b2+1) || Nat.beq v (b3+1))) then 0 else 1)
def go (G : List ℕ) (R v s M k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun u a => Nat.beq u s && Nat.beq a M) (fun _ ih u a => Nat.beq (Nat.mod (Nat.shiftRight a u) 2) 0 && fc (dig R u) fun w =>
      Nat.beq (dig (gr G w) v) u && fc (Nat.lor a (Nat.shiftLeft 1 u)) fun a' => ih w a') k
def rowF (n b1 b2 b3 : ℕ) (G : List ℕ) (v : ℕ) : Bool :=
  fc (dn n b1 b2 b3 v) fun d => fc (gr G v) fun R => fc ((v+2)%n) fun s => fc (nb n b1 b2 b3 v) fun M =>
    Nat.ble 2 d && go G R v s M d s 0
def walk (R : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, u => u :: walk R k (dig R u)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma walk_len (R k u : ℕ) : (walk R k u).length = k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => simp [walk, ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma walk_get (R k u i : ℕ) (h : i < k) : (walk R k u).getD i 0 = (dig R)^[i] u := by
  induction k generalizing u i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [walk, Function.iterate_succ_apply] using ih (dig R u) i (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma go_ok (G : List ℕ) (R v s M : ℕ) : ∀ k u a, go G R v s M k u a = true →
    (dig R)^[k] u = s ∧ (walk R k u).Nodup ∧ (∀ x ∈ walk R k u, dig (gr G (dig R x)) v = x ∧ a.testBit x = false) ∧
      ∀ x, M.testBit x = true ↔ a.testBit x = true ∨ x ∈ walk R k u := by
  intro k
  induction k with
  | zero =>
    intro u a h
    have h : (Nat.beq u s && Nat.beq a M) = true := h
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, List.nodup_nil, by simp [walk], by simp [walk]⟩
  | succ k ih =>
    intro u a h
    have h : (Nat.beq ((a >>> u)%2) 0 && fc (dig R u) fun w =>
      Nat.beq (dig (gr G w) v) u && fc (a ||| (1 <<< u)) fun a' => go G R v s M k w a') = true := h
    simp only [fc_eq, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨h3, h4, h5⟩ := h
    obtain ⟨i1, i2, i3, i4⟩ := ih _ _ h5
    have bt : a.testBit u = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, h3]; rfl
    refine ⟨by rw [Function.iterate_succ_apply]; exact i1, List.nodup_cons.2 ⟨fun m => ?_, i2⟩, fun x hx => ?_, fun x => ?_⟩
    · have := (i3 u m).2
      simp [Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow] at this
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨h4, bt⟩
      · refine ⟨(i3 x hx).1, ?_⟩
        have := (i3 x hx).2
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1
    · rw [i4, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
      show _ ↔ _ ∨ x ∈ u :: walk R k (dig R u)
      rw [List.mem_cons, eq_comm (a := u), or_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma nb_ok {n b1 b2 b3 v : ℕ} (hv : v < n) (x : ℕ) : (nb n b1 b2 b3 v).testBit x = true ↔ x < n ∧ Br b1 b2 b3 v x := by
  have e : ∀ (c : Bool) (y : ℕ), (bif c then 0 else 1 <<< y).testBit x = (!c && decide (y = x)) := by
    intro c y; cases c <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]
  have b1' : (Nat.beq v b1 || (Nat.beq v b2 || (Nat.beq v b3 || Nat.ble n (v+1)))) = decide (v = b1 ∨ v = b2 ∨ v = b3 ∨ n ≤ v+1) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, Nat.ble_eq, decide_eq_true_eq]
  have b2' : (Nat.beq v 0 || (Nat.beq v (b1+1) || (Nat.beq v (b2+1) || Nat.beq v (b3+1)))) = decide (v = 0 ∨ v = b1+1 ∨ v = b2+1 ∨ v = b3+1) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, decide_eq_true_eq]
  have f0 : (1 <<< v).testBit x = decide (v = x) := by rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  unfold nb Br
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, f0, e, e, b1', b2']
  by_cases h1 : x < n <;> by_cases h2 : v = x <;> by_cases h3 : v + 1 = x <;> by_cases h4 : v - 1 = x <;>
    by_cases h5 : v = b1 ∨ v = b2 ∨ v = b3 ∨ n ≤ v+1 <;> by_cases h6 : v = 0 ∨ v = b1+1 ∨ v = b2+1 ∨ v = b3+1 <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;> (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;> (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
    (first | rw [decide_eq_true h5] | rw [decide_eq_false h5]) <;> (first | rw [decide_eq_true h6] | rw [decide_eq_false h6]) <;>
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> first | rfl | (exact absurd h (by decide)) | omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A cyclic walk without repeats: the next entry of the list is the digit. -/
lemma nxN_walk {R k s : ℕ} (nd : (walk R k s).Nodup) (cl : (dig R)^[k] s = s) {u : ℕ} (hu : u ∈ walk R k s) :
    nxN (walk R k s) u = dig R u ∧ dig R u ∈ walk R k s := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hk := walk_len R k s
  have g : ∀ j (hj : j < (walk R k s).length), (walk R k s)[j] = (dig R)^[j] s := by
    intro j hj
    rw [← walk_get R k s j (by omega), List.getD_eq_getElem _ _ hj]
  have ixe : ∀ (l : List ℕ) (x : ℕ), ix x l = l.idxOf x := by
    intro l x
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [ix, List.idxOf_cons, ih]
      by_cases c : a = x
      · subst c; simp
      · rw [beq_eq_false_iff_ne.2 c, show Nat.beq a x = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact c]
  have e : nxN (walk R k s) (walk R k s)[i] = dig R (walk R k s)[i] := by
    have p : (i+1) % (walk R k s).length < (walk R k s).length := Nat.mod_lt _ (by omega)
    rw [nxN, ixe, nd.idxOf_getElem, List.getD_eq_getElem _ _ p, g, g, ← Function.iterate_succ_apply' (dig R)]
    by_cases c : i + 1 < k
    · rw [Nat.mod_eq_of_lt (by omega)]
    · have e : i+1 = k := by omega
      rw [show (i+1) % (walk R k s).length = 0 by rw [hk, e, Nat.mod_self], show i.succ = k from e, cl]; rfl
  refine ⟨e, ?_⟩
  rw [← e, nxN, List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
  exact List.getElem_mem _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tableF (n b1 b2 b3 : ℕ) [NeZero n] (G : List ℕ) (h : ∀ v < n, rowF n b1 b2 b3 G v = true) :
    ∃ τ : Fin n → Perm (Fin n), TriRot (fun i j => Br b1 b2 b3 i.val j.val) τ := by
  let w : ℕ → List ℕ := fun v => walk (gr G v) (dn n b1 b2 b3 v) ((v+2)%n)
  let d : List (List ℕ) := (List.range n).map w
  have hd : ∀ v < n, d.getD v [] = w v := by
    intro v hv
    rw [List.getD_eq_getElem _ _ (by simpa [d] using hv)]; simp [d]
  have H : ∀ v < n, 2 ≤ (w v).length ∧ (dig (gr G v))^[dn n b1 b2 b3 v] ((v+2)%n) = (v+2)%n ∧ (w v).Nodup ∧
      (∀ x ∈ w v, dig (gr G (dig (gr G v) x)) v = x) ∧ ∀ x, x ∈ w v ↔ x < n ∧ Br b1 b2 b3 v x := fun v hv => by
    have := h v hv
    simp only [rowF, fc_eq, Bool.and_eq_true, Nat.ble_eq] at this
    obtain ⟨i1, i2, i3, i4⟩ := go_ok _ _ _ _ _ _ _ _ this.2
    refine ⟨by rw [walk_len]; exact this.1, i1, i2, fun x hx => (i3 x hx).1, fun x => ?_⟩
    rw [← nb_ok hv, i4]; simp [w]
  refine table_nat n b1 b2 b3 d fun v hv => ?_
  obtain ⟨a1, a2, a3, a4, a5⟩ := H v hv
  have nbn : ∀ l : List ℕ, l.Nodup → nodB l = true := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hl
      have := List.nodup_cons.1 hl
      simp only [nodB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
      exact ⟨fun b hb e => this.1 (e ▸ hb), ih this.2⟩
  simp only [rowOK, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq]
  rw [hd v hv]
  refine ⟨nbn _ a3, a1, fun u hu => ⟨((a5 u).1 hu).1, (adB_iff _ _ _ _ _).2 ((a5 u).1 hu).2⟩, ?_, fun u hu => ?_⟩
  · refine (List.Nodup.subperm (List.nodup_range.filter _) fun x hx => ?_).length_le
    rw [List.mem_filter, List.mem_range, adB_iff] at hx
    exact (a5 x).2 hx
  · obtain ⟨e, m⟩ := nxN_walk a3 a2 hu
    have wl := (a5 _).1 m
    rw [e, hd _ wl.1]
    obtain ⟨c1, c2, c3, c4, c5⟩ := H _ wl.1
    rw [(nxN_walk c3 c2 ((c5 v).2 ⟨hv, Br_symm wl.2⟩)).1]
    exact a4 u hu

/-! Building `G`. -/
/-- The vertices along the paths, from arcs (first, length, upwards). -/
def arcL : List (ℕ × ℕ × Bool) → List ℕ
  | [] => []
  | (a, k, b) :: l => (List.range k).map (fun i => bif b then a + i else a - i) ++ arcL l
def rot3 : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | [] => []
  | (a, b, c) :: l => (a, b, c) :: (b, c, a) :: (c, a, b) :: rot3 l
def sh (m t x : ℕ) : ℕ := bif Nat.blt x m then (x+t) % m else x
/-- Row of the vertex `x` of the base drawing, renumbered by the digits of `p`: at a ring vertex the pairs of its class
moved by `x` (those with an apex apart, in `D`), at an apex the steps of its list. -/
def bs (m r p x : ℕ) (C D : List (List (ℕ × ℕ))) (E : List (List ℕ)) : ℕ :=
  bif Nat.blt x m then
    Nat.add (List.rec 0 (fun c _ ih => Nat.add ih (Nat.shiftLeft (dig p (Nat.mod (Nat.add x c.2) m)) (Nat.mul 8 (dig p (Nat.mod (Nat.add x c.1) m))))) (C.getD (x%r) []))
      ((D.getD (x%r) []).foldl (fun s c => s + (dig p (sh m x c.2) <<< (8*dig p (sh m x c.1)))) 0)
  else fc' (E.getD (x-m) []) m p
where fc' (l : List ℕ) (m p : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih => Nat.add ih (Nat.shiftLeft (dig p (Nat.mod (Nat.add i (l.getD (Nat.mod i l.length) 0)) m)) (Nat.mul 8 (dig p i)))) m
/-- The corners of the patch at `x` replace the digits of the row. -/
def pt (p x : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → (ℕ → Bool) → Bool
  | [], R, f => f R
  | (a, b, c) :: l, R, f => bif Nat.beq a x then
      fc (R ^^^ ((dig R (dig p b) ^^^ dig p c) <<< (8*dig p b))) fun R' => pt p x l R' f else pt p x l R f
/-- All rows in the order of the paths, grouped by 16. -/
def mkG (m r p : ℕ) (C D : List (List (ℕ × ℕ))) (E : List (List ℕ)) (A : List (ℕ × ℕ × ℕ)) : List ℕ → ℕ → ℕ → List ℕ → (List ℕ → Bool) → Bool
  | [], _, g, G, f => f (G ++ [g])
  | x :: l, i, g, G, f => fc (bs m r p x C D E) fun R0 => pt p x A R0 fun R =>
      bif Nat.beq i 15 then fc (g + (R <<< (2048*15))) fun g' => mkG m r p C D E A l 0 0 (G ++ [g']) f
      else fc (g + (R <<< (2048*i))) fun g' => mkG m r p C D E A l (i+1) g' G f
def inst (m r : ℕ) (arcs : List (ℕ × ℕ × Bool)) (C D : List (List (ℕ × ℕ))) (E : List (List ℕ)) (A : List (ℕ × ℕ × ℕ)) (f : List ℕ → Bool) : Bool :=
  fc ((arcL arcs).zipIdx.foldl (fun s q => s + (q.2 <<< (8*q.1))) 0) fun p => mkG m r p C D E (rot3 A) (arcL arcs) 0 0 [] f

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma pt_ex (p x : ℕ) (l : List (ℕ × ℕ × ℕ)) : ∀ R, ∃ R', ∀ f, pt p x l R f = f R' := by
  induction l with
  | nil => exact fun R => ⟨R, fun f => rfl⟩
  | cons a l ih =>
    intro R; obtain ⟨a, b, c⟩ := a
    unfold pt
    cases Nat.beq a x
    · exact ih R
    · simp only [fc_eq, cond_true]; exact ih _
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma mkG_ex (m r p : ℕ) (C D : List (List (ℕ × ℕ))) (E : List (List ℕ)) (A : List (ℕ × ℕ × ℕ)) (l : List ℕ) : ∀ i g G, ∃ G', ∀ f, mkG m r p C D E A l i g G f = f G' := by
  induction l with
  | nil => exact fun i g G => ⟨G ++ [g], fun f => rfl⟩
  | cons x l ih =>
    intro i g G
    obtain ⟨R, hR⟩ := pt_ex p x A (bs m r p x C D E)
    simp only [mkG, fc_eq, hR]
    cases Nat.beq i 15
    · exact ih _ _ _
    · exact ih _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- One evaluation proves a fixed size. -/
theorem fixed (n b1 b2 b3 m r : ℕ) [NeZero n] (arcs : List (ℕ × ℕ × Bool)) (C D : List (List (ℕ × ℕ))) (E : List (List ℕ)) (A : List (ℕ × ℕ × ℕ))
    (h : inst m r arcs C D E A (fun G => (List.range n).all (rowF n b1 b2 b3 G)) = true) :
    ∃ τ : Fin n → Perm (Fin n), TriRot (fun i j => Br b1 b2 b3 i.val j.val) τ := by
  unfold inst at h
  rw [fc_eq] at h
  obtain ⟨G, hG⟩ := mkG_ex m r _ C D E (rot3 A) (arcL arcs) 0 0 []
  rw [hG] at h
  exact tableF n b1 b2 b3 G fun v hv => List.all_eq_true.1 h v (List.mem_range.2 hv)

/-- Rows given as numbers, grouped by 16. -/
def pk : List ℕ → ℕ → ℕ → List ℕ → (List ℕ → Bool) → Bool
  | [], _, g, G, f => f (G ++ [g])
  | R :: l, i, g, G, f => bif Nat.beq i 15 then fc (g + (R <<< (2048*15))) fun g' => pk l 0 0 (G ++ [g']) f
      else fc (g + (R <<< (2048*i))) fun g' => pk l (i+1) g' G f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma pk_ex (l : List ℕ) : ∀ i g G, ∃ G', ∀ f, pk l i g G f = f G' := by
  induction l with
  | nil => exact fun i g G => ⟨G ++ [g], fun f => rfl⟩
  | cons x l ih =>
    intro i g G
    simp only [pk, fc_eq]
    cases Nat.beq i 15
    · exact ih _ _ _
    · exact ih _ _ _
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A drawing given row by row. -/
theorem rowsN (n b1 b2 b3 : ℕ) [NeZero n] (l : List ℕ) (h : pk l 0 0 [] (fun G => (List.range n).all (rowF n b1 b2 b3 G)) = true) :
    ∃ τ : Fin n → Perm (Fin n), TriRot (fun i j => Br b1 b2 b3 i.val j.val) τ := by
  obtain ⟨G, hG⟩ := pk_ex l 0 0 []
  rw [hG] at h
  exact tableF n b1 b2 b3 G fun v hv => List.all_eq_true.1 h v (List.mem_range.2 hv)

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_37 : ∃ τ : Fin 37 → Perm (Fin 37), TriRot (fun i j => Br 1 21 23 i.val j.val) τ := by
  refine rowsN 37 1 21 23 [0xb0e050d04181b07191f1d101120231702031c222414120a1e09161a130c0f150806210000,0x1b0a0b241e0623100503020c1f0e220d04201d2108071c0f111917181614151a1309120000,0x22060f000904210817070b0e1c1d1018160a010c1f13051b151e20190d1224112300001a14,0x1020120c191405060d1115211d1c1e09170716180e1a0a230f2208010b24001f0000001b13,0xc021c1b070e100d212312130f08182224010b1a1d0a061116171e150009190000001f1420,0x1a1f1d150c031316100a0107091b0d00230f18021224211719081420110b0000001e0e1c22,0x20f1110160d1a0c13090a04171521010818142419001b1e121c220b200000000e1d231f03,0x3160d141011180a0e171f1215091c21011e020b0c22241a000523040000001920131b0f1d,0x161c1e1306120f24220e2123201f01191a0015051b110c0218030d000000140b170a1d1004,0x13141f1e050c1c2316120002010f0e042221190d1a1d11102406000000171b18071520030b,0x1c0706180222041f151620111201000c0519241417211e0810000000031d1a1b0f0e13230d,0x170d031d1c10020e0621230113041f0f18151b161e191420000000000511090712081a2224,0x9181b12131a00170f141c05082304021e1606010a0322000000151f0e101d202421111907,0x1403180f0b1306192402072010051a121b171e0409010000002300110a221f161d1c081521,0x7150c0522210a1201061e14241120130b1a000918000000081d03161b1c04021f10191723,0x519070a111d16091220030b1a14241b00021f08000000211c1504171e012313180c220d06,0x1314171b020b041a0809060e0a15231222050000000318071f0c0d0120211c1e24161d19,0x61e00011a241421231d041503130b160a1c0000002017090207190e0f1f22080d1b050c18,0xa172023240f0d01000b1609051e030806000000141c1d152104181b1f190c101a2207020e,0x1d1a10090116071b11220e0a060d0c0b000000172305151f2018022421031c1e19000f0408,0x4050916181c0c1a200d081d0b0302000000101e221719241b0e11230621120a011f00070f,0x1f1004071d1b20221e0f240802001100000e0d19160b23010a131c0312181721091a0c0605,0xf0001060e0b031807190d2204000010211f1a15021e090513111b1c2423201d0c1214080a,0x200c191a000812020305221f1e0000060f11230e210901131d241007041b180d0b141c0a15,0xe1b1a1c0801170302240f0000061d07200b0a000d041022231421050c1e1312161115091f,0x210816030d1724141f1e000000221b110e04070a0023021d010f13121505100c0620090b1c,0x150b17080a070e000c000000222112031d2304201c1813161f020610140d1e24110f010509,0x1804130b0f0019110000001623070a1f0c1d0903201508142212050610020e1721010d241e,0xd11080414191500000010002102090a1f060f13050c07031a20241e23160b012217180e12,0x8091511230a00000013140d160c052019240e1b011f0b040621070f02000322101817121a,0x19012402150000000900061b07180f1c1105172304081a1214100e2122130d030a160b200c,0x11210a0e0000000f14150c1c00191324030d08070b12040609161d22171a0123020510181b,0x121d0e00000001150b1011031424061e1c0c220f071b1619050d1a021804080900230a1317,0x11200000023090b180417240a10140507080c1d060d1f00031b0f131a15160e1c191e1102,0x1e00000012090805040c18170d1a191d101b0306130220070e011f141c0f0a00150b241611,0x1f030511200818130f0c12070e0910211c1506000b171a011d190a02141b0d041e16,0x219171522130a01051e1b0b081a0d09201f0316181c0400120c1d0e110f1407062110] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_73 : ∃ τ : Fin 73 → Perm (Fin 73), TriRot (fun i j => Br 4 40 48 i.val j.val) τ := by
  refine rowsN 73 4 40 48 [0x143a2f38222c1718081c1d2e1a2b240c0410300a4536353c12093403281b3e3f1f0d3902320e41251144373b330f2d203d400b2a0627231e2613431607421521290547463119480000,0xa1e1f210648472e3113372415110d35162a450903233d304644261841324225051a3e043827072b0f081b12391736284029433a2034223f3c3b1c33142d1d0c2c0b100e192f000000,0x2748233824191c1d370d1a04062e14451517103f2634353c1e392a4629211f422f472d07090e440543412820133b223e3a11082c33162b0b120a0f303d361b400c18313200000025,0x2b2824061b331f432c3d320f111d170827422f22313f182e0d01483b1a4112070e474044261346192a1516091e360a00143c381c0525210b45370c2910392330353a3e20000000342d,0x280613303a452212472c0e05201a4215291424413b2102001c113233483f1b4339172d16343110351909082f182307012b3d402e263e1d0f0d441e0a1f2a460b0c37273600003c2538,0x461100133f403e3c0f342c390a2109424148041b0d3b22021a12331e1c0e452b3a1f4327441d3523031624262a0b472e2d373638250c29172f30013219100815311800003d14202807,0x1f000e0b392b3c152824033a353e20302f180d2e161b113448211910092d26331e040c3f361738292523314613084340022a411d0a221c1a014227372c0f123d3200000047453b4414,0x2d10153a16462a1b0a0e1c264123032b33040f3942112544341f203613280b1e17141909304845380d3e2f3512322731052c3b473f183c433d401d210201372e000000001a2924220c,0x3a193f20370d443e0221482b0e4518271d290b032624060536250c3401383b0016303d0f2f4612322e473c2a41112c42233335431c2817131a14102204312d0000001b0a1e39151f40,0x223e2a0e413011462d20130621184531173f484715382927033607421e16241b0f44333c0c3b1a00122b2e34370214320d281c0510263d1940430b390104000000252c3a1f1d23352f,0x34130411104739272b183a231924381c4407022d282a260f0c37120830333d32362e22461e033f162c1b3e0143421f21452025003115061d172f413b290000000540143c0d1a0e4835,0x1e231c472b2600204643350233311a03343c282912182d083a143f01254004382e48423e412119151d13223d1737393b44322c1f0d2f0f27050630240000000e362a451b0911100716,0x374417271a41383423220f40142d4346121f163311474519023e3c2506213f0a2a3b202910152f1b35043a2c363148051d42322b011c2818031e3d00000030242e002613080e070939,0x262d19244035453d321a311e390a44091c06422b2a01051d1b4121120f483803133c28170b290807233b3f33152f25112c46002216471f372e020000001404184320363410303e3a27,0x382f441b3600140a2e12260c3a1e1647212d40431a17393d0b312a2442191f353306411d2737251c13480407011018152911342c3b30322008000000030902453c3f462b3e28220523,0x4126384804090616073a342d2701352a1a0318192b1f2e29050a14221d3c3345373f213b3944304346170c152f1e2347421c1332080002240000002c3e12312825360b40113d0d201b,0x251d16033428482309323807013f333d3c203b262931431e42050d171f1c3a151a2c00192b2f2a41301213453e2e0827360a21461839400000001b04240244140e472d0b220c350637,0x443927352e0740301e012d1f1c152125230d412c46373f36432a2b312402283e260b38130f143a1a0e22000a291d06090c053d184808000000041719340345421b3332472f3c163b20,0x32431b423e3c282510263b09072c1e1a3a44154027480e4621332423353717050c29143d19000103360d180406453116470802392b0000001f0b3f2d38342e20221c0a2f412a0f1d30,0x360d293c30153d332a350444182741102b341d240102212d0e0b223239262e31080009031742063740383b1a0c433a4807192f0a000000251e162028051f473e112c1c4546231b3f0f,0x113f324133162d213a071e22300e193b403e1f1c36431d0a47343d4602122c28312b04052a2017240135441b0838452910250d0000002623092e420b3c2f061a0f2700033718390c48,0x2f07102625081a44422b303f2d320112054533181e3a0f28272004400e0c002e383117221b2c0d3e240b4806033d352a114700000043363b291d191c2321133402464109391f373c0a,0x2c2e3539270120060430291142072d3c031b05080e1a0c3b45133e3d0b2f31481822370a1d324010471c2a2309243f3326000000430f190246413a143600212b2844341f251e12380d,0x3f150d2931200c1a004721040337022e3d05443b43080b483540451907340601091e30142c2b393c0a1d32410f3e2f130000002622242a0e2d1f3325461c103812282311273a361b42,0x1d12210a0b3e0f24012e02002b2a40201f221038252c4745393d29050d04230e4346161b31084448272f260c3430420000002835033c1e1514361a0911333f3b3a1337071c32062d41,0x130f371d483408320636283b2c0b2f293033233f411609074027051f431e151401101b2a1c3e020a003d454438390000002d120e3a17240d25352b4631223c1147262e0c2021420403,0xc0523142f06182a251636483702130b2e35011540201c1229171f0008451e262407320d430f312d3e0a2b47460000000e413342091d39212838343f443a0322100411303b2c3d273c,0x3c363b1242130a223d48171534432319140b03322d40070c180d10392731473a2f3e2c2016042e28383f0f1100000026250137241d0246080e00453021051f29064133352a44091e2b,0x45311a43260a3408374210334029250119090c44180048222a0f23282e2705113b202f472d3a1e3d0236030000003224040b1f0d3506073c2b17213813463916143e122c3015410e3f,0x301a061019372f17222a390b440034212d262b07090d3a432e0428270c3d083c02350541291633463f42000000141345481f240f3236011b472c253118201103380e1523123b400a3e,0x1535361914213f02440d0a4308130c232600253c3241170620070945381a16374639183305300b2e4200000022012a2b122703343e103a40311b3b3d0f48242c0429282d0e1c2f4711,0xe083c3400021d35391b0719250d303e13321c1422453b41311844263a0943402321242b4706113f00000017160a2e2d380f0503360b103d2c332a1237151a04012f48270c42294628,0x2a160f28323d1e31131d1a3448402b221b46120c242d383e102908350a3603442c183b06150d47000000300b272533043943422f230e0900370111072641173f452e3a023c051c1419,0x18241d25020f3710291f151c17363d2807133104474208402c2d1e1a440148061b34350014050000002743390e0c1103463e0a0b4132303a1626382e2b23193c3f0d2f3b33122a4509,0x3e20030718382900160a462836331117063a4705301d241a0f0c1b3c2f43102c452a2b0e3b00000039341c403141090b371427253d2e081f042d02153f1e26480d0113324235191244,0x72c082b0f31133f432719253e091c34320e2637483c16041e10422f1517300d290144350000000b142839052e3a46362a061d0c11032d38411a002040473d02183b1f211b0a453312,0x391f403e051a270b48312b372f22290f01300642044400180708381c1710141d3c0e03000000324734260a161915281241131b2021352e2c0c112d45090d3b2a33023f1e3646433d3a,0x271c0a3b032a461d30060b12090f31333f2b2e23371e28423e384302471f190c35050000003d15451b3c360e3a184010340d0444171141394808221a2d2c16072f3220140113002921,0x40022c3123050b0e033b010846203c0011163a2139091a2f171c30041b2241420d0000001f360a0f0c2d3837441929071e151845122b3f2835473e4806433213343d2a1d1424332e10,0xb031833093a2e29360f1b350d0c321e2a403e1d213d371508020a431014221200000048423f161f1c05172d2b2c012f20044430073b3446193c240045114131391a0e250638472313,0x333b1e223c18023735442f46241c0504150f0a25380e3014411b0b3f203a0c23000011321a1f3d394500062e2d21103e16070831290d422a4309032612363417132b400148471d192c,0x163d2d0f200426361f00112c1d441b430b1e3f0e3c060a13334715482205000014411a013a2842402f0207243b0930392e453e101946271c3431182325350c3237032112380d2b1708,0x211b3105351f01263c0c000a470810320d3d2c453e0f3616233a1344140000001138064309182702480e1a3f300441253b121e192440032f22392e34280733461d42171c0b202d3715,0xd32421a472233030b04411d0f30282f08122046170a011b2d16310600000002071c13373e45260c3a25193610001e0e3c23093f2738142e243405351544401f3d394329184811213b,0x425023221190e013438443145421f131e2e39123a2f41370a221c000000363d001b460b114729302810090f0526033c332448232a073b35270d15181d1620061a170c3e3f40140843,0x2941141e2a2709451528431622033f1b363907200804131144230000003002461c1d1f0c0e120f2f331905382434211701103a3c42310d3e063d37473b3235400a482b182600250b1a,0x33433171f25233b450b16140c463e0224433c480005042b2600000037110e181d420136121c130d071a21302c2238063f3947290f2a0a441b3240100828271e2009351915313a413d,0x43293437013b320d17450c183f352a41250a093d1412400e00000021333911203e1931083c2d2c06150702422628443a1f1a2b480b160504231c471b22130f00241e38101d36270346,0x61401162d11102819332542023d0b18354708170729461f00001d2b213b1c1a32152e40372a34121e3a2348040d05381b263f3e3c440041202213030a0e2c432724390f45090c3136,0x17381218071d251f213c200e00163748422c110206350000012603133d2e460f1509453a3f431c364130100d472b220c24442a2728291a2d330a2f3e1b3b14390b191e082334054004,0x1c18300c3d10362c2f113c01431f1d0e20272a000200000028420f0b45473909253a0a0722380513443734141a352641031e233b462d48063f15124016172919211b080d2e3e042b24,0x120c3e1f2414211e1b0347272305154009110031000000103f2c462018420a304845023908013b041a0f25223d0616370b0e193644412f073a2a281d353c2b261738292e2d43130d1c,0x232111003b1707191a022a3629042c262825140000001e032246471b400f0d100a12081820391f273d45153a423c0e431c2b06092f370b0c443e16054138481d2d30313f240132132e,0x2e092b2a1c0e24041219422f1e17480718230000000c1b33383b060a110d440b403d1028132503262d4147271405370f1530461a1f3f2c45023a2943203e0001161d3c222108313932,0x9223a0117390d110e2927452e10262c430000003d154221000325382a1d32410b40231e04193c3b2b1446131f473e3f0f020c1234482031180744061c08282f302d2416051b0a1a33,0x5302015122e03472709142a0b39222d0000001a13191f3a24452c0e3125010841321d343d351842100c294340163c46063b260204212b3300282311481b2f1c440a0d17070f3f3e1e,0x3b3c3d020a363105142540171041120000002d300b07234719061a1d3f13270434031e2f2e11430e32182c080d200f1c350901281b1f0c263e46482a42293a332b2122150016442445,0x310e0c3f4629052f33411f1016140000003b430123252a09062b173736070f1921083411481e201d1840273e0a2d121b30224504022c15471324323c001a420d0335443d280b2e1c26,0x354241090d0c0413182d2e21260000000a31460f1d1027251f19021634202f242b43361c001b3711062c123223290b1408030e33401a38222a3f3c011e303e0548453d284407171547,0x42402e08291b2c3820100630000000374817212f4422150b2b43410c1200181c47133f450a07240526320e032846043d09353111391e3e013625141f27190d232a160233342d1a0f1d,0x202a262c1d3216071c2f230000000e0d471a22061b0b3e3f1424361519184034440f3a1f28332d09044635291148000a132139010c454303382b08272e3705251e1242410217301031,0x1a452836131e30480c1500000019060546243427201c442c3b35000f2908374722330723010a143a43110d2b2140021f2f382d1b2e422516390331410e1d2a1226100904173f0b3218,0x83322402c2d352b3800000032120a1d10011a0b0f46030d15283a110524341619360e30453c48173139140007272023431b2e21370944291c0c04022f251e47411f3b42130618262a,0x1b17432f280b1c390000000331260f452c02191305301024163c183a04151d362d23123806410c0809214220001f0d350a481a3d47010e323b27071e2a2e2237461425442b33341129,0x24040b2e1e2315000000451b2a47141f3e1c27282c390d0125320e09030a13210637481a460c1d313b2911023c3334303a2f222d38203542120536443d2b0710000f19431626081817,0x3d37092d150300000023080d052e463f3b28291f0c13192011390147323e1a27300a2a1218101b140b31332502071734001d0f06453a04362148262f43240e441c3c1638352b1e2c22,0x1001250d08000000111e05130648470a0c21323e1c2b2f383d1d27143b46072212242931352e04331603201f3f4415021a003c400e23450930182c3617261b2d19340f393a37282a0b,0x10a07040000000c05461820122f2736221d380d19033c230948373e00062539102d0b2e02402b1e172a3d31453b242c28341413331b4730322135083a3f1c0f15111a2629411f160e,0x192b390000001b090d0512322834040602080e2a10142017131a11303e0b2d3b3f161c153326002c292e403c35030c1d223607411e3d37480a23463a47183827423101240f25212f1f,0xf0b0000001c12143e39244713250716002f3d111f272c26043f40413c233517200c15210d02280108332d19480e2b1e312e30371a051b0a1d2909423206183a3b22032a4310383634,0x20000000e3f2b3a240833381f1b36440f191e162f2e142a32003b29263509133d113c42031a3e18370128210b121c0d270c10072d043134152006173940254123431d480a222c3005,0x3d0c123a2d3b1409293828001131411b1e2e3e2b1c370e160d23443c2f03020f2c210b363422240110252a1d08323f2017300a180507193913334543351f15041a4027264206,0x51c112f3b0f261722411b3808240e0c133a0a2812391d1535071603202d04250d104034092a3c060b18323f3d442131291e0019331442451f2b1a2701363e2330372c2e464302] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_109 : ∃ τ : Fin 109 → Perm (Fin 109), TriRot (fun i j => Br 3 76 91 i.val j.val) τ := by
  refine fixed 109 3 76 91 105 3
    [(106,1,true),(107,1,true),(105,1,true),(108,1,true),(58,59,false),(104,14,false),(76,15,true),(59,17,true)]
    [[(3,17),(4,28),(5,47),(6,29),(7,48),(8,30),(9,49),(10,31),(11,50),(12,32),(13,51),(14,102),(15,68),(17,52),(18,61),(19,91),(20,93),(21,95),(22,97),(23,99),(24,101),(26,71),(27,86),(28,5),(29,7),(30,9),(31,11),(32,13),(33,18),(34,36),(35,60),(36,33),(37,62),(38,92),(39,94),(40,96),(41,98),(42,100),(43,87),(44,70),(45,80),(46,4),(47,6),(48,8),(49,10),(50,12),(51,35),(52,37),(53,90),(54,67),(55,66),(56,65),(57,64),(58,63),(59,78),(60,26),(61,27),(62,44),(63,59),(64,58),(65,57),(66,56),(67,55),(69,103),(70,24),(71,45),(72,3),(73,85),(74,84),(75,83),(76,82),(77,81),(78,34),(79,53),(80,2),(81,46),(82,77),(83,76),(84,75),(85,74),(86,73),(87,15),(88,43),(89,54),(90,72),(91,88),(92,19),(93,38),(94,20),(95,39),(96,21),(97,40),(98,22),(99,41),(100,23),(101,42),(102,69),(103,79)],[(2,71),(3,72),(4,28),(5,47),(6,29),(7,48),(8,30),(9,49),(10,31),(11,50),(12,32),(13,51),(14,33),(15,52),(16,78),(17,3),(18,69),(20,93),(21,95),(22,97),(23,99),(24,101),(25,68),(26,24),(27,43),(28,5),(29,7),(30,9),(31,11),(32,13),(33,36),(34,18),(35,79),(36,54),(37,90),(38,92),(39,94),(40,96),(41,98),(42,100),(43,60),(44,62),(45,88),(46,4),(47,6),(48,8),(49,10),(50,12),(51,87),(52,27),(53,70),(54,67),(55,66),(56,65),(57,64),(58,63),(59,35),(60,17),(62,45),(63,59),(64,58),(65,57),(66,56),(67,55),(68,15),(69,102),(70,46),(71,44),(72,86),(73,85),(74,84),(75,83),(76,82),(77,81),(78,25),(79,26),(81,2),(82,77),(83,76),(84,75),(85,74),(86,73),(87,16),(88,103),(90,53),(91,37),(92,19),(93,38),(94,20),(95,39),(96,21),(97,40),(98,22),(99,41),(100,23),(101,42),(102,14),(103,34)],[(2,90),(3,36),(4,28),(5,47),(6,29),(7,48),(8,30),(9,49),(10,31),(11,50),(12,32),(13,51),(15,17),(17,62),(18,3),(19,46),(20,93),(21,95),(22,97),(23,99),(24,101),(25,70),(26,61),(27,25),(28,5),(29,7),(30,9),(31,11),(32,13),(33,102),(34,60),(35,88),(36,2),(37,52),(38,92),(39,94),(40,96),(41,98),(42,100),(43,80),(45,79),(46,4),(47,6),(48,8),(49,10),(50,12),(51,14),(52,26),(53,68),(54,67),(55,66),(56,65),(57,64),(58,63),(59,24),(60,33),(61,18),(62,89),(63,59),(64,58),(65,57),(66,56),(67,55),(68,54),(69,72),(70,16),(71,69),(72,27),(73,85),(74,84),(75,83),(76,82),(77,81),(78,45),(79,34),(80,53),(81,35),(82,77),(83,76),(84,75),(85,74),(86,73),(87,43),(88,91),(89,71),(90,87),(92,19),(93,38),(94,20),(95,39),(96,21),(97,40),(98,22),(99,41),(100,23),(101,42),(102,15),(103,78)]]
    [[(2,108),(16,105),(25,107),(68,106),(105,89),(106,16),(107,14),(108,25)],[(19,105),(61,107),(80,108),(89,106),(105,89),(106,61),(107,80),(108,91)],[(14,108),(16,105),(44,106),(91,107),(105,86),(106,37),(107,44),(108,103)]]
    [[16,19,16],[68,89,44],[25,61,91],[2,80,14]]
    [(0,25,106),(0,68,25),(0,108,107),(9,86,25),(9,91,90),(9,106,86),(11,25,68),(11,68,108),(11,76,75),(25,52,85),(25,107,108),(25,108,106),(52,66,88),(52,68,85),(58,59,88),(58,66,59),(66,68,82),(66,82,108),(66,85,88),(66,106,105),(68,75,76),(68,106,108),(82,105,106),(86,90,91)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_145 : ∃ τ : Fin 145 → Perm (Fin 145), TriRot (fun i j => Br 3 100 121 i.val j.val) τ := by
  refine fixed 145 3 100 121 141 3
    [(142,1,true),(143,1,true),(141,1,true),(144,1,true),(76,77,false),(140,20,false),(100,21,true),(77,23,true)]
    [[(3,23),(4,37),(5,62),(6,38),(7,63),(8,39),(9,64),(10,40),(11,65),(12,41),(13,66),(14,42),(15,67),(16,43),(17,68),(18,44),(19,69),(20,138),(21,92),(23,70),(24,82),(25,121),(26,123),(27,125),(28,127),(29,129),(30,131),(31,133),(32,135),(33,137),(35,95),(36,116),(37,5),(38,7),(39,9),(40,11),(41,13),(42,15),(43,17),(44,19),(45,24),(46,48),(47,81),(48,45),(49,83),(50,122),(51,124),(52,126),(53,128),(54,130),(55,132),(56,134),(57,136),(58,117),(59,94),(60,107),(61,4),(62,6),(63,8),(64,10),(65,12),(66,14),(67,16),(68,18),(69,47),(70,49),(71,120),(72,91),(73,90),(74,89),(75,88),(76,87),(77,86),(78,85),(79,84),(80,105),(81,35),(82,36),(83,59),(84,80),(85,79),(86,78),(87,77),(88,76),(89,75),(90,74),(91,73),(93,139),(94,33),(95,60),(96,3),(97,115),(98,114),(99,113),(100,112),(101,111),(102,110),(103,109),(104,108),(105,46),(106,71),(107,2),(108,61),(109,104),(110,103),(111,102),(112,101),(113,100),(114,99),(115,98),(116,97),(117,21),(118,58),(119,72),(120,96),(121,118),(122,25),(123,50),(124,26),(125,51),(126,27),(127,52),(128,28),(129,53),(130,29),(131,54),(132,30),(133,55),(134,31),(135,56),(136,32),(137,57),(138,93),(139,106)],[(2,95),(3,96),(4,37),(5,62),(6,38),(7,63),(8,39),(9,64),(10,40),(11,65),(12,41),(13,66),(14,42),(15,67),(16,43),(17,68),(18,44),(19,69),(20,45),(21,70),(22,105),(23,3),(24,93),(26,123),(27,125),(28,127),(29,129),(30,131),(31,133),(32,135),(33,137),(34,92),(35,33),(36,58),(37,5),(38,7),(39,9),(40,11),(41,13),(42,15),(43,17),(44,19),(45,48),(46,24),(47,106),(48,72),(49,120),(50,122),(51,124),(52,126),(53,128),(54,130),(55,132),(56,134),(57,136),(58,81),(59,83),(60,118),(61,4),(62,6),(63,8),(64,10),(65,12),(66,14),(67,16),(68,18),(69,117),(70,36),(71,94),(72,91),(73,90),(74,89),(75,88),(76,87),(77,86),(78,85),(79,84),(80,47),(81,23),(83,60),(84,80),(85,79),(86,78),(87,77),(88,76),(89,75),(90,74),(91,73),(92,21),(93,138),(94,61),(95,59),(96,116),(97,115),(98,114),(99,113),(100,112),(101,111),(102,110),(103,109),(104,108),(105,34),(106,35),(108,2),(109,104),(110,103),(111,102),(112,101),(113,100),(114,99),(115,98),(116,97),(117,22),(118,139),(120,71),(121,49),(122,25),(123,50),(124,26),(125,51),(126,27),(127,52),(128,28),(129,53),(130,29),(131,54),(132,30),(133,55),(134,31),(135,56),(136,32),(137,57),(138,20),(139,46)],[(2,120),(3,48),(4,37),(5,62),(6,38),(7,63),(8,39),(9,64),(10,40),(11,65),(12,41),(13,66),(14,42),(15,67),(16,43),(17,68),(18,44),(19,69),(21,23),(23,83),(24,3),(25,61),(26,123),(27,125),(28,127),(29,129),(30,131),(31,133),(32,135),(33,137),(34,94),(35,82),(36,34),(37,5),(38,7),(39,9),(40,11),(41,13),(42,15),(43,17),(44,19),(45,138),(46,81),(47,118),(48,2),(49,70),(50,122),(51,124),(52,126),(53,128),(54,130),(55,132),(56,134),(57,136),(58,107),(60,106),(61,4),(62,6),(63,8),(64,10),(65,12),(66,14),(67,16),(68,18),(69,20),(70,35),(71,92),(72,91),(73,90),(74,89),(75,88),(76,87),(77,86),(78,85),(79,84),(80,33),(81,45),(82,24),(83,119),(84,80),(85,79),(86,78),(87,77),(88,76),(89,75),(90,74),(91,73),(92,72),(93,96),(94,22),(95,93),(96,36),(97,115),(98,114),(99,113),(100,112),(101,111),(102,110),(103,109),(104,108),(105,60),(106,46),(107,71),(108,47),(109,104),(110,103),(111,102),(112,101),(113,100),(114,99),(115,98),(116,97),(117,58),(118,121),(119,95),(120,117),(122,25),(123,50),(124,26),(125,51),(126,27),(127,52),(128,28),(129,53),(130,29),(131,54),(132,30),(133,55),(134,31),(135,56),(136,32),(137,57),(138,21),(139,105)]]
    [[(2,144),(22,141),(34,143),(92,142),(141,119),(142,22),(143,20),(144,34)],[(25,141),(82,143),(107,144),(119,142),(141,119),(142,82),(143,107),(144,121)],[(20,144),(22,141),(59,142),(121,143),(141,116),(142,49),(143,59),(144,139)]]
    [[22,25,22],[92,119,59],[34,82,121],[2,107,20]]
    [(0,34,142),(0,92,34),(0,144,143),(12,116,34),(12,121,120),(12,142,116),(14,34,92),(14,92,144),(14,100,99),(34,70,115),(34,143,144),(34,144,142),(70,90,118),(70,92,115),(76,77,118),(76,90,77),(90,92,112),(90,112,144),(90,115,118),(90,142,141),(92,99,100),(92,142,144),(112,141,142),(116,120,121)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_181 : ∃ τ : Fin 181 → Perm (Fin 181), TriRot (fun i j => Br 3 124 151 i.val j.val) τ := by
  refine fixed 181 3 124 151 177 3
    [(178,1,true),(179,1,true),(177,1,true),(180,1,true),(94,95,false),(176,26,false),(124,27,true),(95,29,true)]
    [[(3,29),(4,46),(5,77),(6,47),(7,78),(8,48),(9,79),(10,49),(11,80),(12,50),(13,81),(14,51),(15,82),(16,52),(17,83),(18,53),(19,84),(20,54),(21,85),(22,55),(23,86),(24,56),(25,87),(26,174),(27,116),(29,88),(30,103),(31,151),(32,153),(33,155),(34,157),(35,159),(36,161),(37,163),(38,165),(39,167),(40,169),(41,171),(42,173),(44,119),(45,146),(46,5),(47,7),(48,9),(49,11),(50,13),(51,15),(52,17),(53,19),(54,21),(55,23),(56,25),(57,30),(58,60),(59,102),(60,57),(61,104),(62,152),(63,154),(64,156),(65,158),(66,160),(67,162),(68,164),(69,166),(70,168),(71,170),(72,172),(73,147),(74,118),(75,134),(76,4),(77,6),(78,8),(79,10),(80,12),(81,14),(82,16),(83,18),(84,20),(85,22),(86,24),(87,59),(88,61),(89,150),(90,115),(91,114),(92,113),(93,112),(94,111),(95,110),(96,109),(97,108),(98,107),(99,106),(100,105),(101,132),(102,44),(103,45),(104,74),(105,101),(106,100),(107,99),(108,98),(109,97),(110,96),(111,95),(112,94),(113,93),(114,92),(115,91),(117,175),(118,42),(119,75),(120,3),(121,145),(122,144),(123,143),(124,142),(125,141),(126,140),(127,139),(128,138),(129,137),(130,136),(131,135),(132,58),(133,89),(134,2),(135,76),(136,131),(137,130),(138,129),(139,128),(140,127),(141,126),(142,125),(143,124),(144,123),(145,122),(146,121),(147,27),(148,73),(149,90),(150,120),(151,148),(152,31),(153,62),(154,32),(155,63),(156,33),(157,64),(158,34),(159,65),(160,35),(161,66),(162,36),(163,67),(164,37),(165,68),(166,38),(167,69),(168,39),(169,70),(170,40),(171,71),(172,41),(173,72),(174,117),(175,133)],[(2,119),(3,120),(4,46),(5,77),(6,47),(7,78),(8,48),(9,79),(10,49),(11,80),(12,50),(13,81),(14,51),(15,82),(16,52),(17,83),(18,53),(19,84),(20,54),(21,85),(22,55),(23,86),(24,56),(25,87),(26,57),(27,88),(28,132),(29,3),(30,117),(32,153),(33,155),(34,157),(35,159),(36,161),(37,163),(38,165),(39,167),(40,169),(41,171),(42,173),(43,116),(44,42),(45,73),(46,5),(47,7),(48,9),(49,11),(50,13),(51,15),(52,17),(53,19),(54,21),(55,23),(56,25),(57,60),(58,30),(59,133),(60,90),(61,150),(62,152),(63,154),(64,156),(65,158),(66,160),(67,162),(68,164),(69,166),(70,168),(71,170),(72,172),(73,102),(74,104),(75,148),(76,4),(77,6),(78,8),(79,10),(80,12),(81,14),(82,16),(83,18),(84,20),(85,22),(86,24),(87,147),(88,45),(89,118),(90,115),(91,114),(92,113),(93,112),(94,111),(95,110),(96,109),(97,108),(98,107),(99,106),(100,105),(101,59),(102,29),(104,75),(105,101),(106,100),(107,99),(108,98),(109,97),(110,96),(111,95),(112,94),(113,93),(114,92),(115,91),(116,27),(117,174),(118,76),(119,74),(120,146),(121,145),(122,144),(123,143),(124,142),(125,141),(126,140),(127,139),(128,138),(129,137),(130,136),(131,135),(132,43),(133,44),(135,2),(136,131),(137,130),(138,129),(139,128),(140,127),(141,126),(142,125),(143,124),(144,123),(145,122),(146,121),(147,28),(148,175),(150,89),(151,61),(152,31),(153,62),(154,32),(155,63),(156,33),(157,64),(158,34),(159,65),(160,35),(161,66),(162,36),(163,67),(164,37),(165,68),(166,38),(167,69),(168,39),(169,70),(170,40),(171,71),(172,41),(173,72),(174,26),(175,58)],[(2,150),(3,60),(4,46),(5,77),(6,47),(7,78),(8,48),(9,79),(10,49),(11,80),(12,50),(13,81),(14,51),(15,82),(16,52),(17,83),(18,53),(19,84),(20,54),(21,85),(22,55),(23,86),(24,56),(25,87),(27,29),(29,104),(30,3),(31,76),(32,153),(33,155),(34,157),(35,159),(36,161),(37,163),(38,165),(39,167),(40,169),(41,171),(42,173),(43,118),(44,103),(45,43),(46,5),(47,7),(48,9),(49,11),(50,13),(51,15),(52,17),(53,19),(54,21),(55,23),(56,25),(57,174),(58,102),(59,148),(60,2),(61,88),(62,152),(63,154),(64,156),(65,158),(66,160),(67,162),(68,164),(69,166),(70,168),(71,170),(72,172),(73,134),(75,133),(76,4),(77,6),(78,8),(79,10),(80,12),(81,14),(82,16),(83,18),(84,20),(85,22),(86,24),(87,26),(88,44),(89,116),(90,115),(91,114),(92,113),(93,112),(94,111),(95,110),(96,109),(97,108),(98,107),(99,106),(100,105),(101,42),(102,57),(103,30),(104,149),(105,101),(106,100),(107,99),(108,98),(109,97),(110,96),(111,95),(112,94),(113,93),(114,92),(115,91),(116,90),(117,120),(118,28),(119,117),(120,45),(121,145),(122,144),(123,143),(124,142),(125,141),(126,140),(127,139),(128,138),(129,137),(130,136),(131,135),(132,75),(133,58),(134,89),(135,59),(136,131),(137,130),(138,129),(139,128),(140,127),(141,126),(142,125),(143,124),(144,123),(145,122),(146,121),(147,73),(148,151),(149,119),(150,147),(152,31),(153,62),(154,32),(155,63),(156,33),(157,64),(158,34),(159,65),(160,35),(161,66),(162,36),(163,67),(164,37),(165,68),(166,38),(167,69),(168,39),(169,70),(170,40),(171,71),(172,41),(173,72),(174,27),(175,132)]]
    [[(2,180),(28,177),(43,179),(116,178),(177,149),(178,28),(179,26),(180,43)],[(31,177),(103,179),(134,180),(149,178),(177,149),(178,103),(179,134),(180,151)],[(26,180),(28,177),(74,178),(151,179),(177,146),(178,61),(179,74),(180,175)]]
    [[28,31,28],[116,149,74],[43,103,151],[2,134,26]]
    [(0,43,178),(0,116,43),(0,180,179),(15,146,43),(15,151,150),(15,178,146),(17,43,116),(17,116,180),(17,124,123),(43,88,145),(43,179,180),(43,180,178),(88,114,148),(88,116,145),(94,95,148),(94,114,95),(114,116,142),(114,142,180),(114,145,148),(114,178,177),(116,123,124),(116,178,180),(142,177,178),(146,150,151)] ?_
  decide +kernel

end C7
end

section
open OMA.S_oeis_a394083
def Good (n : ℕ) : Prop := ∃ b1 b2 b3, 1 ≤ b1 ∧ b1 + 2 ≤ b2 ∧ b2 + 2 ≤ b3 ∧ b3 + 3 ≤ n ∧ ∃ τ : Fin n → Equiv.Perm (Fin n), TriRot (fun i j => C7.Br b1 b2 b3 i.val j.val) τ

theorem goodP3 (n : ℕ) (hn : n % 36 = 1) (h : 37 ≤ n) : Good n := by
  rcases (show n = 37 ∨ n = 73 ∨ n = 109 ∨ n = 145 ∨ n = 181 ∨ 217 ≤ n by omega) with e | e | e | e | e | e
  · subst e; refine ⟨_, _, _, ?_, ?_, ?_, ?_, C7.tri_37⟩ <;> omega
  · subst e; refine ⟨_, _, _, ?_, ?_, ?_, ?_, C7.tri_73⟩ <;> omega
  · subst e; refine ⟨_, _, _, ?_, ?_, ?_, ?_, C7.tri_109⟩ <;> omega
  · subst e; refine ⟨_, _, _, ?_, ?_, ?_, ?_, C7.tri_145⟩ <;> omega
  · subst e; refine ⟨_, _, _, ?_, ?_, ?_, ?_, C7.tri_181⟩ <;> omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 36*q+33+4 := ⟨(n-37)/36, by omega⟩
    refine ⟨_, _, _, ?_, ?_, ?_, ?_, C3.P3.result q (by omega)⟩ <;> omega

/-- The cycle complement of order `n`, `n % 36 = 1`, has a rotation with the step's number of faces. -/
theorem fam (n : ℕ) (hn : 28 ≤ n) (h : n % 36 = 1) :
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 4) / 3 := by
  obtain ⟨b1, b2, b3, h1, h2, h3, h4, τ, hτ⟩ := goodP3 n h (by omega)
  obtain ⟨r, hr, hf⟩ := Del.cycle_of_br (by omega) ⟨h1, h2, h3, h4⟩ τ hτ.cyc hτ.supp hτ.tri
  exact ⟨r, hr, by omega⟩
end

end Cyc4P3

theorem OMA.solution : OMA.R_oeis_a394083_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro n hn h
  exact Cyc4P3.fam n hn h
