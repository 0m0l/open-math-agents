import OMAReductions.R_oeis_a394083_R1_H3_R1_H3_R1
import Mathlib

-- Step oeis-a394083.R1.H3.R1.H3.R1.H4: hypothesis H4 of reduction oeis-a394083.R1.H3.R1.H3.R1
-- Credit: @doncan-orozco

/-! The complement of the n-cycle for n % 24 = 20. A triangular rotation system of K_n minus four
paths comes from a cyclic pattern on a ring with four further vertices, one added handle and a few edge
flips; deleting four disjoint edges leaves the cycle complement with the required number of faces.
The small orders are given as tables. -/

namespace Cyc4S2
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
namespace C1
open C7

/-- Codes: `x < m` a ring vertex (or a ring difference), `m + j` the apex `j`. -/
def fB (m : ℕ) (ph D : ℕ → ℕ → ℕ) (v u : ℕ) : ℕ :=
  if v < m then
    let y := ph (v % 1) (if u < m then df m v u else u)
    if y < m then up m v y else y
  else if u < m then up m u (D (v - m) (u % 1)) else u

/-- Base graph: all pairs but ring neighbours and pairs of apexes. -/
def GB (m v u : ℕ) : Prop :=
  (v < m ∧ u < m ∧ v ≠ u ∧ v + 1 ≠ u ∧ u + 1 ≠ v ∧ ¬ (v = 0 ∧ u + 1 = m) ∧ ¬ (u = 0 ∧ v + 1 = m)) ∨
  (v < m ∧ m ≤ u) ∨ (m ≤ v ∧ u < m)

def dom (m x : ℕ) : Prop := (2 ≤ x ∧ x + 2 ≤ m) ∨ (m ≤ x ∧ x < m + 4)

/-- The face at the dart `x` of a ring vertex of parity `p` closes. -/
def FF (m : ℕ) (ph D : ℕ → ℕ → ℕ) (p x : ℕ) : Prop :=
  dom m (ph p x) ∧ ph p x ≠ x ∧
  (ph p x < m → x < m → ph ((p + ph p x) % 1) (m - ph p x) < m ∧
    (ph p x + ph ((p + ph p x) % 1) (m - ph p x) = x ∨
    ph p x + ph ((p + ph p x) % 1) (m - ph p x) = x + m)) ∧
  (ph p x < m → m ≤ x → ph ((p + ph p x) % 1) (m - ph p x) = x) ∧
  (m ≤ ph p x → x < m ∧ D (ph p x - m) p = x)

structure Bas (m : ℕ) (ph D : ℕ → ℕ → ℕ) : Prop where
  ev : m % 1 = 0
  big : 8 ≤ m
  z : ∀ p x, ¬ dom m x → ph p x = x
  F : ∀ p < 1, ∀ x, dom m x → FF m ph D p x
  A : ∀ j < 4, ∀ p < 1, 2 ≤ D j p ∧ D j p + 2 ≤ m ∧ ph ((p + D j p) % 1) (m + j) = m - D j p
  S : ∀ j < 4, Nat.gcd (D j 0) m = 1
  C : ∀ p < 1, ∀ R : ℕ → ℕ → Prop, Equivalence R → (∀ x, dom m x → R x (ph p x)) →
    ∀ x y, dom m x → dom m y → R x y

/-- One face gives three rows of `FF`. -/
lemma tri3 {m : ℕ} {ph D : ℕ → ℕ → ℕ} (ev : m % 1 = 0) {p1 p2 p3 x1 y1 x2 y2 x3 y3 : ℕ}
    (h : ph p1 x1 = y1 ∧ ph p2 x2 = y2 ∧ ph p3 x3 = y3)
    (hp : p1 < 1 ∧ p2 = (p1 + x1) % 1 ∧ p3 = (p1 + y1) % 1)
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
    have e : (p2 + y2) % 1 = p1 := by omega
    have e' : m - y2 = x1 := by omega
    rw [h2, e, e', h1]
    refine ⟨.inl (by omega), by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ => by omega⟩
  · unfold FF
    have e : (p3 + y3) % 1 = p2 := by omega
    have e' : m - y3 = x2 := by omega
    rw [h3, e, e', h2]
    refine ⟨.inl (by omega), by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ => by omega⟩

/-- The same for the face at the apex `j`. -/
lemma tri2 {m : ℕ} {ph D : ℕ → ℕ → ℕ} (ev : m % 1 = 0) {j p d p' : ℕ} (hj : j < 4)
    (h : ph p d = m + j ∧ ph p' (m + j) = m - d) (hD : D j p = d)
    (hp : p < 1 ∧ p' = (p + d) % 1) (hx : 2 ≤ d ∧ d + 2 ≤ m) :
    FF m ph D p d ∧ FF m ph D p' (m + j) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · unfold FF
    rw [h1]
    refine ⟨.inr (by omega), by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ => ⟨by omega, ?_⟩⟩
    rw [Nat.add_sub_cancel_left]; exact hD
  · unfold FF
    have e : (p' + (m - d)) % 1 = p := by omega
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

/-- `gcd = 1` from a Bezout relation with a small constant. -/
lemma gcd_one {S m : ℕ} (A B c : ℕ) (h : A*S = B*m + c ∨ B*m = A*S + c) (hc : 1 ≤ c ∧ c ≤ 48)
    (h3 : ∀ g ≤ 48, g ∣ c → g ≠ 1 → S % g ≠ 0 ∨ m % g ≠ 0) : Nat.gcd S m = 1 := by
  have g1 := Nat.gcd_dvd_left S m
  have g2 := Nat.gcd_dvd_right S m
  have g4 : Nat.gcd S m ∣ c := by
    rcases h with h | h
    · exact (Nat.dvd_add_right (g2.mul_left B)).1 (h ▸ g1.mul_left A)
    · exact (Nat.dvd_add_right (g1.mul_left A)).1 (h ▸ g2.mul_left B)
  have g5 := Nat.le_of_dvd (by omega) g4
  by_contra n
  rcases h3 _ (by omega) g4 n with h | h
  · exact h (Nat.mod_eq_zero_of_dvd g1)
  · exact h (Nat.mod_eq_zero_of_dvd g2)

section
variable {m : ℕ} {ph D : ℕ → ℕ → ℕ} (B : Bas m ph D)
include B

lemma fB_ring {v u : ℕ} (hv : v < m) (hu : u < m) : fB m ph D v u =
    if ph (v% 1) (df m v u) < m then up m v (ph (v% 1) (df m v u)) else ph (v% 1) (df m v u) := by
  unfold fB; simp only [if_pos hv, if_pos hu]
lemma fB_ra {v u : ℕ} (hv : v < m) (hu : m ≤ u) : fB m ph D v u =
    if ph (v% 1) u < m then up m v (ph (v% 1) u) else ph (v% 1) u := by
  unfold fB; simp only [if_pos hv, if_neg (not_lt.2 hu)]
lemma fB_ar {v u : ℕ} (hv : m ≤ v) (hu : u < m) : fB m ph D v u = up m u (D (v - m) (u % 1)) := by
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
  · have hp : v % 1 < 1 := Nat.mod_lt _ (by omega)
    by_cases c' : u < m
    · have hd := (GB_df big c c').1 h
      have dl : df m v u < m := by unfold df; split_ifs <;> omega
      obtain ⟨f1, f2, f3, f4, f5⟩ := B.F _ hp _ hd
      rw [fB_ring B c c']
      set y := ph (v% 1) (df m v u) with hy
      by_cases cy : y < m
      · rw [if_pos cy]
        have w : up m v y < m := by unfold up; split_ifs <;> omega
        have dy : 2 ≤ y ∧ y + 2 ≤ m := by unfold dom at f1; omega
        have g : GB m v (up m v y) := by unfold GB up; split_ifs <;> omega
        have d2 : df m (up m v y) v = m - y := by unfold df up; split_ifs <;> omega
        have p2 : up m v y % 1 = (v % 1 + y) % 1 := by unfold up; split_ifs <;> omega
        have f := f3 cy dl
        have f' := (B.F _ (Nat.mod_lt (v% 1+y) (by omega)) (m - y) (.inl (by omega))).1
        refine ⟨by omega, g, ?_, ?_⟩
        · intro E; apply f2
          have : df m v (up m v y) = y := by unfold df up; split_ifs <;> omega
          rw [← this, E]
        · rw [fB_ring B w c, d2, p2]
          set z := ph ((v% 1+y)% 1) (m-y) with hz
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
      set y := ph (v% 1) u with hy
      have cy : y < m := by by_contra cy; exact absurd (f5 (by omega)).1 c'
      rw [if_pos cy]
      have w : up m v y < m := by unfold up; split_ifs <;> omega
      have dy : 2 ≤ y ∧ y + 2 ≤ m := by unfold dom at f1; omega
      have g : GB m v (up m v y) := by unfold GB up; split_ifs <;> omega
      have d2 : df m (up m v y) v = m - y := by unfold df up; split_ifs <;> omega
      have p2 : up m v y % 1 = (v % 1 + y) % 1 := by unfold up; split_ifs <;> omega
      refine ⟨by omega, g, by omega, ?_⟩
      rw [fB_ring B w c, d2, p2, f4 cy (by omega), if_neg c']
  · have c' : u < m := by unfold GB at h; omega
    have hp : u % 1 < 1 := Nat.mod_lt _ (by omega)
    obtain ⟨a1, a2, a4⟩ := B.A (v - m) (by omega) _ hp
    rw [fB_ar B (by omega) c']
    set d := D (v-m) (u% 1) with hd
    have w : up m u d < m := by unfold up; split_ifs <;> omega
    have p2 : up m u d % 1 = (u % 1 + d) % 1 := by unfold up; split_ifs <;> omega
    refine ⟨by omega, .inr (.inr ⟨by omega, w⟩), ?_, ?_⟩
    · unfold up; split_ifs <;> omega
    · rw [fB_ra B w (by omega), p2, show v = m + (v - m) by omega, a4, if_pos (by omega)]
      unfold up; split_ifs <;> omega

/-- One cycle at a ring vertex. -/
lemma cyc_ring {v : ℕ} (hv : v < m) (g : Perm (Fin (m+4))) (hg : ∀ u, (g u).val = fB m ph D v u.val) :
    g.IsCycle := by
  have big := B.big
  have hp : v % 1 < 1 := Nat.mod_lt _ (by omega)
  -- the vertex at the dart `x`
  let dc : ℕ → ℕ := fun x => if x < m then up m v x else x
  have dl : ∀ x, dom m x → dc x < m + 4 := by
    intro x hx; simp only [dc]; unfold up dom at *; split_ifs <;> omega
  have hn : 0 < m + 4 := by omega
  let pt : ℕ → Fin (m+4) := fun x => ⟨dc x % (m+4), Nat.mod_lt _ hn⟩
  have ptv : ∀ x, dom m x → (pt x).val = dc x := fun x hx => Nat.mod_eq_of_lt (dl x hx)
  have key : ∀ x, dom m x → g (pt x) = pt (ph (v% 1) x) := by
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
      show g.SameCycle (pt x) (pt (ph (v% 1) x))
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
  have big := B.big
  have hj : v - m < 4 := by omega
  obtain ⟨a1, a2, _⟩ := B.A _ hj 0 (by omega)
  have hS := B.S _ hj
  set d0 := D (v-m) 0
  have hn : 0 < m := by omega
  let pt : ℕ → Fin (m+4) := fun x => ⟨x % m, by have := Nat.mod_lt x hn; omega⟩
  have s0 : ∀ x, g (pt x) = pt (x + d0) := by
    intro x
    apply Fin.ext
    have hl := Nat.mod_lt x hn
    rw [hg]
    show fB m ph D v (x % m) = (x + d0) % m
    rw [fB_ar B hv hl, Nat.mod_one, Nat.add_mod x d0 m, Nat.mod_eq_of_lt (show d0 < m by omega)]
    exact arith2 m _ d0 hl (by omega)
  have thr : ∀ k, g.SameCycle (pt 0) (pt (k * d0)) := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul]
    | succ k ih =>
      have := Perm.sameCycle_apply_right.2 ih
      rw [s0] at this
      rwa [show (k+1) * d0 = k * d0 + d0 by ring]
  obtain ⟨k0, _, hk0⟩ := Nat.exists_mul_mod_eq_one_of_coprime (n := d0) (k := m) hS (by omega)
  have evs : ∀ t, g.SameCycle (pt 0) (pt t) := by
    intro t
    have := thr (t * k0)
    have e : pt (t * k0 * d0) = pt t := by
      apply Fin.ext
      show t * k0 * d0 % m = t % m
      rw [mul_assoc, Nat.mul_comm k0 d0, Nat.mul_mod, hk0, Nat.mul_one, Nat.mod_mod]
    rwa [e] at this
  have lt0 : ∀ x, x < m → (pt x).val = x := fun x hx => Nat.mod_eq_of_lt hx
  refine ⟨pt 0, ?_, ?_⟩
  · rw [s0 0]
    intro E
    have := congrArg Fin.val E
    rw [lt0 _ (by omega), lt0 _ (by omega)] at this
    omega
  · intro u hu
    have c : u.val < m := by
      by_contra c; apply hu; apply Fin.ext; rw [hg]; exact fB_aa B hv (by omega)
    have := evs u.val
    rwa [show pt u.val = u from Fin.ext (lt0 _ c)] at this
end
end C1
end

section
open Equiv
namespace C1.S2
open C7

def ph0 (q x : ℕ) : ℕ :=
  if x < 12*q+10 then
    if x < 6*q+5 then
      if x < 4*q+2 then
        if x < 5 then
          if x = 4 then 6*q+6 else
          if x = 3 then 12*q+10 else
          if x = 2 then 14*q+11 else
          x
        else
          if 6 ≤ x ∧ x ≤ 4*q-2 ∧ (x-(6))%2 = 0 then 6*q+7 + 1*((x-(6))/2) else
          if 5 ≤ x ∧ x ≤ 4*q-1 ∧ (x-(5))%2 = 0 then 14*q+12 + 1*((x-(5))/2) else
          if x = 4*q then 10*q+4 else
          if x = 4*q+1 then 14*q+9 else
          x
      else
        if x < 4*q+5 then
          if x = 4*q+4 then 4*q else
          if x = 4*q+2 then 18*q+13 else
          if x = 4*q+3 then 12*q+8 else
          x
        else
          if 4*q+5 ≤ x ∧ x ≤ 6*q+1 ∧ ((6*q+1)-x)%1 = 0 then 24*q+10 - 2*(((6*q+1)-x)) else
          if x = 6*q+2 then 24*q+12 else
          if x = 6*q+4 then 20*q+16 else
          if x = 6*q+3 then 10*q+5 else
          x
    else
      if x < 10*q+6 then
        if x < 8*q+5 then
          if 6*q+6 ≤ x ∧ x ≤ 8*q+3 ∧ (x-(6*q+6))%1 = 0 then 6*q+1 - 1*((x-(6*q+6))) else
          if x = 8*q+4 then 4*q+1 else
          if x = 6*q+5 then 24*q+17 else
          x
        else
          if 8*q+7 ≤ x ∧ x ≤ 10*q+4 ∧ ((10*q+4)-x)%1 = 0 then 10*q+9 + 1*(((10*q+4)-x)) else
          if x = 10*q+5 then 10*q+7 else
          if x = 8*q+6 then 8*q+4 else
          if x = 8*q+5 then 20*q+13 else
          x
      else
        if x < 12*q+6 then
          if 10*q+9 ≤ x ∧ x ≤ 12*q+5 ∧ (x-(10*q+9))%1 = 0 then 10*q+3 - 1*((x-(10*q+9))) else
          if x = 10*q+7 then 14*q+8 else
          if x = 10*q+8 then 20*q+15 else
          if x = 10*q+6 then 4*q+2 else
          x
        else
          if x = 12*q+7 then 24*q+13 else
          if x = 12*q+6 then 12*q+9 else
          if x = 12*q+8 then 16*q+11 else
          if x = 12*q+9 then 24*q+18 else
          x
  else
    if x < 18*q+14 then
      if x < 16*q+10 then
        if x < 14*q+10 then
          if 12*q+10 ≤ x ∧ x ≤ 14*q+7 ∧ ((14*q+7)-x)%1 = 0 then 24*q+11 - 2*(((14*q+7)-x)) else
          if x = 14*q+8 then 6*q+2 else
          if x = 14*q+9 then 24*q+14 else
          x
        else
          if 14*q+13 ≤ x ∧ x ≤ 16*q+9 ∧ (x-(14*q+13))%1 = 0 then 6 + 2*((x-(14*q+13))) else
          if x = 14*q+12 then 18*q+12 else
          if x = 14*q+11 then 20*q+14 else
          if x = 14*q+10 then 6*q+5 else
          x
      else
        if x < 18*q+10 then
          if 16*q+13 ≤ x ∧ x ≤ 18*q+9 ∧ ((18*q+9)-x)%1 = 0 then 18*q+15 + 1*(((18*q+9)-x)) else
          if x = 16*q+10 then 10*q+8 else
          if x = 16*q+12 then 2 else
          if x = 16*q+11 then 10*q+6 else
          x
        else
          if x = 18*q+10 then 18*q+14 else
          if x = 18*q+11 then 8*q+5 else
          if x = 18*q+12 then 14*q+10 else
          if x = 18*q+13 then 24*q+19 else
          x
    else
      if x < 24*q+12 then
        if x < 20*q+15 then
          if 18*q+15 ≤ x ∧ x ≤ 20*q+12 ∧ (x-(18*q+15))%1 = 0 then 5 + 2*((x-(18*q+15))) else
          if x = 18*q+14 then 8*q+6 else
          if x = 20*q+13 then 16*q+12 else
          if x = 20*q+14 then 6*q+4 else
          x
        else
          if 20*q+17 ≤ x ∧ x ≤ 24*q+11 ∧ ((24*q+11)-x)%2 = 0 then 18*q+10 - 1*(((24*q+11)-x)/2) else
          if 20*q+18 ≤ x ∧ x ≤ 24*q+10 ∧ ((24*q+10)-x)%2 = 0 then 14*q+7 - 1*(((24*q+10)-x)/2) else
          if x = 20*q+16 then 4 else
          if x = 20*q+15 then 4*q+3 else
          x
      else
        if x < 24*q+15 then
          if x = 24*q+12 then 20*q+12 else
          if x = 24*q+14 then 16*q+10 else
          if x = 24*q+13 then 24*q+16 else
          x
        else
          if x = 24*q+16 then 3 else
          if x = 24*q+17 then 18*q+11 else
          if x = 24*q+18 then 12*q+7 else
          if x = 24*q+19 then 6*q+3 else
          x

def ph (q p x : ℕ) : ℕ := ph0 q x

set_option maxHeartbeats 4000000 in
lemma phr0 (q x : ℕ) : ph q 0 x = ph0 q x := rfl
def D (q j p : ℕ) : ℕ :=
  if j = 0 then (24*q+13)
  else if j = 1 then (6*q+5)
  else if j = 2 then (12*q+9)
  else if j = 3 then (18*q+13)
  else 0

set_option maxHeartbeats 4000000 in
lemma z0 (q : ℕ) (hq : 2 ≤ q) (x : ℕ) (hx : ¬ dom (24*q+16) x) : ph0 q x = x := by
  unfold dom at hx
  unfold ph0
  by_cases h : x < 12*q+10
  · refine (if_pos h).trans ?_
    by_cases h : x < 6*q+5
    · refine (if_pos h).trans ?_
      by_cases h : x < 4*q+2
      · refine (if_pos h).trans ?_
        by_cases h : x < 5
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 4*q+5
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 10*q+6
      · refine (if_pos h).trans ?_
        by_cases h : x < 8*q+5
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 12*q+6
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 18*q+14
    · refine (if_pos h).trans ?_
      by_cases h : x < 16*q+10
      · refine (if_pos h).trans ?_
        by_cases h : x < 14*q+10
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 18*q+10
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 24*q+12
      · refine (if_pos h).trans ?_
        by_cases h : x < 20*q+15
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 24*q+15
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl

set_option maxHeartbeats 4000000 in
lemma l0 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 2*q-2) :
    ph q 0 (6*q+6 + 1*j) = 6*q+1 - 1*j ∧ ph q 0 (24*q+11 - 2*j) = 18*q+10 - 1*j ∧ ph q 0 (18*q+15 + 1*j) = 5 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

set_option maxHeartbeats 4000000 in
lemma l1 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 2*q-3) :
    ph q 0 (6 + 2*j) = 6*q+7 + 1*j ∧ ph q 0 (6*q+1 - 1*j) = 24*q+10 - 2*j ∧ ph q 0 (18*q+9 - 1*j) = 18*q+15 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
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
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

set_option maxHeartbeats 4000000 in
lemma l2 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 2*q-2) :
    ph q 0 (10*q+4 - 1*j) = 10*q+9 + 1*j ∧ ph q 0 (5 + 2*j) = 14*q+12 + 1*j ∧ ph q 0 (14*q+7 - 1*j) = 24*q+11 - 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

set_option maxHeartbeats 4000000 in
lemma l3 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 2*q-3) :
    ph q 0 (10*q+9 + 1*j) = 10*q+3 - 1*j ∧ ph q 0 (24*q+10 - 2*j) = 14*q+7 - 1*j ∧ ph q 0 (14*q+13 + 1*j) = 6 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

set_option maxHeartbeats 4000000 in
lemma l4 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (4) = 6*q+6 ∧ ph q 0 (6*q+2) = 24*q+12 ∧ ph q 0 (18*q+10) = 18*q+14 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 4 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l5 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (20*q+16) = 4 ∧ ph q 0 (4*q+4) = 4*q ∧ ph q 0 (24*q+12) = 20*q+12 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l6 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (3) = 12*q+10 ∧ ph q 0 (12*q+7) = 24*q+13 ∧ ph q 0 (12*q+6) = 12*q+9 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l7 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (4*q) = 10*q+4 ∧ ph q 0 (6*q+4) = 20*q+16 ∧ ph q 0 (14*q+12) = 18*q+12 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l8 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (14*q+8) = 6*q+2 ∧ ph q 0 (16*q+10) = 10*q+8 ∧ ph q 0 (18*q+14) = 8*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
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
lemma l9 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (6*q+3) = 10*q+5 ∧ ph q 0 (4*q+2) = 18*q+13 ∧ ph q 0 (14*q+11) = 20*q+14 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l10 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (2) = 14*q+11 ∧ ph q 0 (14*q+9) = 24*q+14 ∧ ph q 0 (10*q+5) = 10*q+7 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 4 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l11 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (8*q+6) = 8*q+4 ∧ ph q 0 (24*q+14) = 16*q+10 ∧ ph q 0 (16*q+12) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l12 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (10*q+7) = 14*q+8 ∧ ph q 0 (4*q+1) = 14*q+9 ∧ ph q 0 (10*q+8) = 20*q+15 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l13 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (18*q+11) = 8*q+5 ∧ ph q 0 (14*q+10) = 6*q+5 ∧ ph q 0 (16*q+11) = 10*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l14 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (12*q+8) = 16*q+11 ∧ ph q 0 (4*q+3) = 12*q+8 ∧ ph q 0 (8*q+5) = 20*q+13 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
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
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l15 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (8*q+4) = 4*q+1 ∧ ph q 0 (20*q+13) = 16*q+12 ∧ ph q 0 (20*q+15) = 4*q+3 := by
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
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l16 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (20*q+14) = 6*q+4 ∧ ph q 0 (10*q+6) = 4*q+2 ∧ ph q 0 (18*q+12) = 14*q+10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l17 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (24*q+13) = 24*q+16 ∧ ph q 0 (24*q+16) = 3 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l18 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (6*q+5) = 24*q+17 ∧ ph q 0 (24*q+17) = 18*q+11 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l19 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (12*q+9) = 24*q+18 ∧ ph q 0 (24*q+18) = 12*q+7 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l20 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (18*q+13) = 24*q+19 ∧ ph q 0 (24*q+19) = 6*q+3 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma f0 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 2*q-2) :
    FF (24*q+16) (ph q) (D q) 0 (6*q+6 + 1*j) ∧ FF (24*q+16) (ph q) (D q) 0 (24*q+11 - 2*j) ∧ FF (24*q+16) (ph q) (D q) 0 (18*q+15 + 1*j) :=
  tri3 (by omega) (l0 q hq j hj) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f1 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 2*q-3) :
    FF (24*q+16) (ph q) (D q) 0 (6 + 2*j) ∧ FF (24*q+16) (ph q) (D q) 0 (6*q+1 - 1*j) ∧ FF (24*q+16) (ph q) (D q) 0 (18*q+9 - 1*j) :=
  tri3 (by omega) (l1 q hq j hj) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f2 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 2*q-2) :
    FF (24*q+16) (ph q) (D q) 0 (10*q+4 - 1*j) ∧ FF (24*q+16) (ph q) (D q) 0 (5 + 2*j) ∧ FF (24*q+16) (ph q) (D q) 0 (14*q+7 - 1*j) :=
  tri3 (by omega) (l2 q hq j hj) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f3 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 2*q-3) :
    FF (24*q+16) (ph q) (D q) 0 (10*q+9 + 1*j) ∧ FF (24*q+16) (ph q) (D q) 0 (24*q+10 - 2*j) ∧ FF (24*q+16) (ph q) (D q) 0 (14*q+13 + 1*j) :=
  tri3 (by omega) (l3 q hq j hj) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f4 (q : ℕ) (hq : 2 ≤ q) :
    FF (24*q+16) (ph q) (D q) 0 (4) ∧ FF (24*q+16) (ph q) (D q) 0 (6*q+2) ∧ FF (24*q+16) (ph q) (D q) 0 (18*q+10) :=
  tri3 (by omega) (l4 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f5 (q : ℕ) (hq : 2 ≤ q) :
    FF (24*q+16) (ph q) (D q) 0 (20*q+16) ∧ FF (24*q+16) (ph q) (D q) 0 (4*q+4) ∧ FF (24*q+16) (ph q) (D q) 0 (24*q+12) :=
  tri3 (by omega) (l5 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f6 (q : ℕ) (hq : 2 ≤ q) :
    FF (24*q+16) (ph q) (D q) 0 (3) ∧ FF (24*q+16) (ph q) (D q) 0 (12*q+7) ∧ FF (24*q+16) (ph q) (D q) 0 (12*q+6) :=
  tri3 (by omega) (l6 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f7 (q : ℕ) (hq : 2 ≤ q) :
    FF (24*q+16) (ph q) (D q) 0 (4*q) ∧ FF (24*q+16) (ph q) (D q) 0 (6*q+4) ∧ FF (24*q+16) (ph q) (D q) 0 (14*q+12) :=
  tri3 (by omega) (l7 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f8 (q : ℕ) (hq : 2 ≤ q) :
    FF (24*q+16) (ph q) (D q) 0 (14*q+8) ∧ FF (24*q+16) (ph q) (D q) 0 (16*q+10) ∧ FF (24*q+16) (ph q) (D q) 0 (18*q+14) :=
  tri3 (by omega) (l8 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f9 (q : ℕ) (hq : 2 ≤ q) :
    FF (24*q+16) (ph q) (D q) 0 (6*q+3) ∧ FF (24*q+16) (ph q) (D q) 0 (4*q+2) ∧ FF (24*q+16) (ph q) (D q) 0 (14*q+11) :=
  tri3 (by omega) (l9 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f10 (q : ℕ) (hq : 2 ≤ q) :
    FF (24*q+16) (ph q) (D q) 0 (2) ∧ FF (24*q+16) (ph q) (D q) 0 (14*q+9) ∧ FF (24*q+16) (ph q) (D q) 0 (10*q+5) :=
  tri3 (by omega) (l10 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f11 (q : ℕ) (hq : 2 ≤ q) :
    FF (24*q+16) (ph q) (D q) 0 (8*q+6) ∧ FF (24*q+16) (ph q) (D q) 0 (24*q+14) ∧ FF (24*q+16) (ph q) (D q) 0 (16*q+12) :=
  tri3 (by omega) (l11 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f12 (q : ℕ) (hq : 2 ≤ q) :
    FF (24*q+16) (ph q) (D q) 0 (10*q+7) ∧ FF (24*q+16) (ph q) (D q) 0 (4*q+1) ∧ FF (24*q+16) (ph q) (D q) 0 (10*q+8) :=
  tri3 (by omega) (l12 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f13 (q : ℕ) (hq : 2 ≤ q) :
    FF (24*q+16) (ph q) (D q) 0 (18*q+11) ∧ FF (24*q+16) (ph q) (D q) 0 (14*q+10) ∧ FF (24*q+16) (ph q) (D q) 0 (16*q+11) :=
  tri3 (by omega) (l13 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f14 (q : ℕ) (hq : 2 ≤ q) :
    FF (24*q+16) (ph q) (D q) 0 (12*q+8) ∧ FF (24*q+16) (ph q) (D q) 0 (4*q+3) ∧ FF (24*q+16) (ph q) (D q) 0 (8*q+5) :=
  tri3 (by omega) (l14 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f15 (q : ℕ) (hq : 2 ≤ q) :
    FF (24*q+16) (ph q) (D q) 0 (8*q+4) ∧ FF (24*q+16) (ph q) (D q) 0 (20*q+13) ∧ FF (24*q+16) (ph q) (D q) 0 (20*q+15) :=
  tri3 (by omega) (l15 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f16 (q : ℕ) (hq : 2 ≤ q) :
    FF (24*q+16) (ph q) (D q) 0 (20*q+14) ∧ FF (24*q+16) (ph q) (D q) 0 (10*q+6) ∧ FF (24*q+16) (ph q) (D q) 0 (18*q+12) :=
  tri3 (by omega) (l16 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f17 (q : ℕ) (hq : 2 ≤ q) :
    FF (24*q+16) (ph q) (D q) 0 (24*q+13) ∧ FF (24*q+16) (ph q) (D q) 0 (24*q+16) :=
  tri2 (by omega) (j := 0) (by omega) ⟨(l17 q hq).1, (l17 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f18 (q : ℕ) (hq : 2 ≤ q) :
    FF (24*q+16) (ph q) (D q) 0 (6*q+5) ∧ FF (24*q+16) (ph q) (D q) 0 (24*q+17) :=
  tri2 (by omega) (j := 1) (by omega) ⟨(l18 q hq).1, (l18 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f19 (q : ℕ) (hq : 2 ≤ q) :
    FF (24*q+16) (ph q) (D q) 0 (12*q+9) ∧ FF (24*q+16) (ph q) (D q) 0 (24*q+18) :=
  tri2 (by omega) (j := 2) (by omega) ⟨(l19 q hq).1, (l19 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f20 (q : ℕ) (hq : 2 ≤ q) :
    FF (24*q+16) (ph q) (D q) 0 (18*q+13) ∧ FF (24*q+16) (ph q) (D q) 0 (24*q+19) :=
  tri2 (by omega) (j := 3) (by omega) ⟨(l20 q hq).1, (l20 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

end C1.S2
end

section
open Equiv
namespace C1.S2
open C7

set_option maxHeartbeats 4000000 in
/-- Every dart of a ring vertex of parity 0 lies on a ladder or in the core. -/
lemma cov0 (q : ℕ) (hq : 7 ≤ q) (P : ℕ → Prop)
    (h0_0 : ∀ j, j < 2*q-2 → P (6*q+6 + 1*j))
    (h0_1 : ∀ j, j < 2*q-2 → P (24*q+11 - 2*j))
    (h0_2 : ∀ j, j < 2*q-2 → P (18*q+15 + 1*j))
    (h1_0 : ∀ j, j < 2*q-3 → P (6 + 2*j))
    (h1_1 : ∀ j, j < 2*q-3 → P (6*q+1 - 1*j))
    (h1_2 : ∀ j, j < 2*q-3 → P (18*q+9 - 1*j))
    (h2_0 : ∀ j, j < 2*q-2 → P (10*q+4 - 1*j))
    (h2_1 : ∀ j, j < 2*q-2 → P (5 + 2*j))
    (h2_2 : ∀ j, j < 2*q-2 → P (14*q+7 - 1*j))
    (h3_0 : ∀ j, j < 2*q-3 → P (10*q+9 + 1*j))
    (h3_1 : ∀ j, j < 2*q-3 → P (24*q+10 - 2*j))
    (h3_2 : ∀ j, j < 2*q-3 → P (14*q+13 + 1*j))
    (k4_0 : P (4)) (k4_1 : P (6*q+2)) (k4_2 : P (18*q+10)) (k5_0 : P (20*q+16)) (k5_1 : P (4*q+4)) (k5_2 : P (24*q+12)) (k6_0 : P (3)) (k6_1 : P (12*q+7)) (k6_2 : P (12*q+6)) (k7_0 : P (4*q)) (k7_1 : P (6*q+4)) (k7_2 : P (14*q+12)) (k8_0 : P (14*q+8)) (k8_1 : P (16*q+10)) (k8_2 : P (18*q+14)) (k9_0 : P (6*q+3)) (k9_1 : P (4*q+2)) (k9_2 : P (14*q+11)) (k10_0 : P (2)) (k10_1 : P (14*q+9)) (k10_2 : P (10*q+5)) (k11_0 : P (8*q+6)) (k11_1 : P (24*q+14)) (k11_2 : P (16*q+12)) (k12_0 : P (10*q+7)) (k12_1 : P (4*q+1)) (k12_2 : P (10*q+8)) (k13_0 : P (18*q+11)) (k13_1 : P (14*q+10)) (k13_2 : P (16*q+11)) (k14_0 : P (12*q+8)) (k14_1 : P (4*q+3)) (k14_2 : P (8*q+5)) (k15_0 : P (8*q+4)) (k15_1 : P (20*q+13)) (k15_2 : P (20*q+15)) (k16_0 : P (20*q+14)) (k16_1 : P (10*q+6)) (k16_2 : P (18*q+12)) (k17_0 : P (24*q+13)) (k17_1 : P (24*q+16)) (k18_0 : P (6*q+5)) (k18_1 : P (24*q+17)) (k19_0 : P (12*q+9)) (k19_1 : P (24*q+18)) (k20_0 : P (18*q+13)) (k20_1 : P (24*q+19))
    (x : ℕ) (hx : dom (24*q+16) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 6) ∨ (6 ≤ x ∧ x < 4*q-1) ∨ (4*q-1 ≤ x ∧ x < 4*q+5) ∨ (4*q+5 ≤ x ∧ x < 6*q+2) ∨ (6*q+2 ≤ x ∧ x < 6*q+6) ∨ (6*q+6 ≤ x ∧ x < 8*q+4) ∨ (8*q+4 ≤ x ∧ x < 8*q+7) ∨ (8*q+7 ≤ x ∧ x < 10*q+5) ∨ (10*q+5 ≤ x ∧ x < 10*q+9) ∨ (10*q+9 ≤ x ∧ x < 12*q+6) ∨ (12*q+6 ≤ x ∧ x < 12*q+10) ∨ (12*q+10 ≤ x ∧ x < 14*q+8) ∨ (14*q+8 ≤ x ∧ x < 14*q+13) ∨ (14*q+13 ≤ x ∧ x < 16*q+10) ∨ (16*q+10 ≤ x ∧ x < 16*q+13) ∨ (16*q+13 ≤ x ∧ x < 18*q+10) ∨ (18*q+10 ≤ x ∧ x < 18*q+15) ∨ (18*q+15 ≤ x ∧ x < 20*q+13) ∨ (20*q+13 ≤ x ∧ x < 20*q+18) ∨ (20*q+18 ≤ x ∧ x < 24*q+11) ∨ (24*q+11 ≤ x ∧ x < 24*q+15) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 by omega) with e | e | e | e
      · exact cst k10_0 (by omega)
      · exact cst k6_0 (by omega)
      · exact cst k4_0 (by omega)
      · exact cst (h2_1 (0) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_0 ((x-(6))/2) (by omega)) (by omega)
      · exact cst (h2_1 ((x-(5))/2) (by omega)) (by omega)
      · exact cst (h1_0 ((x-(6))/2) (by omega)) (by omega)
      · exact cst (h2_1 ((x-(5))/2) (by omega)) (by omega)
    · rcases (show x = 4*q-1 ∨ x = 4*q ∨ x = 4*q+1 ∨ x = 4*q+2 ∨ x = 4*q+3 ∨ x = 4*q+4 by omega) with e | e | e | e | e | e
      · exact cst (h2_1 (2*q-3) (by omega)) (by omega)
      · exact cst k7_0 (by omega)
      · exact cst k12_1 (by omega)
      · exact cst k9_1 (by omega)
      · exact cst k14_1 (by omega)
      · exact cst k5_1 (by omega)
    · exact cst (h1_1 (((6*q+1)-x)) (by omega)) (by omega)
    · rcases (show x = 6*q+2 ∨ x = 6*q+3 ∨ x = 6*q+4 ∨ x = 6*q+5 by omega) with e | e | e | e
      · exact cst k4_1 (by omega)
      · exact cst k9_0 (by omega)
      · exact cst k7_1 (by omega)
      · exact cst k18_0 (by omega)
    · exact cst (h0_0 ((x-(6*q+6))) (by omega)) (by omega)
    · rcases (show x = 8*q+4 ∨ x = 8*q+5 ∨ x = 8*q+6 by omega) with e | e | e
      · exact cst k15_0 (by omega)
      · exact cst k14_2 (by omega)
      · exact cst k11_0 (by omega)
    · exact cst (h2_0 (((10*q+4)-x)) (by omega)) (by omega)
    · rcases (show x = 10*q+5 ∨ x = 10*q+6 ∨ x = 10*q+7 ∨ x = 10*q+8 by omega) with e | e | e | e
      · exact cst k10_2 (by omega)
      · exact cst k16_1 (by omega)
      · exact cst k12_0 (by omega)
      · exact cst k12_2 (by omega)
    · exact cst (h3_0 ((x-(10*q+9))) (by omega)) (by omega)
    · rcases (show x = 12*q+6 ∨ x = 12*q+7 ∨ x = 12*q+8 ∨ x = 12*q+9 by omega) with e | e | e | e
      · exact cst k6_2 (by omega)
      · exact cst k6_1 (by omega)
      · exact cst k14_0 (by omega)
      · exact cst k19_0 (by omega)
    · exact cst (h2_2 (((14*q+7)-x)) (by omega)) (by omega)
    · rcases (show x = 14*q+8 ∨ x = 14*q+9 ∨ x = 14*q+10 ∨ x = 14*q+11 ∨ x = 14*q+12 by omega) with e | e | e | e | e
      · exact cst k8_0 (by omega)
      · exact cst k10_1 (by omega)
      · exact cst k13_1 (by omega)
      · exact cst k9_2 (by omega)
      · exact cst k7_2 (by omega)
    · exact cst (h3_2 ((x-(14*q+13))) (by omega)) (by omega)
    · rcases (show x = 16*q+10 ∨ x = 16*q+11 ∨ x = 16*q+12 by omega) with e | e | e
      · exact cst k8_1 (by omega)
      · exact cst k13_2 (by omega)
      · exact cst k11_2 (by omega)
    · exact cst (h1_2 (((18*q+9)-x)) (by omega)) (by omega)
    · rcases (show x = 18*q+10 ∨ x = 18*q+11 ∨ x = 18*q+12 ∨ x = 18*q+13 ∨ x = 18*q+14 by omega) with e | e | e | e | e
      · exact cst k4_2 (by omega)
      · exact cst k13_0 (by omega)
      · exact cst k16_2 (by omega)
      · exact cst k20_0 (by omega)
      · exact cst k8_2 (by omega)
    · exact cst (h0_2 ((x-(18*q+15))) (by omega)) (by omega)
    · rcases (show x = 20*q+13 ∨ x = 20*q+14 ∨ x = 20*q+15 ∨ x = 20*q+16 ∨ x = 20*q+17 by omega) with e | e | e | e | e
      · exact cst k15_1 (by omega)
      · exact cst k16_0 (by omega)
      · exact cst k15_2 (by omega)
      · exact cst k5_0 (by omega)
      · exact cst (h0_1 (2*q-3) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h3_1 (((24*q+10)-x)/2) (by omega)) (by omega)
      · exact cst (h0_1 (((24*q+11)-x)/2) (by omega)) (by omega)
      · exact cst (h3_1 (((24*q+10)-x)/2) (by omega)) (by omega)
      · exact cst (h0_1 (((24*q+11)-x)/2) (by omega)) (by omega)
    · rcases (show x = 24*q+11 ∨ x = 24*q+12 ∨ x = 24*q+13 ∨ x = 24*q+14 by omega) with e | e | e | e
      · exact cst (h0_1 (0) (by omega)) (by omega)
      · exact cst k5_2 (by omega)
      · exact cst k17_0 (by omega)
      · exact cst k11_1 (by omega)
  · rcases (show x = 24*q+16 ∨ x = 24*q+17 ∨ x = 24*q+18 ∨ x = 24*q+19 by omega) with e | e | e | e
    · exact cst k17_1 (by omega)
    · exact cst k18_1 (by omega)
    · exact cst k19_1 (by omega)
    · exact cst k20_1 (by omega)

set_option maxHeartbeats 4000000 in
lemma facts0 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (hx : dom (24*q+16) x) : FF (24*q+16) (ph q) (D q) 0 x :=
  cov0 q hq (fun x => FF (24*q+16) (ph q) (D q) 0 x)
    (fun j hj => (f0 q (by omega) (j) hj).1)
    (fun j hj => (f0 q (by omega) (j) hj).2.1)
    (fun j hj => (f0 q (by omega) (j) hj).2.2)
    (fun j hj => (f1 q (by omega) (j) hj).1)
    (fun j hj => (f1 q (by omega) (j) hj).2.1)
    (fun j hj => (f1 q (by omega) (j) hj).2.2)
    (fun j hj => (f2 q (by omega) (j) hj).1)
    (fun j hj => (f2 q (by omega) (j) hj).2.1)
    (fun j hj => (f2 q (by omega) (j) hj).2.2)
    (fun j hj => (f3 q (by omega) (j) hj).1)
    (fun j hj => (f3 q (by omega) (j) hj).2.1)
    (fun j hj => (f3 q (by omega) (j) hj).2.2)
    (f4 q (by omega)).1
    (f4 q (by omega)).2.1
    (f4 q (by omega)).2.2
    (f5 q (by omega)).1
    (f5 q (by omega)).2.1
    (f5 q (by omega)).2.2
    (f6 q (by omega)).1
    (f6 q (by omega)).2.1
    (f6 q (by omega)).2.2
    (f7 q (by omega)).1
    (f7 q (by omega)).2.1
    (f7 q (by omega)).2.2
    (f8 q (by omega)).1
    (f8 q (by omega)).2.1
    (f8 q (by omega)).2.2
    (f9 q (by omega)).1
    (f9 q (by omega)).2.1
    (f9 q (by omega)).2.2
    (f10 q (by omega)).1
    (f10 q (by omega)).2.1
    (f10 q (by omega)).2.2
    (f11 q (by omega)).1
    (f11 q (by omega)).2.1
    (f11 q (by omega)).2.2
    (f12 q (by omega)).1
    (f12 q (by omega)).2.1
    (f12 q (by omega)).2.2
    (f13 q (by omega)).1
    (f13 q (by omega)).2.1
    (f13 q (by omega)).2.2
    (f14 q (by omega)).1
    (f14 q (by omega)).2.1
    (f14 q (by omega)).2.2
    (f15 q (by omega)).1
    (f15 q (by omega)).2.1
    (f15 q (by omega)).2.2
    (f16 q (by omega)).1
    (f16 q (by omega)).2.1
    (f16 q (by omega)).2.2
    (f17 q (by omega)).1
    (f17 q (by omega)).2
    (f18 q (by omega)).1
    (f18 q (by omega)).2
    (f19 q (by omega)).1
    (f19 q (by omega)).2
    (f20 q (by omega)).1
    (f20 q (by omega)).2
    x hx

end C1.S2
end

section
open Equiv
namespace C1.S2
open C7

set_option maxHeartbeats 4000000 in
theorem conn0 (q : ℕ) (hq : 7 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q+16) x → R x (ph q 0 x)) :
    ∀ y, dom (24*q+16) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 2*q-2 → R (6*q+6 + 1*j) (6*q+1 - 1*j) := by
    intro j hj
    exact cst (st (6*q+6 + 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 2*q-2 → R (24*q+11 - 2*j) (18*q+10 - 1*j) := by
    intro j hj
    exact cst (st (24*q+11 - 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 2*q-2 → R (18*q+15 + 1*j) (5 + 2*j) := by
    intro j hj
    exact cst (st (18*q+15 + 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 2*q-3 → R (6 + 2*j) (6*q+7 + 1*j) := by
    intro j hj
    exact cst (st (6 + 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 2*q-3 → R (6*q+1 - 1*j) (24*q+10 - 2*j) := by
    intro j hj
    exact cst (st (6*q+1 - 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 2*q-3 → R (18*q+9 - 1*j) (18*q+15 + 1*j) := by
    intro j hj
    exact cst (st (18*q+9 - 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 2*q-2 → R (10*q+4 - 1*j) (10*q+9 + 1*j) := by
    intro j hj
    exact cst (st (10*q+4 - 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 2*q-2 → R (5 + 2*j) (14*q+12 + 1*j) := by
    intro j hj
    exact cst (st (5 + 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 2*q-2 → R (14*q+7 - 1*j) (24*q+11 - 2*j) := by
    intro j hj
    exact cst (st (14*q+7 - 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 2*q-3 → R (10*q+9 + 1*j) (10*q+3 - 1*j) := by
    intro j hj
    exact cst (st (10*q+9 + 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 2*q-3 → R (24*q+10 - 2*j) (14*q+7 - 1*j) := by
    intro j hj
    exact cst (st (24*q+10 - 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 2*q-3 → R (14*q+13 + 1*j) (6 + 2*j) := by
    intro j hj
    exact cst (st (14*q+13 + 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 2 < 2*q-3 → R (6*q+6 + 1*(j+2)) (6*q+6 + 1*(j+1)) := by
    intro j hj
    have w0 : R (6*q+6 + 1*(j+2)) (6*q+1 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+1 - 1*(j+2)) (24*q+10 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (24*q+10 - 2*(j+2)) (14*q+7 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (14*q+7 - 1*(j+2)) (24*q+11 - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w4 : R (24*q+11 - 2*(j+2)) (18*q+10 - 1*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (18*q+10 - 1*(j+2)) (18*q+15 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (18*q+15 + 1*(j+1)) (5 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (14*q+12 + 1*(j+1)) (6 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (6 + 2*(j+0)) (6*q+7 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_0_0 : ∀ j, j + 2 ≤ 2*q-3+0 → R (6*q+6 + 1*(1)) (6*q+6 + 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g0_1 : ∀ j, j + 2 < 2*q-2 → R (24*q+11 - 2*(j+2)) (24*q+11 - 2*(j+1)) := by
    intro j hj
    have w0 : R (24*q+11 - 2*(j+2)) (18*q+10 - 1*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+10 - 1*(j+2)) (18*q+15 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+15 + 1*(j+1)) (5 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (14*q+12 + 1*(j+1)) (6 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (6 + 2*(j+0)) (6*q+7 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (6*q+7 + 1*(j+0)) (6*q+1 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (6*q+1 - 1*(j+1)) (24*q+10 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (24*q+10 - 2*(j+1)) (14*q+7 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (14*q+7 - 1*(j+1)) (24*q+11 - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_1_0 : ∀ j, j + 2 ≤ 2*q-2+0 → R (24*q+11 - 2*(1)) (24*q+11 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 2*q-3 → R (18*q+15 + 1*(j+1)) (18*q+15 + 1*(j+0)) := by
    intro j hj
    have w0 : R (18*q+15 + 1*(j+1)) (5 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (14*q+12 + 1*(j+1)) (6 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (6 + 2*(j+0)) (6*q+7 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (6*q+7 + 1*(j+0)) (6*q+1 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (6*q+1 - 1*(j+1)) (24*q+10 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (24*q+10 - 2*(j+1)) (14*q+7 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (14*q+7 - 1*(j+1)) (24*q+11 - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (24*q+11 - 2*(j+1)) (18*q+10 - 1*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (18*q+10 - 1*(j+1)) (18*q+15 + 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 2*q-3+0 → R (18*q+15 + 1*(0)) (18*q+15 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 1 < 2*q-4 → R (6 + 2*(j+1)) (6 + 2*(j+0)) := by
    intro j hj
    have w0 : R (6 + 2*(j+1)) (6*q+7 + 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+7 + 1*(j+1)) (6*q+1 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+1 - 1*(j+2)) (24*q+10 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (24*q+10 - 2*(j+2)) (14*q+7 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w4 : R (14*q+7 - 1*(j+2)) (24*q+11 - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (24*q+11 - 2*(j+2)) (18*q+10 - 1*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (18*q+10 - 1*(j+2)) (18*q+15 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (18*q+15 + 1*(j+1)) (5 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (14*q+12 + 1*(j+1)) (6 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_0_0 : ∀ j, j + 1 ≤ 2*q-4+0 → R (6 + 2*(0)) (6 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_1 : ∀ j, j + 2 < 2*q-3 → R (6*q+1 - 1*(j+2)) (6*q+1 - 1*(j+1)) := by
    intro j hj
    have w0 : R (6*q+1 - 1*(j+2)) (24*q+10 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (24*q+10 - 2*(j+2)) (14*q+7 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (14*q+7 - 1*(j+2)) (24*q+11 - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (24*q+11 - 2*(j+2)) (18*q+10 - 1*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w4 : R (18*q+10 - 1*(j+2)) (18*q+15 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (18*q+15 + 1*(j+1)) (5 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (14*q+12 + 1*(j+1)) (6 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (6 + 2*(j+0)) (6*q+7 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (6*q+7 + 1*(j+0)) (6*q+1 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_1_0 : ∀ j, j + 2 ≤ 2*q-3+0 → R (6*q+1 - 1*(1)) (6*q+1 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 2*q-3 → R (18*q+9 - 1*(j+1)) (18*q+9 - 1*(j+0)) := by
    intro j hj
    have w0 : R (18*q+9 - 1*(j+1)) (18*q+15 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+15 + 1*(j+1)) (5 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (14*q+12 + 1*(j+1)) (6 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (6 + 2*(j+0)) (6*q+7 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (6*q+7 + 1*(j+0)) (6*q+1 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (6*q+1 - 1*(j+1)) (24*q+10 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (24*q+10 - 2*(j+1)) (14*q+7 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (14*q+7 - 1*(j+1)) (24*q+11 - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (24*q+11 - 2*(j+1)) (18*q+10 - 1*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 2*q-3+0 → R (18*q+9 - 1*(0)) (18*q+9 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 2*q-3 → R (10*q+4 - 1*(j+0)) (10*q+4 - 1*(j+1)) := by
    intro j hj
    have w0 : R (10*q+4 - 1*(j+0)) (10*q+9 + 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (10*q+9 + 1*(j+0)) (10*q+3 - 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 2*q-3+0 → R (10*q+4 - 1*(0)) (10*q+4 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 1 < 2*q-3 → R (5 + 2*(j+1)) (5 + 2*(j+0)) := by
    intro j hj
    have w0 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (14*q+12 + 1*(j+1)) (6 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (6 + 2*(j+0)) (6*q+7 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+7 + 1*(j+0)) (6*q+1 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (6*q+1 - 1*(j+1)) (24*q+10 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (24*q+10 - 2*(j+1)) (14*q+7 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (14*q+7 - 1*(j+1)) (24*q+11 - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (24*q+11 - 2*(j+1)) (18*q+10 - 1*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (18*q+10 - 1*(j+1)) (18*q+15 + 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (18*q+15 + 1*(j+0)) (5 + 2*(j+0)) := cst (e0_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_1_0 : ∀ j, j + 1 ≤ 2*q-3+0 → R (5 + 2*(0)) (5 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_2 : ∀ j, j + 2 < 2*q-2 → R (14*q+7 - 1*(j+2)) (14*q+7 - 1*(j+1)) := by
    intro j hj
    have w0 : R (14*q+7 - 1*(j+2)) (24*q+11 - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (24*q+11 - 2*(j+2)) (18*q+10 - 1*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+10 - 1*(j+2)) (18*q+15 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+15 + 1*(j+1)) (5 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (14*q+12 + 1*(j+1)) (6 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (6 + 2*(j+0)) (6*q+7 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (6*q+7 + 1*(j+0)) (6*q+1 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (6*q+1 - 1*(j+1)) (24*q+10 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (24*q+10 - 2*(j+1)) (14*q+7 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_2_0 : ∀ j, j + 2 ≤ 2*q-2+0 → R (14*q+7 - 1*(1)) (14*q+7 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 2*q-4 → R (10*q+9 + 1*(j+0)) (10*q+9 + 1*(j+1)) := by
    intro j hj
    have w0 : R (10*q+9 + 1*(j+0)) (10*q+3 - 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (10*q+3 - 1*(j+0)) (10*q+9 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 2*q-4+0 → R (10*q+9 + 1*(0)) (10*q+9 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 2 < 2*q-3 → R (24*q+10 - 2*(j+2)) (24*q+10 - 2*(j+1)) := by
    intro j hj
    have w0 : R (24*q+10 - 2*(j+2)) (14*q+7 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (14*q+7 - 1*(j+2)) (24*q+11 - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (24*q+11 - 2*(j+2)) (18*q+10 - 1*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+10 - 1*(j+2)) (18*q+15 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (18*q+15 + 1*(j+1)) (5 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (14*q+12 + 1*(j+1)) (6 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (6 + 2*(j+0)) (6*q+7 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (6*q+7 + 1*(j+0)) (6*q+1 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (6*q+1 - 1*(j+1)) (24*q+10 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_1_0 : ∀ j, j + 2 ≤ 2*q-3+0 → R (24*q+10 - 2*(1)) (24*q+10 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_2 : ∀ j, j + 1 < 2*q-4 → R (14*q+13 + 1*(j+1)) (14*q+13 + 1*(j+0)) := by
    intro j hj
    have w0 : R (14*q+13 + 1*(j+1)) (6 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6 + 2*(j+1)) (6*q+7 + 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+7 + 1*(j+1)) (6*q+1 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+1 - 1*(j+2)) (24*q+10 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w4 : R (24*q+10 - 2*(j+2)) (14*q+7 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (14*q+7 - 1*(j+2)) (24*q+11 - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (24*q+11 - 2*(j+2)) (18*q+10 - 1*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (18*q+10 - 1*(j+2)) (18*q+15 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (18*q+15 + 1*(j+1)) (5 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_2_0 : ∀ j, j + 1 ≤ 2*q-4+0 → R (14*q+13 + 1*(0)) (14*q+13 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (14*q+11) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l10 q (by omega)).1 : R (2) (14*q+11))
  have n2 : R 2 (16*q+12) := tr n0 (hR.symm (cst (st (16*q+12) (by unfold dom; omega)) rfl (l11 q (by omega)).2.2 : R (16*q+12) (2)))
  have n3 : R 2 (20*q+14) := tr n1 (cst (st (14*q+11) (by unfold dom; omega)) rfl (l9 q (by omega)).2.2 : R (14*q+11) (20*q+14))
  have n4 : R 2 (20*q+13) := tr n2 (hR.symm (cst (st (20*q+13) (by unfold dom; omega)) rfl (l15 q (by omega)).2.1 : R (20*q+13) (16*q+12)))
  have n5 : R 2 (6*q+4) := tr n3 (cst (st (20*q+14) (by unfold dom; omega)) rfl (l16 q (by omega)).1 : R (20*q+14) (6*q+4))
  have n6 : R 2 (8*q+5) := tr n4 (hR.symm (cst (st (8*q+5) (by unfold dom; omega)) rfl (l14 q (by omega)).2.2 : R (8*q+5) (20*q+13)))
  have n7 : R 2 (20*q+16) := tr n5 (cst (st (6*q+4) (by unfold dom; omega)) rfl (l7 q (by omega)).2.1 : R (6*q+4) (20*q+16))
  have n8 : R 2 (18*q+11) := tr n6 (hR.symm (cst (st (18*q+11) (by unfold dom; omega)) rfl (l13 q (by omega)).1 : R (18*q+11) (8*q+5)))
  have n9 : R 2 (4) := tr n7 (cst (st (20*q+16) (by unfold dom; omega)) rfl (l5 q (by omega)).1 : R (20*q+16) (4))
  have n10 : R 2 (24*q+17) := tr n8 (hR.symm (cst (st (24*q+17) (by unfold dom; omega)) rfl (l18 q (by omega)).2 : R (24*q+17) (18*q+11)))
  have n11 : R 2 (6*q+6) := tr n9 (cst (st (4) (by unfold dom; omega)) rfl (l4 q (by omega)).1 : R (4) (6*q+6))
  have n12 : R 2 (6*q+5) := tr n10 (hR.symm (cst (st (6*q+5) (by unfold dom; omega)) rfl (l18 q (by omega)).1 : R (6*q+5) (24*q+17)))
  have n13 : R 2 (6*q+1) := tr n11 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (6*q+6) (6*q+1))
  have n14 : R 2 (14*q+10) := tr n12 (hR.symm (cst (st (14*q+10) (by unfold dom; omega)) rfl (l13 q (by omega)).2.1 : R (14*q+10) (6*q+5)))
  have n15 : R 2 (24*q+10) := tr n13 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (6*q+1) (24*q+10))
  have n16 : R 2 (18*q+12) := tr n14 (hR.symm (cst (st (18*q+12) (by unfold dom; omega)) rfl (l16 q (by omega)).2.2 : R (18*q+12) (14*q+10)))
  have n17 : R 2 (14*q+7) := tr n15 (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (24*q+10) (14*q+7))
  have n18 : R 2 (14*q+12) := tr n16 (hR.symm (cst (st (14*q+12) (by unfold dom; omega)) rfl (l7 q (by omega)).2.2 : R (14*q+12) (18*q+12)))
  have n19 : R 2 (24*q+11) := tr n17 (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (14*q+7) (24*q+11))
  have n20 : R 2 (5) := tr n18 (hR.symm (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (5) (14*q+12)))
  have n21 : R 2 (18*q+10) := tr n19 (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (24*q+11) (18*q+10))
  have n22 : R 2 (4*q-3) := tr n20 (cst (G2_1_0 (2*q-4) (by omega)) (by omega) (by omega) : R (5) (4*q-3))
  have n23 : R 2 (18*q+15) := tr n20 (hR.symm (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (18*q+15) (5)))
  have n24 : R 2 (18*q+14) := tr n21 (cst (st (18*q+10) (by unfold dom; omega)) rfl (l4 q (by omega)).2.2 : R (18*q+10) (18*q+14))
  have n25 : R 2 (16*q+8) := tr n22 (cst (e2_1 (2*q-4) (by omega)) (by omega) (by omega) : R (4*q-3) (16*q+8))
  have n26 : R 2 (20*q+11) := tr n22 (hR.symm (cst (e0_2 (2*q-4) (by omega)) (by omega) (by omega) : R (20*q+11) (4*q-3)))
  have n27 : R 2 (18*q+9) := tr n23 (hR.symm (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (18*q+9) (18*q+15)))
  have n28 : R 2 (8*q+6) := tr n24 (cst (st (18*q+14) (by unfold dom; omega)) rfl (l8 q (by omega)).2.2 : R (18*q+14) (8*q+6))
  have n29 : R 2 (14*q+13) := tr n25 (hR.symm (cst (G3_2_0 (2*q-5) (by omega)) (by omega) (by omega) : R (14*q+13) (16*q+8)))
  have n30 : R 2 (16*q+13) := tr n26 (hR.symm (cst (e1_2 (2*q-4) (by omega)) (by omega) (by omega) : R (16*q+13) (20*q+11)))
  have n31 : R 2 (24*q+9) := tr n27 (hR.symm (cst (e0_1 (1) (by omega)) (by omega) (by omega) : R (24*q+9) (18*q+9)))
  have n32 : R 2 (8*q+4) := tr n28 (cst (st (8*q+6) (by unfold dom; omega)) rfl (l11 q (by omega)).1 : R (8*q+6) (8*q+4))
  have n33 : R 2 (6) := tr n29 (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (14*q+13) (6))
  have n34 : R 2 (20*q+17) := tr n30 (hR.symm (cst (e0_1 (2*q-3) (by omega)) (by omega) (by omega) : R (20*q+17) (16*q+13)))
  have n35 : R 2 (14*q+6) := tr n31 (hR.symm (cst (e2_2 (1) (by omega)) (by omega) (by omega) : R (14*q+6) (24*q+9)))
  have n36 : R 2 (4*q+1) := tr n32 (cst (st (8*q+4) (by unfold dom; omega)) rfl (l15 q (by omega)).1 : R (8*q+4) (4*q+1))
  have n37 : R 2 (6*q+7) := tr n33 (cst (e1_0 (0) (by omega)) (by omega) (by omega) : R (6) (6*q+7))
  have n38 : R 2 (12*q+10) := tr n34 (hR.symm (cst (e2_2 (2*q-3) (by omega)) (by omega) (by omega) : R (12*q+10) (20*q+17)))
  have n39 : R 2 (24*q+8) := tr n35 (hR.symm (cst (e3_1 (1) (by omega)) (by omega) (by omega) : R (24*q+8) (14*q+6)))
  have n40 : R 2 (14*q+9) := tr n36 (cst (st (4*q+1) (by unfold dom; omega)) rfl (l12 q (by omega)).2.1 : R (4*q+1) (14*q+9))
  have n41 : R 2 (6*q) := tr n37 (cst (e0_0 (1) (by omega)) (by omega) (by omega) : R (6*q+7) (6*q))
  have n42 : R 2 (3) := tr n38 (hR.symm (cst (st (3) (by unfold dom; omega)) rfl (l6 q (by omega)).1 : R (3) (12*q+10)))
  have n43 : R 2 (24*q+14) := tr n40 (cst (st (14*q+9) (by unfold dom; omega)) rfl (l10 q (by omega)).2.1 : R (14*q+9) (24*q+14))
  have n44 : R 2 (24*q+16) := tr n42 (hR.symm (cst (st (24*q+16) (by unfold dom; omega)) rfl (l17 q (by omega)).2 : R (24*q+16) (3)))
  have n45 : R 2 (16*q+10) := tr n43 (cst (st (24*q+14) (by unfold dom; omega)) rfl (l11 q (by omega)).2.1 : R (24*q+14) (16*q+10))
  have n46 : R 2 (24*q+13) := tr n44 (hR.symm (cst (st (24*q+13) (by unfold dom; omega)) rfl (l17 q (by omega)).1 : R (24*q+13) (24*q+16)))
  have n47 : R 2 (10*q+8) := tr n45 (cst (st (16*q+10) (by unfold dom; omega)) rfl (l8 q (by omega)).2.1 : R (16*q+10) (10*q+8))
  have n48 : R 2 (12*q+7) := tr n46 (hR.symm (cst (st (12*q+7) (by unfold dom; omega)) rfl (l6 q (by omega)).2.1 : R (12*q+7) (24*q+13)))
  have n49 : R 2 (20*q+15) := tr n47 (cst (st (10*q+8) (by unfold dom; omega)) rfl (l12 q (by omega)).2.2 : R (10*q+8) (20*q+15))
  have n50 : R 2 (24*q+18) := tr n48 (hR.symm (cst (st (24*q+18) (by unfold dom; omega)) rfl (l19 q (by omega)).2 : R (24*q+18) (12*q+7)))
  have n51 : R 2 (4*q+3) := tr n49 (cst (st (20*q+15) (by unfold dom; omega)) rfl (l15 q (by omega)).2.2 : R (20*q+15) (4*q+3))
  have n52 : R 2 (12*q+9) := tr n50 (hR.symm (cst (st (12*q+9) (by unfold dom; omega)) rfl (l19 q (by omega)).1 : R (12*q+9) (24*q+18)))
  have n53 : R 2 (12*q+8) := tr n51 (cst (st (4*q+3) (by unfold dom; omega)) rfl (l14 q (by omega)).2.1 : R (4*q+3) (12*q+8))
  have n54 : R 2 (12*q+6) := tr n52 (hR.symm (cst (st (12*q+6) (by unfold dom; omega)) rfl (l6 q (by omega)).2.2 : R (12*q+6) (12*q+9)))
  have n55 : R 2 (16*q+11) := tr n53 (cst (st (12*q+8) (by unfold dom; omega)) rfl (l14 q (by omega)).1 : R (12*q+8) (16*q+11))
  have n56 : R 2 (8*q+7) := tr n54 (hR.symm (cst (e2_0 (2*q-3) (by omega)) (by omega) (by omega) : R (8*q+7) (12*q+6)))
  have n57 : R 2 (10*q+6) := tr n55 (cst (st (16*q+11) (by unfold dom; omega)) rfl (l13 q (by omega)).2.2 : R (16*q+11) (10*q+6))
  have n58 : R 2 (10*q+4) := tr n56 (hR.symm (cst (G2_0_0 (2*q-3) (by omega)) (by omega) (by omega) : R (10*q+4) (8*q+7)))
  have n59 : R 2 (4*q+2) := tr n57 (cst (st (10*q+6) (by unfold dom; omega)) rfl (l16 q (by omega)).2.1 : R (10*q+6) (4*q+2))
  have n60 : R 2 (4*q) := tr n58 (hR.symm (cst (st (4*q) (by unfold dom; omega)) rfl (l7 q (by omega)).1 : R (4*q) (10*q+4)))
  have n61 : R 2 (10*q+9) := tr n58 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (10*q+4) (10*q+9))
  have n62 : R 2 (18*q+13) := tr n59 (cst (st (4*q+2) (by unfold dom; omega)) rfl (l9 q (by omega)).2.1 : R (4*q+2) (18*q+13))
  have n63 : R 2 (4*q+4) := tr n60 (hR.symm (cst (st (4*q+4) (by unfold dom; omega)) rfl (l5 q (by omega)).2.1 : R (4*q+4) (4*q)))
  have n64 : R 2 (24*q+19) := tr n62 (cst (st (18*q+13) (by unfold dom; omega)) rfl (l20 q (by omega)).1 : R (18*q+13) (24*q+19))
  have n65 : R 2 (8*q+3) := tr n63 (hR.symm (cst (e0_0 (2*q-3) (by omega)) (by omega) (by omega) : R (8*q+3) (4*q+4)))
  have n66 : R 2 (6*q+3) := tr n64 (cst (st (24*q+19) (by unfold dom; omega)) rfl (l20 q (by omega)).2 : R (24*q+19) (6*q+3))
  have n67 : R 2 (4*q-2) := tr n65 (hR.symm (cst (e1_0 (2*q-4) (by omega)) (by omega) (by omega) : R (4*q-2) (8*q+3)))
  have n68 : R 2 (10*q+5) := tr n66 (cst (st (6*q+3) (by unfold dom; omega)) rfl (l9 q (by omega)).1 : R (6*q+3) (10*q+5))
  have n69 : R 2 (16*q+9) := tr n67 (hR.symm (cst (e3_2 (2*q-4) (by omega)) (by omega) (by omega) : R (16*q+9) (4*q-2)))
  have n70 : R 2 (10*q+7) := tr n68 (cst (st (10*q+5) (by unfold dom; omega)) rfl (l10 q (by omega)).2.2 : R (10*q+5) (10*q+7))
  have n71 : R 2 (4*q-1) := tr n69 (hR.symm (cst (e2_1 (2*q-3) (by omega)) (by omega) (by omega) : R (4*q-1) (16*q+9)))
  have n72 : R 2 (14*q+8) := tr n70 (cst (st (10*q+7) (by unfold dom; omega)) rfl (l12 q (by omega)).1 : R (10*q+7) (14*q+8))
  have n73 : R 2 (20*q+12) := tr n71 (hR.symm (cst (e0_2 (2*q-3) (by omega)) (by omega) (by omega) : R (20*q+12) (4*q-1)))
  have n74 : R 2 (6*q+2) := tr n72 (cst (st (14*q+8) (by unfold dom; omega)) rfl (l8 q (by omega)).1 : R (14*q+8) (6*q+2))
  have n75 : R 2 (24*q+12) := tr n73 (hR.symm (cst (st (24*q+12) (by unfold dom; omega)) rfl (l5 q (by omega)).2.2 : R (24*q+12) (20*q+12)))
  have A0_0 : ∀ j, j < 2*q-2 → R 2 (6*q+6 + 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 2*q-4) ∨ j = 0 ∨ j = 2*q-3 by omega) with e | e | e
    · exact tr n37 (cst (G0_0_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n11 rfl (by omega)
    · exact cst n65 rfl (by omega)
  have A0_1 : ∀ j, j < 2*q-2 → R 2 (24*q+11 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 2*q-3) ∨ j = 0 by omega) with e | e
    · exact tr n31 (cst (G0_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n19 rfl (by omega)
  have A0_2 : ∀ j, j < 2*q-2 → R 2 (18*q+15 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) ∨ j = 2*q-3 by omega) with e | e
    · exact tr n23 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n73 rfl (by omega)
  have A1_0 : ∀ j, j < 2*q-3 → R 2 (6 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-5) ∨ j = 2*q-4 by omega) with e | e
    · exact tr n33 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n67 rfl (by omega)
  have A1_1 : ∀ j, j < 2*q-3 → R 2 (6*q+1 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 2*q-4) ∨ j = 0 by omega) with e | e
    · exact tr n41 (cst (G1_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n13 rfl (by omega)
  have A1_2 : ∀ j, j < 2*q-3 → R 2 (18*q+9 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n27 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 2*q-2 → R 2 (10*q+4 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-3) by omega) with e
    · exact tr n58 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < 2*q-2 → R 2 (5 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) ∨ j = 2*q-3 by omega) with e | e
    · exact tr n20 (cst (G2_1_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n71 rfl (by omega)
  have A2_2 : ∀ j, j < 2*q-2 → R 2 (14*q+7 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 2*q-3) ∨ j = 0 by omega) with e | e
    · exact tr n35 (cst (G2_2_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n17 rfl (by omega)
  have A3_0 : ∀ j, j < 2*q-3 → R 2 (10*q+9 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n61 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_1 : ∀ j, j < 2*q-3 → R 2 (24*q+10 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 2*q-4) ∨ j = 0 by omega) with e | e
    · exact tr n39 (cst (G3_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n15 rfl (by omega)
  have A3_2 : ∀ j, j < 2*q-3 → R 2 (14*q+13 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-5) ∨ j = 2*q-4 by omega) with e | e
    · exact tr n29 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n69 rfl (by omega)
  exact cov0 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n9 n74 n21 n7 n63 n75 n42 n48 n54 n60 n5 n18 n72 n45 n24 n66 n59 n1 n0 n40 n68 n28 n43 n2 n70 n36 n47 n8 n14 n55 n53 n51 n6 n32 n4 n49 n3 n57 n16 n46 n44 n12 n10 n52 n50 n62 n64

end C1.S2
end

section
open Equiv
namespace C1.S2
open C7

set_option maxHeartbeats 4000000 in
lemma apx (q : ℕ) (hq : 7 ≤ q) : ∀ j < 4, ∀ p < 1, 2 ≤ D q j p ∧ D q j p + 2 ≤ 24*q+16 ∧ 
    ph q ((p + D q j p) % 1) (24*q+16 + j) = 24*q+16 - D q j p := by
  intro j hj p hp
  interval_cases j <;> interval_cases p
  · have e : D q 0 0 = 24*q+13 := by unfold D; simp
    rw [e, show (0 + (24*q+13)) % 1 = 0 by omega]
    refine ⟨by omega, by omega, ?_⟩
    exact (l17 q (by omega)).2.trans (by omega)
  · have e : D q 1 0 = 6*q+5 := by unfold D; simp
    rw [e, show (0 + (6*q+5)) % 1 = 0 by omega]
    refine ⟨by omega, by omega, ?_⟩
    exact (l18 q (by omega)).2.trans (by omega)
  · have e : D q 2 0 = 12*q+9 := by unfold D; simp
    rw [e, show (0 + (12*q+9)) % 1 = 0 by omega]
    refine ⟨by omega, by omega, ?_⟩
    exact (l19 q (by omega)).2.trans (by omega)
  · have e : D q 3 0 = 18*q+13 := by unfold D; simp
    rw [e, show (0 + (18*q+13)) % 1 = 0 by omega]
    refine ⟨by omega, by omega, ?_⟩
    exact (l20 q (by omega)).2.trans (by omega)

set_option maxHeartbeats 4000000 in
lemma sums (q : ℕ) (hq : 7 ≤ q) : ∀ j < 4, Nat.gcd (D q j 0) (24*q+16) = 1 := by
  intro j hj
  interval_cases j
  · have e : D q 0 0 = 24*q+13 := by unfold D; simp
    rw [e]; exact gcd_one 1 1 3 (by omega) (by omega) (fun g h1 h2 h3 => by interval_cases g <;> omega)
  · have e : D q 1 0 = 6*q+5 := by unfold D; simp
    rw [e]; exact gcd_one 4 1 4 (by omega) (by omega) (fun g h1 h2 h3 => by interval_cases g <;> omega)
  · have e : D q 2 0 = 12*q+9 := by unfold D; simp
    rw [e]; exact gcd_one 2 1 2 (by omega) (by omega) (fun g h1 h2 h3 => by interval_cases g <;> omega)
  · have e : D q 3 0 = 18*q+13 := by unfold D; simp
    rw [e]; exact gcd_one 4 3 4 (by omega) (by omega) (fun g h1 h2 h3 => by interval_cases g <;> omega)

set_option maxHeartbeats 4000000 in
theorem bas (q : ℕ) (hq : 7 ≤ q) : Bas (24*q+16) (ph q) (D q) where
  ev := by omega
  big := by omega
  z := by
    intro p x hx
    unfold ph
    · exact z0 q (by omega) x hx
  F := by
    intro p hp x hx
    interval_cases p
    · exact facts0 q hq x hx
  A := apx q hq
  S := sums q hq
  C := by
    intro p hp R hR st x y hx hy
    interval_cases p
    · exact hR.trans (hR.symm (conn0 q hq R hR st x hx)) (conn0 q hq R hR st y hy)

end C1.S2
end

section
open Equiv
namespace C1.S2
open C7

set_option maxHeartbeats 4000000 in
theorem connH0 (q : ℕ) (hq : 7 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q+16) x → x ≠ 6*q+5 → x ≠ 24*q+16 → x ≠ 24*q+19 → R x (ph q 0 x)) (a0 : R (6*q+5) (6*q+3)) (a1 : R (24*q+16) (24*q+17)) (a2 : R (24*q+19) (3)) :
    ∀ y, dom (24*q+16) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 2*q-2 → R (6*q+6 + 1*j) (6*q+1 - 1*j) := by
    intro j hj
    exact cst (st (6*q+6 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 2*q-2 → R (24*q+11 - 2*j) (18*q+10 - 1*j) := by
    intro j hj
    exact cst (st (24*q+11 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 2*q-2 → R (18*q+15 + 1*j) (5 + 2*j) := by
    intro j hj
    exact cst (st (18*q+15 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 2*q-3 → R (6 + 2*j) (6*q+7 + 1*j) := by
    intro j hj
    exact cst (st (6 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 2*q-3 → R (6*q+1 - 1*j) (24*q+10 - 2*j) := by
    intro j hj
    exact cst (st (6*q+1 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 2*q-3 → R (18*q+9 - 1*j) (18*q+15 + 1*j) := by
    intro j hj
    exact cst (st (18*q+9 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 2*q-2 → R (10*q+4 - 1*j) (10*q+9 + 1*j) := by
    intro j hj
    exact cst (st (10*q+4 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 2*q-2 → R (5 + 2*j) (14*q+12 + 1*j) := by
    intro j hj
    exact cst (st (5 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 2*q-2 → R (14*q+7 - 1*j) (24*q+11 - 2*j) := by
    intro j hj
    exact cst (st (14*q+7 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 2*q-3 → R (10*q+9 + 1*j) (10*q+3 - 1*j) := by
    intro j hj
    exact cst (st (10*q+9 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 2*q-3 → R (24*q+10 - 2*j) (14*q+7 - 1*j) := by
    intro j hj
    exact cst (st (24*q+10 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 2*q-3 → R (14*q+13 + 1*j) (6 + 2*j) := by
    intro j hj
    exact cst (st (14*q+13 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 2 < 2*q-3 → R (6*q+6 + 1*(j+2)) (6*q+6 + 1*(j+1)) := by
    intro j hj
    have w0 : R (6*q+6 + 1*(j+2)) (6*q+1 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+1 - 1*(j+2)) (24*q+10 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (24*q+10 - 2*(j+2)) (14*q+7 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (14*q+7 - 1*(j+2)) (24*q+11 - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w4 : R (24*q+11 - 2*(j+2)) (18*q+10 - 1*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (18*q+10 - 1*(j+2)) (18*q+15 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (18*q+15 + 1*(j+1)) (5 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (14*q+12 + 1*(j+1)) (6 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (6 + 2*(j+0)) (6*q+7 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_0_0 : ∀ j, j + 2 ≤ 2*q-3+0 → R (6*q+6 + 1*(1)) (6*q+6 + 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g0_1 : ∀ j, j + 2 < 2*q-2 → R (24*q+11 - 2*(j+2)) (24*q+11 - 2*(j+1)) := by
    intro j hj
    have w0 : R (24*q+11 - 2*(j+2)) (18*q+10 - 1*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+10 - 1*(j+2)) (18*q+15 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+15 + 1*(j+1)) (5 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (14*q+12 + 1*(j+1)) (6 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (6 + 2*(j+0)) (6*q+7 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (6*q+7 + 1*(j+0)) (6*q+1 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (6*q+1 - 1*(j+1)) (24*q+10 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (24*q+10 - 2*(j+1)) (14*q+7 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (14*q+7 - 1*(j+1)) (24*q+11 - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_1_0 : ∀ j, j + 2 ≤ 2*q-2+0 → R (24*q+11 - 2*(1)) (24*q+11 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 2*q-3 → R (18*q+15 + 1*(j+1)) (18*q+15 + 1*(j+0)) := by
    intro j hj
    have w0 : R (18*q+15 + 1*(j+1)) (5 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (14*q+12 + 1*(j+1)) (6 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (6 + 2*(j+0)) (6*q+7 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (6*q+7 + 1*(j+0)) (6*q+1 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (6*q+1 - 1*(j+1)) (24*q+10 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (24*q+10 - 2*(j+1)) (14*q+7 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (14*q+7 - 1*(j+1)) (24*q+11 - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (24*q+11 - 2*(j+1)) (18*q+10 - 1*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (18*q+10 - 1*(j+1)) (18*q+15 + 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 2*q-3+0 → R (18*q+15 + 1*(0)) (18*q+15 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 1 < 2*q-4 → R (6 + 2*(j+1)) (6 + 2*(j+0)) := by
    intro j hj
    have w0 : R (6 + 2*(j+1)) (6*q+7 + 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+7 + 1*(j+1)) (6*q+1 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+1 - 1*(j+2)) (24*q+10 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (24*q+10 - 2*(j+2)) (14*q+7 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w4 : R (14*q+7 - 1*(j+2)) (24*q+11 - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (24*q+11 - 2*(j+2)) (18*q+10 - 1*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (18*q+10 - 1*(j+2)) (18*q+15 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (18*q+15 + 1*(j+1)) (5 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (14*q+12 + 1*(j+1)) (6 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_0_0 : ∀ j, j + 1 ≤ 2*q-4+0 → R (6 + 2*(0)) (6 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_1 : ∀ j, j + 2 < 2*q-3 → R (6*q+1 - 1*(j+2)) (6*q+1 - 1*(j+1)) := by
    intro j hj
    have w0 : R (6*q+1 - 1*(j+2)) (24*q+10 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (24*q+10 - 2*(j+2)) (14*q+7 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (14*q+7 - 1*(j+2)) (24*q+11 - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (24*q+11 - 2*(j+2)) (18*q+10 - 1*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w4 : R (18*q+10 - 1*(j+2)) (18*q+15 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (18*q+15 + 1*(j+1)) (5 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (14*q+12 + 1*(j+1)) (6 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (6 + 2*(j+0)) (6*q+7 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (6*q+7 + 1*(j+0)) (6*q+1 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_1_0 : ∀ j, j + 2 ≤ 2*q-3+0 → R (6*q+1 - 1*(1)) (6*q+1 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 2*q-3 → R (18*q+9 - 1*(j+1)) (18*q+9 - 1*(j+0)) := by
    intro j hj
    have w0 : R (18*q+9 - 1*(j+1)) (18*q+15 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+15 + 1*(j+1)) (5 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (14*q+12 + 1*(j+1)) (6 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (6 + 2*(j+0)) (6*q+7 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (6*q+7 + 1*(j+0)) (6*q+1 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (6*q+1 - 1*(j+1)) (24*q+10 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (24*q+10 - 2*(j+1)) (14*q+7 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (14*q+7 - 1*(j+1)) (24*q+11 - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (24*q+11 - 2*(j+1)) (18*q+10 - 1*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 2*q-3+0 → R (18*q+9 - 1*(0)) (18*q+9 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 2*q-3 → R (10*q+4 - 1*(j+0)) (10*q+4 - 1*(j+1)) := by
    intro j hj
    have w0 : R (10*q+4 - 1*(j+0)) (10*q+9 + 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (10*q+9 + 1*(j+0)) (10*q+3 - 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 2*q-3+0 → R (10*q+4 - 1*(0)) (10*q+4 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 1 < 2*q-3 → R (5 + 2*(j+1)) (5 + 2*(j+0)) := by
    intro j hj
    have w0 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (14*q+12 + 1*(j+1)) (6 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (6 + 2*(j+0)) (6*q+7 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+7 + 1*(j+0)) (6*q+1 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (6*q+1 - 1*(j+1)) (24*q+10 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (24*q+10 - 2*(j+1)) (14*q+7 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (14*q+7 - 1*(j+1)) (24*q+11 - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (24*q+11 - 2*(j+1)) (18*q+10 - 1*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (18*q+10 - 1*(j+1)) (18*q+15 + 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (18*q+15 + 1*(j+0)) (5 + 2*(j+0)) := cst (e0_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_1_0 : ∀ j, j + 1 ≤ 2*q-3+0 → R (5 + 2*(0)) (5 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_2 : ∀ j, j + 2 < 2*q-2 → R (14*q+7 - 1*(j+2)) (14*q+7 - 1*(j+1)) := by
    intro j hj
    have w0 : R (14*q+7 - 1*(j+2)) (24*q+11 - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (24*q+11 - 2*(j+2)) (18*q+10 - 1*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+10 - 1*(j+2)) (18*q+15 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+15 + 1*(j+1)) (5 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (14*q+12 + 1*(j+1)) (6 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (6 + 2*(j+0)) (6*q+7 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (6*q+7 + 1*(j+0)) (6*q+1 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (6*q+1 - 1*(j+1)) (24*q+10 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (24*q+10 - 2*(j+1)) (14*q+7 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_2_0 : ∀ j, j + 2 ≤ 2*q-2+0 → R (14*q+7 - 1*(1)) (14*q+7 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 2*q-4 → R (10*q+9 + 1*(j+0)) (10*q+9 + 1*(j+1)) := by
    intro j hj
    have w0 : R (10*q+9 + 1*(j+0)) (10*q+3 - 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (10*q+3 - 1*(j+0)) (10*q+9 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 2*q-4+0 → R (10*q+9 + 1*(0)) (10*q+9 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 2 < 2*q-3 → R (24*q+10 - 2*(j+2)) (24*q+10 - 2*(j+1)) := by
    intro j hj
    have w0 : R (24*q+10 - 2*(j+2)) (14*q+7 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (14*q+7 - 1*(j+2)) (24*q+11 - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (24*q+11 - 2*(j+2)) (18*q+10 - 1*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+10 - 1*(j+2)) (18*q+15 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (18*q+15 + 1*(j+1)) (5 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (14*q+12 + 1*(j+1)) (6 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (6 + 2*(j+0)) (6*q+7 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (6*q+7 + 1*(j+0)) (6*q+1 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (6*q+1 - 1*(j+1)) (24*q+10 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_1_0 : ∀ j, j + 2 ≤ 2*q-3+0 → R (24*q+10 - 2*(1)) (24*q+10 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_2 : ∀ j, j + 1 < 2*q-4 → R (14*q+13 + 1*(j+1)) (14*q+13 + 1*(j+0)) := by
    intro j hj
    have w0 : R (14*q+13 + 1*(j+1)) (6 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6 + 2*(j+1)) (6*q+7 + 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+7 + 1*(j+1)) (6*q+1 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+1 - 1*(j+2)) (24*q+10 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w4 : R (24*q+10 - 2*(j+2)) (14*q+7 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (14*q+7 - 1*(j+2)) (24*q+11 - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (24*q+11 - 2*(j+2)) (18*q+10 - 1*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (18*q+10 - 1*(j+2)) (18*q+15 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (18*q+15 + 1*(j+1)) (5 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (5 + 2*(j+1)) (14*q+12 + 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_2_0 : ∀ j, j + 1 ≤ 2*q-4+0 → R (14*q+13 + 1*(0)) (14*q+13 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (14*q+11) := tr n0 (cst (st (2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).1 : R (2) (14*q+11))
  have n2 : R 2 (16*q+12) := tr n0 (hR.symm (cst (st (16*q+12) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).2.2 : R (16*q+12) (2)))
  have n3 : R 2 (20*q+14) := tr n1 (cst (st (14*q+11) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).2.2 : R (14*q+11) (20*q+14))
  have n4 : R 2 (20*q+13) := tr n2 (hR.symm (cst (st (20*q+13) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l15 q (by omega)).2.1 : R (20*q+13) (16*q+12)))
  have n5 : R 2 (6*q+4) := tr n3 (cst (st (20*q+14) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l16 q (by omega)).1 : R (20*q+14) (6*q+4))
  have n6 : R 2 (8*q+5) := tr n4 (hR.symm (cst (st (8*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).2.2 : R (8*q+5) (20*q+13)))
  have n7 : R 2 (20*q+16) := tr n5 (cst (st (6*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega)).2.1 : R (6*q+4) (20*q+16))
  have n8 : R 2 (18*q+11) := tr n6 (hR.symm (cst (st (18*q+11) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l13 q (by omega)).1 : R (18*q+11) (8*q+5)))
  have n9 : R 2 (4) := tr n7 (cst (st (20*q+16) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l5 q (by omega)).1 : R (20*q+16) (4))
  have n10 : R 2 (24*q+17) := tr n8 (hR.symm (cst (st (24*q+17) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l18 q (by omega)).2 : R (24*q+17) (18*q+11)))
  have n11 : R 2 (6*q+6) := tr n9 (cst (st (4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega)).1 : R (4) (6*q+6))
  have n12 : R 2 (24*q+16) := tr n10 (hR.symm (a1 : R (24*q+16) (24*q+17)))
  have n13 : R 2 (6*q+1) := tr n11 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (6*q+6) (6*q+1))
  have n14 : R 2 (24*q+13) := tr n12 (hR.symm (cst (st (24*q+13) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l17 q (by omega)).1 : R (24*q+13) (24*q+16)))
  have n15 : R 2 (24*q+10) := tr n13 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (6*q+1) (24*q+10))
  have n16 : R 2 (12*q+7) := tr n14 (hR.symm (cst (st (12*q+7) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega)).2.1 : R (12*q+7) (24*q+13)))
  have n17 : R 2 (14*q+7) := tr n15 (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (24*q+10) (14*q+7))
  have n18 : R 2 (24*q+18) := tr n16 (hR.symm (cst (st (24*q+18) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l19 q (by omega)).2 : R (24*q+18) (12*q+7)))
  have n19 : R 2 (24*q+11) := tr n17 (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (14*q+7) (24*q+11))
  have n20 : R 2 (12*q+9) := tr n18 (hR.symm (cst (st (12*q+9) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l19 q (by omega)).1 : R (12*q+9) (24*q+18)))
  have n21 : R 2 (18*q+10) := tr n19 (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (24*q+11) (18*q+10))
  have n22 : R 2 (12*q+6) := tr n20 (hR.symm (cst (st (12*q+6) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega)).2.2 : R (12*q+6) (12*q+9)))
  have n23 : R 2 (18*q+14) := tr n21 (cst (st (18*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega)).2.2 : R (18*q+10) (18*q+14))
  have n24 : R 2 (8*q+7) := tr n22 (hR.symm (cst (e2_0 (2*q-3) (by omega)) (by omega) (by omega) : R (8*q+7) (12*q+6)))
  have n25 : R 2 (8*q+6) := tr n23 (cst (st (18*q+14) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l8 q (by omega)).2.2 : R (18*q+14) (8*q+6))
  have n26 : R 2 (10*q+4) := tr n24 (hR.symm (cst (G2_0_0 (2*q-3) (by omega)) (by omega) (by omega) : R (10*q+4) (8*q+7)))
  have n27 : R 2 (8*q+4) := tr n25 (cst (st (8*q+6) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).1 : R (8*q+6) (8*q+4))
  have n28 : R 2 (4*q) := tr n26 (hR.symm (cst (st (4*q) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega)).1 : R (4*q) (10*q+4)))
  have n29 : R 2 (10*q+9) := tr n26 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (10*q+4) (10*q+9))
  have n30 : R 2 (4*q+1) := tr n27 (cst (st (8*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l15 q (by omega)).1 : R (8*q+4) (4*q+1))
  have n31 : R 2 (4*q+4) := tr n28 (hR.symm (cst (st (4*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l5 q (by omega)).2.1 : R (4*q+4) (4*q)))
  have n32 : R 2 (14*q+9) := tr n30 (cst (st (4*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).2.1 : R (4*q+1) (14*q+9))
  have n33 : R 2 (8*q+3) := tr n31 (hR.symm (cst (e0_0 (2*q-3) (by omega)) (by omega) (by omega) : R (8*q+3) (4*q+4)))
  have n34 : R 2 (24*q+14) := tr n32 (cst (st (14*q+9) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).2.1 : R (14*q+9) (24*q+14))
  have n35 : R 2 (4*q-2) := tr n33 (hR.symm (cst (e1_0 (2*q-4) (by omega)) (by omega) (by omega) : R (4*q-2) (8*q+3)))
  have n36 : R 2 (16*q+10) := tr n34 (cst (st (24*q+14) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).2.1 : R (24*q+14) (16*q+10))
  have n37 : R 2 (16*q+9) := tr n35 (hR.symm (cst (e3_2 (2*q-4) (by omega)) (by omega) (by omega) : R (16*q+9) (4*q-2)))
  have n38 : R 2 (10*q+8) := tr n36 (cst (st (16*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l8 q (by omega)).2.1 : R (16*q+10) (10*q+8))
  have n39 : R 2 (4*q-1) := tr n37 (hR.symm (cst (e2_1 (2*q-3) (by omega)) (by omega) (by omega) : R (4*q-1) (16*q+9)))
  have n40 : R 2 (20*q+15) := tr n38 (cst (st (10*q+8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).2.2 : R (10*q+8) (20*q+15))
  have n41 : R 2 (20*q+12) := tr n39 (hR.symm (cst (e0_2 (2*q-3) (by omega)) (by omega) (by omega) : R (20*q+12) (4*q-1)))
  have n42 : R 2 (4*q+3) := tr n40 (cst (st (20*q+15) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l15 q (by omega)).2.2 : R (20*q+15) (4*q+3))
  have n43 : R 2 (24*q+12) := tr n41 (hR.symm (cst (st (24*q+12) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l5 q (by omega)).2.2 : R (24*q+12) (20*q+12)))
  have n44 : R 2 (12*q+8) := tr n42 (cst (st (4*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).2.1 : R (4*q+3) (12*q+8))
  have n45 : R 2 (6*q+2) := tr n43 (hR.symm (cst (st (6*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega)).2.1 : R (6*q+2) (24*q+12)))
  have n46 : R 2 (16*q+11) := tr n44 (cst (st (12*q+8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).1 : R (12*q+8) (16*q+11))
  have n47 : R 2 (14*q+8) := tr n45 (hR.symm (cst (st (14*q+8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l8 q (by omega)).1 : R (14*q+8) (6*q+2)))
  have n48 : R 2 (10*q+6) := tr n46 (cst (st (16*q+11) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l13 q (by omega)).2.2 : R (16*q+11) (10*q+6))
  have n49 : R 2 (10*q+7) := tr n47 (hR.symm (cst (st (10*q+7) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).1 : R (10*q+7) (14*q+8)))
  have n50 : R 2 (4*q+2) := tr n48 (cst (st (10*q+6) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l16 q (by omega)).2.1 : R (10*q+6) (4*q+2))
  have n51 : R 2 (10*q+5) := tr n49 (hR.symm (cst (st (10*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).2.2 : R (10*q+5) (10*q+7)))
  have n52 : R 2 (18*q+13) := tr n50 (cst (st (4*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).2.1 : R (4*q+2) (18*q+13))
  have n53 : R 2 (6*q+3) := tr n51 (hR.symm (cst (st (6*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).1 : R (6*q+3) (10*q+5)))
  have n54 : R 2 (24*q+19) := tr n52 (cst (st (18*q+13) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l20 q (by omega)).1 : R (18*q+13) (24*q+19))
  have n55 : R 2 (6*q+5) := tr n53 (hR.symm (a0 : R (6*q+5) (6*q+3)))
  have n56 : R 2 (3) := tr n54 (a2 : R (24*q+19) (3))
  have n57 : R 2 (14*q+10) := tr n55 (hR.symm (cst (st (14*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l13 q (by omega)).2.1 : R (14*q+10) (6*q+5)))
  have n58 : R 2 (12*q+10) := tr n56 (cst (st (3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega)).1 : R (3) (12*q+10))
  have n59 : R 2 (18*q+12) := tr n57 (hR.symm (cst (st (18*q+12) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l16 q (by omega)).2.2 : R (18*q+12) (14*q+10)))
  have n60 : R 2 (14*q+6) := tr n58 (hR.symm (cst (G2_2_0 (2*q-4) (by omega)) (by omega) (by omega) : R (14*q+6) (12*q+10)))
  have n61 : R 2 (14*q+12) := tr n59 (hR.symm (cst (st (14*q+12) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega)).2.2 : R (14*q+12) (18*q+12)))
  have n62 : R 2 (24*q+9) := tr n60 (cst (e2_2 (1) (by omega)) (by omega) (by omega) : R (14*q+6) (24*q+9))
  have n63 : R 2 (24*q+8) := tr n60 (hR.symm (cst (e3_1 (1) (by omega)) (by omega) (by omega) : R (24*q+8) (14*q+6)))
  have n64 : R 2 (5) := tr n61 (hR.symm (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (5) (14*q+12)))
  have n65 : R 2 (18*q+9) := tr n62 (cst (e0_1 (1) (by omega)) (by omega) (by omega) : R (24*q+9) (18*q+9))
  have n66 : R 2 (6*q) := tr n63 (hR.symm (cst (e1_1 (1) (by omega)) (by omega) (by omega) : R (6*q) (24*q+8)))
  have n67 : R 2 (4*q-3) := tr n64 (cst (G2_1_0 (2*q-4) (by omega)) (by omega) (by omega) : R (5) (4*q-3))
  have n68 : R 2 (18*q+15) := tr n64 (hR.symm (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (18*q+15) (5)))
  have n69 : R 2 (6*q+7) := tr n66 (hR.symm (cst (e0_0 (1) (by omega)) (by omega) (by omega) : R (6*q+7) (6*q)))
  have n70 : R 2 (16*q+8) := tr n67 (cst (e2_1 (2*q-4) (by omega)) (by omega) (by omega) : R (4*q-3) (16*q+8))
  have n71 : R 2 (6) := tr n69 (hR.symm (cst (e1_0 (0) (by omega)) (by omega) (by omega) : R (6) (6*q+7)))
  have n72 : R 2 (14*q+13) := tr n70 (hR.symm (cst (G3_2_0 (2*q-5) (by omega)) (by omega) (by omega) : R (14*q+13) (16*q+8)))
  have A0_0 : ∀ j, j < 2*q-2 → R 2 (6*q+6 + 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 2*q-4) ∨ j = 0 ∨ j = 2*q-3 by omega) with e | e | e
    · exact tr n69 (cst (G0_0_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n11 rfl (by omega)
    · exact cst n33 rfl (by omega)
  have A0_1 : ∀ j, j < 2*q-2 → R 2 (24*q+11 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 2*q-3) ∨ j = 0 by omega) with e | e
    · exact tr n62 (cst (G0_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n19 rfl (by omega)
  have A0_2 : ∀ j, j < 2*q-2 → R 2 (18*q+15 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) ∨ j = 2*q-3 by omega) with e | e
    · exact tr n68 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n41 rfl (by omega)
  have A1_0 : ∀ j, j < 2*q-3 → R 2 (6 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-5) ∨ j = 2*q-4 by omega) with e | e
    · exact tr n71 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n35 rfl (by omega)
  have A1_1 : ∀ j, j < 2*q-3 → R 2 (6*q+1 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 2*q-4) ∨ j = 0 by omega) with e | e
    · exact tr n66 (cst (G1_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n13 rfl (by omega)
  have A1_2 : ∀ j, j < 2*q-3 → R 2 (18*q+9 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n65 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 2*q-2 → R 2 (10*q+4 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-3) by omega) with e
    · exact tr n26 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < 2*q-2 → R 2 (5 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) ∨ j = 2*q-3 by omega) with e | e
    · exact tr n64 (cst (G2_1_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n39 rfl (by omega)
  have A2_2 : ∀ j, j < 2*q-2 → R 2 (14*q+7 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 2*q-3) ∨ j = 0 by omega) with e | e
    · exact tr n60 (cst (G2_2_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n17 rfl (by omega)
  have A3_0 : ∀ j, j < 2*q-3 → R 2 (10*q+9 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n29 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_1 : ∀ j, j < 2*q-3 → R 2 (24*q+10 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 2*q-4) ∨ j = 0 by omega) with e | e
    · exact tr n63 (cst (G3_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n15 rfl (by omega)
  have A3_2 : ∀ j, j < 2*q-3 → R 2 (14*q+13 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-5) ∨ j = 2*q-4 by omega) with e | e
    · exact tr n72 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n37 rfl (by omega)
  exact cov0 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n9 n45 n21 n7 n31 n43 n56 n16 n22 n28 n5 n61 n47 n36 n23 n53 n50 n1 n0 n32 n51 n25 n34 n2 n49 n30 n38 n8 n57 n46 n44 n42 n6 n27 n4 n40 n3 n48 n59 n14 n12 n55 n10 n20 n18 n52 n54

end C1.S2
end

section
open Equiv
namespace C1
open C7

section
variable {m : ℕ} {ph D : ℕ → ℕ → ℕ}

lemma fv_rr (B : Bas m ph D) {v u d p y w : ℕ} (h : ph p d = y) (hv : v < m ∧ v %1 = p) (hu : u < m ∧ d < m ∧ (v + d = u ∨ v + d = u + m))
    (hy : y < m ∧ w < m ∧ (v + y = w ∨ v + y = w + m)) : fB m ph D v u = w := by
  rw [fB_ring B hv.1 hu.1, hv.2, show df m v u = d by unfold df; split_ifs <;> omega, h, if_pos hy.1]
  unfold up; split_ifs <;> omega

lemma fv_ra (B : Bas m ph D) {v u d p y : ℕ} (h : ph p d = y) (hv : v < m ∧ v %1 = p) (hu : u < m ∧ d < m ∧ (v + d = u ∨ v + d = u + m))
    (hy : m ≤ y) : fB m ph D v u = y := by
  rw [fB_ring B hv.1 hu.1, hv.2, show df m v u = d by unfold df; split_ifs <;> omega, h, if_neg (by omega)]

lemma fv_ar (B : Bas m ph D) {v u p y w : ℕ} (h : ph p u = y) (hv : v < m ∧ v %1 = p) (hu : m ≤ u)
    (hy : y < m ∧ w < m ∧ (v + y = w ∨ v + y = w + m)) : fB m ph D v u = w := by
  rw [fB_ra B hv.1 hu, hv.2, h, if_pos hy.1]
  unfold up; split_ifs <;> omega

/-- The base system with some corners at `v` joined crosswise is one cycle at `v`. -/
lemma cyc_rew (B : Bas m ph D) {v : ℕ} (hv : v < m) (g : Perm (Fin (m+4))) (Kx : ℕ → Prop) {s : ℕ} (hs : dom m s) (ks : ¬ Kx s)
    (hg : ∀ x, dom m x → ¬ Kx x → ∀ u : Fin (m+4), u.val = dc m v x → (g u).val = fB m ph D v u.val)
    (hi : ∀ u : Fin (m+4), ¬ GB m v u.val → g u = u)
    (C : ∀ R : ℕ → ℕ → Prop, Equivalence R → (∀ x, dom m x → ¬ Kx x → R x (ph (v%1) x)) →
      (∀ x y, dom m x → dom m y → Kx x → (∀ u : Fin (m+4), u.val = dc m v x → (g u).val = dc m v y) → R x y) →
      ∀ y, dom m y → R s y) : g.IsCycle := by
  have big := B.big
  have hp : v %1 < 1 := Nat.mod_lt _ (by omega)
  have dl : ∀ x, dom m x → dc m v x < m + 4 := by
    intro x hx; unfold dc up dom at *; split_ifs <;> omega
  have dinj : ∀ x y, dom m x → dom m y → dc m v x = dc m v y → x = y := by
    intro x y hx hy; unfold dc up dom at *; split_ifs <;> omega
  have hn : 0 < m + 4 := by omega
  let pt : ℕ → Fin (m+4) := fun x => ⟨dc m v x % (m+4), Nat.mod_lt _ hn⟩
  have ptv : ∀ x, dom m x → (pt x).val = dc m v x := fun x hx => Nat.mod_eq_of_lt (dl x hx)
  have key : ∀ x, dom m x → ¬ Kx x → g (pt x) = pt (ph (v%1) x) := by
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
      ∀ R : ℕ → ℕ → Prop, Equivalence R → (∀ x, dom m x → (∀ w ∈ W a, x ≠ xc m (L a) (L w.1)) → R x (ph (L a%1) x)) →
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
end C1
end

section
open Equiv
namespace C1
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

end C1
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
namespace C1.S2
open C7

set_option maxHeartbeats 4000000 in
private lemma iffA {G D N A : Prop} (n : ¬ N) (d : ¬ D) (h : G ↔ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
set_option maxHeartbeats 4000000 in
private lemma iffN {G D N A : Prop} (n : N) (h : A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
set_option maxHeartbeats 4000000 in
private lemma iffD {G D N A : Prop} (d : D) (n : ¬ N) (h : ¬ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto

def L (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => q+3
  | 7 => 2*q+5
  | 8 => 2*q+7
  | 9 => 2*q+8
  | 10 => 5*q+1
  | 11 => 5*q+2
  | 12 => 5*q+4
  | 13 => 6*q+3
  | 14 => 6*q+4
  | 15 => 6*q+5
  | 16 => 6*q+6
  | 17 => 6*q+7
  | 18 => 6*q+8
  | 19 => 6*q+9
  | 20 => 6*q+10
  | 21 => 7*q+7
  | 22 => 8*q+11
  | 23 => 8*q+12
  | 24 => 9*q+7
  | 25 => 11*q+5
  | 26 => 11*q+6
  | 27 => 11*q+8
  | 28 => 12*q+8
  | 29 => 12*q+9
  | 30 => 12*q+10
  | 31 => 12*q+11
  | 32 => 12*q+13
  | 33 => 12*q+14
  | 34 => 14*q+10
  | 35 => 14*q+12
  | 36 => 14*q+14
  | 37 => 14*q+15
  | 38 => 15*q+11
  | 39 => 16*q+11
  | 40 => 17*q+12
  | 41 => 18*q+10
  | 42 => 18*q+11
  | 43 => 18*q+13
  | 44 => 18*q+14
  | 45 => 18*q+16
  | 46 => 18*q+17
  | 47 => 20*q+14
  | 48 => 20*q+15
  | 49 => 20*q+18
  | 50 => 20*q+20
  | 51 => 20*q+21
  | 52 => 22*q+15
  | 53 => 23*q+16
  | 54 => 24*q+14
  | 55 => 24*q+15
  | 56 => 24*q+16
  | 57 => 24*q+17
  | 58 => 24*q+18
  | 59 => 24*q+19
  | _ => 0

def T0 : List Cor := [(0, 3, 30), (0, 15, 57), (0, 49, 31), (0, 56, 3), (0, 59, 13), (1, 28, 54), (1, 31, 49), (1, 34, 55), (1, 35, 48), (1, 48, 15), (1, 55, 39), (1, 58, 28), (2, 28, 31), (2, 31, 58), (2, 50, 32), (3, 18, 57), (3, 32, 50), (3, 45, 59), (3, 51, 33), (3, 57, 44), (3, 58, 30), (3, 59, 16), (4, 22, 30), (4, 29, 22), (4, 33, 51), (4, 45, 36), (4, 46, 59), (4, 59, 17), (5, 23, 31), (5, 30, 23), (5, 46, 37), (6, 11, 40), (6, 24, 12), (6, 40, 10), (7, 14, 44), (7, 17, 49), (7, 31, 17), (8, 16, 45), (8, 19, 50), (8, 32, 19), (9, 17, 46), (9, 20, 51), (9, 33, 20), (12, 24, 40), (12, 34, 39), (13, 15, 47), (13, 28, 57), (13, 52, 15), (13, 57, 54), (14, 17, 44), (14, 29, 57), (15, 35, 42), (15, 41, 35), (16, 19, 45), (17, 20, 46), (17, 36, 43), (17, 43, 45), (17, 59, 30), (18, 37, 44), (18, 44, 46), (21, 26, 53), (21, 38, 27), (21, 53, 25), (22, 36, 45), (23, 37, 46), (24, 39, 34), (27, 38, 53), (27, 47, 52), (28, 48, 54), (28, 58, 55), (29, 44, 57), (30, 59, 43), (38, 52, 47)]
def T1 : List Cor := [(0, 1, 31), (0, 15, 13), (0, 49, 1), (0, 56, 57), (0, 59, 30), (1, 28, 48), (1, 34, 39), (1, 35, 15), (1, 48, 54), (1, 55, 28), (1, 58, 55), (2, 3, 32), (2, 28, 58), (2, 50, 3), (3, 4, 33), (3, 18, 44), (3, 45, 16), (3, 51, 4), (3, 57, 56), (3, 58, 59), (3, 59, 57), (4, 22, 36), (4, 29, 30), (4, 45, 22), (4, 46, 17), (5, 23, 37), (5, 30, 31), (5, 46, 23), (6, 11, 10), (6, 24, 40), (6, 40, 12), (7, 14, 17), (7, 17, 44), (7, 31, 49), (8, 16, 19), (8, 19, 45), (8, 32, 50), (9, 17, 20), (9, 20, 46), (9, 33, 51), (10, 11, 40), (12, 24, 39), (12, 34, 24), (13, 15, 57), (13, 28, 54), (13, 52, 47), (13, 57, 59), (14, 29, 44), (14, 44, 57), (15, 35, 48), (15, 41, 42), (15, 47, 52), (16, 45, 59), (17, 36, 45), (17, 43, 30), (17, 46, 59), (17, 49, 31), (17, 59, 43), (18, 37, 46), (18, 57, 44), (19, 50, 32), (20, 51, 33), (21, 26, 25), (21, 38, 53), (21, 53, 27), (22, 30, 29), (23, 31, 30), (25, 26, 53), (27, 38, 52), (27, 47, 38), (28, 31, 58), (28, 57, 54), (30, 59, 58), (34, 55, 39), (35, 42, 41), (36, 43, 45), (37, 44, 46)]
def nh : List (ℕ × ℕ) := [(0, 1), (2, 3), (3, 4), (10, 11), (25, 26), (29, 30), (30, 31), (41, 42), (56, 57), (57, 59), (58, 59)]
def dh : List (ℕ × ℕ) := [(0, 3), (2, 31), (3, 30), (4, 59), (29, 57)]
def new := nh ++ nh.map Prod.swap
def del := dh ++ dh.map Prod.swap

def os : ℕ → List Op
  | 0 => [(true, 59, 3, 30), (false, 49, 1, 31)]
  | 1 => [(true, 35, 48, 15), (true, 34, 55, 39), (false, 28, 48, 54), (false, 31, 0, 49), (false, 58, 55, 28)]
  | 2 => [(true, 28, 31, 58), (false, 50, 3, 32)]
  | 3 => [(true, 30, 0, 56), (true, 58, 30, 56), (true, 18, 57, 44), (true, 45, 59, 16), (false, 32, 2, 50), (false, 51, 4, 33), (false, 58, 59, 56), (false, 59, 57, 56)]
  | 4 => [(true, 29, 22, 30), (true, 46, 59, 17), (false, 33, 3, 51), (false, 45, 22, 36)]
  | 5 => [(true, 30, 23, 31), (false, 46, 23, 37)]
  | 6 => [(true, 11, 40, 10), (false, 24, 40, 12)]
  | 7 => [(true, 31, 17, 49), (false, 14, 17, 44)]
  | 8 => [(true, 32, 19, 50), (false, 16, 19, 45)]
  | 9 => [(true, 33, 20, 51), (false, 17, 20, 46)]
  | 10 => [(false, 6, 11, 40)]
  | 11 => [(false, 40, 10, 6)]
  | 12 => [(true, 6, 24, 40), (false, 34, 24, 39)]
  | 13 => [(true, 52, 15, 47), (true, 28, 57, 54), (false, 0, 15, 59), (false, 15, 57, 59)]
  | 14 => [(true, 17, 44, 7), (false, 29, 44, 57)]
  | 15 => [(true, 47, 13, 52), (true, 41, 35, 42), (false, 1, 35, 48), (false, 57, 13, 0)]
  | 16 => [(true, 19, 45, 8), (false, 3, 45, 59)]
  | 17 => [(true, 49, 7, 31), (true, 36, 43, 45), (true, 20, 46, 9), (false, 4, 46, 59), (false, 44, 7, 14), (false, 59, 43, 30)]
  | 18 => [(true, 37, 44, 46), (false, 57, 44, 3)]
  | 19 => [(true, 50, 8, 32), (false, 45, 8, 16)]
  | 20 => [(true, 51, 9, 33), (false, 46, 9, 17)]
  | 21 => [(true, 26, 53, 25), (false, 38, 53, 27)]
  | 22 => [(true, 30, 4, 29), (false, 36, 4, 45)]
  | 23 => [(true, 31, 5, 30), (false, 37, 5, 46)]
  | 24 => [(true, 40, 12, 6), (false, 39, 12, 34)]
  | 25 => [(false, 21, 26, 53)]
  | 26 => [(false, 53, 25, 21)]
  | 27 => [(true, 21, 38, 53), (false, 47, 38, 52)]
  | 28 => [(true, 48, 54, 1), (true, 1, 58, 55), (false, 31, 58, 2), (false, 57, 54, 13)]
  | 29 => [(true, 44, 57, 14), (false, 22, 30, 4)]
  | 30 => [(true, 0, 3, 58), (true, 17, 59, 43), (false, 0, 59, 58), (false, 4, 29, 22), (false, 23, 31, 5)]
  | 31 => [(true, 58, 2, 28), (true, 0, 49, 1), (false, 5, 30, 23), (false, 17, 49, 7)]
  | 32 => [(true, 2, 50, 3), (false, 19, 50, 8)]
  | 33 => [(true, 3, 51, 4), (false, 20, 51, 9)]
  | 34 => [(true, 24, 39, 12), (false, 55, 39, 1)]
  | 35 => [(true, 42, 15, 41), (false, 48, 15, 1)]
  | 36 => [(true, 4, 45, 22), (false, 43, 45, 17)]
  | 37 => [(true, 5, 46, 23), (false, 44, 46, 18)]
  | 38 => [(true, 53, 27, 21), (false, 52, 27, 47)]
  | 39 => [(true, 12, 34, 24), (false, 1, 34, 55)]
  | 40 => [(true, 10, 6, 11), (false, 12, 6, 24)]
  | 41 => [(false, 35, 42, 15)]
  | 42 => [(false, 15, 41, 35)]
  | 43 => [(true, 45, 17, 36), (false, 30, 17, 59)]
  | 44 => [(true, 7, 14, 17), (true, 46, 18, 37), (false, 3, 18, 57), (false, 57, 14, 29)]
  | 45 => [(true, 8, 16, 19), (true, 22, 36, 4), (false, 17, 36, 43), (false, 59, 16, 3)]
  | 46 => [(true, 9, 17, 20), (true, 23, 37, 5), (false, 18, 37, 44), (false, 59, 17, 4)]
  | 47 => [(true, 38, 52, 27), (false, 13, 52, 15)]
  | 48 => [(true, 15, 1, 35), (false, 54, 1, 28)]
  | 49 => [(true, 1, 31, 0), (false, 7, 31, 17)]
  | 50 => [(true, 3, 32, 2), (false, 8, 32, 19)]
  | 51 => [(true, 4, 33, 3), (false, 9, 33, 20)]
  | 52 => [(true, 27, 47, 38), (false, 15, 47, 13)]
  | 53 => [(true, 25, 21, 26), (false, 27, 21, 38)]
  | 54 => [(true, 1, 28, 48), (false, 13, 28, 57)]
  | 55 => [(true, 39, 1, 34), (false, 28, 1, 58)]
  | 56 => [(false, 3, 57, 0)]
  | 57 => [(true, 44, 3, 18), (true, 54, 13, 28), (true, 14, 29, 44), (false, 0, 56, 15), (false, 56, 3, 15), (false, 3, 59, 15), (false, 59, 13, 15)]
  | 58 => [(true, 55, 28, 1), (false, 2, 28, 31), (false, 30, 59, 3)]
  | 59 => [(true, 16, 3, 45), (true, 17, 4, 46), (true, 43, 30, 17), (false, 13, 57, 0), (false, 57, 3, 0), (false, 3, 58, 0), (false, 58, 30, 0)]
  | _ => []

set_option maxHeartbeats 4000000 in
theorem ck : Chk 60 (rots T0) (rots T1) new del := chk_of (by decide +kernel)

def W : ℕ → List (ℕ × ℕ)
  | 0 => [(15, 13), (56, 57), (59, 3)]
  | _ => []

set_option maxHeartbeats 4000000 in
theorem fc : ∀ a < 60, fin (rots T0) (rots T1) a (RW (W a) (K0 (rots T0) (rots T1) a)) (os a) := fin_of (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma o0 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (0) (3) = 12*q+10 := by
  have h : ph q 0 (3) = 12*q+10 := by
      have h := (l6 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o1 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (0) (6*q+5) = 24*q+17 := by
  have h : ph q 0 (6*q+5) = 24*q+17 := by
      have h := (l18 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o2 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (0) (20*q+18) = 12*q+11 := by
  have h : ph q 0 (20*q+18) = 12*q+11 := by
      have h := (l3 q (by omega) (2*q-4) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o3 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (0) (24*q+16) = 3 := by
  have h : ph q 0 (24*q+16) = 3 := by
      have h := (l17 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o4 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (0) (24*q+19) = 6*q+3 := by
  have h : ph q 0 (24*q+19) = 6*q+3 := by
      have h := (l20 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o5 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (1) (12*q+8) = 24*q+14 := by
  have h : ph q 0 (12*q+7) = 24*q+13 := by
      have h := (l6 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o6 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (1) (12*q+11) = 20*q+18 := by
  have h : ph q 0 (12*q+10) = 20*q+17 := by
      have h := (l2 q (by omega) (2*q-3) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o7 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (1) (14*q+10) = 24*q+15 := by
  have h : ph q 0 (14*q+9) = 24*q+14 := by
      have h := (l10 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o8 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (1) (14*q+12) = 20*q+15 := by
  have h : ph q 0 (14*q+11) = 20*q+14 := by
      have h := (l9 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o9 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (1) (20*q+15) = 6*q+5 := by
  have h : ph q 0 (20*q+14) = 6*q+4 := by
      have h := (l16 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o10 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (1) (24*q+15) = 16*q+11 := by
  have h : ph q 0 (24*q+14) = 16*q+10 := by
      have h := (l11 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o11 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (1) (24*q+18) = 12*q+8 := by
  have h : ph q 0 (24*q+18) = 12*q+7 := by
      have h := (l19 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o12 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (2) (12*q+8) = 12*q+11 := by
  have h : ph q 0 (12*q+6) = 12*q+9 := by
      have h := (l6 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o13 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (2) (12*q+11) = 24*q+18 := by
  have h : ph q 0 (12*q+9) = 24*q+18 := by
      have h := (l19 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o14 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (2) (20*q+20) = 12*q+13 := by
  have h : ph q 0 (20*q+18) = 12*q+11 := by
      have h := (l3 q (by omega) (2*q-4) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o15 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (3) (6*q+8) = 24*q+17 := by
  have h : ph q 0 (6*q+5) = 24*q+17 := by
      have h := (l18 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o16 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (3) (12*q+13) = 20*q+20 := by
  have h : ph q 0 (12*q+10) = 20*q+17 := by
      have h := (l2 q (by omega) (2*q-3) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o17 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (3) (18*q+16) = 24*q+19 := by
  have h : ph q 0 (18*q+13) = 24*q+19 := by
      have h := (l20 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o18 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (3) (20*q+21) = 12*q+14 := by
  have h : ph q 0 (20*q+18) = 12*q+11 := by
      have h := (l3 q (by omega) (2*q-4) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o19 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (3) (24*q+17) = 18*q+14 := by
  have h : ph q 0 (24*q+17) = 18*q+11 := by
      have h := (l18 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o20 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (3) (24*q+18) = 12*q+10 := by
  have h : ph q 0 (24*q+18) = 12*q+7 := by
      have h := (l19 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o21 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (3) (24*q+19) = 6*q+6 := by
  have h : ph q 0 (24*q+19) = 6*q+3 := by
      have h := (l20 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o22 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (4) (8*q+11) = 12*q+10 := by
  have h : ph q 0 (8*q+7) = 12*q+6 := by
      have h := (l2 q (by omega) (2*q-3) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o23 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (4) (12*q+9) = 8*q+11 := by
  have h : ph q 0 (12*q+5) = 8*q+7 := by
      have h := (l3 q (by omega) (2*q-4) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o24 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (4) (12*q+14) = 20*q+21 := by
  have h : ph q 0 (12*q+10) = 20*q+17 := by
      have h := (l2 q (by omega) (2*q-3) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o25 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (4) (18*q+16) = 14*q+14 := by
  have h : ph q 0 (18*q+12) = 14*q+10 := by
      have h := (l16 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o26 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (4) (18*q+17) = 24*q+19 := by
  have h : ph q 0 (18*q+13) = 24*q+19 := by
      have h := (l20 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o27 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (4) (24*q+19) = 6*q+7 := by
  have h : ph q 0 (24*q+19) = 6*q+3 := by
      have h := (l20 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o28 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (5) (8*q+12) = 12*q+11 := by
  have h : ph q 0 (8*q+7) = 12*q+6 := by
      have h := (l2 q (by omega) (2*q-3) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o29 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (5) (12*q+10) = 8*q+12 := by
  have h : ph q 0 (12*q+5) = 8*q+7 := by
      have h := (l3 q (by omega) (2*q-4) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o30 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (5) (18*q+17) = 14*q+15 := by
  have h : ph q 0 (18*q+12) = 14*q+10 := by
      have h := (l16 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o31 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (q+3) (5*q+2) = 17*q+12 := by
  have h : ph q 0 (4*q-1) = 16*q+9 := by
      have h := (l2 q (by omega) (2*q-3) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o32 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (q+3) (9*q+7) = 5*q+4 := by
  have h : ph q 0 (8*q+4) = 4*q+1 := by
      have h := (l15 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o33 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (q+3) (17*q+12) = 5*q+1 := by
  have h : ph q 0 (16*q+9) = 4*q-2 := by
      have h := (l3 q (by omega) (2*q-4) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o34 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (2*q+5) (6*q+4) = 18*q+14 := by
  have h : ph q 0 (4*q-1) = 16*q+9 := by
      have h := (l2 q (by omega) (2*q-3) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o35 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (2*q+5) (6*q+7) = 20*q+18 := by
  have h : ph q 0 (4*q+2) = 18*q+13 := by
      have h := (l9 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o36 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (2*q+5) (12*q+11) = 6*q+7 := by
  have h : ph q 0 (10*q+6) = 4*q+2 := by
      have h := (l16 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o37 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (2*q+7) (6*q+6) = 18*q+16 := by
  have h : ph q 0 (4*q-1) = 16*q+9 := by
      have h := (l2 q (by omega) (2*q-3) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o38 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (2*q+7) (6*q+9) = 20*q+20 := by
  have h : ph q 0 (4*q+2) = 18*q+13 := by
      have h := (l9 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o39 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (2*q+7) (12*q+13) = 6*q+9 := by
  have h : ph q 0 (10*q+6) = 4*q+2 := by
      have h := (l16 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o40 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (2*q+8) (6*q+7) = 18*q+17 := by
  have h : ph q 0 (4*q-1) = 16*q+9 := by
      have h := (l2 q (by omega) (2*q-3) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o41 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (2*q+8) (6*q+10) = 20*q+21 := by
  have h : ph q 0 (4*q+2) = 18*q+13 := by
      have h := (l9 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o42 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (2*q+8) (12*q+14) = 6*q+10 := by
  have h : ph q 0 (10*q+6) = 4*q+2 := by
      have h := (l16 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o43 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (5*q+4) (9*q+7) = 17*q+12 := by
  have h : ph q 0 (4*q+3) = 12*q+8 := by
      have h := (l14 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o44 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (5*q+4) (14*q+10) = 16*q+11 := by
  have h : ph q 0 (9*q+6) = 11*q+7 := by
      have h := (l2 q (by omega) (q-2) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o45 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (6*q+3) (6*q+5) = 20*q+14 := by
  have h : ph q 0 (2) = 14*q+11 := by
      have h := (l10 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o46 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (6*q+3) (12*q+8) = 24*q+17 := by
  have h : ph q 0 (6*q+5) = 24*q+17 := by
      have h := (l18 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o47 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (6*q+3) (22*q+15) = 6*q+5 := by
  have h : ph q 0 (16*q+12) = 2 := by
      have h := (l11 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o48 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (6*q+3) (24*q+17) = 24*q+14 := by
  have h : ph q 0 (24*q+17) = 18*q+11 := by
      have h := (l18 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o49 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (6*q+4) (6*q+7) = 18*q+14 := by
  have h : ph q 0 (3) = 12*q+10 := by
      have h := (l6 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o50 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (6*q+4) (12*q+9) = 24*q+17 := by
  have h : ph q 0 (6*q+5) = 24*q+17 := by
      have h := (l18 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o51 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (6*q+5) (14*q+12) = 18*q+11 := by
  have h : ph q 0 (8*q+7) = 12*q+6 := by
      have h := (l2 q (by omega) (2*q-3) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o52 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (6*q+5) (18*q+10) = 14*q+12 := by
  have h : ph q 0 (12*q+5) = 8*q+7 := by
      have h := (l3 q (by omega) (2*q-4) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o53 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (6*q+6) (6*q+9) = 18*q+16 := by
  have h : ph q 0 (3) = 12*q+10 := by
      have h := (l6 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o54 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (6*q+7) (6*q+10) = 18*q+17 := by
  have h : ph q 0 (3) = 12*q+10 := by
      have h := (l6 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o55 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (6*q+7) (14*q+14) = 18*q+13 := by
  have h : ph q 0 (8*q+7) = 12*q+6 := by
      have h := (l2 q (by omega) (2*q-3) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o56 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (6*q+7) (18*q+13) = 18*q+16 := by
  have h : ph q 0 (12*q+6) = 12*q+9 := by
      have h := (l6 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o57 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (6*q+7) (24*q+19) = 12*q+10 := by
  have h : ph q 0 (24*q+19) = 6*q+3 := by
      have h := (l20 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o58 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (6*q+8) (14*q+15) = 18*q+14 := by
  have h : ph q 0 (8*q+7) = 12*q+6 := by
      have h := (l2 q (by omega) (2*q-3) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o59 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (6*q+8) (18*q+14) = 18*q+17 := by
  have h : ph q 0 (12*q+6) = 12*q+9 := by
      have h := (l6 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o60 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (7*q+7) (11*q+6) = 23*q+16 := by
  have h : ph q 0 (4*q-1) = 16*q+9 := by
      have h := (l2 q (by omega) (2*q-3) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o61 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (7*q+7) (15*q+11) = 11*q+8 := by
  have h : ph q 0 (8*q+4) = 4*q+1 := by
      have h := (l15 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o62 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (7*q+7) (23*q+16) = 11*q+5 := by
  have h : ph q 0 (16*q+9) = 4*q-2 := by
      have h := (l3 q (by omega) (2*q-4) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o63 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (8*q+11) (14*q+14) = 18*q+16 := by
  have h : ph q 0 (6*q+3) = 10*q+5 := by
      have h := (l9 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o64 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (8*q+12) (14*q+15) = 18*q+17 := by
  have h : ph q 0 (6*q+3) = 10*q+5 := by
      have h := (l9 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o65 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (9*q+7) (16*q+11) = 14*q+10 := by
  have h : ph q 0 (7*q+4) = 5*q+3 := by
      have h := (l0 q (by omega) (q-2) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o66 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (11*q+8) (15*q+11) = 23*q+16 := by
  have h : ph q 0 (4*q+3) = 12*q+8 := by
      have h := (l14 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o67 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (11*q+8) (20*q+14) = 22*q+15 := by
  have h : ph q 0 (9*q+6) = 11*q+7 := by
      have h := (l2 q (by omega) (q-2) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o68 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (12*q+8) (20*q+15) = 24*q+14 := by
  have h : ph q 0 (8*q+7) = 12*q+6 := by
      have h := (l2 q (by omega) (2*q-3) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o69 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (12*q+8) (24*q+18) = 24*q+15 := by
  have h : ph q 0 (24*q+18) = 12*q+7 := by
      have h := (l19 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o70 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (12*q+9) (18*q+14) = 24*q+17 := by
  have h : ph q 0 (6*q+5) = 24*q+17 := by
      have h := (l18 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o71 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (12*q+10) (24*q+19) = 18*q+13 := by
  have h : ph q 0 (24*q+19) = 6*q+3 := by
      have h := (l20 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o72 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : fB (24*q+16) (ph q) (D q) (15*q+11) (22*q+15) = 20*q+14 := by
  have h : ph q 0 (7*q+4) = 5*q+3 := by
      have h := (l0 q (by omega) (q-2) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem hold (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+16) (ph q) (D q)) : ∀ t ∈ T0, fB (24*q+16) (ph q) (D q) (L q t.1) (L q t.2.1) = L q t.2.2 :=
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
  List.forall_mem_cons.2 ⟨o20 q hq B,
  List.forall_mem_cons.2 ⟨o21 q hq B,
  List.forall_mem_cons.2 ⟨o22 q hq B,
  List.forall_mem_cons.2 ⟨o23 q hq B,
  List.forall_mem_cons.2 ⟨o24 q hq B,
  List.forall_mem_cons.2 ⟨o25 q hq B,
  List.forall_mem_cons.2 ⟨o26 q hq B,
  List.forall_mem_cons.2 ⟨o27 q hq B,
  List.forall_mem_cons.2 ⟨o28 q hq B,
  List.forall_mem_cons.2 ⟨o29 q hq B,
  List.forall_mem_cons.2 ⟨o30 q hq B,
  List.forall_mem_cons.2 ⟨o31 q hq B,
  List.forall_mem_cons.2 ⟨o32 q hq B,
  List.forall_mem_cons.2 ⟨o33 q hq B,
  List.forall_mem_cons.2 ⟨o34 q hq B,
  List.forall_mem_cons.2 ⟨o35 q hq B,
  List.forall_mem_cons.2 ⟨o36 q hq B,
  List.forall_mem_cons.2 ⟨o37 q hq B,
  List.forall_mem_cons.2 ⟨o38 q hq B,
  List.forall_mem_cons.2 ⟨o39 q hq B,
  List.forall_mem_cons.2 ⟨o40 q hq B,
  List.forall_mem_cons.2 ⟨o41 q hq B,
  List.forall_mem_cons.2 ⟨o42 q hq B,
  List.forall_mem_cons.2 ⟨o43 q hq B,
  List.forall_mem_cons.2 ⟨o44 q hq B,
  List.forall_mem_cons.2 ⟨o45 q hq B,
  List.forall_mem_cons.2 ⟨o46 q hq B,
  List.forall_mem_cons.2 ⟨o47 q hq B,
  List.forall_mem_cons.2 ⟨o48 q hq B,
  List.forall_mem_cons.2 ⟨o49 q hq B,
  List.forall_mem_cons.2 ⟨o50 q hq B,
  List.forall_mem_cons.2 ⟨o51 q hq B,
  List.forall_mem_cons.2 ⟨o52 q hq B,
  List.forall_mem_cons.2 ⟨o53 q hq B,
  List.forall_mem_cons.2 ⟨o54 q hq B,
  List.forall_mem_cons.2 ⟨o55 q hq B,
  List.forall_mem_cons.2 ⟨o56 q hq B,
  List.forall_mem_cons.2 ⟨o57 q hq B,
  List.forall_mem_cons.2 ⟨o58 q hq B,
  List.forall_mem_cons.2 ⟨o59 q hq B,
  List.forall_mem_cons.2 ⟨o60 q hq B,
  List.forall_mem_cons.2 ⟨o61 q hq B,
  List.forall_mem_cons.2 ⟨o62 q hq B,
  List.forall_mem_cons.2 ⟨o63 q hq B,
  List.forall_mem_cons.2 ⟨o64 q hq B,
  List.forall_mem_cons.2 ⟨o65 q hq B,
  List.forall_mem_cons.2 ⟨o66 q hq B,
  List.forall_mem_cons.2 ⟨o67 q hq B,
  List.forall_mem_cons.2 ⟨o68 q hq B,
  List.forall_mem_cons.2 ⟨o69 q hq B,
  List.forall_mem_cons.2 ⟨o70 q hq B,
  List.forall_mem_cons.2 ⟨o71 q hq B,
  List.forall_mem_cons.2 ⟨o72 q hq B,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem hnew (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ new, ¬ GB (24*q+16) (L q p.1) (L q p.2) := nGB2 <|
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+16) (0) (1) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+16) (2) (3) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+16) (3) (4) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+16) (5*q+1) (5*q+2) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+16) (11*q+5) (11*q+6) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+16) (12*q+9) (12*q+10) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+16) (12*q+10) (12*q+11) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+16) (18*q+10) (18*q+11) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+16) (24*q+16) (24*q+17) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+16) (24*q+17) (24*q+19) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+16) (24*q+18) (24*q+19) by unfold GB; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem hL (q : ℕ) (hq : 7 ≤ q) : ∀ i, i + 1 < 60 → L q i < L q (i+1) := by
  intro i hi
  have : i < 59 := by omega
  interval_cases i
  · show 0 < 1; omega
  · show 1 < 2; omega
  · show 2 < 3; omega
  · show 3 < 4; omega
  · show 4 < 5; omega
  · show 5 < q+3; omega
  · show q+3 < 2*q+5; omega
  · show 2*q+5 < 2*q+7; omega
  · show 2*q+7 < 2*q+8; omega
  · show 2*q+8 < 5*q+1; omega
  · show 5*q+1 < 5*q+2; omega
  · show 5*q+2 < 5*q+4; omega
  · show 5*q+4 < 6*q+3; omega
  · show 6*q+3 < 6*q+4; omega
  · show 6*q+4 < 6*q+5; omega
  · show 6*q+5 < 6*q+6; omega
  · show 6*q+6 < 6*q+7; omega
  · show 6*q+7 < 6*q+8; omega
  · show 6*q+8 < 6*q+9; omega
  · show 6*q+9 < 6*q+10; omega
  · show 6*q+10 < 7*q+7; omega
  · show 7*q+7 < 8*q+11; omega
  · show 8*q+11 < 8*q+12; omega
  · show 8*q+12 < 9*q+7; omega
  · show 9*q+7 < 11*q+5; omega
  · show 11*q+5 < 11*q+6; omega
  · show 11*q+6 < 11*q+8; omega
  · show 11*q+8 < 12*q+8; omega
  · show 12*q+8 < 12*q+9; omega
  · show 12*q+9 < 12*q+10; omega
  · show 12*q+10 < 12*q+11; omega
  · show 12*q+11 < 12*q+13; omega
  · show 12*q+13 < 12*q+14; omega
  · show 12*q+14 < 14*q+10; omega
  · show 14*q+10 < 14*q+12; omega
  · show 14*q+12 < 14*q+14; omega
  · show 14*q+14 < 14*q+15; omega
  · show 14*q+15 < 15*q+11; omega
  · show 15*q+11 < 16*q+11; omega
  · show 16*q+11 < 17*q+12; omega
  · show 17*q+12 < 18*q+10; omega
  · show 18*q+10 < 18*q+11; omega
  · show 18*q+11 < 18*q+13; omega
  · show 18*q+13 < 18*q+14; omega
  · show 18*q+14 < 18*q+16; omega
  · show 18*q+16 < 18*q+17; omega
  · show 18*q+17 < 20*q+14; omega
  · show 20*q+14 < 20*q+15; omega
  · show 20*q+15 < 20*q+18; omega
  · show 20*q+18 < 20*q+20; omega
  · show 20*q+20 < 20*q+21; omega
  · show 20*q+21 < 22*q+15; omega
  · show 22*q+15 < 23*q+16; omega
  · show 23*q+16 < 24*q+14; omega
  · show 24*q+14 < 24*q+15; omega
  · show 24*q+15 < 24*q+16; omega
  · show 24*q+16 < 24*q+17; omega
  · show 24*q+17 < 24*q+18; omega
  · show 24*q+18 < 24*q+19; omega

def pos (q x : ℕ) : ℕ :=
  if 1 ≤ x ∧ x ≤ 2 then 0 + (x - (1))
  else if 12*q+11 ≤ x ∧ x ≤ 18*q+10 then 2 + (x - (12*q+11))
  else if x = 12*q+10 then 6*q+2
  else if x = 3 then 6*q+3
  else if x = 0 then 6*q+4
  else if 18*q+11 ≤ x ∧ x ≤ 24*q+15 then 6*q+5 + (24*q+15 - x)
  else if 5*q+2 ≤ x ∧ x ≤ 11*q+5 then 12*q+10 + (x - (5*q+2))
  else if 4 ≤ x ∧ x ≤ 5*q+1 then 18*q+14 + (5*q+1 - x)
  else if x = 24*q+19 then 23*q+12
  else if x = 24*q+16 then 23*q+13
  else if x = 24*q+18 then 23*q+14
  else if x = 24*q+17 then 23*q+15
  else if 11*q+6 ≤ x ∧ x ≤ 12*q+9 then 23*q+16 + (12*q+9 - x)
  else x

/-- The vertex at the place `k` along the paths. -/
def P (q k : ℕ) : ℕ :=
  if k < 2 then 1 + (k - (0))
  else if k < 6*q+2 then 12*q+11 + (k - (2))
  else if k < 6*q+3 then 12*q+10
  else if k < 6*q+4 then 3
  else if k < 6*q+5 then 0
  else if k < 12*q+10 then 24*q+15 - (k - (6*q+5))
  else if k < 18*q+14 then 5*q+2 + (k - (12*q+10))
  else if k < 23*q+12 then 5*q+1 - (k - (18*q+14))
  else if k < 23*q+13 then 24*q+19
  else if k < 23*q+14 then 24*q+16
  else if k < 23*q+15 then 24*q+18
  else if k < 23*q+16 then 24*q+17
  else if k < 24*q+20 then 12*q+9 - (k - (23*q+16))
  else k

set_option maxHeartbeats 4000000 in
lemma pe0 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 1 ≤ x ∧ x ≤ 2) : pos q x = 0 + (x - (1)) := by
  unfold pos
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe0 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 0 ≤ k ∧ k < 2) : P q k = 1 + (k - (0)) := by
  unfold P
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe1 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 12*q+11 ≤ x ∧ x ≤ 18*q+10) : pos q x = 2 + (x - (12*q+11)) := by
  unfold pos
  iterate 1 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe1 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 2 ≤ k ∧ k < 6*q+2) : P q k = 12*q+11 + (k - (2)) := by
  unfold P
  iterate 1 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe2 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 12*q+10) : pos q x = 6*q+2 := by
  unfold pos
  iterate 2 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe2 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 6*q+2 ≤ k ∧ k < 6*q+3) : P q k = 12*q+10 := by
  unfold P
  iterate 2 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe3 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 3) : pos q x = 6*q+3 := by
  unfold pos
  iterate 3 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe3 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 6*q+3 ≤ k ∧ k < 6*q+4) : P q k = 3 := by
  unfold P
  iterate 3 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe4 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 0) : pos q x = 6*q+4 := by
  unfold pos
  iterate 4 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe4 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 6*q+4 ≤ k ∧ k < 6*q+5) : P q k = 0 := by
  unfold P
  iterate 4 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe5 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 18*q+11 ≤ x ∧ x ≤ 24*q+15) : pos q x = 6*q+5 + (24*q+15 - x) := by
  unfold pos
  iterate 5 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe5 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 6*q+5 ≤ k ∧ k < 12*q+10) : P q k = 24*q+15 - (k - (6*q+5)) := by
  unfold P
  iterate 5 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe6 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 5*q+2 ≤ x ∧ x ≤ 11*q+5) : pos q x = 12*q+10 + (x - (5*q+2)) := by
  unfold pos
  iterate 6 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe6 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 12*q+10 ≤ k ∧ k < 18*q+14) : P q k = 5*q+2 + (k - (12*q+10)) := by
  unfold P
  iterate 6 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe7 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 4 ≤ x ∧ x ≤ 5*q+1) : pos q x = 18*q+14 + (5*q+1 - x) := by
  unfold pos
  iterate 7 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe7 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 18*q+14 ≤ k ∧ k < 23*q+12) : P q k = 5*q+1 - (k - (18*q+14)) := by
  unfold P
  iterate 7 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe8 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+19) : pos q x = 23*q+12 := by
  unfold pos
  iterate 8 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe8 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 23*q+12 ≤ k ∧ k < 23*q+13) : P q k = 24*q+19 := by
  unfold P
  iterate 8 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe9 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+16) : pos q x = 23*q+13 := by
  unfold pos
  iterate 9 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe9 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 23*q+13 ≤ k ∧ k < 23*q+14) : P q k = 24*q+16 := by
  unfold P
  iterate 9 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe10 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+18) : pos q x = 23*q+14 := by
  unfold pos
  iterate 10 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe10 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 23*q+14 ≤ k ∧ k < 23*q+15) : P q k = 24*q+18 := by
  unfold P
  iterate 10 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe11 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+17) : pos q x = 23*q+15 := by
  unfold pos
  iterate 11 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe11 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 23*q+15 ≤ k ∧ k < 23*q+16) : P q k = 24*q+17 := by
  unfold P
  iterate 11 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe12 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 11*q+6 ≤ x ∧ x ≤ 12*q+9) : pos q x = 23*q+16 + (12*q+9 - x) := by
  unfold pos
  iterate 12 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe12 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 23*q+16 ≤ k ∧ k < 24*q+20) : P q k = 12*q+9 - (k - (23*q+16)) := by
  unfold P
  iterate 12 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma posP (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (hx : x < 24*q+20) : pos q x < 24*q+20 ∧ P q (pos q x) = x := by
  rcases (show (1 ≤ x ∧ x ≤ 2) ∨ (12*q+11 ≤ x ∧ x ≤ 18*q+10) ∨ (x = 12*q+10) ∨ (x = 3) ∨ (x = 0) ∨ (18*q+11 ≤ x ∧ x ≤ 24*q+15) ∨ (5*q+2 ≤ x ∧ x ≤ 11*q+5) ∨ (4 ≤ x ∧ x ≤ 5*q+1) ∨ (x = 24*q+19) ∨ (x = 24*q+16) ∨ (x = 24*q+18) ∨ (x = 24*q+17) ∨ (11*q+6 ≤ x ∧ x ≤ 12*q+9) by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [pe0 q hq x h, Pe0 q hq _ (by omega)]; omega
  · rw [pe1 q hq x h, Pe1 q hq _ (by omega)]; omega
  · rw [pe2 q hq x h, Pe2 q hq _ (by omega)]; omega
  · rw [pe3 q hq x h, Pe3 q hq _ (by omega)]; omega
  · rw [pe4 q hq x h, Pe4 q hq _ (by omega)]; omega
  · rw [pe5 q hq x h, Pe5 q hq _ (by omega)]; omega
  · rw [pe6 q hq x h, Pe6 q hq _ (by omega)]; omega
  · rw [pe7 q hq x h, Pe7 q hq _ (by omega)]; omega
  · rw [pe8 q hq x h, Pe8 q hq _ (by omega)]; omega
  · rw [pe9 q hq x h, Pe9 q hq _ (by omega)]; omega
  · rw [pe10 q hq x h, Pe10 q hq _ (by omega)]; omega
  · rw [pe11 q hq x h, Pe11 q hq _ (by omega)]; omega
  · rw [pe12 q hq x h, Pe12 q hq _ (by omega)]; omega

def J (q : ℕ) : List (ℕ × ℕ) := [(2, 12*q+11), (12*q+10, 3), (3, 0), (0, 24*q+15), (4, 24*q+19), (24*q+19, 24*q+16), (24*q+16, 24*q+18), (24*q+18, 24*q+17), (24*q+17, 12*q+9)]

set_option maxHeartbeats 4000000 in
lemma hN (q : ℕ) (hq : 7 ≤ q) : ∀ k, k+1 < 24*q+20 → k ≠ 6*q+1 → k ≠ 12*q+9 → k ≠ 18*q+13 →
    P q (k+1) = P q k + 1 ∧ P q k + 1 < 24*q+16 ∨ P q k = P q (k+1) + 1 ∧ P q k < 24*q+16 ∨ (P q k, P q (k+1)) ∈ J q := by
  intro k h1 h2 h3 h4
  rcases (show (0 ≤ k ∧ k+1 < 2) ∨ (2 ≤ k ∧ k+1 < 6*q+2) ∨ (6*q+5 ≤ k ∧ k+1 < 12*q+10) ∨ (12*q+10 ≤ k ∧ k+1 < 18*q+14) ∨ (18*q+14 ≤ k ∧ k+1 < 23*q+12) ∨ (23*q+16 ≤ k ∧ k+1 < 24*q+20) ∨ k+1 = 2 ∨ k+1 = 6*q+3 ∨ k+1 = 6*q+4 ∨ k+1 = 6*q+5 ∨ k+1 = 23*q+12 ∨ k+1 = 23*q+13 ∨ k+1 = 23*q+14 ∨ k+1 = 23*q+15 ∨ k+1 = 23*q+16 by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [Pe0 q hq k (by omega), Pe0 q hq (k+1) (by omega)]; left; omega
  · rw [Pe1 q hq k (by omega), Pe1 q hq (k+1) (by omega)]; left; omega
  · rw [Pe5 q hq k (by omega), Pe5 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe6 q hq k (by omega), Pe6 q hq (k+1) (by omega)]; left; omega
  · rw [Pe7 q hq k (by omega), Pe7 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe12 q hq k (by omega), Pe12 q hq (k+1) (by omega)]; right; left; omega
  · rw [(Pe0 q hq k (by omega)).trans (show _ = 2 by omega), (Pe1 q hq (k+1) (by omega)).trans (show _ = 12*q+11 by omega)]; right; right; exact .head _
  · rw [(Pe2 q hq k (by omega)).trans (show _ = 12*q+10 by omega), (Pe3 q hq (k+1) (by omega)).trans (show _ = 3 by omega)]; right; right; exact .tail _ (.head _)
  · rw [(Pe3 q hq k (by omega)).trans (show _ = 3 by omega), (Pe4 q hq (k+1) (by omega)).trans (show _ = 0 by omega)]; right; right; exact .tail _ (.tail _ (.head _))
  · rw [(Pe4 q hq k (by omega)).trans (show _ = 0 by omega), (Pe5 q hq (k+1) (by omega)).trans (show _ = 24*q+15 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.head _)))
  · rw [(Pe7 q hq k (by omega)).trans (show _ = 4 by omega), (Pe8 q hq (k+1) (by omega)).trans (show _ = 24*q+19 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · rw [(Pe8 q hq k (by omega)).trans (show _ = 24*q+19 by omega), (Pe9 q hq (k+1) (by omega)).trans (show _ = 24*q+16 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · rw [(Pe9 q hq k (by omega)).trans (show _ = 24*q+16 by omega), (Pe10 q hq (k+1) (by omega)).trans (show _ = 24*q+18 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  · rw [(Pe10 q hq k (by omega)).trans (show _ = 24*q+18 by omega), (Pe11 q hq (k+1) (by omega)).trans (show _ = 24*q+17 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · rw [(Pe11 q hq k (by omega)).trans (show _ = 24*q+17 by omega), (Pe12 q hq (k+1) (by omega)).trans (show _ = 12*q+9 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

set_option maxHeartbeats 4000000 in
lemma hJ (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ J q, GB (24*q+16) p.1 p.2 → Pr (L q) dh p.1 p.2 :=
  List.forall_mem_cons.2 ⟨fun _ => ⟨(2, 31), by decide, Or.inl ⟨show 2 = 2 by omega, show 12*q+11 = 12*q+11 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(3, 30), by decide, Or.inr ⟨show 12*q+10 = 12*q+10 by omega, show 3 = 3 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(0, 3), by decide, Or.inr ⟨show 3 = 3 by omega, show 0 = 0 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (24*q+16) (0) (24*q+15) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun _ => ⟨(4, 59), by decide, Or.inl ⟨show 4 = 4 by omega, show 24*q+19 = 24*q+19 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (24*q+16) (24*q+19) (24*q+16) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (24*q+16) (24*q+16) (24*q+18) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (24*q+16) (24*q+18) (24*q+17) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun _ => ⟨(29, 57), by decide, Or.inr ⟨show 24*q+17 = 24*q+17 by omega, show 12*q+9 = 12*q+9 by omega⟩⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
lemma h1 (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ nh, Br (6*q+1) (12*q+9) (18*q+13) (pos q (L q p.1)) (pos q (L q p.2)) :=
  List.forall_mem_cons.2 ⟨show Br (6*q+1) (12*q+9) (18*q+13) (pos q (0)) (pos q (1)) by rw [pe4 q hq (0) (by omega), pe0 q hq (1) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q+1) (12*q+9) (18*q+13) (pos q (2)) (pos q (3)) by rw [pe0 q hq (2) (by omega), pe3 q hq (3) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q+1) (12*q+9) (18*q+13) (pos q (3)) (pos q (4)) by rw [pe3 q hq (3) (by omega), pe7 q hq (4) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q+1) (12*q+9) (18*q+13) (pos q (5*q+1)) (pos q (5*q+2)) by rw [pe7 q hq (5*q+1) (by omega), pe6 q hq (5*q+2) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q+1) (12*q+9) (18*q+13) (pos q (11*q+5)) (pos q (11*q+6)) by rw [pe6 q hq (11*q+5) (by omega), pe12 q hq (11*q+6) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q+1) (12*q+9) (18*q+13) (pos q (12*q+9)) (pos q (12*q+10)) by rw [pe12 q hq (12*q+9) (by omega), pe2 q hq (12*q+10) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q+1) (12*q+9) (18*q+13) (pos q (12*q+10)) (pos q (12*q+11)) by rw [pe2 q hq (12*q+10) (by omega), pe1 q hq (12*q+11) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q+1) (12*q+9) (18*q+13) (pos q (18*q+10)) (pos q (18*q+11)) by rw [pe1 q hq (18*q+10) (by omega), pe5 q hq (18*q+11) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q+1) (12*q+9) (18*q+13) (pos q (24*q+16)) (pos q (24*q+17)) by rw [pe9 q hq (24*q+16) (by omega), pe11 q hq (24*q+17) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q+1) (12*q+9) (18*q+13) (pos q (24*q+17)) (pos q (24*q+19)) by rw [pe11 q hq (24*q+17) (by omega), pe8 q hq (24*q+19) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q+1) (12*q+9) (18*q+13) (pos q (24*q+18)) (pos q (24*q+19)) by rw [pe10 q hq (24*q+18) (by omega), pe8 q hq (24*q+19) (by omega)]; unfold Br; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
lemma h0 (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ dh, ¬ Br (6*q+1) (12*q+9) (18*q+13) (pos q (L q p.1)) (pos q (L q p.2)) :=
  List.forall_mem_cons.2 ⟨show ¬ Br (6*q+1) (12*q+9) (18*q+13) (pos q (0)) (pos q (3)) by rw [pe4 q hq (0) (by omega), pe3 q hq (3) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (6*q+1) (12*q+9) (18*q+13) (pos q (2)) (pos q (12*q+11)) by rw [pe0 q hq (2) (by omega), pe1 q hq (12*q+11) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (6*q+1) (12*q+9) (18*q+13) (pos q (3)) (pos q (12*q+10)) by rw [pe3 q hq (3) (by omega), pe2 q hq (12*q+10) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (6*q+1) (12*q+9) (18*q+13) (pos q (4)) (pos q (24*q+19)) by rw [pe7 q hq (4) (by omega), pe8 q hq (24*q+19) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (6*q+1) (12*q+9) (18*q+13) (pos q (12*q+9)) (pos q (24*q+17)) by rw [pe12 q hq (12*q+9) (by omega), pe11 q hq (24*q+17) (by omega)]; unfold Br; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
lemma hR (q : ℕ) (hq : 7 ≤ q) : ∀ v, v+1 < 24*q+16 → ¬ Br (6*q+1) (12*q+9) (18*q+13) (pos q v) (pos q (v+1)) ∨ Pr (L q) nh v (v+1) := by
  intro v hv
  rcases (show v = 0 ∨ (1 ≤ v ∧ v < 2) ∨ v = 2 ∨ v = 3 ∨ (4 ≤ v ∧ v < 5*q+1) ∨ v = 5*q+1 ∨ (5*q+2 ≤ v ∧ v < 11*q+5) ∨ v = 11*q+5 ∨ (11*q+6 ≤ v ∧ v < 12*q+9) ∨ v = 12*q+9 ∨ v = 12*q+10 ∨ (12*q+11 ≤ v ∧ v < 18*q+10) ∨ v = 18*q+10 ∨ (18*q+11 ≤ v ∧ v < 24*q+15) by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; right; exact ⟨(0, 1), by decide, Or.inl ⟨show 0 = 0 by omega, show 0+1 = 1 by omega⟩⟩
  · left; rw [pe0 q hq v (by omega), pe0 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(2, 3), by decide, Or.inl ⟨show 2 = 2 by omega, show 2+1 = 3 by omega⟩⟩
  · subst h; right; exact ⟨(3, 4), by decide, Or.inl ⟨show 3 = 3 by omega, show 3+1 = 4 by omega⟩⟩
  · left; rw [pe7 q hq v (by omega), pe7 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(10, 11), by decide, Or.inl ⟨show 5*q+1 = 5*q+1 by omega, show 5*q+1+1 = 5*q+2 by omega⟩⟩
  · left; rw [pe6 q hq v (by omega), pe6 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(25, 26), by decide, Or.inl ⟨show 11*q+5 = 11*q+5 by omega, show 11*q+5+1 = 11*q+6 by omega⟩⟩
  · left; rw [pe12 q hq v (by omega), pe12 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(29, 30), by decide, Or.inl ⟨show 12*q+9 = 12*q+9 by omega, show 12*q+9+1 = 12*q+10 by omega⟩⟩
  · subst h; right; exact ⟨(30, 31), by decide, Or.inl ⟨show 12*q+10 = 12*q+10 by omega, show 12*q+10+1 = 12*q+11 by omega⟩⟩
  · left; rw [pe1 q hq v (by omega), pe1 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(41, 42), by decide, Or.inl ⟨show 18*q+10 = 18*q+10 by omega, show 18*q+10+1 = 18*q+11 by omega⟩⟩
  · left; rw [pe5 q hq v (by omega), pe5 q hq (v+1) (by omega)]; unfold Br; omega

set_option maxHeartbeats 4000000 in
lemma hX (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ Xs (24*q+16), ¬ Br (6*q+1) (12*q+9) (18*q+13) (pos q p.1) (pos q p.2) ∨ Pr (L q) nh p.1 p.2 :=
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (6*q+1) (12*q+9) (18*q+13) (pos q (0)) (pos q (24*q+15)) by rw [pe4 q hq (0) (by omega), pe5 q hq (24*q+15) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(56, 57), by decide, Or.inl ⟨show 24*q+16 = 24*q+16 by omega, show 24*q+17 = 24*q+17 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (6*q+1) (12*q+9) (18*q+13) (pos q (24*q+16)) (pos q (24*q+18)) by rw [pe9 q hq (24*q+16) (by omega), pe10 q hq (24*q+18) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (6*q+1) (12*q+9) (18*q+13) (pos q (24*q+16)) (pos q (24*q+19)) by rw [pe9 q hq (24*q+16) (by omega), pe8 q hq (24*q+19) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (6*q+1) (12*q+9) (18*q+13) (pos q (24*q+17)) (pos q (24*q+18)) by rw [pe11 q hq (24*q+17) (by omega), pe10 q hq (24*q+18) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(57, 59), by decide, Or.inl ⟨show 24*q+17 = 24*q+17 by omega, show 24*q+19 = 24*q+19 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(58, 59), by decide, Or.inl ⟨show 24*q+18 = 24*q+18 by omega, show 24*q+19 = 24*q+19 by omega⟩⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
lemma pos_inj (q : ℕ) (hq : 7 ≤ q) : ∀ v < 24*q+20, ∀ u < 24*q+20, pos q v = pos q u → v = u := by
  intro v hv u hu e
  rw [← (posP q hq v hv).2, e, (posP q hq u hu).2]

set_option maxHeartbeats 4000000 in
lemma x0_3 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+16) (L q 0) (L q 3) = 3 := by
  show xc (24*q+16) (0) (3) = _
  unfold xc df; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma x0_13 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+16) (L q 0) (L q 13) = 6*q+3 := by
  show xc (24*q+16) (0) (6*q+3) = _
  unfold xc df; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma x0_15 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+16) (L q 0) (L q 15) = 6*q+5 := by
  show xc (24*q+16) (0) (6*q+5) = _
  unfold xc df; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma x0_56 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+16) (L q 0) (L q 56) = 24*q+16 := by
  show xc (24*q+16) (0) (24*q+16) = _
  unfold xc df; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma x0_57 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+16) (L q 0) (L q 57) = 24*q+17 := by
  show xc (24*q+16) (0) (24*q+17) = _
  unfold xc df; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma x0_59 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+16) (L q 0) (L q 59) = 24*q+19 := by
  show xc (24*q+16) (0) (24*q+19) = _
  unfold xc df; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem result (q : ℕ) (hq : 7 ≤ q) : ∃ τ : Fin (24*q+16+4) → Perm (Fin (24*q+16+4)),
    TriRot (fun i j => Br (6*q+1) (12*q+9) (18*q+13) i.val j.val) τ := by
  have B := bas q hq
  refine asm B 60 (L q) (by omega) (hL q hq) (show 24*q+19 < 24*q+16 + 4 by omega) T0 T1 new del ck (hold q hq B) (hnew q hq)
    W ?_ os fc (pos q) (fun v hv => (posP q hq v hv).1) (pos_inj q hq) _ _ _
    (adj_of (L q) (pos q) (P q) nh dh (J q) (Xs (24*q+16)) (by omega) (fun v hv => (posP q hq v hv).1) (fun v hv => (posP q hq v hv).2) (hN q hq) (hJ q hq) (h1 q hq) (h0 q hq)
      (hR q hq) (hX q hq) (.head _) (Xs2 _))
  intro a ha
  by_cases c0 : a = 0
  · subst c0; right
    refine ⟨show 0 < 24*q+16 by omega, by decide +kernel, 2, by unfold dom; omega, (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (24*q+16) (L q 0) (L q 15) by rw [x0_15 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (24*q+16) (L q 0) (L q 56) by rw [x0_56 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (24*q+16) (L q 0) (L q 59) by rw [x0_59 q hq]; omega), List.forall_mem_nil _⟩)⟩)⟩), ?_⟩
    intro R hR st al
    refine connH0 q hq R hR ?_ ?_ ?_ ?_
    · intro x hx n0 n1 n2
      have h := st x hx (List.forall_mem_cons.2 ⟨(show x ≠ xc (24*q+16) (L q 0) (L q 15) by rw [x0_15 q hq]; exact n0), (List.forall_mem_cons.2 ⟨(show x ≠ xc (24*q+16) (L q 0) (L q 56) by rw [x0_56 q hq]; exact n1), (List.forall_mem_cons.2 ⟨(show x ≠ xc (24*q+16) (L q 0) (L q 59) by rw [x0_59 q hq]; exact n2), List.forall_mem_nil _⟩)⟩)⟩)
      rw [show L q 0 % 1 = 0 from (show (0) % 1 = 0 by omega)] at h
      exact h
    · have h : R (xc (24*q+16) (L q 0) (L q 15)) (xc (24*q+16) (L q 0) (L q 13)) := al (15, 13) (by decide)
      rw [x0_15 q hq, x0_13 q hq] at h; exact h
    · have h : R (xc (24*q+16) (L q 0) (L q 56)) (xc (24*q+16) (L q 0) (L q 57)) := al (56, 57) (by decide)
      rw [x0_56 q hq, x0_57 q hq] at h; exact h
    · have h : R (xc (24*q+16) (L q 0) (L q 59)) (xc (24*q+16) (L q 0) (L q 3)) := al (59, 3) (by decide)
      rw [x0_59 q hq, x0_3 q hq] at h; exact h
  · skip
    left; exact (show ∀ a < 60, a ≠ 0 → W a = [] by decide) a ha c0

end C1.S2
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
theorem tri_44 : ∃ τ : Fin 44 → Perm (Fin 44), TriRot (fun i j => Br 4 27 35 i.val j.val) τ := by
  refine rowsN 44 4 27 35 [0x1521092b1e13221716060a0e0b141b1a080d11251227241019022328052a1f200f1c26182904030c071d0000,0x1a061b22172907050e0904262a18142310280b161c030d250a080f21202b241e13271d1f15110c1912000000,0x25170b0923161e192015142b291000110a08040c06130f2a221f241c1a2105280e2607271b181d0d00000012,0x6151d23072819200a1b0c1110172b0d26252a14210e1f1a270129080b1c09221813241e000f120000001605,0x1712260b2511051f0c2b1a180d282407091c012a1308270a2014162322150200291b1e100e1d0f0000192106,0x2220170c2a1c1a10141e190a0823021f1215292b27211d110e030913041826011b070b1628000025000d240f,0x131d08101b1a200c11121c24190a04261f162302090d1e18280e01150314290f2721250b000000002b172a22,0x241100051012181528260f0b130c2a22022921201d19012b1a0d1b161e04170e1f14230000000a1c27092503,0x11192524021d280e170f0b1501031827142b1e0022051c0c2a2026040d0a13210623000000291f16101a121b,0x230e201a1c00060307181d2a1204011e0f1324152b260b1f1021190c14251627050000000217111b0d282229,0xc2412170102152b0811061a22252900041f271c0f10280703160d192a26181d0000000e051e2014231b1321,0xd23041106142b1e2416261c071b1325052717030e1a101d012a18220002120000001521200809280f29191f,0x1f26270209151713190308001c010a0e2a11160f201b1a29251d221206070000002b10141e24282321180504,0x1825061e2405230129101b2700202114192a130a07092228080b1d17260000002b11030f1216021f1c04151a,0x1001114190a092126280229182722032b101505251f04061b1e1a1d0000001c17082a240c121307160b2320,0x270a2419290d12161d042a011a07201325022b1f141c230926281e000000081803171b22210c00050615110b,0x121c19001d18292a040b01252b210e0217260a230d070620050c0000001a220915161303272824081f1e1b14,0x1d1e031521081302000c251b240f0d16070e090b1f0417271800000001290a1a2822052b2a231426201c0619,0x1c0b140f1a24162318190908020e0c15281d20271e0a21040000002b250607100d291f0126221b2a05000317,0x20082106030f0c221e021504272923280e0700111b2a1800000025091c0519241d011a0d1f2b10170a160b26,0x7020c0d1119012725242b1009220b2a16031f061a2000000029050017281c0826040f1b0a0e231218211d1e,0x29271e0a04171f000f0d121d03060508230c1b1311000000211c280b021901260925182024101a0e2a22072b,0x1e132b1d000921281f2005140e2a270f0c0b07290000001b02251c0a2403061922120d04101a081101261823,0x9221f2105200e1c1a08030c1112070113141d000000260f0400151b0a0b1025192806230d02292b1e2a2724,0x504161b122a0029101a27070f1c280a2421000000010903152313260c1f2b02110d221d25140e200b061e08,0xf0305200a1e1c09061d07121408172b150000000b0c0e260d22002928271b230110112a161f210225240413,0x80d07010b10031d2a29181e0a241204000000222306051709270c0e1f1100151620280213262521140f2b1c,0xe0c1c122b030f18152a1f230626252400000d281014190817052001091321161e02040011270b0a2207291d,0x1914221308060b1b01072328050900002900251e2411120d0f2b022a160c031f201827150421261a0e10170a,0x3070a18161f1b04130e0d0f2500000000242208192820010b1a2b2723101112140c2126172a150629050902,0x211613040e1b0a1a0514100d000000180b202601032b290023172a021112280724061c190f15220908250c27,0x1001022a13221d11270a28000000260c210f060e29232519070917031816042b001a14050b1b1c241512080d,0x2090e1c0d0110061b270000001a150b110a2804262208162b1903141d001e170705291218252a1324230f0c,0x140f231f180b11261c0000001b2b09060d04051a282513022915271e07241d030800120c190a1601170e102a,0x41b1a0e200727140000001626051929031812092a0b021e24060a0d081d1511101f01171c002b0f0c132825,0x261a0d071f0e140b0000290216130f2120170c1208001b051d240618150125042a032b0a09191e1028271c11,0xa1018161421000012130e03040b1a171c1e021b000f07220c261f0529082706232a19282b20011d09110d15,0xb281008220000000d00160615021f191d0503070c120a23110f21201b172a131c1e0e29010904271a2b1418,0x28180103000000122b1f24171d1908051e06141015020c0b0007041a13230f2a210e1611221c0d291b0a2009,0x1b050f000000040d022511222300100906120e21011d2a241f1814072b1e20291a190c1c030b171513080a16,0x1f0000002b2a0803011719210d162018090f1d0a24110e1c1b0b0612221405041502252313071e260c1a10,0x160000000c04080f211c13091715031b0122102405182b121e0a0e2527202314021d00061a0d190b111f2607,0x25150c0d0a0b1700052811061022230826021e031c1604072421091a1b120f20131d01271819141f0e,0x15260f23020709051e130c16111227011c0d042900210610081f191b0b0a2524171a140318221d200e28] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_68 : ∃ τ : Fin 68 → Perm (Fin 68), TriRot (fun i j => Br 13 33 49 i.val j.val) τ := by
  refine fixed 68 13 33 49 64 1
    [(1,2,true),(35,12,true),(34,1,true),(3,1,true),(0,1,true),(63,17,false),(12,16,true),(11,8,false),(67,1,true),(64,1,true),(66,1,true),(65,1,true),(33,6,false)]
    [[(2,39),(3,34),(4,18),(5,40),(6,19),(7,41),(8,24),(9,37),(10,49),(11,32),(12,8),(13,58),(14,60),(15,25),(16,56),(18,13),(19,12),(20,9),(21,53),(22,20),(23,30),(24,29),(25,27),(26,10),(27,36),(28,55),(29,23),(30,33),(31,61),(32,43),(34,57),(35,59),(36,14),(37,62),(38,17),(39,54),(40,48),(41,6),(42,28),(43,26),(44,2),(45,51),(46,50),(47,21),(48,38),(50,22),(51,5),(52,7),(53,44),(54,16),(55,11),(56,4),(57,45),(58,35),(59,46),(60,52),(62,42)]]
    [[(17,65),(33,66),(49,67),(61,64),(64,3),(65,47),(66,31),(67,15)]]
    [[61],[17],[33],[49]]
    [(0,1,35),(0,17,15),(0,58,1),(0,64,65),(0,67,34),(1,32,55),(1,38,43),(1,40,17),(1,55,62),(1,63,32),(1,66,63),(2,3,37),(2,32,66),(2,60,3),(3,4,38),(3,20,50),(3,52,18),(3,61,4),(3,65,64),(3,66,67),(3,67,65),(4,27,42),(4,33,34),(4,52,27),(4,53,19),(5,12,11),(5,25,46),(5,28,43),(5,34,35),(5,46,14),(5,53,28),(9,16,19),(9,19,50),(9,35,58),(11,12,46),(11,18,21),(11,21,52),(11,37,60),(12,19,22),(12,22,53),(12,38,61),(14,25,43),(14,38,25),(15,17,65),(15,32,62),(15,59,54),(15,65,67),(16,33,50),(16,50,65),(17,40,55),(17,46,47),(17,54,59),(18,52,67),(19,42,52),(19,49,34),(19,53,67),(19,58,35),(19,67,49),(20,43,53),(20,65,50),(21,28,27),(21,41,62),(21,60,37),(21,62,30),(22,61,38),(27,28,62),(27,34,33),(28,35,34),(30,41,59),(30,54,41),(32,35,66),(32,65,62),(34,67,66),(38,63,43),(40,47,46),(42,49,52),(43,50,53)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_92 : ∃ τ : Fin 92 → Perm (Fin 92), TriRot (fun i j => Br 19 45 67 i.val j.val) τ := by
  refine fixed 92 19 45 67 88 1
    [(1,2,true),(47,18,true),(46,1,true),(3,1,true),(0,1,true),(87,23,false),(17,22,true),(16,13,false),(91,1,true),(88,1,true),(90,1,true),(89,1,true),(45,7,false)]
    [[(2,53),(3,46),(4,24),(5,54),(6,25),(7,55),(8,26),(9,56),(10,27),(11,57),(12,34),(13,51),(14,67),(15,44),(16,12),(17,78),(18,80),(19,82),(20,84),(21,35),(22,76),(24,19),(25,18),(26,17),(27,16),(28,13),(29,73),(30,28),(31,42),(32,41),(33,40),(34,39),(35,37),(36,14),(37,50),(38,75),(39,33),(40,32),(41,31),(42,45),(43,85),(44,59),(46,77),(47,79),(48,81),(49,83),(50,20),(51,86),(52,23),(53,74),(54,66),(55,6),(56,8),(57,10),(58,38),(59,36),(60,2),(61,71),(62,70),(63,69),(64,68),(65,29),(66,52),(68,30),(69,5),(70,7),(71,9),(72,11),(73,60),(74,22),(75,15),(76,4),(77,61),(78,47),(79,62),(80,48),(81,63),(82,49),(83,64),(84,72),(86,58)]]
    [[(23,89),(45,90),(67,91),(85,88),(88,3),(89,65),(90,43),(91,21)]]
    [[85],[23],[45],[67]]
    [(0,1,47),(0,23,21),(0,78,1),(0,88,89),(0,91,46),(1,44,75),(1,52,59),(1,54,23),(1,75,86),(1,87,44),(1,90,87),(2,3,49),(2,44,90),(2,80,3),(3,4,50),(3,26,68),(3,70,24),(3,81,4),(3,89,88),(3,90,91),(3,91,89),(4,35,56),(4,45,46),(4,70,35),(4,71,25),(5,36,57),(5,46,47),(5,71,36),(6,17,16),(6,34,63),(6,63,19),(11,22,25),(11,25,68),(11,47,78),(13,24,27),(13,27,70),(13,49,80),(14,25,28),(14,28,71),(14,50,81),(16,17,63),(19,34,59),(19,52,34),(21,23,89),(21,44,86),(21,81,74),(21,89,91),(22,45,68),(22,68,89),(23,54,75),(23,64,65),(23,74,81),(24,70,91),(25,56,70),(25,67,46),(25,71,91),(25,78,47),(25,91,67),(26,57,71),(26,89,68),(27,80,49),(28,39,38),(28,56,85),(28,81,50),(28,85,41),(35,46,45),(36,47,46),(38,39,85),(41,56,81),(41,74,56),(44,47,90),(44,89,86),(46,91,90),(52,87,59),(54,65,64),(56,67,70),(57,68,71)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_116 : ∃ τ : Fin 116 → Perm (Fin 116), TriRot (fun i j => Br 25 57 85 i.val j.val) τ := by
  refine fixed 116 25 57 85 112 1
    [(1,2,true),(59,24,true),(58,1,true),(3,1,true),(0,1,true),(111,29,false),(22,28,true),(21,18,false),(115,1,true),(112,1,true),(114,1,true),(113,1,true),(57,8,false)]
    [[(2,67),(3,58),(4,30),(5,68),(6,31),(7,69),(8,32),(9,70),(10,33),(11,71),(12,34),(13,72),(14,35),(15,73),(16,44),(17,65),(18,85),(19,56),(20,16),(21,98),(22,100),(23,102),(24,104),(25,106),(26,108),(27,45),(28,96),(30,25),(31,24),(32,23),(33,22),(34,21),(35,20),(36,17),(37,93),(38,36),(39,54),(40,53),(41,52),(42,51),(43,50),(44,49),(45,47),(46,18),(47,64),(48,95),(49,43),(50,42),(51,41),(52,40),(53,39),(54,57),(55,109),(56,75),(58,97),(59,99),(60,101),(61,103),(62,105),(63,107),(64,26),(65,110),(66,29),(67,94),(68,84),(69,6),(70,8),(71,10),(72,12),(73,14),(74,48),(75,46),(76,2),(77,91),(78,90),(79,89),(80,88),(81,87),(82,86),(83,37),(84,66),(86,38),(87,5),(88,7),(89,9),(90,11),(91,13),(92,15),(93,76),(94,28),(95,19),(96,4),(97,77),(98,59),(99,78),(100,60),(101,79),(102,61),(103,80),(104,62),(105,81),(106,63),(107,82),(108,92),(110,74)]]
    [[(29,113),(57,114),(85,115),(109,112),(112,3),(113,83),(114,55),(115,27)]]
    [[109],[29],[57],[85]]
    [(0,1,59),(0,29,27),(0,98,1),(0,112,113),(0,115,58),(1,56,95),(1,66,75),(1,68,29),(1,95,110),(1,111,56),(1,114,111),(2,3,61),(2,56,114),(2,100,3),(3,4,62),(3,32,86),(3,88,30),(3,101,4),(3,113,112),(3,114,115),(3,115,113),(4,43,70),(4,57,58),(4,88,43),(4,89,31),(5,44,71),(5,58,59),(5,89,44),(7,22,21),(7,43,80),(7,80,24),(13,28,31),(13,31,86),(13,59,98),(15,30,33),(15,33,88),(15,61,100),(16,31,34),(16,34,89),(16,62,101),(21,22,80),(24,43,75),(24,66,43),(27,29,113),(27,56,110),(27,103,94),(27,113,115),(28,57,86),(28,86,113),(29,68,95),(29,82,83),(29,94,103),(30,88,115),(31,70,88),(31,85,58),(31,89,115),(31,98,59),(31,115,85),(32,71,89),(32,113,86),(33,100,61),(34,101,62),(35,50,49),(35,71,108),(35,108,52),(43,58,57),(44,59,58),(49,50,108),(52,71,103),(52,94,71),(56,59,114),(56,113,110),(58,115,114),(66,111,75),(68,83,82),(70,85,88),(71,86,89)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_140 : ∃ τ : Fin 140 → Perm (Fin 140), TriRot (fun i j => Br 31 69 103 i.val j.val) τ := by
  refine fixed 140 31 69 103 136 1
    [(1,2,true),(71,30,true),(70,1,true),(3,1,true),(0,1,true),(135,35,false),(27,34,true),(26,23,false),(139,1,true),(136,1,true),(138,1,true),(137,1,true),(69,9,false)]
    [[(2,81),(3,70),(4,36),(5,82),(6,37),(7,83),(8,38),(9,84),(10,39),(11,85),(12,40),(13,86),(14,41),(15,87),(16,42),(17,88),(18,43),(19,89),(20,54),(21,79),(22,103),(23,68),(24,20),(25,118),(26,120),(27,122),(28,124),(29,126),(30,128),(31,130),(32,132),(33,55),(34,116),(36,31),(37,30),(38,29),(39,28),(40,27),(41,26),(42,25),(43,24),(44,21),(45,113),(46,44),(47,66),(48,65),(49,64),(50,63),(51,62),(52,61),(53,60),(54,59),(55,57),(56,22),(57,78),(58,115),(59,53),(60,52),(61,51),(62,50),(63,49),(64,48),(65,47),(66,69),(67,133),(68,91),(70,117),(71,119),(72,121),(73,123),(74,125),(75,127),(76,129),(77,131),(78,32),(79,134),(80,35),(81,114),(82,102),(83,6),(84,8),(85,10),(86,12),(87,14),(88,16),(89,18),(90,58),(91,56),(92,2),(93,111),(94,110),(95,109),(96,108),(97,107),(98,106),(99,105),(100,104),(101,45),(102,80),(104,46),(105,5),(106,7),(107,9),(108,11),(109,13),(110,15),(111,17),(112,19),(113,92),(114,34),(115,23),(116,4),(117,93),(118,71),(119,94),(120,72),(121,95),(122,73),(123,96),(124,74),(125,97),(126,75),(127,98),(128,76),(129,99),(130,77),(131,100),(132,112),(134,90)]]
    [[(35,137),(69,138),(103,139),(133,136),(136,3),(137,101),(138,67),(139,33)]]
    [[133],[35],[69],[103]]
    [(0,1,71),(0,35,33),(0,118,1),(0,136,137),(0,139,70),(1,68,115),(1,80,91),(1,82,35),(1,115,134),(1,135,68),(1,138,135),(2,3,73),(2,68,138),(2,120,3),(3,4,74),(3,38,104),(3,106,36),(3,121,4),(3,137,136),(3,138,139),(3,139,137),(4,51,84),(4,69,70),(4,106,51),(4,107,37),(5,52,85),(5,70,71),(5,107,52),(8,27,26),(8,52,97),(8,97,29),(15,34,37),(15,37,104),(15,71,118),(17,36,39),(17,39,106),(17,73,120),(18,37,40),(18,40,107),(18,74,121),(26,27,97),(29,52,91),(29,80,52),(33,35,137),(33,68,134),(33,125,114),(33,137,139),(34,69,104),(34,104,137),(35,82,115),(35,100,101),(35,114,125),(36,106,139),(37,84,106),(37,103,70),(37,107,139),(37,118,71),(37,139,103),(38,85,107),(38,137,104),(39,120,73),(40,121,74),(42,61,60),(42,86,131),(42,131,63),(51,70,69),(52,71,70),(60,61,131),(63,86,125),(63,114,86),(68,71,138),(68,137,134),(70,139,138),(80,135,91),(82,101,100),(84,103,106),(85,104,107)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_164 : ∃ τ : Fin 164 → Perm (Fin 164), TriRot (fun i j => Br 37 81 121 i.val j.val) τ := by
  refine fixed 164 37 81 121 160 1
    [(1,2,true),(83,36,true),(82,1,true),(3,1,true),(0,1,true),(159,41,false),(32,40,true),(31,28,false),(163,1,true),(160,1,true),(162,1,true),(161,1,true),(81,10,false)]
    [[(2,95),(3,82),(4,42),(5,96),(6,43),(7,97),(8,44),(9,98),(10,45),(11,99),(12,46),(13,100),(14,47),(15,101),(16,48),(17,102),(18,49),(19,103),(20,50),(21,104),(22,51),(23,105),(24,64),(25,93),(26,121),(27,80),(28,24),(29,138),(30,140),(31,142),(32,144),(33,146),(34,148),(35,150),(36,152),(37,154),(38,156),(39,65),(40,136),(42,37),(43,36),(44,35),(45,34),(46,33),(47,32),(48,31),(49,30),(50,29),(51,28),(52,25),(53,133),(54,52),(55,78),(56,77),(57,76),(58,75),(59,74),(60,73),(61,72),(62,71),(63,70),(64,69),(65,67),(66,26),(67,92),(68,135),(69,63),(70,62),(71,61),(72,60),(73,59),(74,58),(75,57),(76,56),(77,55),(78,81),(79,157),(80,107),(82,137),(83,139),(84,141),(85,143),(86,145),(87,147),(88,149),(89,151),(90,153),(91,155),(92,38),(93,158),(94,41),(95,134),(96,120),(97,6),(98,8),(99,10),(100,12),(101,14),(102,16),(103,18),(104,20),(105,22),(106,68),(107,66),(108,2),(109,131),(110,130),(111,129),(112,128),(113,127),(114,126),(115,125),(116,124),(117,123),(118,122),(119,53),(120,94),(122,54),(123,5),(124,7),(125,9),(126,11),(127,13),(128,15),(129,17),(130,19),(131,21),(132,23),(133,108),(134,40),(135,27),(136,4),(137,109),(138,83),(139,110),(140,84),(141,111),(142,85),(143,112),(144,86),(145,113),(146,87),(147,114),(148,88),(149,115),(150,89),(151,116),(152,90),(153,117),(154,91),(155,118),(156,132),(158,106)]]
    [[(41,161),(81,162),(121,163),(157,160),(160,3),(161,119),(162,79),(163,39)]]
    [[157],[41],[81],[121]]
    [(0,1,83),(0,41,39),(0,138,1),(0,160,161),(0,163,82),(1,80,135),(1,94,107),(1,96,41),(1,135,158),(1,159,80),(1,162,159),(2,3,85),(2,80,162),(2,140,3),(3,4,86),(3,44,122),(3,124,42),(3,141,4),(3,161,160),(3,162,163),(3,163,161),(4,59,98),(4,81,82),(4,124,59),(4,125,43),(5,60,99),(5,82,83),(5,125,60),(9,32,31),(9,61,114),(9,114,34),(17,40,43),(17,43,122),(17,83,138),(19,42,45),(19,45,124),(19,85,140),(20,43,46),(20,46,125),(20,86,141),(31,32,114),(34,61,107),(34,94,61),(39,41,161),(39,80,158),(39,147,134),(39,161,163),(40,81,122),(40,122,161),(41,96,135),(41,118,119),(41,134,147),(42,124,163),(43,98,124),(43,121,82),(43,125,163),(43,138,83),(43,163,121),(44,99,125),(44,161,122),(45,140,85),(46,141,86),(49,72,71),(49,101,154),(49,154,74),(59,82,81),(60,83,82),(71,72,154),(74,101,147),(74,134,101),(80,83,162),(80,161,158),(82,163,162),(94,159,107),(96,119,118),(98,121,124),(99,122,125)] ?_
  decide +kernel

end C7
end

section
open OMA.S_oeis_a394083
def Good (n : ℕ) : Prop := ∃ b1 b2 b3, 1 ≤ b1 ∧ b1 + 2 ≤ b2 ∧ b2 + 2 ≤ b3 ∧ b3 + 3 ≤ n ∧ ∃ τ : Fin n → Equiv.Perm (Fin n), TriRot (fun i j => C7.Br b1 b2 b3 i.val j.val) τ

theorem goodS2 (n : ℕ) (hn : n % 24 = 20) (h : 44 ≤ n) : Good n := by
  rcases (show n = 44 ∨ n = 68 ∨ n = 92 ∨ n = 116 ∨ n = 140 ∨ n = 164 ∨ 188 ≤ n by omega) with e | e | e | e | e | e | e
  · subst e; refine ⟨_, _, _, ?_, ?_, ?_, ?_, C7.tri_44⟩ <;> omega
  · subst e; refine ⟨_, _, _, ?_, ?_, ?_, ?_, C7.tri_68⟩ <;> omega
  · subst e; refine ⟨_, _, _, ?_, ?_, ?_, ?_, C7.tri_92⟩ <;> omega
  · subst e; refine ⟨_, _, _, ?_, ?_, ?_, ?_, C7.tri_116⟩ <;> omega
  · subst e; refine ⟨_, _, _, ?_, ?_, ?_, ?_, C7.tri_140⟩ <;> omega
  · subst e; refine ⟨_, _, _, ?_, ?_, ?_, ?_, C7.tri_164⟩ <;> omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 24*q+16+4 := ⟨(n-20)/24, by omega⟩
    refine ⟨_, _, _, ?_, ?_, ?_, ?_, C1.S2.result q (by omega)⟩ <;> omega

/-- The cycle complement of order `n`, `n % 24 = 20`, has a rotation with the step's number of faces. -/
theorem fam (n : ℕ) (hn : 33 ≤ n) (h : n % 24 = 20) :
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 4) / 3 := by
  obtain ⟨b1, b2, b3, h1, h2, h3, h4, τ, hτ⟩ := goodS2 n h (by omega)
  obtain ⟨r, hr, hf⟩ := Del.cycle_of_br (by omega) ⟨h1, h2, h3, h4⟩ τ hτ.cyc hτ.supp hτ.tri
  exact ⟨r, hr, by omega⟩
end

end Cyc4S2

theorem OMA.solution : OMA.R_oeis_a394083_R1_H3_R1_H3_R1.H4 := by
  intro n hn h
  exact Cyc4S2.fam n hn h
