import OMAReductions.R_oeis_a394083_R1_H3_R1_H2_R1
import Mathlib

-- Step oeis-a394083.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a394083.R1.H3.R1.H2.R1
-- Credit: @doncan-orozco

/-! The complement of the n-cycle for n % 24 = 6. A cyclic pattern of index two or three on a ring
with six further vertices, patched, gives a triangular rotation system of K_n minus three paths; deleting three
disjoint edges leaves the cycle complement with the required number of faces. Small orders are given as tables. -/

namespace Cyc3A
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

/-! The three missing paths `0 … b1`, `b1+1 … b2`, `b2+1 … n-1`. -/

/-- Neighbours along the numbering, but for the two steps after `b1` and `b2`, are the missing edges. -/
def Br (b1 b2 i j : ℕ) : Prop := i ≠ j ∧ (i + 1 = j → i = b1 ∨ i = b2) ∧ (j + 1 = i → j = b1 ∨ j = b2)

theorem deg_ok {n b1 b2 : ℕ} (hn : 8 ≤ n) (τ : Fin n → Perm (Fin n)) (cyc : ∀ v, (τ v).IsCycle)
    (supp : ∀ v u, τ v u ≠ u ↔ Br b1 b2 v.val u.val) (v z : Fin n) (h : Br b1 b2 v.val z.val) : τ v (τ v z) ≠ z := by
  intro e
  have all : ∀ u, Br b1 b2 v.val u.val → u = z ∨ u = τ v z := by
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
/-- The cycle complement: three more edges are deleted. -/
theorem cycle_of_br {n b1 b2 : ℕ} (hn : 8 ≤ n) (hb : 1 ≤ b1 ∧ b1 + 2 ≤ b2 ∧ b2 + 3 ≤ n) (τ : Fin n → Perm (Fin n))
    (cyc : ∀ v, (τ v).IsCycle) (supp : ∀ v u, τ v u ≠ u ↔ Br b1 b2 v.val u.val)
    (tri : ∀ u v : Fin n, Br b1 b2 u.val v.val → τ (τ v u) v = u) :
    ∃ r : Perm (OMA.S_oeis_a394083.Dart n), OMA.S_oeis_a394083.IsRotation r ∧ 3 * OMA.S_oeis_a394083.faces r + 3 = n * (n - 3) := by
  let S : ℕ → ℕ → Prop := fun a b => (a = b1 ∧ b = b1 + 1) ∨ (a = b2 ∧ b = b2 + 1) ∨ (a = n - 1 ∧ b = 0)
  let Dl : Fin n → Fin n → Prop := fun a b => S a.val b.val ∨ S b.val a.val
  obtain ⟨σ, sc, ss, f, hf, hc⟩ := del (fun a b : Fin n => Br b1 b2 a.val b.val) Dl
    (fun e => e.1 ≠ e.2 ∧ (e.1.val + 1) % n ≠ e.2.val ∧ (e.2.val + 1) % n ≠ e.1.val)
    (by
      rintro ⟨a, b⟩
      have ha := a.isLt; have hb' := b.isLt
      show ((a ≠ b ∧ (a.val + 1) % n ≠ b.val ∧ (b.val + 1) % n ≠ a.val) ↔ (Br b1 b2 a.val b.val ∧ ¬ (S a.val b.val ∨ S b.val a.val)))
      rw [CycBridge.next_eq ha, CycBridge.next_eq hb', Ne, Fin.ext_iff]
      generalize a.val = x at *
      generalize b.val = y at *
      constructor
      · rintro ⟨h1, h2, h3⟩
        have h2' : x + 1 ≠ y := by intro e; rw [if_pos (by omega)] at h2; exact h2 e
        have h3' : y + 1 ≠ x := by intro e; rw [if_pos (by omega)] at h3; exact h3 e
        refine ⟨⟨h1, fun e => absurd e h2', fun e => absurd e h3'⟩, ?_⟩
        rintro ((⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩))
        · omega
        · omega
        · rw [if_neg (by omega)] at h2; exact h2 e2.symm
        · omega
        · omega
        · rw [if_neg (by omega)] at h3; exact h3 e2.symm
      · rintro ⟨⟨h1, h2, h3⟩, h⟩
        refine ⟨h1, fun e => ?_, fun e => ?_⟩
        · by_cases c : ¬ x + 1 < n
          · rw [if_neg c] at e; exact h (Or.inl (Or.inr (Or.inr ⟨by omega, e.symm⟩)))
          · rw [if_pos (not_not.mp c)] at e
            rcases h2 e with k | k
            · exact h (Or.inl (Or.inl ⟨k, by omega⟩))
            · exact h (Or.inl (Or.inr (Or.inl ⟨k, by omega⟩)))
        · by_cases c : ¬ y + 1 < n
          · rw [if_neg c] at e; exact h (Or.inr (Or.inr (Or.inr ⟨by omega, e.symm⟩)))
          · rw [if_pos (not_not.mp c)] at e
            rcases h3 e with k | k
            · exact h (Or.inr (Or.inl ⟨k, by omega⟩))
            · exact h (Or.inr (Or.inr (Or.inl ⟨k, by omega⟩))))
    (by intro a b h; unfold Br at *; omega) (by intro a h; unfold Br at h; omega)
    (by intro a b h; exact h.symm)
    (by intro a b h; have ha := a.isLt; have hb' := b.isLt; rcases h with (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩) <;> (refine ⟨?_, ?_, ?_⟩ <;> omega))
    (by intro a b c h h'; have ha := a.isLt; have hb' := b.isLt; have hc' := c.isLt; apply Fin.ext; rcases h with (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩) <;>
      rcases h' with (⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩) | (⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩) <;> omega)
    τ cyc supp tri (deg_ok hn τ cyc supp)
  have cd : Nat.card {p : Fin n × Fin n // Dl p.1 p.2} = 6 := by
    let z : ℕ → Fin n := fun k => ⟨k % n, Nat.mod_lt _ (by omega)⟩
    have hz : ∀ k, k < n → (z k).val = k := fun k hk => Nat.mod_eq_of_lt hk
    have h1 := hz b1 (by omega); have h2 := hz (b1+1) (by omega); have h3 := hz b2 (by omega)
    have h4 := hz (b2+1) (by omega); have h5 := hz (n-1) (by omega); have h6 := hz 0 (by omega)
    refine card_list Dl [(z b1, z (b1+1)), (z (b1+1), z b1), (z b2, z (b2+1)), (z (b2+1), z b2), (z (n-1), z 0), (z 0, z (n-1))] ?_ ?_
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.ext_iff, h1, h2, h3, h4, h5, h6, List.nodup_nil, not_false_eq_true, and_true]
      and_intros <;> omega
    · rintro ⟨a, b⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.ext_iff, h1, h2, h3, h4, h5, h6, Dl, S]
      constructor
      · rintro ((⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩)) <;> simp [e1, e2]
      · rintro (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩) <;> simp [e1, e2]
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
    have hc' : 6 * OMA.S_oeis_a394083.faces r + 6 = 2 * Nat.card (OMA.S_oeis_a394083.Dart n) := hc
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
def Br (b1 b2 i j : ℕ) : Prop := i ≠ j ∧ (i + 1 = j → i = b1 ∨ i = b2) ∧ (j + 1 = i → j = b1 ∨ j = b2)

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
namespace C6
open C7

/-- Codes: `x < m` a ring vertex (or a ring difference), `m + j` the apex `j`. -/
def fB (m : ℕ) (ph D : ℕ → ℕ → ℕ) (v u : ℕ) : ℕ :=
  if v < m then
    let y := ph (v % 2) (if u < m then df m v u else u)
    if y < m then up m v y else y
  else if u < m then up m u (D (v - m) (u % 2)) else u

/-- Base graph: all pairs but ring neighbours and pairs of apexes. -/
def GB (m v u : ℕ) : Prop :=
  (v < m ∧ u < m ∧ v ≠ u ∧ v + 1 ≠ u ∧ u + 1 ≠ v ∧ ¬ (v = 0 ∧ u + 1 = m) ∧ ¬ (u = 0 ∧ v + 1 = m)) ∨
  (v < m ∧ m ≤ u) ∨ (m ≤ v ∧ u < m)

def dom (m x : ℕ) : Prop := (2 ≤ x ∧ x + 2 ≤ m) ∨ (m ≤ x ∧ x < m + 6)

/-- The face at the dart `x` of a ring vertex of parity `p` closes. -/
def FF (m : ℕ) (ph D : ℕ → ℕ → ℕ) (p x : ℕ) : Prop :=
  dom m (ph p x) ∧ ph p x ≠ x ∧
  (ph p x < m → x < m → ph ((p + ph p x) % 2) (m - ph p x) < m ∧
    (ph p x + ph ((p + ph p x) % 2) (m - ph p x) = x ∨
    ph p x + ph ((p + ph p x) % 2) (m - ph p x) = x + m)) ∧
  (ph p x < m → m ≤ x → ph ((p + ph p x) % 2) (m - ph p x) = x) ∧
  (m ≤ ph p x → x < m ∧ D (ph p x - m) p = x)

structure Bas (m : ℕ) (ph D : ℕ → ℕ → ℕ) : Prop where
  ev : m % 2 = 0
  big : 8 ≤ m
  z : ∀ p x, ¬ dom m x → ph p x = x
  F : ∀ p < 2, ∀ x, dom m x → FF m ph D p x
  A : ∀ j < 6, ∀ p < 2, 2 ≤ D j p ∧ D j p + 2 ≤ m ∧ D j p % 2 = 1 ∧ ph ((p + D j p) % 2) (m + j) = m - D j p
  S : ∀ j < 6, Nat.gcd (D j 0 + D j 1) m = 2
  C : ∀ p < 2, ∀ R : ℕ → ℕ → Prop, Equivalence R → (∀ x, dom m x → R x (ph p x)) →
    ∀ x y, dom m x → dom m y → R x y

/-- One face gives three rows of `FF`. -/
lemma tri3 {m : ℕ} {ph D : ℕ → ℕ → ℕ} (ev : m % 2 = 0) {p1 p2 p3 x1 y1 x2 y2 x3 y3 : ℕ}
    (h : ph p1 x1 = y1 ∧ ph p2 x2 = y2 ∧ ph p3 x3 = y3)
    (hp : p1 < 2 ∧ p2 = (p1 + x1) % 2 ∧ p3 = (p1 + y1) % 2)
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
    have e : (p2 + y2) % 2 = p1 := by omega
    have e' : m - y2 = x1 := by omega
    rw [h2, e, e', h1]
    refine ⟨.inl (by omega), by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ => by omega⟩
  · unfold FF
    have e : (p3 + y3) % 2 = p2 := by omega
    have e' : m - y3 = x2 := by omega
    rw [h3, e, e', h2]
    refine ⟨.inl (by omega), by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ => by omega⟩

/-- The same for the face at the apex `j`. -/
lemma tri2 {m : ℕ} {ph D : ℕ → ℕ → ℕ} (ev : m % 2 = 0) {j p d p' : ℕ} (hj : j < 6)
    (h : ph p d = m + j ∧ ph p' (m + j) = m - d) (hD : D j p = d)
    (hp : p < 2 ∧ p' = (p + d) % 2) (hx : 2 ≤ d ∧ d + 2 ≤ m) :
    FF m ph D p d ∧ FF m ph D p' (m + j) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · unfold FF
    rw [h1]
    refine ⟨.inr (by omega), by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ => ⟨by omega, ?_⟩⟩
    rw [Nat.add_sub_cancel_left]; exact hD
  · unfold FF
    have e : (p' + (m - d)) % 2 = p := by omega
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

/-- `gcd = 2` from a Bezout relation with a small constant. -/
lemma gcd_two {S m : ℕ} (A B c : ℕ) (h : A*S = B*m + c ∨ B*m = A*S + c)
    (h2 : m % 2 = 0) (hc : c = 2 ∧ S % 2 = 0 ∨ S % 4 = 2 ∧ (c = 4 ∨ c = 8 ∨ c = 16 ∨ c = 32)) : Nat.gcd S m = 2 := by
  have g1 := Nat.gcd_dvd_left S m
  have g2 := Nat.gcd_dvd_right S m
  have g3 : 2 ∣ Nat.gcd S m := Nat.dvd_gcd (by omega) (by omega)
  have g4 : Nat.gcd S m ∣ c := by
    rcases h with h | h
    · exact (Nat.dvd_add_right (g2.mul_left B)).1 (h ▸ g1.mul_left A)
    · exact (Nat.dvd_add_right (g1.mul_left A)).1 (h ▸ g2.mul_left B)
  have g5 := Nat.le_of_dvd (by omega) g4
  generalize Nat.gcd S m = g at *
  have : g ≤ 32 := by omega
  interval_cases g <;> omega

section
variable {m : ℕ} {ph D : ℕ → ℕ → ℕ} (B : Bas m ph D)
include B

lemma fB_ring {v u : ℕ} (hv : v < m) (hu : u < m) : fB m ph D v u =
    if ph (v%2) (df m v u) < m then up m v (ph (v%2) (df m v u)) else ph (v%2) (df m v u) := by
  unfold fB; simp only [if_pos hv, if_pos hu]
lemma fB_ra {v u : ℕ} (hv : v < m) (hu : m ≤ u) : fB m ph D v u =
    if ph (v%2) u < m then up m v (ph (v%2) u) else ph (v%2) u := by
  unfold fB; simp only [if_pos hv, if_neg (not_lt.2 hu)]
lemma fB_ar {v u : ℕ} (hv : m ≤ v) (hu : u < m) : fB m ph D v u = up m u (D (v - m) (u % 2)) := by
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

lemma fB_id {v u : ℕ} (hv : v < m + 6) (hu : u < m + 6) (h : ¬ GB m v u) : fB m ph D v u = u := by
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
lemma fB_tri {v u : ℕ} (hv : v < m + 6) (hu : u < m + 6) (h : GB m v u) :
    fB m ph D v u < m + 6 ∧ GB m v (fB m ph D v u) ∧ fB m ph D v u ≠ u ∧
      fB m ph D (fB m ph D v u) v = u := by
  have big := B.big; have ev := B.ev
  by_cases c : v < m
  · have hp : v % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases c' : u < m
    · have hd := (GB_df big c c').1 h
      have dl : df m v u < m := by unfold df; split_ifs <;> omega
      obtain ⟨f1, f2, f3, f4, f5⟩ := B.F _ hp _ hd
      rw [fB_ring B c c']
      set y := ph (v%2) (df m v u) with hy
      by_cases cy : y < m
      · rw [if_pos cy]
        have w : up m v y < m := by unfold up; split_ifs <;> omega
        have dy : 2 ≤ y ∧ y + 2 ≤ m := by unfold dom at f1; omega
        have g : GB m v (up m v y) := by unfold GB up; split_ifs <;> omega
        have d2 : df m (up m v y) v = m - y := by unfold df up; split_ifs <;> omega
        have p2 : up m v y % 2 = (v % 2 + y) % 2 := by unfold up; split_ifs <;> omega
        have f := f3 cy dl
        have f' := (B.F _ (Nat.mod_lt (v%2+y) (by omega)) (m - y) (.inl (by omega))).1
        refine ⟨by omega, g, ?_, ?_⟩
        · intro E; apply f2
          have : df m v (up m v y) = y := by unfold df up; split_ifs <;> omega
          rw [← this, E]
        · rw [fB_ring B w c, d2, p2]
          set z := ph ((v%2+y)%2) (m-y) with hz
          have zl : z < m := f.1
          rw [if_pos zl]
          exact arith1 m v u y z c c' zl dy f.2
      · rw [if_neg cy]
        obtain ⟨_, f⟩ := f5 (by omega)
        have : y < m + 6 := by unfold dom at f1; omega
        refine ⟨this, .inr (.inl ⟨c, by omega⟩), by omega, ?_⟩
        rw [fB_ar B (by omega) c, f]
        unfold up df; split_ifs <;> omega
    · have hd : dom m u := .inr (by omega)
      obtain ⟨f1, f2, f3, f4, f5⟩ := B.F _ hp _ hd
      rw [fB_ra B c (by omega)]
      set y := ph (v%2) u with hy
      have cy : y < m := by by_contra cy; exact absurd (f5 (by omega)).1 c'
      rw [if_pos cy]
      have w : up m v y < m := by unfold up; split_ifs <;> omega
      have dy : 2 ≤ y ∧ y + 2 ≤ m := by unfold dom at f1; omega
      have g : GB m v (up m v y) := by unfold GB up; split_ifs <;> omega
      have d2 : df m (up m v y) v = m - y := by unfold df up; split_ifs <;> omega
      have p2 : up m v y % 2 = (v % 2 + y) % 2 := by unfold up; split_ifs <;> omega
      refine ⟨by omega, g, by omega, ?_⟩
      rw [fB_ring B w c, d2, p2, f4 cy (by omega), if_neg c']
  · have c' : u < m := by unfold GB at h; omega
    have hp : u % 2 < 2 := Nat.mod_lt _ (by omega)
    obtain ⟨a1, a2, a3, a4⟩ := B.A (v - m) (by omega) _ hp
    rw [fB_ar B (by omega) c']
    set d := D (v-m) (u%2) with hd
    have w : up m u d < m := by unfold up; split_ifs <;> omega
    have p2 : up m u d % 2 = (u % 2 + d) % 2 := by unfold up; split_ifs <;> omega
    refine ⟨by omega, .inr (.inr ⟨by omega, w⟩), ?_, ?_⟩
    · unfold up; split_ifs <;> omega
    · rw [fB_ra B w (by omega), p2, show v = m + (v - m) by omega, a4, if_pos (by omega)]
      unfold up; split_ifs <;> omega

/-- One cycle at a ring vertex. -/
lemma cyc_ring {v : ℕ} (hv : v < m) (g : Perm (Fin (m+6))) (hg : ∀ u, (g u).val = fB m ph D v u.val) :
    g.IsCycle := by
  have big := B.big
  have hp : v % 2 < 2 := Nat.mod_lt _ (by omega)
  -- the vertex at the dart `x`
  let dc : ℕ → ℕ := fun x => if x < m then up m v x else x
  have dl : ∀ x, dom m x → dc x < m + 6 := by
    intro x hx; simp only [dc]; unfold up dom at *; split_ifs <;> omega
  have hn : 0 < m + 6 := by omega
  let pt : ℕ → Fin (m+6) := fun x => ⟨dc x % (m+6), Nat.mod_lt _ hn⟩
  have ptv : ∀ x, dom m x → (pt x).val = dc x := fun x hx => Nat.mod_eq_of_lt (dl x hx)
  have key : ∀ x, dom m x → g (pt x) = pt (ph (v%2) x) := by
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
      show g.SameCycle (pt x) (pt (ph (v%2) x))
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
lemma cyc_apex {v : ℕ} (hv : m ≤ v) (hv' : v < m + 6) (g : Perm (Fin (m+6)))
    (hg : ∀ u, (g u).val = fB m ph D v u.val) : g.IsCycle := by
  have big := B.big; have ev := B.ev
  have hj : v - m < 6 := by omega
  obtain ⟨a1, a2, a3, _⟩ := B.A _ hj 0 (by omega)
  obtain ⟨b1, b2, b3, _⟩ := B.A _ hj 1 (by omega)
  have hS := B.S _ hj
  set d0 := D (v-m) 0
  set d1 := D (v-m) 1
  have hn : 0 < m := by omega
  let pt : ℕ → Fin (m+6) := fun x => ⟨x % m, by have := Nat.mod_lt x hn; omega⟩
  have st : ∀ x, x % 2 = 0 → g (pt x) = pt (x + d0) := by
    intro x hx
    apply Fin.ext
    have hl := Nat.mod_lt x hn
    have e : (x % m) % 2 = 0 := by rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero ev)]; exact hx
    rw [hg]
    show fB m ph D v (x % m) = (x + d0) % m
    rw [fB_ar B hv hl, e, Nat.add_mod x d0 m, Nat.mod_eq_of_lt (show d0 < m by omega)]
    show up m (x%m) d0 = _
    exact arith2 m _ d0 hl (by omega)
  have st' : ∀ x, x % 2 = 1 → g (pt x) = pt (x + d1) := by
    intro x hx
    apply Fin.ext
    have hl := Nat.mod_lt x hn
    have e : (x % m) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero ev)]; exact hx
    rw [hg]
    show fB m ph D v (x % m) = (x + d1) % m
    rw [fB_ar B hv hl, e, Nat.add_mod x d1 m, Nat.mod_eq_of_lt (show d1 < m by omega)]
    show up m (x%m) d1 = _
    exact arith2 m _ d1 hl (by omega)
  have two : ∀ k, g.SameCycle (pt 0) (pt (k * (d0 + d1))) := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul]
    | succ k ih =>
      have e : (k * (d0+d1)) % 2 = 0 := by rw [Nat.mul_mod, show (d0+d1)%2 = 0 by omega, Nat.mul_zero]
      have := Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 ih)
      rw [st _ e, st' _ (by omega)] at this
      rwa [show k * (d0+d1) + d0 + d1 = (k+1) * (d0+d1) by ring] at this
  -- a multiple of the sum is 2
  obtain ⟨k0, _, hk0⟩ := Nat.exists_mul_mod_eq_one_of_coprime (n := (d0+d1)/2) (k := m/2) (by
      have h1 : Nat.gcd ((d0+d1)/2) (m/2) = 1 := by
        have := Nat.gcd_div (m := d0+d1) (n := m) (k := 2) (by omega) (by omega)
        rw [this, hS]
      exact h1) (by omega)
  have k2 : (k0 * (d0+d1)) % m = 2 := by
    have e1 : k0 * (d0+d1) = 2 * ((d0+d1)/2 * k0) := by
      have : d0 + d1 = 2 * ((d0+d1)/2) := by omega
      calc k0 * (d0+d1) = k0 * (2 * ((d0+d1)/2)) := by rw [← this]
        _ = _ := by ring
    have e2 : m = 2 * (m/2) := by omega
    rw [e1, e2, Nat.mul_mod_mul_left, hk0]
  have evs : ∀ t, g.SameCycle (pt 0) (pt (2*t)) := by
    intro t
    have := two (t * k0)
    have e : pt (t * k0 * (d0+d1)) = pt (2*t) := by
      apply Fin.ext
      show t * k0 * (d0+d1) % m = 2*t % m
      rw [mul_assoc, Nat.mul_mod, k2, Nat.mul_comm 2 t, Nat.mul_mod t 2 m, Nat.mod_eq_of_lt (show 2 < m by omega)]
    rwa [e] at this
  have lt0 : ∀ x, x < m → (pt x).val = x := fun x hx => Nat.mod_eq_of_lt hx
  refine ⟨pt 0, ?_, ?_⟩
  · rw [st 0 rfl]
    intro E
    have := congrArg Fin.val E
    rw [lt0 _ (by omega), lt0 _ (by omega)] at this
    omega
  · intro u hu
    have c : u.val < m := by
      by_contra c; apply hu; apply Fin.ext; rw [hg]; exact fB_aa B hv (by omega)
    rcases Nat.mod_two_eq_zero_or_one u.val with e | e
    · have := evs (u.val/2)
      rwa [show 2 * (u.val/2) = u.val by omega, show pt u.val = u from Fin.ext (lt0 _ c)] at this
    · -- step once more from the odd vertex
      have h1 := evs ((u.val + d1)/2)
      rw [show 2 * ((u.val+d1)/2) = u.val + d1 by omega, ← st' _ e, show pt u.val = u from Fin.ext (lt0 _ c)] at h1
      exact Perm.sameCycle_apply_right.1 h1
end
end C6
end

section
open Equiv
namespace C6.A
open C7

def ph0 (q x : ℕ) : ℕ :=
  if x < 12*q+4 then
    if x < 12*q-2 then
      if x < 4 then
        if x = 2 then 12*q+8 else
        if x = 3 then 24*q+3 else
        x
      else
        if 6*q+7 ≤ x ∧ x ≤ 12*q-3 ∧ (x-(6*q+7))%2 = 0 then 6 + 4*((x-(6*q+7))/2) else
        if x < 12*q-11 then
          if 4 ≤ x ∧ x ≤ 12*q-12 ∧ (x-(4))%4 = 0 then 6*q+5 + 2*((x-(4))/4) else
          if 9 ≤ x ∧ x ≤ 6*q+1 ∧ ((6*q+1)-x)%2 = 0 then 24*q-4 - 4*(((6*q+1)-x)/2) else
          if 6 ≤ x ∧ x ≤ 12*q-14 ∧ (x-(6))%4 = 0 then 18*q+5 + 2*((x-(6))/4) else
          if x = 7 then 12*q+4 else
          if x = 6*q+5 then 3 else
          if x = 5 then 24*q else
          if x = 6*q+3 then 24*q+5 else
          x
        else
          if x = 12*q-10 then 24*q-3 else
          if x = 12*q-8 then 12*q-6 else
          if x = 12*q-4 then 12*q+3 else
          if x = 12*q-6 then 12*q-10 else
          x
    else
      if x = 12*q then 2 else
      if x = 12*q+2 then 12*q else
      if x = 12*q-1 then 12*q-8 else
      if x = 12*q-2 then 6*q+3 else
      if x = 12*q+3 then 24*q+1 else
      if x = 12*q+1 then 24*q+2 else
      x
  else
    if x < 24*q-2 then
      if x < 12*q+9 then
        if x = 12*q+7 then 12*q+10 else
        if x = 12*q+6 then 24*q-2 else
        if x = 12*q+8 then 7 else
        if x = 12*q+4 then 9 else
        if x = 12*q+5 then 12*q-4 else
        x
      else
        if 12*q+14 ≤ x ∧ x ≤ 24*q-6 ∧ ((24*q-6)-x)%4 = 0 then 6*q+1 - 2*(((24*q-6)-x)/4) else
        if 12*q+12 ≤ x ∧ x ≤ 24*q-8 ∧ ((24*q-8)-x)%4 = 0 then 18*q-1 - 2*(((24*q-8)-x)/4) else
        if x < 18*q+2 then
          if 12*q+9 ≤ x ∧ x ≤ 18*q-1 ∧ ((18*q-1)-x)%2 = 0 then 24*q-6 - 4*(((18*q-1)-x)/2) else
          if x = 12*q+10 then 4 else
          if x = 18*q+1 then 24*q+4 else
          x
        else
          if 18*q+7 ≤ x ∧ x ≤ 24*q-3 ∧ (x-(18*q+7))%2 = 0 then 8 + 4*((x-(18*q+7))/2) else
          if x = 18*q+5 then 12*q+2 else
          if x = 18*q+3 then 12*q+5 else
          if x = 24*q-4 then 12*q+6 else
          x
    else
      if x < 24*q+2 then
        if x = 24*q-2 then 12*q-2 else
        if x = 24*q then 12*q+7 else
        if x = 24*q+1 then 5 else
        x
      else
        if x = 24*q+2 then 12*q-1 else
        if x = 24*q+3 then 12*q+1 else
        if x = 24*q+4 then 18*q+3 else
        if x = 24*q+5 then 18*q+1 else
        x

def ph1 (q x : ℕ) : ℕ :=
  if x < 12*q+3 then
    if x < 6*q+1 then
      if x < 5 then
        if x = 3 then 12*q-7 else
        if x = 4 then 12*q+4 else
        if x = 2 then 20*q+2 else
        x
      else
        if x < 6*q-1 then
          if 5 ≤ x ∧ x ≤ 6*q-5 ∧ ((6*q-5)-x)%2 = 0 then 6*q+1 + 2*(((6*q-5)-x)/2) else
          if x < 4*q-1 then
            if 6 ≤ x ∧ x ≤ 4*q-6 ∧ (x-(6))%4 = 0 then 6*q+4 + 2*((x-(6))/4) else
            if 8 ≤ x ∧ x ≤ 4*q-8 ∧ (x-(8))%4 = 0 then 14*q+6 + 2*((x-(8))/4) else
            if x = 4*q-2 then 4*q else
            if x = 4*q-4 then 16*q else
            x
          else
            if 4*q+4 ≤ x ∧ x ≤ 6*q-2 ∧ ((6*q-2)-x)%2 = 0 then 24*q-6 - 4*(((6*q-2)-x)/2) else
            if x = 4*q+2 then 4*q-2 else
            if x = 4*q then 12*q-2 else
            if x = 6*q-3 then 24*q+4 else
            x
        else
          if x = 6*q then 12*q+2 else
          if x = 6*q-1 then 24*q+5 else
          x
    else
      if x < 12*q-5 then
        if 6*q+1 ≤ x ∧ x ≤ 12*q-9 ∧ (x-(6*q+1))%2 = 0 then 6*q-7 - 2*((x-(6*q+1))/2) else
        if x < 8*q+1 then
          if 6*q+4 ≤ x ∧ x ≤ 8*q-4 ∧ (x-(6*q+4))%2 = 0 then 6*q-4 - 2*((x-(6*q+4))/2) else
          if x = 8*q-2 then 20*q else
          if x = 8*q then 12*q-4 else
          if x = 6*q+2 then 18*q else
          x
        else
          if 10*q ≤ x ∧ x ≤ 12*q-6 ∧ (x-(10*q))%2 = 0 then 6 + 4*((x-(10*q))/2) else
          if 8*q+2 ≤ x ∧ x ≤ 10*q-6 ∧ ((10*q-6)-x)%2 = 0 then 10*q+2 + 2*(((10*q-6)-x)/2) else
          if x = 10*q-4 then 4*q-4 else
          if x = 10*q-2 then 2 else
          if x = 12*q-7 then 24*q else
          x
      else
        if x < 12*q-1 then
          if x = 12*q-3 then 24*q-7 else
          if x = 12*q-5 then 6*q-2 else
          if x = 12*q-4 then 12*q else
          if x = 12*q-2 then 18*q-2 else
          x
        else
          if x = 12*q then 24*q-4 else
          if x = 12*q+2 then 16*q+2 else
          if x = 12*q+1 then 24*q+2 else
          if x = 12*q-1 then 24*q+3 else
          x
  else
    if x < 18*q-1 then
      if x < 18*q-3 then
        if 12*q+3 ≤ x ∧ x ≤ 18*q-5 ∧ ((18*q-5)-x)%2 = 0 then 18*q-1 + 2*(((18*q-5)-x)/2) else
        if x < 14*q+1 then
          if 12*q+6 ≤ x ∧ x ≤ 14*q-2 ∧ ((14*q-2)-x)%2 = 0 then 24*q-8 - 4*(((14*q-2)-x)/2) else
          if x = 14*q then 4*q+2 else
          if x = 12*q+4 then 20*q+4 else
          x
        else
          if 16*q+2 ≤ x ∧ x ≤ 18*q-4 ∧ ((18*q-4)-x)%2 = 0 then 18*q+2 + 2*(((18*q-4)-x)/2) else
          if 14*q+6 ≤ x ∧ x ≤ 16*q ∧ (x-(14*q+6))%2 = 0 then 14*q - 2*((x-(14*q+6))/2) else
          if x = 14*q+2 then 10*q else
          if x = 14*q+4 then 14*q+2 else
          x
      else
        if x = 18*q-3 then 6*q-5 else
        if x = 18*q-2 then 18*q-5 else
        x
    else
      if x < 24*q-5 then
        if 18*q-1 ≤ x ∧ x ≤ 24*q-11 ∧ (x-(18*q-1))%2 = 0 then 18*q-7 - 2*((x-(18*q-1))/2) else
        if x < 20*q+1 then
          if 18*q+4 ≤ x ∧ x ≤ 20*q-4 ∧ (x-(18*q+4))%2 = 0 then 8 + 4*((x-(18*q+4))/2) else
          if x = 18*q+2 then 6*q-3 else
          if x = 18*q then 14*q+4 else
          if x = 20*q then 24*q-2 else
          if x = 20*q-2 then 10*q-2 else
          x
        else
          if 20*q+8 ≤ x ∧ x ≤ 24*q-8 ∧ ((24*q-8)-x)%4 = 0 then 18*q-4 - 2*(((24*q-8)-x)/4) else
          if 20*q+6 ≤ x ∧ x ≤ 24*q-6 ∧ ((24*q-6)-x)%4 = 0 then 10*q-6 - 2*(((24*q-6)-x)/4) else
          if x = 24*q-7 then 12*q+1 else
          if x = 24*q-9 then 12*q-5 else
          if x = 20*q+4 then 6*q else
          if x = 20*q+2 then 4 else
          x
      else
        if x < 24*q+1 then
          if x = 24*q-3 then 6*q+2 else
          if x = 24*q-4 then 20*q-2 else
          if x = 24*q-2 then 10*q-4 else
          if x = 24*q then 24*q-5 else
          if x = 24*q-5 then 24*q+1 else
          x
        else
          if x = 24*q+1 then 12*q-3 else
          if x = 24*q+2 then 12*q-1 else
          if x = 24*q+3 then 24*q-3 else
          if x = 24*q+4 then 6*q-1 else
          if x = 24*q+5 then 18*q-3 else
          x

def ph (q p x : ℕ) : ℕ := if p = 0 then ph0 q x else ph1 q x

lemma phr0 (q x : ℕ) : ph q 0 x = ph0 q x := rfl
lemma phr1 (q x : ℕ) : ph q 1 x = ph1 q x := rfl
def D (q j p : ℕ) : ℕ :=
  if j = 0 then (if p = 0 then 5 else 12*q-7)
  else if j = 1 then (if p = 0 then 12*q+3 else 24*q-5)
  else if j = 2 then (if p = 0 then 12*q+1 else 12*q+1)
  else if j = 3 then (if p = 0 then 3 else 12*q-1)
  else if j = 4 then (if p = 0 then 18*q+1 else 6*q-3)
  else if j = 5 then (if p = 0 then 6*q+3 else 6*q-1)
  else 0

lemma z0 (q : ℕ) (hq : 4 ≤ q) (x : ℕ) (hx : ¬ dom (24*q) x) : ph0 q x = x := by
  unfold dom at hx
  unfold ph0
  by_cases h : x < 12*q+4
  · refine (if_pos h).trans ?_
    by_cases h : x < 12*q-2
    · refine (if_pos h).trans ?_
      by_cases h : x < 4
      · refine (if_pos h).trans ?_
        iterate 2 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 12*q-11
        · refine (if_pos h).trans ?_
          iterate 7 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
    · refine (if_neg h).trans ?_
      iterate 6 refine (if_neg (by omega)).trans ?_
      rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 24*q-2
    · refine (if_pos h).trans ?_
      by_cases h : x < 12*q+9
      · refine (if_pos h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 2 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 18*q+2
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 24*q+2
      · refine (if_pos h).trans ?_
        iterate 3 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 4 refine (if_neg (by omega)).trans ?_
        rfl

lemma z1 (q : ℕ) (hq : 4 ≤ q) (x : ℕ) (hx : ¬ dom (24*q) x) : ph1 q x = x := by
  unfold dom at hx
  unfold ph1
  by_cases h : x < 12*q+3
  · refine (if_pos h).trans ?_
    by_cases h : x < 6*q+1
    · refine (if_pos h).trans ?_
      by_cases h : x < 5
      · refine (if_pos h).trans ?_
        iterate 3 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 6*q-1
        · refine (if_pos h).trans ?_
          iterate 1 refine (if_neg (by omega)).trans ?_
          by_cases h : x < 4*q-1
          · refine (if_pos h).trans ?_
            iterate 4 refine (if_neg (by omega)).trans ?_
            rfl
          · refine (if_neg h).trans ?_
            iterate 4 refine (if_neg (by omega)).trans ?_
            rfl
        · refine (if_neg h).trans ?_
          iterate 2 refine (if_neg (by omega)).trans ?_
          rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 12*q-5
      · refine (if_pos h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 8*q+1
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 5 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 12*q-1
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 18*q-1
    · refine (if_pos h).trans ?_
      by_cases h : x < 18*q-3
      · refine (if_pos h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 14*q+1
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        iterate 2 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 24*q-5
      · refine (if_pos h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 20*q+1
        · refine (if_pos h).trans ?_
          iterate 5 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 6 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 24*q+1
        · refine (if_pos h).trans ?_
          iterate 5 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 5 refine (if_neg (by omega)).trans ?_
          rfl

lemma l0 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < q-2) :
    ph q 1 (6 + 4*j) = 6*q+4 + 2*j ∧ ph q 1 (6*q-2 - 2*j) = 24*q-6 - 4*j ∧ ph q 1 (18*q-4 - 2*j) = 18*q+2 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l1 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < q-3) :
    ph q 1 (6*q+4 + 2*j) = 6*q-4 - 2*j ∧ ph q 1 (24*q-8 - 4*j) = 18*q-4 - 2*j ∧ ph q 1 (18*q+4 + 2*j) = 8 + 4*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l2 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < q-2) :
    ph q 1 (24*q-6 - 4*j) = 10*q-6 - 2*j ∧ ph q 1 (10*q + 2*j) = 6 + 4*j ∧ ph q 1 (14*q+6 + 2*j) = 14*q - 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l3 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < q-3) :
    ph q 1 (10*q-6 - 2*j) = 10*q+2 + 2*j ∧ ph q 1 (8 + 4*j) = 14*q+6 + 2*j ∧ ph q 1 (14*q-2 - 2*j) = 24*q-8 - 4*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l4 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < 3*q-3) :
    ph q 0 (4 + 4*j) = 6*q+5 + 2*j ∧ ph q 0 (6*q+1 - 2*j) = 24*q-4 - 4*j ∧ ph q 1 (18*q-5 - 2*j) = 18*q-1 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l5 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < 3*q-4) :
    ph q 0 (24*q-6 - 4*j) = 6*q+1 - 2*j ∧ ph q 0 (6*q+7 + 2*j) = 6 + 4*j ∧ ph q 1 (18*q-1 + 2*j) = 18*q-7 - 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l6 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < 3*q-4) :
    ph q 0 (6 + 4*j) = 18*q+5 + 2*j ∧ ph q 0 (18*q-1 - 2*j) = 24*q-6 - 4*j ∧ ph q 1 (6*q-5 - 2*j) = 6*q+1 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l7 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < 3*q-4) :
    ph q 0 (24*q-8 - 4*j) = 18*q-1 - 2*j ∧ ph q 0 (18*q+7 + 2*j) = 8 + 4*j ∧ ph q 1 (6*q+1 + 2*j) = 6*q-7 - 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l8 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (12*q-10) = 24*q-3 ∧ ph q 0 (12*q+7) = 12*q+10 ∧ ph q 1 (3) = 12*q-7 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)

lemma l9 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (2) = 12*q+8 ∧ ph q 0 (12*q+6) = 24*q-2 ∧ ph q 0 (12*q-8) = 12*q-6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l10 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (7) = 12*q+4 ∧ ph q 1 (12*q-3) = 24*q-7 ∧ ph q 0 (12*q-4) = 12*q+3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l11 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (24*q-2) = 12*q-2 ∧ ph q 0 (12*q) = 2 ∧ ph q 0 (12*q+2) = 12*q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l12 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (12*q-1) = 12*q-8 ∧ ph q 1 (24*q-7) = 12*q+1 ∧ ph q 0 (12*q+8) = 7 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l13 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (12*q+4) = 9 ∧ ph q 0 (12*q+5) = 12*q-4 ∧ ph q 1 (24*q-9) = 12*q-5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l14 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (12*q-2) = 6*q+3 ∧ ph q 0 (18*q+5) = 12*q+2 ∧ ph q 1 (18*q-3) = 6*q-5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l15 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (6*q+5) = 3 ∧ ph q 1 (18*q-2) = 18*q-5 ∧ ph q 1 (24*q-3) = 6*q+2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)

lemma l16 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (18*q+3) = 12*q+5 ∧ ph q 1 (18*q+2) = 6*q-3 ∧ ph q 1 (12*q-5) = 6*q-2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l17 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (12*q-6) = 12*q-10 ∧ ph q 0 (24*q-4) = 12*q+6 ∧ ph q 0 (12*q+10) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l18 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (4) = 12*q+4 ∧ ph q 1 (12*q) = 24*q-4 ∧ ph q 1 (12*q-4) = 12*q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l19 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (20*q+4) = 6*q ∧ ph q 1 (10*q-4) = 4*q-4 ∧ ph q 1 (18*q) = 14*q+4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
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
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l20 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (4*q+2) = 4*q-2 ∧ ph q 1 (24*q-4) = 20*q-2 ∧ ph q 1 (20*q+2) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l21 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (2) = 20*q+2 ∧ ph q 1 (20*q) = 24*q-2 ∧ ph q 1 (4*q-2) = 4*q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l22 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (12*q+2) = 16*q+2 ∧ ph q 1 (4*q) = 12*q-2 ∧ ph q 1 (8*q-2) = 20*q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l23 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (20*q-2) = 10*q-2 ∧ ph q 1 (14*q) = 4*q+2 ∧ ph q 1 (14*q+2) = 10*q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l24 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (8*q) = 12*q-4 ∧ ph q 1 (4*q-4) = 16*q ∧ ph q 1 (12*q+4) = 20*q+4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l25 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (6*q) = 12*q+2 ∧ ph q 1 (6*q+2) = 18*q ∧ ph q 1 (12*q-2) = 18*q-2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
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

lemma l26 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (10*q-2) = 2 ∧ ph q 1 (14*q+4) = 14*q+2 ∧ ph q 1 (24*q-2) = 10*q-4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l27 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (5) = 24*q ∧ ph q 1 (24*q) = 24*q-5 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l28 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (12*q-7) = 24*q ∧ ph q 0 (24*q) = 12*q+7 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l29 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (12*q+3) = 24*q+1 ∧ ph q 1 (24*q+1) = 12*q-3 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l30 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (24*q-5) = 24*q+1 ∧ ph q 0 (24*q+1) = 5 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l31 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (12*q+1) = 24*q+2 ∧ ph q 1 (24*q+2) = 12*q-1 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l32 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (12*q+1) = 24*q+2 ∧ ph q 0 (24*q+2) = 12*q-1 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l33 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (3) = 24*q+3 ∧ ph q 1 (24*q+3) = 24*q-3 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l34 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (12*q-1) = 24*q+3 ∧ ph q 0 (24*q+3) = 12*q+1 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l35 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (18*q+1) = 24*q+4 ∧ ph q 1 (24*q+4) = 6*q-1 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l36 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (6*q-3) = 24*q+4 ∧ ph q 0 (24*q+4) = 18*q+3 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l37 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (6*q+3) = 24*q+5 ∧ ph q 1 (24*q+5) = 18*q-3 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l38 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (6*q-1) = 24*q+5 ∧ ph q 0 (24*q+5) = 18*q+1 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma f0 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < q-2) :
    FF (24*q) (ph q) (D q) 1 (6 + 4*j) ∧ FF (24*q) (ph q) (D q) 1 (6*q-2 - 2*j) ∧ FF (24*q) (ph q) (D q) 1 (18*q-4 - 2*j) :=
  tri3 (by omega) (l0 q hq j hj) (by omega) (by omega) (by omega)

lemma f1 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < q-3) :
    FF (24*q) (ph q) (D q) 1 (6*q+4 + 2*j) ∧ FF (24*q) (ph q) (D q) 1 (24*q-8 - 4*j) ∧ FF (24*q) (ph q) (D q) 1 (18*q+4 + 2*j) :=
  tri3 (by omega) (l1 q hq j hj) (by omega) (by omega) (by omega)

lemma f2 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < q-2) :
    FF (24*q) (ph q) (D q) 1 (24*q-6 - 4*j) ∧ FF (24*q) (ph q) (D q) 1 (10*q + 2*j) ∧ FF (24*q) (ph q) (D q) 1 (14*q+6 + 2*j) :=
  tri3 (by omega) (l2 q hq j hj) (by omega) (by omega) (by omega)

lemma f3 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < q-3) :
    FF (24*q) (ph q) (D q) 1 (10*q-6 - 2*j) ∧ FF (24*q) (ph q) (D q) 1 (8 + 4*j) ∧ FF (24*q) (ph q) (D q) 1 (14*q-2 - 2*j) :=
  tri3 (by omega) (l3 q hq j hj) (by omega) (by omega) (by omega)

lemma f4 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < 3*q-3) :
    FF (24*q) (ph q) (D q) 0 (4 + 4*j) ∧ FF (24*q) (ph q) (D q) 0 (6*q+1 - 2*j) ∧ FF (24*q) (ph q) (D q) 1 (18*q-5 - 2*j) :=
  tri3 (by omega) (l4 q hq j hj) (by omega) (by omega) (by omega)

lemma f5 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < 3*q-4) :
    FF (24*q) (ph q) (D q) 0 (24*q-6 - 4*j) ∧ FF (24*q) (ph q) (D q) 0 (6*q+7 + 2*j) ∧ FF (24*q) (ph q) (D q) 1 (18*q-1 + 2*j) :=
  tri3 (by omega) (l5 q hq j hj) (by omega) (by omega) (by omega)

lemma f6 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < 3*q-4) :
    FF (24*q) (ph q) (D q) 0 (6 + 4*j) ∧ FF (24*q) (ph q) (D q) 0 (18*q-1 - 2*j) ∧ FF (24*q) (ph q) (D q) 1 (6*q-5 - 2*j) :=
  tri3 (by omega) (l6 q hq j hj) (by omega) (by omega) (by omega)

lemma f7 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < 3*q-4) :
    FF (24*q) (ph q) (D q) 0 (24*q-8 - 4*j) ∧ FF (24*q) (ph q) (D q) 0 (18*q+7 + 2*j) ∧ FF (24*q) (ph q) (D q) 1 (6*q+1 + 2*j) :=
  tri3 (by omega) (l7 q hq j hj) (by omega) (by omega) (by omega)

lemma f8 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 0 (12*q-10) ∧ FF (24*q) (ph q) (D q) 0 (12*q+7) ∧ FF (24*q) (ph q) (D q) 1 (3) :=
  tri3 (by omega) (l8 q hq) (by omega) (by omega) (by omega)

lemma f9 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 0 (2) ∧ FF (24*q) (ph q) (D q) 0 (12*q+6) ∧ FF (24*q) (ph q) (D q) 0 (12*q-8) :=
  tri3 (by omega) (l9 q hq) (by omega) (by omega) (by omega)

lemma f10 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 0 (7) ∧ FF (24*q) (ph q) (D q) 1 (12*q-3) ∧ FF (24*q) (ph q) (D q) 0 (12*q-4) :=
  tri3 (by omega) (l10 q hq) (by omega) (by omega) (by omega)

lemma f11 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 0 (24*q-2) ∧ FF (24*q) (ph q) (D q) 0 (12*q) ∧ FF (24*q) (ph q) (D q) 0 (12*q+2) :=
  tri3 (by omega) (l11 q hq) (by omega) (by omega) (by omega)

lemma f12 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 0 (12*q-1) ∧ FF (24*q) (ph q) (D q) 1 (24*q-7) ∧ FF (24*q) (ph q) (D q) 0 (12*q+8) :=
  tri3 (by omega) (l12 q hq) (by omega) (by omega) (by omega)

lemma f13 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 0 (12*q+4) ∧ FF (24*q) (ph q) (D q) 0 (12*q+5) ∧ FF (24*q) (ph q) (D q) 1 (24*q-9) :=
  tri3 (by omega) (l13 q hq) (by omega) (by omega) (by omega)

lemma f14 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 0 (12*q-2) ∧ FF (24*q) (ph q) (D q) 0 (18*q+5) ∧ FF (24*q) (ph q) (D q) 1 (18*q-3) :=
  tri3 (by omega) (l14 q hq) (by omega) (by omega) (by omega)

lemma f15 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 0 (6*q+5) ∧ FF (24*q) (ph q) (D q) 1 (18*q-2) ∧ FF (24*q) (ph q) (D q) 1 (24*q-3) :=
  tri3 (by omega) (l15 q hq) (by omega) (by omega) (by omega)

lemma f16 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 0 (18*q+3) ∧ FF (24*q) (ph q) (D q) 1 (18*q+2) ∧ FF (24*q) (ph q) (D q) 1 (12*q-5) :=
  tri3 (by omega) (l16 q hq) (by omega) (by omega) (by omega)

lemma f17 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 0 (12*q-6) ∧ FF (24*q) (ph q) (D q) 0 (24*q-4) ∧ FF (24*q) (ph q) (D q) 0 (12*q+10) :=
  tri3 (by omega) (l17 q hq) (by omega) (by omega) (by omega)

lemma f18 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 1 (4) ∧ FF (24*q) (ph q) (D q) 1 (12*q) ∧ FF (24*q) (ph q) (D q) 1 (12*q-4) :=
  tri3 (by omega) (l18 q hq) (by omega) (by omega) (by omega)

lemma f19 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 1 (20*q+4) ∧ FF (24*q) (ph q) (D q) 1 (10*q-4) ∧ FF (24*q) (ph q) (D q) 1 (18*q) :=
  tri3 (by omega) (l19 q hq) (by omega) (by omega) (by omega)

lemma f20 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 1 (4*q+2) ∧ FF (24*q) (ph q) (D q) 1 (24*q-4) ∧ FF (24*q) (ph q) (D q) 1 (20*q+2) :=
  tri3 (by omega) (l20 q hq) (by omega) (by omega) (by omega)

lemma f21 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 1 (2) ∧ FF (24*q) (ph q) (D q) 1 (20*q) ∧ FF (24*q) (ph q) (D q) 1 (4*q-2) :=
  tri3 (by omega) (l21 q hq) (by omega) (by omega) (by omega)

lemma f22 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 1 (12*q+2) ∧ FF (24*q) (ph q) (D q) 1 (4*q) ∧ FF (24*q) (ph q) (D q) 1 (8*q-2) :=
  tri3 (by omega) (l22 q hq) (by omega) (by omega) (by omega)

lemma f23 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 1 (20*q-2) ∧ FF (24*q) (ph q) (D q) 1 (14*q) ∧ FF (24*q) (ph q) (D q) 1 (14*q+2) :=
  tri3 (by omega) (l23 q hq) (by omega) (by omega) (by omega)

lemma f24 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 1 (8*q) ∧ FF (24*q) (ph q) (D q) 1 (4*q-4) ∧ FF (24*q) (ph q) (D q) 1 (12*q+4) :=
  tri3 (by omega) (l24 q hq) (by omega) (by omega) (by omega)

lemma f25 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 1 (6*q) ∧ FF (24*q) (ph q) (D q) 1 (6*q+2) ∧ FF (24*q) (ph q) (D q) 1 (12*q-2) :=
  tri3 (by omega) (l25 q hq) (by omega) (by omega) (by omega)

lemma f26 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 1 (10*q-2) ∧ FF (24*q) (ph q) (D q) 1 (14*q+4) ∧ FF (24*q) (ph q) (D q) 1 (24*q-2) :=
  tri3 (by omega) (l26 q hq) (by omega) (by omega) (by omega)

lemma f27 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 0 (5) ∧ FF (24*q) (ph q) (D q) 1 (24*q) :=
  tri2 (by omega) (j := 0) (by omega) ⟨(l27 q hq).1, (l27 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f28 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 1 (12*q-7) ∧ FF (24*q) (ph q) (D q) 0 (24*q) :=
  tri2 (by omega) (j := 0) (by omega) ⟨(l28 q hq).1, (l28 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f29 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 0 (12*q+3) ∧ FF (24*q) (ph q) (D q) 1 (24*q+1) :=
  tri2 (by omega) (j := 1) (by omega) ⟨(l29 q hq).1, (l29 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f30 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 1 (24*q-5) ∧ FF (24*q) (ph q) (D q) 0 (24*q+1) :=
  tri2 (by omega) (j := 1) (by omega) ⟨(l30 q hq).1, (l30 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f31 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 0 (12*q+1) ∧ FF (24*q) (ph q) (D q) 1 (24*q+2) :=
  tri2 (by omega) (j := 2) (by omega) ⟨(l31 q hq).1, (l31 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f32 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 1 (12*q+1) ∧ FF (24*q) (ph q) (D q) 0 (24*q+2) :=
  tri2 (by omega) (j := 2) (by omega) ⟨(l32 q hq).1, (l32 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f33 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 0 (3) ∧ FF (24*q) (ph q) (D q) 1 (24*q+3) :=
  tri2 (by omega) (j := 3) (by omega) ⟨(l33 q hq).1, (l33 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f34 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 1 (12*q-1) ∧ FF (24*q) (ph q) (D q) 0 (24*q+3) :=
  tri2 (by omega) (j := 3) (by omega) ⟨(l34 q hq).1, (l34 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f35 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 0 (18*q+1) ∧ FF (24*q) (ph q) (D q) 1 (24*q+4) :=
  tri2 (by omega) (j := 4) (by omega) ⟨(l35 q hq).1, (l35 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f36 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 1 (6*q-3) ∧ FF (24*q) (ph q) (D q) 0 (24*q+4) :=
  tri2 (by omega) (j := 4) (by omega) ⟨(l36 q hq).1, (l36 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f37 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 0 (6*q+3) ∧ FF (24*q) (ph q) (D q) 1 (24*q+5) :=
  tri2 (by omega) (j := 5) (by omega) ⟨(l37 q hq).1, (l37 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f38 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q) (ph q) (D q) 1 (6*q-1) ∧ FF (24*q) (ph q) (D q) 0 (24*q+5) :=
  tri2 (by omega) (j := 5) (by omega) ⟨(l38 q hq).1, (l38 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

end C6.A
end

section
open Equiv
namespace C6.A
open C7

/-- Every dart of a ring vertex of parity 0 lies on a ladder or in the core. -/
lemma cov0 (q : ℕ) (hq : 7 ≤ q) (P : ℕ → Prop)
    (h4_0 : ∀ j, j < 3*q-3 → P (4 + 4*j))
    (h4_1 : ∀ j, j < 3*q-3 → P (6*q+1 - 2*j))
    (h5_0 : ∀ j, j < 3*q-4 → P (24*q-6 - 4*j))
    (h5_1 : ∀ j, j < 3*q-4 → P (6*q+7 + 2*j))
    (h6_0 : ∀ j, j < 3*q-4 → P (6 + 4*j))
    (h6_1 : ∀ j, j < 3*q-4 → P (18*q-1 - 2*j))
    (h7_0 : ∀ j, j < 3*q-4 → P (24*q-8 - 4*j))
    (h7_1 : ∀ j, j < 3*q-4 → P (18*q+7 + 2*j))
    (k8_0 : P (12*q-10)) (k8_1 : P (12*q+7)) (k9_0 : P (2)) (k9_1 : P (12*q+6)) (k9_2 : P (12*q-8)) (k10_0 : P (7)) (k10_2 : P (12*q-4)) (k11_0 : P (24*q-2)) (k11_1 : P (12*q)) (k11_2 : P (12*q+2)) (k12_0 : P (12*q-1)) (k12_2 : P (12*q+8)) (k13_0 : P (12*q+4)) (k13_1 : P (12*q+5)) (k14_0 : P (12*q-2)) (k14_1 : P (18*q+5)) (k15_0 : P (6*q+5)) (k16_0 : P (18*q+3)) (k17_0 : P (12*q-6)) (k17_1 : P (24*q-4)) (k17_2 : P (12*q+10)) (k27_0 : P (5)) (k28_1 : P (24*q)) (k29_0 : P (12*q+3)) (k30_1 : P (24*q+1)) (k31_0 : P (12*q+1)) (k32_1 : P (24*q+2)) (k33_0 : P (3)) (k34_1 : P (24*q+3)) (k35_0 : P (18*q+1)) (k36_1 : P (24*q+4)) (k37_0 : P (6*q+3)) (k38_1 : P (24*q+5))
    (x : ℕ) (hx : dom (24*q) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 9) ∨ (9 ≤ x ∧ x < 6*q+2) ∨ (6*q+2 ≤ x ∧ x < 6*q+7) ∨ (6*q+7 ≤ x ∧ x < 12*q-13) ∨ (12*q-13 ≤ x ∧ x < 12*q+14) ∨ (12*q+14 ≤ x ∧ x < 18*q) ∨ (18*q ≤ x ∧ x < 18*q+7) ∨ (18*q+7 ≤ x ∧ x < 24*q-7) ∨ (24*q-7 ≤ x ∧ x < 24*q-1) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 by omega) with e | e | e | e | e | e | e
      · exact cst k9_0 (by omega)
      · exact cst k33_0 (by omega)
      · exact cst (h4_0 (0) (by omega)) (by omega)
      · exact cst k27_0 (by omega)
      · exact cst (h6_0 (0) (by omega)) (by omega)
      · exact cst k10_0 (by omega)
      · exact cst (h4_0 (1) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h4_0 ((x-(4))/4) (by omega)) (by omega)
      · exact cst (h4_1 (((6*q+1)-x)/2) (by omega)) (by omega)
      · exact cst (h6_0 ((x-(6))/4) (by omega)) (by omega)
      · exact cst (h4_1 (((6*q+1)-x)/2) (by omega)) (by omega)
    · rcases (show x = 6*q+2 ∨ x = 6*q+3 ∨ x = 6*q+4 ∨ x = 6*q+5 ∨ x = 6*q+6 by omega) with e | e | e | e | e
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h6_0 ((x-(6))/4) (by omega)) (by omega)
        · exact cst (h4_0 ((x-(4))/4) (by omega)) (by omega)
      · exact cst k37_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h4_0 ((x-(4))/4) (by omega)) (by omega)
        · exact cst (h6_0 ((x-(6))/4) (by omega)) (by omega)
      · exact cst k15_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h6_0 ((x-(6))/4) (by omega)) (by omega)
        · exact cst (h4_0 ((x-(4))/4) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h4_0 ((x-(4))/4) (by omega)) (by omega)
      · exact cst (h5_1 ((x-(6*q+7))/2) (by omega)) (by omega)
      · exact cst (h6_0 ((x-(6))/4) (by omega)) (by omega)
      · exact cst (h5_1 ((x-(6*q+7))/2) (by omega)) (by omega)
    · rcases (show x = 12*q-13 ∨ x = 12*q-12 ∨ x = 12*q-11 ∨ x = 12*q-10 ∨ x = 12*q-9 ∨ x = 12*q-8 ∨ x = 12*q-7 ∨ x = 12*q-6 ∨ x = 12*q-5 ∨ x = 12*q-4 ∨ x = 12*q-3 ∨ x = 12*q-2 ∨ x = 12*q-1 ∨ x = 12*q ∨ x = 12*q+1 ∨ x = 12*q+2 ∨ x = 12*q+3 ∨ x = 12*q+4 ∨ x = 12*q+5 ∨ x = 12*q+6 ∨ x = 12*q+7 ∨ x = 12*q+8 ∨ x = 12*q+9 ∨ x = 12*q+10 ∨ x = 12*q+11 ∨ x = 12*q+12 ∨ x = 12*q+13 by omega) with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
      · exact cst (h5_1 (3*q-10) (by omega)) (by omega)
      · exact cst (h4_0 (3*q-4) (by omega)) (by omega)
      · exact cst (h5_1 (3*q-9) (by omega)) (by omega)
      · exact cst k8_0 (by omega)
      · exact cst (h5_1 (3*q-8) (by omega)) (by omega)
      · exact cst k9_2 (by omega)
      · exact cst (h5_1 (3*q-7) (by omega)) (by omega)
      · exact cst k17_0 (by omega)
      · exact cst (h5_1 (3*q-6) (by omega)) (by omega)
      · exact cst k10_2 (by omega)
      · exact cst (h5_1 (3*q-5) (by omega)) (by omega)
      · exact cst k14_0 (by omega)
      · exact cst k12_0 (by omega)
      · exact cst k11_1 (by omega)
      · exact cst k31_0 (by omega)
      · exact cst k11_2 (by omega)
      · exact cst k29_0 (by omega)
      · exact cst k13_0 (by omega)
      · exact cst k13_1 (by omega)
      · exact cst k9_1 (by omega)
      · exact cst k8_1 (by omega)
      · exact cst k12_2 (by omega)
      · exact cst (h6_1 (3*q-5) (by omega)) (by omega)
      · exact cst k17_2 (by omega)
      · exact cst (h6_1 (3*q-6) (by omega)) (by omega)
      · exact cst (h7_0 (3*q-5) (by omega)) (by omega)
      · exact cst (h6_1 (3*q-7) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h7_0 (((24*q-8)-x)/4) (by omega)) (by omega)
      · exact cst (h6_1 (((18*q-1)-x)/2) (by omega)) (by omega)
      · exact cst (h5_0 (((24*q-6)-x)/4) (by omega)) (by omega)
      · exact cst (h6_1 (((18*q-1)-x)/2) (by omega)) (by omega)
    · rcases (show x = 18*q ∨ x = 18*q+1 ∨ x = 18*q+2 ∨ x = 18*q+3 ∨ x = 18*q+4 ∨ x = 18*q+5 ∨ x = 18*q+6 by omega) with e | e | e | e | e | e | e
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h7_0 (((24*q-8)-x)/4) (by omega)) (by omega)
        · exact cst (h5_0 (((24*q-6)-x)/4) (by omega)) (by omega)
      · exact cst k35_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h5_0 (((24*q-6)-x)/4) (by omega)) (by omega)
        · exact cst (h7_0 (((24*q-8)-x)/4) (by omega)) (by omega)
      · exact cst k16_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h7_0 (((24*q-8)-x)/4) (by omega)) (by omega)
        · exact cst (h5_0 (((24*q-6)-x)/4) (by omega)) (by omega)
      · exact cst k14_1 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h5_0 (((24*q-6)-x)/4) (by omega)) (by omega)
        · exact cst (h7_0 (((24*q-8)-x)/4) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h7_0 (((24*q-8)-x)/4) (by omega)) (by omega)
      · exact cst (h7_1 ((x-(18*q+7))/2) (by omega)) (by omega)
      · exact cst (h5_0 (((24*q-6)-x)/4) (by omega)) (by omega)
      · exact cst (h7_1 ((x-(18*q+7))/2) (by omega)) (by omega)
    · rcases (show x = 24*q-7 ∨ x = 24*q-6 ∨ x = 24*q-5 ∨ x = 24*q-4 ∨ x = 24*q-3 ∨ x = 24*q-2 by omega) with e | e | e | e | e | e
      · exact cst (h7_1 (3*q-7) (by omega)) (by omega)
      · exact cst (h5_0 (0) (by omega)) (by omega)
      · exact cst (h7_1 (3*q-6) (by omega)) (by omega)
      · exact cst k17_1 (by omega)
      · exact cst (h7_1 (3*q-5) (by omega)) (by omega)
      · exact cst k11_0 (by omega)
  · rcases (show x = 24*q ∨ x = 24*q+1 ∨ x = 24*q+2 ∨ x = 24*q+3 ∨ x = 24*q+4 ∨ x = 24*q+5 by omega) with e | e | e | e | e | e
    · exact cst k28_1 (by omega)
    · exact cst k30_1 (by omega)
    · exact cst k32_1 (by omega)
    · exact cst k34_1 (by omega)
    · exact cst k36_1 (by omega)
    · exact cst k38_1 (by omega)

lemma facts0 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (hx : dom (24*q) x) : FF (24*q) (ph q) (D q) 0 x :=
  cov0 q hq (fun x => FF (24*q) (ph q) (D q) 0 x)
    (fun j hj => (f4 q (by omega) (j) hj).1)
    (fun j hj => (f4 q (by omega) (j) hj).2.1)
    (fun j hj => (f5 q (by omega) (j) hj).1)
    (fun j hj => (f5 q (by omega) (j) hj).2.1)
    (fun j hj => (f6 q (by omega) (j) hj).1)
    (fun j hj => (f6 q (by omega) (j) hj).2.1)
    (fun j hj => (f7 q (by omega) (j) hj).1)
    (fun j hj => (f7 q (by omega) (j) hj).2.1)
    (f8 q (by omega)).1
    (f8 q (by omega)).2.1
    (f9 q (by omega)).1
    (f9 q (by omega)).2.1
    (f9 q (by omega)).2.2
    (f10 q (by omega)).1
    (f10 q (by omega)).2.2
    (f11 q (by omega)).1
    (f11 q (by omega)).2.1
    (f11 q (by omega)).2.2
    (f12 q (by omega)).1
    (f12 q (by omega)).2.2
    (f13 q (by omega)).1
    (f13 q (by omega)).2.1
    (f14 q (by omega)).1
    (f14 q (by omega)).2.1
    (f15 q (by omega)).1
    (f16 q (by omega)).1
    (f17 q (by omega)).1
    (f17 q (by omega)).2.1
    (f17 q (by omega)).2.2
    (f27 q (by omega)).1
    (f28 q (by omega)).2
    (f29 q (by omega)).1
    (f30 q (by omega)).2
    (f31 q (by omega)).1
    (f32 q (by omega)).2
    (f33 q (by omega)).1
    (f34 q (by omega)).2
    (f35 q (by omega)).1
    (f36 q (by omega)).2
    (f37 q (by omega)).1
    (f38 q (by omega)).2
    x hx

end C6.A
end

section
open Equiv
namespace C6.A
open C7

set_option maxHeartbeats 4000000 in
theorem conn0 (q : ℕ) (hq : 7 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q) x → R x (ph q 0 x)) :
    ∀ y, dom (24*q) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e4_0 : ∀ j, j < 3*q-3 → R (4 + 4*j) (6*q+5 + 2*j) := by
    intro j hj
    exact cst (st (4 + 4*j) (by unfold dom; omega)) rfl (l4 q (by omega) (j) hj).1
  have e4_1 : ∀ j, j < 3*q-3 → R (6*q+1 - 2*j) (24*q-4 - 4*j) := by
    intro j hj
    exact cst (st (6*q+1 - 2*j) (by unfold dom; omega)) rfl (l4 q (by omega) (j) hj).2.1
  have e5_0 : ∀ j, j < 3*q-4 → R (24*q-6 - 4*j) (6*q+1 - 2*j) := by
    intro j hj
    exact cst (st (24*q-6 - 4*j) (by unfold dom; omega)) rfl (l5 q (by omega) (j) hj).1
  have e5_1 : ∀ j, j < 3*q-4 → R (6*q+7 + 2*j) (6 + 4*j) := by
    intro j hj
    exact cst (st (6*q+7 + 2*j) (by unfold dom; omega)) rfl (l5 q (by omega) (j) hj).2.1
  have e6_0 : ∀ j, j < 3*q-4 → R (6 + 4*j) (18*q+5 + 2*j) := by
    intro j hj
    exact cst (st (6 + 4*j) (by unfold dom; omega)) rfl (l6 q (by omega) (j) hj).1
  have e6_1 : ∀ j, j < 3*q-4 → R (18*q-1 - 2*j) (24*q-6 - 4*j) := by
    intro j hj
    exact cst (st (18*q-1 - 2*j) (by unfold dom; omega)) rfl (l6 q (by omega) (j) hj).2.1
  have e7_0 : ∀ j, j < 3*q-4 → R (24*q-8 - 4*j) (18*q-1 - 2*j) := by
    intro j hj
    exact cst (st (24*q-8 - 4*j) (by unfold dom; omega)) rfl (l7 q (by omega) (j) hj).1
  have e7_1 : ∀ j, j < 3*q-4 → R (18*q+7 + 2*j) (8 + 4*j) := by
    intro j hj
    exact cst (st (18*q+7 + 2*j) (by unfold dom; omega)) rfl (l7 q (by omega) (j) hj).2.1
  have g4_0 : ∀ j, j + 2 < 3*q-3 → R (4 + 4*(j+2)) (4 + 4*(j+1)) := by
    intro j hj
    have w0 : R (4 + 4*(j+2)) (6*q+5 + 2*(j+2)) := cst (e4_0 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+5 + 2*(j+2)) (6 + 4*(j+1)) := cst (e5_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6 + 4*(j+1)) (18*q+5 + 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+5 + 2*(j+1)) (8 + 4*(j+0)) := cst (e7_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G4_0_0 : ∀ j, j + 2 ≤ 3*q-3+0 → R (4 + 4*(1)) (4 + 4*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g4_1 : ∀ j, j + 1 < 3*q-3 → R (6*q+1 - 2*(j+1)) (6*q+1 - 2*(j+0)) := by
    intro j hj
    have w0 : R (6*q+1 - 2*(j+1)) (24*q-4 - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-4 - 4*(j+1)) (18*q-1 - 2*(j+0)) := cst (e7_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (18*q-1 - 2*(j+0)) (24*q-6 - 4*(j+0)) := cst (e6_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-6 - 4*(j+0)) (6*q+1 - 2*(j+0)) := cst (e5_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G4_1_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (6*q+1 - 2*(0)) (6*q+1 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g5_0 : ∀ j, j + 1 < 3*q-4 → R (24*q-6 - 4*(j+1)) (24*q-6 - 4*(j+0)) := by
    intro j hj
    have w0 : R (24*q-6 - 4*(j+1)) (6*q+1 - 2*(j+1)) := cst (e5_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+1 - 2*(j+1)) (24*q-4 - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-4 - 4*(j+1)) (18*q-1 - 2*(j+0)) := cst (e7_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (18*q-1 - 2*(j+0)) (24*q-6 - 4*(j+0)) := cst (e6_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G5_0_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (24*q-6 - 4*(0)) (24*q-6 - 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g5_1 : ∀ j, j + 1 < 3*q-4 → R (6*q+7 + 2*(j+1)) (6*q+7 + 2*(j+0)) := by
    intro j hj
    have w0 : R (6*q+7 + 2*(j+1)) (6 + 4*(j+1)) := cst (e5_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6 + 4*(j+1)) (18*q+5 + 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+5 + 2*(j+1)) (8 + 4*(j+0)) := cst (e7_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (8 + 4*(j+0)) (6*q+5 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G5_1_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (6*q+7 + 2*(0)) (6*q+7 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g6_0 : ∀ j, j + 1 < 3*q-4 → R (6 + 4*(j+1)) (6 + 4*(j+0)) := by
    intro j hj
    have w0 : R (6 + 4*(j+1)) (18*q+5 + 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+5 + 2*(j+1)) (8 + 4*(j+0)) := cst (e7_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (8 + 4*(j+0)) (6*q+5 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+5 + 2*(j+1)) (6 + 4*(j+0)) := cst (e5_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G6_0_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (6 + 4*(0)) (6 + 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g6_1 : ∀ j, j + 1 < 3*q-4 → R (18*q-1 - 2*(j+1)) (18*q-1 - 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q-1 - 2*(j+1)) (24*q-6 - 4*(j+1)) := cst (e6_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-6 - 4*(j+1)) (6*q+1 - 2*(j+1)) := cst (e5_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+1 - 2*(j+1)) (24*q-4 - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-4 - 4*(j+1)) (18*q-1 - 2*(j+0)) := cst (e7_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G6_1_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (18*q-1 - 2*(0)) (18*q-1 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g7_0 : ∀ j, j + 1 < 3*q-4 → R (24*q-8 - 4*(j+1)) (24*q-8 - 4*(j+0)) := by
    intro j hj
    have w0 : R (24*q-8 - 4*(j+1)) (18*q-1 - 2*(j+1)) := cst (e7_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q-1 - 2*(j+1)) (24*q-6 - 4*(j+1)) := cst (e6_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-6 - 4*(j+1)) (6*q+1 - 2*(j+1)) := cst (e5_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+1 - 2*(j+1)) (24*q-4 - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G7_0_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (24*q-8 - 4*(0)) (24*q-8 - 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g7_1 : ∀ j, j + 1 < 3*q-4 → R (18*q+7 + 2*(j+1)) (18*q+7 + 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q+7 + 2*(j+1)) (8 + 4*(j+1)) := cst (e7_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (8 + 4*(j+1)) (6*q+5 + 2*(j+2)) := cst (e4_0 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+5 + 2*(j+2)) (6 + 4*(j+1)) := cst (e5_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6 + 4*(j+1)) (18*q+5 + 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G7_1_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (18*q+7 + 2*(0)) (18*q+7 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (12*q+8) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l9 q (by omega)).1 : R (2) (12*q+8))
  have n2 : R 2 (12*q) := tr n0 (hR.symm (cst (st (12*q) (by unfold dom; omega)) rfl (l11 q (by omega)).2.1 : R (12*q) (2)))
  have n3 : R 2 (7) := tr n1 (cst (st (12*q+8) (by unfold dom; omega)) rfl (l12 q (by omega)).2.2 : R (12*q+8) (7))
  have n4 : R 2 (12*q+2) := tr n2 (hR.symm (cst (st (12*q+2) (by unfold dom; omega)) rfl (l11 q (by omega)).2.2 : R (12*q+2) (12*q)))
  have n5 : R 2 (12*q+4) := tr n3 (cst (st (7) (by unfold dom; omega)) rfl (l10 q (by omega)).1 : R (7) (12*q+4))
  have n6 : R 2 (18*q+5) := tr n4 (hR.symm (cst (st (18*q+5) (by unfold dom; omega)) rfl (l14 q (by omega)).2.1 : R (18*q+5) (12*q+2)))
  have n7 : R 2 (9) := tr n5 (cst (st (12*q+4) (by unfold dom; omega)) rfl (l13 q (by omega)).1 : R (12*q+4) (9))
  have n8 : R 2 (6) := tr n6 (hR.symm (cst (e6_0 (0) (by omega)) (by omega) (by omega) : R (6) (18*q+5)))
  have n9 : R 2 (6*q+1) := tr n7 (hR.symm (cst (G4_1_0 (3*q-4) (by omega)) (by omega) (by omega) : R (6*q+1) (9)))
  have n10 : R 2 (12*q+12) := tr n7 (cst (e4_1 (3*q-4) (by omega)) (by omega) (by omega) : R (9) (12*q+12))
  have n11 : R 2 (12*q-14) := tr n8 (cst (G6_0_0 (3*q-5) (by omega)) (by omega) (by omega) : R (6) (12*q-14))
  have n12 : R 2 (6*q+7) := tr n8 (hR.symm (cst (e5_1 (0) (by omega)) (by omega) (by omega) : R (6*q+7) (6)))
  have n13 : R 2 (24*q-4) := tr n9 (cst (e4_1 (0) (by omega)) (by omega) (by omega) : R (6*q+1) (24*q-4))
  have n14 : R 2 (24*q-6) := tr n9 (hR.symm (cst (e5_0 (0) (by omega)) (by omega) (by omega) : R (24*q-6) (6*q+1)))
  have n15 : R 2 (24*q-8) := tr n10 (hR.symm (cst (G7_0_0 (3*q-5) (by omega)) (by omega) (by omega) : R (24*q-8) (12*q+12)))
  have n16 : R 2 (12*q-3) := tr n11 (hR.symm (cst (e5_1 (3*q-5) (by omega)) (by omega) (by omega) : R (12*q-3) (12*q-14)))
  have n17 : R 2 (8) := tr n12 (hR.symm (cst (e4_0 (1) (by omega)) (by omega) (by omega) : R (8) (6*q+7)))
  have n18 : R 2 (12*q+6) := tr n13 (cst (st (24*q-4) (by unfold dom; omega)) rfl (l17 q (by omega)).2.1 : R (24*q-4) (12*q+6))
  have n19 : R 2 (18*q-1) := tr n14 (hR.symm (cst (e6_1 (0) (by omega)) (by omega) (by omega) : R (18*q-1) (24*q-6)))
  have n20 : R 2 (12*q-12) := tr n16 (hR.symm (cst (e4_0 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q-12) (12*q-3)))
  have n21 : R 2 (18*q+7) := tr n17 (hR.symm (cst (e7_1 (0) (by omega)) (by omega) (by omega) : R (18*q+7) (8)))
  have n22 : R 2 (24*q-2) := tr n18 (cst (st (12*q+6) (by unfold dom; omega)) rfl (l9 q (by omega)).2.1 : R (12*q+6) (24*q-2))
  have n23 : R 2 (24*q-3) := tr n20 (hR.symm (cst (e7_1 (3*q-5) (by omega)) (by omega) (by omega) : R (24*q-3) (12*q-12)))
  have n24 : R 2 (12*q-2) := tr n22 (cst (st (24*q-2) (by unfold dom; omega)) rfl (l11 q (by omega)).1 : R (24*q-2) (12*q-2))
  have n25 : R 2 (12*q-10) := tr n23 (hR.symm (cst (st (12*q-10) (by unfold dom; omega)) rfl (l8 q (by omega)).1 : R (12*q-10) (24*q-3)))
  have n26 : R 2 (6*q+3) := tr n24 (cst (st (12*q-2) (by unfold dom; omega)) rfl (l14 q (by omega)).1 : R (12*q-2) (6*q+3))
  have n27 : R 2 (12*q-6) := tr n25 (hR.symm (cst (st (12*q-6) (by unfold dom; omega)) rfl (l17 q (by omega)).1 : R (12*q-6) (12*q-10)))
  have n28 : R 2 (24*q+5) := tr n26 (cst (st (6*q+3) (by unfold dom; omega)) rfl (l37 q (by omega)).1 : R (6*q+3) (24*q+5))
  have n29 : R 2 (12*q-8) := tr n27 (hR.symm (cst (st (12*q-8) (by unfold dom; omega)) rfl (l9 q (by omega)).2.2 : R (12*q-8) (12*q-6)))
  have n30 : R 2 (18*q+1) := tr n28 (cst (st (24*q+5) (by unfold dom; omega)) rfl (l38 q (by omega)).2 : R (24*q+5) (18*q+1))
  have n31 : R 2 (12*q-1) := tr n29 (hR.symm (cst (st (12*q-1) (by unfold dom; omega)) rfl (l12 q (by omega)).1 : R (12*q-1) (12*q-8)))
  have n32 : R 2 (24*q+4) := tr n30 (cst (st (18*q+1) (by unfold dom; omega)) rfl (l35 q (by omega)).1 : R (18*q+1) (24*q+4))
  have n33 : R 2 (24*q+2) := tr n31 (hR.symm (cst (st (24*q+2) (by unfold dom; omega)) rfl (l32 q (by omega)).2 : R (24*q+2) (12*q-1)))
  have n34 : R 2 (18*q+3) := tr n32 (cst (st (24*q+4) (by unfold dom; omega)) rfl (l36 q (by omega)).2 : R (24*q+4) (18*q+3))
  have n35 : R 2 (12*q+1) := tr n33 (hR.symm (cst (st (12*q+1) (by unfold dom; omega)) rfl (l31 q (by omega)).1 : R (12*q+1) (24*q+2)))
  have n36 : R 2 (12*q+5) := tr n34 (cst (st (18*q+3) (by unfold dom; omega)) rfl (l16 q (by omega)).1 : R (18*q+3) (12*q+5))
  have n37 : R 2 (24*q+3) := tr n35 (hR.symm (cst (st (24*q+3) (by unfold dom; omega)) rfl (l34 q (by omega)).2 : R (24*q+3) (12*q+1)))
  have n38 : R 2 (12*q-4) := tr n36 (cst (st (12*q+5) (by unfold dom; omega)) rfl (l13 q (by omega)).2.1 : R (12*q+5) (12*q-4))
  have n39 : R 2 (3) := tr n37 (hR.symm (cst (st (3) (by unfold dom; omega)) rfl (l33 q (by omega)).1 : R (3) (24*q+3)))
  have n40 : R 2 (12*q+3) := tr n38 (cst (st (12*q-4) (by unfold dom; omega)) rfl (l10 q (by omega)).2.2 : R (12*q-4) (12*q+3))
  have n41 : R 2 (6*q+5) := tr n39 (hR.symm (cst (st (6*q+5) (by unfold dom; omega)) rfl (l15 q (by omega)).1 : R (6*q+5) (3)))
  have n42 : R 2 (24*q+1) := tr n40 (cst (st (12*q+3) (by unfold dom; omega)) rfl (l29 q (by omega)).1 : R (12*q+3) (24*q+1))
  have n43 : R 2 (4) := tr n41 (hR.symm (cst (e4_0 (0) (by omega)) (by omega) (by omega) : R (4) (6*q+5)))
  have n44 : R 2 (5) := tr n42 (cst (st (24*q+1) (by unfold dom; omega)) rfl (l30 q (by omega)).2 : R (24*q+1) (5))
  have n45 : R 2 (12*q+10) := tr n43 (hR.symm (cst (st (12*q+10) (by unfold dom; omega)) rfl (l17 q (by omega)).2.2 : R (12*q+10) (4)))
  have n46 : R 2 (24*q) := tr n44 (cst (st (5) (by unfold dom; omega)) rfl (l27 q (by omega)).1 : R (5) (24*q))
  have n47 : R 2 (12*q+7) := tr n45 (hR.symm (cst (st (12*q+7) (by unfold dom; omega)) rfl (l8 q (by omega)).2.1 : R (12*q+7) (12*q+10)))
  have A4_0 : ∀ j, j < 3*q-3 → R 2 (4 + 4*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-4) ∨ j = 0 by omega) with e | e
    · exact tr n17 (cst (G4_0_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n43 rfl (by omega)
  have A4_1 : ∀ j, j < 3*q-3 → R 2 (6*q+1 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) by omega) with e
    · exact tr n9 (cst (G4_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A5_0 : ∀ j, j < 3*q-4 → R 2 (24*q-6 - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n14 (cst (G5_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A5_1 : ∀ j, j < 3*q-4 → R 2 (6*q+7 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n12 (cst (G5_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A6_0 : ∀ j, j < 3*q-4 → R 2 (6 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n8 (cst (G6_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A6_1 : ∀ j, j < 3*q-4 → R 2 (18*q-1 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n19 (cst (G6_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A7_0 : ∀ j, j < 3*q-4 → R 2 (24*q-8 - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n15 (cst (G7_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A7_1 : ∀ j, j < 3*q-4 → R 2 (18*q+7 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n21 (cst (G7_1_0 (j-0) (by omega)) (by omega) (by omega))
  exact cov0 q hq (fun y => R 2 y) A4_0 A4_1 A5_0 A5_1 A6_0 A6_1 A7_0 A7_1
    n25 n47 n0 n18 n29 n3 n38 n22 n2 n4 n31 n1 n5 n36 n24 n6 n41 n34 n27 n13 n45 n44 n46 n40 n42 n35 n33 n39 n37 n30 n32 n26 n28

end C6.A
end

section
open Equiv
namespace C6.A
open C7

/-- Every dart of a ring vertex of parity 1 lies on a ladder or in the core. -/
lemma cov1 (q : ℕ) (hq : 7 ≤ q) (P : ℕ → Prop)
    (h0_0 : ∀ j, j < q-2 → P (6 + 4*j))
    (h0_1 : ∀ j, j < q-2 → P (6*q-2 - 2*j))
    (h0_2 : ∀ j, j < q-2 → P (18*q-4 - 2*j))
    (h1_0 : ∀ j, j < q-3 → P (6*q+4 + 2*j))
    (h1_1 : ∀ j, j < q-3 → P (24*q-8 - 4*j))
    (h1_2 : ∀ j, j < q-3 → P (18*q+4 + 2*j))
    (h2_0 : ∀ j, j < q-2 → P (24*q-6 - 4*j))
    (h2_1 : ∀ j, j < q-2 → P (10*q + 2*j))
    (h2_2 : ∀ j, j < q-2 → P (14*q+6 + 2*j))
    (h3_0 : ∀ j, j < q-3 → P (10*q-6 - 2*j))
    (h3_1 : ∀ j, j < q-3 → P (8 + 4*j))
    (h3_2 : ∀ j, j < q-3 → P (14*q-2 - 2*j))
    (h4_2 : ∀ j, j < 3*q-3 → P (18*q-5 - 2*j))
    (h5_2 : ∀ j, j < 3*q-4 → P (18*q-1 + 2*j))
    (h6_2 : ∀ j, j < 3*q-4 → P (6*q-5 - 2*j))
    (h7_2 : ∀ j, j < 3*q-4 → P (6*q+1 + 2*j))
    (k8_2 : P (3)) (k10_1 : P (12*q-3)) (k12_1 : P (24*q-7)) (k13_2 : P (24*q-9)) (k14_2 : P (18*q-3)) (k15_1 : P (18*q-2)) (k15_2 : P (24*q-3)) (k16_1 : P (18*q+2)) (k16_2 : P (12*q-5)) (k18_0 : P (4)) (k18_1 : P (12*q)) (k18_2 : P (12*q-4)) (k19_0 : P (20*q+4)) (k19_1 : P (10*q-4)) (k19_2 : P (18*q)) (k20_0 : P (4*q+2)) (k20_1 : P (24*q-4)) (k20_2 : P (20*q+2)) (k21_0 : P (2)) (k21_1 : P (20*q)) (k21_2 : P (4*q-2)) (k22_0 : P (12*q+2)) (k22_1 : P (4*q)) (k22_2 : P (8*q-2)) (k23_0 : P (20*q-2)) (k23_1 : P (14*q)) (k23_2 : P (14*q+2)) (k24_0 : P (8*q)) (k24_1 : P (4*q-4)) (k24_2 : P (12*q+4)) (k25_0 : P (6*q)) (k25_1 : P (6*q+2)) (k25_2 : P (12*q-2)) (k26_0 : P (10*q-2)) (k26_1 : P (14*q+4)) (k26_2 : P (24*q-2)) (k27_1 : P (24*q)) (k28_0 : P (12*q-7)) (k29_1 : P (24*q+1)) (k30_0 : P (24*q-5)) (k31_1 : P (24*q+2)) (k32_0 : P (12*q+1)) (k33_1 : P (24*q+3)) (k34_0 : P (12*q-1)) (k35_1 : P (24*q+4)) (k36_0 : P (6*q-3)) (k37_1 : P (24*q+5)) (k38_0 : P (6*q-1))
    (x : ℕ) (hx : dom (24*q) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 8) ∨ (8 ≤ x ∧ x < 4*q-7) ∨ (4*q-7 ≤ x ∧ x < 4*q+4) ∨ (4*q+4 ≤ x ∧ x < 6*q-4) ∨ (6*q-4 ≤ x ∧ x < 6*q+4) ∨ (6*q+4 ≤ x ∧ x < 8*q-3) ∨ (8*q-3 ≤ x ∧ x < 8*q+2) ∨ (8*q+2 ≤ x ∧ x < 10*q-5) ∨ (10*q-5 ≤ x ∧ x < 10*q) ∨ (10*q ≤ x ∧ x < 12*q-8) ∨ (12*q-8 ≤ x ∧ x < 12*q+6) ∨ (12*q+6 ≤ x ∧ x < 14*q-1) ∨ (14*q-1 ≤ x ∧ x < 14*q+6) ∨ (14*q+6 ≤ x ∧ x < 16*q+1) ∨ (16*q+1 ≤ x ∧ x < 16*q+2) ∨ (16*q+2 ≤ x ∧ x < 18*q-4) ∨ (18*q-4 ≤ x ∧ x < 18*q+4) ∨ (18*q+4 ≤ x ∧ x < 20*q-3) ∨ (20*q-3 ≤ x ∧ x < 20*q+8) ∨ (20*q+8 ≤ x ∧ x < 24*q-10) ∨ (24*q-10 ≤ x ∧ x < 24*q-1) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 by omega) with e | e | e | e | e | e
      · exact cst k21_0 (by omega)
      · exact cst k8_2 (by omega)
      · exact cst k18_0 (by omega)
      · exact cst (h6_2 (3*q-5) (by omega)) (by omega)
      · exact cst (h0_0 (0) (by omega)) (by omega)
      · exact cst (h6_2 (3*q-6) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h3_1 ((x-(8))/4) (by omega)) (by omega)
      · exact cst (h6_2 (((6*q-5)-x)/2) (by omega)) (by omega)
      · exact cst (h0_0 ((x-(6))/4) (by omega)) (by omega)
      · exact cst (h6_2 (((6*q-5)-x)/2) (by omega)) (by omega)
    · rcases (show x = 4*q-7 ∨ x = 4*q-6 ∨ x = 4*q-5 ∨ x = 4*q-4 ∨ x = 4*q-3 ∨ x = 4*q-2 ∨ x = 4*q-1 ∨ x = 4*q ∨ x = 4*q+1 ∨ x = 4*q+2 ∨ x = 4*q+3 by omega) with e | e | e | e | e | e | e | e | e | e | e
      · exact cst (h6_2 (q+1) (by omega)) (by omega)
      · exact cst (h0_0 (q-3) (by omega)) (by omega)
      · exact cst (h6_2 (q) (by omega)) (by omega)
      · exact cst k24_1 (by omega)
      · exact cst (h6_2 (q-1) (by omega)) (by omega)
      · exact cst k21_2 (by omega)
      · exact cst (h6_2 (q-2) (by omega)) (by omega)
      · exact cst k22_1 (by omega)
      · exact cst (h6_2 (q-3) (by omega)) (by omega)
      · exact cst k20_0 (by omega)
      · exact cst (h6_2 (q-4) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h0_1 (((6*q-2)-x)/2) (by omega)) (by omega)
      · exact cst (h6_2 (((6*q-5)-x)/2) (by omega)) (by omega)
      · exact cst (h0_1 (((6*q-2)-x)/2) (by omega)) (by omega)
      · exact cst (h6_2 (((6*q-5)-x)/2) (by omega)) (by omega)
    · rcases (show x = 6*q-4 ∨ x = 6*q-3 ∨ x = 6*q-2 ∨ x = 6*q-1 ∨ x = 6*q ∨ x = 6*q+1 ∨ x = 6*q+2 ∨ x = 6*q+3 by omega) with e | e | e | e | e | e | e | e
      · exact cst (h0_1 (1) (by omega)) (by omega)
      · exact cst k36_0 (by omega)
      · exact cst (h0_1 (0) (by omega)) (by omega)
      · exact cst k38_0 (by omega)
      · exact cst k25_0 (by omega)
      · exact cst (h7_2 (0) (by omega)) (by omega)
      · exact cst k25_1 (by omega)
      · exact cst (h7_2 (1) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_0 ((x-(6*q+4))/2) (by omega)) (by omega)
      · exact cst (h7_2 ((x-(6*q+1))/2) (by omega)) (by omega)
      · exact cst (h1_0 ((x-(6*q+4))/2) (by omega)) (by omega)
      · exact cst (h7_2 ((x-(6*q+1))/2) (by omega)) (by omega)
    · rcases (show x = 8*q-3 ∨ x = 8*q-2 ∨ x = 8*q-1 ∨ x = 8*q ∨ x = 8*q+1 by omega) with e | e | e | e | e
      · exact cst (h7_2 (q-2) (by omega)) (by omega)
      · exact cst k22_2 (by omega)
      · exact cst (h7_2 (q-1) (by omega)) (by omega)
      · exact cst k24_0 (by omega)
      · exact cst (h7_2 (q) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h3_0 (((10*q-6)-x)/2) (by omega)) (by omega)
      · exact cst (h7_2 ((x-(6*q+1))/2) (by omega)) (by omega)
      · exact cst (h3_0 (((10*q-6)-x)/2) (by omega)) (by omega)
      · exact cst (h7_2 ((x-(6*q+1))/2) (by omega)) (by omega)
    · rcases (show x = 10*q-5 ∨ x = 10*q-4 ∨ x = 10*q-3 ∨ x = 10*q-2 ∨ x = 10*q-1 by omega) with e | e | e | e | e
      · exact cst (h7_2 (2*q-3) (by omega)) (by omega)
      · exact cst k19_1 (by omega)
      · exact cst (h7_2 (2*q-2) (by omega)) (by omega)
      · exact cst k26_0 (by omega)
      · exact cst (h7_2 (2*q-1) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h2_1 ((x-(10*q))/2) (by omega)) (by omega)
      · exact cst (h7_2 ((x-(6*q+1))/2) (by omega)) (by omega)
      · exact cst (h2_1 ((x-(10*q))/2) (by omega)) (by omega)
      · exact cst (h7_2 ((x-(6*q+1))/2) (by omega)) (by omega)
    · rcases (show x = 12*q-8 ∨ x = 12*q-7 ∨ x = 12*q-6 ∨ x = 12*q-5 ∨ x = 12*q-4 ∨ x = 12*q-3 ∨ x = 12*q-2 ∨ x = 12*q-1 ∨ x = 12*q ∨ x = 12*q+1 ∨ x = 12*q+2 ∨ x = 12*q+3 ∨ x = 12*q+4 ∨ x = 12*q+5 by omega) with e | e | e | e | e | e | e | e | e | e | e | e | e | e
      · exact cst (h2_1 (q-4) (by omega)) (by omega)
      · exact cst k28_0 (by omega)
      · exact cst (h2_1 (q-3) (by omega)) (by omega)
      · exact cst k16_2 (by omega)
      · exact cst k18_2 (by omega)
      · exact cst k10_1 (by omega)
      · exact cst k25_2 (by omega)
      · exact cst k34_0 (by omega)
      · exact cst k18_1 (by omega)
      · exact cst k32_0 (by omega)
      · exact cst k22_0 (by omega)
      · exact cst (h4_2 (3*q-4) (by omega)) (by omega)
      · exact cst k24_2 (by omega)
      · exact cst (h4_2 (3*q-5) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h3_2 (((14*q-2)-x)/2) (by omega)) (by omega)
      · exact cst (h4_2 (((18*q-5)-x)/2) (by omega)) (by omega)
      · exact cst (h3_2 (((14*q-2)-x)/2) (by omega)) (by omega)
      · exact cst (h4_2 (((18*q-5)-x)/2) (by omega)) (by omega)
    · rcases (show x = 14*q-1 ∨ x = 14*q ∨ x = 14*q+1 ∨ x = 14*q+2 ∨ x = 14*q+3 ∨ x = 14*q+4 ∨ x = 14*q+5 by omega) with e | e | e | e | e | e | e
      · exact cst (h4_2 (2*q-2) (by omega)) (by omega)
      · exact cst k23_1 (by omega)
      · exact cst (h4_2 (2*q-3) (by omega)) (by omega)
      · exact cst k23_2 (by omega)
      · exact cst (h4_2 (2*q-4) (by omega)) (by omega)
      · exact cst k26_1 (by omega)
      · exact cst (h4_2 (2*q-5) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h2_2 ((x-(14*q+6))/2) (by omega)) (by omega)
      · exact cst (h4_2 (((18*q-5)-x)/2) (by omega)) (by omega)
      · exact cst (h2_2 ((x-(14*q+6))/2) (by omega)) (by omega)
      · exact cst (h4_2 (((18*q-5)-x)/2) (by omega)) (by omega)
    · rcases (show x = 16*q+1 by omega) with e
      · exact cst (h4_2 (q-3) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h0_2 (((18*q-4)-x)/2) (by omega)) (by omega)
      · exact cst (h4_2 (((18*q-5)-x)/2) (by omega)) (by omega)
      · exact cst (h0_2 (((18*q-4)-x)/2) (by omega)) (by omega)
      · exact cst (h4_2 (((18*q-5)-x)/2) (by omega)) (by omega)
    · rcases (show x = 18*q-4 ∨ x = 18*q-3 ∨ x = 18*q-2 ∨ x = 18*q-1 ∨ x = 18*q ∨ x = 18*q+1 ∨ x = 18*q+2 ∨ x = 18*q+3 by omega) with e | e | e | e | e | e | e | e
      · exact cst (h0_2 (0) (by omega)) (by omega)
      · exact cst k14_2 (by omega)
      · exact cst k15_1 (by omega)
      · exact cst (h5_2 (0) (by omega)) (by omega)
      · exact cst k19_2 (by omega)
      · exact cst (h5_2 (1) (by omega)) (by omega)
      · exact cst k16_1 (by omega)
      · exact cst (h5_2 (2) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_2 ((x-(18*q+4))/2) (by omega)) (by omega)
      · exact cst (h5_2 ((x-(18*q-1))/2) (by omega)) (by omega)
      · exact cst (h1_2 ((x-(18*q+4))/2) (by omega)) (by omega)
      · exact cst (h5_2 ((x-(18*q-1))/2) (by omega)) (by omega)
    · rcases (show x = 20*q-3 ∨ x = 20*q-2 ∨ x = 20*q-1 ∨ x = 20*q ∨ x = 20*q+1 ∨ x = 20*q+2 ∨ x = 20*q+3 ∨ x = 20*q+4 ∨ x = 20*q+5 ∨ x = 20*q+6 ∨ x = 20*q+7 by omega) with e | e | e | e | e | e | e | e | e | e | e
      · exact cst (h5_2 (q-1) (by omega)) (by omega)
      · exact cst k23_0 (by omega)
      · exact cst (h5_2 (q) (by omega)) (by omega)
      · exact cst k21_1 (by omega)
      · exact cst (h5_2 (q+1) (by omega)) (by omega)
      · exact cst k20_2 (by omega)
      · exact cst (h5_2 (q+2) (by omega)) (by omega)
      · exact cst k19_0 (by omega)
      · exact cst (h5_2 (q+3) (by omega)) (by omega)
      · exact cst (h2_0 (q-3) (by omega)) (by omega)
      · exact cst (h5_2 (q+4) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_1 (((24*q-8)-x)/4) (by omega)) (by omega)
      · exact cst (h5_2 ((x-(18*q-1))/2) (by omega)) (by omega)
      · exact cst (h2_0 (((24*q-6)-x)/4) (by omega)) (by omega)
      · exact cst (h5_2 ((x-(18*q-1))/2) (by omega)) (by omega)
    · rcases (show x = 24*q-10 ∨ x = 24*q-9 ∨ x = 24*q-8 ∨ x = 24*q-7 ∨ x = 24*q-6 ∨ x = 24*q-5 ∨ x = 24*q-4 ∨ x = 24*q-3 ∨ x = 24*q-2 by omega) with e | e | e | e | e | e | e | e | e
      · exact cst (h2_0 (1) (by omega)) (by omega)
      · exact cst k13_2 (by omega)
      · exact cst (h1_1 (0) (by omega)) (by omega)
      · exact cst k12_1 (by omega)
      · exact cst (h2_0 (0) (by omega)) (by omega)
      · exact cst k30_0 (by omega)
      · exact cst k20_1 (by omega)
      · exact cst k15_2 (by omega)
      · exact cst k26_2 (by omega)
  · rcases (show x = 24*q ∨ x = 24*q+1 ∨ x = 24*q+2 ∨ x = 24*q+3 ∨ x = 24*q+4 ∨ x = 24*q+5 by omega) with e | e | e | e | e | e
    · exact cst k27_1 (by omega)
    · exact cst k29_1 (by omega)
    · exact cst k31_1 (by omega)
    · exact cst k33_1 (by omega)
    · exact cst k35_1 (by omega)
    · exact cst k37_1 (by omega)

lemma facts1 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (hx : dom (24*q) x) : FF (24*q) (ph q) (D q) 1 x :=
  cov1 q hq (fun x => FF (24*q) (ph q) (D q) 1 x)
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
    (fun j hj => (f4 q (by omega) (j) hj).2.2)
    (fun j hj => (f5 q (by omega) (j) hj).2.2)
    (fun j hj => (f6 q (by omega) (j) hj).2.2)
    (fun j hj => (f7 q (by omega) (j) hj).2.2)
    (f8 q (by omega)).2.2
    (f10 q (by omega)).2.1
    (f12 q (by omega)).2.1
    (f13 q (by omega)).2.2
    (f14 q (by omega)).2.2
    (f15 q (by omega)).2.1
    (f15 q (by omega)).2.2
    (f16 q (by omega)).2.1
    (f16 q (by omega)).2.2
    (f18 q (by omega)).1
    (f18 q (by omega)).2.1
    (f18 q (by omega)).2.2
    (f19 q (by omega)).1
    (f19 q (by omega)).2.1
    (f19 q (by omega)).2.2
    (f20 q (by omega)).1
    (f20 q (by omega)).2.1
    (f20 q (by omega)).2.2
    (f21 q (by omega)).1
    (f21 q (by omega)).2.1
    (f21 q (by omega)).2.2
    (f22 q (by omega)).1
    (f22 q (by omega)).2.1
    (f22 q (by omega)).2.2
    (f23 q (by omega)).1
    (f23 q (by omega)).2.1
    (f23 q (by omega)).2.2
    (f24 q (by omega)).1
    (f24 q (by omega)).2.1
    (f24 q (by omega)).2.2
    (f25 q (by omega)).1
    (f25 q (by omega)).2.1
    (f25 q (by omega)).2.2
    (f26 q (by omega)).1
    (f26 q (by omega)).2.1
    (f26 q (by omega)).2.2
    (f27 q (by omega)).2
    (f28 q (by omega)).1
    (f29 q (by omega)).2
    (f30 q (by omega)).1
    (f31 q (by omega)).2
    (f32 q (by omega)).1
    (f33 q (by omega)).2
    (f34 q (by omega)).1
    (f35 q (by omega)).2
    (f36 q (by omega)).1
    (f37 q (by omega)).2
    (f38 q (by omega)).1
    x hx

end C6.A
end

section
open Equiv
namespace C6.A
open C7

set_option maxHeartbeats 4000000 in
theorem conn1e (q : ℕ) (hq : 7 ≤ q) (par : q%2 = 0) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q) x → R x (ph q 1 x)) :
    ∀ y, dom (24*q) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < q-2 → R (6 + 4*j) (6*q+4 + 2*j) := by
    intro j hj
    exact cst (st (6 + 4*j) (by unfold dom; omega)) rfl (l0 q (by omega) (j) hj).1
  have e0_1 : ∀ j, j < q-2 → R (6*q-2 - 2*j) (24*q-6 - 4*j) := by
    intro j hj
    exact cst (st (6*q-2 - 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < q-2 → R (18*q-4 - 2*j) (18*q+2 + 2*j) := by
    intro j hj
    exact cst (st (18*q-4 - 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < q-3 → R (6*q+4 + 2*j) (6*q-4 - 2*j) := by
    intro j hj
    exact cst (st (6*q+4 + 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) (j) hj).1
  have e1_1 : ∀ j, j < q-3 → R (24*q-8 - 4*j) (18*q-4 - 2*j) := by
    intro j hj
    exact cst (st (24*q-8 - 4*j) (by unfold dom; omega)) rfl (l1 q (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < q-3 → R (18*q+4 + 2*j) (8 + 4*j) := by
    intro j hj
    exact cst (st (18*q+4 + 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < q-2 → R (24*q-6 - 4*j) (10*q-6 - 2*j) := by
    intro j hj
    exact cst (st (24*q-6 - 4*j) (by unfold dom; omega)) rfl (l2 q (by omega) (j) hj).1
  have e2_1 : ∀ j, j < q-2 → R (10*q + 2*j) (6 + 4*j) := by
    intro j hj
    exact cst (st (10*q + 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < q-2 → R (14*q+6 + 2*j) (14*q - 2*j) := by
    intro j hj
    exact cst (st (14*q+6 + 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < q-3 → R (10*q-6 - 2*j) (10*q+2 + 2*j) := by
    intro j hj
    exact cst (st (10*q-6 - 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) (j) hj).1
  have e3_1 : ∀ j, j < q-3 → R (8 + 4*j) (14*q+6 + 2*j) := by
    intro j hj
    exact cst (st (8 + 4*j) (by unfold dom; omega)) rfl (l3 q (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < q-3 → R (14*q-2 - 2*j) (24*q-8 - 4*j) := by
    intro j hj
    exact cst (st (14*q-2 - 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) (j) hj).2.2
  have e4_2 : ∀ j, j < 3*q-3 → R (18*q-5 - 2*j) (18*q-1 + 2*j) := by
    intro j hj
    exact cst (st (18*q-5 - 2*j) (by unfold dom; omega)) rfl (l4 q (by omega) (j) hj).2.2
  have e5_2 : ∀ j, j < 3*q-4 → R (18*q-1 + 2*j) (18*q-7 - 2*j) := by
    intro j hj
    exact cst (st (18*q-1 + 2*j) (by unfold dom; omega)) rfl (l5 q (by omega) (j) hj).2.2
  have e6_2 : ∀ j, j < 3*q-4 → R (6*q-5 - 2*j) (6*q+1 + 2*j) := by
    intro j hj
    exact cst (st (6*q-5 - 2*j) (by unfold dom; omega)) rfl (l6 q (by omega) (j) hj).2.2
  have e7_2 : ∀ j, j < 3*q-4 → R (6*q+1 + 2*j) (6*q-7 - 2*j) := by
    intro j hj
    exact cst (st (6*q+1 + 2*j) (by unfold dom; omega)) rfl (l7 q (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 0 < q-4 → R (6 + 4*(j+0)) (6 + 4*(j+2)) := by
    intro j hj
    have w0 : R (6 + 4*(j+0)) (6*q+4 + 2*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+4 + 2*(j+0)) (6*q-4 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (6*q-4 - 2*(j+0)) (24*q-6 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-6 - 4*(j+1)) (10*q-6 - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (10*q-6 - 2*(j+1)) (10*q+2 + 2*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (10*q+2 + 2*(j+1)) (6 + 4*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G0_0_0 : ∀ j, 2*j + 0 ≤ q-4+1 → R (6 + 4*(0)) (6 + 4*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (2*j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have G0_0_1 : ∀ j, 2*j + 1 ≤ q-4+1 → R (6 + 4*(1)) (6 + 4*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (2*j+1) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 0 < q-4 → R (6*q-2 - 2*(j+0)) (6*q-2 - 2*(j+2)) := by
    intro j hj
    have w0 : R (6*q-2 - 2*(j+0)) (24*q-6 - 4*(j+0)) := cst (e0_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-6 - 4*(j+0)) (10*q-6 - 2*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (10*q-6 - 2*(j+0)) (10*q+2 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (10*q+2 + 2*(j+0)) (6 + 4*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (6 + 4*(j+1)) (6*q+4 + 2*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (6*q+4 + 2*(j+1)) (6*q-4 - 2*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G0_1_0 : ∀ j, 2*j + 0 ≤ q-4+1 → R (6*q-2 - 2*(0)) (6*q-2 - 2*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (2*j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have G0_1_1 : ∀ j, 2*j + 1 ≤ q-4+1 → R (6*q-2 - 2*(1)) (6*q-2 - 2*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (2*j+1) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 2 < q-2 → R (18*q-4 - 2*(j+2)) (18*q-4 - 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q-4 - 2*(j+2)) (18*q+2 + 2*(j+2)) := cst (e0_2 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+2 + 2*(j+2)) (8 + 4*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (8 + 4*(j+1)) (14*q+6 + 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (14*q+6 + 2*(j+1)) (14*q - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (14*q - 2*(j+1)) (24*q-8 - 4*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (24*q-8 - 4*(j+0)) (18*q-4 - 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G0_2_0 : ∀ j, 2*j + 2 ≤ q-2+1 → R (18*q-4 - 2*(0)) (18*q-4 - 2*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (2*j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have G0_2_1 : ∀ j, 2*j + 3 ≤ q-2+1 → R (18*q-4 - 2*(1)) (18*q-4 - 2*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (2*j+1) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < q-5 → R (6*q+4 + 2*(j+0)) (6*q+4 + 2*(j+2)) := by
    intro j hj
    have w0 : R (6*q+4 + 2*(j+0)) (6*q-4 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q-4 - 2*(j+0)) (24*q-6 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-6 - 4*(j+1)) (10*q-6 - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (10*q-6 - 2*(j+1)) (10*q+2 + 2*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (10*q+2 + 2*(j+1)) (6 + 4*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (6 + 4*(j+2)) (6*q+4 + 2*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G1_0_0 : ∀ j, 2*j + 0 ≤ q-5+1 → R (6*q+4 + 2*(0)) (6*q+4 + 2*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (2*j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have G1_0_1 : ∀ j, 2*j + 1 ≤ q-5+1 → R (6*q+4 + 2*(1)) (6*q+4 + 2*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (2*j+1) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 2 < q-3 → R (24*q-8 - 4*(j+2)) (24*q-8 - 4*(j+0)) := by
    intro j hj
    have w0 : R (24*q-8 - 4*(j+2)) (18*q-4 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (18*q-4 - 2*(j+2)) (18*q+2 + 2*(j+2)) := cst (e0_2 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+2 + 2*(j+2)) (8 + 4*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (8 + 4*(j+1)) (14*q+6 + 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (14*q+6 + 2*(j+1)) (14*q - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (14*q - 2*(j+1)) (24*q-8 - 4*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G1_1_0 : ∀ j, 2*j + 2 ≤ q-3+1 → R (24*q-8 - 4*(0)) (24*q-8 - 4*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (2*j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have G1_1_1 : ∀ j, 2*j + 3 ≤ q-3+1 → R (24*q-8 - 4*(1)) (24*q-8 - 4*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (2*j+1) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_2 : ∀ j, j + 2 < q-3 → R (18*q+4 + 2*(j+2)) (18*q+4 + 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q+4 + 2*(j+2)) (8 + 4*(j+2)) := cst (e1_2 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (8 + 4*(j+2)) (14*q+6 + 2*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (14*q+6 + 2*(j+2)) (14*q - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (14*q - 2*(j+2)) (24*q-8 - 4*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (24*q-8 - 4*(j+1)) (18*q-4 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (18*q-4 - 2*(j+1)) (18*q+2 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G1_2_0 : ∀ j, 2*j + 2 ≤ q-3+1 → R (18*q+4 + 2*(0)) (18*q+4 + 2*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (2*j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have G1_2_1 : ∀ j, 2*j + 3 ≤ q-3+1 → R (18*q+4 + 2*(1)) (18*q+4 + 2*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (2*j+1) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < q-4 → R (24*q-6 - 4*(j+0)) (24*q-6 - 4*(j+2)) := by
    intro j hj
    have w0 : R (24*q-6 - 4*(j+0)) (10*q-6 - 2*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (10*q-6 - 2*(j+0)) (10*q+2 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (10*q+2 + 2*(j+0)) (6 + 4*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6 + 4*(j+1)) (6*q+4 + 2*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (6*q+4 + 2*(j+1)) (6*q-4 - 2*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (6*q-4 - 2*(j+1)) (24*q-6 - 4*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G2_0_0 : ∀ j, 2*j + 0 ≤ q-4+1 → R (24*q-6 - 4*(0)) (24*q-6 - 4*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (2*j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have G2_0_1 : ∀ j, 2*j + 1 ≤ q-4+1 → R (24*q-6 - 4*(1)) (24*q-6 - 4*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (2*j+1) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 0 < q-4 → R (10*q + 2*(j+0)) (10*q + 2*(j+2)) := by
    intro j hj
    have w0 : R (10*q + 2*(j+0)) (6 + 4*(j+0)) := cst (e2_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6 + 4*(j+0)) (6*q+4 + 2*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+4 + 2*(j+0)) (6*q-4 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (6*q-4 - 2*(j+0)) (24*q-6 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (24*q-6 - 4*(j+1)) (10*q-6 - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (10*q-6 - 2*(j+1)) (10*q+2 + 2*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G2_1_0 : ∀ j, 2*j + 0 ≤ q-4+1 → R (10*q + 2*(0)) (10*q + 2*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (2*j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have G2_1_1 : ∀ j, 2*j + 1 ≤ q-4+1 → R (10*q + 2*(1)) (10*q + 2*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (2*j+1) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 2 < q-2 → R (14*q+6 + 2*(j+2)) (14*q+6 + 2*(j+0)) := by
    intro j hj
    have w0 : R (14*q+6 + 2*(j+2)) (14*q - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (14*q - 2*(j+2)) (24*q-8 - 4*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-8 - 4*(j+1)) (18*q-4 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (18*q-4 - 2*(j+1)) (18*q+2 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (18*q+2 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (8 + 4*(j+0)) (14*q+6 + 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G2_2_0 : ∀ j, 2*j + 2 ≤ q-2+1 → R (14*q+6 + 2*(0)) (14*q+6 + 2*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (2*j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have G2_2_1 : ∀ j, 2*j + 3 ≤ q-2+1 → R (14*q+6 + 2*(1)) (14*q+6 + 2*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (2*j+1) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < q-5 → R (10*q-6 - 2*(j+0)) (10*q-6 - 2*(j+2)) := by
    intro j hj
    have w0 : R (10*q-6 - 2*(j+0)) (10*q+2 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (10*q+2 + 2*(j+0)) (6 + 4*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6 + 4*(j+1)) (6*q+4 + 2*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+4 + 2*(j+1)) (6*q-4 - 2*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (6*q-4 - 2*(j+1)) (24*q-6 - 4*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (24*q-6 - 4*(j+2)) (10*q-6 - 2*(j+2)) := cst (e2_0 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G3_0_0 : ∀ j, 2*j + 0 ≤ q-5+1 → R (10*q-6 - 2*(0)) (10*q-6 - 2*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (2*j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have G3_0_1 : ∀ j, 2*j + 1 ≤ q-5+1 → R (10*q-6 - 2*(1)) (10*q-6 - 2*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (2*j+1) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 2 < q-3 → R (8 + 4*(j+2)) (8 + 4*(j+0)) := by
    intro j hj
    have w0 : R (8 + 4*(j+2)) (14*q+6 + 2*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (14*q+6 + 2*(j+2)) (14*q - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (14*q - 2*(j+2)) (24*q-8 - 4*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-8 - 4*(j+1)) (18*q-4 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (18*q-4 - 2*(j+1)) (18*q+2 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (18*q+2 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G3_1_0 : ∀ j, 2*j + 2 ≤ q-3+1 → R (8 + 4*(0)) (8 + 4*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (2*j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have G3_1_1 : ∀ j, 2*j + 3 ≤ q-3+1 → R (8 + 4*(1)) (8 + 4*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (2*j+1) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_2 : ∀ j, j + 2 < q-3 → R (14*q-2 - 2*(j+2)) (14*q-2 - 2*(j+0)) := by
    intro j hj
    have w0 : R (14*q-2 - 2*(j+2)) (24*q-8 - 4*(j+2)) := cst (e3_2 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-8 - 4*(j+2)) (18*q-4 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (18*q-4 - 2*(j+2)) (18*q+2 + 2*(j+2)) := cst (e0_2 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+2 + 2*(j+2)) (8 + 4*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (8 + 4*(j+1)) (14*q+6 + 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (14*q+6 + 2*(j+1)) (14*q - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G3_2_0 : ∀ j, 2*j + 2 ≤ q-3+1 → R (14*q-2 - 2*(0)) (14*q-2 - 2*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (2*j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have G3_2_1 : ∀ j, 2*j + 3 ≤ q-3+1 → R (14*q-2 - 2*(1)) (14*q-2 - 2*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (2*j+1) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g4_2 : ∀ j, j + 0 < 3*q-4 → R (18*q-5 - 2*(j+0)) (18*q-5 - 2*(j+1)) := by
    intro j hj
    have w0 : R (18*q-5 - 2*(j+0)) (18*q-1 + 2*(j+0)) := cst (e4_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (18*q-1 + 2*(j+0)) (18*q-7 - 2*(j+0)) := cst (e5_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G4_2_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (18*q-5 - 2*(0)) (18*q-5 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g5_2 : ∀ j, j + 0 < 3*q-5 → R (18*q-1 + 2*(j+0)) (18*q-1 + 2*(j+1)) := by
    intro j hj
    have w0 : R (18*q-1 + 2*(j+0)) (18*q-7 - 2*(j+0)) := cst (e5_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (18*q-7 - 2*(j+0)) (18*q-1 + 2*(j+1)) := cst (e4_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G5_2_0 : ∀ j, j + 0 ≤ 3*q-5+0 → R (18*q-1 + 2*(0)) (18*q-1 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g6_2 : ∀ j, j + 0 < 3*q-5 → R (6*q-5 - 2*(j+0)) (6*q-5 - 2*(j+1)) := by
    intro j hj
    have w0 : R (6*q-5 - 2*(j+0)) (6*q+1 + 2*(j+0)) := cst (e6_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+1 + 2*(j+0)) (6*q-7 - 2*(j+0)) := cst (e7_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G6_2_0 : ∀ j, j + 0 ≤ 3*q-5+0 → R (6*q-5 - 2*(0)) (6*q-5 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g7_2 : ∀ j, j + 0 < 3*q-5 → R (6*q+1 + 2*(j+0)) (6*q+1 + 2*(j+1)) := by
    intro j hj
    have w0 : R (6*q+1 + 2*(j+0)) (6*q-7 - 2*(j+0)) := cst (e7_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q-7 - 2*(j+0)) (6*q+1 + 2*(j+1)) := cst (e6_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G7_2_0 : ∀ j, j + 0 ≤ 3*q-5+0 → R (6*q+1 + 2*(0)) (6*q+1 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (20*q+2) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l21 q (by omega)).1 : R (2) (20*q+2))
  have n2 : R 2 (10*q-2) := tr n0 (hR.symm (cst (st (10*q-2) (by unfold dom; omega)) rfl (l26 q (by omega)).1 : R (10*q-2) (2)))
  have n3 : R 2 (4) := tr n1 (cst (st (20*q+2) (by unfold dom; omega)) rfl (l20 q (by omega)).2.2 : R (20*q+2) (4))
  have n4 : R 2 (20*q-2) := tr n2 (hR.symm (cst (st (20*q-2) (by unfold dom; omega)) rfl (l23 q (by omega)).1 : R (20*q-2) (10*q-2)))
  have n5 : R 2 (12*q+4) := tr n3 (cst (st (4) (by unfold dom; omega)) rfl (l18 q (by omega)).1 : R (4) (12*q+4))
  have n6 : R 2 (24*q-4) := tr n4 (hR.symm (cst (st (24*q-4) (by unfold dom; omega)) rfl (l20 q (by omega)).2.1 : R (24*q-4) (20*q-2)))
  have n7 : R 2 (20*q+4) := tr n5 (cst (st (12*q+4) (by unfold dom; omega)) rfl (l24 q (by omega)).2.2 : R (12*q+4) (20*q+4))
  have n8 : R 2 (12*q) := tr n6 (hR.symm (cst (st (12*q) (by unfold dom; omega)) rfl (l18 q (by omega)).2.1 : R (12*q) (24*q-4)))
  have n9 : R 2 (6*q) := tr n7 (cst (st (20*q+4) (by unfold dom; omega)) rfl (l19 q (by omega)).1 : R (20*q+4) (6*q))
  have n10 : R 2 (12*q-4) := tr n8 (hR.symm (cst (st (12*q-4) (by unfold dom; omega)) rfl (l18 q (by omega)).2.2 : R (12*q-4) (12*q)))
  have n11 : R 2 (12*q+2) := tr n9 (cst (st (6*q) (by unfold dom; omega)) rfl (l25 q (by omega)).1 : R (6*q) (12*q+2))
  have n12 : R 2 (8*q) := tr n10 (hR.symm (cst (st (8*q) (by unfold dom; omega)) rfl (l24 q (by omega)).1 : R (8*q) (12*q-4)))
  have n13 : R 2 (16*q+2) := tr n11 (cst (st (12*q+2) (by unfold dom; omega)) rfl (l22 q (by omega)).1 : R (12*q+2) (16*q+2))
  have n14 : R 2 (20*q+6) := tr n12 (hR.symm (cst (e2_0 (q-3) (by omega)) (by omega) (by omega) : R (20*q+6) (8*q)))
  have n15 : R 2 (18*q-6) := tr n13 (hR.symm (cst (G0_2_1 ((q-4)/2) (by omega)) (by omega) (by omega) : R (18*q-6) (16*q+2)))
  have n16 : R 2 (24*q-10) := tr n14 (hR.symm (cst (G2_0_1 ((q-4)/2) (by omega)) (by omega) (by omega) : R (24*q-10) (20*q+6)))
  have n17 : R 2 (18*q+4) := tr n15 (cst (e0_2 (1) (by omega)) (by omega) (by omega) : R (18*q-6) (18*q+4))
  have n18 : R 2 (24*q-12) := tr n15 (hR.symm (cst (e1_1 (1) (by omega)) (by omega) (by omega) : R (24*q-12) (18*q-6)))
  have n19 : R 2 (6*q-4) := tr n16 (hR.symm (cst (e0_1 (1) (by omega)) (by omega) (by omega) : R (6*q-4) (24*q-10)))
  have n20 : R 2 (10*q-8) := tr n16 (cst (e2_0 (1) (by omega)) (by omega) (by omega) : R (24*q-10) (10*q-8))
  have n21 : R 2 (8) := tr n17 (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (18*q+4) (8))
  have n22 : R 2 (14*q-4) := tr n18 (hR.symm (cst (e3_2 (1) (by omega)) (by omega) (by omega) : R (14*q-4) (24*q-12)))
  have n23 : R 2 (6*q+4) := tr n19 (hR.symm (cst (e1_0 (0) (by omega)) (by omega) (by omega) : R (6*q+4) (6*q-4)))
  have n24 : R 2 (14*q+6) := tr n21 (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (8) (14*q+6))
  have n25 : R 2 (6) := tr n23 (hR.symm (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (6) (6*q+4)))
  have n26 : R 2 (14*q) := tr n24 (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (14*q+6) (14*q))
  have n27 : R 2 (10*q) := tr n25 (hR.symm (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (10*q) (6)))
  have n28 : R 2 (4*q+2) := tr n26 (cst (st (14*q) (by unfold dom; omega)) rfl (l23 q (by omega)).2.1 : R (14*q) (4*q+2))
  have n29 : R 2 (14*q+2) := tr n27 (hR.symm (cst (st (14*q+2) (by unfold dom; omega)) rfl (l23 q (by omega)).2.2 : R (14*q+2) (10*q)))
  have n30 : R 2 (4*q-2) := tr n28 (cst (st (4*q+2) (by unfold dom; omega)) rfl (l20 q (by omega)).1 : R (4*q+2) (4*q-2))
  have n31 : R 2 (14*q+4) := tr n29 (hR.symm (cst (st (14*q+4) (by unfold dom; omega)) rfl (l26 q (by omega)).2.1 : R (14*q+4) (14*q+2)))
  have n32 : R 2 (4*q) := tr n30 (cst (st (4*q-2) (by unfold dom; omega)) rfl (l21 q (by omega)).2.2 : R (4*q-2) (4*q))
  have n33 : R 2 (18*q) := tr n31 (hR.symm (cst (st (18*q) (by unfold dom; omega)) rfl (l19 q (by omega)).2.2 : R (18*q) (14*q+4)))
  have n34 : R 2 (12*q-2) := tr n32 (cst (st (4*q) (by unfold dom; omega)) rfl (l22 q (by omega)).2.1 : R (4*q) (12*q-2))
  have n35 : R 2 (6*q+2) := tr n33 (hR.symm (cst (st (6*q+2) (by unfold dom; omega)) rfl (l25 q (by omega)).2.1 : R (6*q+2) (18*q)))
  have n36 : R 2 (18*q-2) := tr n34 (cst (st (12*q-2) (by unfold dom; omega)) rfl (l25 q (by omega)).2.2 : R (12*q-2) (18*q-2))
  have n37 : R 2 (24*q-3) := tr n35 (hR.symm (cst (st (24*q-3) (by unfold dom; omega)) rfl (l15 q (by omega)).2.2 : R (24*q-3) (6*q+2)))
  have n38 : R 2 (18*q-5) := tr n36 (cst (st (18*q-2) (by unfold dom; omega)) rfl (l15 q (by omega)).2.1 : R (18*q-2) (18*q-5))
  have n39 : R 2 (24*q+3) := tr n37 (hR.symm (cst (st (24*q+3) (by unfold dom; omega)) rfl (l33 q (by omega)).2 : R (24*q+3) (24*q-3)))
  have n40 : R 2 (12*q+3) := tr n38 (cst (G4_2_0 (3*q-4) (by omega)) (by omega) (by omega) : R (18*q-5) (12*q+3))
  have n41 : R 2 (18*q-1) := tr n38 (cst (e4_2 (0) (by omega)) (by omega) (by omega) : R (18*q-5) (18*q-1))
  have n42 : R 2 (12*q-1) := tr n39 (hR.symm (cst (st (12*q-1) (by unfold dom; omega)) rfl (l34 q (by omega)).1 : R (12*q-1) (24*q+3)))
  have n43 : R 2 (24*q-9) := tr n40 (cst (e4_2 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q+3) (24*q-9))
  have n44 : R 2 (24*q+2) := tr n42 (hR.symm (cst (st (24*q+2) (by unfold dom; omega)) rfl (l31 q (by omega)).2 : R (24*q+2) (12*q-1)))
  have n45 : R 2 (12*q-5) := tr n43 (cst (st (24*q-9) (by unfold dom; omega)) rfl (l13 q (by omega)).2.2 : R (24*q-9) (12*q-5))
  have n46 : R 2 (12*q+1) := tr n44 (hR.symm (cst (st (12*q+1) (by unfold dom; omega)) rfl (l32 q (by omega)).1 : R (12*q+1) (24*q+2)))
  have n47 : R 2 (6*q-2) := tr n45 (cst (st (12*q-5) (by unfold dom; omega)) rfl (l16 q (by omega)).2.2 : R (12*q-5) (6*q-2))
  have n48 : R 2 (24*q-7) := tr n46 (hR.symm (cst (st (24*q-7) (by unfold dom; omega)) rfl (l12 q (by omega)).2.1 : R (24*q-7) (12*q+1)))
  have n49 : R 2 (4*q+6) := tr n47 (cst (G0_1_0 ((q-4)/2) (by omega)) (by omega) (by omega) : R (6*q-2) (4*q+6))
  have n50 : R 2 (24*q-6) := tr n47 (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (6*q-2) (24*q-6))
  have n51 : R 2 (12*q-3) := tr n48 (hR.symm (cst (st (12*q-3) (by unfold dom; omega)) rfl (l10 q (by omega)).2.1 : R (12*q-3) (24*q-7)))
  have n52 : R 2 (20*q+10) := tr n49 (cst (e0_1 (q-4) (by omega)) (by omega) (by omega) : R (4*q+6) (20*q+10))
  have n53 : R 2 (8*q-6) := tr n49 (hR.symm (cst (e1_0 (q-5) (by omega)) (by omega) (by omega) : R (8*q-6) (4*q+6)))
  have n54 : R 2 (10*q-6) := tr n50 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (24*q-6) (10*q-6))
  have n55 : R 2 (24*q+1) := tr n51 (hR.symm (cst (st (24*q+1) (by unfold dom; omega)) rfl (l29 q (by omega)).2 : R (24*q+1) (12*q-3)))
  have n56 : R 2 (8*q+2) := tr n52 (cst (e2_0 (q-4) (by omega)) (by omega) (by omega) : R (20*q+10) (8*q+2))
  have n57 : R 2 (6*q+6) := tr n53 (hR.symm (cst (G1_0_1 ((q-6)/2) (by omega)) (by omega) (by omega) : R (6*q+6) (8*q-6)))
  have n58 : R 2 (10*q+2) := tr n54 (cst (e3_0 (0) (by omega)) (by omega) (by omega) : R (10*q-6) (10*q+2))
  have n59 : R 2 (24*q-5) := tr n55 (hR.symm (cst (st (24*q-5) (by unfold dom; omega)) rfl (l30 q (by omega)).1 : R (24*q-5) (24*q+1)))
  have n60 : R 2 (12*q-6) := tr n56 (cst (e3_0 (q-4) (by omega)) (by omega) (by omega) : R (8*q+2) (12*q-6))
  have n61 : R 2 (10) := tr n57 (hR.symm (cst (e0_0 (1) (by omega)) (by omega) (by omega) : R (10) (6*q+6)))
  have n62 : R 2 (24*q) := tr n59 (hR.symm (cst (st (24*q) (by unfold dom; omega)) rfl (l27 q (by omega)).2 : R (24*q) (24*q-5)))
  have n63 : R 2 (4*q-6) := tr n60 (cst (e2_1 (q-3) (by omega)) (by omega) (by omega) : R (12*q-6) (4*q-6))
  have n64 : R 2 (12*q-7) := tr n62 (hR.symm (cst (st (12*q-7) (by unfold dom; omega)) rfl (l28 q (by omega)).1 : R (12*q-7) (24*q)))
  have n65 : R 2 (8*q-2) := tr n63 (cst (e0_0 (q-3) (by omega)) (by omega) (by omega) : R (4*q-6) (8*q-2))
  have n66 : R 2 (3) := tr n64 (hR.symm (cst (st (3) (by unfold dom; omega)) rfl (l8 q (by omega)).2.2 : R (3) (12*q-7)))
  have n67 : R 2 (20*q) := tr n65 (cst (st (8*q-2) (by unfold dom; omega)) rfl (l22 q (by omega)).2.2 : R (8*q-2) (20*q))
  have n68 : R 2 (12*q-9) := tr n66 (hR.symm (cst (e7_2 (3*q-5) (by omega)) (by omega) (by omega) : R (12*q-9) (3)))
  have n69 : R 2 (24*q-2) := tr n67 (cst (st (20*q) (by unfold dom; omega)) rfl (l21 q (by omega)).2.1 : R (20*q) (24*q-2))
  have n70 : R 2 (6*q+1) := tr n68 (hR.symm (cst (G7_2_0 (3*q-5) (by omega)) (by omega) (by omega) : R (6*q+1) (12*q-9)))
  have n71 : R 2 (10*q-4) := tr n69 (cst (st (24*q-2) (by unfold dom; omega)) rfl (l26 q (by omega)).2.2 : R (24*q-2) (10*q-4))
  have n72 : R 2 (6*q-5) := tr n70 (hR.symm (cst (e6_2 (0) (by omega)) (by omega) (by omega) : R (6*q-5) (6*q+1)))
  have n73 : R 2 (4*q-4) := tr n71 (cst (st (10*q-4) (by unfold dom; omega)) rfl (l19 q (by omega)).2.1 : R (10*q-4) (4*q-4))
  have n74 : R 2 (18*q-3) := tr n72 (hR.symm (cst (st (18*q-3) (by unfold dom; omega)) rfl (l14 q (by omega)).2.2 : R (18*q-3) (6*q-5)))
  have n75 : R 2 (16*q) := tr n73 (cst (st (4*q-4) (by unfold dom; omega)) rfl (l24 q (by omega)).2.1 : R (4*q-4) (16*q))
  have n76 : R 2 (24*q+5) := tr n74 (hR.symm (cst (st (24*q+5) (by unfold dom; omega)) rfl (l37 q (by omega)).2 : R (24*q+5) (18*q-3)))
  have n77 : R 2 (14*q+8) := tr n75 (hR.symm (cst (G2_2_1 ((q-4)/2) (by omega)) (by omega) (by omega) : R (14*q+8) (16*q)))
  have n78 : R 2 (6*q-1) := tr n76 (hR.symm (cst (st (6*q-1) (by unfold dom; omega)) rfl (l38 q (by omega)).1 : R (6*q-1) (24*q+5)))
  have n79 : R 2 (12) := tr n77 (hR.symm (cst (e3_1 (1) (by omega)) (by omega) (by omega) : R (12) (14*q+8)))
  have n80 : R 2 (14*q-2) := tr n77 (cst (e2_2 (1) (by omega)) (by omega) (by omega) : R (14*q+8) (14*q-2))
  have n81 : R 2 (24*q+4) := tr n78 (hR.symm (cst (st (24*q+4) (by unfold dom; omega)) rfl (l35 q (by omega)).2 : R (24*q+4) (6*q-1)))
  have n82 : R 2 (18*q+6) := tr n79 (hR.symm (cst (e1_2 (1) (by omega)) (by omega) (by omega) : R (18*q+6) (12)))
  have n83 : R 2 (24*q-8) := tr n80 (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (14*q-2) (24*q-8))
  have n84 : R 2 (6*q-3) := tr n81 (hR.symm (cst (st (6*q-3) (by unfold dom; omega)) rfl (l36 q (by omega)).1 : R (6*q-3) (24*q+4)))
  have n85 : R 2 (18*q-4) := tr n83 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (24*q-8) (18*q-4))
  have n86 : R 2 (18*q+2) := tr n84 (hR.symm (cst (st (18*q+2) (by unfold dom; omega)) rfl (l16 q (by omega)).2.1 : R (18*q+2) (6*q-3)))
  have A0_0 : ∀ j, j < q-2 → R 2 (6 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n25 (cst (G0_0_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n61 (cst (G0_0_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A0_1 : ∀ j, j < q-2 → R 2 (6*q-2 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n47 (cst (G0_1_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n19 (cst (G0_1_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A0_2 : ∀ j, j < q-2 → R 2 (18*q-4 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n85 (cst (G0_2_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n15 (cst (G0_2_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < q-3 → R 2 (6*q+4 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n23 (cst (G1_0_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n57 (cst (G1_0_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < q-3 → R 2 (24*q-8 - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n83 (cst (G1_1_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n18 (cst (G1_1_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A1_2 : ∀ j, j < q-3 → R 2 (18*q+4 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n17 (cst (G1_2_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n82 (cst (G1_2_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < q-2 → R 2 (24*q-6 - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n50 (cst (G2_0_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n16 (cst (G2_0_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < q-2 → R 2 (10*q + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n27 (cst (G2_1_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n58 (cst (G2_1_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A2_2 : ∀ j, j < q-2 → R 2 (14*q+6 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n24 (cst (G2_2_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n77 (cst (G2_2_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A3_0 : ∀ j, j < q-3 → R 2 (10*q-6 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n54 (cst (G3_0_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n20 (cst (G3_0_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A3_1 : ∀ j, j < q-3 → R 2 (8 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n21 (cst (G3_1_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n79 (cst (G3_1_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A3_2 : ∀ j, j < q-3 → R 2 (14*q-2 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n80 (cst (G3_2_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n22 (cst (G3_2_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A4_2 : ∀ j, j < 3*q-3 → R 2 (18*q-5 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) by omega) with e
    · exact tr n38 (cst (G4_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A5_2 : ∀ j, j < 3*q-4 → R 2 (18*q-1 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n41 (cst (G5_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A6_2 : ∀ j, j < 3*q-4 → R 2 (6*q-5 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n72 (cst (G6_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A7_2 : ∀ j, j < 3*q-4 → R 2 (6*q+1 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n70 (cst (G7_2_0 (j-0) (by omega)) (by omega) (by omega))
  exact cov1 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2 A4_2 A5_2 A6_2 A7_2
    n66 n51 n48 n43 n74 n36 n37 n86 n45 n3 n8 n10 n7 n71 n33 n28 n6 n1 n0 n67 n30 n11 n32 n65 n4 n26 n29 n12 n73 n5 n9 n35 n34 n2 n31 n69 n62 n64 n55 n59 n44 n46 n39 n42 n81 n84 n76 n78
set_option maxHeartbeats 4000000 in
theorem conn1o (q : ℕ) (hq : 7 ≤ q) (par : q%2 = 1) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q) x → R x (ph q 1 x)) :
    ∀ y, dom (24*q) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < q-2 → R (6 + 4*j) (6*q+4 + 2*j) := by
    intro j hj
    exact cst (st (6 + 4*j) (by unfold dom; omega)) rfl (l0 q (by omega) (j) hj).1
  have e0_1 : ∀ j, j < q-2 → R (6*q-2 - 2*j) (24*q-6 - 4*j) := by
    intro j hj
    exact cst (st (6*q-2 - 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < q-2 → R (18*q-4 - 2*j) (18*q+2 + 2*j) := by
    intro j hj
    exact cst (st (18*q-4 - 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < q-3 → R (6*q+4 + 2*j) (6*q-4 - 2*j) := by
    intro j hj
    exact cst (st (6*q+4 + 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) (j) hj).1
  have e1_1 : ∀ j, j < q-3 → R (24*q-8 - 4*j) (18*q-4 - 2*j) := by
    intro j hj
    exact cst (st (24*q-8 - 4*j) (by unfold dom; omega)) rfl (l1 q (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < q-3 → R (18*q+4 + 2*j) (8 + 4*j) := by
    intro j hj
    exact cst (st (18*q+4 + 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < q-2 → R (24*q-6 - 4*j) (10*q-6 - 2*j) := by
    intro j hj
    exact cst (st (24*q-6 - 4*j) (by unfold dom; omega)) rfl (l2 q (by omega) (j) hj).1
  have e2_1 : ∀ j, j < q-2 → R (10*q + 2*j) (6 + 4*j) := by
    intro j hj
    exact cst (st (10*q + 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < q-2 → R (14*q+6 + 2*j) (14*q - 2*j) := by
    intro j hj
    exact cst (st (14*q+6 + 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < q-3 → R (10*q-6 - 2*j) (10*q+2 + 2*j) := by
    intro j hj
    exact cst (st (10*q-6 - 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) (j) hj).1
  have e3_1 : ∀ j, j < q-3 → R (8 + 4*j) (14*q+6 + 2*j) := by
    intro j hj
    exact cst (st (8 + 4*j) (by unfold dom; omega)) rfl (l3 q (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < q-3 → R (14*q-2 - 2*j) (24*q-8 - 4*j) := by
    intro j hj
    exact cst (st (14*q-2 - 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) (j) hj).2.2
  have e4_2 : ∀ j, j < 3*q-3 → R (18*q-5 - 2*j) (18*q-1 + 2*j) := by
    intro j hj
    exact cst (st (18*q-5 - 2*j) (by unfold dom; omega)) rfl (l4 q (by omega) (j) hj).2.2
  have e5_2 : ∀ j, j < 3*q-4 → R (18*q-1 + 2*j) (18*q-7 - 2*j) := by
    intro j hj
    exact cst (st (18*q-1 + 2*j) (by unfold dom; omega)) rfl (l5 q (by omega) (j) hj).2.2
  have e6_2 : ∀ j, j < 3*q-4 → R (6*q-5 - 2*j) (6*q+1 + 2*j) := by
    intro j hj
    exact cst (st (6*q-5 - 2*j) (by unfold dom; omega)) rfl (l6 q (by omega) (j) hj).2.2
  have e7_2 : ∀ j, j < 3*q-4 → R (6*q+1 + 2*j) (6*q-7 - 2*j) := by
    intro j hj
    exact cst (st (6*q+1 + 2*j) (by unfold dom; omega)) rfl (l7 q (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 0 < q-4 → R (6 + 4*(j+0)) (6 + 4*(j+2)) := by
    intro j hj
    have w0 : R (6 + 4*(j+0)) (6*q+4 + 2*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+4 + 2*(j+0)) (6*q-4 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (6*q-4 - 2*(j+0)) (24*q-6 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-6 - 4*(j+1)) (10*q-6 - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (10*q-6 - 2*(j+1)) (10*q+2 + 2*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (10*q+2 + 2*(j+1)) (6 + 4*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G0_0_0 : ∀ j, 2*j + 0 ≤ q-4+1 → R (6 + 4*(0)) (6 + 4*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (2*j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have G0_0_1 : ∀ j, 2*j + 1 ≤ q-4+1 → R (6 + 4*(1)) (6 + 4*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (2*j+1) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 0 < q-4 → R (6*q-2 - 2*(j+0)) (6*q-2 - 2*(j+2)) := by
    intro j hj
    have w0 : R (6*q-2 - 2*(j+0)) (24*q-6 - 4*(j+0)) := cst (e0_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-6 - 4*(j+0)) (10*q-6 - 2*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (10*q-6 - 2*(j+0)) (10*q+2 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (10*q+2 + 2*(j+0)) (6 + 4*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (6 + 4*(j+1)) (6*q+4 + 2*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (6*q+4 + 2*(j+1)) (6*q-4 - 2*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G0_1_0 : ∀ j, 2*j + 0 ≤ q-4+1 → R (6*q-2 - 2*(0)) (6*q-2 - 2*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (2*j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have G0_1_1 : ∀ j, 2*j + 1 ≤ q-4+1 → R (6*q-2 - 2*(1)) (6*q-2 - 2*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (2*j+1) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 2 < q-2 → R (18*q-4 - 2*(j+2)) (18*q-4 - 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q-4 - 2*(j+2)) (18*q+2 + 2*(j+2)) := cst (e0_2 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+2 + 2*(j+2)) (8 + 4*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (8 + 4*(j+1)) (14*q+6 + 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (14*q+6 + 2*(j+1)) (14*q - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (14*q - 2*(j+1)) (24*q-8 - 4*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (24*q-8 - 4*(j+0)) (18*q-4 - 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G0_2_0 : ∀ j, 2*j + 2 ≤ q-2+1 → R (18*q-4 - 2*(0)) (18*q-4 - 2*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (2*j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have G0_2_1 : ∀ j, 2*j + 3 ≤ q-2+1 → R (18*q-4 - 2*(1)) (18*q-4 - 2*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (2*j+1) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < q-5 → R (6*q+4 + 2*(j+0)) (6*q+4 + 2*(j+2)) := by
    intro j hj
    have w0 : R (6*q+4 + 2*(j+0)) (6*q-4 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q-4 - 2*(j+0)) (24*q-6 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-6 - 4*(j+1)) (10*q-6 - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (10*q-6 - 2*(j+1)) (10*q+2 + 2*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (10*q+2 + 2*(j+1)) (6 + 4*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (6 + 4*(j+2)) (6*q+4 + 2*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G1_0_0 : ∀ j, 2*j + 0 ≤ q-5+1 → R (6*q+4 + 2*(0)) (6*q+4 + 2*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (2*j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have G1_0_1 : ∀ j, 2*j + 1 ≤ q-5+1 → R (6*q+4 + 2*(1)) (6*q+4 + 2*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (2*j+1) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 2 < q-3 → R (24*q-8 - 4*(j+2)) (24*q-8 - 4*(j+0)) := by
    intro j hj
    have w0 : R (24*q-8 - 4*(j+2)) (18*q-4 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (18*q-4 - 2*(j+2)) (18*q+2 + 2*(j+2)) := cst (e0_2 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+2 + 2*(j+2)) (8 + 4*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (8 + 4*(j+1)) (14*q+6 + 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (14*q+6 + 2*(j+1)) (14*q - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (14*q - 2*(j+1)) (24*q-8 - 4*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G1_1_0 : ∀ j, 2*j + 2 ≤ q-3+1 → R (24*q-8 - 4*(0)) (24*q-8 - 4*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (2*j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have G1_1_1 : ∀ j, 2*j + 3 ≤ q-3+1 → R (24*q-8 - 4*(1)) (24*q-8 - 4*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (2*j+1) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_2 : ∀ j, j + 2 < q-3 → R (18*q+4 + 2*(j+2)) (18*q+4 + 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q+4 + 2*(j+2)) (8 + 4*(j+2)) := cst (e1_2 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (8 + 4*(j+2)) (14*q+6 + 2*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (14*q+6 + 2*(j+2)) (14*q - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (14*q - 2*(j+2)) (24*q-8 - 4*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (24*q-8 - 4*(j+1)) (18*q-4 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (18*q-4 - 2*(j+1)) (18*q+2 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G1_2_0 : ∀ j, 2*j + 2 ≤ q-3+1 → R (18*q+4 + 2*(0)) (18*q+4 + 2*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (2*j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have G1_2_1 : ∀ j, 2*j + 3 ≤ q-3+1 → R (18*q+4 + 2*(1)) (18*q+4 + 2*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (2*j+1) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < q-4 → R (24*q-6 - 4*(j+0)) (24*q-6 - 4*(j+2)) := by
    intro j hj
    have w0 : R (24*q-6 - 4*(j+0)) (10*q-6 - 2*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (10*q-6 - 2*(j+0)) (10*q+2 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (10*q+2 + 2*(j+0)) (6 + 4*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6 + 4*(j+1)) (6*q+4 + 2*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (6*q+4 + 2*(j+1)) (6*q-4 - 2*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (6*q-4 - 2*(j+1)) (24*q-6 - 4*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G2_0_0 : ∀ j, 2*j + 0 ≤ q-4+1 → R (24*q-6 - 4*(0)) (24*q-6 - 4*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (2*j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have G2_0_1 : ∀ j, 2*j + 1 ≤ q-4+1 → R (24*q-6 - 4*(1)) (24*q-6 - 4*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (2*j+1) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 0 < q-4 → R (10*q + 2*(j+0)) (10*q + 2*(j+2)) := by
    intro j hj
    have w0 : R (10*q + 2*(j+0)) (6 + 4*(j+0)) := cst (e2_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6 + 4*(j+0)) (6*q+4 + 2*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+4 + 2*(j+0)) (6*q-4 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (6*q-4 - 2*(j+0)) (24*q-6 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (24*q-6 - 4*(j+1)) (10*q-6 - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (10*q-6 - 2*(j+1)) (10*q+2 + 2*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G2_1_0 : ∀ j, 2*j + 0 ≤ q-4+1 → R (10*q + 2*(0)) (10*q + 2*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (2*j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have G2_1_1 : ∀ j, 2*j + 1 ≤ q-4+1 → R (10*q + 2*(1)) (10*q + 2*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (2*j+1) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 2 < q-2 → R (14*q+6 + 2*(j+2)) (14*q+6 + 2*(j+0)) := by
    intro j hj
    have w0 : R (14*q+6 + 2*(j+2)) (14*q - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (14*q - 2*(j+2)) (24*q-8 - 4*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-8 - 4*(j+1)) (18*q-4 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (18*q-4 - 2*(j+1)) (18*q+2 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (18*q+2 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (8 + 4*(j+0)) (14*q+6 + 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G2_2_0 : ∀ j, 2*j + 2 ≤ q-2+1 → R (14*q+6 + 2*(0)) (14*q+6 + 2*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (2*j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have G2_2_1 : ∀ j, 2*j + 3 ≤ q-2+1 → R (14*q+6 + 2*(1)) (14*q+6 + 2*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (2*j+1) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < q-5 → R (10*q-6 - 2*(j+0)) (10*q-6 - 2*(j+2)) := by
    intro j hj
    have w0 : R (10*q-6 - 2*(j+0)) (10*q+2 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (10*q+2 + 2*(j+0)) (6 + 4*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6 + 4*(j+1)) (6*q+4 + 2*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+4 + 2*(j+1)) (6*q-4 - 2*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (6*q-4 - 2*(j+1)) (24*q-6 - 4*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (24*q-6 - 4*(j+2)) (10*q-6 - 2*(j+2)) := cst (e2_0 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G3_0_0 : ∀ j, 2*j + 0 ≤ q-5+1 → R (10*q-6 - 2*(0)) (10*q-6 - 2*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (2*j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have G3_0_1 : ∀ j, 2*j + 1 ≤ q-5+1 → R (10*q-6 - 2*(1)) (10*q-6 - 2*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (2*j+1) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 2 < q-3 → R (8 + 4*(j+2)) (8 + 4*(j+0)) := by
    intro j hj
    have w0 : R (8 + 4*(j+2)) (14*q+6 + 2*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (14*q+6 + 2*(j+2)) (14*q - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (14*q - 2*(j+2)) (24*q-8 - 4*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-8 - 4*(j+1)) (18*q-4 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (18*q-4 - 2*(j+1)) (18*q+2 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (18*q+2 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G3_1_0 : ∀ j, 2*j + 2 ≤ q-3+1 → R (8 + 4*(0)) (8 + 4*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (2*j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have G3_1_1 : ∀ j, 2*j + 3 ≤ q-3+1 → R (8 + 4*(1)) (8 + 4*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (2*j+1) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_2 : ∀ j, j + 2 < q-3 → R (14*q-2 - 2*(j+2)) (14*q-2 - 2*(j+0)) := by
    intro j hj
    have w0 : R (14*q-2 - 2*(j+2)) (24*q-8 - 4*(j+2)) := cst (e3_2 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-8 - 4*(j+2)) (18*q-4 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (18*q-4 - 2*(j+2)) (18*q+2 + 2*(j+2)) := cst (e0_2 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+2 + 2*(j+2)) (8 + 4*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (8 + 4*(j+1)) (14*q+6 + 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (14*q+6 + 2*(j+1)) (14*q - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) rfl (by omega)
  have G3_2_0 : ∀ j, 2*j + 2 ≤ q-3+1 → R (14*q-2 - 2*(0)) (14*q-2 - 2*(2*j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (2*j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have G3_2_1 : ∀ j, 2*j + 3 ≤ q-3+1 → R (14*q-2 - 2*(1)) (14*q-2 - 2*(2*j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (2*j+1) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g4_2 : ∀ j, j + 0 < 3*q-4 → R (18*q-5 - 2*(j+0)) (18*q-5 - 2*(j+1)) := by
    intro j hj
    have w0 : R (18*q-5 - 2*(j+0)) (18*q-1 + 2*(j+0)) := cst (e4_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (18*q-1 + 2*(j+0)) (18*q-7 - 2*(j+0)) := cst (e5_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G4_2_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (18*q-5 - 2*(0)) (18*q-5 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g5_2 : ∀ j, j + 0 < 3*q-5 → R (18*q-1 + 2*(j+0)) (18*q-1 + 2*(j+1)) := by
    intro j hj
    have w0 : R (18*q-1 + 2*(j+0)) (18*q-7 - 2*(j+0)) := cst (e5_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (18*q-7 - 2*(j+0)) (18*q-1 + 2*(j+1)) := cst (e4_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G5_2_0 : ∀ j, j + 0 ≤ 3*q-5+0 → R (18*q-1 + 2*(0)) (18*q-1 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g6_2 : ∀ j, j + 0 < 3*q-5 → R (6*q-5 - 2*(j+0)) (6*q-5 - 2*(j+1)) := by
    intro j hj
    have w0 : R (6*q-5 - 2*(j+0)) (6*q+1 + 2*(j+0)) := cst (e6_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+1 + 2*(j+0)) (6*q-7 - 2*(j+0)) := cst (e7_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G6_2_0 : ∀ j, j + 0 ≤ 3*q-5+0 → R (6*q-5 - 2*(0)) (6*q-5 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g7_2 : ∀ j, j + 0 < 3*q-5 → R (6*q+1 + 2*(j+0)) (6*q+1 + 2*(j+1)) := by
    intro j hj
    have w0 : R (6*q+1 + 2*(j+0)) (6*q-7 - 2*(j+0)) := cst (e7_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q-7 - 2*(j+0)) (6*q+1 + 2*(j+1)) := cst (e6_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G7_2_0 : ∀ j, j + 0 ≤ 3*q-5+0 → R (6*q+1 + 2*(0)) (6*q+1 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (20*q+2) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l21 q (by omega)).1 : R (2) (20*q+2))
  have n2 : R 2 (10*q-2) := tr n0 (hR.symm (cst (st (10*q-2) (by unfold dom; omega)) rfl (l26 q (by omega)).1 : R (10*q-2) (2)))
  have n3 : R 2 (4) := tr n1 (cst (st (20*q+2) (by unfold dom; omega)) rfl (l20 q (by omega)).2.2 : R (20*q+2) (4))
  have n4 : R 2 (20*q-2) := tr n2 (hR.symm (cst (st (20*q-2) (by unfold dom; omega)) rfl (l23 q (by omega)).1 : R (20*q-2) (10*q-2)))
  have n5 : R 2 (12*q+4) := tr n3 (cst (st (4) (by unfold dom; omega)) rfl (l18 q (by omega)).1 : R (4) (12*q+4))
  have n6 : R 2 (24*q-4) := tr n4 (hR.symm (cst (st (24*q-4) (by unfold dom; omega)) rfl (l20 q (by omega)).2.1 : R (24*q-4) (20*q-2)))
  have n7 : R 2 (20*q+4) := tr n5 (cst (st (12*q+4) (by unfold dom; omega)) rfl (l24 q (by omega)).2.2 : R (12*q+4) (20*q+4))
  have n8 : R 2 (12*q) := tr n6 (hR.symm (cst (st (12*q) (by unfold dom; omega)) rfl (l18 q (by omega)).2.1 : R (12*q) (24*q-4)))
  have n9 : R 2 (6*q) := tr n7 (cst (st (20*q+4) (by unfold dom; omega)) rfl (l19 q (by omega)).1 : R (20*q+4) (6*q))
  have n10 : R 2 (12*q-4) := tr n8 (hR.symm (cst (st (12*q-4) (by unfold dom; omega)) rfl (l18 q (by omega)).2.2 : R (12*q-4) (12*q)))
  have n11 : R 2 (12*q+2) := tr n9 (cst (st (6*q) (by unfold dom; omega)) rfl (l25 q (by omega)).1 : R (6*q) (12*q+2))
  have n12 : R 2 (8*q) := tr n10 (hR.symm (cst (st (8*q) (by unfold dom; omega)) rfl (l24 q (by omega)).1 : R (8*q) (12*q-4)))
  have n13 : R 2 (16*q+2) := tr n11 (cst (st (12*q+2) (by unfold dom; omega)) rfl (l22 q (by omega)).1 : R (12*q+2) (16*q+2))
  have n14 : R 2 (20*q+6) := tr n12 (hR.symm (cst (e2_0 (q-3) (by omega)) (by omega) (by omega) : R (20*q+6) (8*q)))
  have n15 : R 2 (18*q-4) := tr n13 (hR.symm (cst (G0_2_0 ((q-3)/2) (by omega)) (by omega) (by omega) : R (18*q-4) (16*q+2)))
  have n16 : R 2 (20*q-4) := tr n13 (cst (e0_2 (q-3) (by omega)) (by omega) (by omega) : R (16*q+2) (20*q-4))
  have n17 : R 2 (24*q-6) := tr n14 (hR.symm (cst (G2_0_0 ((q-3)/2) (by omega)) (by omega) (by omega) : R (24*q-6) (20*q+6)))
  have n18 : R 2 (4*q+4) := tr n14 (hR.symm (cst (e0_1 (q-3) (by omega)) (by omega) (by omega) : R (4*q+4) (20*q+6)))
  have n19 : R 2 (18*q+2) := tr n15 (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (18*q-4) (18*q+2))
  have n20 : R 2 (24*q-8) := tr n15 (hR.symm (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (24*q-8) (18*q-4)))
  have n21 : R 2 (18*q+6) := tr n16 (hR.symm (cst (G1_2_1 ((q-5)/2) (by omega)) (by omega) (by omega) : R (18*q+6) (20*q-4)))
  have n22 : R 2 (6*q-2) := tr n17 (hR.symm (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (6*q-2) (24*q-6)))
  have n23 : R 2 (10*q-6) := tr n17 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (24*q-6) (10*q-6))
  have n24 : R 2 (8*q-4) := tr n18 (hR.symm (cst (e1_0 (q-4) (by omega)) (by omega) (by omega) : R (8*q-4) (4*q+4)))
  have n25 : R 2 (6*q-3) := tr n19 (cst (st (18*q+2) (by unfold dom; omega)) rfl (l16 q (by omega)).2.1 : R (18*q+2) (6*q-3))
  have n26 : R 2 (14*q-2) := tr n20 (hR.symm (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (14*q-2) (24*q-8)))
  have n27 : R 2 (12) := tr n21 (cst (e1_2 (1) (by omega)) (by omega) (by omega) : R (18*q+6) (12))
  have n28 : R 2 (12*q-5) := tr n22 (hR.symm (cst (st (12*q-5) (by unfold dom; omega)) rfl (l16 q (by omega)).2.2 : R (12*q-5) (6*q-2)))
  have n29 : R 2 (10*q+2) := tr n23 (cst (e3_0 (0) (by omega)) (by omega) (by omega) : R (10*q-6) (10*q+2))
  have n30 : R 2 (6*q+6) := tr n24 (hR.symm (cst (G1_0_1 ((q-5)/2) (by omega)) (by omega) (by omega) : R (6*q+6) (8*q-4)))
  have n31 : R 2 (24*q+4) := tr n25 (cst (st (6*q-3) (by unfold dom; omega)) rfl (l36 q (by omega)).1 : R (6*q-3) (24*q+4))
  have n32 : R 2 (14*q+8) := tr n26 (hR.symm (cst (e2_2 (1) (by omega)) (by omega) (by omega) : R (14*q+8) (14*q-2)))
  have n33 : R 2 (24*q-9) := tr n28 (hR.symm (cst (st (24*q-9) (by unfold dom; omega)) rfl (l13 q (by omega)).2.2 : R (24*q-9) (12*q-5)))
  have n34 : R 2 (10) := tr n29 (cst (e2_1 (1) (by omega)) (by omega) (by omega) : R (10*q+2) (10))
  have n35 : R 2 (6*q-1) := tr n31 (cst (st (24*q+4) (by unfold dom; omega)) rfl (l35 q (by omega)).2 : R (24*q+4) (6*q-1))
  have n36 : R 2 (12*q+3) := tr n33 (hR.symm (cst (e4_2 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q+3) (24*q-9)))
  have n37 : R 2 (24*q+5) := tr n35 (cst (st (6*q-1) (by unfold dom; omega)) rfl (l38 q (by omega)).1 : R (6*q-1) (24*q+5))
  have n38 : R 2 (18*q-5) := tr n36 (hR.symm (cst (G4_2_0 (3*q-4) (by omega)) (by omega) (by omega) : R (18*q-5) (12*q+3)))
  have n39 : R 2 (18*q-3) := tr n37 (cst (st (24*q+5) (by unfold dom; omega)) rfl (l37 q (by omega)).2 : R (24*q+5) (18*q-3))
  have n40 : R 2 (18*q-1) := tr n38 (cst (e4_2 (0) (by omega)) (by omega) (by omega) : R (18*q-5) (18*q-1))
  have n41 : R 2 (18*q-2) := tr n38 (hR.symm (cst (st (18*q-2) (by unfold dom; omega)) rfl (l15 q (by omega)).2.1 : R (18*q-2) (18*q-5)))
  have n42 : R 2 (6*q-5) := tr n39 (cst (st (18*q-3) (by unfold dom; omega)) rfl (l14 q (by omega)).2.2 : R (18*q-3) (6*q-5))
  have n43 : R 2 (12*q-2) := tr n41 (hR.symm (cst (st (12*q-2) (by unfold dom; omega)) rfl (l25 q (by omega)).2.2 : R (12*q-2) (18*q-2)))
  have n44 : R 2 (5) := tr n42 (cst (G6_2_0 (3*q-5) (by omega)) (by omega) (by omega) : R (6*q-5) (5))
  have n45 : R 2 (6*q+1) := tr n42 (cst (e6_2 (0) (by omega)) (by omega) (by omega) : R (6*q-5) (6*q+1))
  have n46 : R 2 (4*q) := tr n43 (hR.symm (cst (st (4*q) (by unfold dom; omega)) rfl (l22 q (by omega)).2.1 : R (4*q) (12*q-2)))
  have n47 : R 2 (12*q-9) := tr n44 (cst (e6_2 (3*q-5) (by omega)) (by omega) (by omega) : R (5) (12*q-9))
  have n48 : R 2 (4*q-2) := tr n46 (hR.symm (cst (st (4*q-2) (by unfold dom; omega)) rfl (l21 q (by omega)).2.2 : R (4*q-2) (4*q)))
  have n49 : R 2 (3) := tr n47 (cst (e7_2 (3*q-5) (by omega)) (by omega) (by omega) : R (12*q-9) (3))
  have n50 : R 2 (4*q+2) := tr n48 (hR.symm (cst (st (4*q+2) (by unfold dom; omega)) rfl (l20 q (by omega)).1 : R (4*q+2) (4*q-2)))
  have n51 : R 2 (12*q-7) := tr n49 (cst (st (3) (by unfold dom; omega)) rfl (l8 q (by omega)).2.2 : R (3) (12*q-7))
  have n52 : R 2 (14*q) := tr n50 (hR.symm (cst (st (14*q) (by unfold dom; omega)) rfl (l23 q (by omega)).2.1 : R (14*q) (4*q+2)))
  have n53 : R 2 (24*q) := tr n51 (cst (st (12*q-7) (by unfold dom; omega)) rfl (l28 q (by omega)).1 : R (12*q-7) (24*q))
  have n54 : R 2 (14*q+6) := tr n52 (hR.symm (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (14*q+6) (14*q)))
  have n55 : R 2 (24*q-5) := tr n53 (cst (st (24*q) (by unfold dom; omega)) rfl (l27 q (by omega)).2 : R (24*q) (24*q-5))
  have n56 : R 2 (16*q) := tr n54 (cst (G2_2_0 ((q-3)/2) (by omega)) (by omega) (by omega) : R (14*q+6) (16*q))
  have n57 : R 2 (8) := tr n54 (hR.symm (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (8) (14*q+6)))
  have n58 : R 2 (24*q+1) := tr n55 (cst (st (24*q-5) (by unfold dom; omega)) rfl (l30 q (by omega)).1 : R (24*q-5) (24*q+1))
  have n59 : R 2 (4*q-4) := tr n56 (hR.symm (cst (st (4*q-4) (by unfold dom; omega)) rfl (l24 q (by omega)).2.1 : R (4*q-4) (16*q)))
  have n60 : R 2 (12*q+6) := tr n56 (cst (e2_2 (q-3) (by omega)) (by omega) (by omega) : R (16*q) (12*q+6))
  have n61 : R 2 (18*q+4) := tr n57 (hR.symm (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (18*q+4) (8)))
  have n62 : R 2 (12*q-3) := tr n58 (cst (st (24*q+1) (by unfold dom; omega)) rfl (l29 q (by omega)).2 : R (24*q+1) (12*q-3))
  have n63 : R 2 (10*q-4) := tr n59 (hR.symm (cst (st (10*q-4) (by unfold dom; omega)) rfl (l19 q (by omega)).2.1 : R (10*q-4) (4*q-4)))
  have n64 : R 2 (14*q-4) := tr n60 (hR.symm (cst (G3_2_1 ((q-5)/2) (by omega)) (by omega) (by omega) : R (14*q-4) (12*q+6)))
  have n65 : R 2 (18*q-6) := tr n61 (hR.symm (cst (e0_2 (1) (by omega)) (by omega) (by omega) : R (18*q-6) (18*q+4)))
  have n66 : R 2 (24*q-7) := tr n62 (cst (st (12*q-3) (by unfold dom; omega)) rfl (l10 q (by omega)).2.1 : R (12*q-3) (24*q-7))
  have n67 : R 2 (24*q-2) := tr n63 (hR.symm (cst (st (24*q-2) (by unfold dom; omega)) rfl (l26 q (by omega)).2.2 : R (24*q-2) (10*q-4)))
  have n68 : R 2 (24*q-12) := tr n64 (cst (e3_2 (1) (by omega)) (by omega) (by omega) : R (14*q-4) (24*q-12))
  have n69 : R 2 (12*q+1) := tr n66 (cst (st (24*q-7) (by unfold dom; omega)) rfl (l12 q (by omega)).2.1 : R (24*q-7) (12*q+1))
  have n70 : R 2 (20*q) := tr n67 (hR.symm (cst (st (20*q) (by unfold dom; omega)) rfl (l21 q (by omega)).2.1 : R (20*q) (24*q-2)))
  have n71 : R 2 (24*q+2) := tr n69 (cst (st (12*q+1) (by unfold dom; omega)) rfl (l32 q (by omega)).1 : R (12*q+1) (24*q+2))
  have n72 : R 2 (8*q-2) := tr n70 (hR.symm (cst (st (8*q-2) (by unfold dom; omega)) rfl (l22 q (by omega)).2.2 : R (8*q-2) (20*q)))
  have n73 : R 2 (12*q-1) := tr n71 (cst (st (24*q+2) (by unfold dom; omega)) rfl (l31 q (by omega)).2 : R (24*q+2) (12*q-1))
  have n74 : R 2 (4*q-6) := tr n72 (hR.symm (cst (e0_0 (q-3) (by omega)) (by omega) (by omega) : R (4*q-6) (8*q-2)))
  have n75 : R 2 (24*q+3) := tr n73 (cst (st (12*q-1) (by unfold dom; omega)) rfl (l34 q (by omega)).1 : R (12*q-1) (24*q+3))
  have n76 : R 2 (6) := tr n74 (hR.symm (cst (G0_0_0 ((q-3)/2) (by omega)) (by omega) (by omega) : R (6) (4*q-6)))
  have n77 : R 2 (12*q-6) := tr n74 (hR.symm (cst (e2_1 (q-3) (by omega)) (by omega) (by omega) : R (12*q-6) (4*q-6)))
  have n78 : R 2 (24*q-3) := tr n75 (cst (st (24*q+3) (by unfold dom; omega)) rfl (l33 q (by omega)).2 : R (24*q+3) (24*q-3))
  have n79 : R 2 (6*q+4) := tr n76 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (6) (6*q+4))
  have n80 : R 2 (10*q) := tr n76 (hR.symm (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (10*q) (6)))
  have n81 : R 2 (8*q+2) := tr n77 (hR.symm (cst (e3_0 (q-4) (by omega)) (by omega) (by omega) : R (8*q+2) (12*q-6)))
  have n82 : R 2 (6*q+2) := tr n78 (cst (st (24*q-3) (by unfold dom; omega)) rfl (l15 q (by omega)).2.2 : R (24*q-3) (6*q+2))
  have n83 : R 2 (6*q-4) := tr n79 (cst (e1_0 (0) (by omega)) (by omega) (by omega) : R (6*q+4) (6*q-4))
  have n84 : R 2 (14*q+2) := tr n80 (hR.symm (cst (st (14*q+2) (by unfold dom; omega)) rfl (l23 q (by omega)).2.2 : R (14*q+2) (10*q)))
  have n85 : R 2 (10*q-8) := tr n81 (hR.symm (cst (G3_0_1 ((q-5)/2) (by omega)) (by omega) (by omega) : R (10*q-8) (8*q+2)))
  have n86 : R 2 (18*q) := tr n82 (cst (st (6*q+2) (by unfold dom; omega)) rfl (l25 q (by omega)).2.1 : R (6*q+2) (18*q))
  have n87 : R 2 (24*q-10) := tr n83 (cst (e0_1 (1) (by omega)) (by omega) (by omega) : R (6*q-4) (24*q-10))
  have n88 : R 2 (14*q+4) := tr n84 (hR.symm (cst (st (14*q+4) (by unfold dom; omega)) rfl (l26 q (by omega)).2.1 : R (14*q+4) (14*q+2)))
  have A0_0 : ∀ j, j < q-2 → R 2 (6 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n76 (cst (G0_0_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n34 (cst (G0_0_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A0_1 : ∀ j, j < q-2 → R 2 (6*q-2 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n22 (cst (G0_1_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n83 (cst (G0_1_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A0_2 : ∀ j, j < q-2 → R 2 (18*q-4 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n15 (cst (G0_2_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n65 (cst (G0_2_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < q-3 → R 2 (6*q+4 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n79 (cst (G1_0_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n30 (cst (G1_0_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < q-3 → R 2 (24*q-8 - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n20 (cst (G1_1_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n68 (cst (G1_1_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A1_2 : ∀ j, j < q-3 → R 2 (18*q+4 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n61 (cst (G1_2_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n21 (cst (G1_2_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < q-2 → R 2 (24*q-6 - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n17 (cst (G2_0_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n87 (cst (G2_0_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < q-2 → R 2 (10*q + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n80 (cst (G2_1_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n29 (cst (G2_1_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A2_2 : ∀ j, j < q-2 → R 2 (14*q+6 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n54 (cst (G2_2_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n32 (cst (G2_2_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A3_0 : ∀ j, j < q-3 → R 2 (10*q-6 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n23 (cst (G3_0_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n85 (cst (G3_0_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A3_1 : ∀ j, j < q-3 → R 2 (8 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n57 (cst (G3_1_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n27 (cst (G3_1_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A3_2 : ∀ j, j < q-3 → R 2 (14*q-2 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) by omega) with e
    · rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e | e
      · exact tr n26 (cst (G3_2_0 ((j-0)/2) (by omega)) (by omega) (by omega))
      · exact tr n64 (cst (G3_2_1 ((j-1)/2) (by omega)) (by omega) (by omega))
  have A4_2 : ∀ j, j < 3*q-3 → R 2 (18*q-5 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) by omega) with e
    · exact tr n38 (cst (G4_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A5_2 : ∀ j, j < 3*q-4 → R 2 (18*q-1 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n40 (cst (G5_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A6_2 : ∀ j, j < 3*q-4 → R 2 (6*q-5 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n42 (cst (G6_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A7_2 : ∀ j, j < 3*q-4 → R 2 (6*q+1 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n45 (cst (G7_2_0 (j-0) (by omega)) (by omega) (by omega))
  exact cov1 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2 A4_2 A5_2 A6_2 A7_2
    n49 n62 n66 n33 n39 n41 n78 n19 n28 n3 n8 n10 n7 n63 n86 n50 n6 n1 n0 n70 n48 n11 n46 n72 n4 n52 n84 n12 n59 n5 n9 n82 n43 n2 n88 n67 n53 n51 n58 n55 n71 n69 n75 n73 n31 n25 n37 n35
theorem conn1 (q : ℕ) (hq : 7 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q) x → R x (ph q 1 x)) :
    ∀ y, dom (24*q) y → R 2 y := by
  rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
  · exact conn1e q hq c R hR st
  · exact conn1o q hq c R hR st

end C6.A
end

section
open Equiv
namespace C6.A
open C7

lemma apx (q : ℕ) (hq : 7 ≤ q) : ∀ j < 6, ∀ p < 2, 2 ≤ D q j p ∧ D q j p + 2 ≤ 24*q ∧ D q j p % 2 = 1 ∧
    ph q ((p + D q j p) % 2) (24*q + j) = 24*q - D q j p := by
  intro j hj p hp
  interval_cases j <;> interval_cases p
  · have e : D q 0 0 = 5 := by unfold D; simp
    rw [e, show (0 + (5)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l27 q (by omega)).2.trans (by omega)
  · have e : D q 0 1 = 12*q-7 := by unfold D; simp
    rw [e, show (1 + (12*q-7)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l28 q (by omega)).2.trans (by omega)
  · have e : D q 1 0 = 12*q+3 := by unfold D; simp
    rw [e, show (0 + (12*q+3)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l29 q (by omega)).2.trans (by omega)
  · have e : D q 1 1 = 24*q-5 := by unfold D; simp
    rw [e, show (1 + (24*q-5)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l30 q (by omega)).2.trans (by omega)
  · have e : D q 2 0 = 12*q+1 := by unfold D; simp
    rw [e, show (0 + (12*q+1)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l31 q (by omega)).2.trans (by omega)
  · have e : D q 2 1 = 12*q+1 := by unfold D; simp
    rw [e, show (1 + (12*q+1)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l32 q (by omega)).2.trans (by omega)
  · have e : D q 3 0 = 3 := by unfold D; simp
    rw [e, show (0 + (3)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l33 q (by omega)).2.trans (by omega)
  · have e : D q 3 1 = 12*q-1 := by unfold D; simp
    rw [e, show (1 + (12*q-1)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l34 q (by omega)).2.trans (by omega)
  · have e : D q 4 0 = 18*q+1 := by unfold D; simp
    rw [e, show (0 + (18*q+1)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l35 q (by omega)).2.trans (by omega)
  · have e : D q 4 1 = 6*q-3 := by unfold D; simp
    rw [e, show (1 + (6*q-3)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l36 q (by omega)).2.trans (by omega)
  · have e : D q 5 0 = 6*q+3 := by unfold D; simp
    rw [e, show (0 + (6*q+3)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l37 q (by omega)).2.trans (by omega)
  · have e : D q 5 1 = 6*q-1 := by unfold D; simp
    rw [e, show (1 + (6*q-1)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l38 q (by omega)).2.trans (by omega)

lemma sums (q : ℕ) (hq : 7 ≤ q) : ∀ j < 6, Nat.gcd (D q j 0 + D q j 1) (24*q) = 2 := by
  intro j hj
  interval_cases j
  · have e : D q 0 0 + D q 0 1 = 12*q-2 := by unfold D; simp; omega
    rw [e]; exact gcd_two 2 1 4 (by omega) (by omega) (by omega)
  · have e : D q 1 0 + D q 1 1 = 36*q-2 := by unfold D; simp; omega
    rw [e]; exact gcd_two 2 3 4 (by omega) (by omega) (by omega)
  · have e : D q 2 0 + D q 2 1 = 24*q+2 := by unfold D; simp; omega
    rw [e]; exact gcd_two 1 1 2 (by omega) (by omega) (by omega)
  · have e : D q 3 0 + D q 3 1 = 12*q+2 := by unfold D; simp; omega
    rw [e]; exact gcd_two 2 1 4 (by omega) (by omega) (by omega)
  · have e : D q 4 0 + D q 4 1 = 24*q-2 := by unfold D; simp; omega
    rw [e]; exact gcd_two 1 1 2 (by omega) (by omega) (by omega)
  · have e : D q 5 0 + D q 5 1 = 12*q+2 := by unfold D; simp; omega
    rw [e]; exact gcd_two 2 1 4 (by omega) (by omega) (by omega)

theorem bas (q : ℕ) (hq : 7 ≤ q) : Bas (24*q) (ph q) (D q) where
  ev := by omega
  big := by omega
  z := by
    intro p x hx
    unfold ph; split_ifs
    · exact z0 q (by omega) x hx
    · exact z1 q (by omega) x hx
  F := by
    intro p hp x hx
    interval_cases p
    · exact facts0 q hq x hx
    · exact facts1 q hq x hx
  A := apx q hq
  S := sums q hq
  C := by
    intro p hp R hR st x y hx hy
    interval_cases p
    · exact hR.trans (hR.symm (conn0 q hq R hR st x hx)) (conn0 q hq R hR st y hy)
    · exact hR.trans (hR.symm (conn1 q hq R hR st x hx)) (conn1 q hq R hR st y hy)

end C6.A
end

section
open Equiv
namespace C6.A
open C7

set_option maxHeartbeats 4000000 in
theorem connH0 (q : ℕ) (hq : 7 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q) x → x ≠ 24*q+1 → x ≠ 24*q+3 → x ≠ 24*q+5 → R x (ph q 0 x)) (a0 : R (24*q+1) (12*q+1)) (a1 : R (24*q+3) (18*q+1)) (a2 : R (24*q+5) (5)) :
    ∀ y, dom (24*q) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e4_0 : ∀ j, j < 3*q-3 → R (4 + 4*j) (6*q+5 + 2*j) := by
    intro j hj
    exact cst (st (4 + 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega) (j) hj).1
  have e4_1 : ∀ j, j < 3*q-3 → R (6*q+1 - 2*j) (24*q-4 - 4*j) := by
    intro j hj
    exact cst (st (6*q+1 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega) (j) hj).2.1
  have e5_0 : ∀ j, j < 3*q-4 → R (24*q-6 - 4*j) (6*q+1 - 2*j) := by
    intro j hj
    exact cst (st (24*q-6 - 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l5 q (by omega) (j) hj).1
  have e5_1 : ∀ j, j < 3*q-4 → R (6*q+7 + 2*j) (6 + 4*j) := by
    intro j hj
    exact cst (st (6*q+7 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l5 q (by omega) (j) hj).2.1
  have e6_0 : ∀ j, j < 3*q-4 → R (6 + 4*j) (18*q+5 + 2*j) := by
    intro j hj
    exact cst (st (6 + 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega) (j) hj).1
  have e6_1 : ∀ j, j < 3*q-4 → R (18*q-1 - 2*j) (24*q-6 - 4*j) := by
    intro j hj
    exact cst (st (18*q-1 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega) (j) hj).2.1
  have e7_0 : ∀ j, j < 3*q-4 → R (24*q-8 - 4*j) (18*q-1 - 2*j) := by
    intro j hj
    exact cst (st (24*q-8 - 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega) (j) hj).1
  have e7_1 : ∀ j, j < 3*q-4 → R (18*q+7 + 2*j) (8 + 4*j) := by
    intro j hj
    exact cst (st (18*q+7 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega) (j) hj).2.1
  have g4_0 : ∀ j, j + 2 < 3*q-3 → R (4 + 4*(j+2)) (4 + 4*(j+1)) := by
    intro j hj
    have w0 : R (4 + 4*(j+2)) (6*q+5 + 2*(j+2)) := cst (e4_0 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+5 + 2*(j+2)) (6 + 4*(j+1)) := cst (e5_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6 + 4*(j+1)) (18*q+5 + 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+5 + 2*(j+1)) (8 + 4*(j+0)) := cst (e7_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G4_0_0 : ∀ j, j + 2 ≤ 3*q-3+0 → R (4 + 4*(1)) (4 + 4*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g4_1 : ∀ j, j + 1 < 3*q-3 → R (6*q+1 - 2*(j+1)) (6*q+1 - 2*(j+0)) := by
    intro j hj
    have w0 : R (6*q+1 - 2*(j+1)) (24*q-4 - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-4 - 4*(j+1)) (18*q-1 - 2*(j+0)) := cst (e7_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (18*q-1 - 2*(j+0)) (24*q-6 - 4*(j+0)) := cst (e6_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-6 - 4*(j+0)) (6*q+1 - 2*(j+0)) := cst (e5_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G4_1_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (6*q+1 - 2*(0)) (6*q+1 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g5_0 : ∀ j, j + 1 < 3*q-4 → R (24*q-6 - 4*(j+1)) (24*q-6 - 4*(j+0)) := by
    intro j hj
    have w0 : R (24*q-6 - 4*(j+1)) (6*q+1 - 2*(j+1)) := cst (e5_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+1 - 2*(j+1)) (24*q-4 - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-4 - 4*(j+1)) (18*q-1 - 2*(j+0)) := cst (e7_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (18*q-1 - 2*(j+0)) (24*q-6 - 4*(j+0)) := cst (e6_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G5_0_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (24*q-6 - 4*(0)) (24*q-6 - 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g5_1 : ∀ j, j + 1 < 3*q-4 → R (6*q+7 + 2*(j+1)) (6*q+7 + 2*(j+0)) := by
    intro j hj
    have w0 : R (6*q+7 + 2*(j+1)) (6 + 4*(j+1)) := cst (e5_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6 + 4*(j+1)) (18*q+5 + 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+5 + 2*(j+1)) (8 + 4*(j+0)) := cst (e7_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (8 + 4*(j+0)) (6*q+5 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G5_1_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (6*q+7 + 2*(0)) (6*q+7 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g6_0 : ∀ j, j + 1 < 3*q-4 → R (6 + 4*(j+1)) (6 + 4*(j+0)) := by
    intro j hj
    have w0 : R (6 + 4*(j+1)) (18*q+5 + 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+5 + 2*(j+1)) (8 + 4*(j+0)) := cst (e7_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (8 + 4*(j+0)) (6*q+5 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+5 + 2*(j+1)) (6 + 4*(j+0)) := cst (e5_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G6_0_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (6 + 4*(0)) (6 + 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g6_1 : ∀ j, j + 1 < 3*q-4 → R (18*q-1 - 2*(j+1)) (18*q-1 - 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q-1 - 2*(j+1)) (24*q-6 - 4*(j+1)) := cst (e6_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-6 - 4*(j+1)) (6*q+1 - 2*(j+1)) := cst (e5_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+1 - 2*(j+1)) (24*q-4 - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-4 - 4*(j+1)) (18*q-1 - 2*(j+0)) := cst (e7_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G6_1_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (18*q-1 - 2*(0)) (18*q-1 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g7_0 : ∀ j, j + 1 < 3*q-4 → R (24*q-8 - 4*(j+1)) (24*q-8 - 4*(j+0)) := by
    intro j hj
    have w0 : R (24*q-8 - 4*(j+1)) (18*q-1 - 2*(j+1)) := cst (e7_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q-1 - 2*(j+1)) (24*q-6 - 4*(j+1)) := cst (e6_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-6 - 4*(j+1)) (6*q+1 - 2*(j+1)) := cst (e5_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+1 - 2*(j+1)) (24*q-4 - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G7_0_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (24*q-8 - 4*(0)) (24*q-8 - 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g7_1 : ∀ j, j + 1 < 3*q-4 → R (18*q+7 + 2*(j+1)) (18*q+7 + 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q+7 + 2*(j+1)) (8 + 4*(j+1)) := cst (e7_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (8 + 4*(j+1)) (6*q+5 + 2*(j+2)) := cst (e4_0 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+5 + 2*(j+2)) (6 + 4*(j+1)) := cst (e5_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6 + 4*(j+1)) (18*q+5 + 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G7_1_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (18*q+7 + 2*(0)) (18*q+7 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (12*q+8) := tr n0 (cst (st (2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).1 : R (2) (12*q+8))
  have n2 : R 2 (12*q) := tr n0 (hR.symm (cst (st (12*q) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).2.1 : R (12*q) (2)))
  have n3 : R 2 (7) := tr n1 (cst (st (12*q+8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).2.2 : R (12*q+8) (7))
  have n4 : R 2 (12*q+2) := tr n2 (hR.symm (cst (st (12*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).2.2 : R (12*q+2) (12*q)))
  have n5 : R 2 (12*q+4) := tr n3 (cst (st (7) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).1 : R (7) (12*q+4))
  have n6 : R 2 (18*q+5) := tr n4 (hR.symm (cst (st (18*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).2.1 : R (18*q+5) (12*q+2)))
  have n7 : R 2 (9) := tr n5 (cst (st (12*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l13 q (by omega)).1 : R (12*q+4) (9))
  have n8 : R 2 (6) := tr n6 (hR.symm (cst (e6_0 (0) (by omega)) (by omega) (by omega) : R (6) (18*q+5)))
  have n9 : R 2 (6*q+1) := tr n7 (hR.symm (cst (G4_1_0 (3*q-4) (by omega)) (by omega) (by omega) : R (6*q+1) (9)))
  have n10 : R 2 (12*q+12) := tr n7 (cst (e4_1 (3*q-4) (by omega)) (by omega) (by omega) : R (9) (12*q+12))
  have n11 : R 2 (12*q-14) := tr n8 (cst (G6_0_0 (3*q-5) (by omega)) (by omega) (by omega) : R (6) (12*q-14))
  have n12 : R 2 (6*q+7) := tr n8 (hR.symm (cst (e5_1 (0) (by omega)) (by omega) (by omega) : R (6*q+7) (6)))
  have n13 : R 2 (24*q-4) := tr n9 (cst (e4_1 (0) (by omega)) (by omega) (by omega) : R (6*q+1) (24*q-4))
  have n14 : R 2 (24*q-6) := tr n9 (hR.symm (cst (e5_0 (0) (by omega)) (by omega) (by omega) : R (24*q-6) (6*q+1)))
  have n15 : R 2 (24*q-8) := tr n10 (hR.symm (cst (G7_0_0 (3*q-5) (by omega)) (by omega) (by omega) : R (24*q-8) (12*q+12)))
  have n16 : R 2 (12*q-3) := tr n11 (hR.symm (cst (e5_1 (3*q-5) (by omega)) (by omega) (by omega) : R (12*q-3) (12*q-14)))
  have n17 : R 2 (8) := tr n12 (hR.symm (cst (e4_0 (1) (by omega)) (by omega) (by omega) : R (8) (6*q+7)))
  have n18 : R 2 (12*q+6) := tr n13 (cst (st (24*q-4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l17 q (by omega)).2.1 : R (24*q-4) (12*q+6))
  have n19 : R 2 (18*q-1) := tr n14 (hR.symm (cst (e6_1 (0) (by omega)) (by omega) (by omega) : R (18*q-1) (24*q-6)))
  have n20 : R 2 (12*q-12) := tr n16 (hR.symm (cst (e4_0 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q-12) (12*q-3)))
  have n21 : R 2 (18*q+7) := tr n17 (hR.symm (cst (e7_1 (0) (by omega)) (by omega) (by omega) : R (18*q+7) (8)))
  have n22 : R 2 (24*q-2) := tr n18 (cst (st (12*q+6) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).2.1 : R (12*q+6) (24*q-2))
  have n23 : R 2 (24*q-3) := tr n20 (hR.symm (cst (e7_1 (3*q-5) (by omega)) (by omega) (by omega) : R (24*q-3) (12*q-12)))
  have n24 : R 2 (12*q-2) := tr n22 (cst (st (24*q-2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).1 : R (24*q-2) (12*q-2))
  have n25 : R 2 (12*q-10) := tr n23 (hR.symm (cst (st (12*q-10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l8 q (by omega)).1 : R (12*q-10) (24*q-3)))
  have n26 : R 2 (6*q+3) := tr n24 (cst (st (12*q-2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).1 : R (12*q-2) (6*q+3))
  have n27 : R 2 (12*q-6) := tr n25 (hR.symm (cst (st (12*q-6) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l17 q (by omega)).1 : R (12*q-6) (12*q-10)))
  have n28 : R 2 (24*q+5) := tr n26 (cst (st (6*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l37 q (by omega)).1 : R (6*q+3) (24*q+5))
  have n29 : R 2 (12*q-8) := tr n27 (hR.symm (cst (st (12*q-8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).2.2 : R (12*q-8) (12*q-6)))
  have n30 : R 2 (5) := tr n28 (a2 : R (24*q+5) (5))
  have n31 : R 2 (12*q-1) := tr n29 (hR.symm (cst (st (12*q-1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).1 : R (12*q-1) (12*q-8)))
  have n32 : R 2 (24*q) := tr n30 (cst (st (5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l27 q (by omega)).1 : R (5) (24*q))
  have n33 : R 2 (24*q+2) := tr n31 (hR.symm (cst (st (24*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l32 q (by omega)).2 : R (24*q+2) (12*q-1)))
  have n34 : R 2 (12*q+7) := tr n32 (cst (st (24*q) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l28 q (by omega)).2 : R (24*q) (12*q+7))
  have n35 : R 2 (12*q+1) := tr n33 (hR.symm (cst (st (12*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l31 q (by omega)).1 : R (12*q+1) (24*q+2)))
  have n36 : R 2 (12*q+10) := tr n34 (cst (st (12*q+7) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l8 q (by omega)).2.1 : R (12*q+7) (12*q+10))
  have n37 : R 2 (24*q+1) := tr n35 (hR.symm (a0 : R (24*q+1) (12*q+1)))
  have n38 : R 2 (4) := tr n36 (cst (st (12*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l17 q (by omega)).2.2 : R (12*q+10) (4))
  have n39 : R 2 (12*q+3) := tr n37 (hR.symm (cst (st (12*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l29 q (by omega)).1 : R (12*q+3) (24*q+1)))
  have n40 : R 2 (6*q+5) := tr n38 (cst (e4_0 (0) (by omega)) (by omega) (by omega) : R (4) (6*q+5))
  have n41 : R 2 (12*q-4) := tr n39 (hR.symm (cst (st (12*q-4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).2.2 : R (12*q-4) (12*q+3)))
  have n42 : R 2 (3) := tr n40 (cst (st (6*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l15 q (by omega)).1 : R (6*q+5) (3))
  have n43 : R 2 (12*q+5) := tr n41 (hR.symm (cst (st (12*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l13 q (by omega)).2.1 : R (12*q+5) (12*q-4)))
  have n44 : R 2 (24*q+3) := tr n42 (cst (st (3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l33 q (by omega)).1 : R (3) (24*q+3))
  have n45 : R 2 (18*q+3) := tr n43 (hR.symm (cst (st (18*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l16 q (by omega)).1 : R (18*q+3) (12*q+5)))
  have n46 : R 2 (18*q+1) := tr n44 (a1 : R (24*q+3) (18*q+1))
  have n47 : R 2 (24*q+4) := tr n45 (hR.symm (cst (st (24*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l36 q (by omega)).2 : R (24*q+4) (18*q+3)))
  have A4_0 : ∀ j, j < 3*q-3 → R 2 (4 + 4*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-4) ∨ j = 0 by omega) with e | e
    · exact tr n17 (cst (G4_0_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n38 rfl (by omega)
  have A4_1 : ∀ j, j < 3*q-3 → R 2 (6*q+1 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) by omega) with e
    · exact tr n9 (cst (G4_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A5_0 : ∀ j, j < 3*q-4 → R 2 (24*q-6 - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n14 (cst (G5_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A5_1 : ∀ j, j < 3*q-4 → R 2 (6*q+7 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n12 (cst (G5_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A6_0 : ∀ j, j < 3*q-4 → R 2 (6 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n8 (cst (G6_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A6_1 : ∀ j, j < 3*q-4 → R 2 (18*q-1 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n19 (cst (G6_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A7_0 : ∀ j, j < 3*q-4 → R 2 (24*q-8 - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n15 (cst (G7_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A7_1 : ∀ j, j < 3*q-4 → R 2 (18*q+7 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n21 (cst (G7_1_0 (j-0) (by omega)) (by omega) (by omega))
  exact cov0 q hq (fun y => R 2 y) A4_0 A4_1 A5_0 A5_1 A6_0 A6_1 A7_0 A7_1
    n25 n34 n0 n18 n29 n3 n41 n22 n2 n4 n31 n1 n5 n43 n24 n6 n40 n45 n27 n13 n36 n30 n32 n39 n37 n35 n33 n42 n44 n46 n47 n26 n28

end C6.A
end

section
open Equiv
namespace C6.A
open C7

set_option maxHeartbeats 4000000 in
theorem connH1 (q : ℕ) (hq : 7 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q) x → x ≠ 24*q → x ≠ 24*q+3 → x ≠ 24*q+5 → R x (ph q 0 x)) (a0 : R (24*q) (12*q+1)) (a1 : R (24*q+3) (18*q+1)) (a2 : R (24*q+5) (12*q+7)) :
    ∀ y, dom (24*q) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e4_0 : ∀ j, j < 3*q-3 → R (4 + 4*j) (6*q+5 + 2*j) := by
    intro j hj
    exact cst (st (4 + 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega) (j) hj).1
  have e4_1 : ∀ j, j < 3*q-3 → R (6*q+1 - 2*j) (24*q-4 - 4*j) := by
    intro j hj
    exact cst (st (6*q+1 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega) (j) hj).2.1
  have e5_0 : ∀ j, j < 3*q-4 → R (24*q-6 - 4*j) (6*q+1 - 2*j) := by
    intro j hj
    exact cst (st (24*q-6 - 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l5 q (by omega) (j) hj).1
  have e5_1 : ∀ j, j < 3*q-4 → R (6*q+7 + 2*j) (6 + 4*j) := by
    intro j hj
    exact cst (st (6*q+7 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l5 q (by omega) (j) hj).2.1
  have e6_0 : ∀ j, j < 3*q-4 → R (6 + 4*j) (18*q+5 + 2*j) := by
    intro j hj
    exact cst (st (6 + 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega) (j) hj).1
  have e6_1 : ∀ j, j < 3*q-4 → R (18*q-1 - 2*j) (24*q-6 - 4*j) := by
    intro j hj
    exact cst (st (18*q-1 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega) (j) hj).2.1
  have e7_0 : ∀ j, j < 3*q-4 → R (24*q-8 - 4*j) (18*q-1 - 2*j) := by
    intro j hj
    exact cst (st (24*q-8 - 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega) (j) hj).1
  have e7_1 : ∀ j, j < 3*q-4 → R (18*q+7 + 2*j) (8 + 4*j) := by
    intro j hj
    exact cst (st (18*q+7 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega) (j) hj).2.1
  have g4_0 : ∀ j, j + 2 < 3*q-3 → R (4 + 4*(j+2)) (4 + 4*(j+1)) := by
    intro j hj
    have w0 : R (4 + 4*(j+2)) (6*q+5 + 2*(j+2)) := cst (e4_0 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+5 + 2*(j+2)) (6 + 4*(j+1)) := cst (e5_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6 + 4*(j+1)) (18*q+5 + 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+5 + 2*(j+1)) (8 + 4*(j+0)) := cst (e7_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G4_0_0 : ∀ j, j + 2 ≤ 3*q-3+0 → R (4 + 4*(1)) (4 + 4*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g4_1 : ∀ j, j + 1 < 3*q-3 → R (6*q+1 - 2*(j+1)) (6*q+1 - 2*(j+0)) := by
    intro j hj
    have w0 : R (6*q+1 - 2*(j+1)) (24*q-4 - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-4 - 4*(j+1)) (18*q-1 - 2*(j+0)) := cst (e7_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (18*q-1 - 2*(j+0)) (24*q-6 - 4*(j+0)) := cst (e6_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-6 - 4*(j+0)) (6*q+1 - 2*(j+0)) := cst (e5_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G4_1_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (6*q+1 - 2*(0)) (6*q+1 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g5_0 : ∀ j, j + 1 < 3*q-4 → R (24*q-6 - 4*(j+1)) (24*q-6 - 4*(j+0)) := by
    intro j hj
    have w0 : R (24*q-6 - 4*(j+1)) (6*q+1 - 2*(j+1)) := cst (e5_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+1 - 2*(j+1)) (24*q-4 - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-4 - 4*(j+1)) (18*q-1 - 2*(j+0)) := cst (e7_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (18*q-1 - 2*(j+0)) (24*q-6 - 4*(j+0)) := cst (e6_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G5_0_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (24*q-6 - 4*(0)) (24*q-6 - 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g5_1 : ∀ j, j + 1 < 3*q-4 → R (6*q+7 + 2*(j+1)) (6*q+7 + 2*(j+0)) := by
    intro j hj
    have w0 : R (6*q+7 + 2*(j+1)) (6 + 4*(j+1)) := cst (e5_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6 + 4*(j+1)) (18*q+5 + 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+5 + 2*(j+1)) (8 + 4*(j+0)) := cst (e7_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (8 + 4*(j+0)) (6*q+5 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G5_1_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (6*q+7 + 2*(0)) (6*q+7 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g6_0 : ∀ j, j + 1 < 3*q-4 → R (6 + 4*(j+1)) (6 + 4*(j+0)) := by
    intro j hj
    have w0 : R (6 + 4*(j+1)) (18*q+5 + 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+5 + 2*(j+1)) (8 + 4*(j+0)) := cst (e7_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (8 + 4*(j+0)) (6*q+5 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+5 + 2*(j+1)) (6 + 4*(j+0)) := cst (e5_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G6_0_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (6 + 4*(0)) (6 + 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g6_1 : ∀ j, j + 1 < 3*q-4 → R (18*q-1 - 2*(j+1)) (18*q-1 - 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q-1 - 2*(j+1)) (24*q-6 - 4*(j+1)) := cst (e6_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-6 - 4*(j+1)) (6*q+1 - 2*(j+1)) := cst (e5_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+1 - 2*(j+1)) (24*q-4 - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-4 - 4*(j+1)) (18*q-1 - 2*(j+0)) := cst (e7_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G6_1_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (18*q-1 - 2*(0)) (18*q-1 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g7_0 : ∀ j, j + 1 < 3*q-4 → R (24*q-8 - 4*(j+1)) (24*q-8 - 4*(j+0)) := by
    intro j hj
    have w0 : R (24*q-8 - 4*(j+1)) (18*q-1 - 2*(j+1)) := cst (e7_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q-1 - 2*(j+1)) (24*q-6 - 4*(j+1)) := cst (e6_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-6 - 4*(j+1)) (6*q+1 - 2*(j+1)) := cst (e5_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+1 - 2*(j+1)) (24*q-4 - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G7_0_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (24*q-8 - 4*(0)) (24*q-8 - 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g7_1 : ∀ j, j + 1 < 3*q-4 → R (18*q+7 + 2*(j+1)) (18*q+7 + 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q+7 + 2*(j+1)) (8 + 4*(j+1)) := cst (e7_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (8 + 4*(j+1)) (6*q+5 + 2*(j+2)) := cst (e4_0 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+5 + 2*(j+2)) (6 + 4*(j+1)) := cst (e5_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6 + 4*(j+1)) (18*q+5 + 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G7_1_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (18*q+7 + 2*(0)) (18*q+7 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (12*q+8) := tr n0 (cst (st (2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).1 : R (2) (12*q+8))
  have n2 : R 2 (12*q) := tr n0 (hR.symm (cst (st (12*q) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).2.1 : R (12*q) (2)))
  have n3 : R 2 (7) := tr n1 (cst (st (12*q+8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).2.2 : R (12*q+8) (7))
  have n4 : R 2 (12*q+2) := tr n2 (hR.symm (cst (st (12*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).2.2 : R (12*q+2) (12*q)))
  have n5 : R 2 (12*q+4) := tr n3 (cst (st (7) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).1 : R (7) (12*q+4))
  have n6 : R 2 (18*q+5) := tr n4 (hR.symm (cst (st (18*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).2.1 : R (18*q+5) (12*q+2)))
  have n7 : R 2 (9) := tr n5 (cst (st (12*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l13 q (by omega)).1 : R (12*q+4) (9))
  have n8 : R 2 (6) := tr n6 (hR.symm (cst (e6_0 (0) (by omega)) (by omega) (by omega) : R (6) (18*q+5)))
  have n9 : R 2 (6*q+1) := tr n7 (hR.symm (cst (G4_1_0 (3*q-4) (by omega)) (by omega) (by omega) : R (6*q+1) (9)))
  have n10 : R 2 (12*q+12) := tr n7 (cst (e4_1 (3*q-4) (by omega)) (by omega) (by omega) : R (9) (12*q+12))
  have n11 : R 2 (12*q-14) := tr n8 (cst (G6_0_0 (3*q-5) (by omega)) (by omega) (by omega) : R (6) (12*q-14))
  have n12 : R 2 (6*q+7) := tr n8 (hR.symm (cst (e5_1 (0) (by omega)) (by omega) (by omega) : R (6*q+7) (6)))
  have n13 : R 2 (24*q-4) := tr n9 (cst (e4_1 (0) (by omega)) (by omega) (by omega) : R (6*q+1) (24*q-4))
  have n14 : R 2 (24*q-6) := tr n9 (hR.symm (cst (e5_0 (0) (by omega)) (by omega) (by omega) : R (24*q-6) (6*q+1)))
  have n15 : R 2 (24*q-8) := tr n10 (hR.symm (cst (G7_0_0 (3*q-5) (by omega)) (by omega) (by omega) : R (24*q-8) (12*q+12)))
  have n16 : R 2 (12*q-3) := tr n11 (hR.symm (cst (e5_1 (3*q-5) (by omega)) (by omega) (by omega) : R (12*q-3) (12*q-14)))
  have n17 : R 2 (8) := tr n12 (hR.symm (cst (e4_0 (1) (by omega)) (by omega) (by omega) : R (8) (6*q+7)))
  have n18 : R 2 (12*q+6) := tr n13 (cst (st (24*q-4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l17 q (by omega)).2.1 : R (24*q-4) (12*q+6))
  have n19 : R 2 (18*q-1) := tr n14 (hR.symm (cst (e6_1 (0) (by omega)) (by omega) (by omega) : R (18*q-1) (24*q-6)))
  have n20 : R 2 (12*q-12) := tr n16 (hR.symm (cst (e4_0 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q-12) (12*q-3)))
  have n21 : R 2 (18*q+7) := tr n17 (hR.symm (cst (e7_1 (0) (by omega)) (by omega) (by omega) : R (18*q+7) (8)))
  have n22 : R 2 (24*q-2) := tr n18 (cst (st (12*q+6) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).2.1 : R (12*q+6) (24*q-2))
  have n23 : R 2 (24*q-3) := tr n20 (hR.symm (cst (e7_1 (3*q-5) (by omega)) (by omega) (by omega) : R (24*q-3) (12*q-12)))
  have n24 : R 2 (12*q-2) := tr n22 (cst (st (24*q-2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).1 : R (24*q-2) (12*q-2))
  have n25 : R 2 (12*q-10) := tr n23 (hR.symm (cst (st (12*q-10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l8 q (by omega)).1 : R (12*q-10) (24*q-3)))
  have n26 : R 2 (6*q+3) := tr n24 (cst (st (12*q-2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).1 : R (12*q-2) (6*q+3))
  have n27 : R 2 (12*q-6) := tr n25 (hR.symm (cst (st (12*q-6) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l17 q (by omega)).1 : R (12*q-6) (12*q-10)))
  have n28 : R 2 (24*q+5) := tr n26 (cst (st (6*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l37 q (by omega)).1 : R (6*q+3) (24*q+5))
  have n29 : R 2 (12*q-8) := tr n27 (hR.symm (cst (st (12*q-8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).2.2 : R (12*q-8) (12*q-6)))
  have n30 : R 2 (12*q+7) := tr n28 (a2 : R (24*q+5) (12*q+7))
  have n31 : R 2 (12*q-1) := tr n29 (hR.symm (cst (st (12*q-1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).1 : R (12*q-1) (12*q-8)))
  have n32 : R 2 (12*q+10) := tr n30 (cst (st (12*q+7) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l8 q (by omega)).2.1 : R (12*q+7) (12*q+10))
  have n33 : R 2 (24*q+2) := tr n31 (hR.symm (cst (st (24*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l32 q (by omega)).2 : R (24*q+2) (12*q-1)))
  have n34 : R 2 (4) := tr n32 (cst (st (12*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l17 q (by omega)).2.2 : R (12*q+10) (4))
  have n35 : R 2 (12*q+1) := tr n33 (hR.symm (cst (st (12*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l31 q (by omega)).1 : R (12*q+1) (24*q+2)))
  have n36 : R 2 (6*q+5) := tr n34 (cst (e4_0 (0) (by omega)) (by omega) (by omega) : R (4) (6*q+5))
  have n37 : R 2 (24*q) := tr n35 (hR.symm (a0 : R (24*q) (12*q+1)))
  have n38 : R 2 (3) := tr n36 (cst (st (6*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l15 q (by omega)).1 : R (6*q+5) (3))
  have n39 : R 2 (5) := tr n37 (hR.symm (cst (st (5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l27 q (by omega)).1 : R (5) (24*q)))
  have n40 : R 2 (24*q+3) := tr n38 (cst (st (3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l33 q (by omega)).1 : R (3) (24*q+3))
  have n41 : R 2 (24*q+1) := tr n39 (hR.symm (cst (st (24*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l30 q (by omega)).2 : R (24*q+1) (5)))
  have n42 : R 2 (18*q+1) := tr n40 (a1 : R (24*q+3) (18*q+1))
  have n43 : R 2 (12*q+3) := tr n41 (hR.symm (cst (st (12*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l29 q (by omega)).1 : R (12*q+3) (24*q+1)))
  have n44 : R 2 (24*q+4) := tr n42 (cst (st (18*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l35 q (by omega)).1 : R (18*q+1) (24*q+4))
  have n45 : R 2 (12*q-4) := tr n43 (hR.symm (cst (st (12*q-4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).2.2 : R (12*q-4) (12*q+3)))
  have n46 : R 2 (18*q+3) := tr n44 (cst (st (24*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l36 q (by omega)).2 : R (24*q+4) (18*q+3))
  have n47 : R 2 (12*q+5) := tr n45 (hR.symm (cst (st (12*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l13 q (by omega)).2.1 : R (12*q+5) (12*q-4)))
  have A4_0 : ∀ j, j < 3*q-3 → R 2 (4 + 4*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-4) ∨ j = 0 by omega) with e | e
    · exact tr n17 (cst (G4_0_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n34 rfl (by omega)
  have A4_1 : ∀ j, j < 3*q-3 → R 2 (6*q+1 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) by omega) with e
    · exact tr n9 (cst (G4_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A5_0 : ∀ j, j < 3*q-4 → R 2 (24*q-6 - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n14 (cst (G5_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A5_1 : ∀ j, j < 3*q-4 → R 2 (6*q+7 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n12 (cst (G5_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A6_0 : ∀ j, j < 3*q-4 → R 2 (6 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n8 (cst (G6_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A6_1 : ∀ j, j < 3*q-4 → R 2 (18*q-1 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n19 (cst (G6_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A7_0 : ∀ j, j < 3*q-4 → R 2 (24*q-8 - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n15 (cst (G7_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A7_1 : ∀ j, j < 3*q-4 → R 2 (18*q+7 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n21 (cst (G7_1_0 (j-0) (by omega)) (by omega) (by omega))
  exact cov0 q hq (fun y => R 2 y) A4_0 A4_1 A5_0 A5_1 A6_0 A6_1 A7_0 A7_1
    n25 n30 n0 n18 n29 n3 n45 n22 n2 n4 n31 n1 n5 n47 n24 n6 n36 n46 n27 n13 n32 n39 n37 n43 n41 n35 n33 n38 n40 n42 n44 n26 n28

end C6.A
end

section
open Equiv
namespace C6
open C7

section
variable {m : ℕ} {ph D : ℕ → ℕ → ℕ}

lemma fv_rr (B : Bas m ph D) {v u d p y w : ℕ} (h : ph p d = y) (hv : v < m ∧ v % 2 = p) (hu : u < m ∧ d < m ∧ (v + d = u ∨ v + d = u + m))
    (hy : y < m ∧ w < m ∧ (v + y = w ∨ v + y = w + m)) : fB m ph D v u = w := by
  rw [fB_ring B hv.1 hu.1, hv.2, show df m v u = d by unfold df; split_ifs <;> omega, h, if_pos hy.1]
  unfold up; split_ifs <;> omega

lemma fv_ra (B : Bas m ph D) {v u d p y : ℕ} (h : ph p d = y) (hv : v < m ∧ v % 2 = p) (hu : u < m ∧ d < m ∧ (v + d = u ∨ v + d = u + m))
    (hy : m ≤ y) : fB m ph D v u = y := by
  rw [fB_ring B hv.1 hu.1, hv.2, show df m v u = d by unfold df; split_ifs <;> omega, h, if_neg (by omega)]

lemma fv_ar (B : Bas m ph D) {v u p y w : ℕ} (h : ph p u = y) (hv : v < m ∧ v % 2 = p) (hu : m ≤ u)
    (hy : y < m ∧ w < m ∧ (v + y = w ∨ v + y = w + m)) : fB m ph D v u = w := by
  rw [fB_ra B hv.1 hu, hv.2, h, if_pos hy.1]
  unfold up; split_ifs <;> omega

/-- The base system with some corners at `v` joined crosswise is one cycle at `v`. -/
lemma cyc_rew (B : Bas m ph D) {v : ℕ} (hv : v < m) (g : Perm (Fin (m+6))) (Kx : ℕ → Prop) {s : ℕ} (hs : dom m s) (ks : ¬ Kx s)
    (hg : ∀ x, dom m x → ¬ Kx x → ∀ u : Fin (m+6), u.val = dc m v x → (g u).val = fB m ph D v u.val)
    (hi : ∀ u : Fin (m+6), ¬ GB m v u.val → g u = u)
    (C : ∀ R : ℕ → ℕ → Prop, Equivalence R → (∀ x, dom m x → ¬ Kx x → R x (ph (v%2) x)) →
      (∀ x y, dom m x → dom m y → Kx x → (∀ u : Fin (m+6), u.val = dc m v x → (g u).val = dc m v y) → R x y) →
      ∀ y, dom m y → R s y) : g.IsCycle := by
  have big := B.big
  have hp : v % 2 < 2 := Nat.mod_lt _ (by omega)
  have dl : ∀ x, dom m x → dc m v x < m + 6 := by
    intro x hx; unfold dc up dom at *; split_ifs <;> omega
  have dinj : ∀ x y, dom m x → dom m y → dc m v x = dc m v y → x = y := by
    intro x y hx hy; unfold dc up dom at *; split_ifs <;> omega
  have hn : 0 < m + 6 := by omega
  let pt : ℕ → Fin (m+6) := fun x => ⟨dc m v x % (m+6), Nat.mod_lt _ hn⟩
  have ptv : ∀ x, dom m x → (pt x).val = dc m v x := fun x hx => Nat.mod_eq_of_lt (dl x hx)
  have key : ∀ x, dom m x → ¬ Kx x → g (pt x) = pt (ph (v%2) x) := by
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
  have sur : ∀ u : Fin (m+6), GB m v u.val → ∃ x, dom m x ∧ pt x = u := by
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

/-- Everything together: base system, rewired vertices, patch, and the numbering of the three missing paths. -/
theorem asm (B : Bas m ph D) (N : ℕ) (L : ℕ → ℕ) (hN : 0 < N) (hL : ∀ i, i + 1 < N → L i < L (i+1)) (hL' : L (N-1) < m + 6)
    (T0 T1 : List Cor) (new del : List (ℕ × ℕ)) (ck : Chk N (rots T0) (rots T1) new del)
    (hold : ∀ t ∈ T0, fB m ph D (L t.1) (L t.2.1) = L t.2.2) (hnew : ∀ p ∈ new, ¬ GB m (L p.1) (L p.2))
    (W : ℕ → List (ℕ × ℕ))
    (hW : ∀ a < N, W a = [] ∨ (L a < m ∧ RWok (rots T0) a (W a) ∧ ∃ s, dom m s ∧ (∀ w ∈ W a, s ≠ xc m (L a) (L w.1)) ∧
      ∀ R : ℕ → ℕ → Prop, Equivalence R → (∀ x, dom m x → (∀ w ∈ W a, x ≠ xc m (L a) (L w.1)) → R x (ph (L a%2) x)) →
      (∀ w ∈ W a, R (xc m (L a) (L w.1)) (xc m (L a) (L w.2))) → ∀ y, dom m y → R s y))
    (os : ℕ → List Op)
    (fc : ∀ a < N, fin (rots T0) (rots T1) a (RW (W a) (K0 (rots T0) (rots T1) a)) (os a))
    (pos : ℕ → ℕ) (hp : ∀ v < m + 6, pos v < m + 6) (hpi : ∀ v < m + 6, ∀ u < m + 6, pos v = pos u → v = u)
    (b1 b2 : ℕ) (hadj : ∀ v < m + 6, ∀ u < m + 6, (((GB m v u ∧ ∀ p ∈ del, ¬ (v = L p.1 ∧ u = L p.2)) ∨
      ∃ p ∈ new, v = L p.1 ∧ u = L p.2) ↔ Br b1 b2 (pos v) (pos u))) :
    ∃ τ : Fin (m+6) → Perm (Fin (m+6)), TriRot (fun i j => Br b1 b2 i.val j.val) τ := by
  have hn : 0 < m + 6 := by omega
  have Lb : ∀ i < N, L i < m + 6 := fun i hi => (mono_lt hL i hi).trans_lt hL'
  let e : ℕ → Fin (m+6) := fun i => ⟨L i % (m+6), Nat.mod_lt _ hn⟩
  have ev : ∀ i < N, (e i).val = L i := fun i hi => Nat.mod_eq_of_lt (Lb i hi)
  have he : ∀ i < N, ∀ j < N, e i = e j → i = j := by
    intro i hi j hj E
    have := congrArg Fin.val E
    rw [ev i hi, ev j hj] at this
    exact mono_inj hL i hi j hj this
  let G : Fin (m+6) → Fin (m+6) → Prop := fun v u => GB m v.val u.val
  have flt : ∀ v u : Fin (m+6), fB m ph D v.val u.val < m + 6 := by
    intro v u
    by_cases h : GB m v.val u.val
    · exact (fB_tri B v.isLt u.isLt h).1
    · rw [fB_id B v.isLt u.isLt h]; exact u.isLt
  let f : Fin (m+6) → Fin (m+6) → Fin (m+6) := fun v u => ⟨fB m ph D v.val u.val, flt v u⟩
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
  have bc : ∀ v, ∃ g : Perm (Fin (m+6)), g.IsCycle ∧ ∀ u, g u = f v u := by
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
    have exF : ∃ F : Fin (m+6) → Fin (m+6), (∀ w ∈ W a, F (e w.1) = e w.2) ∧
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
    let g : Perm (Fin (m+6)) := Equiv.ofBijective F (Finite.injective_iff_bijective.1 Fi)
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
  let P : Fin (m+6) → Fin (m+6) := fun v => ⟨pos v.val, hp _ v.isLt⟩
  have Pi : Function.Injective P := fun v u E => Fin.ext (hpi _ v.isLt _ u.isLt (congrArg Fin.val E))
  let E := (Equiv.ofBijective P (Finite.injective_iff_bijective.1 Pi)).symm
  have hE : ∀ i, (pos (E i).val) = i.val := by
    intro i
    have : P (E i) = i := Equiv.apply_symm_apply (Equiv.ofBijective P (Finite.injective_iff_bijective.1 Pi)) i
    exact congrArg Fin.val this
  have key : ∀ (p : Perm (Fin (m+6))) (x), E.symm.permCongrHom p x = E.symm (p (E x)) := fun p x => rfl
  have ne : ∀ (p : Perm (Fin (m+6))) (x), E.symm.permCongrHom p x ≠ x ↔ p (E x) ≠ E x := by
    intro p x
    rw [key, Ne, Ne, E.symm_apply_eq]
  have hH : ∀ i j : Fin (m+6), Br b1 b2 i.val j.val ↔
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
end C6
end

section
open Equiv
namespace C6
open C7

lemma Brs {b c v u : ℕ} (h : Br b c v u) : Br b c u v := by unfold Br at *; omega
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

/-- The patched graph is `K_n` without the three paths, from finite checks: `P` lists the vertices along the paths,
`J` the steps of the paths that are not between ring neighbours, `X` the pairs without an edge that are not of the form `v, v+1`. -/
theorem adj_of {m b c : ℕ} (L pos P : ℕ → ℕ) (nh dh J X : List (ℕ × ℕ)) (hm : 3 ≤ m)
    (hp : ∀ v < m+6, pos v < m+6) (hP : ∀ v < m+6, P (pos v) = v)
    (hN : ∀ k, k+1 < m+6 → k ≠ b → k ≠ c → P (k+1) = P k + 1 ∧ P k + 1 < m ∨ P k = P (k+1) + 1 ∧ P k < m ∨ (P k, P (k+1)) ∈ J)
    (hJ : ∀ p ∈ J, GB m p.1 p.2 → Pr L dh p.1 p.2)
    (h1 : ∀ p ∈ nh, Br b c (pos (L p.1)) (pos (L p.2))) (h0 : ∀ p ∈ dh, ¬ Br b c (pos (L p.1)) (pos (L p.2)))
    (hR : ∀ v, v+1 < m → ¬ Br b c (pos v) (pos (v+1)) ∨ Pr L nh v (v+1))
    (hX : ∀ p ∈ X, ¬ Br b c (pos p.1) (pos p.2) ∨ Pr L nh p.1 p.2)
    (hX1 : (0, m-1) ∈ X) (hX2 : ∀ i j, m ≤ i → i < j → j < m+6 → (i, j) ∈ X) :
    ∀ v < m+6, ∀ u < m+6, (((GB m v u ∧ ∀ p ∈ dh ++ dh.map Prod.swap, ¬ (v = L p.1 ∧ u = L p.2)) ∨
      ∃ p ∈ nh ++ nh.map Prod.swap, v = L p.1 ∧ u = L p.2) ↔ Br b c (pos v) (pos u)) := by
  intro v hv u hu
  rw [Pr_iff]
  have hd : (∀ p ∈ dh ++ dh.map Prod.swap, ¬ (v = L p.1 ∧ u = L p.2)) ↔ ¬ Pr L dh v u := by
    rw [← Pr_iff]; push Not; rfl
  rw [hd]
  have st : ∀ v < m+6, ∀ u < m+6, GB m v u → pos v + 1 = pos u → pos v ≠ b → pos v ≠ c → Pr L dh v u := by
    intro v hv u hu g e n1 n2
    have h := hN (pos v) (by have := hp u hu; omega) n1 n2
    rw [e, hP v hv, hP u hu] at h
    rcases h with h | h | h
    · exact absurd g (by unfold GB; omega)
    · exact absurd g (by unfold GB; omega)
    · exact hJ _ h g
  have ms : ∀ v < m+6, ∀ u < m+6, v < u → ¬ GB m v u → Br b c (pos v) (pos u) → Pr L nh v u := by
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
      · by_contra n; push Not at n; exact d (st v hv u hu g e n.1 n.2)
      · by_contra n; push Not at n; exact d (Prs (st u hu v hv (GBs g) e n.1 n.2))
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

def Xs (m : ℕ) : List (ℕ × ℕ) := [(0,m-1),(m,m+1),(m,m+2),(m,m+3),(m,m+4),(m,m+5),(m+1,m+2),(m+1,m+3),(m+1,m+4),(m+1,m+5),
  (m+2,m+3),(m+2,m+4),(m+2,m+5),(m+3,m+4),(m+3,m+5),(m+4,m+5)]

lemma Xs2 (m : ℕ) : ∀ i j, m ≤ i → i < j → j < m+6 → (i, j) ∈ Xs m := by
  intro i j h1 h2 h3
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (h1.trans h2.le)
  have ha : a < 6 := by omega
  have hb : b < 6 := by omega
  interval_cases a <;> interval_cases b <;> first | omega | simp [Xs]

lemma nGB2 {m : ℕ} {L : ℕ → ℕ} {l : List (ℕ × ℕ)} (h : ∀ p ∈ l, ¬ GB m (L p.1) (L p.2)) :
    ∀ p ∈ l ++ l.map Prod.swap, ¬ GB m (L p.1) (L p.2) := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h p hp
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    exact fun g => h r hr (GBs g)

end C6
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
namespace C6.A
open C7

private lemma iffA {G D N A : Prop} (n : ¬ N) (d : ¬ D) (h : G ↔ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
private lemma iffN {G D N A : Prop} (n : N) (h : A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
private lemma iffD {G D N A : Prop} (d : D) (n : ¬ N) (h : ¬ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto

def L (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 5
  | 4 => 7
  | 5 => 6*q-4
  | 6 => 6*q-2
  | 7 => 6*q-1
  | 8 => 6*q
  | 9 => 6*q+1
  | 10 => 6*q+2
  | 11 => 6*q+4
  | 12 => 6*q+5
  | 13 => 6*q+6
  | 14 => 12*q-6
  | 15 => 12*q-4
  | 16 => 12*q-3
  | 17 => 12*q-2
  | 18 => 12*q-1
  | 19 => 12*q
  | 20 => 12*q+1
  | 21 => 12*q+2
  | 22 => 12*q+5
  | 23 => 12*q+7
  | 24 => 18*q-4
  | 25 => 18*q-2
  | 26 => 18*q-1
  | 27 => 18*q
  | 28 => 18*q+1
  | 29 => 18*q+2
  | 30 => 18*q+3
  | 31 => 18*q+4
  | 32 => 18*q+5
  | 33 => 18*q+6
  | 34 => 24*q-6
  | 35 => 24*q-4
  | 36 => 24*q-3
  | 37 => 24*q-2
  | 38 => 24*q-1
  | 39 => 24*q
  | 40 => 24*q+1
  | 41 => 24*q+2
  | 42 => 24*q+3
  | 43 => 24*q+4
  | 44 => 24*q+5
  | _ => 0

def T0 : List Cor := [(0, 9, 35), (0, 28, 43), (0, 40, 3), (0, 42, 20), (0, 44, 28), (1, 24, 27), (1, 25, 5), (1, 26, 24), (2, 25, 29), (2, 27, 6), (2, 28, 25), (3, 11, 44), (3, 27, 31), (3, 29, 8), (3, 30, 27), (3, 44, 29), (4, 29, 33), (4, 31, 10), (4, 32, 29), (5, 8, 20), (5, 18, 44), (5, 20, 7), (5, 24, 6), (5, 25, 24), (6, 20, 44), (6, 24, 20), (6, 27, 25), (6, 42, 26), (7, 17, 44), (7, 34, 37), (7, 35, 14), (7, 36, 34), (7, 44, 35), (8, 29, 27), (9, 37, 15), (9, 38, 35), (10, 13, 23), (10, 22, 44), (10, 23, 12), (10, 29, 11), (10, 31, 29), (11, 29, 23), (12, 31, 42), (12, 41, 31), (14, 16, 42), (14, 17, 26), (14, 26, 16), (14, 34, 15), (14, 35, 34), (15, 19, 28), (15, 28, 18), (15, 34, 26), (15, 35, 17), (15, 37, 35), (15, 38, 40), (15, 40, 20), (16, 35, 42), (17, 21, 30), (17, 30, 20), (17, 35, 28), (18, 25, 44), (18, 37, 42), (18, 41, 37), (20, 27, 44), (20, 40, 37), (22, 31, 44), (22, 37, 39), (24, 26, 42), (26, 37, 44), (27, 32, 39), (27, 40, 32), (34, 40, 38)]
def T1 : List Cor := [(0, 9, 38), (0, 38, 35), (0, 40, 20), (0, 42, 43), (0, 44, 3), (1, 24, 5), (1, 25, 24), (1, 26, 27), (2, 25, 6), (2, 27, 25), (2, 28, 29), (3, 11, 29), (3, 27, 8), (3, 29, 27), (3, 30, 31), (3, 44, 40), (4, 29, 10), (4, 31, 29), (4, 32, 33), (5, 8, 7), (5, 18, 25), (5, 20, 6), (5, 24, 20), (5, 25, 44), (6, 20, 27), (6, 24, 26), (6, 27, 44), (6, 42, 24), (7, 8, 20), (7, 17, 35), (7, 34, 14), (7, 35, 34), (7, 36, 37), (9, 35, 15), (9, 37, 35), (10, 13, 12), (10, 22, 31), (10, 23, 11), (10, 29, 23), (10, 31, 44), (11, 44, 29), (12, 13, 23), (12, 41, 42), (14, 16, 35), (14, 17, 16), (14, 26, 15), (14, 34, 26), (14, 35, 42), (15, 19, 18), (15, 28, 17), (15, 34, 40), (15, 35, 28), (15, 37, 20), (15, 38, 34), (15, 40, 37), (16, 17, 26), (17, 21, 20), (17, 44, 35), (18, 19, 28), (18, 41, 44), (18, 44, 42), (20, 21, 30), (20, 40, 42), (22, 37, 44), (22, 44, 39), (24, 27, 26), (25, 29, 28), (26, 37, 42), (26, 42, 44), (27, 31, 30), (27, 40, 39), (28, 43, 44), (29, 33, 32), (31, 42, 41), (32, 39, 40), (34, 37, 36), (37, 39, 41), (39, 44, 41), (40, 43, 42), (40, 44, 43)]
def nh : List (ℕ × ℕ) := [(0, 38), (7, 8), (12, 13), (16, 17), (18, 19), (20, 21), (26, 27), (28, 29), (30, 31), (32, 33), (36, 37), (39, 40), (39, 41), (39, 44), (40, 42), (40, 43), (40, 44), (41, 42), (41, 44), (42, 43), (42, 44), (43, 44)]
def dh : List (ℕ × ℕ) := [(0, 28), (7, 44), (8, 29), (12, 31), (16, 42), (17, 30), (18, 37), (20, 44), (27, 32), (38, 40)]
def new := nh ++ nh.map Prod.swap
def del := dh ++ dh.map Prod.swap

def os : ℕ → List Op
  | 0 => [(true, 42, 28, 43), (false, 9, 38, 35)]
  | 1 => [(true, 26, 24, 27), (false, 25, 24, 5)]
  | 2 => [(true, 28, 25, 29), (false, 27, 25, 6)]
  | 3 => [(true, 30, 27, 31), (true, 11, 44, 29), (false, 0, 44, 40), (false, 29, 27, 8)]
  | 4 => [(true, 32, 29, 33), (false, 31, 29, 10)]
  | 5 => [(true, 8, 20, 7), (true, 1, 25, 24), (false, 18, 25, 44), (false, 24, 20, 6)]
  | 6 => [(true, 5, 24, 20), (true, 2, 27, 25), (false, 20, 27, 44), (false, 42, 24, 26)]
  | 7 => [(true, 36, 34, 37), (true, 17, 44, 35), (false, 5, 8, 20), (false, 35, 34, 14)]
  | 8 => [(true, 3, 29, 27), (false, 20, 7, 5)]
  | 9 => [(true, 38, 35, 0), (false, 37, 35, 15)]
  | 10 => [(true, 13, 23, 12), (true, 4, 31, 29), (false, 22, 31, 44), (false, 29, 23, 11)]
  | 11 => [(true, 10, 29, 23), (false, 44, 29, 3)]
  | 12 => [(true, 41, 31, 42), (false, 10, 13, 23)]
  | 13 => [(false, 23, 12, 10)]
  | 14 => [(true, 17, 26, 16), (true, 7, 35, 34), (false, 16, 35, 42), (false, 34, 26, 15)]
  | 15 => [(true, 19, 28, 18), (true, 14, 34, 26), (true, 9, 37, 35), (false, 35, 28, 17), (false, 38, 34, 40), (false, 40, 37, 20)]
  | 16 => [(true, 35, 42, 14), (false, 14, 17, 26)]
  | 17 => [(true, 21, 30, 20), (true, 15, 35, 28), (false, 26, 16, 14), (false, 44, 35, 7)]
  | 18 => [(true, 41, 37, 42), (true, 25, 44, 5), (false, 15, 19, 28), (false, 41, 44, 42)]
  | 19 => [(false, 28, 18, 15)]
  | 20 => [(true, 7, 5, 8), (true, 15, 40, 37), (true, 27, 44, 6), (false, 0, 40, 42), (false, 6, 5, 24), (false, 17, 21, 30)]
  | 21 => [(false, 30, 20, 17)]
  | 22 => [(true, 31, 44, 10), (false, 37, 44, 39)]
  | 23 => [(true, 12, 10, 13), (false, 11, 10, 29)]
  | 24 => [(true, 27, 1, 26), (true, 20, 6, 5), (false, 5, 1, 25), (false, 26, 6, 42)]
  | 25 => [(true, 29, 2, 28), (true, 24, 5, 1), (false, 6, 2, 27), (false, 44, 5, 18)]
  | 26 => [(true, 16, 14, 17), (true, 6, 42, 24), (false, 15, 14, 34), (false, 24, 27, 1), (false, 37, 42, 44)]
  | 27 => [(true, 31, 3, 30), (true, 25, 6, 2), (true, 40, 32, 39), (false, 1, 26, 24), (false, 8, 3, 29), (false, 44, 6, 20)]
  | 28 => [(true, 43, 0, 44), (true, 18, 15, 19), (false, 17, 15, 35), (false, 25, 29, 2)]
  | 29 => [(true, 33, 4, 32), (true, 27, 8, 3), (true, 23, 11, 10), (false, 2, 28, 25), (false, 3, 11, 44), (false, 10, 4, 31)]
  | 30 => [(true, 20, 17, 21), (false, 27, 31, 3)]
  | 31 => [(true, 29, 10, 4), (true, 42, 12, 41), (false, 3, 30, 27), (false, 44, 10, 22)]
  | 32 => [(true, 39, 27, 40), (false, 29, 33, 4)]
  | 33 => [(false, 4, 32, 29)]
  | 34 => [(true, 37, 7, 36), (true, 26, 15, 14), (false, 14, 7, 35), (false, 40, 15, 38)]
  | 35 => [(true, 0, 9, 38), (true, 34, 14, 7), (true, 28, 17, 15), (false, 7, 17, 44), (false, 15, 9, 37), (false, 42, 14, 16)]
  | 36 => [(false, 34, 37, 7)]
  | 37 => [(true, 35, 15, 9), (true, 39, 18, 41), (false, 7, 36, 34), (false, 20, 15, 40)]
  | 38 => [(true, 34, 40, 15), (false, 35, 0, 9)]
  | 39 => [(false, 22, 44, 37), (false, 44, 41, 37), (false, 27, 40, 32)]
  | 40 => [(true, 37, 20, 15), (true, 15, 38, 34), (false, 3, 44, 0), (false, 44, 43, 0), (false, 43, 42, 0), (false, 42, 20, 0), (false, 32, 39, 27)]
  | 41 => [(false, 31, 42, 12), (false, 37, 39, 18), (false, 39, 44, 18)]
  | 42 => [(true, 14, 16, 35), (true, 24, 26, 6), (false, 12, 41, 31), (false, 18, 44, 37), (false, 44, 26, 37), (false, 20, 40, 0), (false, 40, 43, 0)]
  | 43 => [(false, 0, 42, 28), (false, 42, 40, 28), (false, 40, 44, 28)]
  | 44 => [(true, 29, 3, 11), (true, 35, 7, 17), (true, 5, 18, 25), (true, 6, 20, 27), (true, 10, 22, 31), (false, 26, 42, 37), (false, 42, 18, 37), (false, 18, 41, 37), (false, 41, 39, 37), (false, 39, 22, 37), (false, 28, 43, 0), (false, 43, 40, 0), (false, 40, 3, 0)]
  | _ => []

set_option maxHeartbeats 4000000 in
theorem ck : Chk 45 (rots T0) (rots T1) new del := chk_of (by decide +kernel)

def W : ℕ → List (ℕ × ℕ)
  | 0 => [(40, 20), (42, 28), (44, 3)]
  | 37 => [(39, 18), (42, 26), (44, 22)]
  | _ => []

set_option maxHeartbeats 4000000 in
theorem fc : ∀ a < 45, fin (rots T0) (rots T1) a (RW (W a) (K0 (rots T0) (rots T1) a)) (os a) := fin_of (by decide +kernel)

lemma o0 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (0) (6*q+1) = 24*q-4 := by
  have h : ph q 0 (6*q+1) = 24*q-4 := by
      have h := (l4 q (by omega) (0) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o1 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (0) (18*q+1) = 24*q+4 := by
  have h : ph q 0 (18*q+1) = 24*q+4 := by
      have h := (l35 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o2 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (0) (24*q+1) = 5 := by
  have h : ph q 0 (24*q+1) = 5 := by
      have h := (l30 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o3 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (0) (24*q+3) = 12*q+1 := by
  have h : ph q 0 (24*q+3) = 12*q+1 := by
      have h := (l34 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o4 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (0) (24*q+5) = 18*q+1 := by
  have h : ph q 0 (24*q+5) = 18*q+1 := by
      have h := (l38 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o5 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (1) (18*q-4) = 18*q := by
  have h : ph q 1 (18*q-5) = 18*q-1 := by
      have h := (l4 q (by omega) (0) (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o6 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (1) (18*q-2) = 6*q-4 := by
  have h : ph q 1 (18*q-3) = 6*q-5 := by
      have h := (l14 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o7 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (1) (18*q-1) = 18*q-4 := by
  have h : ph q 1 (18*q-2) = 18*q-5 := by
      have h := (l15 q (by omega)).2.1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o8 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (3) (18*q-2) = 18*q+2 := by
  have h : ph q 1 (18*q-5) = 18*q-1 := by
      have h := (l4 q (by omega) (0) (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o9 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (3) (18*q) = 6*q-2 := by
  have h : ph q 1 (18*q-3) = 6*q-5 := by
      have h := (l14 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o10 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (3) (18*q+1) = 18*q-2 := by
  have h : ph q 1 (18*q-2) = 18*q-5 := by
      have h := (l15 q (by omega)).2.1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o11 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (5) (6*q+4) = 24*q+5 := by
  have h : ph q 1 (6*q-1) = 24*q+5 := by
      have h := (l38 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o12 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (5) (18*q) = 18*q+4 := by
  have h : ph q 1 (18*q-5) = 18*q-1 := by
      have h := (l4 q (by omega) (0) (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o13 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (5) (18*q+2) = 6*q := by
  have h : ph q 1 (18*q-3) = 6*q-5 := by
      have h := (l14 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o14 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (5) (18*q+3) = 18*q := by
  have h : ph q 1 (18*q-2) = 18*q-5 := by
      have h := (l15 q (by omega)).2.1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o15 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (5) (24*q+5) = 18*q+2 := by
  have h : ph q 1 (24*q+5) = 18*q-3 := by
      have h := (l37 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o16 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (7) (18*q+2) = 18*q+6 := by
  have h : ph q 1 (18*q-5) = 18*q-1 := by
      have h := (l4 q (by omega) (0) (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o17 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (7) (18*q+4) = 6*q+2 := by
  have h : ph q 1 (18*q-3) = 6*q-5 := by
      have h := (l14 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o18 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (7) (18*q+5) = 18*q+2 := by
  have h : ph q 1 (18*q-2) = 18*q-5 := by
      have h := (l15 q (by omega)).2.1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o19 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q-4) (6*q) = 12*q+1 := by
  have h : ph q 0 (4) = 6*q+5 := by
      have h := (l4 q (by omega) (0) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o20 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q-4) (12*q-1) = 24*q+5 := by
  have h : ph q 0 (6*q+3) = 24*q+5 := by
      have h := (l37 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o21 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q-4) (12*q+1) = 6*q-1 := by
  have h : ph q 0 (6*q+5) = 3 := by
      have h := (l15 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o22 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q-4) (18*q-4) = 6*q-2 := by
  have h : ph q 0 (12*q) = 2 := by
      have h := (l11 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o23 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q-4) (18*q-2) = 18*q-4 := by
  have h : ph q 0 (12*q+2) = 12*q := by
      have h := (l11 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o24 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q-2) (12*q+1) = 24*q+5 := by
  have h : ph q 0 (6*q+3) = 24*q+5 := by
      have h := (l37 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o25 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q-2) (18*q-4) = 12*q+1 := by
  have h : ph q 0 (12*q-2) = 6*q+3 := by
      have h := (l14 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o26 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q-2) (18*q) = 18*q-2 := by
  have h : ph q 0 (12*q+2) = 12*q := by
      have h := (l11 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o27 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q-2) (24*q+3) = 18*q-1 := by
  have h : ph q 0 (24*q+3) = 12*q+1 := by
      have h := (l34 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o28 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q-1) (12*q-2) = 24*q+5 := by
  have h : ph q 1 (6*q-1) = 24*q+5 := by
      have h := (l38 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o29 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q-1) (24*q-6) = 24*q-2 := by
  have h : ph q 1 (18*q-5) = 18*q-1 := by
      have h := (l4 q (by omega) (0) (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o30 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q-1) (24*q-4) = 12*q-6 := by
  have h : ph q 1 (18*q-3) = 6*q-5 := by
      have h := (l14 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o31 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q-1) (24*q-3) = 24*q-6 := by
  have h : ph q 1 (18*q-2) = 18*q-5 := by
      have h := (l15 q (by omega)).2.1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o32 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q-1) (24*q+5) = 24*q-4 := by
  have h : ph q 1 (24*q+5) = 18*q-3 := by
      have h := (l37 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o33 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q) (18*q+2) = 18*q := by
  have h : ph q 0 (12*q+2) = 12*q := by
      have h := (l11 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o34 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q+1) (24*q-2) = 12*q-4 := by
  have h : ph q 1 (18*q-3) = 6*q-5 := by
      have h := (l14 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o35 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q+1) (24*q-1) = 24*q-4 := by
  have h : ph q 1 (18*q-2) = 18*q-5 := by
      have h := (l15 q (by omega)).2.1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o36 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q+2) (6*q+6) = 12*q+7 := by
  have h : ph q 0 (4) = 6*q+5 := by
      have h := (l4 q (by omega) (0) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o37 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q+2) (12*q+5) = 24*q+5 := by
  have h : ph q 0 (6*q+3) = 24*q+5 := by
      have h := (l37 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o38 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q+2) (12*q+7) = 6*q+5 := by
  have h : ph q 0 (6*q+5) = 3 := by
      have h := (l15 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o39 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q+2) (18*q+2) = 6*q+4 := by
  have h : ph q 0 (12*q) = 2 := by
      have h := (l11 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o40 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q+2) (18*q+4) = 18*q+2 := by
  have h : ph q 0 (12*q+2) = 12*q := by
      have h := (l11 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o41 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q+4) (18*q+2) = 12*q+7 := by
  have h : ph q 0 (12*q-2) = 6*q+3 := by
      have h := (l14 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o42 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q+5) (18*q+4) = 24*q+3 := by
  have h : ph q 1 (12*q-1) = 24*q+3 := by
      have h := (l34 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o43 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (6*q+5) (24*q+2) = 18*q+4 := by
  have h : ph q 1 (24*q+2) = 12*q-1 := by
      have h := (l31 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o44 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-6) (12*q-3) = 24*q+3 := by
  have h : ph q 0 (3) = 24*q+3 := by
      have h := (l33 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o45 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-6) (12*q-2) = 18*q-1 := by
  have h : ph q 0 (4) = 6*q+5 := by
      have h := (l4 q (by omega) (0) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o46 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-6) (18*q-1) = 12*q-3 := by
  have h : ph q 0 (6*q+5) = 3 := by
      have h := (l15 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o47 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-6) (24*q-6) = 12*q-4 := by
  have h : ph q 0 (12*q) = 2 := by
      have h := (l11 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o48 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-6) (24*q-4) = 24*q-6 := by
  have h : ph q 0 (12*q+2) = 12*q := by
      have h := (l11 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o49 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-4) (12*q) = 18*q+1 := by
  have h : ph q 0 (4) = 6*q+5 := by
      have h := (l4 q (by omega) (0) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o50 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-4) (18*q+1) = 12*q-1 := by
  have h : ph q 0 (6*q+5) = 3 := by
      have h := (l15 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o51 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-4) (24*q-6) = 18*q-1 := by
  have h : ph q 0 (12*q-2) = 6*q+3 := by
      have h := (l14 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o52 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-4) (24*q-4) = 12*q-2 := by
  have h : ph q 0 (12*q) = 2 := by
      have h := (l11 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o53 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-4) (24*q-2) = 24*q-4 := by
  have h : ph q 0 (12*q+2) = 12*q := by
      have h := (l11 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o54 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-4) (24*q-1) = 24*q+1 := by
  have h : ph q 0 (12*q+3) = 24*q+1 := by
      have h := (l29 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o55 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-4) (24*q+1) = 12*q+1 := by
  have h : ph q 0 (24*q+1) = 5 := by
      have h := (l30 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o56 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-3) (24*q-4) = 24*q+3 := by
  have h : ph q 1 (12*q-1) = 24*q+3 := by
      have h := (l34 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o57 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-2) (12*q+2) = 18*q+3 := by
  have h : ph q 0 (4) = 6*q+5 := by
      have h := (l4 q (by omega) (0) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o58 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-2) (18*q+3) = 12*q+1 := by
  have h : ph q 0 (6*q+5) = 3 := by
      have h := (l15 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o59 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-2) (24*q-4) = 18*q+1 := by
  have h : ph q 0 (12*q-2) = 6*q+3 := by
      have h := (l14 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o60 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-1) (18*q-2) = 24*q+5 := by
  have h : ph q 1 (6*q-1) = 24*q+5 := by
      have h := (l38 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o61 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-1) (24*q-2) = 24*q+3 := by
  have h : ph q 1 (12*q-1) = 24*q+3 := by
      have h := (l34 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o62 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q-1) (24*q+2) = 24*q-2 := by
  have h : ph q 1 (24*q+2) = 12*q-1 := by
      have h := (l31 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o63 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q+1) (18*q) = 24*q+5 := by
  have h : ph q 1 (6*q-1) = 24*q+5 := by
      have h := (l38 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o64 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q+1) (24*q+1) = 24*q-2 := by
  have h : ph q 1 (24*q+1) = 12*q-3 := by
      have h := (l29 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o65 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q+5) (18*q+4) = 24*q+5 := by
  have h : ph q 1 (6*q-1) = 24*q+5 := by
      have h := (l38 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o66 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (12*q+5) (24*q-2) = 24*q := by
  have h : ph q 1 (12*q-7) = 24*q := by
      have h := (l28 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o67 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (18*q-4) (18*q-1) = 24*q+3 := by
  have h : ph q 0 (3) = 24*q+3 := by
      have h := (l33 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o68 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (18*q-1) (24*q-2) = 24*q+5 := by
  have h : ph q 1 (6*q-1) = 24*q+5 := by
      have h := (l38 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o69 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (18*q) (18*q+5) = 24*q := by
  have h : ph q 0 (5) = 24*q := by
      have h := (l27 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o70 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (18*q) (24*q+1) = 18*q+5 := by
  have h : ph q 0 (24*q+1) = 5 := by
      have h := (l30 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o71 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : fB (24*q) (ph q) (D q) (24*q-6) (24*q+1) = 24*q-1 := by
  have h : ph q 0 (24*q+1) = 5 := by
      have h := (l30 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem hold (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q) (ph q) (D q)) : ∀ t ∈ T0, fB (24*q) (ph q) (D q) (L q t.1) (L q t.2.1) = L q t.2.2 :=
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
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem hnew (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ new, ¬ GB (24*q) (L q p.1) (L q p.2) := nGB2 <|
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (0) (24*q-1) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (6*q-1) (6*q) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (6*q+5) (6*q+6) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (12*q-3) (12*q-2) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (12*q-1) (12*q) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (12*q+1) (12*q+2) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (18*q-1) (18*q) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (18*q+1) (18*q+2) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (18*q+3) (18*q+4) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (18*q+5) (18*q+6) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (24*q-3) (24*q-2) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (24*q) (24*q+1) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (24*q) (24*q+2) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (24*q) (24*q+5) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (24*q+1) (24*q+3) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (24*q+1) (24*q+4) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (24*q+1) (24*q+5) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (24*q+2) (24*q+3) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (24*q+2) (24*q+5) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (24*q+3) (24*q+4) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (24*q+3) (24*q+5) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q) (24*q+4) (24*q+5) by unfold GB; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem hL (q : ℕ) (hq : 7 ≤ q) : ∀ i, i + 1 < 45 → L q i < L q (i+1) := by
  intro i hi
  have : i < 44 := by omega
  interval_cases i
  · show 0 < 1; omega
  · show 1 < 3; omega
  · show 3 < 5; omega
  · show 5 < 7; omega
  · show 7 < 6*q-4; omega
  · show 6*q-4 < 6*q-2; omega
  · show 6*q-2 < 6*q-1; omega
  · show 6*q-1 < 6*q; omega
  · show 6*q < 6*q+1; omega
  · show 6*q+1 < 6*q+2; omega
  · show 6*q+2 < 6*q+4; omega
  · show 6*q+4 < 6*q+5; omega
  · show 6*q+5 < 6*q+6; omega
  · show 6*q+6 < 12*q-6; omega
  · show 12*q-6 < 12*q-4; omega
  · show 12*q-4 < 12*q-3; omega
  · show 12*q-3 < 12*q-2; omega
  · show 12*q-2 < 12*q-1; omega
  · show 12*q-1 < 12*q; omega
  · show 12*q < 12*q+1; omega
  · show 12*q+1 < 12*q+2; omega
  · show 12*q+2 < 12*q+5; omega
  · show 12*q+5 < 12*q+7; omega
  · show 12*q+7 < 18*q-4; omega
  · show 18*q-4 < 18*q-2; omega
  · show 18*q-2 < 18*q-1; omega
  · show 18*q-1 < 18*q; omega
  · show 18*q < 18*q+1; omega
  · show 18*q+1 < 18*q+2; omega
  · show 18*q+2 < 18*q+3; omega
  · show 18*q+3 < 18*q+4; omega
  · show 18*q+4 < 18*q+5; omega
  · show 18*q+5 < 18*q+6; omega
  · show 18*q+6 < 24*q-6; omega
  · show 24*q-6 < 24*q-4; omega
  · show 24*q-4 < 24*q-3; omega
  · show 24*q-3 < 24*q-2; omega
  · show 24*q-2 < 24*q-1; omega
  · show 24*q-1 < 24*q; omega
  · show 24*q < 24*q+1; omega
  · show 24*q+1 < 24*q+2; omega
  · show 24*q+2 < 24*q+3; omega
  · show 24*q+3 < 24*q+4; omega
  · show 24*q+4 < 24*q+5; omega

def pos (q x : ℕ) : ℕ :=
  if 18*q+6 ≤ x ∧ x ≤ 24*q-3 then 0 + (x - (18*q+6))
  else if 6*q+6 ≤ x ∧ x ≤ 12*q-3 then 6*q-8 + (x - (6*q+6))
  else if x = 24*q+3 then 12*q-16
  else if x = 24*q then 12*q-15
  else if x = 24*q+4 then 12*q-14
  else if x = 24*q+2 then 12*q-13
  else if x = 24*q+1 then 12*q-12
  else if 24*q-2 ≤ x ∧ x ≤ 24*q-1 then 12*q-11 + (24*q-1 - x)
  else if 12*q-2 ≤ x ∧ x ≤ 12*q-1 then 12*q-9 + (12*q-1 - x)
  else if 18*q+2 ≤ x ∧ x ≤ 18*q+3 then 12*q-7 + (18*q+3 - x)
  else if 6*q ≤ x ∧ x ≤ 6*q+5 then 12*q-5 + (x - (6*q))
  else if 18*q+4 ≤ x ∧ x ≤ 18*q+5 then 12*q+1 + (x - (18*q+4))
  else if 18*q ≤ x ∧ x ≤ 18*q+1 then 12*q+3 + (x - (18*q))
  else if 0 ≤ x ∧ x ≤ 6*q-1 then 12*q+5 + (x - (0))
  else if x = 24*q+5 then 18*q+5
  else if 12*q ≤ x ∧ x ≤ 12*q+1 then 18*q+6 + (12*q+1 - x)
  else if 12*q+2 ≤ x ∧ x ≤ 18*q-1 then 18*q+8 + (x - (12*q+2))
  else x

/-- The vertex at the place `k` along the paths. -/
def P (q k : ℕ) : ℕ :=
  if k < 6*q-8 then 18*q+6 + (k - (0))
  else if k < 12*q-16 then 6*q+6 + (k - (6*q-8))
  else if k < 12*q-15 then 24*q+3
  else if k < 12*q-14 then 24*q
  else if k < 12*q-13 then 24*q+4
  else if k < 12*q-12 then 24*q+2
  else if k < 12*q-11 then 24*q+1
  else if k < 12*q-9 then 24*q-1 - (k - (12*q-11))
  else if k < 12*q-7 then 12*q-1 - (k - (12*q-9))
  else if k < 12*q-5 then 18*q+3 - (k - (12*q-7))
  else if k < 12*q+1 then 6*q + (k - (12*q-5))
  else if k < 12*q+3 then 18*q+4 + (k - (12*q+1))
  else if k < 12*q+5 then 18*q + (k - (12*q+3))
  else if k < 18*q+5 then 0 + (k - (12*q+5))
  else if k < 18*q+6 then 24*q+5
  else if k < 18*q+8 then 12*q+1 - (k - (18*q+6))
  else if k < 24*q+6 then 12*q+2 + (k - (18*q+8))
  else k

lemma pe0 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 18*q+6 ≤ x ∧ x ≤ 24*q-3) : pos q x = 0 + (x - (18*q+6)) := by
  unfold pos
  rw [if_pos (by omega)]

lemma Pe0 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 0 ≤ k ∧ k < 6*q-8) : P q k = 18*q+6 + (k - (0)) := by
  unfold P
  rw [if_pos (by omega)]

lemma pe1 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 6*q+6 ≤ x ∧ x ≤ 12*q-3) : pos q x = 6*q-8 + (x - (6*q+6)) := by
  unfold pos
  iterate 1 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe1 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 6*q-8 ≤ k ∧ k < 12*q-16) : P q k = 6*q+6 + (k - (6*q-8)) := by
  unfold P
  iterate 1 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe2 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+3) : pos q x = 12*q-16 := by
  unfold pos
  iterate 2 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe2 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 12*q-16 ≤ k ∧ k < 12*q-15) : P q k = 24*q+3 := by
  unfold P
  iterate 2 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe3 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q) : pos q x = 12*q-15 := by
  unfold pos
  iterate 3 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe3 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 12*q-15 ≤ k ∧ k < 12*q-14) : P q k = 24*q := by
  unfold P
  iterate 3 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe4 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+4) : pos q x = 12*q-14 := by
  unfold pos
  iterate 4 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe4 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 12*q-14 ≤ k ∧ k < 12*q-13) : P q k = 24*q+4 := by
  unfold P
  iterate 4 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe5 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+2) : pos q x = 12*q-13 := by
  unfold pos
  iterate 5 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe5 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 12*q-13 ≤ k ∧ k < 12*q-12) : P q k = 24*q+2 := by
  unfold P
  iterate 5 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe6 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+1) : pos q x = 12*q-12 := by
  unfold pos
  iterate 6 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe6 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 12*q-12 ≤ k ∧ k < 12*q-11) : P q k = 24*q+1 := by
  unfold P
  iterate 6 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe7 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 24*q-2 ≤ x ∧ x ≤ 24*q-1) : pos q x = 12*q-11 + (24*q-1 - x) := by
  unfold pos
  iterate 7 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe7 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 12*q-11 ≤ k ∧ k < 12*q-9) : P q k = 24*q-1 - (k - (12*q-11)) := by
  unfold P
  iterate 7 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe8 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 12*q-2 ≤ x ∧ x ≤ 12*q-1) : pos q x = 12*q-9 + (12*q-1 - x) := by
  unfold pos
  iterate 8 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe8 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 12*q-9 ≤ k ∧ k < 12*q-7) : P q k = 12*q-1 - (k - (12*q-9)) := by
  unfold P
  iterate 8 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe9 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 18*q+2 ≤ x ∧ x ≤ 18*q+3) : pos q x = 12*q-7 + (18*q+3 - x) := by
  unfold pos
  iterate 9 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe9 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 12*q-7 ≤ k ∧ k < 12*q-5) : P q k = 18*q+3 - (k - (12*q-7)) := by
  unfold P
  iterate 9 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe10 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 6*q ≤ x ∧ x ≤ 6*q+5) : pos q x = 12*q-5 + (x - (6*q)) := by
  unfold pos
  iterate 10 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe10 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 12*q-5 ≤ k ∧ k < 12*q+1) : P q k = 6*q + (k - (12*q-5)) := by
  unfold P
  iterate 10 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe11 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 18*q+4 ≤ x ∧ x ≤ 18*q+5) : pos q x = 12*q+1 + (x - (18*q+4)) := by
  unfold pos
  iterate 11 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe11 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 12*q+1 ≤ k ∧ k < 12*q+3) : P q k = 18*q+4 + (k - (12*q+1)) := by
  unfold P
  iterate 11 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe12 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 18*q ≤ x ∧ x ≤ 18*q+1) : pos q x = 12*q+3 + (x - (18*q)) := by
  unfold pos
  iterate 12 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe12 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 12*q+3 ≤ k ∧ k < 12*q+5) : P q k = 18*q + (k - (12*q+3)) := by
  unfold P
  iterate 12 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe13 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 0 ≤ x ∧ x ≤ 6*q-1) : pos q x = 12*q+5 + (x - (0)) := by
  unfold pos
  iterate 13 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe13 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 12*q+5 ≤ k ∧ k < 18*q+5) : P q k = 0 + (k - (12*q+5)) := by
  unfold P
  iterate 13 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe14 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+5) : pos q x = 18*q+5 := by
  unfold pos
  iterate 14 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe14 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 18*q+5 ≤ k ∧ k < 18*q+6) : P q k = 24*q+5 := by
  unfold P
  iterate 14 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe15 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 12*q ≤ x ∧ x ≤ 12*q+1) : pos q x = 18*q+6 + (12*q+1 - x) := by
  unfold pos
  iterate 15 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe15 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 18*q+6 ≤ k ∧ k < 18*q+8) : P q k = 12*q+1 - (k - (18*q+6)) := by
  unfold P
  iterate 15 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe16 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 12*q+2 ≤ x ∧ x ≤ 18*q-1) : pos q x = 18*q+8 + (x - (12*q+2)) := by
  unfold pos
  iterate 16 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe16 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 18*q+8 ≤ k ∧ k < 24*q+6) : P q k = 12*q+2 + (k - (18*q+8)) := by
  unfold P
  iterate 16 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma posP (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (hx : x < 24*q+6) : pos q x < 24*q+6 ∧ P q (pos q x) = x := by
  rcases (show (18*q+6 ≤ x ∧ x ≤ 24*q-3) ∨ (6*q+6 ≤ x ∧ x ≤ 12*q-3) ∨ (x = 24*q+3) ∨ (x = 24*q) ∨ (x = 24*q+4) ∨ (x = 24*q+2) ∨ (x = 24*q+1) ∨ (24*q-2 ≤ x ∧ x ≤ 24*q-1) ∨ (12*q-2 ≤ x ∧ x ≤ 12*q-1) ∨ (18*q+2 ≤ x ∧ x ≤ 18*q+3) ∨ (6*q ≤ x ∧ x ≤ 6*q+5) ∨ (18*q+4 ≤ x ∧ x ≤ 18*q+5) ∨ (18*q ≤ x ∧ x ≤ 18*q+1) ∨ (0 ≤ x ∧ x ≤ 6*q-1) ∨ (x = 24*q+5) ∨ (12*q ≤ x ∧ x ≤ 12*q+1) ∨ (12*q+2 ≤ x ∧ x ≤ 18*q-1) by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  · rw [pe13 q hq x h, Pe13 q hq _ (by omega)]; omega
  · rw [pe14 q hq x h, Pe14 q hq _ (by omega)]; omega
  · rw [pe15 q hq x h, Pe15 q hq _ (by omega)]; omega
  · rw [pe16 q hq x h, Pe16 q hq _ (by omega)]; omega

def J (q : ℕ) : List (ℕ × ℕ) := [(12*q-3, 24*q+3), (24*q+3, 24*q), (24*q, 24*q+4), (24*q+4, 24*q+2), (24*q+2, 24*q+1), (24*q+1, 24*q-1), (24*q-2, 12*q-1), (12*q-2, 18*q+3), (18*q+2, 6*q), (6*q+5, 18*q+4), (18*q+5, 18*q), (18*q+1, 0), (6*q-1, 24*q+5), (24*q+5, 12*q+1)]

lemma hN (q : ℕ) (hq : 7 ≤ q) : ∀ k, k+1 < 24*q+6 → k ≠ 6*q-9 → k ≠ 18*q+7 →
    P q (k+1) = P q k + 1 ∧ P q k + 1 < 24*q ∨ P q k = P q (k+1) + 1 ∧ P q k < 24*q ∨ (P q k, P q (k+1)) ∈ J q := by
  intro k h1 h2 h3
  rcases (show (0 ≤ k ∧ k+1 < 6*q-8) ∨ (6*q-8 ≤ k ∧ k+1 < 12*q-16) ∨ (12*q-11 ≤ k ∧ k+1 < 12*q-9) ∨ (12*q-9 ≤ k ∧ k+1 < 12*q-7) ∨ (12*q-7 ≤ k ∧ k+1 < 12*q-5) ∨ (12*q-5 ≤ k ∧ k+1 < 12*q+1) ∨ (12*q+1 ≤ k ∧ k+1 < 12*q+3) ∨ (12*q+3 ≤ k ∧ k+1 < 12*q+5) ∨ (12*q+5 ≤ k ∧ k+1 < 18*q+5) ∨ (18*q+6 ≤ k ∧ k+1 < 18*q+8) ∨ (18*q+8 ≤ k ∧ k+1 < 24*q+6) ∨ k+1 = 12*q-16 ∨ k+1 = 12*q-15 ∨ k+1 = 12*q-14 ∨ k+1 = 12*q-13 ∨ k+1 = 12*q-12 ∨ k+1 = 12*q-11 ∨ k+1 = 12*q-9 ∨ k+1 = 12*q-7 ∨ k+1 = 12*q-5 ∨ k+1 = 12*q+1 ∨ k+1 = 12*q+3 ∨ k+1 = 12*q+5 ∨ k+1 = 18*q+5 ∨ k+1 = 18*q+6 by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [Pe0 q hq k (by omega), Pe0 q hq (k+1) (by omega)]; left; omega
  · rw [Pe1 q hq k (by omega), Pe1 q hq (k+1) (by omega)]; left; omega
  · rw [Pe7 q hq k (by omega), Pe7 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe8 q hq k (by omega), Pe8 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe9 q hq k (by omega), Pe9 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe10 q hq k (by omega), Pe10 q hq (k+1) (by omega)]; left; omega
  · rw [Pe11 q hq k (by omega), Pe11 q hq (k+1) (by omega)]; left; omega
  · rw [Pe12 q hq k (by omega), Pe12 q hq (k+1) (by omega)]; left; omega
  · rw [Pe13 q hq k (by omega), Pe13 q hq (k+1) (by omega)]; left; omega
  · rw [Pe15 q hq k (by omega), Pe15 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe16 q hq k (by omega), Pe16 q hq (k+1) (by omega)]; left; omega
  · rw [(Pe1 q hq k (by omega)).trans (show _ = 12*q-3 by omega), (Pe2 q hq (k+1) (by omega)).trans (show _ = 24*q+3 by omega)]; right; right; exact .head _
  · rw [(Pe2 q hq k (by omega)).trans (show _ = 24*q+3 by omega), (Pe3 q hq (k+1) (by omega)).trans (show _ = 24*q by omega)]; right; right; exact .tail _ (.head _)
  · rw [(Pe3 q hq k (by omega)).trans (show _ = 24*q by omega), (Pe4 q hq (k+1) (by omega)).trans (show _ = 24*q+4 by omega)]; right; right; exact .tail _ (.tail _ (.head _))
  · rw [(Pe4 q hq k (by omega)).trans (show _ = 24*q+4 by omega), (Pe5 q hq (k+1) (by omega)).trans (show _ = 24*q+2 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.head _)))
  · rw [(Pe5 q hq k (by omega)).trans (show _ = 24*q+2 by omega), (Pe6 q hq (k+1) (by omega)).trans (show _ = 24*q+1 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · rw [(Pe6 q hq k (by omega)).trans (show _ = 24*q+1 by omega), (Pe7 q hq (k+1) (by omega)).trans (show _ = 24*q-1 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · rw [(Pe7 q hq k (by omega)).trans (show _ = 24*q-2 by omega), (Pe8 q hq (k+1) (by omega)).trans (show _ = 12*q-1 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  · rw [(Pe8 q hq k (by omega)).trans (show _ = 12*q-2 by omega), (Pe9 q hq (k+1) (by omega)).trans (show _ = 18*q+3 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · rw [(Pe9 q hq k (by omega)).trans (show _ = 18*q+2 by omega), (Pe10 q hq (k+1) (by omega)).trans (show _ = 6*q by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  · rw [(Pe10 q hq k (by omega)).trans (show _ = 6*q+5 by omega), (Pe11 q hq (k+1) (by omega)).trans (show _ = 18*q+4 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  · rw [(Pe11 q hq k (by omega)).trans (show _ = 18*q+5 by omega), (Pe12 q hq (k+1) (by omega)).trans (show _ = 18*q by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
  · rw [(Pe12 q hq k (by omega)).trans (show _ = 18*q+1 by omega), (Pe13 q hq (k+1) (by omega)).trans (show _ = 0 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
  · rw [(Pe13 q hq k (by omega)).trans (show _ = 6*q-1 by omega), (Pe14 q hq (k+1) (by omega)).trans (show _ = 24*q+5 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
  · rw [(Pe14 q hq k (by omega)).trans (show _ = 24*q+5 by omega), (Pe15 q hq (k+1) (by omega)).trans (show _ = 12*q+1 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))

lemma hJ (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ J q, GB (24*q) p.1 p.2 → Pr (L q) dh p.1 p.2 :=
  List.forall_mem_cons.2 ⟨fun _ => ⟨(16, 42), by decide, Or.inl ⟨show 12*q-3 = 12*q-3 by omega, show 24*q+3 = 24*q+3 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (24*q) (24*q+3) (24*q) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (24*q) (24*q) (24*q+4) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (24*q) (24*q+4) (24*q+2) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (24*q) (24*q+2) (24*q+1) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun _ => ⟨(38, 40), by decide, Or.inr ⟨show 24*q+1 = 24*q+1 by omega, show 24*q-1 = 24*q-1 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(18, 37), by decide, Or.inr ⟨show 24*q-2 = 24*q-2 by omega, show 12*q-1 = 12*q-1 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(17, 30), by decide, Or.inl ⟨show 12*q-2 = 12*q-2 by omega, show 18*q+3 = 18*q+3 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(8, 29), by decide, Or.inr ⟨show 18*q+2 = 18*q+2 by omega, show 6*q = 6*q by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(12, 31), by decide, Or.inl ⟨show 6*q+5 = 6*q+5 by omega, show 18*q+4 = 18*q+4 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(27, 32), by decide, Or.inr ⟨show 18*q+5 = 18*q+5 by omega, show 18*q = 18*q by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(0, 28), by decide, Or.inr ⟨show 18*q+1 = 18*q+1 by omega, show 0 = 0 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(7, 44), by decide, Or.inl ⟨show 6*q-1 = 6*q-1 by omega, show 24*q+5 = 24*q+5 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(20, 44), by decide, Or.inr ⟨show 24*q+5 = 24*q+5 by omega, show 12*q+1 = 12*q+1 by omega⟩⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

lemma h1 (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ nh, Br (6*q-9) (18*q+7) (pos q (L q p.1)) (pos q (L q p.2)) :=
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (0)) (pos q (24*q-1)) by rw [pe13 q hq (0) (by omega), pe7 q hq (24*q-1) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (6*q-1)) (pos q (6*q)) by rw [pe13 q hq (6*q-1) (by omega), pe10 q hq (6*q) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (6*q+5)) (pos q (6*q+6)) by rw [pe10 q hq (6*q+5) (by omega), pe1 q hq (6*q+6) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (12*q-3)) (pos q (12*q-2)) by rw [pe1 q hq (12*q-3) (by omega), pe8 q hq (12*q-2) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (12*q-1)) (pos q (12*q)) by rw [pe8 q hq (12*q-1) (by omega), pe15 q hq (12*q) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (12*q+1)) (pos q (12*q+2)) by rw [pe15 q hq (12*q+1) (by omega), pe16 q hq (12*q+2) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (18*q-1)) (pos q (18*q)) by rw [pe16 q hq (18*q-1) (by omega), pe12 q hq (18*q) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (18*q+1)) (pos q (18*q+2)) by rw [pe12 q hq (18*q+1) (by omega), pe9 q hq (18*q+2) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (18*q+3)) (pos q (18*q+4)) by rw [pe9 q hq (18*q+3) (by omega), pe11 q hq (18*q+4) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (18*q+5)) (pos q (18*q+6)) by rw [pe11 q hq (18*q+5) (by omega), pe0 q hq (18*q+6) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (24*q-3)) (pos q (24*q-2)) by rw [pe0 q hq (24*q-3) (by omega), pe7 q hq (24*q-2) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (24*q)) (pos q (24*q+1)) by rw [pe3 q hq (24*q) (by omega), pe6 q hq (24*q+1) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (24*q)) (pos q (24*q+2)) by rw [pe3 q hq (24*q) (by omega), pe5 q hq (24*q+2) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (24*q)) (pos q (24*q+5)) by rw [pe3 q hq (24*q) (by omega), pe14 q hq (24*q+5) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (24*q+1)) (pos q (24*q+3)) by rw [pe6 q hq (24*q+1) (by omega), pe2 q hq (24*q+3) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (24*q+1)) (pos q (24*q+4)) by rw [pe6 q hq (24*q+1) (by omega), pe4 q hq (24*q+4) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (24*q+1)) (pos q (24*q+5)) by rw [pe6 q hq (24*q+1) (by omega), pe14 q hq (24*q+5) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (24*q+2)) (pos q (24*q+3)) by rw [pe5 q hq (24*q+2) (by omega), pe2 q hq (24*q+3) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (24*q+2)) (pos q (24*q+5)) by rw [pe5 q hq (24*q+2) (by omega), pe14 q hq (24*q+5) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (24*q+3)) (pos q (24*q+4)) by rw [pe2 q hq (24*q+3) (by omega), pe4 q hq (24*q+4) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (24*q+3)) (pos q (24*q+5)) by rw [pe2 q hq (24*q+3) (by omega), pe14 q hq (24*q+5) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-9) (18*q+7) (pos q (24*q+4)) (pos q (24*q+5)) by rw [pe4 q hq (24*q+4) (by omega), pe14 q hq (24*q+5) (by omega)]; unfold Br; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

lemma h0 (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ dh, ¬ Br (6*q-9) (18*q+7) (pos q (L q p.1)) (pos q (L q p.2)) :=
  List.forall_mem_cons.2 ⟨show ¬ Br (6*q-9) (18*q+7) (pos q (0)) (pos q (18*q+1)) by rw [pe13 q hq (0) (by omega), pe12 q hq (18*q+1) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (6*q-9) (18*q+7) (pos q (6*q-1)) (pos q (24*q+5)) by rw [pe13 q hq (6*q-1) (by omega), pe14 q hq (24*q+5) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (6*q-9) (18*q+7) (pos q (6*q)) (pos q (18*q+2)) by rw [pe10 q hq (6*q) (by omega), pe9 q hq (18*q+2) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (6*q-9) (18*q+7) (pos q (6*q+5)) (pos q (18*q+4)) by rw [pe10 q hq (6*q+5) (by omega), pe11 q hq (18*q+4) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (6*q-9) (18*q+7) (pos q (12*q-3)) (pos q (24*q+3)) by rw [pe1 q hq (12*q-3) (by omega), pe2 q hq (24*q+3) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (6*q-9) (18*q+7) (pos q (12*q-2)) (pos q (18*q+3)) by rw [pe8 q hq (12*q-2) (by omega), pe9 q hq (18*q+3) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (6*q-9) (18*q+7) (pos q (12*q-1)) (pos q (24*q-2)) by rw [pe8 q hq (12*q-1) (by omega), pe7 q hq (24*q-2) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (6*q-9) (18*q+7) (pos q (12*q+1)) (pos q (24*q+5)) by rw [pe15 q hq (12*q+1) (by omega), pe14 q hq (24*q+5) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (6*q-9) (18*q+7) (pos q (18*q)) (pos q (18*q+5)) by rw [pe12 q hq (18*q) (by omega), pe11 q hq (18*q+5) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (6*q-9) (18*q+7) (pos q (24*q-1)) (pos q (24*q+1)) by rw [pe7 q hq (24*q-1) (by omega), pe6 q hq (24*q+1) (by omega)]; unfold Br; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

lemma hR (q : ℕ) (hq : 7 ≤ q) : ∀ v, v+1 < 24*q → ¬ Br (6*q-9) (18*q+7) (pos q v) (pos q (v+1)) ∨ Pr (L q) nh v (v+1) := by
  intro v hv
  rcases (show (0 ≤ v ∧ v < 6*q-1) ∨ v = 6*q-1 ∨ (6*q ≤ v ∧ v < 6*q+5) ∨ v = 6*q+5 ∨ (6*q+6 ≤ v ∧ v < 12*q-3) ∨ v = 12*q-3 ∨ (12*q-2 ≤ v ∧ v < 12*q-1) ∨ v = 12*q-1 ∨ (12*q ≤ v ∧ v < 12*q+1) ∨ v = 12*q+1 ∨ (12*q+2 ≤ v ∧ v < 18*q-1) ∨ v = 18*q-1 ∨ (18*q ≤ v ∧ v < 18*q+1) ∨ v = 18*q+1 ∨ (18*q+2 ≤ v ∧ v < 18*q+3) ∨ v = 18*q+3 ∨ (18*q+4 ≤ v ∧ v < 18*q+5) ∨ v = 18*q+5 ∨ (18*q+6 ≤ v ∧ v < 24*q-3) ∨ v = 24*q-3 ∨ (24*q-2 ≤ v ∧ v < 24*q-1) by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · left; rw [pe13 q hq v (by omega), pe13 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(7, 8), by decide, Or.inl ⟨show 6*q-1 = 6*q-1 by omega, show 6*q-1+1 = 6*q by omega⟩⟩
  · left; rw [pe10 q hq v (by omega), pe10 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(12, 13), by decide, Or.inl ⟨show 6*q+5 = 6*q+5 by omega, show 6*q+5+1 = 6*q+6 by omega⟩⟩
  · left; rw [pe1 q hq v (by omega), pe1 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(16, 17), by decide, Or.inl ⟨show 12*q-3 = 12*q-3 by omega, show 12*q-3+1 = 12*q-2 by omega⟩⟩
  · left; rw [pe8 q hq v (by omega), pe8 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(18, 19), by decide, Or.inl ⟨show 12*q-1 = 12*q-1 by omega, show 12*q-1+1 = 12*q by omega⟩⟩
  · left; rw [pe15 q hq v (by omega), pe15 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(20, 21), by decide, Or.inl ⟨show 12*q+1 = 12*q+1 by omega, show 12*q+1+1 = 12*q+2 by omega⟩⟩
  · left; rw [pe16 q hq v (by omega), pe16 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(26, 27), by decide, Or.inl ⟨show 18*q-1 = 18*q-1 by omega, show 18*q-1+1 = 18*q by omega⟩⟩
  · left; rw [pe12 q hq v (by omega), pe12 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(28, 29), by decide, Or.inl ⟨show 18*q+1 = 18*q+1 by omega, show 18*q+1+1 = 18*q+2 by omega⟩⟩
  · left; rw [pe9 q hq v (by omega), pe9 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(30, 31), by decide, Or.inl ⟨show 18*q+3 = 18*q+3 by omega, show 18*q+3+1 = 18*q+4 by omega⟩⟩
  · left; rw [pe11 q hq v (by omega), pe11 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(32, 33), by decide, Or.inl ⟨show 18*q+5 = 18*q+5 by omega, show 18*q+5+1 = 18*q+6 by omega⟩⟩
  · left; rw [pe0 q hq v (by omega), pe0 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(36, 37), by decide, Or.inl ⟨show 24*q-3 = 24*q-3 by omega, show 24*q-3+1 = 24*q-2 by omega⟩⟩
  · left; rw [pe7 q hq v (by omega), pe7 q hq (v+1) (by omega)]; unfold Br; omega

lemma hX (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ Xs (24*q), ¬ Br (6*q-9) (18*q+7) (pos q p.1) (pos q p.2) ∨ Pr (L q) nh p.1 p.2 :=
  List.forall_mem_cons.2 ⟨Or.inr ⟨(0, 38), by decide, Or.inl ⟨show 0 = 0 by omega, show 24*q-1 = 24*q-1 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(39, 40), by decide, Or.inl ⟨show 24*q = 24*q by omega, show 24*q+1 = 24*q+1 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(39, 41), by decide, Or.inl ⟨show 24*q = 24*q by omega, show 24*q+2 = 24*q+2 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (6*q-9) (18*q+7) (pos q (24*q)) (pos q (24*q+3)) by rw [pe3 q hq (24*q) (by omega), pe2 q hq (24*q+3) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (6*q-9) (18*q+7) (pos q (24*q)) (pos q (24*q+4)) by rw [pe3 q hq (24*q) (by omega), pe4 q hq (24*q+4) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(39, 44), by decide, Or.inl ⟨show 24*q = 24*q by omega, show 24*q+5 = 24*q+5 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (6*q-9) (18*q+7) (pos q (24*q+1)) (pos q (24*q+2)) by rw [pe6 q hq (24*q+1) (by omega), pe5 q hq (24*q+2) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(40, 42), by decide, Or.inl ⟨show 24*q+1 = 24*q+1 by omega, show 24*q+3 = 24*q+3 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(40, 43), by decide, Or.inl ⟨show 24*q+1 = 24*q+1 by omega, show 24*q+4 = 24*q+4 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(40, 44), by decide, Or.inl ⟨show 24*q+1 = 24*q+1 by omega, show 24*q+5 = 24*q+5 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(41, 42), by decide, Or.inl ⟨show 24*q+2 = 24*q+2 by omega, show 24*q+3 = 24*q+3 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (6*q-9) (18*q+7) (pos q (24*q+2)) (pos q (24*q+4)) by rw [pe5 q hq (24*q+2) (by omega), pe4 q hq (24*q+4) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(41, 44), by decide, Or.inl ⟨show 24*q+2 = 24*q+2 by omega, show 24*q+5 = 24*q+5 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(42, 43), by decide, Or.inl ⟨show 24*q+3 = 24*q+3 by omega, show 24*q+4 = 24*q+4 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(42, 44), by decide, Or.inl ⟨show 24*q+3 = 24*q+3 by omega, show 24*q+5 = 24*q+5 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(43, 44), by decide, Or.inl ⟨show 24*q+4 = 24*q+4 by omega, show 24*q+5 = 24*q+5 by omega⟩⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

lemma pos_inj (q : ℕ) (hq : 7 ≤ q) : ∀ v < 24*q+6, ∀ u < 24*q+6, pos q v = pos q u → v = u := by
  intro v hv u hu e
  rw [← (posP q hq v hv).2, e, (posP q hq u hu).2]

lemma x0_3 (q : ℕ) (hq : 7 ≤ q) : xc (24*q) (L q 0) (L q 3) = 5 := by
  show xc (24*q) (0) (5) = _
  unfold xc df; split_ifs <;> omega

lemma x0_20 (q : ℕ) (hq : 7 ≤ q) : xc (24*q) (L q 0) (L q 20) = 12*q+1 := by
  show xc (24*q) (0) (12*q+1) = _
  unfold xc df; split_ifs <;> omega

lemma x0_28 (q : ℕ) (hq : 7 ≤ q) : xc (24*q) (L q 0) (L q 28) = 18*q+1 := by
  show xc (24*q) (0) (18*q+1) = _
  unfold xc df; split_ifs <;> omega

lemma x0_40 (q : ℕ) (hq : 7 ≤ q) : xc (24*q) (L q 0) (L q 40) = 24*q+1 := by
  show xc (24*q) (0) (24*q+1) = _
  unfold xc df; split_ifs <;> omega

lemma x0_42 (q : ℕ) (hq : 7 ≤ q) : xc (24*q) (L q 0) (L q 42) = 24*q+3 := by
  show xc (24*q) (0) (24*q+3) = _
  unfold xc df; split_ifs <;> omega

lemma x0_44 (q : ℕ) (hq : 7 ≤ q) : xc (24*q) (L q 0) (L q 44) = 24*q+5 := by
  show xc (24*q) (0) (24*q+5) = _
  unfold xc df; split_ifs <;> omega

lemma x1_18 (q : ℕ) (hq : 7 ≤ q) : xc (24*q) (L q 37) (L q 18) = 12*q+1 := by
  show xc (24*q) (24*q-2) (12*q-1) = _
  unfold xc df; split_ifs <;> omega

lemma x1_22 (q : ℕ) (hq : 7 ≤ q) : xc (24*q) (L q 37) (L q 22) = 12*q+7 := by
  show xc (24*q) (24*q-2) (12*q+5) = _
  unfold xc df; split_ifs <;> omega

lemma x1_26 (q : ℕ) (hq : 7 ≤ q) : xc (24*q) (L q 37) (L q 26) = 18*q+1 := by
  show xc (24*q) (24*q-2) (18*q-1) = _
  unfold xc df; split_ifs <;> omega

lemma x1_39 (q : ℕ) (hq : 7 ≤ q) : xc (24*q) (L q 37) (L q 39) = 24*q := by
  show xc (24*q) (24*q-2) (24*q) = _
  unfold xc df; split_ifs <;> omega

lemma x1_42 (q : ℕ) (hq : 7 ≤ q) : xc (24*q) (L q 37) (L q 42) = 24*q+3 := by
  show xc (24*q) (24*q-2) (24*q+3) = _
  unfold xc df; split_ifs <;> omega

lemma x1_44 (q : ℕ) (hq : 7 ≤ q) : xc (24*q) (L q 37) (L q 44) = 24*q+5 := by
  show xc (24*q) (24*q-2) (24*q+5) = _
  unfold xc df; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem result (q : ℕ) (hq : 7 ≤ q) : ∃ τ : Fin (24*q+6) → Perm (Fin (24*q+6)),
    TriRot (fun i j => Br (6*q-9) (18*q+7) i.val j.val) τ := by
  have B := bas q hq
  refine asm B 45 (L q) (by omega) (hL q hq) (show 24*q+5 < 24*q + 6 by omega) T0 T1 new del ck (hold q hq B) (hnew q hq)
    W ?_ os fc (pos q) (fun v hv => (posP q hq v hv).1) (pos_inj q hq) _ _
    (adj_of (L q) (pos q) (P q) nh dh (J q) (Xs (24*q)) (by omega) (fun v hv => (posP q hq v hv).1) (fun v hv => (posP q hq v hv).2) (hN q hq) (hJ q hq) (h1 q hq) (h0 q hq)
      (hR q hq) (hX q hq) (.head _) (Xs2 _))
  intro a ha
  by_cases c0 : a = 0
  · subst c0; right
    refine ⟨show 0 < 24*q by omega, by decide +kernel, 2, by unfold dom; omega, (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (24*q) (L q 0) (L q 40) by rw [x0_40 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (24*q) (L q 0) (L q 42) by rw [x0_42 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (24*q) (L q 0) (L q 44) by rw [x0_44 q hq]; omega), List.forall_mem_nil _⟩)⟩)⟩), ?_⟩
    intro R hR st al
    refine connH0 q hq R hR ?_ ?_ ?_ ?_
    · intro x hx n0 n1 n2
      have h := st x hx (List.forall_mem_cons.2 ⟨(show x ≠ xc (24*q) (L q 0) (L q 40) by rw [x0_40 q hq]; exact n0), (List.forall_mem_cons.2 ⟨(show x ≠ xc (24*q) (L q 0) (L q 42) by rw [x0_42 q hq]; exact n1), (List.forall_mem_cons.2 ⟨(show x ≠ xc (24*q) (L q 0) (L q 44) by rw [x0_44 q hq]; exact n2), List.forall_mem_nil _⟩)⟩)⟩)
      rw [show L q 0 % 2 = 0 from (show (0) % 2 = 0 by omega)] at h
      exact h
    · have h : R (xc (24*q) (L q 0) (L q 40)) (xc (24*q) (L q 0) (L q 20)) := al (40, 20) (by decide)
      rw [x0_40 q hq, x0_20 q hq] at h; exact h
    · have h : R (xc (24*q) (L q 0) (L q 42)) (xc (24*q) (L q 0) (L q 28)) := al (42, 28) (by decide)
      rw [x0_42 q hq, x0_28 q hq] at h; exact h
    · have h : R (xc (24*q) (L q 0) (L q 44)) (xc (24*q) (L q 0) (L q 3)) := al (44, 3) (by decide)
      rw [x0_44 q hq, x0_3 q hq] at h; exact h
  · skip
    by_cases c1 : a = 37
    · subst c1; right
      refine ⟨show 24*q-2 < 24*q by omega, by decide +kernel, 2, by unfold dom; omega, (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (24*q) (L q 37) (L q 39) by rw [x1_39 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (24*q) (L q 37) (L q 42) by rw [x1_42 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (24*q) (L q 37) (L q 44) by rw [x1_44 q hq]; omega), List.forall_mem_nil _⟩)⟩)⟩), ?_⟩
      intro R hR st al
      refine connH1 q hq R hR ?_ ?_ ?_ ?_
      · intro x hx n0 n1 n2
        have h := st x hx (List.forall_mem_cons.2 ⟨(show x ≠ xc (24*q) (L q 37) (L q 39) by rw [x1_39 q hq]; exact n0), (List.forall_mem_cons.2 ⟨(show x ≠ xc (24*q) (L q 37) (L q 42) by rw [x1_42 q hq]; exact n1), (List.forall_mem_cons.2 ⟨(show x ≠ xc (24*q) (L q 37) (L q 44) by rw [x1_44 q hq]; exact n2), List.forall_mem_nil _⟩)⟩)⟩)
        rw [show L q 37 % 2 = 0 from (show (24*q-2) % 2 = 0 by omega)] at h
        exact h
      · have h : R (xc (24*q) (L q 37) (L q 39)) (xc (24*q) (L q 37) (L q 18)) := al (39, 18) (by decide)
        rw [x1_39 q hq, x1_18 q hq] at h; exact h
      · have h : R (xc (24*q) (L q 37) (L q 42)) (xc (24*q) (L q 37) (L q 26)) := al (42, 26) (by decide)
        rw [x1_42 q hq, x1_26 q hq] at h; exact h
      · have h : R (xc (24*q) (L q 37) (L q 44)) (xc (24*q) (L q 37) (L q 22)) := al (44, 22) (by decide)
        rw [x1_44 q hq, x1_22 q hq] at h; exact h
    · skip
      left; exact (show ∀ a < 45, a ≠ 0 → a ≠ 37 → W a = [] by decide) a ha c0 c1

end C6.A
end

section
open Equiv
namespace C7

lemma Br_symm {b1 b2 v u : ℕ} (h : Br b1 b2 v u) : Br b1 b2 u v := by unfold Br at *; omega

def nxt {n : ℕ} (l : List (Fin n)) (u : Fin n) : Fin n := l.getD ((l.idxOf u + 1) % l.length) u

theorem formPerm_nxt {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) (u : Fin n) (hu : u ∈ l) :
    l.formPerm u = nxt l u := by
  have hi := List.idxOf_lt_length_of_mem hu
  have h := List.formPerm_apply_getElem l hl (l.idxOf u) hi
  rw [List.getElem_idxOf] at h
  rw [h, nxt, List.getD_eq_getElem]

theorem triRot_of_table (n b1 b2 : ℕ) (T : Fin n → List (Fin n))
    (nd : ∀ v, (T v).Nodup ∧ 2 ≤ (T v).length)
    (mem : ∀ v u, u ∈ T v ↔ Br b1 b2 v.val u.val)
    (tri : ∀ v, ∀ u ∈ T v, nxt (T (nxt (T v) u)) v = u) :
    TriRot (fun i j : Fin n => Br b1 b2 i.val j.val) (fun v => (T v).formPerm) := by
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
def adB (b1 b2 v u : ℕ) : Bool := !Nat.beq v u && ((!Nat.beq (v+1) u || (Nat.beq v b1 || Nat.beq v b2)) && (!Nat.beq (u+1) v || (Nat.beq u b1 || Nat.beq u b2)))
def nxN (l : List ℕ) (k : ℕ) : ℕ := l.getD ((ix k l + 1) % l.length) k
def rowOK (n b1 b2 : ℕ) (d : List (List ℕ)) (v : ℕ) : Bool :=
  nodB (d.getD v []) && (Nat.ble 2 (d.getD v []).length && ((d.getD v []).all (fun u => Nat.blt u n && adB b1 b2 v u) &&
    (Nat.ble ((List.range n).filter (adB b1 b2 v)).length (d.getD v []).length &&
      (d.getD v []).all (fun u => Nat.beq (nxN (d.getD (nxN (d.getD v []) u) []) v) u))))

lemma nodB_ok (l : List ℕ) (h : nodB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    simp only [nodB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun m => ?_, ih h.2⟩
    have := h.1 a m
    simp at this

lemma adB_iff (b1 b2 v u : ℕ) : adB b1 b2 v u = true ↔ Br b1 b2 v u := by
  unfold Br
  simp only [adB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  omega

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

lemma nxt_map (n : ℕ) [NeZero n] (k : ℕ) (hk : k < n) (l : List ℕ) (hl : ∀ x ∈ l, x < n) :
    nxt (l.map (Fin.ofNat n)) (Fin.ofNat n k) = Fin.ofNat n (nxN l k) := by
  unfold nxt nxN
  rw [ix_map n k hk l hl, List.length_map, List.getD_map]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A table of numbers all of whose rows pass `rowOK` is a triangular rotation of the path complement. -/
theorem table_nat (n b1 b2 : ℕ) [NeZero n] (d : List (List ℕ)) (h : ∀ v < n, rowOK n b1 b2 d v = true) :
    ∃ τ : Fin n → Perm (Fin n), TriRot (fun i j => Br b1 b2 i.val j.val) τ := by
  have H : ∀ v : Fin n, (d.getD v.val []).Nodup ∧ 2 ≤ (d.getD v.val []).length ∧
      (∀ u ∈ d.getD v.val [], u < n ∧ Br b1 b2 v.val u) ∧
      ((List.range n).filter (adB b1 b2 v)).length ≤ (d.getD v.val []).length ∧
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
  refine ⟨_, triRot_of_table n b1 b2 (fun v => (d.getD v.val []).map (Fin.ofNat n)) ?_ ?_ ?_⟩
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
      have s : d.getD v.val [] ⊆ (List.range n).filter (adB b1 b2 v) := by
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
three paths and the triangles of the patch, and checks it. A row is one number, the vertex after `u` is its digit `u` in base 256. -/
def dig (R u : ℕ) : ℕ := Nat.mod (Nat.shiftRight R (Nat.mul 8 u)) 256
/-- Row `w`; `G` holds the rows in groups of 16. -/
def gr (G : List ℕ) (w : ℕ) : ℕ := Nat.mod (Nat.shiftRight (List.rec (fun _ => 0) (fun a _ ih k => Nat.rec a (fun k _ => ih k) k) G (Nat.div w 16)) (Nat.mul 2048 (Nat.mod w 16))) (Nat.pow 2 2048)
/-- The neighbours of `v` as a set of bits, and their number. -/
def nb (n b1 b2 v : ℕ) : ℕ := (2^n-1) ^^^ ((1 <<< v) ^^^ ((bif Nat.beq v b1 || (Nat.beq v b2 || Nat.ble n (v+1)) then 0 else 1 <<< (v+1)) ^^^
  (bif Nat.beq v 0 || (Nat.beq v (b1+1) || Nat.beq v (b2+1)) then 0 else 1 <<< (v-1))))
def dn (n b1 b2 v : ℕ) : ℕ := n - 1 - (bif Nat.beq v b1 || (Nat.beq v b2 || Nat.ble n (v+1)) then 0 else 1) -
  (bif Nat.beq v 0 || (Nat.beq v (b1+1) || Nat.beq v (b2+1)) then 0 else 1)
def go (G : List ℕ) (R v s M k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun u a => Nat.beq u s && Nat.beq a M) (fun _ ih u a => Nat.beq (Nat.mod (Nat.shiftRight a u) 2) 0 && fc (dig R u) fun w =>
      Nat.beq (dig (gr G w) v) u && fc (Nat.lor a (Nat.shiftLeft 1 u)) fun a' => ih w a') k
def rowF (n b1 b2 : ℕ) (G : List ℕ) (v : ℕ) : Bool :=
  fc (dn n b1 b2 v) fun d => fc (gr G v) fun R => fc ((v+2)%n) fun s => fc (nb n b1 b2 v) fun M =>
    Nat.ble 2 d && go G R v s M d s 0
def walk (R : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, u => u :: walk R k (dig R u)

lemma walk_len (R k u : ℕ) : (walk R k u).length = k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => simp [walk, ih]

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

lemma nb_ok {n b1 b2 v : ℕ} (hv : v < n) (x : ℕ) : (nb n b1 b2 v).testBit x = true ↔ x < n ∧ Br b1 b2 v x := by
  have e : ∀ (c : Bool) (y : ℕ), (bif c then 0 else 1 <<< y).testBit x = (!c && decide (y = x)) := by
    intro c y; cases c <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]
  have b1' : (Nat.beq v b1 || (Nat.beq v b2 || Nat.ble n (v+1))) = decide (v = b1 ∨ v = b2 ∨ n ≤ v+1) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.ble_eq, decide_eq_true_eq]
  have b2' : (Nat.beq v 0 || (Nat.beq v (b1+1) || Nat.beq v (b2+1))) = decide (v = 0 ∨ v = b1+1 ∨ v = b2+1) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, decide_eq_true_eq]
  have f0 : (1 <<< v).testBit x = decide (v = x) := by rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  unfold nb Br
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, f0, e, e, b1', b2']
  by_cases h1 : x < n <;> by_cases h2 : v = x <;> by_cases h3 : v + 1 = x <;> by_cases h4 : v - 1 = x <;>
    by_cases h5 : v = b1 ∨ v = b2 ∨ n ≤ v+1 <;> by_cases h6 : v = 0 ∨ v = b1+1 ∨ v = b2+1 <;>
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
theorem tableF (n b1 b2 : ℕ) [NeZero n] (G : List ℕ) (h : ∀ v < n, rowF n b1 b2 G v = true) :
    ∃ τ : Fin n → Perm (Fin n), TriRot (fun i j => Br b1 b2 i.val j.val) τ := by
  let w : ℕ → List ℕ := fun v => walk (gr G v) (dn n b1 b2 v) ((v+2)%n)
  let d : List (List ℕ) := (List.range n).map w
  have hd : ∀ v < n, d.getD v [] = w v := by
    intro v hv
    rw [List.getD_eq_getElem _ _ (by simpa [d] using hv)]; simp [d]
  have H : ∀ v < n, 2 ≤ (w v).length ∧ (dig (gr G v))^[dn n b1 b2 v] ((v+2)%n) = (v+2)%n ∧ (w v).Nodup ∧
      (∀ x ∈ w v, dig (gr G (dig (gr G v) x)) v = x) ∧ ∀ x, x ∈ w v ↔ x < n ∧ Br b1 b2 v x := fun v hv => by
    have := h v hv
    simp only [rowF, fc_eq, Bool.and_eq_true, Nat.ble_eq] at this
    obtain ⟨i1, i2, i3, i4⟩ := go_ok _ _ _ _ _ _ _ _ this.2
    refine ⟨by rw [walk_len]; exact this.1, i1, i2, fun x hx => (i3 x hx).1, fun x => ?_⟩
    rw [← nb_ok hv, i4]; simp [w]
  refine table_nat n b1 b2 d fun v hv => ?_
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
  refine ⟨nbn _ a3, a1, fun u hu => ⟨((a5 u).1 hu).1, (adB_iff _ _ _ _).2 ((a5 u).1 hu).2⟩, ?_, fun u hu => ?_⟩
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

lemma pt_ex (p x : ℕ) (l : List (ℕ × ℕ × ℕ)) : ∀ R, ∃ R', ∀ f, pt p x l R f = f R' := by
  induction l with
  | nil => exact fun R => ⟨R, fun f => rfl⟩
  | cons a l ih =>
    intro R; obtain ⟨a, b, c⟩ := a
    unfold pt
    cases Nat.beq a x
    · exact ih R
    · simp only [fc_eq, cond_true]; exact ih _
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
theorem fixed (n b1 b2 m r : ℕ) [NeZero n] (arcs : List (ℕ × ℕ × Bool)) (C D : List (List (ℕ × ℕ))) (E : List (List ℕ)) (A : List (ℕ × ℕ × ℕ))
    (h : inst m r arcs C D E A (fun G => (List.range n).all (rowF n b1 b2 G)) = true) :
    ∃ τ : Fin n → Perm (Fin n), TriRot (fun i j => Br b1 b2 i.val j.val) τ := by
  unfold inst at h
  rw [fc_eq] at h
  obtain ⟨G, hG⟩ := mkG_ex m r _ C D E (rot3 A) (arcL arcs) 0 0 []
  rw [hG] at h
  exact tableF n b1 b2 G fun v hv => List.all_eq_true.1 h v (List.mem_range.2 hv)

/-- Rows given as numbers, grouped by 16. -/
def pk : List ℕ → ℕ → ℕ → List ℕ → (List ℕ → Bool) → Bool
  | [], _, g, G, f => f (G ++ [g])
  | R :: l, i, g, G, f => bif Nat.beq i 15 then fc (g + (R <<< (2048*15))) fun g' => pk l 0 0 (G ++ [g']) f
      else fc (g + (R <<< (2048*i))) fun g' => pk l (i+1) g' G f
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
theorem rowsN (n b1 b2 : ℕ) [NeZero n] (l : List ℕ) (h : pk l 0 0 [] (fun G => (List.range n).all (rowF n b1 b2 G)) = true) :
    ∃ τ : Fin n → Perm (Fin n), TriRot (fun i j => Br b1 b2 i.val j.val) τ := by
  obtain ⟨G, hG⟩ := pk_ex l 0 0 []
  rw [hG] at h
  exact tableF n b1 b2 G fun v hv => List.all_eq_true.1 h v (List.mem_range.2 hv)

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_54 : ∃ τ : Fin 54 → Perm (Fin 54), TriRot (fun i j => Br 2 43 i.val j.val) τ := by
  refine rowsN 54 2 43 [953977189391431140217111473422189082387292823525280370921139163207249433685361782855095232283259271800065473227776041636404920320,569466042034580078327810888884875377697739492332177706513175696673630225271952508469684641151453038093200719457097146819294527488,176706308460659548058358089625670852145179357190455763339871059363636850373691981243413235704936012996954984658804319420921413658,527849266231741437297495430325036907370695783898968413459033258333400072289062368854632483221148076702620942938133380082122305064,2042276951725144406450842345283168064319261583893135148298611311621323017090596005010391489945364364763910236888737684707920392494,1213392124343982458480452353047822629445772309667343286232502036673261272744059482403208085222262093275142085913932780187246201396,2170211735859246486516261704997870225064821264821187717969823242158964376725352333803971152728265062880985723594435094555766955028,2000139991985191924176486288298261154113846133791608617035176285672095038064350113447172904584157207336583385926506344478629697805,1261139499903371603466994229047597276604123373989807187589606028909975214419797361668985035345740021230601245301318630578370652422,1694019389207020723231488064516067073044439933992722041967456853225269592475028878353260763844649075552211776446535275103895630634,1777598046200068511429094789843371441893757289495833483149786361693326216271493114079497018006077358118908060502931436523405647111,2128434356633947978556815191568603386932244858824151522194936008901022266963087819909130201123134798771734166028225794271975245598,308181088320359605803075770659950234839533557480858151855919963088907184956182235141854436700610717159516635015305232542462190115,1435412373476084728680440672072051413906875187148180958172353784566832925159401858838243041034456725414799123298501530075760309552,483015823133201241295322889443670623494034388426067829182371251011313331713914027479333162790125086269589627640334575472556449569,438668253154949928317359501372237802778832236177014299212073961151665557976557998039880118480674952566637634858077461278146703921,396690517756648537648177194097817096370819757852505498629121220680372133979640797427629043084676755885852287296475952382033470748,2559727807586831066907989732445786435385971420368859852203367511686451430189047749317154279551229612311762181520018786270587675,1522932204426755194293031555089878548975968049435401316170777705877908980744467892686521777470037482343212241065087286389871548427,1178027551549818021696422992463450488463046943911777558759965575032332904389413710889382986074887372199436044004538355629498370354,1130309877189998950523190033708128907362352938973409675350378759398600172387171729764675668284799555395828017971484733032671489071,1387042858914062518517259585099950027061324431828321034853013934798060437603554701865733520270002351156487958008987231314538995973,1950565318355839672467420244925252555641834276792294131586798976594491118627981222180666957035168911960178649932613030451604629045,1559807251747418078914746646145123847612006810540079927315346235380435962737832248861528589743543107233943313932588942796803414562,136907457029162636676087348786989174820405081336457210351979972123368352315148225320504683514186834522471790435323863180867742244,611775659232967699921772998910899908556016682553604505223230899215215623858767686786148081584010323773154768189899953727204299011,1046863540097896061371094885304776557854216894324154407483432964173363883424761464759455483545690338884357886775017202794369127428,1734448996385384688283540322888363240861224683076388529977079420914124059594424924838369270190892936973431067468929559243900202265,89045685158072211853546884898704840477774688102246596051365937600275027001262141896440871446600479580525123124007202378562208527,780338904262875833769486236940794910259926622338414525885214058037113390863711669247178180615191541709373106910427098473841887264,917908650980279827506278710794294310295518752065079122602694809179653252081061248329363206342729283246569102348706941465403466796,827727460404575387397005330930033656834774321424778869268261032538492803137020062343572675241230545557143251924987920176879970333,1909441708111650750532580469257306078021334477090133151279196961142013959978912348964450566941816289686866443546685352262240570370,868686449507438653620725601138167193873292319645830950837664596397168220712366726650043505008975486936619806536939131285621387047,2213731012381848467084795007050544055680328689017961430352533510898954435913165659323892294566072752886221492335419542366924051984,1604667093428076902605193187878209199199566590307639394130315293677661951187496569325160077931053638614938858447367694142625881631,1084947614594585555534015345077547344910571379038716088748532138716080092396887216984204069567846767241558477385271125516048270358,743964374413782525227597995500967392404715458003622821202131111366232427537592860361057274423178580670873467467730799798338532375,218649666598840005703090584751983898331514607390062702781892321332796072262672952911524223290355593648804104761468715286924495637,1302409892635578362088947086231128618476543541655448223496876888072688167735303853420169688534294163419276694956640814997872776499,657638327529542437053857814654117643949076794329458161807876382775274800799111987572323181518450978412429635195506385399942619146,696752991237435907486956816749688669404999666396213277929930806265944901163617350657057024109855131513457200044179329596092977938,1350628624725845001341728797553684920717551902085056660877084438829361607852479765006516783066311995504518696943360656834409792805,262833219297587076715716030556129760939601015523093728655315275158313304059809141841913173101416493097434995552136141025907249166,1871362878071704273371157371815739768515545790355782488582026175913338091711187024067265327327404408728078044804306486857380141862,996445402961844163371629792134387825087290992749564402566594876156697823033333242530518838416914443868829601204043672907953672716,1650014946352639390212243136020544928115686007293664024271730210144554638805749519338199888672935529636825857110093360319728913928,1478067709398278490107630615066255688899921595247034739051005345559006340969791618341374703649640430564477302686516467972258858505,46395688972818371552443760073020917394657755589202822341772566009079146324636957247466555474789266241692416372502262911784587027,1825496141974743195945827992313038434663447825833831483219056405794985947145444589084867369667069294415452740645848993611293140779,2080686882887790230595292531329831399282034641761208672083651083282938321821861428209438625792221271001996826448540558359357694761,346583711907937378944415442691221569743852443943326138340340544693985121812142631692599956578709409780778121188160416291735866648,113811828540039447168503014399758274539623626183187873575151343001179138307718185822028035931226842031492207238684703266605,22491509364906649580695761740412718079783086359930892468165794593443163577815605344468995350942963051825786631399467478954001] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_78 : ∃ τ : Fin 78 → Perm (Fin 78), TriRot (fun i j => Br 3 44 i.val j.val) τ := by
  refine rowsN 78 3 44 [8226415395941976500025101322619628604075236420500778254978753767370882769344519355662397953296810998699518239532119636725446696539547307143623681387450024337368308770232502471133233938432,13661969510579066376617371063788893941771840724007802206535819742502438307560086399779316168993805484811433434941376598135955104474686793859619400312605833886414564819613255801104026828800,12809102605604584507324573110698912283585383444676462538973108304860063861287156733165611320268653315292891829397583008315452065315127432847124587631629609630150120951202111984292899848207,3845613510453067677040849043015246859121685731473726797205922214749752793569223888082291394509006788287620885526312880767477099356523361615451396103298871068807805358307312704707503340098,20452099497966229425444818520182327196221906305910859820102569259532788705607479666230403096586470443391994105115012830708375034161509959194376723033175382251562439976336311545067299279919,11724556123252774322394704346904131063685370092908574083740881774485424314230121608534865378699008807137976631072177867817546943115177223250915525431224795676021518126165426521313191075868,6264317088939179998265353019320315458091115237417801571837296908988937797649814561597451177122172879708659133077634916948560663359658342039720847987072211074216757262872644928023389161530,18812990731092758464901210283421684505441339262081234965634709771067718875090725927642320401354496212055294920030300008441539476296117981314078739854152308137851750335187019093626159703822,9594581382548723329103001020709399868285465014576389815645762951364004757911849510146803080657581991511509589722173260578522572166782258590444953746374377142946132288274493109631219222834,17168534778376955072314918713897131033864121730064217908741214068752145770019732264912708453369785007027654282776539403147947360265203313175945634536103864548091035708376744984313437965076,12010387918587226237016890351580032029736302835305702319560626844588253805056462204705560316664408437125537547401401541158175497101799890768952018144410600414848709650078686341864742993718,15280873460627487957304633025260293108283028800433481316459062300212928558045790615151300925314092948452000209498629186622014699778471647627031431643738547273591869748053390264702097894720,1908072492759635030877678851349416896472775753151189684501756239524094397952408610767902372844274324222680001101684385316707396165937825769292286503105284987231562043249066701062591942937,16115914146018212339074563374058533595718737767214988809030015142342920456557925217618497412681747169920712584175532296697671495960205733397426379376608404918811852194907220249960470624039,9017930836680398942624135031162006548173093041700268205391221866429050724666942070290621023776257240954352854852408513990515024883353815702883695410554591028831138008704614692799414274111,5712177811948574030157055383218626084891313892553748846616187871041356039095894805192770699419446937105981678155991356256207972191625351711643002897471042092689611333143573107857931902758,15550824770215394468312871951640722525551892968144834763115429905633721152191197695019906876026818026071245822270301608842819952036249098879304013736422322710956506817325570822336377390115,579123302952945924910013924349633233741488414324572050924835046236000169951956856752069701875462697635367191187231369964483188719239401625692276999448748146357518585530152374659052217882,13391060479068750453244514635635005783313694804505615051465172862871874279710130687591398429684354030960388451976959292281568803553794961000121597120098615324016460026527197793049527005719,10123768731304363900537247543885911700269051186525531222843111100675468954282856729968694154089589075545722424123556003138980686834611322463892447050194910211439460372589136890446212960286,1434360051964195592855456758710783909679403674065074573545672096810371733759837051603213829394853813305970511568517050091810566737231204370356285837500411342185219207175859076089413974318,17960158284137894604526220829091396556774531995304766910874756990646362109759873543781162807713920886740165882960978316697163658860297510935543300985518567924348680188252526497393241900360,4897150939058735311137409195520659215638410242821678894277872848419265036253182459054399551915138207577882184256509043141875136478435831809564048343835379244606256934808451592267952818957,13931978278500092587107225427143911094333227933240168671322464899289009363230630819598303743579907044291163615391522028448284451175269601242091482019278330115352504702846540544508441148969,4381066886682988408527435840811314669019688027485445899577129417716859389781503396550827442690464804596694071295491010396736512929689715172339921296642405735081650615217210486693766572561,318928754220299233727729522568572772521403369954486617690079074824834408722618131650280036164330032060875514890110272466616770233333882451190190645526864845220302360485568376779720306438,15779185189166534102950707311634811471416083995821672741489579502933465203091638030839189066210833471171793393990301891073873552480353676692011512723896479875462270349494504057166105429040,11204936907051806935181776750855801469903563620646992992980719404298925455767546431995463173349919096259752474240211004468644379873632559051669154863497496277008637576188685853698698786827,7084414716596885659161474298532608802899719585713972677291401998866053317186753610923059793301229103082392633462437703647669039296250244475527697332497780927790295200143846192482807723039,16617416463002958107169404897581646128968773748173246366644637322733924318313313669572200464921117729053361805300748971357167263141109227744508867548810936572487482740085341698159750948106,7369270127800122082995262731797472305214295153236438553248571252113483966884714570677698559743724094160279489810348696617230325552804465081404610319724116396973900123726152812405444456013,7656035887294805848723069021525630962552494865531962342015769477059126508669919617963939809274923836731290270813961905151782370785443226665805923186029138341580425004575174336061631501620,14736012893259567840560036251097966106689803966865729382916634924451964358929917610753841472649247333347776042007074966848338139343121004519086210376752043052536778425325713704688065529352,8447364523538880700343381250062618634878605443042721346927767615683892903211325082638462911297299197933491625404282453415700914356334145261517346518679703368312372558019292312298742034709,19333676176749121271537584875390435853357702676329637325980282055453911080857555683966281123558344134524962139077413165962592741190684432716501699517482114693119692399967246598706095985411,7943787415276706151462429082026460379402803437216428005472957180644995197060316880402896909976421319767504744855066429830517596456326738548502162600170132621196933352955497395197721510693,10611295624989075203486218774698091206822687503693404937221938552443311280324679085139759331949095867957876179092079825298852068045313500039292764865781050413335622186025856873094732329035,18289318707493757161602420442687873787761014010449043187173938866463838755896386749483880240528869399484071603542899738734748955572592286820959107036240088809219384947210703218526224975392,9324854071267341074913475789287367389316001148415212423985175761700643817329775785519884075203689436671093452400523288615134544982137375847069170230633687165068589599758230999465892124679,3581198988214605475196791262429184278099115286489751663767203919200016439925334396100478963303730030891612364890042834926259522720791604771063641742082610262262048711580758429907647206956,16879591121684154810945721574472720179806346872441566522352535941424284412446780582718773310460338787875298163313640774166080817734686421788067608041185450987314094794553235482936520739088,12246075714926725142066106749535887099159426646410274503890983761068744930458934559268676361606221348490588332731075446186300546243858895445920512057248862687229688287850438502137532333385,1646819071116794131503080511675112023583478689914074408036367060683819017411188552574475484835243327836782214324538640009196934158097085444817393491701282765858308014581849577579656721697,12581895928057351620327229094029656580204644155261839124630088620846206687158022447024921818091047114278597713834077850610247382326799157244548786863597250387822437820458000450890094035219,17696476912838563779036126013785883204268811674042524809077044555652446846749163886986651274705681694345959249162620670982197948926526696054239615732011522481856165122616524081653064681986,17462800574037861769656601769813782400289460029613213762728735615972141283675085487004270001313730138165915284886108711983368981332216508157208145752543360383803394887605591937087058871592,2200222767596165834833192189262015141577091825218630182736646492232522898872021946690361526377381649835857709909856846162417548386467369241187733633347176887125979203985730134878407430660,16355955760664063449437782289076397674486472628432246330776642752122067724003810810973881638499957737530892782562864850960441895731314743191625371079706443845781045192226581243933682907922,4635835019012198971529961612716921822461052261201426143825391388853482744420958372069464247608962050289634134229373175276567785878225452147791588803108429462670500568564475095642337125194,20123873545617300567351511750294206310226427934815900325004225698100170140454653701593821693278144417179029848505210716294121405482770454533438071769042290157050340833352300676518204806936,19875250183250912165222342148376571884396689141890257413907658094945122055809879454307587321044556263863668805166177030635609883488596737052838575238524367109560787927325498404316875803938,19597934700805586530163693232753500399996256075175536868310477434958139939184741651531303148196990549243267625952293607454449734581375563586250829218663551753249087773153383387847882062905,6042528899611127817282170311312811663535398401985954281285458160294370272424751421263986335844469770088541437127787053617805983378431556503788689673327918650563592569782579776450211034667,18565526184821579016740298382638940747082470170202071514598776149226789131680969060575881044625964065290760309548202101077142985778742994092455022621525892222516958302913043224928182671894,10885333309706061443165039452401060528231602152449625131518009960476974101658771541606388365208818611985250077966659605463140252984654318769421601532483520502661224866166662518849157350186,75493194150689703944306841444615748391292304135477755718136033321642357698576455874245314882093401455141204938742501321472551102184414761823773111219213052122744052657080137007124454718,3285619869693208191696348228464824439867107218862689173016921216345199740872004838921635258067623811587908408002418859171266353735910232386981438159103811726243616045422874167600169754945,5516540410034319070761715470750175310411505425932148832039917709527334023650342439420271727798886394681699731758518889822184749459792902725395033098651519894952593446467937417946311239707,13093626947314781158808372635800770990507236103667094016250888066383456968580701535464393637534214291324373131519294799458969045648710042645851001287027776467774374223515321627169692781109,1154856250970452876599265871580629961375766286816016845500343908493152194683849478701565750524457612496282463640009495729931091092869632079738301958251678567930703968448962852011992891916,14188862098853982734474290132730070749498285534838618972047362351715514320526037764500046262114996549848595632826871723539415264729070860637251138337565842499984947769773230121112912611123,6819999415308482885813967303705837867973579470257948357383653851795052160267328655168192905088308768604299964724727319952403409755786158151964960440136063285898824355764812755965520071750,5227663940059888409872420897194038973749566489097582045668530113290425786581072209067446506724926564393515324205009183982004773948750789062679022893044716333681425552521193099022216209467,3034060365029593819642204813916389681690371782623400700787921564968862920753025902784411606480044220936527031552847874819740901761572211043513755553138811877435836817482631744747712945219,19052202638157793268377442274442248839911482451030203556290245741347841162894311327369367386085107788847491159333961820491136063765041594597277291205811703606819529676716138473785525406796,11455792290728748181725448548921630764376986505871047084273034924477583757409036632443659322832014983188714169461607795340614313968351095862891764390060881833951770738934199564471541508413,2751374685787061725735199768652235748232526988482026775489532925772659607459244364831263440323852348596049773991715613928606344654172179371787767200107265856020582478656841020894664141860,870113090367252577804211732430306526360391291498643455210725266287314329208491138599322283436195447312144701843627490907867847469732364891712718249355132520346553429819185253957451595847,6537520885129561832987198306718819752481778532551204318543627716651399124720490470863677018043127665569649028395844431912324934925629804924313980117822891262454830185585291692445470033669,10371054926348800536689091592239586162225156354517327163194644080404460675778980087864635234302599188587685371067065987866577099075333576604741619797803938913338905984407038330747221515836,8766072556399170157099280030994714894133734079314489336325743727460821742965101975007989253101785446406824044843912434843542238853994689187755358167135169449596583063784066509478352784708,14466207222894868728937640196313684514281387270364546555191667607524886655208654829584769055813785979302877455449533549215761424933793654455599966837185689829428383743880767800375580888605,14960270184398154754485954350321271962959503282253081439644618532112298976120425615437951939037838694582523757959064250119284799432343714903129296487139556167365055186282049989222265922057,9860199230726549768147532161845806223968504911268442544935813323518696455383053139172081198926776225163385999959784633149125716135471293179585482171771386664282258270882923921440910355269,2480414426470892905509674155680217392549890714174262062033178216769072893544479383741393096091015030271803389179920730357053715849449917509260016423558689913986062138613523124072273615661,4079139788135878649758108522739123176749058170671389224065156608903075593324481410997190034179474535830588856280494784696144558328076946060282918810768148847564335386481409733486894527288,619554794330933715809183934627648331072376907844686871102769032633041129172853632355318090983981230642567731783832125029389342374261052415147400501194082271543246098009435600719665,17395483965959639054407149774296430578676380217805617815703073683120556948103657279769021107283709881271019575195278175129340287253953231143377254170304508883830002288515825961867575] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_102 : ∃ τ : Fin 102 → Perm (Fin 102), TriRot (fun i j => Br 15 79 i.val j.val) τ := by
  refine fixed 102 15 79 96 2
    [(78,16,true),(30,16,true),(99,1,true),(96,1,true),(100,1,true),(98,1,true),(97,1,true),(95,2,false),(47,2,false),(75,2,false),(24,6,true),(76,2,true),(72,2,true),(0,24,true),(101,1,true),(49,2,false),(50,22,true)]
    [[(2,56),(4,29),(6,77),(7,52),(8,31),(9,60),(10,79),(11,64),(12,33),(13,68),(14,81),(15,72),(16,35),(17,76),(18,83),(19,80),(20,37),(21,84),(22,85),(23,88),(24,39),(25,92),(26,87),(28,41),(29,3),(30,89),(31,6),(32,43),(33,10),(34,91),(35,14),(36,45),(37,18),(38,93),(39,22),(40,42),(41,26),(42,38),(43,30),(44,51),(45,34),(46,27),(47,40),(48,2),(50,48),(52,9),(53,44),(54,94),(55,58),(56,7),(57,62),(58,4),(59,66),(60,57),(61,70),(62,11),(63,74),(64,59),(65,78),(66,13),(67,82),(68,61),(69,86),(70,15),(71,90),(72,63),(74,17),(75,53),(76,65),(77,50),(78,19),(79,8),(80,67),(81,12),(82,21),(83,16),(84,69),(85,20),(86,23),(87,24),(88,71),(89,28),(90,25),(91,32),(92,54),(93,36),(94,46)],[(2,82),(3,41),(4,52),(5,39),(6,28),(7,37),(8,62),(9,35),(10,30),(11,33),(12,64),(13,31),(14,16),(15,29),(16,46),(17,27),(18,14),(19,25),(20,86),(22,90),(24,50),(25,17),(26,72),(27,15),(28,20),(29,13),(30,80),(31,11),(32,44),(33,9),(34,42),(35,7),(36,12),(37,5),(38,2),(39,3),(40,6),(42,10),(43,22),(44,48),(45,89),(46,70),(48,92),(50,66),(51,87),(52,84),(53,85),(54,88),(55,83),(56,18),(57,81),(58,40),(59,79),(60,58),(61,77),(62,56),(63,75),(64,54),(65,73),(66,76),(67,71),(68,74),(69,19),(70,67),(71,65),(72,60),(73,63),(74,21),(75,61),(76,8),(77,59),(78,38),(79,57),(80,94),(81,55),(82,4),(83,53),(84,24),(85,51),(86,32),(87,43),(88,68),(89,49),(90,34),(92,78),(93,26),(94,36)]]
    [[(3,99),(5,96),(27,101),(49,98),(51,97),(73,100),(96,55),(97,5),(98,47),(99,49),(100,75),(101,73)],[(21,100),(23,101),(41,96),(47,99),(49,98),(91,97),(96,91),(97,45),(98,47),(99,93),(100,23),(101,69)]]
    [[5,41],[51,91],[49,49],[3,47],[73,21],[27,23]]
    [(0,25,95),(0,95,92),(0,97,49),(0,99,100),(0,101,5),(1,68,20),(1,70,68),(1,71,72),(3,70,22),(3,72,70),(3,73,74),(5,28,74),(5,72,24),(5,74,72),(5,75,76),(5,101,97),(7,74,26),(7,76,74),(7,77,78),(20,24,23),(20,47,70),(20,49,22),(20,68,49),(20,70,101),(22,49,72),(22,68,71),(22,72,101),(22,99,68),(23,24,49),(23,46,92),(23,90,42),(23,92,90),(23,93,94),(25,92,44),(25,94,92),(26,30,29),(26,53,76),(26,55,28),(26,74,55),(26,76,101),(28,101,74),(29,30,55),(29,98,99),(42,45,92),(42,46,45),(42,71,44),(42,90,71),(42,92,99),(44,48,47),(44,73,46),(44,90,97),(44,92,73),(44,94,49),(44,95,90),(44,97,94),(45,46,71),(46,50,49),(46,101,92),(47,48,73),(47,98,101),(47,101,99),(49,50,75),(49,97,99),(53,94,101),(53,101,96),(68,72,71),(70,74,73),(71,94,99),(71,99,101),(72,76,75),(72,97,96),(73,100,101),(74,78,77),(76,99,98),(77,96,97),(90,94,93),(94,96,98),(96,101,98),(97,100,99),(97,101,100)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_126 : ∃ τ : Fin 126 → Perm (Fin 126), TriRot (fun i j => Br 21 97 i.val j.val) τ := by
  refine fixed 126 21 97 120 2
    [(96,22,true),(36,22,true),(123,1,true),(120,1,true),(124,1,true),(122,1,true),(121,1,true),(119,2,false),(59,2,false),(93,2,false),(30,6,true),(94,2,true),(90,2,true),(0,30,true),(125,1,true),(61,2,false),(62,28,true)]
    [[(2,68),(4,35),(6,95),(7,64),(8,37),(9,72),(10,97),(11,76),(12,39),(13,80),(14,99),(15,84),(16,41),(17,88),(18,101),(19,92),(20,43),(21,96),(22,103),(23,100),(24,45),(25,104),(26,105),(27,108),(28,47),(29,112),(30,107),(31,116),(32,49),(34,109),(35,3),(36,51),(37,6),(38,111),(39,10),(40,53),(41,14),(42,113),(43,18),(44,55),(45,22),(46,115),(47,26),(48,57),(49,30),(50,117),(51,34),(52,54),(53,38),(54,50),(55,42),(56,63),(57,46),(58,33),(59,52),(60,2),(62,60),(64,9),(65,56),(66,118),(67,70),(68,7),(69,74),(70,4),(71,78),(72,69),(73,82),(74,11),(75,86),(76,71),(77,90),(78,13),(79,94),(80,73),(81,98),(82,15),(83,102),(84,75),(85,106),(86,17),(87,110),(88,77),(89,114),(90,19),(92,79),(93,65),(94,21),(95,62),(96,81),(97,8),(98,23),(99,12),(100,83),(101,16),(102,25),(103,20),(104,85),(105,24),(106,27),(107,28),(108,87),(109,32),(110,29),(111,36),(112,89),(113,40),(114,31),(115,44),(116,66),(117,48),(118,58)],[(2,102),(3,53),(4,64),(5,51),(6,34),(7,49),(8,76),(9,47),(10,36),(11,45),(12,78),(13,43),(14,38),(15,41),(16,80),(17,39),(18,20),(19,37),(20,58),(21,35),(22,18),(23,33),(24,106),(25,31),(26,110),(28,114),(30,62),(31,23),(32,90),(33,21),(34,26),(35,19),(36,24),(37,17),(38,100),(39,15),(40,56),(41,13),(42,54),(43,11),(44,52),(45,9),(46,16),(47,7),(48,2),(49,5),(50,6),(51,3),(52,10),(54,14),(55,28),(56,60),(57,113),(58,88),(60,116),(62,82),(63,111),(64,104),(65,109),(66,108),(67,107),(68,112),(69,105),(70,22),(71,103),(72,50),(73,101),(74,72),(75,99),(76,70),(77,97),(78,68),(79,95),(80,66),(81,93),(82,96),(83,91),(84,94),(85,89),(86,92),(87,25),(88,85),(89,83),(90,74),(91,81),(92,27),(93,79),(94,8),(95,77),(96,12),(97,75),(98,48),(99,73),(100,118),(101,71),(102,4),(103,69),(104,30),(105,67),(106,40),(107,65),(108,84),(109,63),(110,42),(111,55),(112,86),(113,61),(114,44),(116,98),(117,32),(118,46)]]
    [[(3,123),(5,120),(33,125),(61,122),(63,121),(91,124),(120,67),(121,5),(122,59),(123,61),(124,93),(125,91)],[(27,124),(29,125),(53,120),(59,123),(61,122),(115,121),(120,115),(121,57),(122,59),(123,117),(124,29),(125,87)]]
    [[5,53],[63,115],[61,61],[3,59],[91,27],[33,29]]
    [(0,31,119),(0,119,116),(0,121,61),(0,123,124),(0,125,5),(1,86,26),(1,88,86),(1,89,90),(3,88,28),(3,90,88),(3,91,92),(5,34,92),(5,90,30),(5,92,90),(5,93,94),(5,125,121),(7,92,32),(7,94,92),(7,95,96),(26,30,29),(26,59,88),(26,61,28),(26,86,61),(26,88,125),(28,61,90),(28,86,89),(28,90,125),(28,123,86),(29,30,61),(29,58,116),(29,114,54),(29,116,114),(29,117,118),(31,116,56),(31,118,116),(32,36,35),(32,65,94),(32,67,34),(32,92,67),(32,94,125),(34,125,92),(35,36,67),(35,122,123),(54,57,116),(54,58,57),(54,89,56),(54,114,89),(54,116,123),(56,60,59),(56,91,58),(56,114,121),(56,116,91),(56,118,61),(56,119,114),(56,121,118),(57,58,89),(58,62,61),(58,125,116),(59,60,91),(59,122,125),(59,125,123),(61,62,93),(61,121,123),(65,118,125),(65,125,120),(86,90,89),(88,92,91),(89,118,123),(89,123,125),(90,94,93),(90,121,120),(91,124,125),(92,96,95),(94,123,122),(95,120,121),(114,118,117),(118,120,122),(120,125,122),(121,124,123),(121,125,124)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_150 : ∃ τ : Fin 150 → Perm (Fin 150), TriRot (fun i j => Br 27 115 i.val j.val) τ := by
  refine fixed 150 27 115 144 2
    [(114,28,true),(42,28,true),(147,1,true),(144,1,true),(148,1,true),(146,1,true),(145,1,true),(143,2,false),(71,2,false),(111,2,false),(36,6,true),(112,2,true),(108,2,true),(0,36,true),(149,1,true),(73,2,false),(74,34,true)]
    [[(2,80),(4,41),(6,113),(7,76),(8,43),(9,84),(10,115),(11,88),(12,45),(13,92),(14,117),(15,96),(16,47),(17,100),(18,119),(19,104),(20,49),(21,108),(22,121),(23,112),(24,51),(25,116),(26,123),(27,120),(28,53),(29,124),(30,125),(31,128),(32,55),(33,132),(34,127),(35,136),(36,57),(37,140),(38,129),(40,59),(41,3),(42,131),(43,6),(44,61),(45,10),(46,133),(47,14),(48,63),(49,18),(50,135),(51,22),(52,65),(53,26),(54,137),(55,30),(56,67),(57,34),(58,139),(59,38),(60,69),(61,42),(62,141),(63,46),(64,66),(65,50),(66,62),(67,54),(68,75),(69,58),(70,39),(71,64),(72,2),(74,72),(76,9),(77,68),(78,142),(79,82),(80,7),(81,86),(82,4),(83,90),(84,81),(85,94),(86,11),(87,98),(88,83),(89,102),(90,13),(91,106),(92,85),(93,110),(94,15),(95,114),(96,87),(97,118),(98,17),(99,122),(100,89),(101,126),(102,19),(103,130),(104,91),(105,134),(106,21),(107,138),(108,93),(110,23),(111,77),(112,95),(113,74),(114,25),(115,8),(116,97),(117,12),(118,27),(119,16),(120,99),(121,20),(122,29),(123,24),(124,101),(125,28),(126,31),(127,32),(128,103),(129,36),(130,33),(131,40),(132,105),(133,44),(134,35),(135,48),(136,107),(137,52),(138,37),(139,56),(140,78),(141,60),(142,70)],[(2,122),(3,65),(4,76),(5,63),(6,40),(7,61),(8,90),(9,59),(10,42),(11,57),(12,92),(13,55),(14,44),(15,53),(16,94),(17,51),(18,46),(19,49),(20,96),(21,47),(22,24),(23,45),(24,70),(25,43),(26,22),(27,41),(28,126),(29,39),(30,130),(31,37),(32,134),(34,138),(36,74),(37,29),(38,108),(39,27),(40,32),(41,25),(42,30),(43,23),(44,28),(45,21),(46,120),(47,19),(48,68),(49,17),(50,66),(51,15),(52,64),(53,13),(54,62),(55,11),(56,20),(57,9),(58,2),(59,7),(60,6),(61,5),(62,10),(63,3),(64,14),(66,18),(67,34),(68,72),(69,137),(70,106),(72,140),(74,98),(75,135),(76,124),(77,133),(78,128),(79,131),(80,132),(81,129),(82,136),(83,127),(84,26),(85,125),(86,60),(87,123),(88,86),(89,121),(90,84),(91,119),(92,82),(93,117),(94,80),(95,115),(96,78),(97,113),(98,116),(99,111),(100,114),(101,109),(102,112),(103,107),(104,110),(105,31),(106,103),(107,101),(108,88),(109,99),(110,33),(111,97),(112,8),(113,95),(114,12),(115,93),(116,16),(117,91),(118,58),(119,89),(120,142),(121,87),(122,4),(123,85),(124,36),(125,83),(126,48),(127,81),(128,100),(129,79),(130,50),(131,77),(132,102),(133,75),(134,52),(135,67),(136,104),(137,73),(138,54),(140,118),(141,38),(142,56)]]
    [[(3,147),(5,144),(39,149),(73,146),(75,145),(109,148),(144,79),(145,5),(146,71),(147,73),(148,111),(149,109)],[(33,148),(35,149),(65,144),(71,147),(73,146),(139,145),(144,139),(145,69),(146,71),(147,141),(148,35),(149,105)]]
    [[5,65],[75,139],[73,73],[3,71],[109,33],[39,35]]
    [(0,37,143),(0,143,140),(0,145,73),(0,147,148),(0,149,5),(1,104,32),(1,106,104),(1,107,108),(3,106,34),(3,108,106),(3,109,110),(5,40,110),(5,108,36),(5,110,108),(5,111,112),(5,149,145),(7,110,38),(7,112,110),(7,113,114),(32,36,35),(32,71,106),(32,73,34),(32,104,73),(32,106,149),(34,73,108),(34,104,107),(34,108,149),(34,147,104),(35,36,73),(35,70,140),(35,138,66),(35,140,138),(35,141,142),(37,140,68),(37,142,140),(38,42,41),(38,77,112),(38,79,40),(38,110,79),(38,112,149),(40,149,110),(41,42,79),(41,146,147),(66,69,140),(66,70,69),(66,107,68),(66,138,107),(66,140,147),(68,72,71),(68,109,70),(68,138,145),(68,140,109),(68,142,73),(68,143,138),(68,145,142),(69,70,107),(70,74,73),(70,149,140),(71,72,109),(71,146,149),(71,149,147),(73,74,111),(73,145,147),(77,142,149),(77,149,144),(104,108,107),(106,110,109),(107,142,147),(107,147,149),(108,112,111),(108,145,144),(109,148,149),(110,114,113),(112,147,146),(113,144,145),(138,142,141),(142,144,146),(144,149,146),(145,148,147),(145,149,148)] ?_
  decide +kernel

end C7
end

section
open OMA.S_oeis_a394083
/-- The cycle complement of order `n`, n % 24 = 6, has a rotation with the step's number of faces. -/
theorem famA (n : ℕ) (hn : 43 ≤ n) (h : n % 24 = 6) :
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 3) / 3 := by
  have G : ∃ b1 b2, 1 ≤ b1 ∧ b1 + 2 ≤ b2 ∧ b2 + 3 ≤ n ∧ ∃ τ : Fin n → Equiv.Perm (Fin n), TriRot (fun i j => C7.Br b1 b2 i.val j.val) τ := by
    rcases (show n = 54 ∨ n = 78 ∨ n = 102 ∨ n = 126 ∨ n = 150 ∨ 174 ≤ n by omega) with e | e | e | e | e | e
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_54⟩ <;> omega
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_78⟩ <;> omega
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_102⟩ <;> omega
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_126⟩ <;> omega
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_150⟩ <;> omega
    · obtain ⟨q, rfl⟩ : ∃ q, n = 24*q+6 := ⟨(n-6)/24, by omega⟩
      refine ⟨_, _, ?_, ?_, ?_, C6.A.result q (by omega)⟩ <;> omega
  obtain ⟨b1, b2, h1, h2, h3, τ, hτ⟩ := G
  obtain ⟨r, hr, hf⟩ := Del.cycle_of_br (by omega) ⟨h1, h2, h3⟩ τ hτ.cyc hτ.supp hτ.tri
  exact ⟨r, hr, by omega⟩
end

end Cyc3A

theorem OMA.solution : OMA.R_oeis_a394083_R1_H3_R1_H2_R1.H1 := by
  intro n hn h
  exact Cyc3A.famA n hn h
