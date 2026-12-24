import OMAReductions.R_oeis_a394083_R1_H3_R1_H2_R1
import Mathlib

-- Step oeis-a394083.R1.H3.R1.H2.R1.H4: hypothesis H4 of reduction oeis-a394083.R1.H3.R1.H2.R1
-- Credit: @doncan-orozco

/-! The complement of the n-cycle for n % 36 = 27. A cyclic pattern of index two or three on a ring
with six further vertices, patched, gives a triangular rotation system of K_n minus three paths; deleting three
disjoint edges leaves the cycle complement with the required number of faces. Small orders are given as tables. -/

namespace Cyc3D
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

def dom (m x : ℕ) : Prop := (2 ≤ x ∧ x + 2 ≤ m) ∨ (m ≤ x ∧ x < m + 6)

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
  A : ∀ j < 6, ∀ p < 3, 2 ≤ D j p ∧ D j p + 2 ≤ m ∧ D j p % 3 = D j 0 % 3 ∧ D j p % 3 ≠ 0 ∧ ph ((p + D j p) % 3) (m + j) = m - D j p
  S : ∀ j < 6, Nat.gcd (D j 0 + D j 1 + D j 2) m = 3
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
lemma tri2 {m : ℕ} {ph D : ℕ → ℕ → ℕ} (ev : m % 3 = 0) {j p d p' : ℕ} (hj : j < 6)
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
lemma gcd_three {S m : ℕ} (A B c : ℕ) (h : A*S = B*m + c ∨ B*m = A*S + c)
    (h2 : m % 2 = 1 ∧ m % 3 = 0 ∧ S % 3 = 0) (hc : c = 3 ∨ c = 6 ∨ c = 12 ∨ c = 24 ∨ c = 48 ∨ c = 9 ∧ S % 9 ≠ 0) : Nat.gcd S m = 3 := by
  have g1 := Nat.gcd_dvd_left S m
  have g2 := Nat.gcd_dvd_right S m
  have g3 : 3 ∣ Nat.gcd S m := Nat.dvd_gcd (by omega) (by omega)
  have g4 : Nat.gcd S m ∣ c := by
    rcases h with h | h
    · exact (Nat.dvd_add_right (g2.mul_left B)).1 (h ▸ g1.mul_left A)
    · exact (Nat.dvd_add_right (g1.mul_left A)).1 (h ▸ g2.mul_left B)
  have g5 := Nat.le_of_dvd (by omega) g4
  generalize Nat.gcd S m = g at *
  have : g ≤ 48 := by omega
  interval_cases g <;> omega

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
        have : y < m + 6 := by unfold dom at f1; omega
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
lemma cyc_ring {v : ℕ} (hv : v < m) (g : Perm (Fin (m+6))) (hg : ∀ u, (g u).val = fB m ph D v u.val) :
    g.IsCycle := by
  have big := B.big
  have hp : v % 3 < 3 := Nat.mod_lt _ (by omega)
  -- the vertex at the dart `x`
  let dc : ℕ → ℕ := fun x => if x < m then up m v x else x
  have dl : ∀ x, dom m x → dc x < m + 6 := by
    intro x hx; simp only [dc]; unfold up dom at *; split_ifs <;> omega
  have hn : 0 < m + 6 := by omega
  let pt : ℕ → Fin (m+6) := fun x => ⟨dc x % (m+6), Nat.mod_lt _ hn⟩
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
lemma cyc_apex {v : ℕ} (hv : m ≤ v) (hv' : v < m + 6) (g : Perm (Fin (m+6)))
    (hg : ∀ u, (g u).val = fB m ph D v u.val) : g.IsCycle := by
  have big := B.big; have ev := B.ev
  have hj : v - m < 6 := by omega
  obtain ⟨a1, a2, _, a4, _⟩ := B.A _ hj 0 (by omega)
  obtain ⟨b1, b2, b3, b4, _⟩ := B.A _ hj 1 (by omega)
  obtain ⟨c1, c2, c3, c4, _⟩ := B.A _ hj 2 (by omega)
  have hS := B.S _ hj
  set d0 := D (v-m) 0
  set d1 := D (v-m) 1
  set d2 := D (v-m) 2
  have hn : 0 < m := by omega
  let pt : ℕ → Fin (m+6) := fun x => ⟨x % m, by have := Nat.mod_lt x hn; omega⟩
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
namespace C3.D
open C7

def ph0 (q x : ℕ) : ℕ :=
  if x < 21*q+13 then
    if x < 9*q+7 then
      if x < 6*q+4 then
        if 4 ≤ x ∧ x ≤ 6*q ∧ (x-(4))%2 = 0 then 9*q+8 + 1*((x-(4))/2) else
        if 3 ≤ x ∧ x ≤ 6*q+1 ∧ (x-(3))%2 = 0 then 15*q+11 + 1*((x-(3))/2) else
        if x = 2 then 9*q+7 else
        if x = 6*q+3 then 27*q+15 else
        if x = 6*q+2 then 21*q+12 else
        x
      else
        if 6*q+6 ≤ x ∧ x ≤ 9*q+4 ∧ ((9*q+4)-x)%1 = 0 then 36*q+17 - 2*(((9*q+4)-x)) else
        if x = 6*q+5 then 6*q+3 else
        if x = 6*q+4 then 30*q+17 else
        if x = 9*q+6 then 15*q+9 else
        if x = 9*q+5 then 36*q+23 else
        x
    else
      if x < 15*q+10 then
        if 9*q+7 ≤ x ∧ x ≤ 12*q+6 ∧ (x-(9*q+7))%1 = 0 then 3 + 2*((x-(9*q+7))) else
        if 12*q+9 ≤ x ∧ x ≤ 15*q+8 ∧ ((15*q+8)-x)%1 = 0 then 36*q+18 - 2*(((15*q+8)-x)) else
        if x = 12*q+7 then 24*q+14 else
        if x = 15*q+9 then 21*q+11 else
        if x = 12*q+8 then 36*q+21 else
        x
      else
        if 18*q+11 ≤ x ∧ x ≤ 21*q+10 ∧ ((21*q+10)-x)%1 = 0 then 21*q+13 + 1*(((21*q+10)-x)) else
        if 15*q+11 ≤ x ∧ x ≤ 18*q+9 ∧ (x-(15*q+11))%1 = 0 then 15*q+7 - 1*((x-(15*q+11))) else
        if x = 18*q+10 then 27*q+16 else
        if x = 21*q+12 then 30*q+18 else
        if x = 15*q+10 then 36*q+22 else
        if x = 21*q+11 then 36*q+24 else
        x
  else
    if x < 30*q+18 then
      if x < 27*q+14 then
        if 24*q+15 ≤ x ∧ x ≤ 27*q+13 ∧ ((27*q+13)-x)%1 = 0 then 27*q+17 + 1*(((27*q+13)-x)) else
        if 21*q+14 ≤ x ∧ x ≤ 24*q+12 ∧ (x-(21*q+14))%1 = 0 then 4 + 2*((x-(21*q+14))) else
        if x = 24*q+13 then 30*q+16 else
        if x = 24*q+14 then 9*q+6 else
        if x = 21*q+13 then 12*q+7 else
        x
      else
        if 27*q+17 ≤ x ∧ x ≤ 30*q+16 ∧ (x-(27*q+17))%1 = 0 then 27*q+14 - 1*((x-(27*q+17))) else
        if x = 30*q+17 then 30*q+19 else
        if x = 27*q+15 then 15*q+8 else
        if x = 27*q+16 then 6*q+4 else
        if x = 27*q+14 then 6*q+2 else
        x
    else
      if x < 36*q+20 then
        if 30*q+20 ≤ x ∧ x ≤ 36*q+18 ∧ ((36*q+18)-x)%2 = 0 then 9*q+4 - 1*(((36*q+18)-x)/2) else
        if 30*q+21 ≤ x ∧ x ≤ 36*q+17 ∧ ((36*q+17)-x)%2 = 0 then 21*q+10 - 1*(((36*q+17)-x)/2) else
        if x = 30*q+18 then 2 else
        if x = 36*q+19 then 36*q+25 else
        if x = 30*q+19 then 36*q+26 else
        x
      else
        if x = 36*q+21 then 24*q+13 else
        if x = 36*q+22 then 12*q+8 else
        if x = 36*q+23 then 15*q+10 else
        if x = 36*q+24 then 36*q+19 else
        if x = 36*q+25 then 18*q+11 else
        if x = 36*q+26 then 9*q+5 else
        x

def ph1 (q x : ℕ) : ℕ :=
  if x < 21*q+13 then
    if x < 9*q+7 then
      if x < 6*q+4 then
        if 4 ≤ x ∧ x ≤ 6*q ∧ (x-(4))%2 = 0 then 9*q+8 + 1*((x-(4))/2) else
        if 3 ≤ x ∧ x ≤ 6*q+1 ∧ (x-(3))%2 = 0 then 15*q+11 + 1*((x-(3))/2) else
        if x = 6*q+3 then 12*q+8 else
        if x = 6*q+2 then 36*q+19 else
        if x = 2 then 36*q+24 else
        x
      else
        if 6*q+6 ≤ x ∧ x ≤ 9*q+4 ∧ ((9*q+4)-x)%1 = 0 then 36*q+17 - 2*(((9*q+4)-x)) else
        if x = 6*q+5 then 30*q+18 else
        if x = 9*q+6 then 18*q+11 else
        if x = 9*q+5 then 27*q+15 else
        if x = 6*q+4 then 36*q+26 else
        x
    else
      if x < 15*q+10 then
        if 9*q+7 ≤ x ∧ x ≤ 12*q+6 ∧ (x-(9*q+7))%1 = 0 then 3 + 2*((x-(9*q+7))) else
        if 12*q+9 ≤ x ∧ x ≤ 15*q+8 ∧ ((15*q+8)-x)%1 = 0 then 36*q+18 - 2*(((15*q+8)-x)) else
        if x = 12*q+7 then 24*q+14 else
        if x = 15*q+9 then 9*q+5 else
        if x = 12*q+8 then 36*q+21 else
        x
      else
        if 18*q+11 ≤ x ∧ x ≤ 21*q+10 ∧ ((21*q+10)-x)%1 = 0 then 21*q+13 + 1*(((21*q+10)-x)) else
        if 15*q+11 ≤ x ∧ x ≤ 18*q+9 ∧ (x-(15*q+11))%1 = 0 then 15*q+7 - 1*((x-(15*q+11))) else
        if x = 15*q+10 then 6*q+4 else
        if x = 21*q+12 then 12*q+7 else
        if x = 18*q+10 then 36*q+22 else
        if x = 21*q+11 then 36*q+23 else
        x
  else
    if x < 30*q+18 then
      if x < 27*q+14 then
        if 24*q+15 ≤ x ∧ x ≤ 27*q+13 ∧ ((27*q+13)-x)%1 = 0 then 27*q+17 + 1*(((27*q+13)-x)) else
        if 21*q+14 ≤ x ∧ x ≤ 24*q+12 ∧ (x-(21*q+14))%1 = 0 then 4 + 2*((x-(21*q+14))) else
        if x = 24*q+13 then 30*q+17 else
        if x = 24*q+14 then 9*q+6 else
        if x = 21*q+13 then 15*q+10 else
        x
      else
        if 27*q+17 ≤ x ∧ x ≤ 30*q+16 ∧ (x-(27*q+17))%1 = 0 then 27*q+14 - 1*((x-(27*q+17))) else
        if x = 27*q+14 then 27*q+16 else
        if x = 27*q+16 then 15*q+9 else
        if x = 27*q+15 then 15*q+8 else
        if x = 30*q+17 then 21*q+12 else
        x
    else
      if x < 36*q+20 then
        if 30*q+20 ≤ x ∧ x ≤ 36*q+18 ∧ ((36*q+18)-x)%2 = 0 then 9*q+4 - 1*(((36*q+18)-x)/2) else
        if 30*q+21 ≤ x ∧ x ≤ 36*q+17 ∧ ((36*q+17)-x)%2 = 0 then 21*q+10 - 1*(((36*q+17)-x)/2) else
        if x = 30*q+18 then 30*q+16 else
        if x = 36*q+19 then 6*q+3 else
        if x = 30*q+19 then 36*q+25 else
        x
      else
        if x = 36*q+21 then 24*q+13 else
        if x = 36*q+22 then 21*q+11 else
        if x = 36*q+23 then 30*q+19 else
        if x = 36*q+24 then 9*q+7 else
        if x = 36*q+25 then 2 else
        if x = 36*q+26 then 6*q+2 else
        x

def ph2 (q x : ℕ) : ℕ :=
  if x < 21*q+13 then
    if x < 9*q+7 then
      if x < 6*q+4 then
        if 4 ≤ x ∧ x ≤ 6*q ∧ (x-(4))%2 = 0 then 9*q+8 + 1*((x-(4))/2) else
        if 3 ≤ x ∧ x ≤ 6*q+1 ∧ (x-(3))%2 = 0 then 15*q+11 + 1*((x-(3))/2) else
        if x = 2 then 6*q+4 else
        if x = 6*q+3 then 15*q+9 else
        if x = 6*q+2 then 36*q+23 else
        x
      else
        if 6*q+6 ≤ x ∧ x ≤ 9*q+4 ∧ ((9*q+4)-x)%1 = 0 then 36*q+17 - 2*(((9*q+4)-x)) else
        if x = 9*q+5 then 36*q+19 else
        if x = 6*q+4 then 12*q+8 else
        if x = 6*q+5 then 2 else
        if x = 9*q+6 then 30*q+18 else
        x
    else
      if x < 15*q+10 then
        if 9*q+7 ≤ x ∧ x ≤ 12*q+6 ∧ (x-(9*q+7))%1 = 0 then 3 + 2*((x-(9*q+7))) else
        if 12*q+9 ≤ x ∧ x ≤ 15*q+8 ∧ ((15*q+8)-x)%1 = 0 then 36*q+18 - 2*(((15*q+8)-x)) else
        if x = 12*q+7 then 24*q+14 else
        if x = 15*q+9 then 9*q+7 else
        if x = 12*q+8 then 36*q+21 else
        x
      else
        if 18*q+11 ≤ x ∧ x ≤ 21*q+10 ∧ ((21*q+10)-x)%1 = 0 then 21*q+13 + 1*(((21*q+10)-x)) else
        if 15*q+11 ≤ x ∧ x ≤ 18*q+9 ∧ (x-(15*q+11))%1 = 0 then 15*q+7 - 1*((x-(15*q+11))) else
        if x = 15*q+10 then 30*q+19 else
        if x = 21*q+11 then 6*q+3 else
        if x = 21*q+12 then 27*q+15 else
        if x = 18*q+10 then 36*q+25 else
        x
  else
    if x < 30*q+18 then
      if x < 27*q+14 then
        if 24*q+15 ≤ x ∧ x ≤ 27*q+13 ∧ ((27*q+13)-x)%1 = 0 then 27*q+17 + 1*(((27*q+13)-x)) else
        if 21*q+14 ≤ x ∧ x ≤ 24*q+12 ∧ (x-(21*q+14))%1 = 0 then 4 + 2*((x-(21*q+14))) else
        if x = 21*q+13 then 12*q+7 else
        if x = 24*q+14 then 9*q+5 else
        if x = 24*q+13 then 36*q+22 else
        x
      else
        if 27*q+17 ≤ x ∧ x ≤ 30*q+16 ∧ (x-(27*q+17))%1 = 0 then 27*q+14 - 1*((x-(27*q+17))) else
        if x = 27*q+15 then 21*q+11 else
        if x = 30*q+17 then 9*q+6 else
        if x = 27*q+14 then 36*q+24 else
        if x = 27*q+16 then 36*q+26 else
        x
    else
      if x < 36*q+20 then
        if 30*q+20 ≤ x ∧ x ≤ 36*q+18 ∧ ((36*q+18)-x)%2 = 0 then 9*q+4 - 1*(((36*q+18)-x)/2) else
        if 30*q+21 ≤ x ∧ x ≤ 36*q+17 ∧ ((36*q+17)-x)%2 = 0 then 21*q+10 - 1*(((36*q+17)-x)/2) else
        if x = 36*q+19 then 30*q+16 else
        if x = 30*q+19 then 21*q+12 else
        if x = 30*q+18 then 15*q+8 else
        x
      else
        if x = 36*q+21 then 24*q+13 else
        if x = 36*q+22 then 18*q+11 else
        if x = 36*q+23 then 27*q+16 else
        if x = 36*q+24 then 15*q+10 else
        if x = 36*q+25 then 6*q+2 else
        if x = 36*q+26 then 30*q+17 else
        x

def ph (q p x : ℕ) : ℕ := if p = 0 then ph0 q x else if p = 1 then ph1 q x else ph2 q x

lemma phr0 (q x : ℕ) : ph q 0 x = ph0 q x := rfl
lemma phr1 (q x : ℕ) : ph q 1 x = ph1 q x := rfl
lemma phr2 (q x : ℕ) : ph q 2 x = ph2 q x := rfl
def D (q j p : ℕ) : ℕ :=
  if j = 0 then (if p = 0 then 12*q+8 else if p = 1 then 12*q+8 else 12*q+8)
  else if j = 1 then (if p = 0 then 15*q+10 else if p = 1 then 18*q+10 else 24*q+13)
  else if j = 2 then (if p = 0 then 9*q+5 else if p = 1 then 21*q+11 else 6*q+2)
  else if j = 3 then (if p = 0 then 21*q+11 else if p = 1 then 2 else 27*q+14)
  else if j = 4 then (if p = 0 then 36*q+19 else if p = 1 then 30*q+19 else 18*q+10)
  else if j = 5 then (if p = 0 then 30*q+19 else if p = 1 then 6*q+4 else 27*q+16)
  else 0

lemma z0 (q : ℕ) (hq : 2 ≤ q) (x : ℕ) (hx : ¬ dom (36*q+21) x) : ph0 q x = x := by
  unfold dom at hx
  unfold ph0
  by_cases h : x < 21*q+13
  · refine (if_pos h).trans ?_
    by_cases h : x < 9*q+7
    · refine (if_pos h).trans ?_
      by_cases h : x < 6*q+4
      · refine (if_pos h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 15*q+10
      · refine (if_pos h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 30*q+18
    · refine (if_pos h).trans ?_
      by_cases h : x < 27*q+14
      · refine (if_pos h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 36*q+20
      · refine (if_pos h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl

lemma z1 (q : ℕ) (hq : 2 ≤ q) (x : ℕ) (hx : ¬ dom (36*q+21) x) : ph1 q x = x := by
  unfold dom at hx
  unfold ph1
  by_cases h : x < 21*q+13
  · refine (if_pos h).trans ?_
    by_cases h : x < 9*q+7
    · refine (if_pos h).trans ?_
      by_cases h : x < 6*q+4
      · refine (if_pos h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 15*q+10
      · refine (if_pos h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 30*q+18
    · refine (if_pos h).trans ?_
      by_cases h : x < 27*q+14
      · refine (if_pos h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 36*q+20
      · refine (if_pos h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl

lemma z2 (q : ℕ) (hq : 2 ≤ q) (x : ℕ) (hx : ¬ dom (36*q+21) x) : ph2 q x = x := by
  unfold dom at hx
  unfold ph2
  by_cases h : x < 21*q+13
  · refine (if_pos h).trans ?_
    by_cases h : x < 9*q+7
    · refine (if_pos h).trans ?_
      by_cases h : x < 6*q+4
      · refine (if_pos h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 15*q+10
      · refine (if_pos h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 30*q+18
    · refine (if_pos h).trans ?_
      by_cases h : x < 27*q+14
      · refine (if_pos h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 36*q+20
      · refine (if_pos h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl

lemma l0r0 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q) :
    ph q 0 (36*q+18 - 2*j) = 9*q+4 - 1*j ∧ ph q 0 (9*q+7 + 1*j) = 3 + 2*j ∧ ph q 0 (27*q+17 + 1*j) = 27*q+14 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l0r1 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q) :
    ph q 1 (36*q+18 - 2*j) = 9*q+4 - 1*j ∧ ph q 1 (9*q+7 + 1*j) = 3 + 2*j ∧ ph q 1 (27*q+17 + 1*j) = 27*q+14 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l0r2 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q) :
    ph q 2 (36*q+18 - 2*j) = 9*q+4 - 1*j ∧ ph q 2 (9*q+7 + 1*j) = 3 + 2*j ∧ ph q 2 (27*q+17 + 1*j) = 27*q+14 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l0 (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q) :
    ph q p (36*q+18 - 2*j) = 9*q+4 - 1*j ∧ ph q p (9*q+7 + 1*j) = 3 + 2*j ∧ ph q p (27*q+17 + 1*j) = 27*q+14 - 1*j := by
  interval_cases p
  · exact l0r0 q hq j hj
  · exact l0r1 q hq j hj
  · exact l0r2 q hq j hj

lemma l1r0 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 0 (4 + 2*j) = 9*q+8 + 1*j ∧ ph q 0 (9*q+4 - 1*j) = 36*q+17 - 2*j ∧ ph q 0 (27*q+13 - 1*j) = 27*q+17 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l1r1 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 1 (4 + 2*j) = 9*q+8 + 1*j ∧ ph q 1 (9*q+4 - 1*j) = 36*q+17 - 2*j ∧ ph q 1 (27*q+13 - 1*j) = 27*q+17 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l1r2 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 2 (4 + 2*j) = 9*q+8 + 1*j ∧ ph q 2 (9*q+4 - 1*j) = 36*q+17 - 2*j ∧ ph q 2 (27*q+13 - 1*j) = 27*q+17 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l1 (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-1) :
    ph q p (4 + 2*j) = 9*q+8 + 1*j ∧ ph q p (9*q+4 - 1*j) = 36*q+17 - 2*j ∧ ph q p (27*q+13 - 1*j) = 27*q+17 + 1*j := by
  interval_cases p
  · exact l1r0 q hq j hj
  · exact l1r1 q hq j hj
  · exact l1r2 q hq j hj

lemma l2r0 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q) :
    ph q 0 (3 + 2*j) = 15*q+11 + 1*j ∧ ph q 0 (15*q+8 - 1*j) = 36*q+18 - 2*j ∧ ph q 0 (21*q+10 - 1*j) = 21*q+13 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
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
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l2r1 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q) :
    ph q 1 (3 + 2*j) = 15*q+11 + 1*j ∧ ph q 1 (15*q+8 - 1*j) = 36*q+18 - 2*j ∧ ph q 1 (21*q+10 - 1*j) = 21*q+13 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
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
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l2r2 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q) :
    ph q 2 (3 + 2*j) = 15*q+11 + 1*j ∧ ph q 2 (15*q+8 - 1*j) = 36*q+18 - 2*j ∧ ph q 2 (21*q+10 - 1*j) = 21*q+13 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_pos (by omega)).trans ?_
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
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l2 (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q) :
    ph q p (3 + 2*j) = 15*q+11 + 1*j ∧ ph q p (15*q+8 - 1*j) = 36*q+18 - 2*j ∧ ph q p (21*q+10 - 1*j) = 21*q+13 + 1*j := by
  interval_cases p
  · exact l2r0 q hq j hj
  · exact l2r1 q hq j hj
  · exact l2r2 q hq j hj

lemma l3r0 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 0 (15*q+11 + 1*j) = 15*q+7 - 1*j ∧ ph q 0 (36*q+17 - 2*j) = 21*q+10 - 1*j ∧ ph q 0 (21*q+14 + 1*j) = 4 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l3r1 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 1 (15*q+11 + 1*j) = 15*q+7 - 1*j ∧ ph q 1 (36*q+17 - 2*j) = 21*q+10 - 1*j ∧ ph q 1 (21*q+14 + 1*j) = 4 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l3r2 (q : ℕ) (hq : 2 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 2 (15*q+11 + 1*j) = 15*q+7 - 1*j ∧ ph q 2 (36*q+17 - 2*j) = 21*q+10 - 1*j ∧ ph q 2 (21*q+14 + 1*j) = 4 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l3 (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-1) :
    ph q p (15*q+11 + 1*j) = 15*q+7 - 1*j ∧ ph q p (36*q+17 - 2*j) = 21*q+10 - 1*j ∧ ph q p (21*q+14 + 1*j) = 4 + 2*j := by
  interval_cases p
  · exact l3r0 q hq j hj
  · exact l3r1 q hq j hj
  · exact l3r2 q hq j hj

lemma l4 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (2) = 9*q+7 ∧ ph q 2 (9*q+5) = 36*q+19 ∧ ph q 1 (27*q+14) = 27*q+16 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l5 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (24*q+13) = 30*q+16 ∧ ph q 1 (6*q+3) = 12*q+8 ∧ ph q 1 (6*q+5) = 30*q+18 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l6 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (18*q+10) = 27*q+16 ∧ ph q 1 (9*q+6) = 18*q+11 ∧ ph q 1 (9*q+5) = 27*q+15 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l7 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (30*q+17) = 30*q+19 ∧ ph q 2 (2) = 6*q+4 ∧ ph q 1 (6*q+2) = 36*q+19 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l8 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (12*q+7) = 24*q+14 ∧ ph q 1 (12*q+7) = 24*q+14 ∧ ph q 2 (12*q+7) = 24*q+14 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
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
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l9 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (6*q+5) = 6*q+3 ∧ ph q 2 (36*q+19) = 30*q+16 ∧ ph q 0 (30*q+18) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l10 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (24*q+14) = 9*q+6 ∧ ph q 2 (21*q+13) = 12*q+7 ∧ ph q 0 (27*q+15) = 15*q+8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l11 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (6*q+4) = 30*q+17 ∧ ph q 1 (24*q+13) = 30*q+17 ∧ ph q 2 (6*q+4) = 12*q+8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l12 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (6*q+3) = 27*q+15 ∧ ph q 0 (21*q+12) = 30*q+18 ∧ ph q 0 (9*q+6) = 15*q+9 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l13 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (15*q+10) = 6*q+4 ∧ ph q 2 (27*q+15) = 21*q+11 ∧ ph q 2 (30*q+17) = 9*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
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

lemma l14 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (21*q+12) = 12*q+7 ∧ ph q 1 (27*q+16) = 15*q+9 ∧ ph q 2 (24*q+14) = 9*q+5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l15 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (21*q+13) = 12*q+7 ∧ ph q 1 (27*q+15) = 15*q+8 ∧ ph q 1 (24*q+14) = 9*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l16 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (27*q+16) = 6*q+4 ∧ ph q 1 (15*q+9) = 9*q+5 ∧ ph q 1 (30*q+17) = 21*q+12 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l17 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (6*q+2) = 21*q+12 ∧ ph q 2 (15*q+10) = 30*q+19 ∧ ph q 0 (15*q+9) = 21*q+11 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l18 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (27*q+14) = 6*q+2 ∧ ph q 2 (15*q+9) = 9*q+7 ∧ ph q 2 (30*q+19) = 21*q+12 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l19 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (21*q+13) = 15*q+10 ∧ ph q 2 (30*q+18) = 15*q+8 ∧ ph q 2 (21*q+11) = 6*q+3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l20 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (30*q+18) = 30*q+16 ∧ ph q 1 (36*q+19) = 6*q+3 ∧ ph q 2 (6*q+5) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l21 (q : ℕ) (hq : 2 ≤ q) :
    ph q 2 (6*q+3) = 15*q+9 ∧ ph q 2 (9*q+6) = 30*q+18 ∧ ph q 2 (21*q+12) = 27*q+15 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l22 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (12*q+8) = 36*q+21 ∧ ph q 2 (36*q+21) = 24*q+13 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l23 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (12*q+8) = 36*q+21 ∧ ph q 0 (36*q+21) = 24*q+13 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l24 (q : ℕ) (hq : 2 ≤ q) :
    ph q 2 (12*q+8) = 36*q+21 ∧ ph q 1 (36*q+21) = 24*q+13 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l25 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (15*q+10) = 36*q+22 ∧ ph q 1 (36*q+22) = 21*q+11 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l26 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (18*q+10) = 36*q+22 ∧ ph q 2 (36*q+22) = 18*q+11 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l27 (q : ℕ) (hq : 2 ≤ q) :
    ph q 2 (24*q+13) = 36*q+22 ∧ ph q 0 (36*q+22) = 12*q+8 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l28 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (9*q+5) = 36*q+23 ∧ ph q 2 (36*q+23) = 27*q+16 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l29 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (21*q+11) = 36*q+23 ∧ ph q 0 (36*q+23) = 15*q+10 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l30 (q : ℕ) (hq : 2 ≤ q) :
    ph q 2 (6*q+2) = 36*q+23 ∧ ph q 1 (36*q+23) = 30*q+19 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l31 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (21*q+11) = 36*q+24 ∧ ph q 2 (36*q+24) = 15*q+10 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l32 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (2) = 36*q+24 ∧ ph q 0 (36*q+24) = 36*q+19 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l33 (q : ℕ) (hq : 2 ≤ q) :
    ph q 2 (27*q+14) = 36*q+24 ∧ ph q 1 (36*q+24) = 9*q+7 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l34 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (36*q+19) = 36*q+25 ∧ ph q 1 (36*q+25) = 2 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l35 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (30*q+19) = 36*q+25 ∧ ph q 2 (36*q+25) = 6*q+2 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l36 (q : ℕ) (hq : 2 ≤ q) :
    ph q 2 (18*q+10) = 36*q+25 ∧ ph q 0 (36*q+25) = 18*q+11 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l37 (q : ℕ) (hq : 2 ≤ q) :
    ph q 0 (30*q+19) = 36*q+26 ∧ ph q 1 (36*q+26) = 6*q+2 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l38 (q : ℕ) (hq : 2 ≤ q) :
    ph q 1 (6*q+4) = 36*q+26 ∧ ph q 2 (36*q+26) = 30*q+17 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l39 (q : ℕ) (hq : 2 ≤ q) :
    ph q 2 (27*q+16) = 36*q+26 ∧ ph q 0 (36*q+26) = 9*q+5 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma f0 (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q) :
    FF (36*q+21) (ph q) (D q) p (36*q+18 - 2*j) ∧ FF (36*q+21) (ph q) (D q) p (9*q+7 + 1*j) ∧ FF (36*q+21) (ph q) (D q) p (27*q+17 + 1*j) :=
  ⟨(tri3 (by omega) (p1 := p) (p2 := (p + (36*q+18 - 2*j)) % 3) (p3 := (p + (9*q+4 - 1*j)) % 3) ⟨(l0 q hq p hp j hj).1, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (9*q+7 + 1*j)) % 3) (p3 := (p + (3 + 2*j)) % 3) ⟨(l0 q hq p hp j hj).2.1, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (27*q+17 + 1*j)) % 3) (p3 := (p + (27*q+14 - 1*j)) % 3) ⟨(l0 q hq p hp j hj).2.2, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).1, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1⟩

lemma f1 (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-1) :
    FF (36*q+21) (ph q) (D q) p (4 + 2*j) ∧ FF (36*q+21) (ph q) (D q) p (9*q+4 - 1*j) ∧ FF (36*q+21) (ph q) (D q) p (27*q+13 - 1*j) :=
  ⟨(tri3 (by omega) (p1 := p) (p2 := (p + (4 + 2*j)) % 3) (p3 := (p + (9*q+8 + 1*j)) % 3) ⟨(l1 q hq p hp j hj).1, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (9*q+4 - 1*j)) % 3) (p3 := (p + (36*q+17 - 2*j)) % 3) ⟨(l1 q hq p hp j hj).2.1, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (27*q+13 - 1*j)) % 3) (p3 := (p + (27*q+17 + 1*j)) % 3) ⟨(l1 q hq p hp j hj).2.2, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).1, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1⟩

lemma f2 (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q) :
    FF (36*q+21) (ph q) (D q) p (3 + 2*j) ∧ FF (36*q+21) (ph q) (D q) p (15*q+8 - 1*j) ∧ FF (36*q+21) (ph q) (D q) p (21*q+10 - 1*j) :=
  ⟨(tri3 (by omega) (p1 := p) (p2 := (p + (3 + 2*j)) % 3) (p3 := (p + (15*q+11 + 1*j)) % 3) ⟨(l2 q hq p hp j hj).1, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (15*q+8 - 1*j)) % 3) (p3 := (p + (36*q+18 - 2*j)) % 3) ⟨(l2 q hq p hp j hj).2.1, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (21*q+10 - 1*j)) % 3) (p3 := (p + (21*q+13 + 1*j)) % 3) ⟨(l2 q hq p hp j hj).2.2, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).1, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1⟩

lemma f3 (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-1) :
    FF (36*q+21) (ph q) (D q) p (15*q+11 + 1*j) ∧ FF (36*q+21) (ph q) (D q) p (36*q+17 - 2*j) ∧ FF (36*q+21) (ph q) (D q) p (21*q+14 + 1*j) :=
  ⟨(tri3 (by omega) (p1 := p) (p2 := (p + (15*q+11 + 1*j)) % 3) (p3 := (p + (15*q+7 - 1*j)) % 3) ⟨(l3 q hq p hp j hj).1, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (36*q+17 - 2*j)) % 3) (p3 := (p + (21*q+10 - 1*j)) % 3) ⟨(l3 q hq p hp j hj).2.1, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (21*q+14 + 1*j)) % 3) (p3 := (p + (4 + 2*j)) % 3) ⟨(l3 q hq p hp j hj).2.2, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).1, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1⟩

lemma f4 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (2) ∧ FF (36*q+21) (ph q) (D q) 2 (9*q+5) ∧ FF (36*q+21) (ph q) (D q) 1 (27*q+14) :=
  tri3 (by omega) (l4 q hq) (by omega) (by omega) (by omega)

lemma f5 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (24*q+13) ∧ FF (36*q+21) (ph q) (D q) 1 (6*q+3) ∧ FF (36*q+21) (ph q) (D q) 1 (6*q+5) :=
  tri3 (by omega) (l5 q hq) (by omega) (by omega) (by omega)

lemma f6 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (18*q+10) ∧ FF (36*q+21) (ph q) (D q) 1 (9*q+6) ∧ FF (36*q+21) (ph q) (D q) 1 (9*q+5) :=
  tri3 (by omega) (l6 q hq) (by omega) (by omega) (by omega)

lemma f7 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (30*q+17) ∧ FF (36*q+21) (ph q) (D q) 2 (2) ∧ FF (36*q+21) (ph q) (D q) 1 (6*q+2) :=
  tri3 (by omega) (l7 q hq) (by omega) (by omega) (by omega)

lemma f8 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (12*q+7) ∧ FF (36*q+21) (ph q) (D q) 1 (12*q+7) ∧ FF (36*q+21) (ph q) (D q) 2 (12*q+7) :=
  tri3 (by omega) (l8 q hq) (by omega) (by omega) (by omega)

lemma f9 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (6*q+5) ∧ FF (36*q+21) (ph q) (D q) 2 (36*q+19) ∧ FF (36*q+21) (ph q) (D q) 0 (30*q+18) :=
  tri3 (by omega) (l9 q hq) (by omega) (by omega) (by omega)

lemma f10 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (24*q+14) ∧ FF (36*q+21) (ph q) (D q) 2 (21*q+13) ∧ FF (36*q+21) (ph q) (D q) 0 (27*q+15) :=
  tri3 (by omega) (l10 q hq) (by omega) (by omega) (by omega)

lemma f11 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (6*q+4) ∧ FF (36*q+21) (ph q) (D q) 1 (24*q+13) ∧ FF (36*q+21) (ph q) (D q) 2 (6*q+4) :=
  tri3 (by omega) (l11 q hq) (by omega) (by omega) (by omega)

lemma f12 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (6*q+3) ∧ FF (36*q+21) (ph q) (D q) 0 (21*q+12) ∧ FF (36*q+21) (ph q) (D q) 0 (9*q+6) :=
  tri3 (by omega) (l12 q hq) (by omega) (by omega) (by omega)

lemma f13 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 1 (15*q+10) ∧ FF (36*q+21) (ph q) (D q) 2 (27*q+15) ∧ FF (36*q+21) (ph q) (D q) 2 (30*q+17) :=
  tri3 (by omega) (l13 q hq) (by omega) (by omega) (by omega)

lemma f14 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 1 (21*q+12) ∧ FF (36*q+21) (ph q) (D q) 1 (27*q+16) ∧ FF (36*q+21) (ph q) (D q) 2 (24*q+14) :=
  tri3 (by omega) (l14 q hq) (by omega) (by omega) (by omega)

lemma f15 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (21*q+13) ∧ FF (36*q+21) (ph q) (D q) 1 (27*q+15) ∧ FF (36*q+21) (ph q) (D q) 1 (24*q+14) :=
  tri3 (by omega) (l15 q hq) (by omega) (by omega) (by omega)

lemma f16 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (27*q+16) ∧ FF (36*q+21) (ph q) (D q) 1 (15*q+9) ∧ FF (36*q+21) (ph q) (D q) 1 (30*q+17) :=
  tri3 (by omega) (l16 q hq) (by omega) (by omega) (by omega)

lemma f17 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (6*q+2) ∧ FF (36*q+21) (ph q) (D q) 2 (15*q+10) ∧ FF (36*q+21) (ph q) (D q) 0 (15*q+9) :=
  tri3 (by omega) (l17 q hq) (by omega) (by omega) (by omega)

lemma f18 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (27*q+14) ∧ FF (36*q+21) (ph q) (D q) 2 (15*q+9) ∧ FF (36*q+21) (ph q) (D q) 2 (30*q+19) :=
  tri3 (by omega) (l18 q hq) (by omega) (by omega) (by omega)

lemma f19 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 1 (21*q+13) ∧ FF (36*q+21) (ph q) (D q) 2 (30*q+18) ∧ FF (36*q+21) (ph q) (D q) 2 (21*q+11) :=
  tri3 (by omega) (l19 q hq) (by omega) (by omega) (by omega)

lemma f20 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 1 (30*q+18) ∧ FF (36*q+21) (ph q) (D q) 1 (36*q+19) ∧ FF (36*q+21) (ph q) (D q) 2 (6*q+5) :=
  tri3 (by omega) (l20 q hq) (by omega) (by omega) (by omega)

lemma f21 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 2 (6*q+3) ∧ FF (36*q+21) (ph q) (D q) 2 (9*q+6) ∧ FF (36*q+21) (ph q) (D q) 2 (21*q+12) :=
  tri3 (by omega) (l21 q hq) (by omega) (by omega) (by omega)

lemma f22 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (12*q+8) ∧ FF (36*q+21) (ph q) (D q) 2 (36*q+21) :=
  tri2 (by omega) (j := 0) (by omega) ⟨(l22 q hq).1, (l22 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f23 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 1 (12*q+8) ∧ FF (36*q+21) (ph q) (D q) 0 (36*q+21) :=
  tri2 (by omega) (j := 0) (by omega) ⟨(l23 q hq).1, (l23 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f24 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 2 (12*q+8) ∧ FF (36*q+21) (ph q) (D q) 1 (36*q+21) :=
  tri2 (by omega) (j := 0) (by omega) ⟨(l24 q hq).1, (l24 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f25 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (15*q+10) ∧ FF (36*q+21) (ph q) (D q) 1 (36*q+22) :=
  tri2 (by omega) (j := 1) (by omega) ⟨(l25 q hq).1, (l25 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f26 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 1 (18*q+10) ∧ FF (36*q+21) (ph q) (D q) 2 (36*q+22) :=
  tri2 (by omega) (j := 1) (by omega) ⟨(l26 q hq).1, (l26 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f27 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 2 (24*q+13) ∧ FF (36*q+21) (ph q) (D q) 0 (36*q+22) :=
  tri2 (by omega) (j := 1) (by omega) ⟨(l27 q hq).1, (l27 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f28 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (9*q+5) ∧ FF (36*q+21) (ph q) (D q) 2 (36*q+23) :=
  tri2 (by omega) (j := 2) (by omega) ⟨(l28 q hq).1, (l28 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f29 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 1 (21*q+11) ∧ FF (36*q+21) (ph q) (D q) 0 (36*q+23) :=
  tri2 (by omega) (j := 2) (by omega) ⟨(l29 q hq).1, (l29 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f30 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 2 (6*q+2) ∧ FF (36*q+21) (ph q) (D q) 1 (36*q+23) :=
  tri2 (by omega) (j := 2) (by omega) ⟨(l30 q hq).1, (l30 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f31 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (21*q+11) ∧ FF (36*q+21) (ph q) (D q) 2 (36*q+24) :=
  tri2 (by omega) (j := 3) (by omega) ⟨(l31 q hq).1, (l31 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f32 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 1 (2) ∧ FF (36*q+21) (ph q) (D q) 0 (36*q+24) :=
  tri2 (by omega) (j := 3) (by omega) ⟨(l32 q hq).1, (l32 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f33 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 2 (27*q+14) ∧ FF (36*q+21) (ph q) (D q) 1 (36*q+24) :=
  tri2 (by omega) (j := 3) (by omega) ⟨(l33 q hq).1, (l33 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f34 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (36*q+19) ∧ FF (36*q+21) (ph q) (D q) 1 (36*q+25) :=
  tri2 (by omega) (j := 4) (by omega) ⟨(l34 q hq).1, (l34 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f35 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 1 (30*q+19) ∧ FF (36*q+21) (ph q) (D q) 2 (36*q+25) :=
  tri2 (by omega) (j := 4) (by omega) ⟨(l35 q hq).1, (l35 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f36 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 2 (18*q+10) ∧ FF (36*q+21) (ph q) (D q) 0 (36*q+25) :=
  tri2 (by omega) (j := 4) (by omega) ⟨(l36 q hq).1, (l36 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f37 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 0 (30*q+19) ∧ FF (36*q+21) (ph q) (D q) 1 (36*q+26) :=
  tri2 (by omega) (j := 5) (by omega) ⟨(l37 q hq).1, (l37 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f38 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 1 (6*q+4) ∧ FF (36*q+21) (ph q) (D q) 2 (36*q+26) :=
  tri2 (by omega) (j := 5) (by omega) ⟨(l38 q hq).1, (l38 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f39 (q : ℕ) (hq : 2 ≤ q) :
    FF (36*q+21) (ph q) (D q) 2 (27*q+16) ∧ FF (36*q+21) (ph q) (D q) 0 (36*q+26) :=
  tri2 (by omega) (j := 5) (by omega) ⟨(l39 q hq).1, (l39 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

end C3.D
end

section
open Equiv
namespace C3.D
open C7

/-- Every dart of a ring vertex of parity 0 lies on a ladder or in the core. -/
lemma cov0 (q : ℕ) (hq : 5 ≤ q) (P : ℕ → Prop)
    (h0_0 : ∀ j, j < 3*q → P (36*q+18 - 2*j))
    (h0_1 : ∀ j, j < 3*q → P (9*q+7 + 1*j))
    (h0_2 : ∀ j, j < 3*q → P (27*q+17 + 1*j))
    (h1_0 : ∀ j, j < 3*q-1 → P (4 + 2*j))
    (h1_1 : ∀ j, j < 3*q-1 → P (9*q+4 - 1*j))
    (h1_2 : ∀ j, j < 3*q-1 → P (27*q+13 - 1*j))
    (h2_0 : ∀ j, j < 3*q → P (3 + 2*j))
    (h2_1 : ∀ j, j < 3*q → P (15*q+8 - 1*j))
    (h2_2 : ∀ j, j < 3*q → P (21*q+10 - 1*j))
    (h3_0 : ∀ j, j < 3*q-1 → P (15*q+11 + 1*j))
    (h3_1 : ∀ j, j < 3*q-1 → P (36*q+17 - 2*j))
    (h3_2 : ∀ j, j < 3*q-1 → P (21*q+14 + 1*j))
    (k4_0 : P (2)) (k5_0 : P (24*q+13)) (k6_0 : P (18*q+10)) (k7_0 : P (30*q+17)) (k8_0 : P (12*q+7)) (k9_0 : P (6*q+5)) (k9_2 : P (30*q+18)) (k10_0 : P (24*q+14)) (k10_2 : P (27*q+15)) (k11_0 : P (6*q+4)) (k12_0 : P (6*q+3)) (k12_1 : P (21*q+12)) (k12_2 : P (9*q+6)) (k15_0 : P (21*q+13)) (k16_0 : P (27*q+16)) (k17_0 : P (6*q+2)) (k17_2 : P (15*q+9)) (k18_0 : P (27*q+14)) (k22_0 : P (12*q+8)) (k23_1 : P (36*q+21)) (k25_0 : P (15*q+10)) (k27_1 : P (36*q+22)) (k28_0 : P (9*q+5)) (k29_1 : P (36*q+23)) (k31_0 : P (21*q+11)) (k32_1 : P (36*q+24)) (k34_0 : P (36*q+19)) (k36_1 : P (36*q+25)) (k37_0 : P (30*q+19)) (k39_1 : P (36*q+26))
    (x : ℕ) (hx : dom (36*q+21) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 4) ∨ (4 ≤ x ∧ x < 6*q+1) ∨ (6*q+1 ≤ x ∧ x < 6*q+6) ∨ (6*q+6 ≤ x ∧ x < 9*q+5) ∨ (9*q+5 ≤ x ∧ x < 9*q+7) ∨ (9*q+7 ≤ x ∧ x < 12*q+7) ∨ (12*q+7 ≤ x ∧ x < 12*q+9) ∨ (12*q+9 ≤ x ∧ x < 15*q+9) ∨ (15*q+9 ≤ x ∧ x < 15*q+11) ∨ (15*q+11 ≤ x ∧ x < 18*q+10) ∨ (18*q+10 ≤ x ∧ x < 18*q+11) ∨ (18*q+11 ≤ x ∧ x < 21*q+11) ∨ (21*q+11 ≤ x ∧ x < 21*q+14) ∨ (21*q+14 ≤ x ∧ x < 24*q+13) ∨ (24*q+13 ≤ x ∧ x < 24*q+15) ∨ (24*q+15 ≤ x ∧ x < 27*q+14) ∨ (27*q+14 ≤ x ∧ x < 27*q+17) ∨ (27*q+17 ≤ x ∧ x < 30*q+17) ∨ (30*q+17 ≤ x ∧ x < 30*q+21) ∨ (30*q+21 ≤ x ∧ x < 36*q+18) ∨ (36*q+18 ≤ x ∧ x < 36*q+20) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 by omega) with e | e
      · exact cst k4_0 (by omega)
      · exact cst (h2_0 (0) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_0 ((x-(4))/2) (by omega)) (by omega)
      · exact cst (h2_0 ((x-(3))/2) (by omega)) (by omega)
      · exact cst (h1_0 ((x-(4))/2) (by omega)) (by omega)
      · exact cst (h2_0 ((x-(3))/2) (by omega)) (by omega)
    · rcases (show x = 6*q+1 ∨ x = 6*q+2 ∨ x = 6*q+3 ∨ x = 6*q+4 ∨ x = 6*q+5 by omega) with e | e | e | e | e
      · exact cst (h2_0 (3*q-1) (by omega)) (by omega)
      · exact cst k17_0 (by omega)
      · exact cst k12_0 (by omega)
      · exact cst k11_0 (by omega)
      · exact cst k9_0 (by omega)
    · exact cst (h1_1 (((9*q+4)-x)) (by omega)) (by omega)
    · rcases (show x = 9*q+5 ∨ x = 9*q+6 by omega) with e | e
      · exact cst k28_0 (by omega)
      · exact cst k12_2 (by omega)
    · exact cst (h0_1 ((x-(9*q+7))) (by omega)) (by omega)
    · rcases (show x = 12*q+7 ∨ x = 12*q+8 by omega) with e | e
      · exact cst k8_0 (by omega)
      · exact cst k22_0 (by omega)
    · exact cst (h2_1 (((15*q+8)-x)) (by omega)) (by omega)
    · rcases (show x = 15*q+9 ∨ x = 15*q+10 by omega) with e | e
      · exact cst k17_2 (by omega)
      · exact cst k25_0 (by omega)
    · exact cst (h3_0 ((x-(15*q+11))) (by omega)) (by omega)
    · rcases (show x = 18*q+10 by omega) with e
      · exact cst k6_0 (by omega)
    · exact cst (h2_2 (((21*q+10)-x)) (by omega)) (by omega)
    · rcases (show x = 21*q+11 ∨ x = 21*q+12 ∨ x = 21*q+13 by omega) with e | e | e
      · exact cst k31_0 (by omega)
      · exact cst k12_1 (by omega)
      · exact cst k15_0 (by omega)
    · exact cst (h3_2 ((x-(21*q+14))) (by omega)) (by omega)
    · rcases (show x = 24*q+13 ∨ x = 24*q+14 by omega) with e | e
      · exact cst k5_0 (by omega)
      · exact cst k10_0 (by omega)
    · exact cst (h1_2 (((27*q+13)-x)) (by omega)) (by omega)
    · rcases (show x = 27*q+14 ∨ x = 27*q+15 ∨ x = 27*q+16 by omega) with e | e | e
      · exact cst k18_0 (by omega)
      · exact cst k10_2 (by omega)
      · exact cst k16_0 (by omega)
    · exact cst (h0_2 ((x-(27*q+17))) (by omega)) (by omega)
    · rcases (show x = 30*q+17 ∨ x = 30*q+18 ∨ x = 30*q+19 ∨ x = 30*q+20 by omega) with e | e | e | e
      · exact cst k7_0 (by omega)
      · exact cst k9_2 (by omega)
      · exact cst k37_0 (by omega)
      · exact cst (h0_0 (3*q-1) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h0_0 (((36*q+18)-x)/2) (by omega)) (by omega)
      · exact cst (h3_1 (((36*q+17)-x)/2) (by omega)) (by omega)
      · exact cst (h0_0 (((36*q+18)-x)/2) (by omega)) (by omega)
      · exact cst (h3_1 (((36*q+17)-x)/2) (by omega)) (by omega)
    · rcases (show x = 36*q+18 ∨ x = 36*q+19 by omega) with e | e
      · exact cst (h0_0 (0) (by omega)) (by omega)
      · exact cst k34_0 (by omega)
  · rcases (show x = 36*q+21 ∨ x = 36*q+22 ∨ x = 36*q+23 ∨ x = 36*q+24 ∨ x = 36*q+25 ∨ x = 36*q+26 by omega) with e | e | e | e | e | e
    · exact cst k23_1 (by omega)
    · exact cst k27_1 (by omega)
    · exact cst k29_1 (by omega)
    · exact cst k32_1 (by omega)
    · exact cst k36_1 (by omega)
    · exact cst k39_1 (by omega)

lemma facts0 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (hx : dom (36*q+21) x) : FF (36*q+21) (ph q) (D q) 0 x :=
  cov0 q hq (fun x => FF (36*q+21) (ph q) (D q) 0 x)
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
    (f5 q (by omega)).1
    (f6 q (by omega)).1
    (f7 q (by omega)).1
    (f8 q (by omega)).1
    (f9 q (by omega)).1
    (f9 q (by omega)).2.2
    (f10 q (by omega)).1
    (f10 q (by omega)).2.2
    (f11 q (by omega)).1
    (f12 q (by omega)).1
    (f12 q (by omega)).2.1
    (f12 q (by omega)).2.2
    (f15 q (by omega)).1
    (f16 q (by omega)).1
    (f17 q (by omega)).1
    (f17 q (by omega)).2.2
    (f18 q (by omega)).1
    (f22 q (by omega)).1
    (f23 q (by omega)).2
    (f25 q (by omega)).1
    (f27 q (by omega)).2
    (f28 q (by omega)).1
    (f29 q (by omega)).2
    (f31 q (by omega)).1
    (f32 q (by omega)).2
    (f34 q (by omega)).1
    (f36 q (by omega)).2
    (f37 q (by omega)).1
    (f39 q (by omega)).2
    x hx

end C3.D
end

section
open Equiv
namespace C3.D
open C7

set_option maxHeartbeats 4000000 in
theorem conn0 (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (36*q+21) x → R x (ph q 0 x)) :
    ∀ y, dom (36*q+21) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 3*q → R (36*q+18 - 2*j) (9*q+4 - 1*j) := by
    intro j hj
    exact cst (st (36*q+18 - 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 3*q → R (9*q+7 + 1*j) (3 + 2*j) := by
    intro j hj
    exact cst (st (9*q+7 + 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 3*q → R (27*q+17 + 1*j) (27*q+14 - 1*j) := by
    intro j hj
    exact cst (st (27*q+17 + 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 3*q-1 → R (4 + 2*j) (9*q+8 + 1*j) := by
    intro j hj
    exact cst (st (4 + 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 3*q-1 → R (9*q+4 - 1*j) (36*q+17 - 2*j) := by
    intro j hj
    exact cst (st (9*q+4 - 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 3*q-1 → R (27*q+13 - 1*j) (27*q+17 + 1*j) := by
    intro j hj
    exact cst (st (27*q+13 - 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 3*q → R (3 + 2*j) (15*q+11 + 1*j) := by
    intro j hj
    exact cst (st (3 + 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 3*q → R (15*q+8 - 1*j) (36*q+18 - 2*j) := by
    intro j hj
    exact cst (st (15*q+8 - 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 3*q → R (21*q+10 - 1*j) (21*q+13 + 1*j) := by
    intro j hj
    exact cst (st (21*q+10 - 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 3*q-1 → R (15*q+11 + 1*j) (15*q+7 - 1*j) := by
    intro j hj
    exact cst (st (15*q+11 + 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 3*q-1 → R (36*q+17 - 2*j) (21*q+10 - 1*j) := by
    intro j hj
    exact cst (st (36*q+17 - 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 3*q-1 → R (21*q+14 + 1*j) (4 + 2*j) := by
    intro j hj
    exact cst (st (21*q+14 + 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 1 < 3*q-1 → R (36*q+18 - 2*(j+1)) (36*q+18 - 2*(j+2)) := by
    intro j hj
    have w0 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_0_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (36*q+18 - 2*(1)) (36*q+18 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 0 < 3*q-2 → R (9*q+7 + 1*(j+0)) (9*q+7 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+7 + 1*(j+0)) (3 + 2*(j+0)) := cst (e0_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (3 + 2*(j+0)) (15*q+11 + 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+11 + 1*(j+0)) (15*q+7 - 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+7 - 1*(j+0)) (36*q+18 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_1_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (9*q+7 + 1*(0)) (9*q+7 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 3*q → R (27*q+17 + 1*(j+1)) (27*q+17 + 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+17 + 1*(j+1)) (27*q+14 - 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+14 - 1*(j+1)) (27*q+17 + 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (27*q+17 + 1*(0)) (27*q+17 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < 3*q-3 → R (4 + 2*(j+0)) (4 + 2*(j+1)) := by
    intro j hj
    have w0 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (9*q+4 - 1*(j+2)) (36*q+17 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (36*q+17 - 2*(j+2)) (21*q+10 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (21*q+10 - 1*(j+2)) (21*q+13 + 1*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (21*q+13 + 1*(j+2)) (4 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (4 + 2*(0)) (4 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 1 < 3*q-2 → R (9*q+4 - 1*(j+1)) (9*q+4 - 1*(j+2)) := by
    intro j hj
    have w0 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_1_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (9*q+4 - 1*(1)) (9*q+4 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 3*q-1 → R (27*q+13 - 1*(j+1)) (27*q+13 - 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+13 - 1*(j+1)) (27*q+17 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+17 + 1*(j+1)) (27*q+14 - 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (27*q+13 - 1*(0)) (27*q+13 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 3*q-2 → R (3 + 2*(j+0)) (3 + 2*(j+1)) := by
    intro j hj
    have w0 : R (3 + 2*(j+0)) (15*q+11 + 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+11 + 1*(j+0)) (15*q+7 - 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+7 - 1*(j+0)) (36*q+18 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (3 + 2*(0)) (3 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 1 < 3*q-1 → R (15*q+8 - 1*(j+1)) (15*q+8 - 1*(j+2)) := by
    intro j hj
    have w0 : R (15*q+8 - 1*(j+1)) (36*q+18 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_1_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (15*q+8 - 1*(1)) (15*q+8 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 1 < 3*q-2 → R (21*q+10 - 1*(j+1)) (21*q+10 - 1*(j+2)) := by
    intro j hj
    have w0 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (9*q+4 - 1*(j+2)) (36*q+17 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (36*q+17 - 2*(j+2)) (21*q+10 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_2_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (21*q+10 - 1*(1)) (21*q+10 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 3*q-2 → R (15*q+11 + 1*(j+0)) (15*q+11 + 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+11 + 1*(j+0)) (15*q+7 - 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+7 - 1*(j+0)) (36*q+18 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (15*q+11 + 1*(0)) (15*q+11 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 1 < 3*q-2 → R (36*q+17 - 2*(j+1)) (36*q+17 - 2*(j+2)) := by
    intro j hj
    have w0 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (9*q+4 - 1*(j+2)) (36*q+17 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_1_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (36*q+17 - 2*(1)) (36*q+17 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 0 < 3*q-3 → R (21*q+14 + 1*(j+0)) (21*q+14 + 1*(j+1)) := by
    intro j hj
    have w0 : R (21*q+14 + 1*(j+0)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (9*q+4 - 1*(j+2)) (36*q+17 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (36*q+17 - 2*(j+2)) (21*q+10 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (21*q+10 - 1*(j+2)) (21*q+13 + 1*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_2_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (21*q+14 + 1*(0)) (21*q+14 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (9*q+7) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l4 q (by omega)).1 : R (2) (9*q+7))
  have n2 : R 2 (30*q+18) := tr n0 (hR.symm (cst (st (30*q+18) (by unfold dom; omega)) rfl (l9 q (by omega)).2.2 : R (30*q+18) (2)))
  have n3 : R 2 (12*q+5) := tr n1 (cst (G0_1_0 (3*q-2) (by omega)) (by omega) (by omega) : R (9*q+7) (12*q+5))
  have n4 : R 2 (3) := tr n1 (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (9*q+7) (3))
  have n5 : R 2 (21*q+12) := tr n2 (hR.symm (cst (st (21*q+12) (by unfold dom; omega)) rfl (l12 q (by omega)).2.1 : R (21*q+12) (30*q+18)))
  have n6 : R 2 (6*q-2) := tr n3 (hR.symm (cst (e1_0 (3*q-3) (by omega)) (by omega) (by omega) : R (6*q-2) (12*q+5)))
  have n7 : R 2 (6*q-1) := tr n3 (cst (e0_1 (3*q-2) (by omega)) (by omega) (by omega) : R (12*q+5) (6*q-1))
  have n8 : R 2 (15*q+11) := tr n4 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (3) (15*q+11))
  have n9 : R 2 (6*q+2) := tr n5 (hR.symm (cst (st (6*q+2) (by unfold dom; omega)) rfl (l17 q (by omega)).1 : R (6*q+2) (21*q+12)))
  have n10 : R 2 (4) := tr n6 (hR.symm (cst (G1_0_0 (3*q-3) (by omega)) (by omega) (by omega) : R (4) (6*q-2)))
  have n11 : R 2 (18*q+9) := tr n7 (cst (e2_0 (3*q-2) (by omega)) (by omega) (by omega) : R (6*q-1) (18*q+9))
  have n12 : R 2 (15*q+7) := tr n8 (cst (e3_0 (0) (by omega)) (by omega) (by omega) : R (15*q+11) (15*q+7))
  have n13 : R 2 (27*q+14) := tr n9 (hR.symm (cst (st (27*q+14) (by unfold dom; omega)) rfl (l18 q (by omega)).1 : R (27*q+14) (6*q+2)))
  have n14 : R 2 (21*q+14) := tr n10 (hR.symm (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (21*q+14) (4)))
  have n15 : R 2 (12*q+9) := tr n11 (cst (e3_0 (3*q-2) (by omega)) (by omega) (by omega) : R (18*q+9) (12*q+9))
  have n16 : R 2 (36*q+16) := tr n12 (cst (e2_1 (1) (by omega)) (by omega) (by omega) : R (15*q+7) (36*q+16))
  have n17 : R 2 (27*q+17) := tr n13 (hR.symm (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (27*q+17) (27*q+14)))
  have n18 : R 2 (21*q+9) := tr n14 (hR.symm (cst (e2_2 (1) (by omega)) (by omega) (by omega) : R (21*q+9) (21*q+14)))
  have n19 : R 2 (30*q+20) := tr n15 (cst (e2_1 (3*q-1) (by omega)) (by omega) (by omega) : R (12*q+9) (30*q+20))
  have n20 : R 2 (9*q+3) := tr n16 (cst (e0_0 (1) (by omega)) (by omega) (by omega) : R (36*q+16) (9*q+3))
  have n21 : R 2 (30*q+16) := tr n17 (cst (G0_2_0 (3*q-1) (by omega)) (by omega) (by omega) : R (27*q+17) (30*q+16))
  have n22 : R 2 (27*q+13) := tr n17 (hR.symm (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (27*q+13) (27*q+17)))
  have n23 : R 2 (36*q+15) := tr n18 (hR.symm (cst (e3_1 (1) (by omega)) (by omega) (by omega) : R (36*q+15) (21*q+9)))
  have n24 : R 2 (6*q+5) := tr n19 (cst (e0_0 (3*q-1) (by omega)) (by omega) (by omega) : R (30*q+20) (6*q+5))
  have n25 : R 2 (24*q+13) := tr n21 (hR.symm (cst (st (24*q+13) (by unfold dom; omega)) rfl (l5 q (by omega)).1 : R (24*q+13) (30*q+16)))
  have n26 : R 2 (6*q+3) := tr n24 (cst (st (6*q+5) (by unfold dom; omega)) rfl (l9 q (by omega)).1 : R (6*q+5) (6*q+3))
  have n27 : R 2 (36*q+21) := tr n25 (hR.symm (cst (st (36*q+21) (by unfold dom; omega)) rfl (l23 q (by omega)).2 : R (36*q+21) (24*q+13)))
  have n28 : R 2 (27*q+15) := tr n26 (cst (st (6*q+3) (by unfold dom; omega)) rfl (l12 q (by omega)).1 : R (6*q+3) (27*q+15))
  have n29 : R 2 (12*q+8) := tr n27 (hR.symm (cst (st (12*q+8) (by unfold dom; omega)) rfl (l22 q (by omega)).1 : R (12*q+8) (36*q+21)))
  have n30 : R 2 (15*q+8) := tr n28 (cst (st (27*q+15) (by unfold dom; omega)) rfl (l10 q (by omega)).2.2 : R (27*q+15) (15*q+8))
  have n31 : R 2 (36*q+22) := tr n29 (hR.symm (cst (st (36*q+22) (by unfold dom; omega)) rfl (l27 q (by omega)).2 : R (36*q+22) (12*q+8)))
  have n32 : R 2 (36*q+18) := tr n30 (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (15*q+8) (36*q+18))
  have n33 : R 2 (15*q+10) := tr n31 (hR.symm (cst (st (15*q+10) (by unfold dom; omega)) rfl (l25 q (by omega)).1 : R (15*q+10) (36*q+22)))
  have n34 : R 2 (9*q+4) := tr n32 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (36*q+18) (9*q+4))
  have n35 : R 2 (36*q+23) := tr n33 (hR.symm (cst (st (36*q+23) (by unfold dom; omega)) rfl (l29 q (by omega)).2 : R (36*q+23) (15*q+10)))
  have n36 : R 2 (36*q+17) := tr n34 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (9*q+4) (36*q+17))
  have n37 : R 2 (9*q+5) := tr n35 (hR.symm (cst (st (9*q+5) (by unfold dom; omega)) rfl (l28 q (by omega)).1 : R (9*q+5) (36*q+23)))
  have n38 : R 2 (21*q+10) := tr n36 (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (36*q+17) (21*q+10))
  have n39 : R 2 (36*q+26) := tr n37 (hR.symm (cst (st (36*q+26) (by unfold dom; omega)) rfl (l39 q (by omega)).2 : R (36*q+26) (9*q+5)))
  have n40 : R 2 (21*q+13) := tr n38 (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (21*q+10) (21*q+13))
  have n41 : R 2 (30*q+19) := tr n39 (hR.symm (cst (st (30*q+19) (by unfold dom; omega)) rfl (l37 q (by omega)).1 : R (30*q+19) (36*q+26)))
  have n42 : R 2 (12*q+7) := tr n40 (cst (st (21*q+13) (by unfold dom; omega)) rfl (l15 q (by omega)).1 : R (21*q+13) (12*q+7))
  have n43 : R 2 (30*q+17) := tr n41 (hR.symm (cst (st (30*q+17) (by unfold dom; omega)) rfl (l7 q (by omega)).1 : R (30*q+17) (30*q+19)))
  have n44 : R 2 (24*q+14) := tr n42 (cst (st (12*q+7) (by unfold dom; omega)) rfl (l8 q (by omega)).1 : R (12*q+7) (24*q+14))
  have n45 : R 2 (6*q+4) := tr n43 (hR.symm (cst (st (6*q+4) (by unfold dom; omega)) rfl (l11 q (by omega)).1 : R (6*q+4) (30*q+17)))
  have n46 : R 2 (9*q+6) := tr n44 (cst (st (24*q+14) (by unfold dom; omega)) rfl (l10 q (by omega)).1 : R (24*q+14) (9*q+6))
  have n47 : R 2 (27*q+16) := tr n45 (hR.symm (cst (st (27*q+16) (by unfold dom; omega)) rfl (l16 q (by omega)).1 : R (27*q+16) (6*q+4)))
  have n48 : R 2 (15*q+9) := tr n46 (cst (st (9*q+6) (by unfold dom; omega)) rfl (l12 q (by omega)).2.2 : R (9*q+6) (15*q+9))
  have n49 : R 2 (18*q+10) := tr n47 (hR.symm (cst (st (18*q+10) (by unfold dom; omega)) rfl (l6 q (by omega)).1 : R (18*q+10) (27*q+16)))
  have n50 : R 2 (21*q+11) := tr n48 (cst (st (15*q+9) (by unfold dom; omega)) rfl (l17 q (by omega)).2.2 : R (15*q+9) (21*q+11))
  have n51 : R 2 (6*q+1) := tr n49 (hR.symm (cst (e2_0 (3*q-1) (by omega)) (by omega) (by omega) : R (6*q+1) (18*q+10)))
  have n52 : R 2 (36*q+24) := tr n50 (cst (st (21*q+11) (by unfold dom; omega)) rfl (l31 q (by omega)).1 : R (21*q+11) (36*q+24))
  have n53 : R 2 (12*q+6) := tr n51 (hR.symm (cst (e0_1 (3*q-1) (by omega)) (by omega) (by omega) : R (12*q+6) (6*q+1)))
  have n54 : R 2 (36*q+19) := tr n52 (cst (st (36*q+24) (by unfold dom; omega)) rfl (l32 q (by omega)).2 : R (36*q+24) (36*q+19))
  have n55 : R 2 (6*q) := tr n53 (hR.symm (cst (e1_0 (3*q-2) (by omega)) (by omega) (by omega) : R (6*q) (12*q+6)))
  have n56 : R 2 (36*q+25) := tr n54 (cst (st (36*q+19) (by unfold dom; omega)) rfl (l34 q (by omega)).1 : R (36*q+19) (36*q+25))
  have n57 : R 2 (24*q+12) := tr n55 (hR.symm (cst (e3_2 (3*q-2) (by omega)) (by omega) (by omega) : R (24*q+12) (6*q)))
  have n58 : R 2 (18*q+11) := tr n56 (cst (st (36*q+25) (by unfold dom; omega)) rfl (l36 q (by omega)).2 : R (36*q+25) (18*q+11))
  have A0_0 : ∀ j, j < 3*q → R 2 (36*q+18 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-1) ∨ j = 0 by omega) with e | e
    · exact tr n16 (cst (G0_0_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n32 rfl (by omega)
  have A0_1 : ∀ j, j < 3*q → R 2 (9*q+7 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) ∨ j = 3*q-1 by omega) with e | e
    · exact tr n1 (cst (G0_1_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n53 rfl (by omega)
  have A0_2 : ∀ j, j < 3*q → R 2 (27*q+17 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n17 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < 3*q-1 → R 2 (4 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) ∨ j = 3*q-2 by omega) with e | e
    · exact tr n10 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n55 rfl (by omega)
  have A1_1 : ∀ j, j < 3*q-1 → R 2 (9*q+4 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-2) ∨ j = 0 by omega) with e | e
    · exact tr n20 (cst (G1_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n34 rfl (by omega)
  have A1_2 : ∀ j, j < 3*q-1 → R 2 (27*q+13 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n22 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 3*q → R 2 (3 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) ∨ j = 3*q-1 by omega) with e | e
    · exact tr n4 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n51 rfl (by omega)
  have A2_1 : ∀ j, j < 3*q → R 2 (15*q+8 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-1) ∨ j = 0 by omega) with e | e
    · exact tr n12 (cst (G2_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n30 rfl (by omega)
  have A2_2 : ∀ j, j < 3*q → R 2 (21*q+10 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-2) ∨ j = 0 ∨ j = 3*q-1 by omega) with e | e | e
    · exact tr n18 (cst (G2_2_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n38 rfl (by omega)
    · exact cst n58 rfl (by omega)
  have A3_0 : ∀ j, j < 3*q-1 → R 2 (15*q+11 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n8 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_1 : ∀ j, j < 3*q-1 → R 2 (36*q+17 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-2) ∨ j = 0 by omega) with e | e
    · exact tr n23 (cst (G3_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n36 rfl (by omega)
  have A3_2 : ∀ j, j < 3*q-1 → R 2 (21*q+14 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) ∨ j = 3*q-2 by omega) with e | e
    · exact tr n14 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n57 rfl (by omega)
  exact cov0 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n0 n25 n49 n43 n42 n24 n2 n44 n28 n45 n26 n5 n46 n40 n47 n9 n48 n13 n29 n27 n33 n31 n37 n35 n50 n52 n54 n56 n41 n39

end C3.D
end

section
open Equiv
namespace C3.D
open C7

/-- Every dart of a ring vertex of parity 1 lies on a ladder or in the core. -/
lemma cov1 (q : ℕ) (hq : 5 ≤ q) (P : ℕ → Prop)
    (h0_0 : ∀ j, j < 3*q → P (36*q+18 - 2*j))
    (h0_1 : ∀ j, j < 3*q → P (9*q+7 + 1*j))
    (h0_2 : ∀ j, j < 3*q → P (27*q+17 + 1*j))
    (h1_0 : ∀ j, j < 3*q-1 → P (4 + 2*j))
    (h1_1 : ∀ j, j < 3*q-1 → P (9*q+4 - 1*j))
    (h1_2 : ∀ j, j < 3*q-1 → P (27*q+13 - 1*j))
    (h2_0 : ∀ j, j < 3*q → P (3 + 2*j))
    (h2_1 : ∀ j, j < 3*q → P (15*q+8 - 1*j))
    (h2_2 : ∀ j, j < 3*q → P (21*q+10 - 1*j))
    (h3_0 : ∀ j, j < 3*q-1 → P (15*q+11 + 1*j))
    (h3_1 : ∀ j, j < 3*q-1 → P (36*q+17 - 2*j))
    (h3_2 : ∀ j, j < 3*q-1 → P (21*q+14 + 1*j))
    (k4_2 : P (27*q+14)) (k5_1 : P (6*q+3)) (k5_2 : P (6*q+5)) (k6_1 : P (9*q+6)) (k6_2 : P (9*q+5)) (k7_2 : P (6*q+2)) (k8_1 : P (12*q+7)) (k11_1 : P (24*q+13)) (k13_0 : P (15*q+10)) (k14_0 : P (21*q+12)) (k14_1 : P (27*q+16)) (k15_1 : P (27*q+15)) (k15_2 : P (24*q+14)) (k16_1 : P (15*q+9)) (k16_2 : P (30*q+17)) (k19_0 : P (21*q+13)) (k20_0 : P (30*q+18)) (k20_1 : P (36*q+19)) (k23_0 : P (12*q+8)) (k24_1 : P (36*q+21)) (k25_1 : P (36*q+22)) (k26_0 : P (18*q+10)) (k29_0 : P (21*q+11)) (k30_1 : P (36*q+23)) (k32_0 : P (2)) (k33_1 : P (36*q+24)) (k34_1 : P (36*q+25)) (k35_0 : P (30*q+19)) (k37_1 : P (36*q+26)) (k38_0 : P (6*q+4))
    (x : ℕ) (hx : dom (36*q+21) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 4) ∨ (4 ≤ x ∧ x < 6*q+1) ∨ (6*q+1 ≤ x ∧ x < 6*q+6) ∨ (6*q+6 ≤ x ∧ x < 9*q+5) ∨ (9*q+5 ≤ x ∧ x < 9*q+7) ∨ (9*q+7 ≤ x ∧ x < 12*q+7) ∨ (12*q+7 ≤ x ∧ x < 12*q+9) ∨ (12*q+9 ≤ x ∧ x < 15*q+9) ∨ (15*q+9 ≤ x ∧ x < 15*q+11) ∨ (15*q+11 ≤ x ∧ x < 18*q+10) ∨ (18*q+10 ≤ x ∧ x < 18*q+11) ∨ (18*q+11 ≤ x ∧ x < 21*q+11) ∨ (21*q+11 ≤ x ∧ x < 21*q+14) ∨ (21*q+14 ≤ x ∧ x < 24*q+13) ∨ (24*q+13 ≤ x ∧ x < 24*q+15) ∨ (24*q+15 ≤ x ∧ x < 27*q+14) ∨ (27*q+14 ≤ x ∧ x < 27*q+17) ∨ (27*q+17 ≤ x ∧ x < 30*q+17) ∨ (30*q+17 ≤ x ∧ x < 30*q+21) ∨ (30*q+21 ≤ x ∧ x < 36*q+18) ∨ (36*q+18 ≤ x ∧ x < 36*q+20) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 by omega) with e | e
      · exact cst k32_0 (by omega)
      · exact cst (h2_0 (0) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_0 ((x-(4))/2) (by omega)) (by omega)
      · exact cst (h2_0 ((x-(3))/2) (by omega)) (by omega)
      · exact cst (h1_0 ((x-(4))/2) (by omega)) (by omega)
      · exact cst (h2_0 ((x-(3))/2) (by omega)) (by omega)
    · rcases (show x = 6*q+1 ∨ x = 6*q+2 ∨ x = 6*q+3 ∨ x = 6*q+4 ∨ x = 6*q+5 by omega) with e | e | e | e | e
      · exact cst (h2_0 (3*q-1) (by omega)) (by omega)
      · exact cst k7_2 (by omega)
      · exact cst k5_1 (by omega)
      · exact cst k38_0 (by omega)
      · exact cst k5_2 (by omega)
    · exact cst (h1_1 (((9*q+4)-x)) (by omega)) (by omega)
    · rcases (show x = 9*q+5 ∨ x = 9*q+6 by omega) with e | e
      · exact cst k6_2 (by omega)
      · exact cst k6_1 (by omega)
    · exact cst (h0_1 ((x-(9*q+7))) (by omega)) (by omega)
    · rcases (show x = 12*q+7 ∨ x = 12*q+8 by omega) with e | e
      · exact cst k8_1 (by omega)
      · exact cst k23_0 (by omega)
    · exact cst (h2_1 (((15*q+8)-x)) (by omega)) (by omega)
    · rcases (show x = 15*q+9 ∨ x = 15*q+10 by omega) with e | e
      · exact cst k16_1 (by omega)
      · exact cst k13_0 (by omega)
    · exact cst (h3_0 ((x-(15*q+11))) (by omega)) (by omega)
    · rcases (show x = 18*q+10 by omega) with e
      · exact cst k26_0 (by omega)
    · exact cst (h2_2 (((21*q+10)-x)) (by omega)) (by omega)
    · rcases (show x = 21*q+11 ∨ x = 21*q+12 ∨ x = 21*q+13 by omega) with e | e | e
      · exact cst k29_0 (by omega)
      · exact cst k14_0 (by omega)
      · exact cst k19_0 (by omega)
    · exact cst (h3_2 ((x-(21*q+14))) (by omega)) (by omega)
    · rcases (show x = 24*q+13 ∨ x = 24*q+14 by omega) with e | e
      · exact cst k11_1 (by omega)
      · exact cst k15_2 (by omega)
    · exact cst (h1_2 (((27*q+13)-x)) (by omega)) (by omega)
    · rcases (show x = 27*q+14 ∨ x = 27*q+15 ∨ x = 27*q+16 by omega) with e | e | e
      · exact cst k4_2 (by omega)
      · exact cst k15_1 (by omega)
      · exact cst k14_1 (by omega)
    · exact cst (h0_2 ((x-(27*q+17))) (by omega)) (by omega)
    · rcases (show x = 30*q+17 ∨ x = 30*q+18 ∨ x = 30*q+19 ∨ x = 30*q+20 by omega) with e | e | e | e
      · exact cst k16_2 (by omega)
      · exact cst k20_0 (by omega)
      · exact cst k35_0 (by omega)
      · exact cst (h0_0 (3*q-1) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h0_0 (((36*q+18)-x)/2) (by omega)) (by omega)
      · exact cst (h3_1 (((36*q+17)-x)/2) (by omega)) (by omega)
      · exact cst (h0_0 (((36*q+18)-x)/2) (by omega)) (by omega)
      · exact cst (h3_1 (((36*q+17)-x)/2) (by omega)) (by omega)
    · rcases (show x = 36*q+18 ∨ x = 36*q+19 by omega) with e | e
      · exact cst (h0_0 (0) (by omega)) (by omega)
      · exact cst k20_1 (by omega)
  · rcases (show x = 36*q+21 ∨ x = 36*q+22 ∨ x = 36*q+23 ∨ x = 36*q+24 ∨ x = 36*q+25 ∨ x = 36*q+26 by omega) with e | e | e | e | e | e
    · exact cst k24_1 (by omega)
    · exact cst k25_1 (by omega)
    · exact cst k30_1 (by omega)
    · exact cst k33_1 (by omega)
    · exact cst k34_1 (by omega)
    · exact cst k37_1 (by omega)

lemma facts1 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (hx : dom (36*q+21) x) : FF (36*q+21) (ph q) (D q) 1 x :=
  cov1 q hq (fun x => FF (36*q+21) (ph q) (D q) 1 x)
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
    (f4 q (by omega)).2.2
    (f5 q (by omega)).2.1
    (f5 q (by omega)).2.2
    (f6 q (by omega)).2.1
    (f6 q (by omega)).2.2
    (f7 q (by omega)).2.2
    (f8 q (by omega)).2.1
    (f11 q (by omega)).2.1
    (f13 q (by omega)).1
    (f14 q (by omega)).1
    (f14 q (by omega)).2.1
    (f15 q (by omega)).2.1
    (f15 q (by omega)).2.2
    (f16 q (by omega)).2.1
    (f16 q (by omega)).2.2
    (f19 q (by omega)).1
    (f20 q (by omega)).1
    (f20 q (by omega)).2.1
    (f23 q (by omega)).1
    (f24 q (by omega)).2
    (f25 q (by omega)).2
    (f26 q (by omega)).1
    (f29 q (by omega)).1
    (f30 q (by omega)).2
    (f32 q (by omega)).1
    (f33 q (by omega)).2
    (f34 q (by omega)).2
    (f35 q (by omega)).1
    (f37 q (by omega)).2
    (f38 q (by omega)).1
    x hx

end C3.D
end

section
open Equiv
namespace C3.D
open C7

set_option maxHeartbeats 4000000 in
theorem conn1 (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (36*q+21) x → R x (ph q 1 x)) :
    ∀ y, dom (36*q+21) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 3*q → R (36*q+18 - 2*j) (9*q+4 - 1*j) := by
    intro j hj
    exact cst (st (36*q+18 - 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) 1 (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 3*q → R (9*q+7 + 1*j) (3 + 2*j) := by
    intro j hj
    exact cst (st (9*q+7 + 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 1 (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 3*q → R (27*q+17 + 1*j) (27*q+14 - 1*j) := by
    intro j hj
    exact cst (st (27*q+17 + 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 1 (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 3*q-1 → R (4 + 2*j) (9*q+8 + 1*j) := by
    intro j hj
    exact cst (st (4 + 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) 1 (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 3*q-1 → R (9*q+4 - 1*j) (36*q+17 - 2*j) := by
    intro j hj
    exact cst (st (9*q+4 - 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 1 (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 3*q-1 → R (27*q+13 - 1*j) (27*q+17 + 1*j) := by
    intro j hj
    exact cst (st (27*q+13 - 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 1 (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 3*q → R (3 + 2*j) (15*q+11 + 1*j) := by
    intro j hj
    exact cst (st (3 + 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) 1 (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 3*q → R (15*q+8 - 1*j) (36*q+18 - 2*j) := by
    intro j hj
    exact cst (st (15*q+8 - 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 1 (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 3*q → R (21*q+10 - 1*j) (21*q+13 + 1*j) := by
    intro j hj
    exact cst (st (21*q+10 - 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 1 (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 3*q-1 → R (15*q+11 + 1*j) (15*q+7 - 1*j) := by
    intro j hj
    exact cst (st (15*q+11 + 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 1 (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 3*q-1 → R (36*q+17 - 2*j) (21*q+10 - 1*j) := by
    intro j hj
    exact cst (st (36*q+17 - 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) 1 (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 3*q-1 → R (21*q+14 + 1*j) (4 + 2*j) := by
    intro j hj
    exact cst (st (21*q+14 + 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 1 (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 1 < 3*q-1 → R (36*q+18 - 2*(j+1)) (36*q+18 - 2*(j+2)) := by
    intro j hj
    have w0 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_0_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (36*q+18 - 2*(1)) (36*q+18 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 0 < 3*q-2 → R (9*q+7 + 1*(j+0)) (9*q+7 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+7 + 1*(j+0)) (3 + 2*(j+0)) := cst (e0_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (3 + 2*(j+0)) (15*q+11 + 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+11 + 1*(j+0)) (15*q+7 - 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+7 - 1*(j+0)) (36*q+18 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_1_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (9*q+7 + 1*(0)) (9*q+7 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 3*q → R (27*q+17 + 1*(j+1)) (27*q+17 + 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+17 + 1*(j+1)) (27*q+14 - 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+14 - 1*(j+1)) (27*q+17 + 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (27*q+17 + 1*(0)) (27*q+17 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < 3*q-3 → R (4 + 2*(j+0)) (4 + 2*(j+1)) := by
    intro j hj
    have w0 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (9*q+4 - 1*(j+2)) (36*q+17 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (36*q+17 - 2*(j+2)) (21*q+10 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (21*q+10 - 1*(j+2)) (21*q+13 + 1*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (21*q+13 + 1*(j+2)) (4 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (4 + 2*(0)) (4 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 1 < 3*q-2 → R (9*q+4 - 1*(j+1)) (9*q+4 - 1*(j+2)) := by
    intro j hj
    have w0 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_1_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (9*q+4 - 1*(1)) (9*q+4 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 3*q-1 → R (27*q+13 - 1*(j+1)) (27*q+13 - 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+13 - 1*(j+1)) (27*q+17 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+17 + 1*(j+1)) (27*q+14 - 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (27*q+13 - 1*(0)) (27*q+13 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 3*q-2 → R (3 + 2*(j+0)) (3 + 2*(j+1)) := by
    intro j hj
    have w0 : R (3 + 2*(j+0)) (15*q+11 + 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+11 + 1*(j+0)) (15*q+7 - 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+7 - 1*(j+0)) (36*q+18 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (3 + 2*(0)) (3 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 1 < 3*q-1 → R (15*q+8 - 1*(j+1)) (15*q+8 - 1*(j+2)) := by
    intro j hj
    have w0 : R (15*q+8 - 1*(j+1)) (36*q+18 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_1_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (15*q+8 - 1*(1)) (15*q+8 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 1 < 3*q-2 → R (21*q+10 - 1*(j+1)) (21*q+10 - 1*(j+2)) := by
    intro j hj
    have w0 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (9*q+4 - 1*(j+2)) (36*q+17 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (36*q+17 - 2*(j+2)) (21*q+10 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_2_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (21*q+10 - 1*(1)) (21*q+10 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 3*q-2 → R (15*q+11 + 1*(j+0)) (15*q+11 + 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+11 + 1*(j+0)) (15*q+7 - 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+7 - 1*(j+0)) (36*q+18 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (15*q+11 + 1*(0)) (15*q+11 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 1 < 3*q-2 → R (36*q+17 - 2*(j+1)) (36*q+17 - 2*(j+2)) := by
    intro j hj
    have w0 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (9*q+4 - 1*(j+2)) (36*q+17 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_1_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (36*q+17 - 2*(1)) (36*q+17 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 0 < 3*q-3 → R (21*q+14 + 1*(j+0)) (21*q+14 + 1*(j+1)) := by
    intro j hj
    have w0 : R (21*q+14 + 1*(j+0)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (9*q+4 - 1*(j+2)) (36*q+17 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (36*q+17 - 2*(j+2)) (21*q+10 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (21*q+10 - 1*(j+2)) (21*q+13 + 1*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_2_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (21*q+14 + 1*(0)) (21*q+14 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (36*q+24) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l32 q (by omega)).1 : R (2) (36*q+24))
  have n2 : R 2 (36*q+25) := tr n0 (hR.symm (cst (st (36*q+25) (by unfold dom; omega)) rfl (l34 q (by omega)).2 : R (36*q+25) (2)))
  have n3 : R 2 (9*q+7) := tr n1 (cst (st (36*q+24) (by unfold dom; omega)) rfl (l33 q (by omega)).2 : R (36*q+24) (9*q+7))
  have n4 : R 2 (30*q+19) := tr n2 (hR.symm (cst (st (30*q+19) (by unfold dom; omega)) rfl (l35 q (by omega)).1 : R (30*q+19) (36*q+25)))
  have n5 : R 2 (12*q+5) := tr n3 (cst (G0_1_0 (3*q-2) (by omega)) (by omega) (by omega) : R (9*q+7) (12*q+5))
  have n6 : R 2 (3) := tr n3 (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (9*q+7) (3))
  have n7 : R 2 (36*q+23) := tr n4 (hR.symm (cst (st (36*q+23) (by unfold dom; omega)) rfl (l30 q (by omega)).2 : R (36*q+23) (30*q+19)))
  have n8 : R 2 (6*q-2) := tr n5 (hR.symm (cst (e1_0 (3*q-3) (by omega)) (by omega) (by omega) : R (6*q-2) (12*q+5)))
  have n9 : R 2 (6*q-1) := tr n5 (cst (e0_1 (3*q-2) (by omega)) (by omega) (by omega) : R (12*q+5) (6*q-1))
  have n10 : R 2 (15*q+11) := tr n6 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (3) (15*q+11))
  have n11 : R 2 (21*q+11) := tr n7 (hR.symm (cst (st (21*q+11) (by unfold dom; omega)) rfl (l29 q (by omega)).1 : R (21*q+11) (36*q+23)))
  have n12 : R 2 (4) := tr n8 (hR.symm (cst (G1_0_0 (3*q-3) (by omega)) (by omega) (by omega) : R (4) (6*q-2)))
  have n13 : R 2 (18*q+9) := tr n9 (cst (e2_0 (3*q-2) (by omega)) (by omega) (by omega) : R (6*q-1) (18*q+9))
  have n14 : R 2 (15*q+7) := tr n10 (cst (e3_0 (0) (by omega)) (by omega) (by omega) : R (15*q+11) (15*q+7))
  have n15 : R 2 (36*q+22) := tr n11 (hR.symm (cst (st (36*q+22) (by unfold dom; omega)) rfl (l25 q (by omega)).2 : R (36*q+22) (21*q+11)))
  have n16 : R 2 (21*q+14) := tr n12 (hR.symm (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (21*q+14) (4)))
  have n17 : R 2 (12*q+9) := tr n13 (cst (e3_0 (3*q-2) (by omega)) (by omega) (by omega) : R (18*q+9) (12*q+9))
  have n18 : R 2 (36*q+16) := tr n14 (cst (e2_1 (1) (by omega)) (by omega) (by omega) : R (15*q+7) (36*q+16))
  have n19 : R 2 (18*q+10) := tr n15 (hR.symm (cst (st (18*q+10) (by unfold dom; omega)) rfl (l26 q (by omega)).1 : R (18*q+10) (36*q+22)))
  have n20 : R 2 (21*q+9) := tr n16 (hR.symm (cst (e2_2 (1) (by omega)) (by omega) (by omega) : R (21*q+9) (21*q+14)))
  have n21 : R 2 (30*q+20) := tr n17 (cst (e2_1 (3*q-1) (by omega)) (by omega) (by omega) : R (12*q+9) (30*q+20))
  have n22 : R 2 (9*q+3) := tr n18 (cst (e0_0 (1) (by omega)) (by omega) (by omega) : R (36*q+16) (9*q+3))
  have n23 : R 2 (6*q+1) := tr n19 (hR.symm (cst (e2_0 (3*q-1) (by omega)) (by omega) (by omega) : R (6*q+1) (18*q+10)))
  have n24 : R 2 (36*q+15) := tr n20 (hR.symm (cst (e3_1 (1) (by omega)) (by omega) (by omega) : R (36*q+15) (21*q+9)))
  have n25 : R 2 (6*q+5) := tr n21 (cst (e0_0 (3*q-1) (by omega)) (by omega) (by omega) : R (30*q+20) (6*q+5))
  have n26 : R 2 (12*q+6) := tr n23 (hR.symm (cst (e0_1 (3*q-1) (by omega)) (by omega) (by omega) : R (12*q+6) (6*q+1)))
  have n27 : R 2 (30*q+18) := tr n25 (cst (st (6*q+5) (by unfold dom; omega)) rfl (l5 q (by omega)).2.2 : R (6*q+5) (30*q+18))
  have n28 : R 2 (6*q) := tr n26 (hR.symm (cst (e1_0 (3*q-2) (by omega)) (by omega) (by omega) : R (6*q) (12*q+6)))
  have n29 : R 2 (30*q+16) := tr n27 (cst (st (30*q+18) (by unfold dom; omega)) rfl (l20 q (by omega)).1 : R (30*q+18) (30*q+16))
  have n30 : R 2 (24*q+12) := tr n28 (hR.symm (cst (e3_2 (3*q-2) (by omega)) (by omega) (by omega) : R (24*q+12) (6*q)))
  have n31 : R 2 (27*q+17) := tr n29 (hR.symm (cst (G0_2_0 (3*q-1) (by omega)) (by omega) (by omega) : R (27*q+17) (30*q+16)))
  have n32 : R 2 (18*q+11) := tr n30 (hR.symm (cst (e2_2 (3*q-1) (by omega)) (by omega) (by omega) : R (18*q+11) (24*q+12)))
  have n33 : R 2 (27*q+13) := tr n31 (hR.symm (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (27*q+13) (27*q+17)))
  have n34 : R 2 (27*q+14) := tr n31 (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (27*q+17) (27*q+14))
  have n35 : R 2 (9*q+6) := tr n32 (hR.symm (cst (st (9*q+6) (by unfold dom; omega)) rfl (l6 q (by omega)).2.1 : R (9*q+6) (18*q+11)))
  have n36 : R 2 (27*q+16) := tr n34 (cst (st (27*q+14) (by unfold dom; omega)) rfl (l4 q (by omega)).2.2 : R (27*q+14) (27*q+16))
  have n37 : R 2 (24*q+14) := tr n35 (hR.symm (cst (st (24*q+14) (by unfold dom; omega)) rfl (l15 q (by omega)).2.2 : R (24*q+14) (9*q+6)))
  have n38 : R 2 (15*q+9) := tr n36 (cst (st (27*q+16) (by unfold dom; omega)) rfl (l14 q (by omega)).2.1 : R (27*q+16) (15*q+9))
  have n39 : R 2 (12*q+7) := tr n37 (hR.symm (cst (st (12*q+7) (by unfold dom; omega)) rfl (l8 q (by omega)).2.1 : R (12*q+7) (24*q+14)))
  have n40 : R 2 (9*q+5) := tr n38 (cst (st (15*q+9) (by unfold dom; omega)) rfl (l16 q (by omega)).2.1 : R (15*q+9) (9*q+5))
  have n41 : R 2 (21*q+12) := tr n39 (hR.symm (cst (st (21*q+12) (by unfold dom; omega)) rfl (l14 q (by omega)).1 : R (21*q+12) (12*q+7)))
  have n42 : R 2 (27*q+15) := tr n40 (cst (st (9*q+5) (by unfold dom; omega)) rfl (l6 q (by omega)).2.2 : R (9*q+5) (27*q+15))
  have n43 : R 2 (30*q+17) := tr n41 (hR.symm (cst (st (30*q+17) (by unfold dom; omega)) rfl (l16 q (by omega)).2.2 : R (30*q+17) (21*q+12)))
  have n44 : R 2 (15*q+8) := tr n42 (cst (st (27*q+15) (by unfold dom; omega)) rfl (l15 q (by omega)).2.1 : R (27*q+15) (15*q+8))
  have n45 : R 2 (24*q+13) := tr n43 (hR.symm (cst (st (24*q+13) (by unfold dom; omega)) rfl (l11 q (by omega)).2.1 : R (24*q+13) (30*q+17)))
  have n46 : R 2 (36*q+18) := tr n44 (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (15*q+8) (36*q+18))
  have n47 : R 2 (36*q+21) := tr n45 (hR.symm (cst (st (36*q+21) (by unfold dom; omega)) rfl (l24 q (by omega)).2 : R (36*q+21) (24*q+13)))
  have n48 : R 2 (9*q+4) := tr n46 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (36*q+18) (9*q+4))
  have n49 : R 2 (12*q+8) := tr n47 (hR.symm (cst (st (12*q+8) (by unfold dom; omega)) rfl (l23 q (by omega)).1 : R (12*q+8) (36*q+21)))
  have n50 : R 2 (36*q+17) := tr n48 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (9*q+4) (36*q+17))
  have n51 : R 2 (6*q+3) := tr n49 (hR.symm (cst (st (6*q+3) (by unfold dom; omega)) rfl (l5 q (by omega)).2.1 : R (6*q+3) (12*q+8)))
  have n52 : R 2 (21*q+10) := tr n50 (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (36*q+17) (21*q+10))
  have n53 : R 2 (36*q+19) := tr n51 (hR.symm (cst (st (36*q+19) (by unfold dom; omega)) rfl (l20 q (by omega)).2.1 : R (36*q+19) (6*q+3)))
  have n54 : R 2 (21*q+13) := tr n52 (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (21*q+10) (21*q+13))
  have n55 : R 2 (6*q+2) := tr n53 (hR.symm (cst (st (6*q+2) (by unfold dom; omega)) rfl (l7 q (by omega)).2.2 : R (6*q+2) (36*q+19)))
  have n56 : R 2 (15*q+10) := tr n54 (cst (st (21*q+13) (by unfold dom; omega)) rfl (l19 q (by omega)).1 : R (21*q+13) (15*q+10))
  have n57 : R 2 (36*q+26) := tr n55 (hR.symm (cst (st (36*q+26) (by unfold dom; omega)) rfl (l37 q (by omega)).2 : R (36*q+26) (6*q+2)))
  have n58 : R 2 (6*q+4) := tr n56 (cst (st (15*q+10) (by unfold dom; omega)) rfl (l13 q (by omega)).1 : R (15*q+10) (6*q+4))
  have A0_0 : ∀ j, j < 3*q → R 2 (36*q+18 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-1) ∨ j = 0 by omega) with e | e
    · exact tr n18 (cst (G0_0_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n46 rfl (by omega)
  have A0_1 : ∀ j, j < 3*q → R 2 (9*q+7 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) ∨ j = 3*q-1 by omega) with e | e
    · exact tr n3 (cst (G0_1_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n26 rfl (by omega)
  have A0_2 : ∀ j, j < 3*q → R 2 (27*q+17 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n31 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < 3*q-1 → R 2 (4 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) ∨ j = 3*q-2 by omega) with e | e
    · exact tr n12 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n28 rfl (by omega)
  have A1_1 : ∀ j, j < 3*q-1 → R 2 (9*q+4 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-2) ∨ j = 0 by omega) with e | e
    · exact tr n22 (cst (G1_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n48 rfl (by omega)
  have A1_2 : ∀ j, j < 3*q-1 → R 2 (27*q+13 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n33 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 3*q → R 2 (3 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) ∨ j = 3*q-1 by omega) with e | e
    · exact tr n6 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n23 rfl (by omega)
  have A2_1 : ∀ j, j < 3*q → R 2 (15*q+8 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-1) ∨ j = 0 by omega) with e | e
    · exact tr n14 (cst (G2_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n44 rfl (by omega)
  have A2_2 : ∀ j, j < 3*q → R 2 (21*q+10 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-2) ∨ j = 0 ∨ j = 3*q-1 by omega) with e | e | e
    · exact tr n20 (cst (G2_2_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n52 rfl (by omega)
    · exact cst n32 rfl (by omega)
  have A3_0 : ∀ j, j < 3*q-1 → R 2 (15*q+11 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n10 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_1 : ∀ j, j < 3*q-1 → R 2 (36*q+17 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-2) ∨ j = 0 by omega) with e | e
    · exact tr n24 (cst (G3_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n50 rfl (by omega)
  have A3_2 : ∀ j, j < 3*q-1 → R 2 (21*q+14 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) ∨ j = 3*q-2 by omega) with e | e
    · exact tr n16 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n30 rfl (by omega)
  exact cov1 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n34 n51 n25 n35 n40 n55 n39 n45 n56 n41 n36 n42 n37 n38 n43 n54 n27 n53 n49 n47 n15 n19 n11 n7 n0 n1 n2 n4 n57 n58

end C3.D
end

section
open Equiv
namespace C3.D
open C7

/-- Every dart of a ring vertex of parity 2 lies on a ladder or in the core. -/
lemma cov2 (q : ℕ) (hq : 5 ≤ q) (P : ℕ → Prop)
    (h0_0 : ∀ j, j < 3*q → P (36*q+18 - 2*j))
    (h0_1 : ∀ j, j < 3*q → P (9*q+7 + 1*j))
    (h0_2 : ∀ j, j < 3*q → P (27*q+17 + 1*j))
    (h1_0 : ∀ j, j < 3*q-1 → P (4 + 2*j))
    (h1_1 : ∀ j, j < 3*q-1 → P (9*q+4 - 1*j))
    (h1_2 : ∀ j, j < 3*q-1 → P (27*q+13 - 1*j))
    (h2_0 : ∀ j, j < 3*q → P (3 + 2*j))
    (h2_1 : ∀ j, j < 3*q → P (15*q+8 - 1*j))
    (h2_2 : ∀ j, j < 3*q → P (21*q+10 - 1*j))
    (h3_0 : ∀ j, j < 3*q-1 → P (15*q+11 + 1*j))
    (h3_1 : ∀ j, j < 3*q-1 → P (36*q+17 - 2*j))
    (h3_2 : ∀ j, j < 3*q-1 → P (21*q+14 + 1*j))
    (k4_1 : P (9*q+5)) (k7_1 : P (2)) (k8_2 : P (12*q+7)) (k9_1 : P (36*q+19)) (k10_1 : P (21*q+13)) (k11_2 : P (6*q+4)) (k13_1 : P (27*q+15)) (k13_2 : P (30*q+17)) (k14_2 : P (24*q+14)) (k17_1 : P (15*q+10)) (k18_1 : P (15*q+9)) (k18_2 : P (30*q+19)) (k19_1 : P (30*q+18)) (k19_2 : P (21*q+11)) (k20_2 : P (6*q+5)) (k21_0 : P (6*q+3)) (k21_1 : P (9*q+6)) (k21_2 : P (21*q+12)) (k22_1 : P (36*q+21)) (k24_0 : P (12*q+8)) (k26_1 : P (36*q+22)) (k27_0 : P (24*q+13)) (k28_1 : P (36*q+23)) (k30_0 : P (6*q+2)) (k31_1 : P (36*q+24)) (k33_0 : P (27*q+14)) (k35_1 : P (36*q+25)) (k36_0 : P (18*q+10)) (k38_1 : P (36*q+26)) (k39_0 : P (27*q+16))
    (x : ℕ) (hx : dom (36*q+21) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 4) ∨ (4 ≤ x ∧ x < 6*q+1) ∨ (6*q+1 ≤ x ∧ x < 6*q+6) ∨ (6*q+6 ≤ x ∧ x < 9*q+5) ∨ (9*q+5 ≤ x ∧ x < 9*q+7) ∨ (9*q+7 ≤ x ∧ x < 12*q+7) ∨ (12*q+7 ≤ x ∧ x < 12*q+9) ∨ (12*q+9 ≤ x ∧ x < 15*q+9) ∨ (15*q+9 ≤ x ∧ x < 15*q+11) ∨ (15*q+11 ≤ x ∧ x < 18*q+10) ∨ (18*q+10 ≤ x ∧ x < 18*q+11) ∨ (18*q+11 ≤ x ∧ x < 21*q+11) ∨ (21*q+11 ≤ x ∧ x < 21*q+14) ∨ (21*q+14 ≤ x ∧ x < 24*q+13) ∨ (24*q+13 ≤ x ∧ x < 24*q+15) ∨ (24*q+15 ≤ x ∧ x < 27*q+14) ∨ (27*q+14 ≤ x ∧ x < 27*q+17) ∨ (27*q+17 ≤ x ∧ x < 30*q+17) ∨ (30*q+17 ≤ x ∧ x < 30*q+21) ∨ (30*q+21 ≤ x ∧ x < 36*q+18) ∨ (36*q+18 ≤ x ∧ x < 36*q+20) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 by omega) with e | e
      · exact cst k7_1 (by omega)
      · exact cst (h2_0 (0) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_0 ((x-(4))/2) (by omega)) (by omega)
      · exact cst (h2_0 ((x-(3))/2) (by omega)) (by omega)
      · exact cst (h1_0 ((x-(4))/2) (by omega)) (by omega)
      · exact cst (h2_0 ((x-(3))/2) (by omega)) (by omega)
    · rcases (show x = 6*q+1 ∨ x = 6*q+2 ∨ x = 6*q+3 ∨ x = 6*q+4 ∨ x = 6*q+5 by omega) with e | e | e | e | e
      · exact cst (h2_0 (3*q-1) (by omega)) (by omega)
      · exact cst k30_0 (by omega)
      · exact cst k21_0 (by omega)
      · exact cst k11_2 (by omega)
      · exact cst k20_2 (by omega)
    · exact cst (h1_1 (((9*q+4)-x)) (by omega)) (by omega)
    · rcases (show x = 9*q+5 ∨ x = 9*q+6 by omega) with e | e
      · exact cst k4_1 (by omega)
      · exact cst k21_1 (by omega)
    · exact cst (h0_1 ((x-(9*q+7))) (by omega)) (by omega)
    · rcases (show x = 12*q+7 ∨ x = 12*q+8 by omega) with e | e
      · exact cst k8_2 (by omega)
      · exact cst k24_0 (by omega)
    · exact cst (h2_1 (((15*q+8)-x)) (by omega)) (by omega)
    · rcases (show x = 15*q+9 ∨ x = 15*q+10 by omega) with e | e
      · exact cst k18_1 (by omega)
      · exact cst k17_1 (by omega)
    · exact cst (h3_0 ((x-(15*q+11))) (by omega)) (by omega)
    · rcases (show x = 18*q+10 by omega) with e
      · exact cst k36_0 (by omega)
    · exact cst (h2_2 (((21*q+10)-x)) (by omega)) (by omega)
    · rcases (show x = 21*q+11 ∨ x = 21*q+12 ∨ x = 21*q+13 by omega) with e | e | e
      · exact cst k19_2 (by omega)
      · exact cst k21_2 (by omega)
      · exact cst k10_1 (by omega)
    · exact cst (h3_2 ((x-(21*q+14))) (by omega)) (by omega)
    · rcases (show x = 24*q+13 ∨ x = 24*q+14 by omega) with e | e
      · exact cst k27_0 (by omega)
      · exact cst k14_2 (by omega)
    · exact cst (h1_2 (((27*q+13)-x)) (by omega)) (by omega)
    · rcases (show x = 27*q+14 ∨ x = 27*q+15 ∨ x = 27*q+16 by omega) with e | e | e
      · exact cst k33_0 (by omega)
      · exact cst k13_1 (by omega)
      · exact cst k39_0 (by omega)
    · exact cst (h0_2 ((x-(27*q+17))) (by omega)) (by omega)
    · rcases (show x = 30*q+17 ∨ x = 30*q+18 ∨ x = 30*q+19 ∨ x = 30*q+20 by omega) with e | e | e | e
      · exact cst k13_2 (by omega)
      · exact cst k19_1 (by omega)
      · exact cst k18_2 (by omega)
      · exact cst (h0_0 (3*q-1) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h0_0 (((36*q+18)-x)/2) (by omega)) (by omega)
      · exact cst (h3_1 (((36*q+17)-x)/2) (by omega)) (by omega)
      · exact cst (h0_0 (((36*q+18)-x)/2) (by omega)) (by omega)
      · exact cst (h3_1 (((36*q+17)-x)/2) (by omega)) (by omega)
    · rcases (show x = 36*q+18 ∨ x = 36*q+19 by omega) with e | e
      · exact cst (h0_0 (0) (by omega)) (by omega)
      · exact cst k9_1 (by omega)
  · rcases (show x = 36*q+21 ∨ x = 36*q+22 ∨ x = 36*q+23 ∨ x = 36*q+24 ∨ x = 36*q+25 ∨ x = 36*q+26 by omega) with e | e | e | e | e | e
    · exact cst k22_1 (by omega)
    · exact cst k26_1 (by omega)
    · exact cst k28_1 (by omega)
    · exact cst k31_1 (by omega)
    · exact cst k35_1 (by omega)
    · exact cst k38_1 (by omega)

lemma facts2 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (hx : dom (36*q+21) x) : FF (36*q+21) (ph q) (D q) 2 x :=
  cov2 q hq (fun x => FF (36*q+21) (ph q) (D q) 2 x)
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
    (f4 q (by omega)).2.1
    (f7 q (by omega)).2.1
    (f8 q (by omega)).2.2
    (f9 q (by omega)).2.1
    (f10 q (by omega)).2.1
    (f11 q (by omega)).2.2
    (f13 q (by omega)).2.1
    (f13 q (by omega)).2.2
    (f14 q (by omega)).2.2
    (f17 q (by omega)).2.1
    (f18 q (by omega)).2.1
    (f18 q (by omega)).2.2
    (f19 q (by omega)).2.1
    (f19 q (by omega)).2.2
    (f20 q (by omega)).2.2
    (f21 q (by omega)).1
    (f21 q (by omega)).2.1
    (f21 q (by omega)).2.2
    (f22 q (by omega)).2
    (f24 q (by omega)).1
    (f26 q (by omega)).2
    (f27 q (by omega)).1
    (f28 q (by omega)).2
    (f30 q (by omega)).1
    (f31 q (by omega)).2
    (f33 q (by omega)).1
    (f35 q (by omega)).2
    (f36 q (by omega)).1
    (f38 q (by omega)).2
    (f39 q (by omega)).1
    x hx

end C3.D
end

section
open Equiv
namespace C3.D
open C7

set_option maxHeartbeats 4000000 in
theorem conn2 (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (36*q+21) x → R x (ph q 2 x)) :
    ∀ y, dom (36*q+21) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 3*q → R (36*q+18 - 2*j) (9*q+4 - 1*j) := by
    intro j hj
    exact cst (st (36*q+18 - 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) 2 (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 3*q → R (9*q+7 + 1*j) (3 + 2*j) := by
    intro j hj
    exact cst (st (9*q+7 + 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 2 (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 3*q → R (27*q+17 + 1*j) (27*q+14 - 1*j) := by
    intro j hj
    exact cst (st (27*q+17 + 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 2 (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 3*q-1 → R (4 + 2*j) (9*q+8 + 1*j) := by
    intro j hj
    exact cst (st (4 + 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) 2 (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 3*q-1 → R (9*q+4 - 1*j) (36*q+17 - 2*j) := by
    intro j hj
    exact cst (st (9*q+4 - 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 2 (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 3*q-1 → R (27*q+13 - 1*j) (27*q+17 + 1*j) := by
    intro j hj
    exact cst (st (27*q+13 - 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 2 (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 3*q → R (3 + 2*j) (15*q+11 + 1*j) := by
    intro j hj
    exact cst (st (3 + 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) 2 (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 3*q → R (15*q+8 - 1*j) (36*q+18 - 2*j) := by
    intro j hj
    exact cst (st (15*q+8 - 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 2 (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 3*q → R (21*q+10 - 1*j) (21*q+13 + 1*j) := by
    intro j hj
    exact cst (st (21*q+10 - 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 2 (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 3*q-1 → R (15*q+11 + 1*j) (15*q+7 - 1*j) := by
    intro j hj
    exact cst (st (15*q+11 + 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 2 (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 3*q-1 → R (36*q+17 - 2*j) (21*q+10 - 1*j) := by
    intro j hj
    exact cst (st (36*q+17 - 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) 2 (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 3*q-1 → R (21*q+14 + 1*j) (4 + 2*j) := by
    intro j hj
    exact cst (st (21*q+14 + 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 2 (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 1 < 3*q-1 → R (36*q+18 - 2*(j+1)) (36*q+18 - 2*(j+2)) := by
    intro j hj
    have w0 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_0_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (36*q+18 - 2*(1)) (36*q+18 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 0 < 3*q-2 → R (9*q+7 + 1*(j+0)) (9*q+7 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+7 + 1*(j+0)) (3 + 2*(j+0)) := cst (e0_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (3 + 2*(j+0)) (15*q+11 + 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+11 + 1*(j+0)) (15*q+7 - 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+7 - 1*(j+0)) (36*q+18 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_1_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (9*q+7 + 1*(0)) (9*q+7 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 3*q → R (27*q+17 + 1*(j+1)) (27*q+17 + 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+17 + 1*(j+1)) (27*q+14 - 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+14 - 1*(j+1)) (27*q+17 + 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (27*q+17 + 1*(0)) (27*q+17 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < 3*q-3 → R (4 + 2*(j+0)) (4 + 2*(j+1)) := by
    intro j hj
    have w0 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (9*q+4 - 1*(j+2)) (36*q+17 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (36*q+17 - 2*(j+2)) (21*q+10 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (21*q+10 - 1*(j+2)) (21*q+13 + 1*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (21*q+13 + 1*(j+2)) (4 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (4 + 2*(0)) (4 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 1 < 3*q-2 → R (9*q+4 - 1*(j+1)) (9*q+4 - 1*(j+2)) := by
    intro j hj
    have w0 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_1_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (9*q+4 - 1*(1)) (9*q+4 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 3*q-1 → R (27*q+13 - 1*(j+1)) (27*q+13 - 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+13 - 1*(j+1)) (27*q+17 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+17 + 1*(j+1)) (27*q+14 - 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (27*q+13 - 1*(0)) (27*q+13 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 3*q-2 → R (3 + 2*(j+0)) (3 + 2*(j+1)) := by
    intro j hj
    have w0 : R (3 + 2*(j+0)) (15*q+11 + 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+11 + 1*(j+0)) (15*q+7 - 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+7 - 1*(j+0)) (36*q+18 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (3 + 2*(0)) (3 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 1 < 3*q-1 → R (15*q+8 - 1*(j+1)) (15*q+8 - 1*(j+2)) := by
    intro j hj
    have w0 : R (15*q+8 - 1*(j+1)) (36*q+18 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_1_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (15*q+8 - 1*(1)) (15*q+8 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 1 < 3*q-2 → R (21*q+10 - 1*(j+1)) (21*q+10 - 1*(j+2)) := by
    intro j hj
    have w0 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (9*q+4 - 1*(j+2)) (36*q+17 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (36*q+17 - 2*(j+2)) (21*q+10 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_2_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (21*q+10 - 1*(1)) (21*q+10 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 3*q-2 → R (15*q+11 + 1*(j+0)) (15*q+11 + 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+11 + 1*(j+0)) (15*q+7 - 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+7 - 1*(j+0)) (36*q+18 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (15*q+11 + 1*(0)) (15*q+11 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 1 < 3*q-2 → R (36*q+17 - 2*(j+1)) (36*q+17 - 2*(j+2)) := by
    intro j hj
    have w0 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (9*q+4 - 1*(j+2)) (36*q+17 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_1_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (36*q+17 - 2*(1)) (36*q+17 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 0 < 3*q-3 → R (21*q+14 + 1*(j+0)) (21*q+14 + 1*(j+1)) := by
    intro j hj
    have w0 : R (21*q+14 + 1*(j+0)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (9*q+4 - 1*(j+2)) (36*q+17 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (36*q+17 - 2*(j+2)) (21*q+10 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (21*q+10 - 1*(j+2)) (21*q+13 + 1*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_2_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (21*q+14 + 1*(0)) (21*q+14 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (6*q+4) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l7 q (by omega)).2.1 : R (2) (6*q+4))
  have n2 : R 2 (6*q+5) := tr n0 (hR.symm (cst (st (6*q+5) (by unfold dom; omega)) rfl (l20 q (by omega)).2.2 : R (6*q+5) (2)))
  have n3 : R 2 (12*q+8) := tr n1 (cst (st (6*q+4) (by unfold dom; omega)) rfl (l11 q (by omega)).2.2 : R (6*q+4) (12*q+8))
  have n4 : R 2 (30*q+20) := tr n2 (hR.symm (cst (e0_0 (3*q-1) (by omega)) (by omega) (by omega) : R (30*q+20) (6*q+5)))
  have n5 : R 2 (36*q+21) := tr n3 (cst (st (12*q+8) (by unfold dom; omega)) rfl (l24 q (by omega)).1 : R (12*q+8) (36*q+21))
  have n6 : R 2 (36*q+16) := tr n4 (hR.symm (cst (G0_0_0 (3*q-2) (by omega)) (by omega) (by omega) : R (36*q+16) (30*q+20)))
  have n7 : R 2 (24*q+13) := tr n5 (cst (st (36*q+21) (by unfold dom; omega)) rfl (l22 q (by omega)).2 : R (36*q+21) (24*q+13))
  have n8 : R 2 (15*q+7) := tr n6 (hR.symm (cst (e2_1 (1) (by omega)) (by omega) (by omega) : R (15*q+7) (36*q+16)))
  have n9 : R 2 (9*q+3) := tr n6 (cst (e0_0 (1) (by omega)) (by omega) (by omega) : R (36*q+16) (9*q+3))
  have n10 : R 2 (36*q+22) := tr n7 (cst (st (24*q+13) (by unfold dom; omega)) rfl (l27 q (by omega)).1 : R (24*q+13) (36*q+22))
  have n11 : R 2 (15*q+11) := tr n8 (hR.symm (cst (e3_0 (0) (by omega)) (by omega) (by omega) : R (15*q+11) (15*q+7)))
  have n12 : R 2 (36*q+15) := tr n9 (cst (e1_1 (1) (by omega)) (by omega) (by omega) : R (9*q+3) (36*q+15))
  have n13 : R 2 (18*q+11) := tr n10 (cst (st (36*q+22) (by unfold dom; omega)) rfl (l26 q (by omega)).2 : R (36*q+22) (18*q+11))
  have n14 : R 2 (3) := tr n11 (hR.symm (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (3) (15*q+11)))
  have n15 : R 2 (21*q+9) := tr n12 (cst (e3_1 (1) (by omega)) (by omega) (by omega) : R (36*q+15) (21*q+9))
  have n16 : R 2 (24*q+12) := tr n13 (cst (e2_2 (3*q-1) (by omega)) (by omega) (by omega) : R (18*q+11) (24*q+12))
  have n17 : R 2 (9*q+7) := tr n14 (hR.symm (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (9*q+7) (3)))
  have n18 : R 2 (21*q+14) := tr n15 (cst (e2_2 (1) (by omega)) (by omega) (by omega) : R (21*q+9) (21*q+14))
  have n19 : R 2 (6*q) := tr n16 (cst (e3_2 (3*q-2) (by omega)) (by omega) (by omega) : R (24*q+12) (6*q))
  have n20 : R 2 (15*q+9) := tr n17 (hR.symm (cst (st (15*q+9) (by unfold dom; omega)) rfl (l18 q (by omega)).2.1 : R (15*q+9) (9*q+7)))
  have n21 : R 2 (4) := tr n18 (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (21*q+14) (4))
  have n22 : R 2 (12*q+6) := tr n19 (cst (e1_0 (3*q-2) (by omega)) (by omega) (by omega) : R (6*q) (12*q+6))
  have n23 : R 2 (6*q+3) := tr n20 (hR.symm (cst (st (6*q+3) (by unfold dom; omega)) rfl (l21 q (by omega)).1 : R (6*q+3) (15*q+9)))
  have n24 : R 2 (6*q+1) := tr n22 (cst (e0_1 (3*q-1) (by omega)) (by omega) (by omega) : R (12*q+6) (6*q+1))
  have n25 : R 2 (21*q+11) := tr n23 (hR.symm (cst (st (21*q+11) (by unfold dom; omega)) rfl (l19 q (by omega)).2.2 : R (21*q+11) (6*q+3)))
  have n26 : R 2 (18*q+10) := tr n24 (cst (e2_0 (3*q-1) (by omega)) (by omega) (by omega) : R (6*q+1) (18*q+10))
  have n27 : R 2 (27*q+15) := tr n25 (hR.symm (cst (st (27*q+15) (by unfold dom; omega)) rfl (l13 q (by omega)).2.1 : R (27*q+15) (21*q+11)))
  have n28 : R 2 (36*q+25) := tr n26 (cst (st (18*q+10) (by unfold dom; omega)) rfl (l36 q (by omega)).1 : R (18*q+10) (36*q+25))
  have n29 : R 2 (21*q+12) := tr n27 (hR.symm (cst (st (21*q+12) (by unfold dom; omega)) rfl (l21 q (by omega)).2.2 : R (21*q+12) (27*q+15)))
  have n30 : R 2 (6*q+2) := tr n28 (cst (st (36*q+25) (by unfold dom; omega)) rfl (l35 q (by omega)).2 : R (36*q+25) (6*q+2))
  have n31 : R 2 (30*q+19) := tr n29 (hR.symm (cst (st (30*q+19) (by unfold dom; omega)) rfl (l18 q (by omega)).2.2 : R (30*q+19) (21*q+12)))
  have n32 : R 2 (36*q+23) := tr n30 (cst (st (6*q+2) (by unfold dom; omega)) rfl (l30 q (by omega)).1 : R (6*q+2) (36*q+23))
  have n33 : R 2 (15*q+10) := tr n31 (hR.symm (cst (st (15*q+10) (by unfold dom; omega)) rfl (l17 q (by omega)).2.1 : R (15*q+10) (30*q+19)))
  have n34 : R 2 (27*q+16) := tr n32 (cst (st (36*q+23) (by unfold dom; omega)) rfl (l28 q (by omega)).2 : R (36*q+23) (27*q+16))
  have n35 : R 2 (36*q+24) := tr n33 (hR.symm (cst (st (36*q+24) (by unfold dom; omega)) rfl (l31 q (by omega)).2 : R (36*q+24) (15*q+10)))
  have n36 : R 2 (36*q+26) := tr n34 (cst (st (27*q+16) (by unfold dom; omega)) rfl (l39 q (by omega)).1 : R (27*q+16) (36*q+26))
  have n37 : R 2 (27*q+14) := tr n35 (hR.symm (cst (st (27*q+14) (by unfold dom; omega)) rfl (l33 q (by omega)).1 : R (27*q+14) (36*q+24)))
  have n38 : R 2 (30*q+17) := tr n36 (cst (st (36*q+26) (by unfold dom; omega)) rfl (l38 q (by omega)).2 : R (36*q+26) (30*q+17))
  have n39 : R 2 (27*q+17) := tr n37 (hR.symm (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (27*q+17) (27*q+14)))
  have n40 : R 2 (9*q+6) := tr n38 (cst (st (30*q+17) (by unfold dom; omega)) rfl (l13 q (by omega)).2.2 : R (30*q+17) (9*q+6))
  have n41 : R 2 (30*q+16) := tr n39 (cst (G0_2_0 (3*q-1) (by omega)) (by omega) (by omega) : R (27*q+17) (30*q+16))
  have n42 : R 2 (27*q+13) := tr n39 (hR.symm (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (27*q+13) (27*q+17)))
  have n43 : R 2 (30*q+18) := tr n40 (cst (st (9*q+6) (by unfold dom; omega)) rfl (l21 q (by omega)).2.1 : R (9*q+6) (30*q+18))
  have n44 : R 2 (36*q+19) := tr n41 (hR.symm (cst (st (36*q+19) (by unfold dom; omega)) rfl (l9 q (by omega)).2.1 : R (36*q+19) (30*q+16)))
  have n45 : R 2 (15*q+8) := tr n43 (cst (st (30*q+18) (by unfold dom; omega)) rfl (l19 q (by omega)).2.1 : R (30*q+18) (15*q+8))
  have n46 : R 2 (9*q+5) := tr n44 (hR.symm (cst (st (9*q+5) (by unfold dom; omega)) rfl (l4 q (by omega)).2.1 : R (9*q+5) (36*q+19)))
  have n47 : R 2 (36*q+18) := tr n45 (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (15*q+8) (36*q+18))
  have n48 : R 2 (24*q+14) := tr n46 (hR.symm (cst (st (24*q+14) (by unfold dom; omega)) rfl (l14 q (by omega)).2.2 : R (24*q+14) (9*q+5)))
  have n49 : R 2 (9*q+4) := tr n47 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (36*q+18) (9*q+4))
  have n50 : R 2 (12*q+7) := tr n48 (hR.symm (cst (st (12*q+7) (by unfold dom; omega)) rfl (l8 q (by omega)).2.2 : R (12*q+7) (24*q+14)))
  have n51 : R 2 (36*q+17) := tr n49 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (9*q+4) (36*q+17))
  have n52 : R 2 (21*q+13) := tr n50 (hR.symm (cst (st (21*q+13) (by unfold dom; omega)) rfl (l10 q (by omega)).2.1 : R (21*q+13) (12*q+7)))
  have n53 : R 2 (21*q+10) := tr n51 (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (36*q+17) (21*q+10))
  have A0_0 : ∀ j, j < 3*q → R 2 (36*q+18 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-1) ∨ j = 0 by omega) with e | e
    · exact tr n6 (cst (G0_0_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n47 rfl (by omega)
  have A0_1 : ∀ j, j < 3*q → R 2 (9*q+7 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) ∨ j = 3*q-1 by omega) with e | e
    · exact tr n17 (cst (G0_1_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n22 rfl (by omega)
  have A0_2 : ∀ j, j < 3*q → R 2 (27*q+17 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n39 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < 3*q-1 → R 2 (4 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) ∨ j = 3*q-2 by omega) with e | e
    · exact tr n21 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n19 rfl (by omega)
  have A1_1 : ∀ j, j < 3*q-1 → R 2 (9*q+4 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-2) ∨ j = 0 by omega) with e | e
    · exact tr n9 (cst (G1_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n49 rfl (by omega)
  have A1_2 : ∀ j, j < 3*q-1 → R 2 (27*q+13 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n42 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 3*q → R 2 (3 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) ∨ j = 3*q-1 by omega) with e | e
    · exact tr n14 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n24 rfl (by omega)
  have A2_1 : ∀ j, j < 3*q → R 2 (15*q+8 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-1) ∨ j = 0 by omega) with e | e
    · exact tr n8 (cst (G2_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n45 rfl (by omega)
  have A2_2 : ∀ j, j < 3*q → R 2 (21*q+10 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-2) ∨ j = 0 ∨ j = 3*q-1 by omega) with e | e | e
    · exact tr n15 (cst (G2_2_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n53 rfl (by omega)
    · exact cst n13 rfl (by omega)
  have A3_0 : ∀ j, j < 3*q-1 → R 2 (15*q+11 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n11 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_1 : ∀ j, j < 3*q-1 → R 2 (36*q+17 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-2) ∨ j = 0 by omega) with e | e
    · exact tr n12 (cst (G3_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n51 rfl (by omega)
  have A3_2 : ∀ j, j < 3*q-1 → R 2 (21*q+14 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) ∨ j = 3*q-2 by omega) with e | e
    · exact tr n18 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n16 rfl (by omega)
  exact cov2 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n46 n0 n50 n44 n52 n1 n27 n38 n48 n33 n20 n31 n43 n25 n2 n23 n40 n29 n5 n3 n10 n7 n32 n30 n35 n37 n28 n26 n36 n34

end C3.D
end

section
open Equiv
namespace C3.D
open C7

lemma apx (q : ℕ) (hq : 5 ≤ q) : ∀ j < 6, ∀ p < 3, 2 ≤ D q j p ∧ D q j p + 2 ≤ 36*q+21 ∧ D q j p % 3 = D q j 0 % 3 ∧ D q j p % 3 ≠ 0 ∧
    ph q ((p + D q j p) % 3) (36*q+21 + j) = 36*q+21 - D q j p := by
  intro j hj p hp
  interval_cases j <;> interval_cases p
  · have e : D q 0 0 = 12*q+8 := by unfold D; simp
    rw [e, show (0 + (12*q+8)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l22 q (by omega)).2.trans (by omega)
  · have e : D q 0 1 = 12*q+8 := by unfold D; simp
    have e0 : D q 0 0 = 12*q+8 := by unfold D; simp
    rw [e0, e, show (1 + (12*q+8)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l23 q (by omega)).2.trans (by omega)
  · have e : D q 0 2 = 12*q+8 := by unfold D; simp
    have e0 : D q 0 0 = 12*q+8 := by unfold D; simp
    rw [e0, e, show (2 + (12*q+8)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l24 q (by omega)).2.trans (by omega)
  · have e : D q 1 0 = 15*q+10 := by unfold D; simp
    rw [e, show (0 + (15*q+10)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l25 q (by omega)).2.trans (by omega)
  · have e : D q 1 1 = 18*q+10 := by unfold D; simp
    have e0 : D q 1 0 = 15*q+10 := by unfold D; simp
    rw [e0, e, show (1 + (18*q+10)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l26 q (by omega)).2.trans (by omega)
  · have e : D q 1 2 = 24*q+13 := by unfold D; simp
    have e0 : D q 1 0 = 15*q+10 := by unfold D; simp
    rw [e0, e, show (2 + (24*q+13)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l27 q (by omega)).2.trans (by omega)
  · have e : D q 2 0 = 9*q+5 := by unfold D; simp
    rw [e, show (0 + (9*q+5)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l28 q (by omega)).2.trans (by omega)
  · have e : D q 2 1 = 21*q+11 := by unfold D; simp
    have e0 : D q 2 0 = 9*q+5 := by unfold D; simp
    rw [e0, e, show (1 + (21*q+11)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l29 q (by omega)).2.trans (by omega)
  · have e : D q 2 2 = 6*q+2 := by unfold D; simp
    have e0 : D q 2 0 = 9*q+5 := by unfold D; simp
    rw [e0, e, show (2 + (6*q+2)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l30 q (by omega)).2.trans (by omega)
  · have e : D q 3 0 = 21*q+11 := by unfold D; simp
    rw [e, show (0 + (21*q+11)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l31 q (by omega)).2.trans (by omega)
  · have e : D q 3 1 = 2 := by unfold D; simp
    have e0 : D q 3 0 = 21*q+11 := by unfold D; simp
    rw [e0, e, show (1 + (2)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l32 q (by omega)).2.trans (by omega)
  · have e : D q 3 2 = 27*q+14 := by unfold D; simp
    have e0 : D q 3 0 = 21*q+11 := by unfold D; simp
    rw [e0, e, show (2 + (27*q+14)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l33 q (by omega)).2.trans (by omega)
  · have e : D q 4 0 = 36*q+19 := by unfold D; simp
    rw [e, show (0 + (36*q+19)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l34 q (by omega)).2.trans (by omega)
  · have e : D q 4 1 = 30*q+19 := by unfold D; simp
    have e0 : D q 4 0 = 36*q+19 := by unfold D; simp
    rw [e0, e, show (1 + (30*q+19)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l35 q (by omega)).2.trans (by omega)
  · have e : D q 4 2 = 18*q+10 := by unfold D; simp
    have e0 : D q 4 0 = 36*q+19 := by unfold D; simp
    rw [e0, e, show (2 + (18*q+10)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l36 q (by omega)).2.trans (by omega)
  · have e : D q 5 0 = 30*q+19 := by unfold D; simp
    rw [e, show (0 + (30*q+19)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l37 q (by omega)).2.trans (by omega)
  · have e : D q 5 1 = 6*q+4 := by unfold D; simp
    have e0 : D q 5 0 = 30*q+19 := by unfold D; simp
    rw [e0, e, show (1 + (6*q+4)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l38 q (by omega)).2.trans (by omega)
  · have e : D q 5 2 = 27*q+16 := by unfold D; simp
    have e0 : D q 5 0 = 30*q+19 := by unfold D; simp
    rw [e0, e, show (2 + (27*q+16)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l39 q (by omega)).2.trans (by omega)

lemma sums (q : ℕ) (hq : 5 ≤ q) : ∀ j < 6, Nat.gcd (D q j 0 + D q j 1 + D q j 2) (36*q+21) = 3 := by
  intro j hj
  interval_cases j
  · have e : D q 0 0 + D q 0 1 + D q 0 2 = 36*q+24 := by unfold D; simp; omega
    rw [e]; exact gcd_three 1 1 3 (by omega) (by omega) (by omega)
  · have e : D q 1 0 + D q 1 1 + D q 1 2 = 57*q+33 := by unfold D; simp; omega
    rw [e]; exact gcd_three 12 19 3 (by omega) (by omega) (by omega)
  · have e : D q 2 0 + D q 2 1 + D q 2 2 = 36*q+18 := by unfold D; simp; omega
    rw [e]; exact gcd_three 1 1 3 (by omega) (by omega) (by omega)
  · have e : D q 3 0 + D q 3 1 + D q 3 2 = 48*q+27 := by unfold D; simp; omega
    rw [e]; exact gcd_three 3 4 3 (by omega) (by omega) (by omega)
  · have e : D q 4 0 + D q 4 1 + D q 4 2 = 84*q+48 := by unfold D; simp; omega
    rw [e]; exact gcd_three 3 7 3 (by omega) (by omega) (by omega)
  · have e : D q 5 0 + D q 5 1 + D q 5 2 = 63*q+39 := by unfold D; simp; omega
    rw [e]; exact gcd_three 4 7 9 (by omega) (by omega) (by omega)

theorem bas (q : ℕ) (hq : 5 ≤ q) : Bas (36*q+21) (ph q) (D q) where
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

end C3.D
end

section
open Equiv
namespace C3.D
open C7

set_option maxHeartbeats 4000000 in
theorem connH0 (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (36*q+21) x → x ≠ 30*q+19 → x ≠ 36*q+24 → x ≠ 36*q+25 → R x (ph q 0 x)) (a0 : R (30*q+19) (36*q+19)) (a1 : R (36*q+24) (18*q+11)) (a2 : R (36*q+25) (36*q+26)) :
    ∀ y, dom (36*q+21) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 3*q → R (36*q+18 - 2*j) (9*q+4 - 1*j) := by
    intro j hj
    exact cst (st (36*q+18 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 3*q → R (9*q+7 + 1*j) (3 + 2*j) := by
    intro j hj
    exact cst (st (9*q+7 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 3*q → R (27*q+17 + 1*j) (27*q+14 - 1*j) := by
    intro j hj
    exact cst (st (27*q+17 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 3*q-1 → R (4 + 2*j) (9*q+8 + 1*j) := by
    intro j hj
    exact cst (st (4 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 3*q-1 → R (9*q+4 - 1*j) (36*q+17 - 2*j) := by
    intro j hj
    exact cst (st (9*q+4 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 3*q-1 → R (27*q+13 - 1*j) (27*q+17 + 1*j) := by
    intro j hj
    exact cst (st (27*q+13 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 3*q → R (3 + 2*j) (15*q+11 + 1*j) := by
    intro j hj
    exact cst (st (3 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 3*q → R (15*q+8 - 1*j) (36*q+18 - 2*j) := by
    intro j hj
    exact cst (st (15*q+8 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 3*q → R (21*q+10 - 1*j) (21*q+13 + 1*j) := by
    intro j hj
    exact cst (st (21*q+10 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 3*q-1 → R (15*q+11 + 1*j) (15*q+7 - 1*j) := by
    intro j hj
    exact cst (st (15*q+11 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 3*q-1 → R (36*q+17 - 2*j) (21*q+10 - 1*j) := by
    intro j hj
    exact cst (st (36*q+17 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 3*q-1 → R (21*q+14 + 1*j) (4 + 2*j) := by
    intro j hj
    exact cst (st (21*q+14 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 1 < 3*q-1 → R (36*q+18 - 2*(j+1)) (36*q+18 - 2*(j+2)) := by
    intro j hj
    have w0 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_0_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (36*q+18 - 2*(1)) (36*q+18 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 0 < 3*q-2 → R (9*q+7 + 1*(j+0)) (9*q+7 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+7 + 1*(j+0)) (3 + 2*(j+0)) := cst (e0_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (3 + 2*(j+0)) (15*q+11 + 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+11 + 1*(j+0)) (15*q+7 - 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+7 - 1*(j+0)) (36*q+18 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_1_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (9*q+7 + 1*(0)) (9*q+7 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 3*q → R (27*q+17 + 1*(j+1)) (27*q+17 + 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+17 + 1*(j+1)) (27*q+14 - 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+14 - 1*(j+1)) (27*q+17 + 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (27*q+17 + 1*(0)) (27*q+17 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < 3*q-3 → R (4 + 2*(j+0)) (4 + 2*(j+1)) := by
    intro j hj
    have w0 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (9*q+4 - 1*(j+2)) (36*q+17 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (36*q+17 - 2*(j+2)) (21*q+10 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (21*q+10 - 1*(j+2)) (21*q+13 + 1*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (21*q+13 + 1*(j+2)) (4 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (4 + 2*(0)) (4 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 1 < 3*q-2 → R (9*q+4 - 1*(j+1)) (9*q+4 - 1*(j+2)) := by
    intro j hj
    have w0 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_1_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (9*q+4 - 1*(1)) (9*q+4 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 3*q-1 → R (27*q+13 - 1*(j+1)) (27*q+13 - 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+13 - 1*(j+1)) (27*q+17 + 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+17 + 1*(j+1)) (27*q+14 - 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (27*q+13 - 1*(0)) (27*q+13 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 3*q-2 → R (3 + 2*(j+0)) (3 + 2*(j+1)) := by
    intro j hj
    have w0 : R (3 + 2*(j+0)) (15*q+11 + 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+11 + 1*(j+0)) (15*q+7 - 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+7 - 1*(j+0)) (36*q+18 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (3 + 2*(0)) (3 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 1 < 3*q-1 → R (15*q+8 - 1*(j+1)) (15*q+8 - 1*(j+2)) := by
    intro j hj
    have w0 : R (15*q+8 - 1*(j+1)) (36*q+18 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_1_0 : ∀ j, j + 1 ≤ 3*q-1+0 → R (15*q+8 - 1*(1)) (15*q+8 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 1 < 3*q-2 → R (21*q+10 - 1*(j+1)) (21*q+10 - 1*(j+2)) := by
    intro j hj
    have w0 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (9*q+4 - 1*(j+2)) (36*q+17 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (36*q+17 - 2*(j+2)) (21*q+10 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_2_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (21*q+10 - 1*(1)) (21*q+10 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 3*q-2 → R (15*q+11 + 1*(j+0)) (15*q+11 + 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+11 + 1*(j+0)) (15*q+7 - 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+7 - 1*(j+0)) (36*q+18 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+18 - 2*(j+1)) (9*q+4 - 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+4 - 1*(j+1)) (36*q+17 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 3*q-2+0 → R (15*q+11 + 1*(0)) (15*q+11 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 1 < 3*q-2 → R (36*q+17 - 2*(j+1)) (36*q+17 - 2*(j+2)) := by
    intro j hj
    have w0 : R (36*q+17 - 2*(j+1)) (21*q+10 - 1*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+10 - 1*(j+1)) (21*q+13 + 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (21*q+13 + 1*(j+1)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (9*q+4 - 1*(j+2)) (36*q+17 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_1_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (36*q+17 - 2*(1)) (36*q+17 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 0 < 3*q-3 → R (21*q+14 + 1*(j+0)) (21*q+14 + 1*(j+1)) := by
    intro j hj
    have w0 : R (21*q+14 + 1*(j+0)) (4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (4 + 2*(j+0)) (9*q+8 + 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+8 + 1*(j+0)) (3 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (3 + 2*(j+1)) (15*q+11 + 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (15*q+11 + 1*(j+1)) (15*q+7 - 1*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (15*q+7 - 1*(j+1)) (36*q+18 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (36*q+18 - 2*(j+2)) (9*q+4 - 1*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (9*q+4 - 1*(j+2)) (36*q+17 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (36*q+17 - 2*(j+2)) (21*q+10 - 1*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (21*q+10 - 1*(j+2)) (21*q+13 + 1*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_2_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (21*q+14 + 1*(0)) (21*q+14 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (9*q+7) := tr n0 (cst (st (2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega)).1 : R (2) (9*q+7))
  have n2 : R 2 (30*q+18) := tr n0 (hR.symm (cst (st (30*q+18) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).2.2 : R (30*q+18) (2)))
  have n3 : R 2 (12*q+5) := tr n1 (cst (G0_1_0 (3*q-2) (by omega)) (by omega) (by omega) : R (9*q+7) (12*q+5))
  have n4 : R 2 (3) := tr n1 (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (9*q+7) (3))
  have n5 : R 2 (21*q+12) := tr n2 (hR.symm (cst (st (21*q+12) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).2.1 : R (21*q+12) (30*q+18)))
  have n6 : R 2 (6*q-2) := tr n3 (hR.symm (cst (e1_0 (3*q-3) (by omega)) (by omega) (by omega) : R (6*q-2) (12*q+5)))
  have n7 : R 2 (6*q-1) := tr n3 (cst (e0_1 (3*q-2) (by omega)) (by omega) (by omega) : R (12*q+5) (6*q-1))
  have n8 : R 2 (15*q+11) := tr n4 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (3) (15*q+11))
  have n9 : R 2 (6*q+2) := tr n5 (hR.symm (cst (st (6*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l17 q (by omega)).1 : R (6*q+2) (21*q+12)))
  have n10 : R 2 (4) := tr n6 (hR.symm (cst (G1_0_0 (3*q-3) (by omega)) (by omega) (by omega) : R (4) (6*q-2)))
  have n11 : R 2 (18*q+9) := tr n7 (cst (e2_0 (3*q-2) (by omega)) (by omega) (by omega) : R (6*q-1) (18*q+9))
  have n12 : R 2 (15*q+7) := tr n8 (cst (e3_0 (0) (by omega)) (by omega) (by omega) : R (15*q+11) (15*q+7))
  have n13 : R 2 (27*q+14) := tr n9 (hR.symm (cst (st (27*q+14) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l18 q (by omega)).1 : R (27*q+14) (6*q+2)))
  have n14 : R 2 (21*q+14) := tr n10 (hR.symm (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (21*q+14) (4)))
  have n15 : R 2 (12*q+9) := tr n11 (cst (e3_0 (3*q-2) (by omega)) (by omega) (by omega) : R (18*q+9) (12*q+9))
  have n16 : R 2 (36*q+16) := tr n12 (cst (e2_1 (1) (by omega)) (by omega) (by omega) : R (15*q+7) (36*q+16))
  have n17 : R 2 (27*q+17) := tr n13 (hR.symm (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (27*q+17) (27*q+14)))
  have n18 : R 2 (21*q+9) := tr n14 (hR.symm (cst (e2_2 (1) (by omega)) (by omega) (by omega) : R (21*q+9) (21*q+14)))
  have n19 : R 2 (30*q+20) := tr n15 (cst (e2_1 (3*q-1) (by omega)) (by omega) (by omega) : R (12*q+9) (30*q+20))
  have n20 : R 2 (9*q+3) := tr n16 (cst (e0_0 (1) (by omega)) (by omega) (by omega) : R (36*q+16) (9*q+3))
  have n21 : R 2 (30*q+16) := tr n17 (cst (G0_2_0 (3*q-1) (by omega)) (by omega) (by omega) : R (27*q+17) (30*q+16))
  have n22 : R 2 (27*q+13) := tr n17 (hR.symm (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (27*q+13) (27*q+17)))
  have n23 : R 2 (36*q+15) := tr n18 (hR.symm (cst (e3_1 (1) (by omega)) (by omega) (by omega) : R (36*q+15) (21*q+9)))
  have n24 : R 2 (6*q+5) := tr n19 (cst (e0_0 (3*q-1) (by omega)) (by omega) (by omega) : R (30*q+20) (6*q+5))
  have n25 : R 2 (24*q+13) := tr n21 (hR.symm (cst (st (24*q+13) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l5 q (by omega)).1 : R (24*q+13) (30*q+16)))
  have n26 : R 2 (6*q+3) := tr n24 (cst (st (6*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).1 : R (6*q+5) (6*q+3))
  have n27 : R 2 (36*q+21) := tr n25 (hR.symm (cst (st (36*q+21) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l23 q (by omega)).2 : R (36*q+21) (24*q+13)))
  have n28 : R 2 (27*q+15) := tr n26 (cst (st (6*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).1 : R (6*q+3) (27*q+15))
  have n29 : R 2 (12*q+8) := tr n27 (hR.symm (cst (st (12*q+8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l22 q (by omega)).1 : R (12*q+8) (36*q+21)))
  have n30 : R 2 (15*q+8) := tr n28 (cst (st (27*q+15) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).2.2 : R (27*q+15) (15*q+8))
  have n31 : R 2 (36*q+22) := tr n29 (hR.symm (cst (st (36*q+22) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l27 q (by omega)).2 : R (36*q+22) (12*q+8)))
  have n32 : R 2 (36*q+18) := tr n30 (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (15*q+8) (36*q+18))
  have n33 : R 2 (15*q+10) := tr n31 (hR.symm (cst (st (15*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l25 q (by omega)).1 : R (15*q+10) (36*q+22)))
  have n34 : R 2 (9*q+4) := tr n32 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (36*q+18) (9*q+4))
  have n35 : R 2 (36*q+23) := tr n33 (hR.symm (cst (st (36*q+23) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l29 q (by omega)).2 : R (36*q+23) (15*q+10)))
  have n36 : R 2 (36*q+17) := tr n34 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (9*q+4) (36*q+17))
  have n37 : R 2 (9*q+5) := tr n35 (hR.symm (cst (st (9*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l28 q (by omega)).1 : R (9*q+5) (36*q+23)))
  have n38 : R 2 (21*q+10) := tr n36 (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (36*q+17) (21*q+10))
  have n39 : R 2 (36*q+26) := tr n37 (hR.symm (cst (st (36*q+26) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l39 q (by omega)).2 : R (36*q+26) (9*q+5)))
  have n40 : R 2 (21*q+13) := tr n38 (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (21*q+10) (21*q+13))
  have n41 : R 2 (36*q+25) := tr n39 (hR.symm (a2 : R (36*q+25) (36*q+26)))
  have n42 : R 2 (12*q+7) := tr n40 (cst (st (21*q+13) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l15 q (by omega)).1 : R (21*q+13) (12*q+7))
  have n43 : R 2 (36*q+19) := tr n41 (hR.symm (cst (st (36*q+19) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l34 q (by omega)).1 : R (36*q+19) (36*q+25)))
  have n44 : R 2 (24*q+14) := tr n42 (cst (st (12*q+7) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l8 q (by omega)).1 : R (12*q+7) (24*q+14))
  have n45 : R 2 (30*q+19) := tr n43 (hR.symm (a0 : R (30*q+19) (36*q+19)))
  have n46 : R 2 (9*q+6) := tr n44 (cst (st (24*q+14) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).1 : R (24*q+14) (9*q+6))
  have n47 : R 2 (30*q+17) := tr n45 (hR.symm (cst (st (30*q+17) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega)).1 : R (30*q+17) (30*q+19)))
  have n48 : R 2 (15*q+9) := tr n46 (cst (st (9*q+6) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).2.2 : R (9*q+6) (15*q+9))
  have n49 : R 2 (6*q+4) := tr n47 (hR.symm (cst (st (6*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).1 : R (6*q+4) (30*q+17)))
  have n50 : R 2 (21*q+11) := tr n48 (cst (st (15*q+9) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l17 q (by omega)).2.2 : R (15*q+9) (21*q+11))
  have n51 : R 2 (27*q+16) := tr n49 (hR.symm (cst (st (27*q+16) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l16 q (by omega)).1 : R (27*q+16) (6*q+4)))
  have n52 : R 2 (36*q+24) := tr n50 (cst (st (21*q+11) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l31 q (by omega)).1 : R (21*q+11) (36*q+24))
  have n53 : R 2 (18*q+10) := tr n51 (hR.symm (cst (st (18*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega)).1 : R (18*q+10) (27*q+16)))
  have n54 : R 2 (18*q+11) := tr n52 (a1 : R (36*q+24) (18*q+11))
  have n55 : R 2 (6*q+1) := tr n53 (hR.symm (cst (e2_0 (3*q-1) (by omega)) (by omega) (by omega) : R (6*q+1) (18*q+10)))
  have n56 : R 2 (24*q+12) := tr n54 (cst (e2_2 (3*q-1) (by omega)) (by omega) (by omega) : R (18*q+11) (24*q+12))
  have n57 : R 2 (12*q+6) := tr n55 (hR.symm (cst (e0_1 (3*q-1) (by omega)) (by omega) (by omega) : R (12*q+6) (6*q+1)))
  have n58 : R 2 (6*q) := tr n56 (cst (e3_2 (3*q-2) (by omega)) (by omega) (by omega) : R (24*q+12) (6*q))
  have A0_0 : ∀ j, j < 3*q → R 2 (36*q+18 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-1) ∨ j = 0 by omega) with e | e
    · exact tr n16 (cst (G0_0_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n32 rfl (by omega)
  have A0_1 : ∀ j, j < 3*q → R 2 (9*q+7 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) ∨ j = 3*q-1 by omega) with e | e
    · exact tr n1 (cst (G0_1_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n57 rfl (by omega)
  have A0_2 : ∀ j, j < 3*q → R 2 (27*q+17 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n17 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < 3*q-1 → R 2 (4 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) ∨ j = 3*q-2 by omega) with e | e
    · exact tr n10 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n58 rfl (by omega)
  have A1_1 : ∀ j, j < 3*q-1 → R 2 (9*q+4 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-2) ∨ j = 0 by omega) with e | e
    · exact tr n20 (cst (G1_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n34 rfl (by omega)
  have A1_2 : ∀ j, j < 3*q-1 → R 2 (27*q+13 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n22 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 3*q → R 2 (3 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) ∨ j = 3*q-1 by omega) with e | e
    · exact tr n4 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n55 rfl (by omega)
  have A2_1 : ∀ j, j < 3*q → R 2 (15*q+8 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-1) ∨ j = 0 by omega) with e | e
    · exact tr n12 (cst (G2_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n30 rfl (by omega)
  have A2_2 : ∀ j, j < 3*q → R 2 (21*q+10 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-2) ∨ j = 0 ∨ j = 3*q-1 by omega) with e | e | e
    · exact tr n18 (cst (G2_2_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n38 rfl (by omega)
    · exact cst n54 rfl (by omega)
  have A3_0 : ∀ j, j < 3*q-1 → R 2 (15*q+11 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n8 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_1 : ∀ j, j < 3*q-1 → R 2 (36*q+17 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-2) ∨ j = 0 by omega) with e | e
    · exact tr n23 (cst (G3_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n36 rfl (by omega)
  have A3_2 : ∀ j, j < 3*q-1 → R 2 (21*q+14 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) ∨ j = 3*q-2 by omega) with e | e
    · exact tr n14 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n56 rfl (by omega)
  exact cov0 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n0 n25 n53 n47 n42 n24 n2 n44 n28 n49 n26 n5 n46 n40 n51 n9 n48 n13 n29 n27 n33 n31 n37 n35 n50 n52 n43 n41 n45 n39

end C3.D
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
lemma cyc_rew (B : Bas m ph D) {v : ℕ} (hv : v < m) (g : Perm (Fin (m+6))) (Kx : ℕ → Prop) {s : ℕ} (hs : dom m s) (ks : ¬ Kx s)
    (hg : ∀ x, dom m x → ¬ Kx x → ∀ u : Fin (m+6), u.val = dc m v x → (g u).val = fB m ph D v u.val)
    (hi : ∀ u : Fin (m+6), ¬ GB m v u.val → g u = u)
    (C : ∀ R : ℕ → ℕ → Prop, Equivalence R → (∀ x, dom m x → ¬ Kx x → R x (ph (v%3) x)) →
      (∀ x y, dom m x → dom m y → Kx x → (∀ u : Fin (m+6), u.val = dc m v x → (g u).val = dc m v y) → R x y) →
      ∀ y, dom m y → R s y) : g.IsCycle := by
  have big := B.big
  have hp : v % 3 < 3 := Nat.mod_lt _ (by omega)
  have dl : ∀ x, dom m x → dc m v x < m + 6 := by
    intro x hx; unfold dc up dom at *; split_ifs <;> omega
  have dinj : ∀ x y, dom m x → dom m y → dc m v x = dc m v y → x = y := by
    intro x y hx hy; unfold dc up dom at *; split_ifs <;> omega
  have hn : 0 < m + 6 := by omega
  let pt : ℕ → Fin (m+6) := fun x => ⟨dc m v x % (m+6), Nat.mod_lt _ hn⟩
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
      ∀ R : ℕ → ℕ → Prop, Equivalence R → (∀ x, dom m x → (∀ w ∈ W a, x ≠ xc m (L a) (L w.1)) → R x (ph (L a%3) x)) →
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
end C3
end

section
open Equiv
namespace C3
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
namespace C3.D
open C7

private lemma iffA {G D N A : Prop} (n : ¬ N) (d : ¬ D) (h : G ↔ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
private lemma iffN {G D N A : Prop} (n : N) (h : A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
private lemma iffD {G D N A : Prop} (d : D) (n : ¬ N) (h : ¬ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto

def L (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 3*q+1
  | 2 => 3*q+5
  | 3 => 6*q-2
  | 4 => 6*q-1
  | 5 => 6*q+4
  | 6 => 12*q+2
  | 7 => 12*q+4
  | 8 => 12*q+5
  | 9 => 12*q+8
  | 10 => 18*q
  | 11 => 18*q+1
  | 12 => 18*q+10
  | 13 => 18*q+11
  | 14 => 24*q+3
  | 15 => 24*q+5
  | 16 => 24*q+7
  | 17 => 24*q+12
  | 18 => 24*q+13
  | 19 => 27*q+17
  | 20 => 27*q+18
  | 21 => 30*q+10
  | 22 => 30*q+11
  | 23 => 30*q+18
  | 24 => 30*q+19
  | 25 => 30*q+21
  | 26 => 33*q+10
  | 27 => 33*q+14
  | 28 => 33*q+15
  | 29 => 33*q+19
  | 30 => 36*q+15
  | 31 => 36*q+17
  | 32 => 36*q+19
  | 33 => 36*q+21
  | 34 => 36*q+22
  | 35 => 36*q+23
  | 36 => 36*q+24
  | 37 => 36*q+25
  | 38 => 36*q+26
  | _ => 0

def T0 : List Cor := [(0, 3, 8), (0, 8, 4), (0, 9, 33), (0, 24, 38), (0, 33, 18), (0, 34, 9), (0, 36, 32), (0, 37, 13), (1, 20, 27), (1, 28, 20), (1, 36, 9), (2, 24, 36), (2, 25, 38), (2, 35, 25), (3, 22, 30), (3, 33, 22), (5, 7, 12), (5, 12, 8), (5, 24, 32), (6, 10, 16), (6, 16, 11), (6, 33, 30), (7, 17, 33), (7, 33, 31), (8, 18, 33), (9, 13, 19), (9, 23, 37), (9, 29, 13), (9, 36, 20), (9, 37, 12), (10, 15, 14), (10, 26, 34), (10, 35, 26), (11, 15, 38), (11, 38, 14), (12, 18, 23), (12, 23, 33), (12, 32, 24), (14, 15, 26), (16, 30, 33), (17, 21, 31), (17, 31, 22), (19, 29, 35), (19, 37, 29), (24, 25, 36)]
def T1 : List Cor := [(0, 3, 4), (0, 8, 18), (0, 9, 13), (0, 24, 32), (0, 33, 8), (0, 34, 33), (0, 36, 9), (0, 37, 38), (1, 20, 9), (1, 28, 27), (1, 36, 20), (2, 24, 25), (2, 25, 36), (2, 35, 38), (3, 8, 4), (3, 33, 30), (5, 7, 8), (5, 12, 32), (5, 24, 12), (6, 10, 11), (6, 16, 30), (6, 33, 16), (7, 12, 8), (7, 17, 31), (9, 23, 12), (9, 29, 19), (9, 33, 37), (9, 36, 34), (9, 37, 13), (10, 15, 26), (10, 16, 11), (10, 26, 14), (10, 35, 34), (11, 15, 14), (12, 18, 33), (12, 23, 37), (13, 19, 29), (14, 15, 38), (17, 21, 22), (17, 33, 31), (18, 23, 33), (19, 37, 35), (20, 27, 28), (21, 31, 22), (22, 30, 33), (24, 36, 32), (24, 38, 36), (25, 38, 35), (26, 34, 35), (29, 35, 37), (33, 34, 36), (33, 36, 38), (33, 38, 37)]
def nh : List (ℕ × ℕ) := [(3, 4), (7, 8), (10, 11), (21, 22), (27, 28), (33, 34), (33, 36), (33, 37), (33, 38), (34, 35), (34, 36), (35, 37), (35, 38), (36, 38), (37, 38)]
def dh : List (ℕ × ℕ) := [(3, 22), (7, 33), (11, 38)]
def new := nh ++ nh.map Prod.swap
def del := dh ++ dh.map Prod.swap

def os : ℕ → List Op
  | 0 => [(true, 3, 8, 4), (true, 34, 9, 33), (false, 33, 8, 18), (false, 36, 9, 13)]
  | 1 => [(true, 28, 20, 27), (false, 36, 20, 9)]
  | 2 => [(true, 35, 25, 38), (false, 24, 25, 36)]
  | 3 => [(true, 33, 22, 30), (false, 8, 4, 0)]
  | 4 => [(false, 0, 3, 8)]
  | 5 => [(true, 7, 12, 8), (false, 24, 12, 32)]
  | 6 => [(true, 10, 16, 11), (false, 33, 16, 30)]
  | 7 => [(true, 17, 33, 31), (false, 12, 8, 5)]
  | 8 => [(true, 4, 0, 3), (false, 5, 7, 12), (false, 18, 0, 33)]
  | 9 => [(true, 29, 13, 19), (true, 1, 36, 20), (true, 23, 37, 12), (false, 0, 36, 34), (false, 33, 37, 0), (false, 37, 13, 0)]
  | 10 => [(true, 35, 26, 34), (false, 15, 26, 14), (false, 16, 11, 6)]
  | 11 => [(true, 15, 38, 14), (false, 6, 10, 16)]
  | 12 => [(true, 8, 5, 7), (true, 18, 23, 33), (false, 9, 23, 37), (false, 32, 5, 24)]
  | 13 => [(true, 19, 9, 29), (false, 0, 9, 37)]
  | 14 => [(true, 10, 15, 26), (false, 11, 15, 38)]
  | 15 => [(true, 26, 14, 10), (false, 38, 14, 11)]
  | 16 => [(true, 11, 6, 10), (false, 30, 6, 33)]
  | 17 => [(true, 21, 31, 22), (false, 33, 31, 7)]
  | 18 => [(true, 0, 33, 8), (false, 23, 33, 12)]
  | 19 => [(true, 37, 29, 35), (false, 9, 29, 13)]
  | 20 => [(true, 27, 1, 28), (false, 9, 1, 36)]
  | 21 => [(false, 31, 22, 17)]
  | 22 => [(true, 30, 3, 33), (false, 17, 21, 31)]
  | 23 => [(true, 33, 12, 18), (false, 37, 12, 9)]
  | 24 => [(true, 12, 32, 5), (true, 25, 36, 2), (false, 38, 36, 0), (false, 36, 32, 0)]
  | 25 => [(true, 38, 2, 35), (false, 36, 2, 24)]
  | 26 => [(true, 34, 10, 35), (false, 14, 10, 15)]
  | 27 => [(false, 1, 28, 20)]
  | 28 => [(false, 20, 27, 1)]
  | 29 => [(true, 35, 19, 37), (false, 13, 19, 9)]
  | 30 => [(true, 6, 33, 16), (false, 3, 33, 22)]
  | 31 => [(true, 22, 17, 21), (false, 7, 17, 33)]
  | 32 => [(true, 5, 24, 12), (false, 0, 24, 36)]
  | 33 => [(true, 31, 7, 17), (true, 8, 18, 0), (true, 16, 30, 6), (false, 0, 34, 9), (false, 34, 36, 9), (false, 36, 38, 9), (false, 38, 37, 9), (false, 12, 18, 23), (false, 22, 30, 3)]
  | 34 => [(false, 9, 36, 0), (false, 36, 33, 0), (false, 10, 35, 26)]
  | 35 => [(false, 19, 37, 29), (false, 25, 38, 2), (false, 26, 34, 10)]
  | 36 => [(true, 20, 9, 1), (true, 2, 24, 25), (false, 32, 24, 0), (false, 24, 38, 0), (false, 38, 33, 0), (false, 33, 34, 0), (false, 34, 9, 0)]
  | 37 => [(true, 12, 9, 23), (false, 13, 9, 0), (false, 9, 33, 0), (false, 33, 38, 0), (false, 29, 35, 19)]
  | 38 => [(true, 14, 11, 15), (false, 0, 37, 24), (false, 37, 33, 24), (false, 33, 36, 24), (false, 2, 35, 25)]
  | _ => []

set_option maxHeartbeats 4000000 in
theorem ck : Chk 39 (rots T0) (rots T1) new del := chk_of (by decide +kernel)

def W : ℕ → List (ℕ × ℕ)
  | 0 => [(24, 32), (36, 13), (37, 38)]
  | _ => []

set_option maxHeartbeats 4000000 in
theorem fc : ∀ a < 39, fin (rots T0) (rots T1) a (RW (W a) (K0 (rots T0) (rots T1) a)) (os a) := fin_of (by decide +kernel)

lemma o0 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (0) (6*q-2) = 12*q+5 := by
  have h : ph q 0 (6*q-2) = 12*q+5 := by
      have h := (l1 q (by omega) 0 (by omega) (3*q-3) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o1 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (0) (12*q+5) = 6*q-1 := by
  have h : ph q 0 (12*q+5) = 6*q-1 := by
      have h := (l0 q (by omega) 0 (by omega) (3*q-2) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o2 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (0) (12*q+8) = 36*q+21 := by
  have h : ph q 0 (12*q+8) = 36*q+21 := by
      have h := (l22 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o3 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (0) (30*q+19) = 36*q+26 := by
  have h : ph q 0 (30*q+19) = 36*q+26 := by
      have h := (l37 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o4 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (0) (36*q+21) = 24*q+13 := by
  have h : ph q 0 (36*q+21) = 24*q+13 := by
      have h := (l23 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o5 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (0) (36*q+22) = 12*q+8 := by
  have h : ph q 0 (36*q+22) = 12*q+8 := by
      have h := (l27 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o6 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (0) (36*q+24) = 36*q+19 := by
  have h : ph q 0 (36*q+24) = 36*q+19 := by
      have h := (l32 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o7 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (0) (36*q+25) = 18*q+11 := by
  have h : ph q 0 (36*q+25) = 18*q+11 := by
      have h := (l36 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o8 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (3*q+1) (27*q+18) = 33*q+14 := by
  have h : ph q 1 (24*q+17) = 30*q+13 := by
      have h := (l1 q (by omega) 1 (by omega) (3*q-4) (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o9 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (3*q+1) (33*q+15) = 27*q+18 := by
  have h : ph q 1 (30*q+14) = 24*q+17 := by
      have h := (l0 q (by omega) 1 (by omega) (3*q-3) (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o10 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (3*q+1) (36*q+24) = 12*q+8 := by
  have h : ph q 1 (36*q+24) = 9*q+7 := by
      have h := (l33 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o11 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (3*q+5) (30*q+19) = 36*q+24 := by
  have h : ph q 2 (27*q+14) = 36*q+24 := by
      have h := (l33 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o12 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (3*q+5) (30*q+21) = 36*q+26 := by
  have h : ph q 2 (27*q+16) = 36*q+26 := by
      have h := (l39 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o13 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (3*q+5) (36*q+23) = 30*q+21 := by
  have h : ph q 2 (36*q+23) = 27*q+16 := by
      have h := (l28 q (by omega)).2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o14 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (6*q-2) (30*q+11) = 36*q+15 := by
  have h : ph q 1 (24*q+13) = 30*q+17 := by
      have h := (l11 q (by omega)).2.1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o15 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (6*q-2) (36*q+21) = 30*q+11 := by
  have h : ph q 1 (36*q+21) = 24*q+13 := by
      have h := (l24 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o16 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (6*q+4) (12*q+4) = 18*q+10 := by
  have h : ph q 1 (6*q) = 12*q+6 := by
      have h := (l1 q (by omega) 1 (by omega) (3*q-2) (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o17 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (6*q+4) (18*q+10) = 12*q+5 := by
  have h : ph q 1 (12*q+6) = 6*q+1 := by
      have h := (l0 q (by omega) 1 (by omega) (3*q-1) (by omega)).2.1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o18 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (6*q+4) (30*q+19) = 36*q+19 := by
  have h : ph q 1 (24*q+15) = 30*q+15 := by
      have h := (l1 q (by omega) 1 (by omega) (3*q-2) (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o19 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (12*q+2) (18*q) = 24*q+7 := by
  have h : ph q 2 (6*q-2) = 12*q+5 := by
      have h := (l1 q (by omega) 2 (by omega) (3*q-3) (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o20 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (12*q+2) (24*q+7) = 18*q+1 := by
  have h : ph q 2 (12*q+5) = 6*q-1 := by
      have h := (l0 q (by omega) 2 (by omega) (3*q-2) (by omega)).2.1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o21 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (12*q+2) (36*q+21) = 36*q+15 := by
  have h : ph q 2 (36*q+21) = 24*q+13 := by
      have h := (l22 q (by omega)).2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o22 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (12*q+4) (24*q+12) = 36*q+21 := by
  have h : ph q 1 (12*q+8) = 36*q+21 := by
      have h := (l23 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o23 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (12*q+4) (36*q+21) = 36*q+17 := by
  have h : ph q 1 (36*q+21) = 24*q+13 := by
      have h := (l24 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o24 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (12*q+5) (24*q+13) = 36*q+21 := by
  have h : ph q 2 (12*q+8) = 36*q+21 := by
      have h := (l24 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o25 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (12*q+8) (18*q+11) = 27*q+17 := by
  have h : ph q 2 (6*q+3) = 15*q+9 := by
      have h := (l21 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o26 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (12*q+8) (30*q+18) = 36*q+25 := by
  have h : ph q 2 (18*q+10) = 36*q+25 := by
      have h := (l36 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o27 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (12*q+8) (33*q+19) = 18*q+11 := by
  have h : ph q 2 (21*q+11) = 6*q+3 := by
      have h := (l19 q (by omega)).2.2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o28 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (12*q+8) (36*q+24) = 27*q+18 := by
  have h : ph q 2 (36*q+24) = 15*q+10 := by
      have h := (l31 q (by omega)).2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o29 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (12*q+8) (36*q+25) = 18*q+10 := by
  have h : ph q 2 (36*q+25) = 6*q+2 := by
      have h := (l35 q (by omega)).2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o30 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (18*q) (24*q+5) = 24*q+3 := by
  have h : ph q 0 (6*q+5) = 6*q+3 := by
      have h := (l9 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o31 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (18*q) (33*q+10) = 36*q+22 := by
  have h : ph q 0 (15*q+10) = 36*q+22 := by
      have h := (l25 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o32 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (18*q) (36*q+23) = 33*q+10 := by
  have h : ph q 0 (36*q+23) = 15*q+10 := by
      have h := (l29 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o33 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (18*q+1) (24*q+5) = 36*q+26 := by
  have h : ph q 1 (6*q+4) = 36*q+26 := by
      have h := (l38 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o34 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (18*q+1) (36*q+26) = 24*q+3 := by
  have h : ph q 1 (36*q+26) = 6*q+2 := by
      have h := (l37 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o35 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (18*q+10) (24*q+13) = 30*q+18 := by
  have h : ph q 1 (6*q+3) = 12*q+8 := by
      have h := (l5 q (by omega)).2.1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o36 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (18*q+10) (30*q+18) = 36*q+21 := by
  have h : ph q 1 (12*q+8) = 36*q+21 := by
      have h := (l23 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o37 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (18*q+10) (36*q+19) = 30*q+19 := by
  have h : ph q 1 (18*q+9) = 12*q+9 := by
      have h := (l3 q (by omega) 1 (by omega) (3*q-2) (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o38 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (24*q+3) (24*q+5) = 33*q+10 := by
  have h : ph q 0 (2) = 9*q+7 := by
      have h := (l4 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o39 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (24*q+7) (36*q+15) = 36*q+21 := by
  have h : ph q 1 (12*q+8) = 36*q+21 := by
      have h := (l23 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o40 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (24*q+12) (30*q+10) = 36*q+17 := by
  have h : ph q 0 (6*q-2) = 12*q+5 := by
      have h := (l1 q (by omega) 0 (by omega) (3*q-3) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o41 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (24*q+12) (36*q+17) = 30*q+11 := by
  have h : ph q 0 (12*q+5) = 6*q-1 := by
      have h := (l0 q (by omega) 0 (by omega) (3*q-2) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o42 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (27*q+17) (33*q+19) = 36*q+23 := by
  have h : ph q 2 (6*q+2) = 36*q+23 := by
      have h := (l30 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o43 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (27*q+17) (36*q+25) = 33*q+19 := by
  have h : ph q 2 (36*q+25) = 6*q+2 := by
      have h := (l35 q (by omega)).2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o44 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : fB (36*q+21) (ph q) (D q) (30*q+19) (30*q+21) = 36*q+24 := by
  have h : ph q 1 (2) = 36*q+24 := by
      have h := (l32 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem hold (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+21) (ph q) (D q)) : ∀ t ∈ T0, fB (36*q+21) (ph q) (D q) (L q t.1) (L q t.2.1) = L q t.2.2 :=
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
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem hnew (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ new, ¬ GB (36*q+21) (L q p.1) (L q p.2) := nGB2 <|
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+21) (6*q-2) (6*q-1) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+21) (12*q+4) (12*q+5) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+21) (18*q) (18*q+1) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+21) (30*q+10) (30*q+11) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+21) (33*q+14) (33*q+15) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+21) (36*q+21) (36*q+22) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+21) (36*q+21) (36*q+24) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+21) (36*q+21) (36*q+25) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+21) (36*q+21) (36*q+26) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+21) (36*q+22) (36*q+23) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+21) (36*q+22) (36*q+24) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+21) (36*q+23) (36*q+25) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+21) (36*q+23) (36*q+26) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+21) (36*q+24) (36*q+26) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+21) (36*q+25) (36*q+26) by unfold GB; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem hL (q : ℕ) (hq : 5 ≤ q) : ∀ i, i + 1 < 39 → L q i < L q (i+1) := by
  intro i hi
  have : i < 38 := by omega
  interval_cases i
  · show 0 < 3*q+1; omega
  · show 3*q+1 < 3*q+5; omega
  · show 3*q+5 < 6*q-2; omega
  · show 6*q-2 < 6*q-1; omega
  · show 6*q-1 < 6*q+4; omega
  · show 6*q+4 < 12*q+2; omega
  · show 12*q+2 < 12*q+4; omega
  · show 12*q+4 < 12*q+5; omega
  · show 12*q+5 < 12*q+8; omega
  · show 12*q+8 < 18*q; omega
  · show 18*q < 18*q+1; omega
  · show 18*q+1 < 18*q+10; omega
  · show 18*q+10 < 18*q+11; omega
  · show 18*q+11 < 24*q+3; omega
  · show 24*q+3 < 24*q+5; omega
  · show 24*q+5 < 24*q+7; omega
  · show 24*q+7 < 24*q+12; omega
  · show 24*q+12 < 24*q+13; omega
  · show 24*q+13 < 27*q+17; omega
  · show 27*q+17 < 27*q+18; omega
  · show 27*q+18 < 30*q+10; omega
  · show 30*q+10 < 30*q+11; omega
  · show 30*q+11 < 30*q+18; omega
  · show 30*q+18 < 30*q+19; omega
  · show 30*q+19 < 30*q+21; omega
  · show 30*q+21 < 33*q+10; omega
  · show 33*q+10 < 33*q+14; omega
  · show 33*q+14 < 33*q+15; omega
  · show 33*q+15 < 33*q+19; omega
  · show 33*q+19 < 36*q+15; omega
  · show 36*q+15 < 36*q+17; omega
  · show 36*q+17 < 36*q+19; omega
  · show 36*q+19 < 36*q+21; omega
  · show 36*q+21 < 36*q+22; omega
  · show 36*q+22 < 36*q+23; omega
  · show 36*q+23 < 36*q+24; omega
  · show 36*q+24 < 36*q+25; omega
  · show 36*q+25 < 36*q+26; omega

def pos (q x : ℕ) : ℕ :=
  if 12*q+5 ≤ x ∧ x ≤ 18*q then 0 + (x - (12*q+5))
  else if 6*q-1 ≤ x ∧ x ≤ 12*q+4 then 6*q-4 + (x - (6*q-1))
  else if x = 36*q+21 then 12*q+2
  else if x = 36*q+23 then 12*q+3
  else if x = 36*q+24 then 12*q+4
  else if x = 36*q+25 then 12*q+5
  else if x = 36*q+22 then 12*q+6
  else if x = 36*q+26 then 12*q+7
  else if 18*q+1 ≤ x ∧ x ≤ 30*q+10 then 12*q+8 + (x - (18*q+1))
  else if 30*q+11 ≤ x ∧ x ≤ 33*q+14 then 24*q+18 + (33*q+14 - x)
  else if 0 ≤ x ∧ x ≤ 6*q-2 then 27*q+22 + (6*q-2 - x)
  else if 33*q+15 ≤ x ∧ x ≤ 36*q+20 then 33*q+21 + (36*q+20 - x)
  else x

/-- The vertex at the place `k` along the paths. -/
def P (q k : ℕ) : ℕ :=
  if k < 6*q-4 then 12*q+5 + (k - (0))
  else if k < 12*q+2 then 6*q-1 + (k - (6*q-4))
  else if k < 12*q+3 then 36*q+21
  else if k < 12*q+4 then 36*q+23
  else if k < 12*q+5 then 36*q+24
  else if k < 12*q+6 then 36*q+25
  else if k < 12*q+7 then 36*q+22
  else if k < 12*q+8 then 36*q+26
  else if k < 24*q+18 then 18*q+1 + (k - (12*q+8))
  else if k < 27*q+22 then 33*q+14 - (k - (24*q+18))
  else if k < 33*q+21 then 6*q-2 - (k - (27*q+22))
  else if k < 36*q+27 then 36*q+20 - (k - (33*q+21))
  else k

lemma pe0 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 12*q+5 ≤ x ∧ x ≤ 18*q) : pos q x = 0 + (x - (12*q+5)) := by
  unfold pos
  rw [if_pos (by omega)]

lemma Pe0 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 0 ≤ k ∧ k < 6*q-4) : P q k = 12*q+5 + (k - (0)) := by
  unfold P
  rw [if_pos (by omega)]

lemma pe1 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 6*q-1 ≤ x ∧ x ≤ 12*q+4) : pos q x = 6*q-4 + (x - (6*q-1)) := by
  unfold pos
  iterate 1 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe1 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 6*q-4 ≤ k ∧ k < 12*q+2) : P q k = 6*q-1 + (k - (6*q-4)) := by
  unfold P
  iterate 1 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe2 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+21) : pos q x = 12*q+2 := by
  unfold pos
  iterate 2 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe2 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 12*q+2 ≤ k ∧ k < 12*q+3) : P q k = 36*q+21 := by
  unfold P
  iterate 2 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe3 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+23) : pos q x = 12*q+3 := by
  unfold pos
  iterate 3 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe3 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 12*q+3 ≤ k ∧ k < 12*q+4) : P q k = 36*q+23 := by
  unfold P
  iterate 3 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe4 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+24) : pos q x = 12*q+4 := by
  unfold pos
  iterate 4 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe4 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 12*q+4 ≤ k ∧ k < 12*q+5) : P q k = 36*q+24 := by
  unfold P
  iterate 4 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe5 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+25) : pos q x = 12*q+5 := by
  unfold pos
  iterate 5 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe5 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 12*q+5 ≤ k ∧ k < 12*q+6) : P q k = 36*q+25 := by
  unfold P
  iterate 5 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe6 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+22) : pos q x = 12*q+6 := by
  unfold pos
  iterate 6 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe6 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 12*q+6 ≤ k ∧ k < 12*q+7) : P q k = 36*q+22 := by
  unfold P
  iterate 6 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe7 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+26) : pos q x = 12*q+7 := by
  unfold pos
  iterate 7 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe7 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 12*q+7 ≤ k ∧ k < 12*q+8) : P q k = 36*q+26 := by
  unfold P
  iterate 7 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe8 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 18*q+1 ≤ x ∧ x ≤ 30*q+10) : pos q x = 12*q+8 + (x - (18*q+1)) := by
  unfold pos
  iterate 8 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe8 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 12*q+8 ≤ k ∧ k < 24*q+18) : P q k = 18*q+1 + (k - (12*q+8)) := by
  unfold P
  iterate 8 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe9 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 30*q+11 ≤ x ∧ x ≤ 33*q+14) : pos q x = 24*q+18 + (33*q+14 - x) := by
  unfold pos
  iterate 9 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe9 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 24*q+18 ≤ k ∧ k < 27*q+22) : P q k = 33*q+14 - (k - (24*q+18)) := by
  unfold P
  iterate 9 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe10 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 0 ≤ x ∧ x ≤ 6*q-2) : pos q x = 27*q+22 + (6*q-2 - x) := by
  unfold pos
  iterate 10 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe10 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 27*q+22 ≤ k ∧ k < 33*q+21) : P q k = 6*q-2 - (k - (27*q+22)) := by
  unfold P
  iterate 10 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe11 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 33*q+15 ≤ x ∧ x ≤ 36*q+20) : pos q x = 33*q+21 + (36*q+20 - x) := by
  unfold pos
  iterate 11 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe11 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 33*q+21 ≤ k ∧ k < 36*q+27) : P q k = 36*q+20 - (k - (33*q+21)) := by
  unfold P
  iterate 11 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma posP (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (hx : x < 36*q+27) : pos q x < 36*q+27 ∧ P q (pos q x) = x := by
  rcases (show (12*q+5 ≤ x ∧ x ≤ 18*q) ∨ (6*q-1 ≤ x ∧ x ≤ 12*q+4) ∨ (x = 36*q+21) ∨ (x = 36*q+23) ∨ (x = 36*q+24) ∨ (x = 36*q+25) ∨ (x = 36*q+22) ∨ (x = 36*q+26) ∨ (18*q+1 ≤ x ∧ x ≤ 30*q+10) ∨ (30*q+11 ≤ x ∧ x ≤ 33*q+14) ∨ (0 ≤ x ∧ x ≤ 6*q-2) ∨ (33*q+15 ≤ x ∧ x ≤ 36*q+20) by omega) with h | h | h | h | h | h | h | h | h | h | h | h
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

def J (q : ℕ) : List (ℕ × ℕ) := [(12*q+4, 36*q+21), (36*q+21, 36*q+23), (36*q+23, 36*q+24), (36*q+24, 36*q+25), (36*q+25, 36*q+22), (36*q+22, 36*q+26), (36*q+26, 18*q+1), (30*q+11, 6*q-2), (0, 36*q+20)]

lemma hN (q : ℕ) (hq : 5 ≤ q) : ∀ k, k+1 < 36*q+27 → k ≠ 6*q-5 → k ≠ 24*q+17 →
    P q (k+1) = P q k + 1 ∧ P q k + 1 < 36*q+21 ∨ P q k = P q (k+1) + 1 ∧ P q k < 36*q+21 ∨ (P q k, P q (k+1)) ∈ J q := by
  intro k h1 h2 h3
  rcases (show (0 ≤ k ∧ k+1 < 6*q-4) ∨ (6*q-4 ≤ k ∧ k+1 < 12*q+2) ∨ (12*q+8 ≤ k ∧ k+1 < 24*q+18) ∨ (24*q+18 ≤ k ∧ k+1 < 27*q+22) ∨ (27*q+22 ≤ k ∧ k+1 < 33*q+21) ∨ (33*q+21 ≤ k ∧ k+1 < 36*q+27) ∨ k+1 = 12*q+2 ∨ k+1 = 12*q+3 ∨ k+1 = 12*q+4 ∨ k+1 = 12*q+5 ∨ k+1 = 12*q+6 ∨ k+1 = 12*q+7 ∨ k+1 = 12*q+8 ∨ k+1 = 27*q+22 ∨ k+1 = 33*q+21 by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [Pe0 q hq k (by omega), Pe0 q hq (k+1) (by omega)]; left; omega
  · rw [Pe1 q hq k (by omega), Pe1 q hq (k+1) (by omega)]; left; omega
  · rw [Pe8 q hq k (by omega), Pe8 q hq (k+1) (by omega)]; left; omega
  · rw [Pe9 q hq k (by omega), Pe9 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe10 q hq k (by omega), Pe10 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe11 q hq k (by omega), Pe11 q hq (k+1) (by omega)]; right; left; omega
  · rw [(Pe1 q hq k (by omega)).trans (show _ = 12*q+4 by omega), (Pe2 q hq (k+1) (by omega)).trans (show _ = 36*q+21 by omega)]; right; right; exact .head _
  · rw [(Pe2 q hq k (by omega)).trans (show _ = 36*q+21 by omega), (Pe3 q hq (k+1) (by omega)).trans (show _ = 36*q+23 by omega)]; right; right; exact .tail _ (.head _)
  · rw [(Pe3 q hq k (by omega)).trans (show _ = 36*q+23 by omega), (Pe4 q hq (k+1) (by omega)).trans (show _ = 36*q+24 by omega)]; right; right; exact .tail _ (.tail _ (.head _))
  · rw [(Pe4 q hq k (by omega)).trans (show _ = 36*q+24 by omega), (Pe5 q hq (k+1) (by omega)).trans (show _ = 36*q+25 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.head _)))
  · rw [(Pe5 q hq k (by omega)).trans (show _ = 36*q+25 by omega), (Pe6 q hq (k+1) (by omega)).trans (show _ = 36*q+22 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · rw [(Pe6 q hq k (by omega)).trans (show _ = 36*q+22 by omega), (Pe7 q hq (k+1) (by omega)).trans (show _ = 36*q+26 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · rw [(Pe7 q hq k (by omega)).trans (show _ = 36*q+26 by omega), (Pe8 q hq (k+1) (by omega)).trans (show _ = 18*q+1 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  · rw [(Pe9 q hq k (by omega)).trans (show _ = 30*q+11 by omega), (Pe10 q hq (k+1) (by omega)).trans (show _ = 6*q-2 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · rw [(Pe10 q hq k (by omega)).trans (show _ = 0 by omega), (Pe11 q hq (k+1) (by omega)).trans (show _ = 36*q+20 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

lemma hJ (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ J q, GB (36*q+21) p.1 p.2 → Pr (L q) dh p.1 p.2 :=
  List.forall_mem_cons.2 ⟨fun _ => ⟨(7, 33), by decide, Or.inl ⟨show 12*q+4 = 12*q+4 by omega, show 36*q+21 = 36*q+21 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+21) (36*q+21) (36*q+23) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+21) (36*q+23) (36*q+24) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+21) (36*q+24) (36*q+25) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+21) (36*q+25) (36*q+22) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+21) (36*q+22) (36*q+26) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun _ => ⟨(11, 38), by decide, Or.inr ⟨show 36*q+26 = 36*q+26 by omega, show 18*q+1 = 18*q+1 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(3, 22), by decide, Or.inr ⟨show 30*q+11 = 30*q+11 by omega, show 6*q-2 = 6*q-2 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+21) (0) (36*q+20) from g) (by unfold GB; omega),
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩

lemma h1 (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ nh, Br (6*q-5) (24*q+17) (pos q (L q p.1)) (pos q (L q p.2)) :=
  List.forall_mem_cons.2 ⟨show Br (6*q-5) (24*q+17) (pos q (6*q-2)) (pos q (6*q-1)) by rw [pe10 q hq (6*q-2) (by omega), pe1 q hq (6*q-1) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-5) (24*q+17) (pos q (12*q+4)) (pos q (12*q+5)) by rw [pe1 q hq (12*q+4) (by omega), pe0 q hq (12*q+5) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-5) (24*q+17) (pos q (18*q)) (pos q (18*q+1)) by rw [pe0 q hq (18*q) (by omega), pe8 q hq (18*q+1) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-5) (24*q+17) (pos q (30*q+10)) (pos q (30*q+11)) by rw [pe8 q hq (30*q+10) (by omega), pe9 q hq (30*q+11) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-5) (24*q+17) (pos q (33*q+14)) (pos q (33*q+15)) by rw [pe9 q hq (33*q+14) (by omega), pe11 q hq (33*q+15) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-5) (24*q+17) (pos q (36*q+21)) (pos q (36*q+22)) by rw [pe2 q hq (36*q+21) (by omega), pe6 q hq (36*q+22) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-5) (24*q+17) (pos q (36*q+21)) (pos q (36*q+24)) by rw [pe2 q hq (36*q+21) (by omega), pe4 q hq (36*q+24) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-5) (24*q+17) (pos q (36*q+21)) (pos q (36*q+25)) by rw [pe2 q hq (36*q+21) (by omega), pe5 q hq (36*q+25) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-5) (24*q+17) (pos q (36*q+21)) (pos q (36*q+26)) by rw [pe2 q hq (36*q+21) (by omega), pe7 q hq (36*q+26) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-5) (24*q+17) (pos q (36*q+22)) (pos q (36*q+23)) by rw [pe6 q hq (36*q+22) (by omega), pe3 q hq (36*q+23) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-5) (24*q+17) (pos q (36*q+22)) (pos q (36*q+24)) by rw [pe6 q hq (36*q+22) (by omega), pe4 q hq (36*q+24) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-5) (24*q+17) (pos q (36*q+23)) (pos q (36*q+25)) by rw [pe3 q hq (36*q+23) (by omega), pe5 q hq (36*q+25) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-5) (24*q+17) (pos q (36*q+23)) (pos q (36*q+26)) by rw [pe3 q hq (36*q+23) (by omega), pe7 q hq (36*q+26) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-5) (24*q+17) (pos q (36*q+24)) (pos q (36*q+26)) by rw [pe4 q hq (36*q+24) (by omega), pe7 q hq (36*q+26) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (6*q-5) (24*q+17) (pos q (36*q+25)) (pos q (36*q+26)) by rw [pe5 q hq (36*q+25) (by omega), pe7 q hq (36*q+26) (by omega)]; unfold Br; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

lemma h0 (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ dh, ¬ Br (6*q-5) (24*q+17) (pos q (L q p.1)) (pos q (L q p.2)) :=
  List.forall_mem_cons.2 ⟨show ¬ Br (6*q-5) (24*q+17) (pos q (6*q-2)) (pos q (30*q+11)) by rw [pe10 q hq (6*q-2) (by omega), pe9 q hq (30*q+11) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (6*q-5) (24*q+17) (pos q (12*q+4)) (pos q (36*q+21)) by rw [pe1 q hq (12*q+4) (by omega), pe2 q hq (36*q+21) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (6*q-5) (24*q+17) (pos q (18*q+1)) (pos q (36*q+26)) by rw [pe8 q hq (18*q+1) (by omega), pe7 q hq (36*q+26) (by omega)]; unfold Br; omega,
  List.forall_mem_nil _⟩⟩⟩

lemma hR (q : ℕ) (hq : 5 ≤ q) : ∀ v, v+1 < 36*q+21 → ¬ Br (6*q-5) (24*q+17) (pos q v) (pos q (v+1)) ∨ Pr (L q) nh v (v+1) := by
  intro v hv
  rcases (show (0 ≤ v ∧ v < 6*q-2) ∨ v = 6*q-2 ∨ (6*q-1 ≤ v ∧ v < 12*q+4) ∨ v = 12*q+4 ∨ (12*q+5 ≤ v ∧ v < 18*q) ∨ v = 18*q ∨ (18*q+1 ≤ v ∧ v < 30*q+10) ∨ v = 30*q+10 ∨ (30*q+11 ≤ v ∧ v < 33*q+14) ∨ v = 33*q+14 ∨ (33*q+15 ≤ v ∧ v < 36*q+20) by omega) with h | h | h | h | h | h | h | h | h | h | h
  · left; rw [pe10 q hq v (by omega), pe10 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(3, 4), by decide, Or.inl ⟨show 6*q-2 = 6*q-2 by omega, show 6*q-2+1 = 6*q-1 by omega⟩⟩
  · left; rw [pe1 q hq v (by omega), pe1 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(7, 8), by decide, Or.inl ⟨show 12*q+4 = 12*q+4 by omega, show 12*q+4+1 = 12*q+5 by omega⟩⟩
  · left; rw [pe0 q hq v (by omega), pe0 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(10, 11), by decide, Or.inl ⟨show 18*q = 18*q by omega, show 18*q+1 = 18*q+1 by omega⟩⟩
  · left; rw [pe8 q hq v (by omega), pe8 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(21, 22), by decide, Or.inl ⟨show 30*q+10 = 30*q+10 by omega, show 30*q+10+1 = 30*q+11 by omega⟩⟩
  · left; rw [pe9 q hq v (by omega), pe9 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(27, 28), by decide, Or.inl ⟨show 33*q+14 = 33*q+14 by omega, show 33*q+14+1 = 33*q+15 by omega⟩⟩
  · left; rw [pe11 q hq v (by omega), pe11 q hq (v+1) (by omega)]; unfold Br; omega

lemma hX (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ Xs (36*q+21), ¬ Br (6*q-5) (24*q+17) (pos q p.1) (pos q p.2) ∨ Pr (L q) nh p.1 p.2 :=
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (6*q-5) (24*q+17) (pos q (0)) (pos q (36*q+20)) by rw [pe10 q hq (0) (by omega), pe11 q hq (36*q+20) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(33, 34), by decide, Or.inl ⟨show 36*q+21 = 36*q+21 by omega, show 36*q+22 = 36*q+22 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (6*q-5) (24*q+17) (pos q (36*q+21)) (pos q (36*q+23)) by rw [pe2 q hq (36*q+21) (by omega), pe3 q hq (36*q+23) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(33, 36), by decide, Or.inl ⟨show 36*q+21 = 36*q+21 by omega, show 36*q+24 = 36*q+24 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(33, 37), by decide, Or.inl ⟨show 36*q+21 = 36*q+21 by omega, show 36*q+25 = 36*q+25 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(33, 38), by decide, Or.inl ⟨show 36*q+21 = 36*q+21 by omega, show 36*q+26 = 36*q+26 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(34, 35), by decide, Or.inl ⟨show 36*q+22 = 36*q+22 by omega, show 36*q+23 = 36*q+23 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(34, 36), by decide, Or.inl ⟨show 36*q+22 = 36*q+22 by omega, show 36*q+24 = 36*q+24 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (6*q-5) (24*q+17) (pos q (36*q+22)) (pos q (36*q+25)) by rw [pe6 q hq (36*q+22) (by omega), pe5 q hq (36*q+25) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (6*q-5) (24*q+17) (pos q (36*q+22)) (pos q (36*q+26)) by rw [pe6 q hq (36*q+22) (by omega), pe7 q hq (36*q+26) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (6*q-5) (24*q+17) (pos q (36*q+23)) (pos q (36*q+24)) by rw [pe3 q hq (36*q+23) (by omega), pe4 q hq (36*q+24) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(35, 37), by decide, Or.inl ⟨show 36*q+23 = 36*q+23 by omega, show 36*q+25 = 36*q+25 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(35, 38), by decide, Or.inl ⟨show 36*q+23 = 36*q+23 by omega, show 36*q+26 = 36*q+26 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (6*q-5) (24*q+17) (pos q (36*q+24)) (pos q (36*q+25)) by rw [pe4 q hq (36*q+24) (by omega), pe5 q hq (36*q+25) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(36, 38), by decide, Or.inl ⟨show 36*q+24 = 36*q+24 by omega, show 36*q+26 = 36*q+26 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(37, 38), by decide, Or.inl ⟨show 36*q+25 = 36*q+25 by omega, show 36*q+26 = 36*q+26 by omega⟩⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

lemma pos_inj (q : ℕ) (hq : 5 ≤ q) : ∀ v < 36*q+27, ∀ u < 36*q+27, pos q v = pos q u → v = u := by
  intro v hv u hu e
  rw [← (posP q hq v hv).2, e, (posP q hq u hu).2]

lemma x0_13 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+21) (L q 0) (L q 13) = 18*q+11 := by
  show xc (36*q+21) (0) (18*q+11) = _
  unfold xc df; split_ifs <;> omega

lemma x0_24 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+21) (L q 0) (L q 24) = 30*q+19 := by
  show xc (36*q+21) (0) (30*q+19) = _
  unfold xc df; split_ifs <;> omega

lemma x0_32 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+21) (L q 0) (L q 32) = 36*q+19 := by
  show xc (36*q+21) (0) (36*q+19) = _
  unfold xc df; split_ifs <;> omega

lemma x0_36 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+21) (L q 0) (L q 36) = 36*q+24 := by
  show xc (36*q+21) (0) (36*q+24) = _
  unfold xc df; split_ifs <;> omega

lemma x0_37 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+21) (L q 0) (L q 37) = 36*q+25 := by
  show xc (36*q+21) (0) (36*q+25) = _
  unfold xc df; split_ifs <;> omega

lemma x0_38 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+21) (L q 0) (L q 38) = 36*q+26 := by
  show xc (36*q+21) (0) (36*q+26) = _
  unfold xc df; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem result (q : ℕ) (hq : 5 ≤ q) : ∃ τ : Fin (36*q+21+6) → Perm (Fin (36*q+21+6)),
    TriRot (fun i j => Br (6*q-5) (24*q+17) i.val j.val) τ := by
  have B := bas q hq
  refine asm B 39 (L q) (by omega) (hL q hq) (show 36*q+26 < 36*q+21 + 6 by omega) T0 T1 new del ck (hold q hq B) (hnew q hq)
    W ?_ os fc (pos q) (fun v hv => (posP q hq v hv).1) (pos_inj q hq) _ _
    (adj_of (L q) (pos q) (P q) nh dh (J q) (Xs (36*q+21)) (by omega) (fun v hv => (posP q hq v hv).1) (fun v hv => (posP q hq v hv).2) (hN q hq) (hJ q hq) (h1 q hq) (h0 q hq)
      (hR q hq) (hX q hq) (.head _) (Xs2 _))
  intro a ha
  by_cases c0 : a = 0
  · subst c0; right
    refine ⟨show 0 < 36*q+21 by omega, by decide +kernel, 2, by unfold dom; omega, (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (36*q+21) (L q 0) (L q 24) by rw [x0_24 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (36*q+21) (L q 0) (L q 36) by rw [x0_36 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (36*q+21) (L q 0) (L q 37) by rw [x0_37 q hq]; omega), List.forall_mem_nil _⟩)⟩)⟩), ?_⟩
    intro R hR st al
    refine connH0 q hq R hR ?_ ?_ ?_ ?_
    · intro x hx n0 n1 n2
      have h := st x hx (List.forall_mem_cons.2 ⟨(show x ≠ xc (36*q+21) (L q 0) (L q 24) by rw [x0_24 q hq]; exact n0), (List.forall_mem_cons.2 ⟨(show x ≠ xc (36*q+21) (L q 0) (L q 36) by rw [x0_36 q hq]; exact n1), (List.forall_mem_cons.2 ⟨(show x ≠ xc (36*q+21) (L q 0) (L q 37) by rw [x0_37 q hq]; exact n2), List.forall_mem_nil _⟩)⟩)⟩)
      rw [show L q 0 % 3 = 0 from (show (0) % 3 = 0 by omega)] at h
      exact h
    · have h : R (xc (36*q+21) (L q 0) (L q 24)) (xc (36*q+21) (L q 0) (L q 32)) := al (24, 32) (by decide)
      rw [x0_24 q hq, x0_32 q hq] at h; exact h
    · have h : R (xc (36*q+21) (L q 0) (L q 36)) (xc (36*q+21) (L q 0) (L q 13)) := al (36, 13) (by decide)
      rw [x0_36 q hq, x0_13 q hq] at h; exact h
    · have h : R (xc (36*q+21) (L q 0) (L q 37)) (xc (36*q+21) (L q 0) (L q 38)) := al (37, 38) (by decide)
      rw [x0_37 q hq, x0_38 q hq] at h; exact h
  · skip
    left; exact (show ∀ a < 39, a ≠ 0 → W a = [] by decide) a ha c0

end C3.D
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
theorem tri_63 : ∃ τ : Fin 63 → Perm (Fin 63), TriRot (fun i j => Br 7 48 i.val j.val) τ := by
  refine rowsN 63 7 48 [11877423057381767085133852780083837779022103526283131918724106762384520805314516622015481198116101853433359934337355550763550162872756419968445513859072,10048768776663700262888094545558585519899387234898380558418389878252853321094574866905934769323950150730150593404008831274376139909526924263961038684160,4114224593139820508630746714868947120430543858783172746821620840251777391295574561760505920551005138373693799295079711975380326958241411814483092832282,1439444940100959382275881027988103077796323263608214600591881643908969374184477903707401802536723972127118992446254953412658326121420802241594501630494,7173510064374385122003276758696435350678737635985468028642853506646808803396811213678111278322623223071270494120796055308791178788814143213084715135031,12312048512349771049308071371758602259495668551834139040984262153692145765022536702623675565650435841553573768766658293249089425518666244004887372371243,2885951092595792822012993136177666810147019583088248716915776866955175902191914499100859955141287654254231379047068040448758221916410886749275187649060,5972339450266036594194040515258556656321468698227548796855080810801125118335208776247182766477485042709445744178291750412840640085240099555888699934725,11286784974873741798406402962703636169951703461586268098887070483049844667172552218174217673107501173188593153968992434138110181041769049703799212684556,3311014423447438062546015008887245329289949771278788393461854100061244394998800302100469734075757967310438203382794268500896712671363076819529858943801,2459151519885910160849531701909396363282905144629265762946525540872510039170639541605510450182130137418331899767595859688488354846216394508264625024258,4321177574035096317847957582762930279213422091403892639118499282824781349938787868313957980589777526658659306434030261137164690269672746656016695180330,9646765168010217805094117470269992819877011821901679201582021624316218012384716020801248155168077064400349641774531981498495910177518616931799875008797,7616173755062133246119721651394392414571993549267128736462239708511432833115655032807249256174372335674108061235646868757856494427957134874709575336729,6151281125802772434724905870303656679809533895648594340023859827165481517568194650408460229105975524108027470095749881702974474276387451955709742487101,3892820503272475148222050717507664924719517120683918586256607479063150535132735215668102473104700903895093536459484941174296383922510675174722965742358,5348998149533846147429064824469275972298482291294761773202160590225696065323192730873373555356367796232713611248266907346953232614232998279710046553095,4521026136063753403042551129444297252196960622061426097460129045058629636082219116518421709550939004943154306929999075530423515048605576735587309003067,8195489046421116996672738632930450412508376157340068781798901074675679579667080491888156802723109137526389888643957632341369846688234795617639469417994,235083606691927952053216155413140395114859098436263991229148963143484261579610333458200794154892364169133186992329597405214443531927874027740246252581,8388978300408981442782572341610049999713422826275455550324005751657920185510229822085278097790396324943413010844711640408234675954738335674051092949513,10250180860003098512925030817437370078662898631160229708856854050719469480901236165834901944488241598573938972592977282130317075517426062793745112245550,9248093026800004329878248567120017777604431493647828677923229187639033067321666840941383838818216219539383809671104434086387828724605896112628463378957,2046034609675427317976007881510322410065410475448178313987379720908208582658640487172109947898741430802754824567310186388914437147358070995457070075954,12078619959095049899572329135532568110547737245811329076098115026367791834821319453625507277550835185988305692616457358984210549525671266923997982763796,6981538283792980838112824202315622612161772536708386330768438300758210548195550436329548271517820803027630284232276173717533539656836867044279961270828,8619869433757342944594868679750413976674763708811626008475386995459540368413090353981383658757330466224773696647968750447132392618528228190674497841210,7375612004971420965188587712829198839864162098357121797726751989712587413117499552070091695217257704098709067438172648121908817650022677156352636552977,9853833726246330387903031196007306726475089388349118154722809784130229088088648105304673509013275877817026215198260084374205883727811744116428832061224,5539880536854764456990149423477025796700398414341126006162187484302079112733622834146549893082522869038840364188267682131814937619921267681392158182671,1067788167147260054980739881089231500938057313451281315293061137506346497081693211130901604968139305844000056221831485195995931518581943919070122491183,8833290869814552019610502214591186212440268688660385315059256781631370370737077115360981754720551739553961047113190190476417264032637516472196460648200,5768530060495464693438881828650476339559911515792274685970684354220639372963808980003904426080081742517390100352538198629769506756292022340179552839952,3520374037403891772754596453487332869529906658148004282760456062433965181207977044340640282507308876114081236682649222845119519324877217156618862795559,11663873993660703095053948956122309912836633339133132518377483712329010409546407930696009409623927688990371748058214185848930524314332647426766127308856,10460342948528906562130368730005022543299854778467968500814166918622176455423414413758405450416621574248028040182725819612770427548247498577373076135473,3085589984114006610948080418079756943120410805223292991176584961341849760726392859917482710023849719115506909598276705977600033961281921059666636842780,1654399314401041319388873148692467750390759003199121455589384809602346864428381024819449392750144221182124778790333893509390871950238438805229272832262,9016340451095500799264792572513012959322722831794203427482921148086898284507875050411660970406784170202240049770483662625098393730685862397706438455094,4707250704685880362168678811558491309210191046903487535090498628139219824701590906902984600050082789806902308154525438567424494736599865568318719865641,4955719889570442772785022409433092479897108975995545210847831907164111315165716471027376424847041278121098689059042435632630859989129368348024358446643,6761001968900398133352355917350519834098083964613868358037344487321251850947654016406185411740720705239660455816253168688186464218784709677149189245215,637040071451049068997551167544513376809914693449699051141633988263698795175396245361763785963678579025157068202373131476099902559122954871672963405842,10682623808034158755352655482311161752651307802489617654249180211837180742743500702682864894846621329795576825101128767656151928230815636944116653953569,10886267697833159000483448857672952976670615950491233618743012691332949818180048869963143220986436567664894710160410703273260558473051031304150904156706,856882516174998185109975596781338102696267857616837903495978184230780389369573703063937813689557149942126561278325904240265605715589054468970655519028,3691374692561062684829997496168908602490595137443100371593660579301857466888225091304978094944774186869778435489173199278227348698439277625526830239285,2694824598125130030591579783271636512418439672285762301611323961685218965437106505937573684000516499367160972739662889125480138411523929715411389068292,2265668496200662626002585957921091172296555762071270340555662927734624923551411892256369388043528811507840900287950262691759060568370365957768757917728,442058570251108728056166627928111621986884605045246761425972313682618400077411732135975734086637733475115381398416824013672766067713411428406395289109,7821522360645002206746950566335273957712426387147333588944404038338907932815023584418199254176659439786957475261129583212658075096189340146805567594243,7982258718102708742391208153581141036797571114290208819638791270132453654091867024238261064514573838540566299602668609013583007901643579770059464062475,1259572934723196639795927663074386710192470770499431604038423742992317354210782129543543396272774445460990372393671577320051126662112441076725189651982,11476225518059557101790990688792457793840341933736201426346594221059814821141515396482325999125911516995320446098094810389447161299021221830816658043174,1847741300569972933733456961386366766577557781153640787787661007629086120509071109146158253937920063408939097025279281048243921937734581989311243164976,9429526101324038873529110535714241231310320430232388595469612681705381123545087404694025599486623007738531209326710225937658045830755886965867033410323,5143496419500607654811315599043331987533327705934131672144946604774327920284972568911517552483177132389092502082644984320085304285861693986189037800475,6347151919966273119978244210390592479278797419149198325893351255402811006188442805663000130947692595794601080198640965266841844346061458526430499112227,11075723481882782860053500054436848460458865651816654281062928647303907699285696301239116202479509420827094196801267548619158621958717188253509112106814,6587538764866359196534813544058093717042984246472831994612264909664945374634209849267669252249898574261044286679178698868426754327759343761593839594541,200431011073942714449678891259100649426545329035989447560123276803267645054018812883470552846567150140892037452729983736040158271851364885528,610343221824127043443467913927125282355639936779054744867934504400164885587755552713009960994133755060747815868443539779056104243679145513915415,15901413043122152968243335183915036018029702298112837969093210444178395268538115017232488566060678699852641542917840480281299420085349000827441980] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_99 : ∃ τ : Fin 99 → Perm (Fin 99), TriRot (fun i j => Br 7 65 i.val j.val) τ := by
  refine fixed 99 7 65 93 3
    [(29,8,true),(11,18,true),(93,1,true),(95,1,true),(96,1,true),(97,1,true),(94,1,true),(98,1,true),(37,34,true),(80,10,false),(10,11,false),(92,12,false)]
    [[(2,25),(3,41),(4,26),(5,42),(6,27),(7,43),(8,28),(9,44),(10,29),(11,45),(12,30),(13,46),(14,54),(15,69),(16,77),(17,15),(18,81),(19,83),(20,85),(21,87),(22,89),(24,39),(25,3),(26,5),(27,7),(28,9),(29,11),(30,13),(31,62),(33,80),(34,82),(35,84),(36,86),(37,88),(38,90),(39,53),(41,37),(42,36),(43,35),(44,34),(45,33),(46,70),(47,60),(48,59),(49,58),(50,57),(51,56),(52,55),(54,78),(55,31),(56,4),(57,6),(58,8),(59,10),(60,12),(61,76),(62,24),(63,75),(64,74),(65,73),(66,72),(67,71),(68,14),(69,38),(70,16),(71,68),(72,67),(73,66),(74,65),(75,64),(76,63),(77,79),(78,2),(80,17),(81,48),(82,18),(83,49),(84,19),(85,50),(86,20),(87,51),(88,21),(89,52),(90,22)],[(3,41),(4,26),(5,42),(6,27),(7,43),(8,28),(9,44),(10,29),(11,45),(12,30),(13,46),(14,91),(15,32),(17,78),(18,81),(19,83),(20,85),(21,87),(22,89),(23,69),(24,47),(25,3),(26,5),(27,7),(28,9),(29,11),(30,13),(31,62),(33,80),(34,82),(35,84),(36,86),(37,88),(38,90),(39,23),(40,16),(41,37),(42,36),(43,35),(44,34),(45,33),(47,60),(48,59),(49,58),(50,57),(51,56),(52,55),(54,31),(55,40),(56,4),(57,6),(58,8),(59,10),(60,12),(61,77),(62,24),(63,75),(64,74),(65,73),(66,72),(67,71),(68,70),(69,38),(70,39),(71,68),(72,67),(73,66),(74,65),(75,64),(76,63),(77,54),(78,76),(80,17),(81,48),(82,18),(83,49),(84,19),(85,50),(86,20),(87,51),(88,21),(89,52),(90,22),(91,15)],[(2,16),(3,41),(4,26),(5,42),(6,27),(7,43),(8,28),(9,44),(10,29),(11,45),(12,30),(13,46),(15,39),(16,32),(17,2),(18,81),(19,83),(20,85),(21,87),(22,89),(23,91),(24,78),(25,3),(26,5),(27,7),(28,9),(29,11),(30,13),(31,62),(33,80),(34,82),(35,84),(36,86),(37,88),(38,90),(39,25),(40,79),(41,37),(42,36),(43,35),(44,34),(45,33),(47,60),(48,59),(49,58),(50,57),(51,56),(52,55),(53,15),(54,69),(55,31),(56,4),(57,6),(58,8),(59,10),(60,12),(62,23),(63,75),(64,74),(65,73),(66,72),(67,71),(69,53),(71,68),(72,67),(73,66),(74,65),(75,64),(76,63),(77,24),(78,38),(79,54),(80,17),(81,48),(82,18),(83,49),(84,19),(85,50),(86,20),(87,51),(88,21),(89,52),(90,22),(91,76)]]
    [[(23,95),(32,93),(40,94),(53,96),(79,98),(91,97),(93,61),(94,32),(95,40),(96,91),(97,47),(98,23)],[(2,96),(16,98),(32,93),(46,94),(53,95),(79,97),(93,61),(94,53),(95,79),(96,25),(97,2),(98,14)],[(14,95),(32,93),(46,97),(61,94),(68,96),(70,98),(93,61),(94,47),(95,70),(96,40),(97,14),(98,77)]]
    [[32,32,32],[40,46,61],[23,53,14],[53,2,68],[91,79,46],[79,16,70]]
    [(0,10,11),(0,29,61),(0,32,47),(0,79,91),(0,93,29),(0,94,93),(0,96,32),(0,97,98),(7,72,32),(7,81,80),(7,96,72),(10,29,11),(10,93,87),(11,79,81),(11,81,96),(11,95,98),(16,28,29),(16,46,91),(16,79,46),(26,36,37),(26,55,87),(26,93,55),(28,46,29),(28,60,89),(32,78,46),(32,85,71),(32,93,97),(32,96,94),(32,97,47),(36,53,76),(36,55,37),(36,76,51),(36,95,94),(37,53,51),(46,61,93),(46,78,97),(47,71,85),(51,53,98),(60,70,71),(60,93,89),(61,78,93),(70,89,71),(71,87,93),(71,97,95),(72,80,81),(76,94,95),(79,96,91),(79,98,96),(81,98,95),(85,95,97),(93,94,96),(93,96,98),(93,98,97)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_135 : ∃ τ : Fin 135 → Perm (Fin 135), TriRot (fun i j => Br 13 89 i.val j.val) τ := by
  refine fixed 135 13 89 129 3
    [(41,14,true),(17,24,true),(129,1,true),(131,1,true),(132,1,true),(133,1,true),(130,1,true),(134,1,true),(55,46,true),(113,13,false),(16,17,false),(128,15,false)]
    [[(2,34),(3,56),(4,35),(5,57),(6,36),(7,58),(8,37),(9,59),(10,38),(11,60),(12,39),(13,61),(14,40),(15,62),(16,41),(17,63),(18,42),(19,64),(20,75),(21,96),(22,107),(23,21),(24,111),(25,113),(26,115),(27,117),(28,119),(29,121),(30,123),(31,125),(33,54),(34,3),(35,5),(36,7),(37,9),(38,11),(39,13),(40,15),(41,17),(42,19),(43,86),(45,110),(46,112),(47,114),(48,116),(49,118),(50,120),(51,122),(52,124),(53,126),(54,74),(56,52),(57,51),(58,50),(59,49),(60,48),(61,47),(62,46),(63,45),(64,97),(65,84),(66,83),(67,82),(68,81),(69,80),(70,79),(71,78),(72,77),(73,76),(75,108),(76,43),(77,4),(78,6),(79,8),(80,10),(81,12),(82,14),(83,16),(84,18),(85,106),(86,33),(87,105),(88,104),(89,103),(90,102),(91,101),(92,100),(93,99),(94,98),(95,20),(96,53),(97,22),(98,95),(99,94),(100,93),(101,92),(102,91),(103,90),(104,89),(105,88),(106,87),(107,109),(108,2),(110,23),(111,66),(112,24),(113,67),(114,25),(115,68),(116,26),(117,69),(118,27),(119,70),(120,28),(121,71),(122,29),(123,72),(124,30),(125,73),(126,31)],[(3,56),(4,35),(5,57),(6,36),(7,58),(8,37),(9,59),(10,38),(11,60),(12,39),(13,61),(14,40),(15,62),(16,41),(17,63),(18,42),(19,64),(20,127),(21,44),(23,108),(24,111),(25,113),(26,115),(27,117),(28,119),(29,121),(30,123),(31,125),(32,96),(33,65),(34,3),(35,5),(36,7),(37,9),(38,11),(39,13),(40,15),(41,17),(42,19),(43,86),(45,110),(46,112),(47,114),(48,116),(49,118),(50,120),(51,122),(52,124),(53,126),(54,32),(55,22),(56,52),(57,51),(58,50),(59,49),(60,48),(61,47),(62,46),(63,45),(65,84),(66,83),(67,82),(68,81),(69,80),(70,79),(71,78),(72,77),(73,76),(75,43),(76,55),(77,4),(78,6),(79,8),(80,10),(81,12),(82,14),(83,16),(84,18),(85,107),(86,33),(87,105),(88,104),(89,103),(90,102),(91,101),(92,100),(93,99),(94,98),(95,97),(96,53),(97,54),(98,95),(99,94),(100,93),(101,92),(102,91),(103,90),(104,89),(105,88),(106,87),(107,75),(108,106),(110,23),(111,66),(112,24),(113,67),(114,25),(115,68),(116,26),(117,69),(118,27),(119,70),(120,28),(121,71),(122,29),(123,72),(124,30),(125,73),(126,31),(127,21)],[(2,22),(3,56),(4,35),(5,57),(6,36),(7,58),(8,37),(9,59),(10,38),(11,60),(12,39),(13,61),(14,40),(15,62),(16,41),(17,63),(18,42),(19,64),(21,54),(22,44),(23,2),(24,111),(25,113),(26,115),(27,117),(28,119),(29,121),(30,123),(31,125),(32,127),(33,108),(34,3),(35,5),(36,7),(37,9),(38,11),(39,13),(40,15),(41,17),(42,19),(43,86),(45,110),(46,112),(47,114),(48,116),(49,118),(50,120),(51,122),(52,124),(53,126),(54,34),(55,109),(56,52),(57,51),(58,50),(59,49),(60,48),(61,47),(62,46),(63,45),(65,84),(66,83),(67,82),(68,81),(69,80),(70,79),(71,78),(72,77),(73,76),(74,21),(75,96),(76,43),(77,4),(78,6),(79,8),(80,10),(81,12),(82,14),(83,16),(84,18),(86,32),(87,105),(88,104),(89,103),(90,102),(91,101),(92,100),(93,99),(94,98),(96,74),(98,95),(99,94),(100,93),(101,92),(102,91),(103,90),(104,89),(105,88),(106,87),(107,33),(108,53),(109,75),(110,23),(111,66),(112,24),(113,67),(114,25),(115,68),(116,26),(117,69),(118,27),(119,70),(120,28),(121,71),(122,29),(123,72),(124,30),(125,73),(126,31),(127,106)]]
    [[(32,131),(44,129),(55,130),(74,132),(109,134),(127,133),(129,85),(130,44),(131,55),(132,127),(133,65),(134,32)],[(2,132),(22,134),(44,129),(64,130),(74,131),(109,133),(129,85),(130,74),(131,109),(132,34),(133,2),(134,20)],[(20,131),(44,129),(64,133),(85,130),(95,132),(97,134),(129,85),(130,65),(131,97),(132,55),(133,20),(134,107)]]
    [[44,44,44],[55,64,85],[32,74,20],[74,2,95],[127,109,64],[109,22,97]]
    [(0,16,17),(0,41,85),(0,44,65),(0,109,127),(0,129,41),(0,130,129),(0,132,44),(0,133,134),(10,99,44),(10,114,113),(10,132,99),(14,109,111),(14,111,132),(14,131,134),(16,41,17),(16,129,123),(22,40,41),(22,64,127),(22,109,64),(38,54,55),(38,79,123),(38,129,79),(40,64,41),(40,84,125),(44,108,64),(44,118,98),(44,129,133),(44,132,130),(44,133,65),(54,77,109),(54,79,55),(54,109,75),(54,131,130),(55,77,75),(64,85,129),(64,108,133),(65,98,118),(75,77,134),(84,100,101),(84,129,125),(85,108,129),(98,133,131),(99,113,114),(100,125,101),(101,123,129),(109,130,131),(109,132,127),(109,134,132),(111,134,131),(118,131,133),(129,130,132),(129,132,134),(129,134,133)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_171 : ∃ τ : Fin 171 → Perm (Fin 171), TriRot (fun i j => Br 19 113 i.val j.val) τ := by
  refine fixed 171 19 113 165 3
    [(53,20,true),(23,30,true),(165,1,true),(167,1,true),(168,1,true),(169,1,true),(166,1,true),(170,1,true),(73,58,true),(146,16,false),(22,23,false),(164,18,false)]
    [[(2,43),(3,71),(4,44),(5,72),(6,45),(7,73),(8,46),(9,74),(10,47),(11,75),(12,48),(13,76),(14,49),(15,77),(16,50),(17,78),(18,51),(19,79),(20,52),(21,80),(22,53),(23,81),(24,54),(25,82),(26,96),(27,123),(28,137),(29,27),(30,141),(31,143),(32,145),(33,147),(34,149),(35,151),(36,153),(37,155),(38,157),(39,159),(40,161),(42,69),(43,3),(44,5),(45,7),(46,9),(47,11),(48,13),(49,15),(50,17),(51,19),(52,21),(53,23),(54,25),(55,110),(57,140),(58,142),(59,144),(60,146),(61,148),(62,150),(63,152),(64,154),(65,156),(66,158),(67,160),(68,162),(69,95),(71,67),(72,66),(73,65),(74,64),(75,63),(76,62),(77,61),(78,60),(79,59),(80,58),(81,57),(82,124),(83,108),(84,107),(85,106),(86,105),(87,104),(88,103),(89,102),(90,101),(91,100),(92,99),(93,98),(94,97),(96,138),(97,55),(98,4),(99,6),(100,8),(101,10),(102,12),(103,14),(104,16),(105,18),(106,20),(107,22),(108,24),(109,136),(110,42),(111,135),(112,134),(113,133),(114,132),(115,131),(116,130),(117,129),(118,128),(119,127),(120,126),(121,125),(122,26),(123,68),(124,28),(125,122),(126,121),(127,120),(128,119),(129,118),(130,117),(131,116),(132,115),(133,114),(134,113),(135,112),(136,111),(137,139),(138,2),(140,29),(141,84),(142,30),(143,85),(144,31),(145,86),(146,32),(147,87),(148,33),(149,88),(150,34),(151,89),(152,35),(153,90),(154,36),(155,91),(156,37),(157,92),(158,38),(159,93),(160,39),(161,94),(162,40)],[(3,71),(4,44),(5,72),(6,45),(7,73),(8,46),(9,74),(10,47),(11,75),(12,48),(13,76),(14,49),(15,77),(16,50),(17,78),(18,51),(19,79),(20,52),(21,80),(22,53),(23,81),(24,54),(25,82),(26,163),(27,56),(29,138),(30,141),(31,143),(32,145),(33,147),(34,149),(35,151),(36,153),(37,155),(38,157),(39,159),(40,161),(41,123),(42,83),(43,3),(44,5),(45,7),(46,9),(47,11),(48,13),(49,15),(50,17),(51,19),(52,21),(53,23),(54,25),(55,110),(57,140),(58,142),(59,144),(60,146),(61,148),(62,150),(63,152),(64,154),(65,156),(66,158),(67,160),(68,162),(69,41),(70,28),(71,67),(72,66),(73,65),(74,64),(75,63),(76,62),(77,61),(78,60),(79,59),(80,58),(81,57),(83,108),(84,107),(85,106),(86,105),(87,104),(88,103),(89,102),(90,101),(91,100),(92,99),(93,98),(94,97),(96,55),(97,70),(98,4),(99,6),(100,8),(101,10),(102,12),(103,14),(104,16),(105,18),(106,20),(107,22),(108,24),(109,137),(110,42),(111,135),(112,134),(113,133),(114,132),(115,131),(116,130),(117,129),(118,128),(119,127),(120,126),(121,125),(122,124),(123,68),(124,69),(125,122),(126,121),(127,120),(128,119),(129,118),(130,117),(131,116),(132,115),(133,114),(134,113),(135,112),(136,111),(137,96),(138,136),(140,29),(141,84),(142,30),(143,85),(144,31),(145,86),(146,32),(147,87),(148,33),(149,88),(150,34),(151,89),(152,35),(153,90),(154,36),(155,91),(156,37),(157,92),(158,38),(159,93),(160,39),(161,94),(162,40),(163,27)],[(2,28),(3,71),(4,44),(5,72),(6,45),(7,73),(8,46),(9,74),(10,47),(11,75),(12,48),(13,76),(14,49),(15,77),(16,50),(17,78),(18,51),(19,79),(20,52),(21,80),(22,53),(23,81),(24,54),(25,82),(27,69),(28,56),(29,2),(30,141),(31,143),(32,145),(33,147),(34,149),(35,151),(36,153),(37,155),(38,157),(39,159),(40,161),(41,163),(42,138),(43,3),(44,5),(45,7),(46,9),(47,11),(48,13),(49,15),(50,17),(51,19),(52,21),(53,23),(54,25),(55,110),(57,140),(58,142),(59,144),(60,146),(61,148),(62,150),(63,152),(64,154),(65,156),(66,158),(67,160),(68,162),(69,43),(70,139),(71,67),(72,66),(73,65),(74,64),(75,63),(76,62),(77,61),(78,60),(79,59),(80,58),(81,57),(83,108),(84,107),(85,106),(86,105),(87,104),(88,103),(89,102),(90,101),(91,100),(92,99),(93,98),(94,97),(95,27),(96,123),(97,55),(98,4),(99,6),(100,8),(101,10),(102,12),(103,14),(104,16),(105,18),(106,20),(107,22),(108,24),(110,41),(111,135),(112,134),(113,133),(114,132),(115,131),(116,130),(117,129),(118,128),(119,127),(120,126),(121,125),(123,95),(125,122),(126,121),(127,120),(128,119),(129,118),(130,117),(131,116),(132,115),(133,114),(134,113),(135,112),(136,111),(137,42),(138,68),(139,96),(140,29),(141,84),(142,30),(143,85),(144,31),(145,86),(146,32),(147,87),(148,33),(149,88),(150,34),(151,89),(152,35),(153,90),(154,36),(155,91),(156,37),(157,92),(158,38),(159,93),(160,39),(161,94),(162,40),(163,136)]]
    [[(41,167),(56,165),(70,166),(95,168),(139,170),(163,169),(165,109),(166,56),(167,70),(168,163),(169,83),(170,41)],[(2,168),(28,170),(56,165),(82,166),(95,167),(139,169),(165,109),(166,95),(167,139),(168,43),(169,2),(170,26)],[(26,167),(56,165),(82,169),(109,166),(122,168),(124,170),(165,109),(166,83),(167,124),(168,70),(169,26),(170,137)]]
    [[56,56,56],[70,82,109],[41,95,26],[95,2,122],[163,139,82],[139,28,124]]
    [(0,22,23),(0,53,109),(0,56,83),(0,139,163),(0,165,53),(0,166,165),(0,168,56),(0,169,170),(13,126,56),(13,147,146),(13,168,126),(17,139,141),(17,141,168),(17,167,170),(22,53,23),(22,165,159),(28,52,53),(28,82,163),(28,139,82),(50,72,73),(50,103,159),(50,165,103),(52,82,53),(52,108,161),(56,138,82),(56,151,125),(56,165,169),(56,168,166),(56,169,83),(72,101,142),(72,103,73),(72,142,99),(72,167,166),(73,101,99),(82,109,165),(82,138,169),(83,125,151),(99,101,170),(108,130,131),(108,165,161),(109,138,165),(125,169,167),(126,146,147),(130,161,131),(131,159,165),(139,168,163),(139,170,168),(141,170,167),(142,166,167),(151,167,169),(165,166,168),(165,168,170),(165,170,169)] ?_
  decide +kernel

end C7
end

section
open OMA.S_oeis_a394083
/-- The cycle complement of order `n`, n % 36 = 27, has a rotation with the step's number of faces. -/
theorem famD (n : ℕ) (hn : 43 ≤ n) (h : n % 36 = 27) :
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 3) / 3 := by
  have G : ∃ b1 b2, 1 ≤ b1 ∧ b1 + 2 ≤ b2 ∧ b2 + 3 ≤ n ∧ ∃ τ : Fin n → Equiv.Perm (Fin n), TriRot (fun i j => C7.Br b1 b2 i.val j.val) τ := by
    rcases (show n = 63 ∨ n = 99 ∨ n = 135 ∨ n = 171 ∨ 207 ≤ n by omega) with e | e | e | e | e
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_63⟩ <;> omega
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_99⟩ <;> omega
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_135⟩ <;> omega
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_171⟩ <;> omega
    · obtain ⟨q, rfl⟩ : ∃ q, n = 36*q+21+6 := ⟨(n-27)/36, by omega⟩
      refine ⟨_, _, ?_, ?_, ?_, C3.D.result q (by omega)⟩ <;> omega
  obtain ⟨b1, b2, h1, h2, h3, τ, hτ⟩ := G
  obtain ⟨r, hr, hf⟩ := Del.cycle_of_br (by omega) ⟨h1, h2, h3⟩ τ hτ.cyc hτ.supp hτ.tri
  exact ⟨r, hr, by omega⟩
end

end Cyc3D

theorem OMA.solution : OMA.R_oeis_a394083_R1_H3_R1_H2_R1.H4 := by
  intro n hn h
  exact Cyc3D.famD n hn h
