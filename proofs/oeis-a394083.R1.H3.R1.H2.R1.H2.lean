import OMAReductions.R_oeis_a394083_R1_H3_R1_H2_R1
import Mathlib

-- Step oeis-a394083.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a394083.R1.H3.R1.H2.R1
-- Credit: @doncan-orozco

/-! The complement of the n-cycle for n % 24 = 18. A cyclic pattern of index two or three on a ring
with six further vertices, patched, gives a triangular rotation system of K_n minus three paths; deleting three
disjoint edges leaves the cycle complement with the required number of faces. Small orders are given as tables. -/

namespace Cyc3B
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
namespace C6.B
open C7

def ph0 (q x : ℕ) : ℕ :=
  if x < 12*q+7 then
    if x < 12*q+2 then
      if x < 5 then
        if x = 3 then 8 else
        if x = 2 then 10 else
        if x = 4 then 12*q+10 else
        x
      else
        if 5 ≤ x ∧ x ≤ 6*q-3 ∧ ((6*q-3)-x)%2 = 0 then 24*q - 4*(((6*q-3)-x)/2) else
        if x < 11 then
          if x = 10 then 18*q+11 else
          if x = 8 then 24*q+10 else
          if x = 6 then 4 else
          x
        else
          if 12 ≤ x ∧ x ≤ 12*q-4 ∧ (x-(12))%4 = 0 then 6*q+9 + 2*((x-(12))/4) else
          if 14 ≤ x ∧ x ≤ 12*q-2 ∧ (x-(14))%4 = 0 then 18*q+13 + 2*((x-(14))/4) else
          if x < 6*q+6 then
            if x = 6*q-1 then 24*q+9 else
            if x = 6*q+3 then 18*q+7 else
            if x = 6*q+5 then 12*q+12 else
            if x = 6*q+1 then 24*q+16 else
            x
          else
            if 6*q+11 ≤ x ∧ x ≤ 12*q+1 ∧ (x-(6*q+11))%2 = 0 then 14 + 4*((x-(6*q+11))/2) else
            if x = 6*q+9 then 5 else
            if x = 12*q then 18*q+5 else
            if x = 6*q+7 then 24*q+13 else
            x
    else
      if x = 12*q+5 then 12*q+2 else
      if x = 12*q+3 then 12*q+5 else
      if x = 12*q+6 then 24*q+8 else
      if x = 12*q+2 then 12*q+6 else
      if x = 12*q+4 then 6 else
      x
  else
    if x < 24*q+8 then
      if 18*q+13 ≤ x ∧ x ≤ 24*q+7 ∧ (x-(18*q+13))%2 = 0 then 12 + 4*((x-(18*q+13))/2) else
      if x < 24*q+1 then
        if 12*q+7 ≤ x ∧ x ≤ 18*q-1 ∧ ((18*q-1)-x)%2 = 0 then 24*q-2 - 4*(((18*q-1)-x)/2) else
        if x < 12*q+11 then
          if x = 12*q+10 then 3 else
          if x = 12*q+8 then 6*q+3 else
          x
        else
          if 12*q+18 ≤ x ∧ x ≤ 24*q-2 ∧ ((24*q-2)-x)%4 = 0 then 6*q-3 - 2*(((24*q-2)-x)/4) else
          if 12*q+12 ≤ x ∧ x ≤ 24*q ∧ ((24*q)-x)%4 = 0 then 18*q+1 - 2*(((24*q)-x)/4) else
          if x < 18*q+4 then
            if x = 18*q+1 then 24*q+2 else
            if x = 12*q+14 then 12*q+8 else
            if x = 18*q+3 then 24*q+15 else
            x
          else
            if x = 18*q+7 then 12*q+4 else
            if x = 18*q+9 then 24*q+12 else
            if x = 18*q+5 then 24*q+14 else
            if x = 18*q+11 then 24*q+17 else
            x
      else
        if x = 24*q+4 then 24*q+7 else
        if x = 24*q+2 then 24*q+4 else
        if x = 24*q+6 then 12*q-2 else
        x
    else
      if x < 24*q+13 then
        if x = 24*q+9 then 12*q+3 else
        if x = 24*q+8 then 2 else
        if x = 24*q+10 then 24*q+6 else
        if x = 24*q+12 then 6*q-1 else
        x
      else
        if x = 24*q+13 then 18*q+9 else
        if x = 24*q+14 then 6*q+7 else
        if x = 24*q+15 then 6*q+5 else
        if x = 24*q+16 then 18*q+3 else
        if x = 24*q+17 then 6*q+1 else
        x

def ph1 (q x : ℕ) : ℕ :=
  if x < 12*q+10 then
    if x < 6*q+5 then
      if x < 6 then
        if x = 5 then 24*q+9 else
        if x = 3 then 6*q+2 else
        if x = 2 then 12*q+9 else
        if x = 4 then 14*q+10 else
        x
      else
        if x < 6*q+1 then
          if 7 ≤ x ∧ x ≤ 6*q-1 ∧ ((6*q-1)-x)%2 = 0 then 6*q+13 + 2*(((6*q-1)-x)/2) else
          if x < 4*q-1 then
            if 6 ≤ x ∧ x ≤ 4*q-6 ∧ (x-(6))%4 = 0 then 6*q+6 + 2*((x-(6))/4) else
            if 8 ≤ x ∧ x ≤ 4*q-4 ∧ (x-(8))%4 = 0 then 14*q+12 + 2*((x-(8))/4) else
            if x = 4*q-2 then 8*q+2 else
            x
          else
            if 4*q+6 ≤ x ∧ x ≤ 6*q ∧ ((6*q)-x)%2 = 0 then 24*q+6 - 4*(((6*q)-x)/2) else
            if x = 4*q+4 then 20*q+14 else
            if x = 4*q+2 then 18*q+10 else
            if x = 4*q then 16*q+8 else
            x
        else
          if x = 6*q+2 then 10*q+4 else
          if x = 6*q+4 then 6*q else
          if x = 6*q+1 then 6*q+11 else
          if x = 6*q+3 then 24*q+13 else
          x
    else
      if x < 12*q+6 then
        if 6*q+11 ≤ x ∧ x ≤ 12*q+5 ∧ (x-(6*q+11))%2 = 0 then 6*q-1 - 2*((x-(6*q+11))/2) else
        if x < 8*q+5 then
          if 6*q+6 ≤ x ∧ x ≤ 8*q ∧ (x-(6*q+6))%2 = 0 then 8 + 4*((x-(6*q+6))/2) else
          if x = 8*q+2 then 4*q+2 else
          if x = 6*q+5 then 12*q+8 else
          if x = 8*q+4 then 12*q+4 else
          if x = 6*q+7 then 18*q+7 else
          if x = 6*q+9 then 24*q+16 else
          x
        else
          if 10*q+6 ≤ x ∧ x ≤ 12*q ∧ (x-(10*q+6))%2 = 0 then 6 + 4*((x-(10*q+6))/2) else
          if 8*q+6 ≤ x ∧ x ≤ 10*q ∧ ((10*q)-x)%2 = 0 then 10*q+8 + 2*(((10*q)-x)/2) else
          if x = 10*q+2 then 10*q+6 else
          if x = 12*q+4 then 18*q+9 else
          if x = 12*q+2 then 4*q-2 else
          if x = 10*q+4 then 10*q+2 else
          x
      else
        if x = 12*q+6 then 3 else
        if x = 12*q+9 then 12*q+6 else
        if x = 12*q+7 then 24*q+10 else
        if x = 12*q+8 then 20*q+12 else
        x
  else
    if x < 18*q+14 then
      if x < 18*q+7 then
        if 12*q+11 ≤ x ∧ x ≤ 18*q+3 ∧ ((18*q+3)-x)%2 = 0 then 18*q+15 + 2*(((18*q+3)-x)/2) else
        if x < 14*q+11 then
          if 12*q+10 ≤ x ∧ x ≤ 14*q+4 ∧ ((14*q+4)-x)%2 = 0 then 24*q+4 - 4*(((14*q+4)-x)/2) else
          if x = 14*q+6 then 24*q+8 else
          if x = 14*q+8 then 20*q+10 else
          if x = 14*q+10 then 2 else
          x
        else
          if 16*q+12 ≤ x ∧ x ≤ 18*q+6 ∧ ((18*q+6)-x)%2 = 0 then 18*q+12 + 2*(((18*q+6)-x)/2) else
          if 14*q+12 ≤ x ∧ x ≤ 16*q+6 ∧ (x-(14*q+12))%2 = 0 then 14*q+6 - 2*((x-(14*q+12))/2) else
          if x = 16*q+8 then 12*q+10 else
          if x = 16*q+10 then 20*q+8 else
          if x = 18*q+5 then 24*q+14 else
          x
      else
        if x < 18*q+10 then
          if x = 18*q+8 then 18*q+3 else
          if x = 18*q+9 then 6*q+5 else
          if x = 18*q+7 then 24*q+15 else
          x
        else
          if x = 18*q+10 then 18*q+13 else
          if x = 18*q+12 then 4 else
          if x = 18*q+13 then 24*q+12 else
          if x = 18*q+11 then 24*q+17 else
          x
    else
      if x < 24*q+8 then
        if 18*q+15 ≤ x ∧ x ≤ 24*q+5 ∧ (x-(18*q+15))%2 = 0 then 18*q+1 - 2*((x-(18*q+15))/2) else
        if x < 20*q+13 then
          if 18*q+14 ≤ x ∧ x ≤ 20*q+8 ∧ (x-(18*q+14))%2 = 0 then 18*q+6 - 2*((x-(18*q+14))/2) else
          if x = 20*q+10 then 4*q else
          if x = 20*q+12 then 16*q+10 else
          x
        else
          if 20*q+16 ≤ x ∧ x ≤ 24*q+4 ∧ ((24*q+4)-x)%4 = 0 then 6*q-2 - 2*(((24*q+4)-x)/4) else
          if 20*q+18 ≤ x ∧ x ≤ 24*q+6 ∧ ((24*q+6)-x)%4 = 0 then 10*q - 2*(((24*q+6)-x)/4) else
          if x = 24*q+7 then 6*q+4 else
          if x = 20*q+14 then 8*q+4 else
          x
      else
        if x < 24*q+13 then
          if x = 24*q+9 then 12*q+7 else
          if x = 24*q+8 then 18*q+8 else
          if x = 24*q+10 then 14*q+8 else
          if x = 24*q+12 then 6*q+3 else
          x
        else
          if x = 24*q+13 then 18*q+5 else
          if x = 24*q+14 then 6*q+7 else
          if x = 24*q+15 then 6*q+9 else
          if x = 24*q+16 then 18*q+11 else
          if x = 24*q+17 then 6*q+1 else
          x

def ph (q p x : ℕ) : ℕ := if p = 0 then ph0 q x else ph1 q x

lemma phr0 (q x : ℕ) : ph q 0 x = ph0 q x := rfl
lemma phr1 (q x : ℕ) : ph q 1 x = ph1 q x := rfl
def D (q j p : ℕ) : ℕ :=
  if j = 0 then (if p = 0 then 18*q+9 else 18*q+13)
  else if j = 1 then (if p = 0 then 6*q+7 else 6*q+3)
  else if j = 2 then (if p = 0 then 18*q+5 else 18*q+5)
  else if j = 3 then (if p = 0 then 18*q+3 else 18*q+7)
  else if j = 4 then (if p = 0 then 6*q+1 else 6*q+9)
  else if j = 5 then (if p = 0 then 18*q+11 else 18*q+11)
  else 0

lemma z0 (q : ℕ) (hq : 4 ≤ q) (x : ℕ) (hx : ¬ dom (24*q+12) x) : ph0 q x = x := by
  unfold dom at hx
  unfold ph0
  by_cases h : x < 12*q+7
  · refine (if_pos h).trans ?_
    by_cases h : x < 12*q+2
    · refine (if_pos h).trans ?_
      by_cases h : x < 5
      · refine (if_pos h).trans ?_
        iterate 3 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 11
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 2 refine (if_neg (by omega)).trans ?_
          by_cases h : x < 6*q+6
          · refine (if_pos h).trans ?_
            iterate 4 refine (if_neg (by omega)).trans ?_
            rfl
          · refine (if_neg h).trans ?_
            iterate 4 refine (if_neg (by omega)).trans ?_
            rfl
    · refine (if_neg h).trans ?_
      iterate 5 refine (if_neg (by omega)).trans ?_
      rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 24*q+8
    · refine (if_pos h).trans ?_
      iterate 1 refine (if_neg (by omega)).trans ?_
      by_cases h : x < 24*q+1
      · refine (if_pos h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 12*q+11
        · refine (if_pos h).trans ?_
          iterate 2 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 2 refine (if_neg (by omega)).trans ?_
          by_cases h : x < 18*q+4
          · refine (if_pos h).trans ?_
            iterate 3 refine (if_neg (by omega)).trans ?_
            rfl
          · refine (if_neg h).trans ?_
            iterate 4 refine (if_neg (by omega)).trans ?_
            rfl
      · refine (if_neg h).trans ?_
        iterate 3 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 24*q+13
      · refine (if_pos h).trans ?_
        iterate 4 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl

lemma z1 (q : ℕ) (hq : 4 ≤ q) (x : ℕ) (hx : ¬ dom (24*q+12) x) : ph1 q x = x := by
  unfold dom at hx
  unfold ph1
  by_cases h : x < 12*q+10
  · refine (if_pos h).trans ?_
    by_cases h : x < 6*q+5
    · refine (if_pos h).trans ?_
      by_cases h : x < 6
      · refine (if_pos h).trans ?_
        iterate 4 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 6*q+1
        · refine (if_pos h).trans ?_
          iterate 1 refine (if_neg (by omega)).trans ?_
          by_cases h : x < 4*q-1
          · refine (if_pos h).trans ?_
            iterate 3 refine (if_neg (by omega)).trans ?_
            rfl
          · refine (if_neg h).trans ?_
            iterate 4 refine (if_neg (by omega)).trans ?_
            rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 12*q+6
      · refine (if_pos h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 8*q+5
        · refine (if_pos h).trans ?_
          iterate 6 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 6 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        iterate 4 refine (if_neg (by omega)).trans ?_
        rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 18*q+14
    · refine (if_pos h).trans ?_
      by_cases h : x < 18*q+7
      · refine (if_pos h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 14*q+11
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 5 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 18*q+10
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 24*q+8
      · refine (if_pos h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 20*q+13
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 24*q+13
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 5 refine (if_neg (by omega)).trans ?_
          rfl

lemma l0 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < q-2) :
    ph q 1 (6 + 4*j) = 6*q+6 + 2*j ∧ ph q 1 (6*q - 2*j) = 24*q+6 - 4*j ∧ ph q 1 (18*q+6 - 2*j) = 18*q+12 + 2*j := by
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

lemma l1 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < q-2) :
    ph q 1 (24*q+4 - 4*j) = 6*q-2 - 2*j ∧ ph q 1 (6*q+6 + 2*j) = 8 + 4*j ∧ ph q 1 (18*q+14 + 2*j) = 18*q+6 - 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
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
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l2 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < q-2) :
    ph q 1 (24*q+6 - 4*j) = 10*q - 2*j ∧ ph q 1 (10*q+6 + 2*j) = 6 + 4*j ∧ ph q 1 (14*q+12 + 2*j) = 14*q+6 - 2*j := by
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

lemma l3 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < q-2) :
    ph q 1 (10*q - 2*j) = 10*q+8 + 2*j ∧ ph q 1 (8 + 4*j) = 14*q+12 + 2*j ∧ ph q 1 (14*q+4 - 2*j) = 24*q+4 - 4*j := by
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
    ph q 0 (12 + 4*j) = 6*q+9 + 2*j ∧ ph q 0 (6*q-3 - 2*j) = 24*q - 4*j ∧ ph q 1 (18*q+3 - 2*j) = 18*q+15 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l5 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < 3*q-4) :
    ph q 0 (24*q-2 - 4*j) = 6*q-3 - 2*j ∧ ph q 0 (6*q+11 + 2*j) = 14 + 4*j ∧ ph q 1 (18*q+15 + 2*j) = 18*q+1 - 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l6 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < 3*q-2) :
    ph q 0 (24*q - 4*j) = 18*q+1 - 2*j ∧ ph q 0 (18*q+13 + 2*j) = 12 + 4*j ∧ ph q 1 (6*q+11 + 2*j) = 6*q-1 - 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l7 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < 3*q-3) :
    ph q 0 (14 + 4*j) = 18*q+13 + 2*j ∧ ph q 0 (18*q-1 - 2*j) = 24*q-2 - 4*j ∧ ph q 1 (6*q-1 - 2*j) = 6*q+13 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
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
    exact (if_pos (by omega)).trans (by omega)

lemma l8 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (6*q+9) = 5 ∧ ph q 1 (18*q+8) = 18*q+3 ∧ ph q 1 (24*q+7) = 6*q+4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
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
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l9 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (12*q+5) = 12*q+2 ∧ ph q 1 (24*q+9) = 12*q+7 ∧ ph q 0 (12*q+10) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)

lemma l10 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (24*q+9) = 12*q+3 ∧ ph q 1 (12*q+6) = 3 ∧ ph q 1 (12*q+9) = 12*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l11 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (3) = 8 ∧ ph q 1 (5) = 24*q+9 ∧ ph q 0 (24*q+4) = 24*q+7 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l12 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (6*q-1) = 24*q+9 ∧ ph q 1 (18*q+10) = 18*q+13 ∧ ph q 1 (3) = 6*q+2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l13 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (12*q+3) = 12*q+5 ∧ ph q 1 (2) = 12*q+9 ∧ ph q 1 (12*q+7) = 24*q+10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l14 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (20*q+10) = 4*q ∧ ph q 1 (8*q+2) = 4*q+2 ∧ ph q 1 (20*q+12) = 16*q+10 := by
  refine ⟨?_, ?_, ?_⟩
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
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l15 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (10*q+2) = 10*q+6 ∧ ph q 1 (4) = 14*q+10 ∧ ph q 1 (14*q+6) = 24*q+8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l16 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (6*q+3) = 18*q+7 ∧ ph q 1 (12*q+4) = 18*q+9 ∧ ph q 1 (6*q+5) = 12*q+8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l17 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (12*q+2) = 4*q-2 ∧ ph q 1 (16*q+8) = 12*q+10 ∧ ph q 1 (20*q+14) = 8*q+4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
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

lemma l18 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (4*q-2) = 8*q+2 ∧ ph q 1 (4*q+4) = 20*q+14 ∧ ph q 1 (16*q+10) = 20*q+8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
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
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l19 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (6*q+2) = 10*q+4 ∧ ph q 1 (4*q+2) = 18*q+10 ∧ ph q 1 (14*q+8) = 20*q+10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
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
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l20 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (4*q) = 16*q+8 ∧ ph q 1 (12*q+8) = 20*q+12 ∧ ph q 1 (8*q+4) = 12*q+4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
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

lemma l21 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (6*q+4) = 6*q ∧ ph q 1 (24*q+8) = 18*q+8 ∧ ph q 1 (18*q+12) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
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
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l22 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (10*q+4) = 10*q+2 ∧ ph q 1 (24*q+10) = 14*q+8 ∧ ph q 1 (14*q+10) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l23 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (6*q+5) = 12*q+12 ∧ ph q 1 (6*q+7) = 18*q+7 ∧ ph q 0 (12*q) = 18*q+5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l24 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (10) = 18*q+11 ∧ ph q 0 (18*q+1) = 24*q+2 ∧ ph q 1 (6*q+1) = 6*q+11 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l25 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (12*q+8) = 6*q+3 ∧ ph q 0 (18*q+7) = 12*q+4 ∧ ph q 1 (18*q+9) = 6*q+5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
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
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l26 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (24*q+2) = 24*q+4 ∧ ph q 0 (2) = 10 ∧ ph q 0 (8) = 24*q+10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l27 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (4) = 12*q+10 ∧ ph q 0 (12*q+6) = 24*q+8 ∧ ph q 0 (12*q+2) = 12*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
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

lemma l28 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (24*q+8) = 2 ∧ ph q 0 (6) = 4 ∧ ph q 0 (24*q+10) = 24*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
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

lemma l29 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (12*q+4) = 6 ∧ ph q 0 (12*q+14) = 12*q+8 ∧ ph q 0 (24*q+6) = 12*q-2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l30 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (18*q+9) = 24*q+12 ∧ ph q 1 (24*q+12) = 6*q+3 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l31 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (18*q+13) = 24*q+12 ∧ ph q 0 (24*q+12) = 6*q-1 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l32 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (6*q+7) = 24*q+13 ∧ ph q 1 (24*q+13) = 18*q+5 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 9 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l33 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (6*q+3) = 24*q+13 ∧ ph q 0 (24*q+13) = 18*q+9 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l34 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (18*q+5) = 24*q+14 ∧ ph q 1 (24*q+14) = 6*q+7 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l35 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (18*q+5) = 24*q+14 ∧ ph q 0 (24*q+14) = 6*q+7 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l36 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (18*q+3) = 24*q+15 ∧ ph q 1 (24*q+15) = 6*q+9 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l37 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (18*q+7) = 24*q+15 ∧ ph q 0 (24*q+15) = 6*q+5 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l38 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (6*q+1) = 24*q+16 ∧ ph q 1 (24*q+16) = 18*q+11 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l39 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (6*q+9) = 24*q+16 ∧ ph q 0 (24*q+16) = 18*q+3 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l40 (q : ℕ) (hq : 4 ≤ q) :
    ph q 0 (18*q+11) = 24*q+17 ∧ ph q 1 (24*q+17) = 6*q+1 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l41 (q : ℕ) (hq : 4 ≤ q) :
    ph q 1 (18*q+11) = 24*q+17 ∧ ph q 0 (24*q+17) = 6*q+1 := by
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

lemma f0 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < q-2) :
    FF (24*q+12) (ph q) (D q) 1 (6 + 4*j) ∧ FF (24*q+12) (ph q) (D q) 1 (6*q - 2*j) ∧ FF (24*q+12) (ph q) (D q) 1 (18*q+6 - 2*j) :=
  tri3 (by omega) (l0 q hq j hj) (by omega) (by omega) (by omega)

lemma f1 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < q-2) :
    FF (24*q+12) (ph q) (D q) 1 (24*q+4 - 4*j) ∧ FF (24*q+12) (ph q) (D q) 1 (6*q+6 + 2*j) ∧ FF (24*q+12) (ph q) (D q) 1 (18*q+14 + 2*j) :=
  tri3 (by omega) (l1 q hq j hj) (by omega) (by omega) (by omega)

lemma f2 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < q-2) :
    FF (24*q+12) (ph q) (D q) 1 (24*q+6 - 4*j) ∧ FF (24*q+12) (ph q) (D q) 1 (10*q+6 + 2*j) ∧ FF (24*q+12) (ph q) (D q) 1 (14*q+12 + 2*j) :=
  tri3 (by omega) (l2 q hq j hj) (by omega) (by omega) (by omega)

lemma f3 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < q-2) :
    FF (24*q+12) (ph q) (D q) 1 (10*q - 2*j) ∧ FF (24*q+12) (ph q) (D q) 1 (8 + 4*j) ∧ FF (24*q+12) (ph q) (D q) 1 (14*q+4 - 2*j) :=
  tri3 (by omega) (l3 q hq j hj) (by omega) (by omega) (by omega)

lemma f4 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < 3*q-3) :
    FF (24*q+12) (ph q) (D q) 0 (12 + 4*j) ∧ FF (24*q+12) (ph q) (D q) 0 (6*q-3 - 2*j) ∧ FF (24*q+12) (ph q) (D q) 1 (18*q+3 - 2*j) :=
  tri3 (by omega) (l4 q hq j hj) (by omega) (by omega) (by omega)

lemma f5 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < 3*q-4) :
    FF (24*q+12) (ph q) (D q) 0 (24*q-2 - 4*j) ∧ FF (24*q+12) (ph q) (D q) 0 (6*q+11 + 2*j) ∧ FF (24*q+12) (ph q) (D q) 1 (18*q+15 + 2*j) :=
  tri3 (by omega) (l5 q hq j hj) (by omega) (by omega) (by omega)

lemma f6 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < 3*q-2) :
    FF (24*q+12) (ph q) (D q) 0 (24*q - 4*j) ∧ FF (24*q+12) (ph q) (D q) 0 (18*q+13 + 2*j) ∧ FF (24*q+12) (ph q) (D q) 1 (6*q+11 + 2*j) :=
  tri3 (by omega) (l6 q hq j hj) (by omega) (by omega) (by omega)

lemma f7 (q : ℕ) (hq : 4 ≤ q) (j : ℕ) (hj : j < 3*q-3) :
    FF (24*q+12) (ph q) (D q) 0 (14 + 4*j) ∧ FF (24*q+12) (ph q) (D q) 0 (18*q-1 - 2*j) ∧ FF (24*q+12) (ph q) (D q) 1 (6*q-1 - 2*j) :=
  tri3 (by omega) (l7 q hq j hj) (by omega) (by omega) (by omega)

lemma f8 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (6*q+9) ∧ FF (24*q+12) (ph q) (D q) 1 (18*q+8) ∧ FF (24*q+12) (ph q) (D q) 1 (24*q+7) :=
  tri3 (by omega) (l8 q hq) (by omega) (by omega) (by omega)

lemma f9 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (12*q+5) ∧ FF (24*q+12) (ph q) (D q) 1 (24*q+9) ∧ FF (24*q+12) (ph q) (D q) 0 (12*q+10) :=
  tri3 (by omega) (l9 q hq) (by omega) (by omega) (by omega)

lemma f10 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (24*q+9) ∧ FF (24*q+12) (ph q) (D q) 1 (12*q+6) ∧ FF (24*q+12) (ph q) (D q) 1 (12*q+9) :=
  tri3 (by omega) (l10 q hq) (by omega) (by omega) (by omega)

lemma f11 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (3) ∧ FF (24*q+12) (ph q) (D q) 1 (5) ∧ FF (24*q+12) (ph q) (D q) 0 (24*q+4) :=
  tri3 (by omega) (l11 q hq) (by omega) (by omega) (by omega)

lemma f12 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (6*q-1) ∧ FF (24*q+12) (ph q) (D q) 1 (18*q+10) ∧ FF (24*q+12) (ph q) (D q) 1 (3) :=
  tri3 (by omega) (l12 q hq) (by omega) (by omega) (by omega)

lemma f13 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (12*q+3) ∧ FF (24*q+12) (ph q) (D q) 1 (2) ∧ FF (24*q+12) (ph q) (D q) 1 (12*q+7) :=
  tri3 (by omega) (l13 q hq) (by omega) (by omega) (by omega)

lemma f14 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 1 (20*q+10) ∧ FF (24*q+12) (ph q) (D q) 1 (8*q+2) ∧ FF (24*q+12) (ph q) (D q) 1 (20*q+12) :=
  tri3 (by omega) (l14 q hq) (by omega) (by omega) (by omega)

lemma f15 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 1 (10*q+2) ∧ FF (24*q+12) (ph q) (D q) 1 (4) ∧ FF (24*q+12) (ph q) (D q) 1 (14*q+6) :=
  tri3 (by omega) (l15 q hq) (by omega) (by omega) (by omega)

lemma f16 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (6*q+3) ∧ FF (24*q+12) (ph q) (D q) 1 (12*q+4) ∧ FF (24*q+12) (ph q) (D q) 1 (6*q+5) :=
  tri3 (by omega) (l16 q hq) (by omega) (by omega) (by omega)

lemma f17 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 1 (12*q+2) ∧ FF (24*q+12) (ph q) (D q) 1 (16*q+8) ∧ FF (24*q+12) (ph q) (D q) 1 (20*q+14) :=
  tri3 (by omega) (l17 q hq) (by omega) (by omega) (by omega)

lemma f18 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 1 (4*q-2) ∧ FF (24*q+12) (ph q) (D q) 1 (4*q+4) ∧ FF (24*q+12) (ph q) (D q) 1 (16*q+10) :=
  tri3 (by omega) (l18 q hq) (by omega) (by omega) (by omega)

lemma f19 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 1 (6*q+2) ∧ FF (24*q+12) (ph q) (D q) 1 (4*q+2) ∧ FF (24*q+12) (ph q) (D q) 1 (14*q+8) :=
  tri3 (by omega) (l19 q hq) (by omega) (by omega) (by omega)

lemma f20 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 1 (4*q) ∧ FF (24*q+12) (ph q) (D q) 1 (12*q+8) ∧ FF (24*q+12) (ph q) (D q) 1 (8*q+4) :=
  tri3 (by omega) (l20 q hq) (by omega) (by omega) (by omega)

lemma f21 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 1 (6*q+4) ∧ FF (24*q+12) (ph q) (D q) 1 (24*q+8) ∧ FF (24*q+12) (ph q) (D q) 1 (18*q+12) :=
  tri3 (by omega) (l21 q hq) (by omega) (by omega) (by omega)

lemma f22 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 1 (10*q+4) ∧ FF (24*q+12) (ph q) (D q) 1 (24*q+10) ∧ FF (24*q+12) (ph q) (D q) 1 (14*q+10) :=
  tri3 (by omega) (l22 q hq) (by omega) (by omega) (by omega)

lemma f23 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (6*q+5) ∧ FF (24*q+12) (ph q) (D q) 1 (6*q+7) ∧ FF (24*q+12) (ph q) (D q) 0 (12*q) :=
  tri3 (by omega) (l23 q hq) (by omega) (by omega) (by omega)

lemma f24 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (10) ∧ FF (24*q+12) (ph q) (D q) 0 (18*q+1) ∧ FF (24*q+12) (ph q) (D q) 1 (6*q+1) :=
  tri3 (by omega) (l24 q hq) (by omega) (by omega) (by omega)

lemma f25 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (12*q+8) ∧ FF (24*q+12) (ph q) (D q) 0 (18*q+7) ∧ FF (24*q+12) (ph q) (D q) 1 (18*q+9) :=
  tri3 (by omega) (l25 q hq) (by omega) (by omega) (by omega)

lemma f26 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (24*q+2) ∧ FF (24*q+12) (ph q) (D q) 0 (2) ∧ FF (24*q+12) (ph q) (D q) 0 (8) :=
  tri3 (by omega) (l26 q hq) (by omega) (by omega) (by omega)

lemma f27 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (4) ∧ FF (24*q+12) (ph q) (D q) 0 (12*q+6) ∧ FF (24*q+12) (ph q) (D q) 0 (12*q+2) :=
  tri3 (by omega) (l27 q hq) (by omega) (by omega) (by omega)

lemma f28 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (24*q+8) ∧ FF (24*q+12) (ph q) (D q) 0 (6) ∧ FF (24*q+12) (ph q) (D q) 0 (24*q+10) :=
  tri3 (by omega) (l28 q hq) (by omega) (by omega) (by omega)

lemma f29 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (12*q+4) ∧ FF (24*q+12) (ph q) (D q) 0 (12*q+14) ∧ FF (24*q+12) (ph q) (D q) 0 (24*q+6) :=
  tri3 (by omega) (l29 q hq) (by omega) (by omega) (by omega)

lemma f30 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (18*q+9) ∧ FF (24*q+12) (ph q) (D q) 1 (24*q+12) :=
  tri2 (by omega) (j := 0) (by omega) ⟨(l30 q hq).1, (l30 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f31 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 1 (18*q+13) ∧ FF (24*q+12) (ph q) (D q) 0 (24*q+12) :=
  tri2 (by omega) (j := 0) (by omega) ⟨(l31 q hq).1, (l31 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f32 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (6*q+7) ∧ FF (24*q+12) (ph q) (D q) 1 (24*q+13) :=
  tri2 (by omega) (j := 1) (by omega) ⟨(l32 q hq).1, (l32 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f33 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 1 (6*q+3) ∧ FF (24*q+12) (ph q) (D q) 0 (24*q+13) :=
  tri2 (by omega) (j := 1) (by omega) ⟨(l33 q hq).1, (l33 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f34 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (18*q+5) ∧ FF (24*q+12) (ph q) (D q) 1 (24*q+14) :=
  tri2 (by omega) (j := 2) (by omega) ⟨(l34 q hq).1, (l34 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f35 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 1 (18*q+5) ∧ FF (24*q+12) (ph q) (D q) 0 (24*q+14) :=
  tri2 (by omega) (j := 2) (by omega) ⟨(l35 q hq).1, (l35 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f36 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (18*q+3) ∧ FF (24*q+12) (ph q) (D q) 1 (24*q+15) :=
  tri2 (by omega) (j := 3) (by omega) ⟨(l36 q hq).1, (l36 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f37 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 1 (18*q+7) ∧ FF (24*q+12) (ph q) (D q) 0 (24*q+15) :=
  tri2 (by omega) (j := 3) (by omega) ⟨(l37 q hq).1, (l37 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f38 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (6*q+1) ∧ FF (24*q+12) (ph q) (D q) 1 (24*q+16) :=
  tri2 (by omega) (j := 4) (by omega) ⟨(l38 q hq).1, (l38 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f39 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 1 (6*q+9) ∧ FF (24*q+12) (ph q) (D q) 0 (24*q+16) :=
  tri2 (by omega) (j := 4) (by omega) ⟨(l39 q hq).1, (l39 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f40 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 0 (18*q+11) ∧ FF (24*q+12) (ph q) (D q) 1 (24*q+17) :=
  tri2 (by omega) (j := 5) (by omega) ⟨(l40 q hq).1, (l40 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f41 (q : ℕ) (hq : 4 ≤ q) :
    FF (24*q+12) (ph q) (D q) 1 (18*q+11) ∧ FF (24*q+12) (ph q) (D q) 0 (24*q+17) :=
  tri2 (by omega) (j := 5) (by omega) ⟨(l41 q hq).1, (l41 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

end C6.B
end

section
open Equiv
namespace C6.B
open C7

/-- Every dart of a ring vertex of parity 0 lies on a ladder or in the core. -/
lemma cov0 (q : ℕ) (hq : 7 ≤ q) (P : ℕ → Prop)
    (h4_0 : ∀ j, j < 3*q-3 → P (12 + 4*j))
    (h4_1 : ∀ j, j < 3*q-3 → P (6*q-3 - 2*j))
    (h5_0 : ∀ j, j < 3*q-4 → P (24*q-2 - 4*j))
    (h5_1 : ∀ j, j < 3*q-4 → P (6*q+11 + 2*j))
    (h6_0 : ∀ j, j < 3*q-2 → P (24*q - 4*j))
    (h6_1 : ∀ j, j < 3*q-2 → P (18*q+13 + 2*j))
    (h7_0 : ∀ j, j < 3*q-3 → P (14 + 4*j))
    (h7_1 : ∀ j, j < 3*q-3 → P (18*q-1 - 2*j))
    (k8_0 : P (6*q+9)) (k9_0 : P (12*q+5)) (k9_2 : P (12*q+10)) (k10_0 : P (24*q+9)) (k11_0 : P (3)) (k11_2 : P (24*q+4)) (k12_0 : P (6*q-1)) (k13_0 : P (12*q+3)) (k16_0 : P (6*q+3)) (k23_0 : P (6*q+5)) (k23_2 : P (12*q)) (k24_0 : P (10)) (k24_1 : P (18*q+1)) (k25_0 : P (12*q+8)) (k25_1 : P (18*q+7)) (k26_0 : P (24*q+2)) (k26_1 : P (2)) (k26_2 : P (8)) (k27_0 : P (4)) (k27_1 : P (12*q+6)) (k27_2 : P (12*q+2)) (k28_0 : P (24*q+8)) (k28_1 : P (6)) (k28_2 : P (24*q+10)) (k29_0 : P (12*q+4)) (k29_1 : P (12*q+14)) (k29_2 : P (24*q+6)) (k30_0 : P (18*q+9)) (k31_1 : P (24*q+12)) (k32_0 : P (6*q+7)) (k33_1 : P (24*q+13)) (k34_0 : P (18*q+5)) (k35_1 : P (24*q+14)) (k36_0 : P (18*q+3)) (k37_1 : P (24*q+15)) (k38_0 : P (6*q+1)) (k39_1 : P (24*q+16)) (k40_0 : P (18*q+11)) (k41_1 : P (24*q+17))
    (x : ℕ) (hx : dom (24*q+12) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 14) ∨ (14 ≤ x ∧ x < 6*q-2) ∨ (6*q-2 ≤ x ∧ x < 6*q+11) ∨ (6*q+11 ≤ x ∧ x < 12*q-3) ∨ (12*q-3 ≤ x ∧ x < 12*q+18) ∨ (12*q+18 ≤ x ∧ x < 18*q) ∨ (18*q ≤ x ∧ x < 18*q+13) ∨ (18*q+13 ≤ x ∧ x < 24*q-1) ∨ (24*q-1 ≤ x ∧ x < 24*q+11) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 by omega) with e | e | e | e | e | e | e | e | e | e | e | e
      · exact cst k26_1 (by omega)
      · exact cst k11_0 (by omega)
      · exact cst k27_0 (by omega)
      · exact cst (h4_1 (3*q-4) (by omega)) (by omega)
      · exact cst k28_1 (by omega)
      · exact cst (h4_1 (3*q-5) (by omega)) (by omega)
      · exact cst k26_2 (by omega)
      · exact cst (h4_1 (3*q-6) (by omega)) (by omega)
      · exact cst k24_0 (by omega)
      · exact cst (h4_1 (3*q-7) (by omega)) (by omega)
      · exact cst (h4_0 (0) (by omega)) (by omega)
      · exact cst (h4_1 (3*q-8) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h4_0 ((x-(12))/4) (by omega)) (by omega)
      · exact cst (h4_1 (((6*q-3)-x)/2) (by omega)) (by omega)
      · exact cst (h7_0 ((x-(14))/4) (by omega)) (by omega)
      · exact cst (h4_1 (((6*q-3)-x)/2) (by omega)) (by omega)
    · rcases (show x = 6*q-2 ∨ x = 6*q-1 ∨ x = 6*q ∨ x = 6*q+1 ∨ x = 6*q+2 ∨ x = 6*q+3 ∨ x = 6*q+4 ∨ x = 6*q+5 ∨ x = 6*q+6 ∨ x = 6*q+7 ∨ x = 6*q+8 ∨ x = 6*q+9 ∨ x = 6*q+10 by omega) with e | e | e | e | e | e | e | e | e | e | e | e | e
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h7_0 ((x-(14))/4) (by omega)) (by omega)
        · exact cst (h4_0 ((x-(12))/4) (by omega)) (by omega)
      · exact cst k12_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h4_0 ((x-(12))/4) (by omega)) (by omega)
        · exact cst (h7_0 ((x-(14))/4) (by omega)) (by omega)
      · exact cst k38_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h7_0 ((x-(14))/4) (by omega)) (by omega)
        · exact cst (h4_0 ((x-(12))/4) (by omega)) (by omega)
      · exact cst k16_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h4_0 ((x-(12))/4) (by omega)) (by omega)
        · exact cst (h7_0 ((x-(14))/4) (by omega)) (by omega)
      · exact cst k23_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h7_0 ((x-(14))/4) (by omega)) (by omega)
        · exact cst (h4_0 ((x-(12))/4) (by omega)) (by omega)
      · exact cst k32_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h4_0 ((x-(12))/4) (by omega)) (by omega)
        · exact cst (h7_0 ((x-(14))/4) (by omega)) (by omega)
      · exact cst k8_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h7_0 ((x-(14))/4) (by omega)) (by omega)
        · exact cst (h4_0 ((x-(12))/4) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h4_0 ((x-(12))/4) (by omega)) (by omega)
      · exact cst (h5_1 ((x-(6*q+11))/2) (by omega)) (by omega)
      · exact cst (h7_0 ((x-(14))/4) (by omega)) (by omega)
      · exact cst (h5_1 ((x-(6*q+11))/2) (by omega)) (by omega)
    · rcases (show x = 12*q-3 ∨ x = 12*q-2 ∨ x = 12*q-1 ∨ x = 12*q ∨ x = 12*q+1 ∨ x = 12*q+2 ∨ x = 12*q+3 ∨ x = 12*q+4 ∨ x = 12*q+5 ∨ x = 12*q+6 ∨ x = 12*q+7 ∨ x = 12*q+8 ∨ x = 12*q+9 ∨ x = 12*q+10 ∨ x = 12*q+11 ∨ x = 12*q+12 ∨ x = 12*q+13 ∨ x = 12*q+14 ∨ x = 12*q+15 ∨ x = 12*q+16 ∨ x = 12*q+17 by omega) with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
      · exact cst (h5_1 (3*q-7) (by omega)) (by omega)
      · exact cst (h7_0 (3*q-4) (by omega)) (by omega)
      · exact cst (h5_1 (3*q-6) (by omega)) (by omega)
      · exact cst k23_2 (by omega)
      · exact cst (h5_1 (3*q-5) (by omega)) (by omega)
      · exact cst k27_2 (by omega)
      · exact cst k13_0 (by omega)
      · exact cst k29_0 (by omega)
      · exact cst k9_0 (by omega)
      · exact cst k27_1 (by omega)
      · exact cst (h7_1 (3*q-4) (by omega)) (by omega)
      · exact cst k25_0 (by omega)
      · exact cst (h7_1 (3*q-5) (by omega)) (by omega)
      · exact cst k9_2 (by omega)
      · exact cst (h7_1 (3*q-6) (by omega)) (by omega)
      · exact cst (h6_0 (3*q-3) (by omega)) (by omega)
      · exact cst (h7_1 (3*q-7) (by omega)) (by omega)
      · exact cst k29_1 (by omega)
      · exact cst (h7_1 (3*q-8) (by omega)) (by omega)
      · exact cst (h6_0 (3*q-4) (by omega)) (by omega)
      · exact cst (h7_1 (3*q-9) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h6_0 (((24*q)-x)/4) (by omega)) (by omega)
      · exact cst (h7_1 (((18*q-1)-x)/2) (by omega)) (by omega)
      · exact cst (h5_0 (((24*q-2)-x)/4) (by omega)) (by omega)
      · exact cst (h7_1 (((18*q-1)-x)/2) (by omega)) (by omega)
    · rcases (show x = 18*q ∨ x = 18*q+1 ∨ x = 18*q+2 ∨ x = 18*q+3 ∨ x = 18*q+4 ∨ x = 18*q+5 ∨ x = 18*q+6 ∨ x = 18*q+7 ∨ x = 18*q+8 ∨ x = 18*q+9 ∨ x = 18*q+10 ∨ x = 18*q+11 ∨ x = 18*q+12 by omega) with e | e | e | e | e | e | e | e | e | e | e | e | e
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h6_0 (((24*q)-x)/4) (by omega)) (by omega)
        · exact cst (h5_0 (((24*q-2)-x)/4) (by omega)) (by omega)
      · exact cst k24_1 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h5_0 (((24*q-2)-x)/4) (by omega)) (by omega)
        · exact cst (h6_0 (((24*q)-x)/4) (by omega)) (by omega)
      · exact cst k36_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h6_0 (((24*q)-x)/4) (by omega)) (by omega)
        · exact cst (h5_0 (((24*q-2)-x)/4) (by omega)) (by omega)
      · exact cst k34_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h5_0 (((24*q-2)-x)/4) (by omega)) (by omega)
        · exact cst (h6_0 (((24*q)-x)/4) (by omega)) (by omega)
      · exact cst k25_1 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h6_0 (((24*q)-x)/4) (by omega)) (by omega)
        · exact cst (h5_0 (((24*q-2)-x)/4) (by omega)) (by omega)
      · exact cst k30_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h5_0 (((24*q-2)-x)/4) (by omega)) (by omega)
        · exact cst (h6_0 (((24*q)-x)/4) (by omega)) (by omega)
      · exact cst k40_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h6_0 (((24*q)-x)/4) (by omega)) (by omega)
        · exact cst (h5_0 (((24*q-2)-x)/4) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h6_0 (((24*q)-x)/4) (by omega)) (by omega)
      · exact cst (h6_1 ((x-(18*q+13))/2) (by omega)) (by omega)
      · exact cst (h5_0 (((24*q-2)-x)/4) (by omega)) (by omega)
      · exact cst (h6_1 ((x-(18*q+13))/2) (by omega)) (by omega)
    · rcases (show x = 24*q-1 ∨ x = 24*q ∨ x = 24*q+1 ∨ x = 24*q+2 ∨ x = 24*q+3 ∨ x = 24*q+4 ∨ x = 24*q+5 ∨ x = 24*q+6 ∨ x = 24*q+7 ∨ x = 24*q+8 ∨ x = 24*q+9 ∨ x = 24*q+10 by omega) with e | e | e | e | e | e | e | e | e | e | e | e
      · exact cst (h6_1 (3*q-7) (by omega)) (by omega)
      · exact cst (h6_0 (0) (by omega)) (by omega)
      · exact cst (h6_1 (3*q-6) (by omega)) (by omega)
      · exact cst k26_0 (by omega)
      · exact cst (h6_1 (3*q-5) (by omega)) (by omega)
      · exact cst k11_2 (by omega)
      · exact cst (h6_1 (3*q-4) (by omega)) (by omega)
      · exact cst k29_2 (by omega)
      · exact cst (h6_1 (3*q-3) (by omega)) (by omega)
      · exact cst k28_0 (by omega)
      · exact cst k10_0 (by omega)
      · exact cst k28_2 (by omega)
  · rcases (show x = 24*q+12 ∨ x = 24*q+13 ∨ x = 24*q+14 ∨ x = 24*q+15 ∨ x = 24*q+16 ∨ x = 24*q+17 by omega) with e | e | e | e | e | e
    · exact cst k31_1 (by omega)
    · exact cst k33_1 (by omega)
    · exact cst k35_1 (by omega)
    · exact cst k37_1 (by omega)
    · exact cst k39_1 (by omega)
    · exact cst k41_1 (by omega)

lemma facts0 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (hx : dom (24*q+12) x) : FF (24*q+12) (ph q) (D q) 0 x :=
  cov0 q hq (fun x => FF (24*q+12) (ph q) (D q) 0 x)
    (fun j hj => (f4 q (by omega) (j) hj).1)
    (fun j hj => (f4 q (by omega) (j) hj).2.1)
    (fun j hj => (f5 q (by omega) (j) hj).1)
    (fun j hj => (f5 q (by omega) (j) hj).2.1)
    (fun j hj => (f6 q (by omega) (j) hj).1)
    (fun j hj => (f6 q (by omega) (j) hj).2.1)
    (fun j hj => (f7 q (by omega) (j) hj).1)
    (fun j hj => (f7 q (by omega) (j) hj).2.1)
    (f8 q (by omega)).1
    (f9 q (by omega)).1
    (f9 q (by omega)).2.2
    (f10 q (by omega)).1
    (f11 q (by omega)).1
    (f11 q (by omega)).2.2
    (f12 q (by omega)).1
    (f13 q (by omega)).1
    (f16 q (by omega)).1
    (f23 q (by omega)).1
    (f23 q (by omega)).2.2
    (f24 q (by omega)).1
    (f24 q (by omega)).2.1
    (f25 q (by omega)).1
    (f25 q (by omega)).2.1
    (f26 q (by omega)).1
    (f26 q (by omega)).2.1
    (f26 q (by omega)).2.2
    (f27 q (by omega)).1
    (f27 q (by omega)).2.1
    (f27 q (by omega)).2.2
    (f28 q (by omega)).1
    (f28 q (by omega)).2.1
    (f28 q (by omega)).2.2
    (f29 q (by omega)).1
    (f29 q (by omega)).2.1
    (f29 q (by omega)).2.2
    (f30 q (by omega)).1
    (f31 q (by omega)).2
    (f32 q (by omega)).1
    (f33 q (by omega)).2
    (f34 q (by omega)).1
    (f35 q (by omega)).2
    (f36 q (by omega)).1
    (f37 q (by omega)).2
    (f38 q (by omega)).1
    (f39 q (by omega)).2
    (f40 q (by omega)).1
    (f41 q (by omega)).2
    x hx

end C6.B
end

section
open Equiv
namespace C6.B
open C7

set_option maxHeartbeats 4000000 in
theorem conn0 (q : ℕ) (hq : 7 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q+12) x → R x (ph q 0 x)) :
    ∀ y, dom (24*q+12) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e4_0 : ∀ j, j < 3*q-3 → R (12 + 4*j) (6*q+9 + 2*j) := by
    intro j hj
    exact cst (st (12 + 4*j) (by unfold dom; omega)) rfl (l4 q (by omega) (j) hj).1
  have e4_1 : ∀ j, j < 3*q-3 → R (6*q-3 - 2*j) (24*q - 4*j) := by
    intro j hj
    exact cst (st (6*q-3 - 2*j) (by unfold dom; omega)) rfl (l4 q (by omega) (j) hj).2.1
  have e5_0 : ∀ j, j < 3*q-4 → R (24*q-2 - 4*j) (6*q-3 - 2*j) := by
    intro j hj
    exact cst (st (24*q-2 - 4*j) (by unfold dom; omega)) rfl (l5 q (by omega) (j) hj).1
  have e5_1 : ∀ j, j < 3*q-4 → R (6*q+11 + 2*j) (14 + 4*j) := by
    intro j hj
    exact cst (st (6*q+11 + 2*j) (by unfold dom; omega)) rfl (l5 q (by omega) (j) hj).2.1
  have e6_0 : ∀ j, j < 3*q-2 → R (24*q - 4*j) (18*q+1 - 2*j) := by
    intro j hj
    exact cst (st (24*q - 4*j) (by unfold dom; omega)) rfl (l6 q (by omega) (j) hj).1
  have e6_1 : ∀ j, j < 3*q-2 → R (18*q+13 + 2*j) (12 + 4*j) := by
    intro j hj
    exact cst (st (18*q+13 + 2*j) (by unfold dom; omega)) rfl (l6 q (by omega) (j) hj).2.1
  have e7_0 : ∀ j, j < 3*q-3 → R (14 + 4*j) (18*q+13 + 2*j) := by
    intro j hj
    exact cst (st (14 + 4*j) (by unfold dom; omega)) rfl (l7 q (by omega) (j) hj).1
  have e7_1 : ∀ j, j < 3*q-3 → R (18*q-1 - 2*j) (24*q-2 - 4*j) := by
    intro j hj
    exact cst (st (18*q-1 - 2*j) (by unfold dom; omega)) rfl (l7 q (by omega) (j) hj).2.1
  have g4_0 : ∀ j, j + 1 < 3*q-3 → R (12 + 4*(j+1)) (12 + 4*(j+0)) := by
    intro j hj
    have w0 : R (12 + 4*(j+1)) (6*q+9 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+9 + 2*(j+1)) (14 + 4*(j+0)) := cst (e5_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (14 + 4*(j+0)) (18*q+13 + 2*(j+0)) := cst (e7_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+13 + 2*(j+0)) (12 + 4*(j+0)) := cst (e6_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G4_0_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (12 + 4*(0)) (12 + 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g4_1 : ∀ j, j + 1 < 3*q-3 → R (6*q-3 - 2*(j+1)) (6*q-3 - 2*(j+0)) := by
    intro j hj
    have w0 : R (6*q-3 - 2*(j+1)) (24*q - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (24*q - 4*(j+1)) (18*q+1 - 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+1 - 2*(j+1)) (24*q-2 - 4*(j+0)) := cst (e7_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-2 - 4*(j+0)) (6*q-3 - 2*(j+0)) := cst (e5_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G4_1_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (6*q-3 - 2*(0)) (6*q-3 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g5_0 : ∀ j, j + 1 < 3*q-4 → R (24*q-2 - 4*(j+1)) (24*q-2 - 4*(j+0)) := by
    intro j hj
    have w0 : R (24*q-2 - 4*(j+1)) (6*q-3 - 2*(j+1)) := cst (e5_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6*q-3 - 2*(j+1)) (24*q - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q - 4*(j+1)) (18*q+1 - 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+1 - 2*(j+1)) (24*q-2 - 4*(j+0)) := cst (e7_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G5_0_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (24*q-2 - 4*(0)) (24*q-2 - 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g5_1 : ∀ j, j + 1 < 3*q-4 → R (6*q+11 + 2*(j+1)) (6*q+11 + 2*(j+0)) := by
    intro j hj
    have w0 : R (6*q+11 + 2*(j+1)) (14 + 4*(j+1)) := cst (e5_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (14 + 4*(j+1)) (18*q+13 + 2*(j+1)) := cst (e7_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+13 + 2*(j+1)) (12 + 4*(j+1)) := cst (e6_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (12 + 4*(j+1)) (6*q+9 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G5_1_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (6*q+11 + 2*(0)) (6*q+11 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g6_0 : ∀ j, j + 1 < 3*q-3 → R (24*q - 4*(j+1)) (24*q - 4*(j+0)) := by
    intro j hj
    have w0 : R (24*q - 4*(j+1)) (18*q+1 - 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+1 - 2*(j+1)) (24*q-2 - 4*(j+0)) := cst (e7_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-2 - 4*(j+0)) (6*q-3 - 2*(j+0)) := cst (e5_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (6*q-3 - 2*(j+0)) (24*q - 4*(j+0)) := cst (e4_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G6_0_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (24*q - 4*(0)) (24*q - 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g6_1 : ∀ j, j + 1 < 3*q-3 → R (18*q+13 + 2*(j+1)) (18*q+13 + 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q+13 + 2*(j+1)) (12 + 4*(j+1)) := cst (e6_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (12 + 4*(j+1)) (6*q+9 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+9 + 2*(j+1)) (14 + 4*(j+0)) := cst (e5_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (14 + 4*(j+0)) (18*q+13 + 2*(j+0)) := cst (e7_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G6_1_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (18*q+13 + 2*(0)) (18*q+13 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g7_0 : ∀ j, j + 1 < 3*q-3 → R (14 + 4*(j+1)) (14 + 4*(j+0)) := by
    intro j hj
    have w0 : R (14 + 4*(j+1)) (18*q+13 + 2*(j+1)) := cst (e7_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+13 + 2*(j+1)) (12 + 4*(j+1)) := cst (e6_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (12 + 4*(j+1)) (6*q+9 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+9 + 2*(j+1)) (14 + 4*(j+0)) := cst (e5_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G7_0_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (14 + 4*(0)) (14 + 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g7_1 : ∀ j, j + 1 < 3*q-4 → R (18*q-1 - 2*(j+1)) (18*q-1 - 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q-1 - 2*(j+1)) (24*q-2 - 4*(j+1)) := cst (e7_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-2 - 4*(j+1)) (6*q-3 - 2*(j+1)) := cst (e5_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6*q-3 - 2*(j+1)) (24*q - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (24*q - 4*(j+1)) (18*q+1 - 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G7_1_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (18*q-1 - 2*(0)) (18*q-1 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (10) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l26 q (by omega)).2.1 : R (2) (10))
  have n2 : R 2 (24*q+8) := tr n0 (hR.symm (cst (st (24*q+8) (by unfold dom; omega)) rfl (l28 q (by omega)).1 : R (24*q+8) (2)))
  have n3 : R 2 (18*q+11) := tr n1 (cst (st (10) (by unfold dom; omega)) rfl (l24 q (by omega)).1 : R (10) (18*q+11))
  have n4 : R 2 (12*q+6) := tr n2 (hR.symm (cst (st (12*q+6) (by unfold dom; omega)) rfl (l27 q (by omega)).2.1 : R (12*q+6) (24*q+8)))
  have n5 : R 2 (24*q+17) := tr n3 (cst (st (18*q+11) (by unfold dom; omega)) rfl (l40 q (by omega)).1 : R (18*q+11) (24*q+17))
  have n6 : R 2 (12*q+2) := tr n4 (hR.symm (cst (st (12*q+2) (by unfold dom; omega)) rfl (l27 q (by omega)).2.2 : R (12*q+2) (12*q+6)))
  have n7 : R 2 (6*q+1) := tr n5 (cst (st (24*q+17) (by unfold dom; omega)) rfl (l41 q (by omega)).2 : R (24*q+17) (6*q+1))
  have n8 : R 2 (12*q+5) := tr n6 (hR.symm (cst (st (12*q+5) (by unfold dom; omega)) rfl (l9 q (by omega)).1 : R (12*q+5) (12*q+2)))
  have n9 : R 2 (24*q+16) := tr n7 (cst (st (6*q+1) (by unfold dom; omega)) rfl (l38 q (by omega)).1 : R (6*q+1) (24*q+16))
  have n10 : R 2 (12*q+3) := tr n8 (hR.symm (cst (st (12*q+3) (by unfold dom; omega)) rfl (l13 q (by omega)).1 : R (12*q+3) (12*q+5)))
  have n11 : R 2 (18*q+3) := tr n9 (cst (st (24*q+16) (by unfold dom; omega)) rfl (l39 q (by omega)).2 : R (24*q+16) (18*q+3))
  have n12 : R 2 (24*q+9) := tr n10 (hR.symm (cst (st (24*q+9) (by unfold dom; omega)) rfl (l10 q (by omega)).1 : R (24*q+9) (12*q+3)))
  have n13 : R 2 (24*q+15) := tr n11 (cst (st (18*q+3) (by unfold dom; omega)) rfl (l36 q (by omega)).1 : R (18*q+3) (24*q+15))
  have n14 : R 2 (6*q-1) := tr n12 (hR.symm (cst (st (6*q-1) (by unfold dom; omega)) rfl (l12 q (by omega)).1 : R (6*q-1) (24*q+9)))
  have n15 : R 2 (6*q+5) := tr n13 (cst (st (24*q+15) (by unfold dom; omega)) rfl (l37 q (by omega)).2 : R (24*q+15) (6*q+5))
  have n16 : R 2 (24*q+12) := tr n14 (hR.symm (cst (st (24*q+12) (by unfold dom; omega)) rfl (l31 q (by omega)).2 : R (24*q+12) (6*q-1)))
  have n17 : R 2 (12*q+12) := tr n15 (cst (st (6*q+5) (by unfold dom; omega)) rfl (l23 q (by omega)).1 : R (6*q+5) (12*q+12))
  have n18 : R 2 (18*q+9) := tr n16 (hR.symm (cst (st (18*q+9) (by unfold dom; omega)) rfl (l30 q (by omega)).1 : R (18*q+9) (24*q+12)))
  have n19 : R 2 (12*q+7) := tr n17 (cst (e6_0 (3*q-3) (by omega)) (by omega) (by omega) : R (12*q+12) (12*q+7))
  have n20 : R 2 (24*q+13) := tr n18 (hR.symm (cst (st (24*q+13) (by unfold dom; omega)) rfl (l33 q (by omega)).2 : R (24*q+13) (18*q+9)))
  have n21 : R 2 (12*q+14) := tr n19 (cst (e7_1 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q+7) (12*q+14))
  have n22 : R 2 (6*q+7) := tr n20 (hR.symm (cst (st (6*q+7) (by unfold dom; omega)) rfl (l32 q (by omega)).1 : R (6*q+7) (24*q+13)))
  have n23 : R 2 (12*q+8) := tr n21 (cst (st (12*q+14) (by unfold dom; omega)) rfl (l29 q (by omega)).2.1 : R (12*q+14) (12*q+8))
  have n24 : R 2 (24*q+14) := tr n22 (hR.symm (cst (st (24*q+14) (by unfold dom; omega)) rfl (l35 q (by omega)).2 : R (24*q+14) (6*q+7)))
  have n25 : R 2 (6*q+3) := tr n23 (cst (st (12*q+8) (by unfold dom; omega)) rfl (l25 q (by omega)).1 : R (12*q+8) (6*q+3))
  have n26 : R 2 (18*q+5) := tr n24 (hR.symm (cst (st (18*q+5) (by unfold dom; omega)) rfl (l34 q (by omega)).1 : R (18*q+5) (24*q+14)))
  have n27 : R 2 (18*q+7) := tr n25 (cst (st (6*q+3) (by unfold dom; omega)) rfl (l16 q (by omega)).1 : R (6*q+3) (18*q+7))
  have n28 : R 2 (12*q) := tr n26 (hR.symm (cst (st (12*q) (by unfold dom; omega)) rfl (l23 q (by omega)).2.2 : R (12*q) (18*q+5)))
  have n29 : R 2 (12*q+4) := tr n27 (cst (st (18*q+7) (by unfold dom; omega)) rfl (l25 q (by omega)).2.1 : R (18*q+7) (12*q+4))
  have n30 : R 2 (24*q+7) := tr n28 (hR.symm (cst (e6_1 (3*q-3) (by omega)) (by omega) (by omega) : R (24*q+7) (12*q)))
  have n31 : R 2 (6) := tr n29 (cst (st (12*q+4) (by unfold dom; omega)) rfl (l29 q (by omega)).1 : R (12*q+4) (6))
  have n32 : R 2 (24*q+4) := tr n30 (hR.symm (cst (st (24*q+4) (by unfold dom; omega)) rfl (l11 q (by omega)).2.2 : R (24*q+4) (24*q+7)))
  have n33 : R 2 (4) := tr n31 (cst (st (6) (by unfold dom; omega)) rfl (l28 q (by omega)).2.1 : R (6) (4))
  have n34 : R 2 (24*q+2) := tr n32 (hR.symm (cst (st (24*q+2) (by unfold dom; omega)) rfl (l26 q (by omega)).1 : R (24*q+2) (24*q+4)))
  have n35 : R 2 (12*q+10) := tr n33 (cst (st (4) (by unfold dom; omega)) rfl (l27 q (by omega)).1 : R (4) (12*q+10))
  have n36 : R 2 (18*q+1) := tr n34 (hR.symm (cst (st (18*q+1) (by unfold dom; omega)) rfl (l24 q (by omega)).2.1 : R (18*q+1) (24*q+2)))
  have n37 : R 2 (3) := tr n35 (cst (st (12*q+10) (by unfold dom; omega)) rfl (l9 q (by omega)).2.2 : R (12*q+10) (3))
  have n38 : R 2 (24*q) := tr n36 (hR.symm (cst (e6_0 (0) (by omega)) (by omega) (by omega) : R (24*q) (18*q+1)))
  have n39 : R 2 (8) := tr n37 (cst (st (3) (by unfold dom; omega)) rfl (l11 q (by omega)).1 : R (3) (8))
  have n40 : R 2 (12*q+16) := tr n38 (cst (G6_0_0 (3*q-4) (by omega)) (by omega) (by omega) : R (24*q) (12*q+16))
  have n41 : R 2 (6*q-3) := tr n38 (hR.symm (cst (e4_1 (0) (by omega)) (by omega) (by omega) : R (6*q-3) (24*q)))
  have n42 : R 2 (24*q+10) := tr n39 (cst (st (8) (by unfold dom; omega)) rfl (l26 q (by omega)).2.2 : R (8) (24*q+10))
  have n43 : R 2 (5) := tr n40 (hR.symm (cst (e4_1 (3*q-4) (by omega)) (by omega) (by omega) : R (5) (12*q+16)))
  have n44 : R 2 (12*q+9) := tr n40 (cst (e6_0 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q+16) (12*q+9))
  have n45 : R 2 (24*q-2) := tr n41 (hR.symm (cst (e5_0 (0) (by omega)) (by omega) (by omega) : R (24*q-2) (6*q-3)))
  have n46 : R 2 (24*q+6) := tr n42 (cst (st (24*q+10) (by unfold dom; omega)) rfl (l28 q (by omega)).2.2 : R (24*q+10) (24*q+6))
  have n47 : R 2 (6*q+9) := tr n43 (hR.symm (cst (st (6*q+9) (by unfold dom; omega)) rfl (l8 q (by omega)).1 : R (6*q+9) (5)))
  have n48 : R 2 (18*q-1) := tr n44 (hR.symm (cst (G7_1_0 (3*q-5) (by omega)) (by omega) (by omega) : R (18*q-1) (12*q+9)))
  have n49 : R 2 (12*q-2) := tr n46 (cst (st (24*q+6) (by unfold dom; omega)) rfl (l29 q (by omega)).2.2 : R (24*q+6) (12*q-2))
  have n50 : R 2 (12) := tr n47 (hR.symm (cst (e4_0 (0) (by omega)) (by omega) (by omega) : R (12) (6*q+9)))
  have n51 : R 2 (14) := tr n49 (hR.symm (cst (G7_0_0 (3*q-4) (by omega)) (by omega) (by omega) : R (14) (12*q-2)))
  have n52 : R 2 (18*q+13) := tr n50 (hR.symm (cst (e6_1 (0) (by omega)) (by omega) (by omega) : R (18*q+13) (12)))
  have n53 : R 2 (6*q+11) := tr n51 (hR.symm (cst (e5_1 (0) (by omega)) (by omega) (by omega) : R (6*q+11) (14)))
  have A4_0 : ∀ j, j < 3*q-3 → R 2 (12 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) by omega) with e
    · exact tr n50 (cst (G4_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A4_1 : ∀ j, j < 3*q-3 → R 2 (6*q-3 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) by omega) with e
    · exact tr n41 (cst (G4_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A5_0 : ∀ j, j < 3*q-4 → R 2 (24*q-2 - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n45 (cst (G5_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A5_1 : ∀ j, j < 3*q-4 → R 2 (6*q+11 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n53 (cst (G5_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A6_0 : ∀ j, j < 3*q-2 → R 2 (24*q - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n38 (cst (G6_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n17 rfl (by omega)
  have A6_1 : ∀ j, j < 3*q-2 → R 2 (18*q+13 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n52 (cst (G6_1_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n30 rfl (by omega)
  have A7_0 : ∀ j, j < 3*q-3 → R 2 (14 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) by omega) with e
    · exact tr n51 (cst (G7_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A7_1 : ∀ j, j < 3*q-3 → R 2 (18*q-1 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) ∨ j = 3*q-4 by omega) with e | e
    · exact tr n48 (cst (G7_1_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n19 rfl (by omega)
  exact cov0 q hq (fun y => R 2 y) A4_0 A4_1 A5_0 A5_1 A6_0 A6_1 A7_0 A7_1
    n47 n8 n35 n12 n37 n32 n14 n10 n25 n15 n28 n1 n36 n23 n27 n34 n0 n39 n33 n4 n6 n2 n31 n42 n29 n21 n46 n18 n16 n22 n20 n26 n24 n11 n13 n7 n9 n3 n5

end C6.B
end

section
open Equiv
namespace C6.B
open C7

/-- Every dart of a ring vertex of parity 1 lies on a ladder or in the core. -/
lemma cov1 (q : ℕ) (hq : 7 ≤ q) (P : ℕ → Prop)
    (h0_0 : ∀ j, j < q-2 → P (6 + 4*j))
    (h0_1 : ∀ j, j < q-2 → P (6*q - 2*j))
    (h0_2 : ∀ j, j < q-2 → P (18*q+6 - 2*j))
    (h1_0 : ∀ j, j < q-2 → P (24*q+4 - 4*j))
    (h1_1 : ∀ j, j < q-2 → P (6*q+6 + 2*j))
    (h1_2 : ∀ j, j < q-2 → P (18*q+14 + 2*j))
    (h2_0 : ∀ j, j < q-2 → P (24*q+6 - 4*j))
    (h2_1 : ∀ j, j < q-2 → P (10*q+6 + 2*j))
    (h2_2 : ∀ j, j < q-2 → P (14*q+12 + 2*j))
    (h3_0 : ∀ j, j < q-2 → P (10*q - 2*j))
    (h3_1 : ∀ j, j < q-2 → P (8 + 4*j))
    (h3_2 : ∀ j, j < q-2 → P (14*q+4 - 2*j))
    (h4_2 : ∀ j, j < 3*q-3 → P (18*q+3 - 2*j))
    (h5_2 : ∀ j, j < 3*q-4 → P (18*q+15 + 2*j))
    (h6_2 : ∀ j, j < 3*q-2 → P (6*q+11 + 2*j))
    (h7_2 : ∀ j, j < 3*q-3 → P (6*q-1 - 2*j))
    (k8_1 : P (18*q+8)) (k8_2 : P (24*q+7)) (k9_1 : P (24*q+9)) (k10_1 : P (12*q+6)) (k10_2 : P (12*q+9)) (k11_1 : P (5)) (k12_1 : P (18*q+10)) (k12_2 : P (3)) (k13_1 : P (2)) (k13_2 : P (12*q+7)) (k14_0 : P (20*q+10)) (k14_1 : P (8*q+2)) (k14_2 : P (20*q+12)) (k15_0 : P (10*q+2)) (k15_1 : P (4)) (k15_2 : P (14*q+6)) (k16_1 : P (12*q+4)) (k16_2 : P (6*q+5)) (k17_0 : P (12*q+2)) (k17_1 : P (16*q+8)) (k17_2 : P (20*q+14)) (k18_0 : P (4*q-2)) (k18_1 : P (4*q+4)) (k18_2 : P (16*q+10)) (k19_0 : P (6*q+2)) (k19_1 : P (4*q+2)) (k19_2 : P (14*q+8)) (k20_0 : P (4*q)) (k20_1 : P (12*q+8)) (k20_2 : P (8*q+4)) (k21_0 : P (6*q+4)) (k21_1 : P (24*q+8)) (k21_2 : P (18*q+12)) (k22_0 : P (10*q+4)) (k22_1 : P (24*q+10)) (k22_2 : P (14*q+10)) (k23_1 : P (6*q+7)) (k24_2 : P (6*q+1)) (k25_2 : P (18*q+9)) (k30_1 : P (24*q+12)) (k31_0 : P (18*q+13)) (k32_1 : P (24*q+13)) (k33_0 : P (6*q+3)) (k34_1 : P (24*q+14)) (k35_0 : P (18*q+5)) (k36_1 : P (24*q+15)) (k37_0 : P (18*q+7)) (k38_1 : P (24*q+16)) (k39_0 : P (6*q+9)) (k40_1 : P (24*q+17)) (k41_0 : P (18*q+11))
    (x : ℕ) (hx : dom (24*q+12) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 8) ∨ (8 ≤ x ∧ x < 4*q-5) ∨ (4*q-5 ≤ x ∧ x < 4*q+6) ∨ (4*q+6 ≤ x ∧ x < 6*q) ∨ (6*q ≤ x ∧ x < 6*q+11) ∨ (6*q+11 ≤ x ∧ x < 8*q+1) ∨ (8*q+1 ≤ x ∧ x < 8*q+6) ∨ (8*q+6 ≤ x ∧ x < 10*q+1) ∨ (10*q+1 ≤ x ∧ x < 10*q+6) ∨ (10*q+6 ≤ x ∧ x < 12*q+1) ∨ (12*q+1 ≤ x ∧ x < 12*q+11) ∨ (12*q+11 ≤ x ∧ x < 14*q+5) ∨ (14*q+5 ≤ x ∧ x < 14*q+12) ∨ (14*q+12 ≤ x ∧ x < 16*q+7) ∨ (16*q+7 ≤ x ∧ x < 16*q+12) ∨ (16*q+12 ≤ x ∧ x < 18*q+4) ∨ (18*q+4 ≤ x ∧ x < 18*q+15) ∨ (18*q+15 ≤ x ∧ x < 20*q+9) ∨ (20*q+9 ≤ x ∧ x < 20*q+18) ∨ (20*q+18 ≤ x ∧ x < 24*q+5) ∨ (24*q+5 ≤ x ∧ x < 24*q+11) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 by omega) with e | e | e | e | e | e
      · exact cst k13_1 (by omega)
      · exact cst k12_2 (by omega)
      · exact cst k15_1 (by omega)
      · exact cst k11_1 (by omega)
      · exact cst (h0_0 (0) (by omega)) (by omega)
      · exact cst (h7_2 (3*q-4) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h3_1 ((x-(8))/4) (by omega)) (by omega)
      · exact cst (h7_2 (((6*q-1)-x)/2) (by omega)) (by omega)
      · exact cst (h0_0 ((x-(6))/4) (by omega)) (by omega)
      · exact cst (h7_2 (((6*q-1)-x)/2) (by omega)) (by omega)
    · rcases (show x = 4*q-5 ∨ x = 4*q-4 ∨ x = 4*q-3 ∨ x = 4*q-2 ∨ x = 4*q-1 ∨ x = 4*q ∨ x = 4*q+1 ∨ x = 4*q+2 ∨ x = 4*q+3 ∨ x = 4*q+4 ∨ x = 4*q+5 by omega) with e | e | e | e | e | e | e | e | e | e | e
      · exact cst (h7_2 (q+2) (by omega)) (by omega)
      · exact cst (h3_1 (q-3) (by omega)) (by omega)
      · exact cst (h7_2 (q+1) (by omega)) (by omega)
      · exact cst k18_0 (by omega)
      · exact cst (h7_2 (q) (by omega)) (by omega)
      · exact cst k20_0 (by omega)
      · exact cst (h7_2 (q-1) (by omega)) (by omega)
      · exact cst k19_1 (by omega)
      · exact cst (h7_2 (q-2) (by omega)) (by omega)
      · exact cst k18_1 (by omega)
      · exact cst (h7_2 (q-3) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h0_1 (((6*q)-x)/2) (by omega)) (by omega)
      · exact cst (h7_2 (((6*q-1)-x)/2) (by omega)) (by omega)
      · exact cst (h0_1 (((6*q)-x)/2) (by omega)) (by omega)
      · exact cst (h7_2 (((6*q-1)-x)/2) (by omega)) (by omega)
    · rcases (show x = 6*q ∨ x = 6*q+1 ∨ x = 6*q+2 ∨ x = 6*q+3 ∨ x = 6*q+4 ∨ x = 6*q+5 ∨ x = 6*q+6 ∨ x = 6*q+7 ∨ x = 6*q+8 ∨ x = 6*q+9 ∨ x = 6*q+10 by omega) with e | e | e | e | e | e | e | e | e | e | e
      · exact cst (h0_1 (0) (by omega)) (by omega)
      · exact cst k24_2 (by omega)
      · exact cst k19_0 (by omega)
      · exact cst k33_0 (by omega)
      · exact cst k21_0 (by omega)
      · exact cst k16_2 (by omega)
      · exact cst (h1_1 (0) (by omega)) (by omega)
      · exact cst k23_1 (by omega)
      · exact cst (h1_1 (1) (by omega)) (by omega)
      · exact cst k39_0 (by omega)
      · exact cst (h1_1 (2) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_1 ((x-(6*q+6))/2) (by omega)) (by omega)
      · exact cst (h6_2 ((x-(6*q+11))/2) (by omega)) (by omega)
      · exact cst (h1_1 ((x-(6*q+6))/2) (by omega)) (by omega)
      · exact cst (h6_2 ((x-(6*q+11))/2) (by omega)) (by omega)
    · rcases (show x = 8*q+1 ∨ x = 8*q+2 ∨ x = 8*q+3 ∨ x = 8*q+4 ∨ x = 8*q+5 by omega) with e | e | e | e | e
      · exact cst (h6_2 (q-5) (by omega)) (by omega)
      · exact cst k14_1 (by omega)
      · exact cst (h6_2 (q-4) (by omega)) (by omega)
      · exact cst k20_2 (by omega)
      · exact cst (h6_2 (q-3) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h3_0 (((10*q)-x)/2) (by omega)) (by omega)
      · exact cst (h6_2 ((x-(6*q+11))/2) (by omega)) (by omega)
      · exact cst (h3_0 (((10*q)-x)/2) (by omega)) (by omega)
      · exact cst (h6_2 ((x-(6*q+11))/2) (by omega)) (by omega)
    · rcases (show x = 10*q+1 ∨ x = 10*q+2 ∨ x = 10*q+3 ∨ x = 10*q+4 ∨ x = 10*q+5 by omega) with e | e | e | e | e
      · exact cst (h6_2 (2*q-5) (by omega)) (by omega)
      · exact cst k15_0 (by omega)
      · exact cst (h6_2 (2*q-4) (by omega)) (by omega)
      · exact cst k22_0 (by omega)
      · exact cst (h6_2 (2*q-3) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h2_1 ((x-(10*q+6))/2) (by omega)) (by omega)
      · exact cst (h6_2 ((x-(6*q+11))/2) (by omega)) (by omega)
      · exact cst (h2_1 ((x-(10*q+6))/2) (by omega)) (by omega)
      · exact cst (h6_2 ((x-(6*q+11))/2) (by omega)) (by omega)
    · rcases (show x = 12*q+1 ∨ x = 12*q+2 ∨ x = 12*q+3 ∨ x = 12*q+4 ∨ x = 12*q+5 ∨ x = 12*q+6 ∨ x = 12*q+7 ∨ x = 12*q+8 ∨ x = 12*q+9 ∨ x = 12*q+10 by omega) with e | e | e | e | e | e | e | e | e | e
      · exact cst (h6_2 (3*q-5) (by omega)) (by omega)
      · exact cst k17_0 (by omega)
      · exact cst (h6_2 (3*q-4) (by omega)) (by omega)
      · exact cst k16_1 (by omega)
      · exact cst (h6_2 (3*q-3) (by omega)) (by omega)
      · exact cst k10_1 (by omega)
      · exact cst k13_2 (by omega)
      · exact cst k20_1 (by omega)
      · exact cst k10_2 (by omega)
      · exact cst (h3_2 (q-3) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h3_2 (((14*q+4)-x)/2) (by omega)) (by omega)
      · exact cst (h4_2 (((18*q+3)-x)/2) (by omega)) (by omega)
      · exact cst (h3_2 (((14*q+4)-x)/2) (by omega)) (by omega)
      · exact cst (h4_2 (((18*q+3)-x)/2) (by omega)) (by omega)
    · rcases (show x = 14*q+5 ∨ x = 14*q+6 ∨ x = 14*q+7 ∨ x = 14*q+8 ∨ x = 14*q+9 ∨ x = 14*q+10 ∨ x = 14*q+11 by omega) with e | e | e | e | e | e | e
      · exact cst (h4_2 (2*q-1) (by omega)) (by omega)
      · exact cst k15_2 (by omega)
      · exact cst (h4_2 (2*q-2) (by omega)) (by omega)
      · exact cst k19_2 (by omega)
      · exact cst (h4_2 (2*q-3) (by omega)) (by omega)
      · exact cst k22_2 (by omega)
      · exact cst (h4_2 (2*q-4) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h2_2 ((x-(14*q+12))/2) (by omega)) (by omega)
      · exact cst (h4_2 (((18*q+3)-x)/2) (by omega)) (by omega)
      · exact cst (h2_2 ((x-(14*q+12))/2) (by omega)) (by omega)
      · exact cst (h4_2 (((18*q+3)-x)/2) (by omega)) (by omega)
    · rcases (show x = 16*q+7 ∨ x = 16*q+8 ∨ x = 16*q+9 ∨ x = 16*q+10 ∨ x = 16*q+11 by omega) with e | e | e | e | e
      · exact cst (h4_2 (q-2) (by omega)) (by omega)
      · exact cst k17_1 (by omega)
      · exact cst (h4_2 (q-3) (by omega)) (by omega)
      · exact cst k18_2 (by omega)
      · exact cst (h4_2 (q-4) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h0_2 (((18*q+6)-x)/2) (by omega)) (by omega)
      · exact cst (h4_2 (((18*q+3)-x)/2) (by omega)) (by omega)
      · exact cst (h0_2 (((18*q+6)-x)/2) (by omega)) (by omega)
      · exact cst (h4_2 (((18*q+3)-x)/2) (by omega)) (by omega)
    · rcases (show x = 18*q+4 ∨ x = 18*q+5 ∨ x = 18*q+6 ∨ x = 18*q+7 ∨ x = 18*q+8 ∨ x = 18*q+9 ∨ x = 18*q+10 ∨ x = 18*q+11 ∨ x = 18*q+12 ∨ x = 18*q+13 ∨ x = 18*q+14 by omega) with e | e | e | e | e | e | e | e | e | e | e
      · exact cst (h0_2 (1) (by omega)) (by omega)
      · exact cst k35_0 (by omega)
      · exact cst (h0_2 (0) (by omega)) (by omega)
      · exact cst k37_0 (by omega)
      · exact cst k8_1 (by omega)
      · exact cst k25_2 (by omega)
      · exact cst k12_1 (by omega)
      · exact cst k41_0 (by omega)
      · exact cst k21_2 (by omega)
      · exact cst k31_0 (by omega)
      · exact cst (h1_2 (0) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_2 ((x-(18*q+14))/2) (by omega)) (by omega)
      · exact cst (h5_2 ((x-(18*q+15))/2) (by omega)) (by omega)
      · exact cst (h1_2 ((x-(18*q+14))/2) (by omega)) (by omega)
      · exact cst (h5_2 ((x-(18*q+15))/2) (by omega)) (by omega)
    · rcases (show x = 20*q+9 ∨ x = 20*q+10 ∨ x = 20*q+11 ∨ x = 20*q+12 ∨ x = 20*q+13 ∨ x = 20*q+14 ∨ x = 20*q+15 ∨ x = 20*q+16 ∨ x = 20*q+17 by omega) with e | e | e | e | e | e | e | e | e
      · exact cst (h5_2 (q-3) (by omega)) (by omega)
      · exact cst k14_0 (by omega)
      · exact cst (h5_2 (q-2) (by omega)) (by omega)
      · exact cst k14_2 (by omega)
      · exact cst (h5_2 (q-1) (by omega)) (by omega)
      · exact cst k17_2 (by omega)
      · exact cst (h5_2 (q) (by omega)) (by omega)
      · exact cst (h1_0 (q-3) (by omega)) (by omega)
      · exact cst (h5_2 (q+1) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_0 (((24*q+4)-x)/4) (by omega)) (by omega)
      · exact cst (h5_2 ((x-(18*q+15))/2) (by omega)) (by omega)
      · exact cst (h2_0 (((24*q+6)-x)/4) (by omega)) (by omega)
      · exact cst (h5_2 ((x-(18*q+15))/2) (by omega)) (by omega)
    · rcases (show x = 24*q+5 ∨ x = 24*q+6 ∨ x = 24*q+7 ∨ x = 24*q+8 ∨ x = 24*q+9 ∨ x = 24*q+10 by omega) with e | e | e | e | e | e
      · exact cst (h5_2 (3*q-5) (by omega)) (by omega)
      · exact cst (h2_0 (0) (by omega)) (by omega)
      · exact cst k8_2 (by omega)
      · exact cst k21_1 (by omega)
      · exact cst k9_1 (by omega)
      · exact cst k22_1 (by omega)
  · rcases (show x = 24*q+12 ∨ x = 24*q+13 ∨ x = 24*q+14 ∨ x = 24*q+15 ∨ x = 24*q+16 ∨ x = 24*q+17 by omega) with e | e | e | e | e | e
    · exact cst k30_1 (by omega)
    · exact cst k32_1 (by omega)
    · exact cst k34_1 (by omega)
    · exact cst k36_1 (by omega)
    · exact cst k38_1 (by omega)
    · exact cst k40_1 (by omega)

lemma facts1 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (hx : dom (24*q+12) x) : FF (24*q+12) (ph q) (D q) 1 x :=
  cov1 q hq (fun x => FF (24*q+12) (ph q) (D q) 1 x)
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
    (f8 q (by omega)).2.1
    (f8 q (by omega)).2.2
    (f9 q (by omega)).2.1
    (f10 q (by omega)).2.1
    (f10 q (by omega)).2.2
    (f11 q (by omega)).2.1
    (f12 q (by omega)).2.1
    (f12 q (by omega)).2.2
    (f13 q (by omega)).2.1
    (f13 q (by omega)).2.2
    (f14 q (by omega)).1
    (f14 q (by omega)).2.1
    (f14 q (by omega)).2.2
    (f15 q (by omega)).1
    (f15 q (by omega)).2.1
    (f15 q (by omega)).2.2
    (f16 q (by omega)).2.1
    (f16 q (by omega)).2.2
    (f17 q (by omega)).1
    (f17 q (by omega)).2.1
    (f17 q (by omega)).2.2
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
    (f23 q (by omega)).2.1
    (f24 q (by omega)).2.2
    (f25 q (by omega)).2.2
    (f30 q (by omega)).2
    (f31 q (by omega)).1
    (f32 q (by omega)).2
    (f33 q (by omega)).1
    (f34 q (by omega)).2
    (f35 q (by omega)).1
    (f36 q (by omega)).2
    (f37 q (by omega)).1
    (f38 q (by omega)).2
    (f39 q (by omega)).1
    (f40 q (by omega)).2
    (f41 q (by omega)).1
    x hx

end C6.B
end

section
open Equiv
namespace C6.B
open C7

set_option maxHeartbeats 4000000 in
theorem conn1 (q : ℕ) (hq : 7 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q+12) x → R x (ph q 1 x)) :
    ∀ y, dom (24*q+12) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < q-2 → R (6 + 4*j) (6*q+6 + 2*j) := by
    intro j hj
    exact cst (st (6 + 4*j) (by unfold dom; omega)) rfl (l0 q (by omega) (j) hj).1
  have e0_1 : ∀ j, j < q-2 → R (6*q - 2*j) (24*q+6 - 4*j) := by
    intro j hj
    exact cst (st (6*q - 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < q-2 → R (18*q+6 - 2*j) (18*q+12 + 2*j) := by
    intro j hj
    exact cst (st (18*q+6 - 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < q-2 → R (24*q+4 - 4*j) (6*q-2 - 2*j) := by
    intro j hj
    exact cst (st (24*q+4 - 4*j) (by unfold dom; omega)) rfl (l1 q (by omega) (j) hj).1
  have e1_1 : ∀ j, j < q-2 → R (6*q+6 + 2*j) (8 + 4*j) := by
    intro j hj
    exact cst (st (6*q+6 + 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < q-2 → R (18*q+14 + 2*j) (18*q+6 - 2*j) := by
    intro j hj
    exact cst (st (18*q+14 + 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < q-2 → R (24*q+6 - 4*j) (10*q - 2*j) := by
    intro j hj
    exact cst (st (24*q+6 - 4*j) (by unfold dom; omega)) rfl (l2 q (by omega) (j) hj).1
  have e2_1 : ∀ j, j < q-2 → R (10*q+6 + 2*j) (6 + 4*j) := by
    intro j hj
    exact cst (st (10*q+6 + 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < q-2 → R (14*q+12 + 2*j) (14*q+6 - 2*j) := by
    intro j hj
    exact cst (st (14*q+12 + 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < q-2 → R (10*q - 2*j) (10*q+8 + 2*j) := by
    intro j hj
    exact cst (st (10*q - 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) (j) hj).1
  have e3_1 : ∀ j, j < q-2 → R (8 + 4*j) (14*q+12 + 2*j) := by
    intro j hj
    exact cst (st (8 + 4*j) (by unfold dom; omega)) rfl (l3 q (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < q-2 → R (14*q+4 - 2*j) (24*q+4 - 4*j) := by
    intro j hj
    exact cst (st (14*q+4 - 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) (j) hj).2.2
  have e4_2 : ∀ j, j < 3*q-3 → R (18*q+3 - 2*j) (18*q+15 + 2*j) := by
    intro j hj
    exact cst (st (18*q+3 - 2*j) (by unfold dom; omega)) rfl (l4 q (by omega) (j) hj).2.2
  have e5_2 : ∀ j, j < 3*q-4 → R (18*q+15 + 2*j) (18*q+1 - 2*j) := by
    intro j hj
    exact cst (st (18*q+15 + 2*j) (by unfold dom; omega)) rfl (l5 q (by omega) (j) hj).2.2
  have e6_2 : ∀ j, j < 3*q-2 → R (6*q+11 + 2*j) (6*q-1 - 2*j) := by
    intro j hj
    exact cst (st (6*q+11 + 2*j) (by unfold dom; omega)) rfl (l6 q (by omega) (j) hj).2.2
  have e7_2 : ∀ j, j < 3*q-3 → R (6*q-1 - 2*j) (6*q+13 + 2*j) := by
    intro j hj
    exact cst (st (6*q-1 - 2*j) (by unfold dom; omega)) rfl (l7 q (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 1 < q-3 → R (6 + 4*(j+1)) (6 + 4*(j+2)) := by
    intro j hj
    have w0 : R (6 + 4*(j+1)) (6*q+6 + 2*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+6 + 2*(j+1)) (8 + 4*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (8 + 4*(j+1)) (14*q+12 + 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (14*q+12 + 2*(j+1)) (14*q+6 - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (14*q+6 - 2*(j+1)) (24*q+4 - 4*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (24*q+4 - 4*(j+0)) (6*q-2 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (6*q-2 - 2*(j+0)) (24*q+6 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (24*q+6 - 4*(j+1)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (10*q - 2*(j+1)) (10*q+8 + 2*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (10*q+8 + 2*(j+1)) (6 + 4*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_0_0 : ∀ j, j + 1 ≤ q-3+0 → R (6 + 4*(1)) (6 + 4*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 0 < q-3 → R (6*q - 2*(j+0)) (6*q - 2*(j+1)) := by
    intro j hj
    have w0 : R (6*q - 2*(j+0)) (24*q+6 - 4*(j+0)) := cst (e0_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (24*q+6 - 4*(j+0)) (10*q - 2*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (10*q - 2*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (10*q+8 + 2*(j+0)) (6 + 4*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (6 + 4*(j+1)) (6*q+6 + 2*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (6*q+6 + 2*(j+1)) (8 + 4*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (8 + 4*(j+1)) (14*q+12 + 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (14*q+12 + 2*(j+1)) (14*q+6 - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (14*q+6 - 2*(j+1)) (24*q+4 - 4*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (24*q+4 - 4*(j+0)) (6*q-2 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_1_0 : ∀ j, j + 0 ≤ q-3+0 → R (6*q - 2*(0)) (6*q - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < q-2 → R (18*q+6 - 2*(j+1)) (18*q+6 - 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q+6 - 2*(j+1)) (18*q+12 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+12 + 2*(j+1)) (18*q+6 - 2*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ q-2+0 → R (18*q+6 - 2*(0)) (18*q+6 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < q-4 → R (24*q+4 - 4*(j+0)) (24*q+4 - 4*(j+1)) := by
    intro j hj
    have w0 : R (24*q+4 - 4*(j+0)) (6*q-2 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q-2 - 2*(j+0)) (24*q+6 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q+6 - 4*(j+1)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (10*q - 2*(j+1)) (10*q+8 + 2*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (10*q+8 + 2*(j+1)) (6 + 4*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (6 + 4*(j+2)) (6*q+6 + 2*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (6*q+6 + 2*(j+2)) (8 + 4*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (8 + 4*(j+2)) (14*q+12 + 2*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (14*q+12 + 2*(j+2)) (14*q+6 - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (14*q+6 - 2*(j+2)) (24*q+4 - 4*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ q-4+0 → R (24*q+4 - 4*(0)) (24*q+4 - 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 1 < q-3 → R (6*q+6 + 2*(j+1)) (6*q+6 + 2*(j+2)) := by
    intro j hj
    have w0 : R (6*q+6 + 2*(j+1)) (8 + 4*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (8 + 4*(j+1)) (14*q+12 + 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (14*q+12 + 2*(j+1)) (14*q+6 - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (14*q+6 - 2*(j+1)) (24*q+4 - 4*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (24*q+4 - 4*(j+0)) (6*q-2 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (6*q-2 - 2*(j+0)) (24*q+6 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (24*q+6 - 4*(j+1)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (10*q - 2*(j+1)) (10*q+8 + 2*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (10*q+8 + 2*(j+1)) (6 + 4*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (6 + 4*(j+2)) (6*q+6 + 2*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_1_0 : ∀ j, j + 1 ≤ q-3+0 → R (6*q+6 + 2*(1)) (6*q+6 + 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < q-2 → R (18*q+14 + 2*(j+1)) (18*q+14 + 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q+14 + 2*(j+1)) (18*q+6 - 2*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+6 - 2*(j+1)) (18*q+12 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ q-2+0 → R (18*q+14 + 2*(0)) (18*q+14 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < q-3 → R (24*q+6 - 4*(j+0)) (24*q+6 - 4*(j+1)) := by
    intro j hj
    have w0 : R (24*q+6 - 4*(j+0)) (10*q - 2*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (10*q - 2*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (10*q+8 + 2*(j+0)) (6 + 4*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6 + 4*(j+1)) (6*q+6 + 2*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (6*q+6 + 2*(j+1)) (8 + 4*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (8 + 4*(j+1)) (14*q+12 + 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (14*q+12 + 2*(j+1)) (14*q+6 - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (14*q+6 - 2*(j+1)) (24*q+4 - 4*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (24*q+4 - 4*(j+0)) (6*q-2 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (6*q-2 - 2*(j+0)) (24*q+6 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ q-3+0 → R (24*q+6 - 4*(0)) (24*q+6 - 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 1 < q-3 → R (10*q+6 + 2*(j+1)) (10*q+6 + 2*(j+2)) := by
    intro j hj
    have w0 : R (10*q+6 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6 + 4*(j+1)) (6*q+6 + 2*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+6 + 2*(j+1)) (8 + 4*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (8 + 4*(j+1)) (14*q+12 + 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (14*q+12 + 2*(j+1)) (14*q+6 - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (14*q+6 - 2*(j+1)) (24*q+4 - 4*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (24*q+4 - 4*(j+0)) (6*q-2 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (6*q-2 - 2*(j+0)) (24*q+6 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (24*q+6 - 4*(j+1)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (10*q - 2*(j+1)) (10*q+8 + 2*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_1_0 : ∀ j, j + 1 ≤ q-3+0 → R (10*q+6 + 2*(1)) (10*q+6 + 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 1 < q-3 → R (14*q+12 + 2*(j+1)) (14*q+12 + 2*(j+2)) := by
    intro j hj
    have w0 : R (14*q+12 + 2*(j+1)) (14*q+6 - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (14*q+6 - 2*(j+1)) (24*q+4 - 4*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (24*q+4 - 4*(j+0)) (6*q-2 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (6*q-2 - 2*(j+0)) (24*q+6 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (24*q+6 - 4*(j+1)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (10*q - 2*(j+1)) (10*q+8 + 2*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (10*q+8 + 2*(j+1)) (6 + 4*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (6 + 4*(j+2)) (6*q+6 + 2*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (6*q+6 + 2*(j+2)) (8 + 4*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (8 + 4*(j+2)) (14*q+12 + 2*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_2_0 : ∀ j, j + 1 ≤ q-3+0 → R (14*q+12 + 2*(1)) (14*q+12 + 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < q-3 → R (10*q - 2*(j+0)) (10*q - 2*(j+1)) := by
    intro j hj
    have w0 : R (10*q - 2*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (10*q+8 + 2*(j+0)) (6 + 4*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6 + 4*(j+1)) (6*q+6 + 2*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+6 + 2*(j+1)) (8 + 4*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (8 + 4*(j+1)) (14*q+12 + 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (14*q+12 + 2*(j+1)) (14*q+6 - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (14*q+6 - 2*(j+1)) (24*q+4 - 4*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (24*q+4 - 4*(j+0)) (6*q-2 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (6*q-2 - 2*(j+0)) (24*q+6 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (24*q+6 - 4*(j+1)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ q-3+0 → R (10*q - 2*(0)) (10*q - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 1 < q-3 → R (8 + 4*(j+1)) (8 + 4*(j+2)) := by
    intro j hj
    have w0 : R (8 + 4*(j+1)) (14*q+12 + 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (14*q+12 + 2*(j+1)) (14*q+6 - 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (14*q+6 - 2*(j+1)) (24*q+4 - 4*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (24*q+4 - 4*(j+0)) (6*q-2 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (6*q-2 - 2*(j+0)) (24*q+6 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (24*q+6 - 4*(j+1)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (10*q - 2*(j+1)) (10*q+8 + 2*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (10*q+8 + 2*(j+1)) (6 + 4*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (6 + 4*(j+2)) (6*q+6 + 2*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (6*q+6 + 2*(j+2)) (8 + 4*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_1_0 : ∀ j, j + 1 ≤ q-3+0 → R (8 + 4*(1)) (8 + 4*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 0 < q-4 → R (14*q+4 - 2*(j+0)) (14*q+4 - 2*(j+1)) := by
    intro j hj
    have w0 : R (14*q+4 - 2*(j+0)) (24*q+4 - 4*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (24*q+4 - 4*(j+0)) (6*q-2 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (6*q-2 - 2*(j+0)) (24*q+6 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (24*q+6 - 4*(j+1)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (10*q - 2*(j+1)) (10*q+8 + 2*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (10*q+8 + 2*(j+1)) (6 + 4*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (6 + 4*(j+2)) (6*q+6 + 2*(j+2)) := cst (e0_0 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (6*q+6 + 2*(j+2)) (8 + 4*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (8 + 4*(j+2)) (14*q+12 + 2*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (14*q+12 + 2*(j+2)) (14*q+6 - 2*(j+2)) := cst (e2_2 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_2_0 : ∀ j, j + 0 ≤ q-4+0 → R (14*q+4 - 2*(0)) (14*q+4 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g4_2 : ∀ j, j + 0 < 3*q-4 → R (18*q+3 - 2*(j+0)) (18*q+3 - 2*(j+1)) := by
    intro j hj
    have w0 : R (18*q+3 - 2*(j+0)) (18*q+15 + 2*(j+0)) := cst (e4_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+15 + 2*(j+0)) (18*q+1 - 2*(j+0)) := cst (e5_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G4_2_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (18*q+3 - 2*(0)) (18*q+3 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g5_2 : ∀ j, j + 0 < 3*q-5 → R (18*q+15 + 2*(j+0)) (18*q+15 + 2*(j+1)) := by
    intro j hj
    have w0 : R (18*q+15 + 2*(j+0)) (18*q+1 - 2*(j+0)) := cst (e5_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+1 - 2*(j+0)) (18*q+15 + 2*(j+1)) := cst (e4_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G5_2_0 : ∀ j, j + 0 ≤ 3*q-5+0 → R (18*q+15 + 2*(0)) (18*q+15 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g6_2 : ∀ j, j + 0 < 3*q-3 → R (6*q+11 + 2*(j+0)) (6*q+11 + 2*(j+1)) := by
    intro j hj
    have w0 : R (6*q+11 + 2*(j+0)) (6*q-1 - 2*(j+0)) := cst (e6_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q-1 - 2*(j+0)) (6*q+13 + 2*(j+0)) := cst (e7_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G6_2_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (6*q+11 + 2*(0)) (6*q+11 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g7_2 : ∀ j, j + 0 < 3*q-4 → R (6*q-1 - 2*(j+0)) (6*q-1 - 2*(j+1)) := by
    intro j hj
    have w0 : R (6*q-1 - 2*(j+0)) (6*q+13 + 2*(j+0)) := cst (e7_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+13 + 2*(j+0)) (6*q-1 - 2*(j+1)) := cst (e6_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G7_2_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (6*q-1 - 2*(0)) (6*q-1 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (12*q+9) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l13 q (by omega)).2.1 : R (2) (12*q+9))
  have n2 : R 2 (14*q+10) := tr n0 (hR.symm (cst (st (14*q+10) (by unfold dom; omega)) rfl (l22 q (by omega)).2.2 : R (14*q+10) (2)))
  have n3 : R 2 (12*q+6) := tr n1 (cst (st (12*q+9) (by unfold dom; omega)) rfl (l10 q (by omega)).2.2 : R (12*q+9) (12*q+6))
  have n4 : R 2 (4) := tr n2 (hR.symm (cst (st (4) (by unfold dom; omega)) rfl (l15 q (by omega)).2.1 : R (4) (14*q+10)))
  have n5 : R 2 (3) := tr n3 (cst (st (12*q+6) (by unfold dom; omega)) rfl (l10 q (by omega)).2.1 : R (12*q+6) (3))
  have n6 : R 2 (18*q+12) := tr n4 (hR.symm (cst (st (18*q+12) (by unfold dom; omega)) rfl (l21 q (by omega)).2.2 : R (18*q+12) (4)))
  have n7 : R 2 (6*q+2) := tr n5 (cst (st (3) (by unfold dom; omega)) rfl (l12 q (by omega)).2.2 : R (3) (6*q+2))
  have n8 : R 2 (18*q+6) := tr n6 (hR.symm (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (18*q+6) (18*q+12)))
  have n9 : R 2 (10*q+4) := tr n7 (cst (st (6*q+2) (by unfold dom; omega)) rfl (l19 q (by omega)).1 : R (6*q+2) (10*q+4))
  have n10 : R 2 (16*q+12) := tr n8 (cst (G0_2_0 (q-3) (by omega)) (by omega) (by omega) : R (18*q+6) (16*q+12))
  have n11 : R 2 (18*q+14) := tr n8 (hR.symm (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (18*q+14) (18*q+6)))
  have n12 : R 2 (10*q+2) := tr n9 (cst (st (10*q+4) (by unfold dom; omega)) rfl (l22 q (by omega)).1 : R (10*q+4) (10*q+2))
  have n13 : R 2 (20*q+8) := tr n10 (hR.symm (cst (e1_2 (q-3) (by omega)) (by omega) (by omega) : R (20*q+8) (16*q+12)))
  have n14 : R 2 (10*q+6) := tr n12 (cst (st (10*q+2) (by unfold dom; omega)) rfl (l15 q (by omega)).1 : R (10*q+2) (10*q+6))
  have n15 : R 2 (16*q+10) := tr n13 (hR.symm (cst (st (16*q+10) (by unfold dom; omega)) rfl (l18 q (by omega)).2.2 : R (16*q+10) (20*q+8)))
  have n16 : R 2 (6) := tr n14 (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (10*q+6) (6))
  have n17 : R 2 (20*q+12) := tr n15 (hR.symm (cst (st (20*q+12) (by unfold dom; omega)) rfl (l14 q (by omega)).2.2 : R (20*q+12) (16*q+10)))
  have n18 : R 2 (6*q+6) := tr n16 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (6) (6*q+6))
  have n19 : R 2 (12*q+8) := tr n17 (hR.symm (cst (st (12*q+8) (by unfold dom; omega)) rfl (l20 q (by omega)).2.1 : R (12*q+8) (20*q+12)))
  have n20 : R 2 (8) := tr n18 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (6*q+6) (8))
  have n21 : R 2 (6*q+5) := tr n19 (hR.symm (cst (st (6*q+5) (by unfold dom; omega)) rfl (l16 q (by omega)).2.2 : R (6*q+5) (12*q+8)))
  have n22 : R 2 (14*q+12) := tr n20 (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (8) (14*q+12))
  have n23 : R 2 (18*q+9) := tr n21 (hR.symm (cst (st (18*q+9) (by unfold dom; omega)) rfl (l25 q (by omega)).2.2 : R (18*q+9) (6*q+5)))
  have n24 : R 2 (14*q+6) := tr n22 (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (14*q+12) (14*q+6))
  have n25 : R 2 (12*q+4) := tr n23 (hR.symm (cst (st (12*q+4) (by unfold dom; omega)) rfl (l16 q (by omega)).2.1 : R (12*q+4) (18*q+9)))
  have n26 : R 2 (24*q+8) := tr n24 (cst (st (14*q+6) (by unfold dom; omega)) rfl (l15 q (by omega)).2.2 : R (14*q+6) (24*q+8))
  have n27 : R 2 (8*q+4) := tr n25 (hR.symm (cst (st (8*q+4) (by unfold dom; omega)) rfl (l20 q (by omega)).2.2 : R (8*q+4) (12*q+4)))
  have n28 : R 2 (18*q+8) := tr n26 (cst (st (24*q+8) (by unfold dom; omega)) rfl (l21 q (by omega)).2.1 : R (24*q+8) (18*q+8))
  have n29 : R 2 (20*q+14) := tr n27 (hR.symm (cst (st (20*q+14) (by unfold dom; omega)) rfl (l17 q (by omega)).2.2 : R (20*q+14) (8*q+4)))
  have n30 : R 2 (18*q+3) := tr n28 (cst (st (18*q+8) (by unfold dom; omega)) rfl (l8 q (by omega)).2.1 : R (18*q+8) (18*q+3))
  have n31 : R 2 (4*q+4) := tr n29 (hR.symm (cst (st (4*q+4) (by unfold dom; omega)) rfl (l18 q (by omega)).2.1 : R (4*q+4) (20*q+14)))
  have n32 : R 2 (12*q+11) := tr n30 (cst (G4_2_0 (3*q-4) (by omega)) (by omega) (by omega) : R (18*q+3) (12*q+11))
  have n33 : R 2 (18*q+15) := tr n30 (cst (e4_2 (0) (by omega)) (by omega) (by omega) : R (18*q+3) (18*q+15))
  have n34 : R 2 (20*q+16) := tr n31 (hR.symm (cst (e1_0 (q-3) (by omega)) (by omega) (by omega) : R (20*q+16) (4*q+4)))
  have n35 : R 2 (24*q+7) := tr n32 (cst (e4_2 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q+11) (24*q+7))
  have n36 : R 2 (12*q+10) := tr n34 (hR.symm (cst (e3_2 (q-3) (by omega)) (by omega) (by omega) : R (12*q+10) (20*q+16)))
  have n37 : R 2 (6*q+4) := tr n35 (cst (st (24*q+7) (by unfold dom; omega)) rfl (l8 q (by omega)).2.2 : R (24*q+7) (6*q+4))
  have n38 : R 2 (16*q+8) := tr n36 (hR.symm (cst (st (16*q+8) (by unfold dom; omega)) rfl (l17 q (by omega)).2.1 : R (16*q+8) (12*q+10)))
  have n39 : R 2 (6*q) := tr n37 (cst (st (6*q+4) (by unfold dom; omega)) rfl (l21 q (by omega)).1 : R (6*q+4) (6*q))
  have n40 : R 2 (4*q) := tr n38 (hR.symm (cst (st (4*q) (by unfold dom; omega)) rfl (l20 q (by omega)).1 : R (4*q) (16*q+8)))
  have n41 : R 2 (4*q+6) := tr n39 (cst (G0_1_0 (q-3) (by omega)) (by omega) (by omega) : R (6*q) (4*q+6))
  have n42 : R 2 (24*q+6) := tr n39 (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (6*q) (24*q+6))
  have n43 : R 2 (20*q+10) := tr n40 (hR.symm (cst (st (20*q+10) (by unfold dom; omega)) rfl (l14 q (by omega)).1 : R (20*q+10) (4*q)))
  have n44 : R 2 (20*q+18) := tr n41 (cst (e0_1 (q-3) (by omega)) (by omega) (by omega) : R (4*q+6) (20*q+18))
  have n45 : R 2 (20*q+20) := tr n41 (hR.symm (cst (e1_0 (q-4) (by omega)) (by omega) (by omega) : R (20*q+20) (4*q+6)))
  have n46 : R 2 (10*q) := tr n42 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (24*q+6) (10*q))
  have n47 : R 2 (14*q+8) := tr n43 (hR.symm (cst (st (14*q+8) (by unfold dom; omega)) rfl (l19 q (by omega)).2.2 : R (14*q+8) (20*q+10)))
  have n48 : R 2 (8*q+6) := tr n44 (cst (e2_0 (q-3) (by omega)) (by omega) (by omega) : R (20*q+18) (8*q+6))
  have n49 : R 2 (24*q+4) := tr n45 (hR.symm (cst (G1_0_0 (q-4) (by omega)) (by omega) (by omega) : R (24*q+4) (20*q+20)))
  have n50 : R 2 (10*q+8) := tr n46 (cst (e3_0 (0) (by omega)) (by omega) (by omega) : R (10*q) (10*q+8))
  have n51 : R 2 (24*q+10) := tr n47 (hR.symm (cst (st (24*q+10) (by unfold dom; omega)) rfl (l22 q (by omega)).2.1 : R (24*q+10) (14*q+8)))
  have n52 : R 2 (12*q+2) := tr n48 (cst (e3_0 (q-3) (by omega)) (by omega) (by omega) : R (8*q+6) (12*q+2))
  have n53 : R 2 (14*q+4) := tr n49 (hR.symm (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (14*q+4) (24*q+4)))
  have n54 : R 2 (10) := tr n50 (cst (e2_1 (1) (by omega)) (by omega) (by omega) : R (10*q+8) (10))
  have n55 : R 2 (12*q+7) := tr n51 (hR.symm (cst (st (12*q+7) (by unfold dom; omega)) rfl (l13 q (by omega)).2.2 : R (12*q+7) (24*q+10)))
  have n56 : R 2 (4*q-2) := tr n52 (cst (st (12*q+2) (by unfold dom; omega)) rfl (l17 q (by omega)).1 : R (12*q+2) (4*q-2))
  have n57 : R 2 (14*q+14) := tr n53 (hR.symm (cst (e2_2 (1) (by omega)) (by omega) (by omega) : R (14*q+14) (14*q+4)))
  have n58 : R 2 (6*q+8) := tr n54 (cst (e0_0 (1) (by omega)) (by omega) (by omega) : R (10) (6*q+8))
  have n59 : R 2 (24*q+9) := tr n55 (hR.symm (cst (st (24*q+9) (by unfold dom; omega)) rfl (l9 q (by omega)).2.1 : R (24*q+9) (12*q+7)))
  have n60 : R 2 (8*q+2) := tr n56 (cst (st (4*q-2) (by unfold dom; omega)) rfl (l18 q (by omega)).1 : R (4*q-2) (8*q+2))
  have n61 : R 2 (12) := tr n57 (hR.symm (cst (e3_1 (1) (by omega)) (by omega) (by omega) : R (12) (14*q+14)))
  have n62 : R 2 (5) := tr n59 (hR.symm (cst (st (5) (by unfold dom; omega)) rfl (l11 q (by omega)).2.1 : R (5) (24*q+9)))
  have n63 : R 2 (4*q+2) := tr n60 (cst (st (8*q+2) (by unfold dom; omega)) rfl (l14 q (by omega)).2.1 : R (8*q+2) (4*q+2))
  have n64 : R 2 (12*q+5) := tr n62 (hR.symm (cst (e6_2 (3*q-3) (by omega)) (by omega) (by omega) : R (12*q+5) (5)))
  have n65 : R 2 (18*q+10) := tr n63 (cst (st (4*q+2) (by unfold dom; omega)) rfl (l19 q (by omega)).2.1 : R (4*q+2) (18*q+10))
  have n66 : R 2 (6*q+11) := tr n64 (hR.symm (cst (G6_2_0 (3*q-3) (by omega)) (by omega) (by omega) : R (6*q+11) (12*q+5)))
  have n67 : R 2 (18*q+13) := tr n65 (cst (st (18*q+10) (by unfold dom; omega)) rfl (l12 q (by omega)).2.1 : R (18*q+10) (18*q+13))
  have n68 : R 2 (6*q+1) := tr n66 (hR.symm (cst (st (6*q+1) (by unfold dom; omega)) rfl (l24 q (by omega)).2.2 : R (6*q+1) (6*q+11)))
  have n69 : R 2 (6*q-1) := tr n66 (cst (e6_2 (0) (by omega)) (by omega) (by omega) : R (6*q+11) (6*q-1))
  have n70 : R 2 (24*q+12) := tr n67 (cst (st (18*q+13) (by unfold dom; omega)) rfl (l31 q (by omega)).1 : R (18*q+13) (24*q+12))
  have n71 : R 2 (24*q+17) := tr n68 (hR.symm (cst (st (24*q+17) (by unfold dom; omega)) rfl (l40 q (by omega)).2 : R (24*q+17) (6*q+1)))
  have n72 : R 2 (6*q+3) := tr n70 (cst (st (24*q+12) (by unfold dom; omega)) rfl (l30 q (by omega)).2 : R (24*q+12) (6*q+3))
  have n73 : R 2 (18*q+11) := tr n71 (hR.symm (cst (st (18*q+11) (by unfold dom; omega)) rfl (l41 q (by omega)).1 : R (18*q+11) (24*q+17)))
  have n74 : R 2 (24*q+13) := tr n72 (cst (st (6*q+3) (by unfold dom; omega)) rfl (l33 q (by omega)).1 : R (6*q+3) (24*q+13))
  have n75 : R 2 (24*q+16) := tr n73 (hR.symm (cst (st (24*q+16) (by unfold dom; omega)) rfl (l38 q (by omega)).2 : R (24*q+16) (18*q+11)))
  have n76 : R 2 (18*q+5) := tr n74 (cst (st (24*q+13) (by unfold dom; omega)) rfl (l32 q (by omega)).2 : R (24*q+13) (18*q+5))
  have n77 : R 2 (6*q+9) := tr n75 (hR.symm (cst (st (6*q+9) (by unfold dom; omega)) rfl (l39 q (by omega)).1 : R (6*q+9) (24*q+16)))
  have n78 : R 2 (24*q+14) := tr n76 (cst (st (18*q+5) (by unfold dom; omega)) rfl (l35 q (by omega)).1 : R (18*q+5) (24*q+14))
  have n79 : R 2 (24*q+15) := tr n77 (hR.symm (cst (st (24*q+15) (by unfold dom; omega)) rfl (l36 q (by omega)).2 : R (24*q+15) (6*q+9)))
  have n80 : R 2 (6*q+7) := tr n78 (cst (st (24*q+14) (by unfold dom; omega)) rfl (l34 q (by omega)).2 : R (24*q+14) (6*q+7))
  have n81 : R 2 (18*q+7) := tr n79 (hR.symm (cst (st (18*q+7) (by unfold dom; omega)) rfl (l37 q (by omega)).1 : R (18*q+7) (24*q+15)))
  have A0_0 : ∀ j, j < q-2 → R 2 (6 + 4*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ q-3) ∨ j = 0 by omega) with e | e
    · exact tr n54 (cst (G0_0_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n16 rfl (by omega)
  have A0_1 : ∀ j, j < q-2 → R 2 (6*q - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n39 (cst (G0_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_2 : ∀ j, j < q-2 → R 2 (18*q+6 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n8 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < q-2 → R 2 (24*q+4 - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) ∨ j = q-3 by omega) with e | e
    · exact tr n49 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n34 rfl (by omega)
  have A1_1 : ∀ j, j < q-2 → R 2 (6*q+6 + 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ q-3) ∨ j = 0 by omega) with e | e
    · exact tr n58 (cst (G1_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n18 rfl (by omega)
  have A1_2 : ∀ j, j < q-2 → R 2 (18*q+14 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n11 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < q-2 → R 2 (24*q+6 - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n42 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < q-2 → R 2 (10*q+6 + 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ q-3) ∨ j = 0 by omega) with e | e
    · exact tr n50 (cst (G2_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n14 rfl (by omega)
  have A2_2 : ∀ j, j < q-2 → R 2 (14*q+12 + 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ q-3) ∨ j = 0 by omega) with e | e
    · exact tr n57 (cst (G2_2_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n22 rfl (by omega)
  have A3_0 : ∀ j, j < q-2 → R 2 (10*q - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n46 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_1 : ∀ j, j < q-2 → R 2 (8 + 4*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ q-3) ∨ j = 0 by omega) with e | e
    · exact tr n61 (cst (G3_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n20 rfl (by omega)
  have A3_2 : ∀ j, j < q-2 → R 2 (14*q+4 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) ∨ j = q-3 by omega) with e | e
    · exact tr n53 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n36 rfl (by omega)
  have A4_2 : ∀ j, j < 3*q-3 → R 2 (18*q+3 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) by omega) with e
    · exact tr n30 (cst (G4_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A5_2 : ∀ j, j < 3*q-4 → R 2 (18*q+15 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n33 (cst (G5_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A6_2 : ∀ j, j < 3*q-2 → R 2 (6*q+11 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n66 (cst (G6_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A7_2 : ∀ j, j < 3*q-3 → R 2 (6*q-1 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) by omega) with e
    · exact tr n69 (cst (G7_2_0 (j-0) (by omega)) (by omega) (by omega))
  exact cov1 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2 A4_2 A5_2 A6_2 A7_2
    n28 n35 n59 n3 n1 n62 n65 n5 n0 n55 n43 n60 n17 n12 n4 n24 n25 n21 n52 n38 n29 n56 n31 n15 n7 n63 n47 n40 n19 n27 n37 n26 n6 n9 n51 n2 n80 n68 n23 n70 n67 n74 n72 n78 n76 n79 n81 n75 n77 n71 n73

end C6.B
end

section
open Equiv
namespace C6.B
open C7

lemma apx (q : ℕ) (hq : 7 ≤ q) : ∀ j < 6, ∀ p < 2, 2 ≤ D q j p ∧ D q j p + 2 ≤ 24*q+12 ∧ D q j p % 2 = 1 ∧
    ph q ((p + D q j p) % 2) (24*q+12 + j) = 24*q+12 - D q j p := by
  intro j hj p hp
  interval_cases j <;> interval_cases p
  · have e : D q 0 0 = 18*q+9 := by unfold D; simp
    rw [e, show (0 + (18*q+9)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l30 q (by omega)).2.trans (by omega)
  · have e : D q 0 1 = 18*q+13 := by unfold D; simp
    rw [e, show (1 + (18*q+13)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l31 q (by omega)).2.trans (by omega)
  · have e : D q 1 0 = 6*q+7 := by unfold D; simp
    rw [e, show (0 + (6*q+7)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l32 q (by omega)).2.trans (by omega)
  · have e : D q 1 1 = 6*q+3 := by unfold D; simp
    rw [e, show (1 + (6*q+3)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l33 q (by omega)).2.trans (by omega)
  · have e : D q 2 0 = 18*q+5 := by unfold D; simp
    rw [e, show (0 + (18*q+5)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l34 q (by omega)).2.trans (by omega)
  · have e : D q 2 1 = 18*q+5 := by unfold D; simp
    rw [e, show (1 + (18*q+5)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l35 q (by omega)).2.trans (by omega)
  · have e : D q 3 0 = 18*q+3 := by unfold D; simp
    rw [e, show (0 + (18*q+3)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l36 q (by omega)).2.trans (by omega)
  · have e : D q 3 1 = 18*q+7 := by unfold D; simp
    rw [e, show (1 + (18*q+7)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l37 q (by omega)).2.trans (by omega)
  · have e : D q 4 0 = 6*q+1 := by unfold D; simp
    rw [e, show (0 + (6*q+1)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l38 q (by omega)).2.trans (by omega)
  · have e : D q 4 1 = 6*q+9 := by unfold D; simp
    rw [e, show (1 + (6*q+9)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l39 q (by omega)).2.trans (by omega)
  · have e : D q 5 0 = 18*q+11 := by unfold D; simp
    rw [e, show (0 + (18*q+11)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l40 q (by omega)).2.trans (by omega)
  · have e : D q 5 1 = 18*q+11 := by unfold D; simp
    rw [e, show (1 + (18*q+11)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l41 q (by omega)).2.trans (by omega)

lemma sums (q : ℕ) (hq : 7 ≤ q) : ∀ j < 6, Nat.gcd (D q j 0 + D q j 1) (24*q+12) = 2 := by
  intro j hj
  interval_cases j
  · have e : D q 0 0 + D q 0 1 = 36*q+22 := by unfold D; simp; omega
    rw [e]; exact gcd_two 2 3 8 (by omega) (by omega) (by omega)
  · have e : D q 1 0 + D q 1 1 = 12*q+10 := by unfold D; simp; omega
    rw [e]; exact gcd_two 2 1 8 (by omega) (by omega) (by omega)
  · have e : D q 2 0 + D q 2 1 = 36*q+10 := by unfold D; simp; omega
    rw [e]; exact gcd_two 2 3 16 (by omega) (by omega) (by omega)
  · have e : D q 3 0 + D q 3 1 = 36*q+10 := by unfold D; simp; omega
    rw [e]; exact gcd_two 2 3 16 (by omega) (by omega) (by omega)
  · have e : D q 4 0 + D q 4 1 = 12*q+10 := by unfold D; simp; omega
    rw [e]; exact gcd_two 2 1 8 (by omega) (by omega) (by omega)
  · have e : D q 5 0 + D q 5 1 = 36*q+22 := by unfold D; simp; omega
    rw [e]; exact gcd_two 2 3 8 (by omega) (by omega) (by omega)

theorem bas (q : ℕ) (hq : 7 ≤ q) : Bas (24*q+12) (ph q) (D q) where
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

end C6.B
end

section
open Equiv
namespace C6.B
open C7

set_option maxHeartbeats 4000000 in
theorem connH0 (q : ℕ) (hq : 7 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q+12) x → x ≠ 24*q+14 → x ≠ 24*q+16 → x ≠ 24*q+17 → R x (ph q 0 x)) (a0 : R (24*q+14) (6*q+1)) (a1 : R (24*q+16) (6*q+7)) (a2 : R (24*q+17) (18*q+3)) :
    ∀ y, dom (24*q+12) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e4_0 : ∀ j, j < 3*q-3 → R (12 + 4*j) (6*q+9 + 2*j) := by
    intro j hj
    exact cst (st (12 + 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega) (j) hj).1
  have e4_1 : ∀ j, j < 3*q-3 → R (6*q-3 - 2*j) (24*q - 4*j) := by
    intro j hj
    exact cst (st (6*q-3 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega) (j) hj).2.1
  have e5_0 : ∀ j, j < 3*q-4 → R (24*q-2 - 4*j) (6*q-3 - 2*j) := by
    intro j hj
    exact cst (st (24*q-2 - 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l5 q (by omega) (j) hj).1
  have e5_1 : ∀ j, j < 3*q-4 → R (6*q+11 + 2*j) (14 + 4*j) := by
    intro j hj
    exact cst (st (6*q+11 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l5 q (by omega) (j) hj).2.1
  have e6_0 : ∀ j, j < 3*q-2 → R (24*q - 4*j) (18*q+1 - 2*j) := by
    intro j hj
    exact cst (st (24*q - 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega) (j) hj).1
  have e6_1 : ∀ j, j < 3*q-2 → R (18*q+13 + 2*j) (12 + 4*j) := by
    intro j hj
    exact cst (st (18*q+13 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega) (j) hj).2.1
  have e7_0 : ∀ j, j < 3*q-3 → R (14 + 4*j) (18*q+13 + 2*j) := by
    intro j hj
    exact cst (st (14 + 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega) (j) hj).1
  have e7_1 : ∀ j, j < 3*q-3 → R (18*q-1 - 2*j) (24*q-2 - 4*j) := by
    intro j hj
    exact cst (st (18*q-1 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega) (j) hj).2.1
  have g4_0 : ∀ j, j + 1 < 3*q-3 → R (12 + 4*(j+1)) (12 + 4*(j+0)) := by
    intro j hj
    have w0 : R (12 + 4*(j+1)) (6*q+9 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+9 + 2*(j+1)) (14 + 4*(j+0)) := cst (e5_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (14 + 4*(j+0)) (18*q+13 + 2*(j+0)) := cst (e7_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+13 + 2*(j+0)) (12 + 4*(j+0)) := cst (e6_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G4_0_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (12 + 4*(0)) (12 + 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g4_1 : ∀ j, j + 1 < 3*q-3 → R (6*q-3 - 2*(j+1)) (6*q-3 - 2*(j+0)) := by
    intro j hj
    have w0 : R (6*q-3 - 2*(j+1)) (24*q - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (24*q - 4*(j+1)) (18*q+1 - 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+1 - 2*(j+1)) (24*q-2 - 4*(j+0)) := cst (e7_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-2 - 4*(j+0)) (6*q-3 - 2*(j+0)) := cst (e5_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G4_1_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (6*q-3 - 2*(0)) (6*q-3 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g5_0 : ∀ j, j + 1 < 3*q-4 → R (24*q-2 - 4*(j+1)) (24*q-2 - 4*(j+0)) := by
    intro j hj
    have w0 : R (24*q-2 - 4*(j+1)) (6*q-3 - 2*(j+1)) := cst (e5_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6*q-3 - 2*(j+1)) (24*q - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q - 4*(j+1)) (18*q+1 - 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+1 - 2*(j+1)) (24*q-2 - 4*(j+0)) := cst (e7_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G5_0_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (24*q-2 - 4*(0)) (24*q-2 - 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g5_1 : ∀ j, j + 1 < 3*q-4 → R (6*q+11 + 2*(j+1)) (6*q+11 + 2*(j+0)) := by
    intro j hj
    have w0 : R (6*q+11 + 2*(j+1)) (14 + 4*(j+1)) := cst (e5_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (14 + 4*(j+1)) (18*q+13 + 2*(j+1)) := cst (e7_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+13 + 2*(j+1)) (12 + 4*(j+1)) := cst (e6_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (12 + 4*(j+1)) (6*q+9 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G5_1_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (6*q+11 + 2*(0)) (6*q+11 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g6_0 : ∀ j, j + 1 < 3*q-3 → R (24*q - 4*(j+1)) (24*q - 4*(j+0)) := by
    intro j hj
    have w0 : R (24*q - 4*(j+1)) (18*q+1 - 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+1 - 2*(j+1)) (24*q-2 - 4*(j+0)) := cst (e7_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-2 - 4*(j+0)) (6*q-3 - 2*(j+0)) := cst (e5_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (6*q-3 - 2*(j+0)) (24*q - 4*(j+0)) := cst (e4_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G6_0_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (24*q - 4*(0)) (24*q - 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g6_1 : ∀ j, j + 1 < 3*q-3 → R (18*q+13 + 2*(j+1)) (18*q+13 + 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q+13 + 2*(j+1)) (12 + 4*(j+1)) := cst (e6_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (12 + 4*(j+1)) (6*q+9 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+9 + 2*(j+1)) (14 + 4*(j+0)) := cst (e5_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (14 + 4*(j+0)) (18*q+13 + 2*(j+0)) := cst (e7_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G6_1_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (18*q+13 + 2*(0)) (18*q+13 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g7_0 : ∀ j, j + 1 < 3*q-3 → R (14 + 4*(j+1)) (14 + 4*(j+0)) := by
    intro j hj
    have w0 : R (14 + 4*(j+1)) (18*q+13 + 2*(j+1)) := cst (e7_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+13 + 2*(j+1)) (12 + 4*(j+1)) := cst (e6_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (12 + 4*(j+1)) (6*q+9 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+9 + 2*(j+1)) (14 + 4*(j+0)) := cst (e5_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G7_0_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (14 + 4*(0)) (14 + 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_0 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g7_1 : ∀ j, j + 1 < 3*q-4 → R (18*q-1 - 2*(j+1)) (18*q-1 - 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q-1 - 2*(j+1)) (24*q-2 - 4*(j+1)) := cst (e7_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-2 - 4*(j+1)) (6*q-3 - 2*(j+1)) := cst (e5_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6*q-3 - 2*(j+1)) (24*q - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (24*q - 4*(j+1)) (18*q+1 - 2*(j+1)) := cst (e6_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G7_1_0 : ∀ j, j + 1 ≤ 3*q-4+0 → R (18*q-1 - 2*(0)) (18*q-1 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_1 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (10) := tr n0 (cst (st (2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l26 q (by omega)).2.1 : R (2) (10))
  have n2 : R 2 (24*q+8) := tr n0 (hR.symm (cst (st (24*q+8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l28 q (by omega)).1 : R (24*q+8) (2)))
  have n3 : R 2 (18*q+11) := tr n1 (cst (st (10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l24 q (by omega)).1 : R (10) (18*q+11))
  have n4 : R 2 (12*q+6) := tr n2 (hR.symm (cst (st (12*q+6) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l27 q (by omega)).2.1 : R (12*q+6) (24*q+8)))
  have n5 : R 2 (24*q+17) := tr n3 (cst (st (18*q+11) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l40 q (by omega)).1 : R (18*q+11) (24*q+17))
  have n6 : R 2 (12*q+2) := tr n4 (hR.symm (cst (st (12*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l27 q (by omega)).2.2 : R (12*q+2) (12*q+6)))
  have n7 : R 2 (18*q+3) := tr n5 (a2 : R (24*q+17) (18*q+3))
  have n8 : R 2 (12*q+5) := tr n6 (hR.symm (cst (st (12*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).1 : R (12*q+5) (12*q+2)))
  have n9 : R 2 (24*q+15) := tr n7 (cst (st (18*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l36 q (by omega)).1 : R (18*q+3) (24*q+15))
  have n10 : R 2 (12*q+3) := tr n8 (hR.symm (cst (st (12*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l13 q (by omega)).1 : R (12*q+3) (12*q+5)))
  have n11 : R 2 (6*q+5) := tr n9 (cst (st (24*q+15) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l37 q (by omega)).2 : R (24*q+15) (6*q+5))
  have n12 : R 2 (24*q+9) := tr n10 (hR.symm (cst (st (24*q+9) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).1 : R (24*q+9) (12*q+3)))
  have n13 : R 2 (12*q+12) := tr n11 (cst (st (6*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l23 q (by omega)).1 : R (6*q+5) (12*q+12))
  have n14 : R 2 (6*q-1) := tr n12 (hR.symm (cst (st (6*q-1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).1 : R (6*q-1) (24*q+9)))
  have n15 : R 2 (12*q+7) := tr n13 (cst (e6_0 (3*q-3) (by omega)) (by omega) (by omega) : R (12*q+12) (12*q+7))
  have n16 : R 2 (24*q+12) := tr n14 (hR.symm (cst (st (24*q+12) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l31 q (by omega)).2 : R (24*q+12) (6*q-1)))
  have n17 : R 2 (12*q+14) := tr n15 (cst (e7_1 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q+7) (12*q+14))
  have n18 : R 2 (18*q+9) := tr n16 (hR.symm (cst (st (18*q+9) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l30 q (by omega)).1 : R (18*q+9) (24*q+12)))
  have n19 : R 2 (12*q+8) := tr n17 (cst (st (12*q+14) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l29 q (by omega)).2.1 : R (12*q+14) (12*q+8))
  have n20 : R 2 (24*q+13) := tr n18 (hR.symm (cst (st (24*q+13) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l33 q (by omega)).2 : R (24*q+13) (18*q+9)))
  have n21 : R 2 (6*q+3) := tr n19 (cst (st (12*q+8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l25 q (by omega)).1 : R (12*q+8) (6*q+3))
  have n22 : R 2 (6*q+7) := tr n20 (hR.symm (cst (st (6*q+7) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l32 q (by omega)).1 : R (6*q+7) (24*q+13)))
  have n23 : R 2 (18*q+7) := tr n21 (cst (st (6*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l16 q (by omega)).1 : R (6*q+3) (18*q+7))
  have n24 : R 2 (24*q+16) := tr n22 (hR.symm (a1 : R (24*q+16) (6*q+7)))
  have n25 : R 2 (12*q+4) := tr n23 (cst (st (18*q+7) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l25 q (by omega)).2.1 : R (18*q+7) (12*q+4))
  have n26 : R 2 (6*q+1) := tr n24 (hR.symm (cst (st (6*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l38 q (by omega)).1 : R (6*q+1) (24*q+16)))
  have n27 : R 2 (6) := tr n25 (cst (st (12*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l29 q (by omega)).1 : R (12*q+4) (6))
  have n28 : R 2 (24*q+14) := tr n26 (hR.symm (a0 : R (24*q+14) (6*q+1)))
  have n29 : R 2 (4) := tr n27 (cst (st (6) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l28 q (by omega)).2.1 : R (6) (4))
  have n30 : R 2 (18*q+5) := tr n28 (hR.symm (cst (st (18*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l34 q (by omega)).1 : R (18*q+5) (24*q+14)))
  have n31 : R 2 (12*q+10) := tr n29 (cst (st (4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l27 q (by omega)).1 : R (4) (12*q+10))
  have n32 : R 2 (12*q) := tr n30 (hR.symm (cst (st (12*q) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l23 q (by omega)).2.2 : R (12*q) (18*q+5)))
  have n33 : R 2 (3) := tr n31 (cst (st (12*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).2.2 : R (12*q+10) (3))
  have n34 : R 2 (24*q+7) := tr n32 (hR.symm (cst (e6_1 (3*q-3) (by omega)) (by omega) (by omega) : R (24*q+7) (12*q)))
  have n35 : R 2 (8) := tr n33 (cst (st (3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).1 : R (3) (8))
  have n36 : R 2 (24*q+4) := tr n34 (hR.symm (cst (st (24*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).2.2 : R (24*q+4) (24*q+7)))
  have n37 : R 2 (24*q+10) := tr n35 (cst (st (8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l26 q (by omega)).2.2 : R (8) (24*q+10))
  have n38 : R 2 (24*q+2) := tr n36 (hR.symm (cst (st (24*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l26 q (by omega)).1 : R (24*q+2) (24*q+4)))
  have n39 : R 2 (24*q+6) := tr n37 (cst (st (24*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l28 q (by omega)).2.2 : R (24*q+10) (24*q+6))
  have n40 : R 2 (18*q+1) := tr n38 (hR.symm (cst (st (18*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l24 q (by omega)).2.1 : R (18*q+1) (24*q+2)))
  have n41 : R 2 (12*q-2) := tr n39 (cst (st (24*q+6) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l29 q (by omega)).2.2 : R (24*q+6) (12*q-2))
  have n42 : R 2 (24*q) := tr n40 (hR.symm (cst (e6_0 (0) (by omega)) (by omega) (by omega) : R (24*q) (18*q+1)))
  have n43 : R 2 (14) := tr n41 (hR.symm (cst (G7_0_0 (3*q-4) (by omega)) (by omega) (by omega) : R (14) (12*q-2)))
  have n44 : R 2 (12*q+16) := tr n42 (cst (G6_0_0 (3*q-4) (by omega)) (by omega) (by omega) : R (24*q) (12*q+16))
  have n45 : R 2 (6*q-3) := tr n42 (hR.symm (cst (e4_1 (0) (by omega)) (by omega) (by omega) : R (6*q-3) (24*q)))
  have n46 : R 2 (18*q+13) := tr n43 (cst (e7_0 (0) (by omega)) (by omega) (by omega) : R (14) (18*q+13))
  have n47 : R 2 (6*q+11) := tr n43 (hR.symm (cst (e5_1 (0) (by omega)) (by omega) (by omega) : R (6*q+11) (14)))
  have n48 : R 2 (5) := tr n44 (hR.symm (cst (e4_1 (3*q-4) (by omega)) (by omega) (by omega) : R (5) (12*q+16)))
  have n49 : R 2 (12*q+9) := tr n44 (cst (e6_0 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q+16) (12*q+9))
  have n50 : R 2 (24*q-2) := tr n45 (hR.symm (cst (e5_0 (0) (by omega)) (by omega) (by omega) : R (24*q-2) (6*q-3)))
  have n51 : R 2 (12) := tr n46 (cst (e6_1 (0) (by omega)) (by omega) (by omega) : R (18*q+13) (12))
  have n52 : R 2 (6*q+9) := tr n48 (hR.symm (cst (st (6*q+9) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l8 q (by omega)).1 : R (6*q+9) (5)))
  have n53 : R 2 (18*q-1) := tr n49 (hR.symm (cst (G7_1_0 (3*q-5) (by omega)) (by omega) (by omega) : R (18*q-1) (12*q+9)))
  have A4_0 : ∀ j, j < 3*q-3 → R 2 (12 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) by omega) with e
    · exact tr n51 (cst (G4_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A4_1 : ∀ j, j < 3*q-3 → R 2 (6*q-3 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) by omega) with e
    · exact tr n45 (cst (G4_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A5_0 : ∀ j, j < 3*q-4 → R 2 (24*q-2 - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n50 (cst (G5_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A5_1 : ∀ j, j < 3*q-4 → R 2 (6*q+11 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) by omega) with e
    · exact tr n47 (cst (G5_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A6_0 : ∀ j, j < 3*q-2 → R 2 (24*q - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n42 (cst (G6_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n13 rfl (by omega)
  have A6_1 : ∀ j, j < 3*q-2 → R 2 (18*q+13 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n46 (cst (G6_1_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n34 rfl (by omega)
  have A7_0 : ∀ j, j < 3*q-3 → R 2 (14 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) by omega) with e
    · exact tr n43 (cst (G7_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A7_1 : ∀ j, j < 3*q-3 → R 2 (18*q-1 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) ∨ j = 3*q-4 by omega) with e | e
    · exact tr n53 (cst (G7_1_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n15 rfl (by omega)
  exact cov0 q hq (fun y => R 2 y) A4_0 A4_1 A5_0 A5_1 A6_0 A6_1 A7_0 A7_1
    n52 n8 n31 n12 n33 n36 n14 n10 n21 n11 n32 n1 n40 n19 n23 n38 n0 n35 n29 n4 n6 n2 n27 n37 n25 n17 n39 n18 n16 n22 n20 n30 n28 n7 n9 n26 n24 n3 n5

end C6.B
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
namespace C6.B
open C7

private lemma iffA {G D N A : Prop} (n : ¬ N) (d : ¬ D) (h : G ↔ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
private lemma iffN {G D N A : Prop} (n : N) (h : A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
private lemma iffD {G D N A : Prop} (d : D) (n : ¬ N) (h : ¬ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto

def L (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 4
  | 4 => 6*q-1
  | 5 => 6*q
  | 6 => 6*q+1
  | 7 => 6*q+3
  | 8 => 6*q+4
  | 9 => 6*q+5
  | 10 => 6*q+6
  | 11 => 6*q+7
  | 12 => 6*q+8
  | 13 => 12*q-4
  | 14 => 12*q-1
  | 15 => 12*q
  | 16 => 12*q+1
  | 17 => 12*q+2
  | 18 => 12*q+3
  | 19 => 12*q+6
  | 20 => 12*q+7
  | 21 => 12*q+8
  | 22 => 12*q+10
  | 23 => 12*q+14
  | 24 => 18*q+3
  | 25 => 18*q+4
  | 26 => 18*q+5
  | 27 => 18*q+6
  | 28 => 18*q+7
  | 29 => 18*q+8
  | 30 => 18*q+9
  | 31 => 18*q+10
  | 32 => 18*q+11
  | 33 => 18*q+12
  | 34 => 18*q+14
  | 35 => 24*q+4
  | 36 => 24*q+6
  | 37 => 24*q+7
  | 38 => 24*q+8
  | 39 => 24*q+9
  | 40 => 24*q+10
  | 41 => 24*q+11
  | 42 => 24*q+12
  | 43 => 24*q+13
  | 44 => 24*q+14
  | 45 => 24*q+15
  | 46 => 24*q+16
  | 47 => 24*q+17
  | _ => 0

def T0 : List Cor := [(0, 3, 22), (0, 11, 43), (0, 19, 38), (0, 20, 23), (0, 22, 2), (0, 23, 21), (0, 30, 42), (0, 44, 11), (0, 45, 9), (0, 46, 24), (0, 47, 6), (1, 3, 7), (1, 34, 42), (1, 42, 8), (2, 10, 43), (2, 43, 29), (3, 17, 39), (3, 28, 45), (3, 40, 17), (3, 42, 7), (4, 10, 25), (4, 17, 43), (4, 42, 17), (5, 8, 31), (5, 25, 10), (5, 28, 34), (5, 31, 7), (5, 34, 29), (5, 44, 20), (6, 36, 44), (6, 44, 21), (7, 19, 43), (7, 40, 45), (7, 43, 38), (8, 12, 34), (8, 27, 31), (8, 30, 27), (8, 34, 11), (8, 42, 18), (9, 40, 44), (9, 43, 40), (9, 45, 23), (10, 29, 33), (10, 32, 29), (10, 39, 45), (13, 15, 36), (13, 24, 43), (13, 36, 14), (14, 29, 46), (14, 45, 29), (16, 21, 36), (17, 35, 38), (17, 36, 21), (17, 37, 35), (17, 45, 28), (17, 47, 24), (18, 19, 26), (18, 42, 27), (19, 41, 38), (19, 42, 26), (20, 44, 34), (21, 30, 46), (21, 47, 30), (22, 42, 30), (24, 36, 43), (24, 47, 35), (25, 45, 39), (26, 38, 43), (28, 40, 43), (28, 42, 40), (30, 33, 41), (33, 42, 41)]
def T1 : List Cor := [(0, 3, 2), (0, 19, 41), (0, 20, 21), (0, 22, 42), (0, 23, 9), (0, 30, 22), (0, 41, 38), (0, 44, 6), (0, 45, 23), (0, 46, 43), (0, 47, 24), (1, 3, 42), (1, 34, 8), (1, 42, 7), (2, 3, 22), (2, 10, 29), (3, 17, 45), (3, 28, 17), (3, 40, 39), (4, 5, 25), (4, 10, 5), (4, 42, 43), (5, 8, 7), (5, 28, 29), (5, 34, 20), (5, 44, 34), (6, 36, 21), (6, 44, 47), (7, 8, 31), (7, 19, 38), (7, 40, 43), (7, 43, 45), (8, 12, 11), (8, 27, 18), (8, 30, 31), (8, 34, 42), (8, 42, 27), (9, 40, 45), (9, 43, 40), (9, 45, 44), (10, 25, 45), (10, 32, 33), (10, 39, 25), (10, 43, 29), (11, 12, 34), (11, 43, 44), (13, 15, 14), (13, 24, 36), (13, 36, 43), (14, 15, 36), (14, 45, 46), (16, 17, 36), (16, 21, 17), (17, 35, 24), (17, 37, 38), (17, 39, 40), (17, 43, 42), (17, 47, 35), (18, 19, 42), (18, 42, 26), (19, 26, 38), (19, 43, 26), (20, 23, 21), (21, 36, 44), (21, 47, 46), (24, 43, 46), (24, 47, 43), (27, 31, 30), (28, 34, 29), (28, 42, 45), (28, 45, 43), (29, 33, 32), (29, 46, 45), (30, 33, 42), (30, 42, 41), (30, 46, 47), (35, 38, 37), (40, 44, 42), (42, 44, 45), (43, 47, 44)]
def nh : List (ℕ × ℕ) := [(0, 41), (2, 3), (4, 5), (7, 8), (11, 12), (14, 15), (16, 17), (20, 21), (28, 29), (30, 31), (32, 33), (37, 38), (39, 40), (42, 43), (42, 44), (42, 45), (43, 44), (43, 45), (43, 46), (43, 47), (44, 45), (44, 47), (45, 46), (46, 47)]
def dh : List (ℕ × ℕ) := [(0, 11), (2, 43), (3, 7), (4, 17), (5, 31), (14, 29), (20, 44), (21, 30), (28, 40), (33, 41), (38, 43), (39, 45)]
def new := nh ++ nh.map Prod.swap
def del := dh ++ dh.map Prod.swap

def os : ℕ → List Op
  | 0 => [(true, 46, 11, 43), (true, 3, 22, 2), (true, 20, 23, 21), (false, 19, 41, 38), (false, 30, 22, 42), (false, 45, 23, 9)]
  | 1 => [(true, 34, 42, 8), (false, 3, 42, 7)]
  | 2 => [(true, 10, 43, 29), (false, 0, 3, 22)]
  | 3 => [(true, 42, 7, 1), (true, 40, 17, 39), (false, 22, 2, 0), (false, 28, 17, 45)]
  | 4 => [(true, 42, 17, 43), (false, 10, 5, 25)]
  | 5 => [(true, 8, 31, 7), (true, 28, 34, 29), (false, 25, 4, 10), (false, 44, 34, 20)]
  | 6 => [(true, 36, 44, 21), (false, 0, 44, 47)]
  | 7 => [(true, 1, 3, 42), (true, 19, 43, 38), (false, 5, 8, 31), (false, 40, 43, 45)]
  | 8 => [(true, 30, 27, 31), (true, 12, 34, 11), (false, 1, 34, 42), (false, 31, 7, 5), (false, 42, 27, 18)]
  | 9 => [(true, 0, 45, 23), (false, 40, 45, 44)]
  | 10 => [(true, 5, 25, 4), (true, 32, 29, 33), (false, 39, 25, 45), (false, 43, 29, 2)]
  | 11 => [(true, 43, 0, 44), (false, 8, 12, 34)]
  | 12 => [(false, 34, 11, 8)]
  | 13 => [(true, 15, 36, 14), (false, 24, 36, 43)]
  | 14 => [(true, 45, 29, 46), (false, 13, 15, 36)]
  | 15 => [(false, 36, 14, 13)]
  | 16 => [(false, 21, 17, 36)]
  | 17 => [(true, 39, 3, 40), (true, 43, 4, 42), (true, 37, 35, 38), (false, 36, 16, 21), (false, 45, 3, 28), (false, 47, 35, 24)]
  | 18 => [(true, 8, 42, 27), (false, 19, 42, 26)]
  | 19 => [(true, 42, 26, 18), (true, 41, 38, 0), (false, 43, 26, 7), (false, 26, 38, 7)]
  | 20 => [(true, 5, 44, 34), (false, 23, 21, 0)]
  | 21 => [(true, 47, 30, 46), (true, 17, 36, 16), (false, 0, 20, 23), (false, 6, 36, 44)]
  | 22 => [(true, 2, 0, 3), (false, 42, 0, 30)]
  | 23 => [(true, 21, 0, 20), (false, 9, 0, 45)]
  | 24 => [(true, 36, 43, 13), (true, 17, 47, 35), (false, 0, 47, 46), (false, 47, 43, 46)]
  | 25 => [(true, 4, 10, 5), (false, 45, 10, 39)]
  | 26 => [(true, 18, 19, 42), (false, 38, 19, 43)]
  | 27 => [(true, 31, 8, 30), (false, 18, 8, 42)]
  | 28 => [(true, 42, 40, 43), (true, 17, 45, 3), (false, 34, 29, 5), (false, 42, 45, 43)]
  | 29 => [(true, 33, 10, 32), (true, 46, 14, 45), (false, 2, 10, 43), (false, 5, 28, 34)]
  | 30 => [(true, 46, 21, 47), (true, 22, 42, 0), (false, 27, 31, 8), (false, 33, 42, 41)]
  | 31 => [(true, 7, 5, 8), (false, 8, 30, 27)]
  | 32 => [(false, 29, 33, 10)]
  | 33 => [(true, 42, 41, 30), (false, 10, 32, 29)]
  | 34 => [(true, 29, 5, 28), (true, 11, 8, 12), (false, 20, 5, 44), (false, 42, 8, 1)]
  | 35 => [(true, 38, 17, 37), (false, 24, 17, 47)]
  | 36 => [(true, 14, 13, 15), (true, 16, 21, 17), (false, 43, 13, 24), (false, 44, 21, 6)]
  | 37 => [(false, 35, 38, 17)]
  | 38 => [(true, 0, 19, 41), (true, 7, 43, 26), (false, 7, 19, 26), (false, 17, 37, 35)]
  | 39 => [(true, 25, 45, 10), (false, 3, 40, 17)]
  | 40 => [(true, 44, 9, 43), (true, 43, 28, 42), (true, 44, 43, 42), (false, 17, 39, 3), (false, 45, 9, 7), (false, 9, 43, 7)]
  | 41 => [(true, 30, 33, 42), (false, 38, 0, 19)]
  | 42 => [(true, 8, 1, 34), (true, 27, 18, 8), (true, 0, 30, 22), (false, 7, 1, 3), (false, 17, 43, 4), (false, 26, 18, 19), (false, 40, 44, 28), (false, 44, 45, 28), (false, 41, 30, 33)]
  | 43 => [(true, 29, 2, 10), (true, 38, 7, 19), (true, 13, 24, 36), (true, 26, 38, 19), (false, 0, 46, 11), (false, 46, 24, 11), (false, 24, 47, 11), (false, 47, 44, 11), (false, 4, 42, 17), (false, 28, 45, 40), (false, 45, 7, 40)]
  | 44 => [(true, 21, 6, 36), (true, 34, 20, 5), (false, 9, 45, 40), (false, 45, 42, 40), (false, 11, 43, 0), (false, 43, 47, 0), (false, 47, 6, 0)]
  | 45 => [(true, 23, 9, 0), (true, 3, 28, 17), (true, 10, 39, 25), (false, 7, 43, 40), (false, 43, 28, 40), (false, 28, 42, 40), (false, 42, 44, 40), (false, 44, 9, 40), (false, 29, 46, 14)]
  | 46 => [(false, 14, 45, 29), (false, 21, 47, 30), (false, 24, 43, 0)]
  | 47 => [(true, 35, 24, 17), (false, 6, 44, 0), (false, 44, 43, 0), (false, 43, 24, 0), (false, 30, 46, 21)]
  | _ => []

set_option maxHeartbeats 4000000 in
theorem ck : Chk 48 (rots T0) (rots T1) new del := chk_of (by decide +kernel)

def W : ℕ → List (ℕ × ℕ)
  | 0 => [(44, 6), (46, 11), (47, 24)]
  | _ => []

set_option maxHeartbeats 4000000 in
theorem fc : ∀ a < 48, fin (rots T0) (rots T1) a (RW (W a) (K0 (rots T0) (rots T1) a)) (os a) := fin_of (by decide +kernel)

lemma o0 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (0) (4) = 12*q+10 := by
  have h : ph q 0 (4) = 12*q+10 := by
      have h := (l27 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o1 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (0) (6*q+7) = 24*q+13 := by
  have h : ph q 0 (6*q+7) = 24*q+13 := by
      have h := (l32 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o2 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (0) (12*q+6) = 24*q+8 := by
  have h : ph q 0 (12*q+6) = 24*q+8 := by
      have h := (l27 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o3 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (0) (12*q+7) = 12*q+14 := by
  have h : ph q 0 (12*q+7) = 12*q+14 := by
      have h := (l7 q (by omega) (3*q-4) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o4 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (0) (12*q+10) = 3 := by
  have h : ph q 0 (12*q+10) = 3 := by
      have h := (l9 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o5 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (0) (12*q+14) = 12*q+8 := by
  have h : ph q 0 (12*q+14) = 12*q+8 := by
      have h := (l29 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o6 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (0) (18*q+9) = 24*q+12 := by
  have h : ph q 0 (18*q+9) = 24*q+12 := by
      have h := (l30 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o7 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (0) (24*q+14) = 6*q+7 := by
  have h : ph q 0 (24*q+14) = 6*q+7 := by
      have h := (l35 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o8 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (0) (24*q+15) = 6*q+5 := by
  have h : ph q 0 (24*q+15) = 6*q+5 := by
      have h := (l37 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o9 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (0) (24*q+16) = 18*q+3 := by
  have h : ph q 0 (24*q+16) = 18*q+3 := by
      have h := (l39 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o10 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (0) (24*q+17) = 6*q+1 := by
  have h : ph q 0 (24*q+17) = 6*q+1 := by
      have h := (l41 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o11 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (1) (4) = 6*q+3 := by
  have h : ph q 1 (3) = 6*q+2 := by
      have h := (l12 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o12 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (1) (18*q+14) = 24*q+12 := by
  have h : ph q 1 (18*q+13) = 24*q+12 := by
      have h := (l31 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o13 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (1) (24*q+12) = 6*q+4 := by
  have h : ph q 1 (24*q+12) = 6*q+3 := by
      have h := (l30 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o14 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (3) (6*q+6) = 24*q+13 := by
  have h : ph q 1 (6*q+3) = 24*q+13 := by
      have h := (l33 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o15 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (3) (24*q+13) = 18*q+8 := by
  have h : ph q 1 (24*q+13) = 18*q+5 := by
      have h := (l32 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o16 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (4) (12*q+2) = 24*q+9 := by
  have h : ph q 0 (12*q-2) = 24*q+5 := by
      have h := (l7 q (by omega) (3*q-4) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o17 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (4) (18*q+7) = 24*q+15 := by
  have h : ph q 0 (18*q+3) = 24*q+15 := by
      have h := (l36 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o18 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (4) (24*q+10) = 12*q+2 := by
  have h : ph q 0 (24*q+6) = 12*q-2 := by
      have h := (l29 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o19 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (4) (24*q+12) = 6*q+3 := by
  have h : ph q 0 (24*q+12) = 6*q-1 := by
      have h := (l31 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o20 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q-1) (6*q+6) = 18*q+4 := by
  have h : ph q 1 (7) = 12*q+5 := by
      have h := (l7 q (by omega) (3*q-4) (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o21 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q-1) (12*q+2) = 24*q+13 := by
  have h : ph q 1 (6*q+3) = 24*q+13 := by
      have h := (l33 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o22 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q-1) (24*q+12) = 12*q+2 := by
  have h : ph q 1 (24*q+12) = 6*q+3 := by
      have h := (l30 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o23 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q) (6*q+4) = 18*q+10 := by
  have h : ph q 0 (4) = 12*q+10 := by
      have h := (l27 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o24 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q) (18*q+4) = 6*q+6 := by
  have h : ph q 0 (12*q+4) = 6 := by
      have h := (l29 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o25 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q) (18*q+7) = 18*q+14 := by
  have h : ph q 0 (12*q+7) = 12*q+14 := by
      have h := (l7 q (by omega) (3*q-4) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o26 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q) (18*q+10) = 6*q+3 := by
  have h : ph q 0 (12*q+10) = 3 := by
      have h := (l9 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o27 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q) (18*q+14) = 18*q+8 := by
  have h : ph q 0 (12*q+14) = 12*q+8 := by
      have h := (l29 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o28 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q) (24*q+14) = 12*q+7 := by
  have h : ph q 0 (24*q+14) = 6*q+7 := by
      have h := (l35 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o29 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q+1) (24*q+6) = 24*q+14 := by
  have h : ph q 1 (18*q+5) = 24*q+14 := by
      have h := (l35 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o30 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q+1) (24*q+14) = 12*q+8 := by
  have h : ph q 1 (24*q+14) = 6*q+7 := by
      have h := (l34 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o31 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q+3) (12*q+6) = 24*q+13 := by
  have h : ph q 1 (6*q+3) = 24*q+13 := by
      have h := (l33 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o32 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q+3) (24*q+10) = 24*q+15 := by
  have h : ph q 1 (18*q+7) = 24*q+15 := by
      have h := (l37 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o33 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q+3) (24*q+13) = 24*q+8 := by
  have h : ph q 1 (24*q+13) = 18*q+5 := by
      have h := (l32 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o34 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q+4) (6*q+8) = 18*q+14 := by
  have h : ph q 0 (4) = 12*q+10 := by
      have h := (l27 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o35 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q+4) (18*q+6) = 18*q+10 := by
  have h : ph q 0 (12*q+2) = 12*q+6 := by
      have h := (l27 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o36 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q+4) (18*q+9) = 18*q+6 := by
  have h : ph q 0 (12*q+5) = 12*q+2 := by
      have h := (l9 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o37 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q+4) (18*q+14) = 6*q+7 := by
  have h : ph q 0 (12*q+10) = 3 := by
      have h := (l9 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o38 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q+4) (24*q+12) = 12*q+3 := by
  have h : ph q 0 (24*q+12) = 6*q-1 := by
      have h := (l31 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o39 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q+5) (24*q+10) = 24*q+14 := by
  have h : ph q 1 (18*q+5) = 24*q+14 := by
      have h := (l35 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o40 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q+5) (24*q+13) = 24*q+10 := by
  have h : ph q 1 (24*q+13) = 18*q+5 := by
      have h := (l32 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o41 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q+5) (24*q+15) = 12*q+14 := by
  have h : ph q 1 (24*q+15) = 6*q+9 := by
      have h := (l36 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o42 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q+6) (18*q+8) = 18*q+12 := by
  have h : ph q 0 (12*q+2) = 12*q+6 := by
      have h := (l27 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o43 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q+6) (18*q+11) = 18*q+8 := by
  have h : ph q 0 (12*q+5) = 12*q+2 := by
      have h := (l9 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o44 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (6*q+6) (24*q+9) = 24*q+15 := by
  have h : ph q 0 (18*q+3) = 24*q+15 := by
      have h := (l36 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o45 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q-4) (12*q) = 24*q+6 := by
  have h : ph q 0 (4) = 12*q+10 := by
      have h := (l27 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o46 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q-4) (18*q+3) = 24*q+13 := by
  have h : ph q 0 (6*q+7) = 24*q+13 := by
      have h := (l32 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o47 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q-4) (24*q+6) = 12*q-1 := by
  have h : ph q 0 (12*q+10) = 3 := by
      have h := (l9 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o48 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q-1) (18*q+8) = 24*q+16 := by
  have h : ph q 1 (6*q+9) = 24*q+16 := by
      have h := (l39 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o49 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q-1) (24*q+15) = 18*q+8 := by
  have h : ph q 1 (24*q+15) = 6*q+9 := by
      have h := (l36 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o50 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q+1) (12*q+8) = 24*q+6 := by
  have h : ph q 1 (7) = 12*q+5 := by
      have h := (l7 q (by omega) (3*q-4) (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o51 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q+2) (24*q+4) = 24*q+8 := by
  have h : ph q 0 (12*q+2) = 12*q+6 := by
      have h := (l27 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o52 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q+2) (24*q+6) = 12*q+8 := by
  have h : ph q 0 (12*q+4) = 6 := by
      have h := (l29 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o53 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q+2) (24*q+7) = 24*q+4 := by
  have h : ph q 0 (12*q+5) = 12*q+2 := by
      have h := (l9 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o54 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q+2) (24*q+15) = 18*q+7 := by
  have h : ph q 0 (24*q+15) = 6*q+5 := by
      have h := (l37 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o55 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q+2) (24*q+17) = 18*q+3 := by
  have h : ph q 0 (24*q+17) = 6*q+1 := by
      have h := (l41 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o56 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q+3) (12*q+6) = 18*q+5 := by
  have h : ph q 1 (3) = 6*q+2 := by
      have h := (l12 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o57 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q+3) (24*q+12) = 18*q+6 := by
  have h : ph q 1 (24*q+12) = 6*q+3 := by
      have h := (l30 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o58 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q+6) (24*q+11) = 24*q+8 := by
  have h : ph q 0 (12*q+5) = 12*q+2 := by
      have h := (l9 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o59 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q+6) (24*q+12) = 18*q+5 := by
  have h : ph q 0 (24*q+12) = 6*q-1 := by
      have h := (l31 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o60 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q+7) (24*q+14) = 18*q+14 := by
  have h : ph q 1 (24*q+14) = 6*q+7 := by
      have h := (l34 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o61 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q+8) (18*q+9) = 24*q+16 := by
  have h : ph q 0 (6*q+1) = 24*q+16 := by
      have h := (l38 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o62 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q+8) (24*q+17) = 18*q+9 := by
  have h : ph q 0 (24*q+17) = 6*q+1 := by
      have h := (l41 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o63 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (12*q+10) (24*q+12) = 18*q+9 := by
  have h : ph q 0 (24*q+12) = 6*q-1 := by
      have h := (l31 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o64 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (18*q+3) (24*q+6) = 24*q+13 := by
  have h : ph q 1 (6*q+3) = 24*q+13 := by
      have h := (l33 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o65 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (18*q+3) (24*q+17) = 24*q+4 := by
  have h : ph q 1 (24*q+17) = 6*q+1 := by
      have h := (l40 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o66 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (18*q+4) (24*q+15) = 24*q+9 := by
  have h : ph q 0 (24*q+15) = 6*q+5 := by
      have h := (l37 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o67 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (18*q+5) (24*q+8) = 24*q+13 := by
  have h : ph q 1 (6*q+3) = 24*q+13 := by
      have h := (l33 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o68 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (18*q+7) (24*q+10) = 24*q+13 := by
  have h : ph q 1 (6*q+3) = 24*q+13 := by
      have h := (l33 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o69 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (18*q+7) (24*q+12) = 24*q+10 := by
  have h : ph q 1 (24*q+12) = 6*q+3 := by
      have h := (l30 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o70 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (18*q+9) (18*q+12) = 24*q+11 := by
  have h : ph q 1 (3) = 6*q+2 := by
      have h := (l12 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o71 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : fB (24*q+12) (ph q) (D q) (18*q+12) (24*q+12) = 24*q+11 := by
  have h : ph q 0 (24*q+12) = 6*q-1 := by
      have h := (l31 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem hold (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+12) (ph q) (D q)) : ∀ t ∈ T0, fB (24*q+12) (ph q) (D q) (L q t.1) (L q t.2.1) = L q t.2.2 :=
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

theorem hnew (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ new, ¬ GB (24*q+12) (L q p.1) (L q p.2) := nGB2 <|
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (0) (24*q+11) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (3) (4) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (6*q-1) (6*q) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (6*q+3) (6*q+4) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (6*q+7) (6*q+8) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (12*q-1) (12*q) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (12*q+1) (12*q+2) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (12*q+7) (12*q+8) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (18*q+7) (18*q+8) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (18*q+9) (18*q+10) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (18*q+11) (18*q+12) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (24*q+7) (24*q+8) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (24*q+9) (24*q+10) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (24*q+12) (24*q+13) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (24*q+12) (24*q+14) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (24*q+12) (24*q+15) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (24*q+13) (24*q+14) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (24*q+13) (24*q+15) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (24*q+13) (24*q+16) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (24*q+13) (24*q+17) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (24*q+14) (24*q+15) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (24*q+14) (24*q+17) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (24*q+15) (24*q+16) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+12) (24*q+16) (24*q+17) by unfold GB; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem hL (q : ℕ) (hq : 7 ≤ q) : ∀ i, i + 1 < 48 → L q i < L q (i+1) := by
  intro i hi
  have : i < 47 := by omega
  interval_cases i
  · show 0 < 1; omega
  · show 1 < 3; omega
  · show 3 < 4; omega
  · show 4 < 6*q-1; omega
  · show 6*q-1 < 6*q; omega
  · show 6*q < 6*q+1; omega
  · show 6*q+1 < 6*q+3; omega
  · show 6*q+3 < 6*q+4; omega
  · show 6*q+4 < 6*q+5; omega
  · show 6*q+5 < 6*q+6; omega
  · show 6*q+6 < 6*q+7; omega
  · show 6*q+7 < 6*q+8; omega
  · show 6*q+8 < 12*q-4; omega
  · show 12*q-4 < 12*q-1; omega
  · show 12*q-1 < 12*q; omega
  · show 12*q < 12*q+1; omega
  · show 12*q+1 < 12*q+2; omega
  · show 12*q+2 < 12*q+3; omega
  · show 12*q+3 < 12*q+6; omega
  · show 12*q+6 < 12*q+7; omega
  · show 12*q+7 < 12*q+8; omega
  · show 12*q+8 < 12*q+10; omega
  · show 12*q+10 < 12*q+14; omega
  · show 12*q+14 < 18*q+3; omega
  · show 18*q+3 < 18*q+4; omega
  · show 18*q+4 < 18*q+5; omega
  · show 18*q+5 < 18*q+6; omega
  · show 18*q+6 < 18*q+7; omega
  · show 18*q+7 < 18*q+8; omega
  · show 18*q+8 < 18*q+9; omega
  · show 18*q+9 < 18*q+10; omega
  · show 18*q+10 < 18*q+11; omega
  · show 18*q+11 < 18*q+12; omega
  · show 18*q+12 < 18*q+14; omega
  · show 18*q+14 < 24*q+4; omega
  · show 24*q+4 < 24*q+6; omega
  · show 24*q+6 < 24*q+7; omega
  · show 24*q+7 < 24*q+8; omega
  · show 24*q+8 < 24*q+9; omega
  · show 24*q+9 < 24*q+10; omega
  · show 24*q+10 < 24*q+11; omega
  · show 24*q+11 < 24*q+12; omega
  · show 24*q+12 < 24*q+13; omega
  · show 24*q+13 < 24*q+14; omega
  · show 24*q+14 < 24*q+15; omega
  · show 24*q+15 < 24*q+16; omega
  · show 24*q+16 < 24*q+17; omega

def pos (q x : ℕ) : ℕ :=
  if 12*q ≤ x ∧ x ≤ 12*q+1 then 0 + (x - (12*q))
  else if 6*q+8 ≤ x ∧ x ≤ 12*q-1 then 2 + (x - (6*q+8))
  else if 18*q+8 ≤ x ∧ x ≤ 18*q+9 then 6*q-6 + (x - (18*q+8))
  else if 12*q+8 ≤ x ∧ x ≤ 18*q+7 then 6*q-4 + (x - (12*q+8))
  else if 24*q+10 ≤ x ∧ x ≤ 24*q+11 then 12*q-4 + (x - (24*q+10))
  else if 18*q+12 ≤ x ∧ x ≤ 24*q+7 then 12*q-2 + (x - (18*q+12))
  else if 6*q+4 ≤ x ∧ x ≤ 6*q+7 then 18*q-6 + (x - (6*q+4))
  else if 0 ≤ x ∧ x ≤ 3 then 18*q-2 + (x - (0))
  else if x = 24*q+13 then 18*q+2
  else if 24*q+8 ≤ x ∧ x ≤ 24*q+9 then 18*q+3 + (x - (24*q+8))
  else if x = 24*q+15 then 18*q+5
  else if x = 24*q+17 then 18*q+6
  else if x = 24*q+12 then 18*q+7
  else if x = 24*q+16 then 18*q+8
  else if x = 24*q+14 then 18*q+9
  else if 12*q+2 ≤ x ∧ x ≤ 12*q+7 then 18*q+10 + (12*q+7 - x)
  else if 4 ≤ x ∧ x ≤ 6*q-1 then 18*q+16 + (6*q-1 - x)
  else if 6*q ≤ x ∧ x ≤ 6*q+3 then 24*q+12 + (6*q+3 - x)
  else if 18*q+10 ≤ x ∧ x ≤ 18*q+11 then 24*q+16 + (x - (18*q+10))
  else x

/-- The vertex at the place `k` along the paths. -/
def P (q k : ℕ) : ℕ :=
  if k < 2 then 12*q + (k - (0))
  else if k < 6*q-6 then 6*q+8 + (k - (2))
  else if k < 6*q-4 then 18*q+8 + (k - (6*q-6))
  else if k < 12*q-4 then 12*q+8 + (k - (6*q-4))
  else if k < 12*q-2 then 24*q+10 + (k - (12*q-4))
  else if k < 18*q-6 then 18*q+12 + (k - (12*q-2))
  else if k < 18*q-2 then 6*q+4 + (k - (18*q-6))
  else if k < 18*q+2 then 0 + (k - (18*q-2))
  else if k < 18*q+3 then 24*q+13
  else if k < 18*q+5 then 24*q+8 + (k - (18*q+3))
  else if k < 18*q+6 then 24*q+15
  else if k < 18*q+7 then 24*q+17
  else if k < 18*q+8 then 24*q+12
  else if k < 18*q+9 then 24*q+16
  else if k < 18*q+10 then 24*q+14
  else if k < 18*q+16 then 12*q+7 - (k - (18*q+10))
  else if k < 24*q+12 then 6*q-1 - (k - (18*q+16))
  else if k < 24*q+16 then 6*q+3 - (k - (24*q+12))
  else if k < 24*q+18 then 18*q+10 + (k - (24*q+16))
  else k

lemma pe0 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 12*q ≤ x ∧ x ≤ 12*q+1) : pos q x = 0 + (x - (12*q)) := by
  unfold pos
  rw [if_pos (by omega)]

lemma Pe0 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 0 ≤ k ∧ k < 2) : P q k = 12*q + (k - (0)) := by
  unfold P
  rw [if_pos (by omega)]

lemma pe1 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 6*q+8 ≤ x ∧ x ≤ 12*q-1) : pos q x = 2 + (x - (6*q+8)) := by
  unfold pos
  iterate 1 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe1 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 2 ≤ k ∧ k < 6*q-6) : P q k = 6*q+8 + (k - (2)) := by
  unfold P
  iterate 1 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe2 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 18*q+8 ≤ x ∧ x ≤ 18*q+9) : pos q x = 6*q-6 + (x - (18*q+8)) := by
  unfold pos
  iterate 2 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe2 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 6*q-6 ≤ k ∧ k < 6*q-4) : P q k = 18*q+8 + (k - (6*q-6)) := by
  unfold P
  iterate 2 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe3 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 12*q+8 ≤ x ∧ x ≤ 18*q+7) : pos q x = 6*q-4 + (x - (12*q+8)) := by
  unfold pos
  iterate 3 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe3 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 6*q-4 ≤ k ∧ k < 12*q-4) : P q k = 12*q+8 + (k - (6*q-4)) := by
  unfold P
  iterate 3 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe4 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 24*q+10 ≤ x ∧ x ≤ 24*q+11) : pos q x = 12*q-4 + (x - (24*q+10)) := by
  unfold pos
  iterate 4 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe4 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 12*q-4 ≤ k ∧ k < 12*q-2) : P q k = 24*q+10 + (k - (12*q-4)) := by
  unfold P
  iterate 4 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe5 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 18*q+12 ≤ x ∧ x ≤ 24*q+7) : pos q x = 12*q-2 + (x - (18*q+12)) := by
  unfold pos
  iterate 5 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe5 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 12*q-2 ≤ k ∧ k < 18*q-6) : P q k = 18*q+12 + (k - (12*q-2)) := by
  unfold P
  iterate 5 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe6 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 6*q+4 ≤ x ∧ x ≤ 6*q+7) : pos q x = 18*q-6 + (x - (6*q+4)) := by
  unfold pos
  iterate 6 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe6 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 18*q-6 ≤ k ∧ k < 18*q-2) : P q k = 6*q+4 + (k - (18*q-6)) := by
  unfold P
  iterate 6 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe7 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 0 ≤ x ∧ x ≤ 3) : pos q x = 18*q-2 + (x - (0)) := by
  unfold pos
  iterate 7 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe7 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 18*q-2 ≤ k ∧ k < 18*q+2) : P q k = 0 + (k - (18*q-2)) := by
  unfold P
  iterate 7 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe8 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+13) : pos q x = 18*q+2 := by
  unfold pos
  iterate 8 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe8 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 18*q+2 ≤ k ∧ k < 18*q+3) : P q k = 24*q+13 := by
  unfold P
  iterate 8 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe9 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 24*q+8 ≤ x ∧ x ≤ 24*q+9) : pos q x = 18*q+3 + (x - (24*q+8)) := by
  unfold pos
  iterate 9 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe9 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 18*q+3 ≤ k ∧ k < 18*q+5) : P q k = 24*q+8 + (k - (18*q+3)) := by
  unfold P
  iterate 9 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe10 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+15) : pos q x = 18*q+5 := by
  unfold pos
  iterate 10 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe10 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 18*q+5 ≤ k ∧ k < 18*q+6) : P q k = 24*q+15 := by
  unfold P
  iterate 10 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe11 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+17) : pos q x = 18*q+6 := by
  unfold pos
  iterate 11 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe11 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 18*q+6 ≤ k ∧ k < 18*q+7) : P q k = 24*q+17 := by
  unfold P
  iterate 11 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe12 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+12) : pos q x = 18*q+7 := by
  unfold pos
  iterate 12 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe12 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 18*q+7 ≤ k ∧ k < 18*q+8) : P q k = 24*q+12 := by
  unfold P
  iterate 12 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe13 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+16) : pos q x = 18*q+8 := by
  unfold pos
  iterate 13 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe13 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 18*q+8 ≤ k ∧ k < 18*q+9) : P q k = 24*q+16 := by
  unfold P
  iterate 13 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe14 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+14) : pos q x = 18*q+9 := by
  unfold pos
  iterate 14 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe14 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 18*q+9 ≤ k ∧ k < 18*q+10) : P q k = 24*q+14 := by
  unfold P
  iterate 14 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe15 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 12*q+2 ≤ x ∧ x ≤ 12*q+7) : pos q x = 18*q+10 + (12*q+7 - x) := by
  unfold pos
  iterate 15 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe15 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 18*q+10 ≤ k ∧ k < 18*q+16) : P q k = 12*q+7 - (k - (18*q+10)) := by
  unfold P
  iterate 15 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe16 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 4 ≤ x ∧ x ≤ 6*q-1) : pos q x = 18*q+16 + (6*q-1 - x) := by
  unfold pos
  iterate 16 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe16 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 18*q+16 ≤ k ∧ k < 24*q+12) : P q k = 6*q-1 - (k - (18*q+16)) := by
  unfold P
  iterate 16 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe17 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 6*q ≤ x ∧ x ≤ 6*q+3) : pos q x = 24*q+12 + (6*q+3 - x) := by
  unfold pos
  iterate 17 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe17 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 24*q+12 ≤ k ∧ k < 24*q+16) : P q k = 6*q+3 - (k - (24*q+12)) := by
  unfold P
  iterate 17 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe18 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 18*q+10 ≤ x ∧ x ≤ 18*q+11) : pos q x = 24*q+16 + (x - (18*q+10)) := by
  unfold pos
  iterate 18 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe18 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 24*q+16 ≤ k ∧ k < 24*q+18) : P q k = 18*q+10 + (k - (24*q+16)) := by
  unfold P
  iterate 18 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma posP (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (hx : x < 24*q+18) : pos q x < 24*q+18 ∧ P q (pos q x) = x := by
  rcases (show (12*q ≤ x ∧ x ≤ 12*q+1) ∨ (6*q+8 ≤ x ∧ x ≤ 12*q-1) ∨ (18*q+8 ≤ x ∧ x ≤ 18*q+9) ∨ (12*q+8 ≤ x ∧ x ≤ 18*q+7) ∨ (24*q+10 ≤ x ∧ x ≤ 24*q+11) ∨ (18*q+12 ≤ x ∧ x ≤ 24*q+7) ∨ (6*q+4 ≤ x ∧ x ≤ 6*q+7) ∨ (0 ≤ x ∧ x ≤ 3) ∨ (x = 24*q+13) ∨ (24*q+8 ≤ x ∧ x ≤ 24*q+9) ∨ (x = 24*q+15) ∨ (x = 24*q+17) ∨ (x = 24*q+12) ∨ (x = 24*q+16) ∨ (x = 24*q+14) ∨ (12*q+2 ≤ x ∧ x ≤ 12*q+7) ∨ (4 ≤ x ∧ x ≤ 6*q-1) ∨ (6*q ≤ x ∧ x ≤ 6*q+3) ∨ (18*q+10 ≤ x ∧ x ≤ 18*q+11) by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  · rw [pe17 q hq x h, Pe17 q hq _ (by omega)]; omega
  · rw [pe18 q hq x h, Pe18 q hq _ (by omega)]; omega

def J (q : ℕ) : List (ℕ × ℕ) := [(12*q-1, 18*q+8), (18*q+9, 12*q+8), (18*q+7, 24*q+10), (24*q+11, 18*q+12), (6*q+7, 0), (3, 24*q+13), (24*q+13, 24*q+8), (24*q+9, 24*q+15), (24*q+15, 24*q+17), (24*q+17, 24*q+12), (24*q+12, 24*q+16), (24*q+16, 24*q+14), (24*q+14, 12*q+7), (12*q+2, 6*q-1), (4, 6*q+3), (6*q, 18*q+10)]

lemma hN (q : ℕ) (hq : 7 ≤ q) : ∀ k, k+1 < 24*q+18 → k ≠ 1 → k ≠ 18*q-7 →
    P q (k+1) = P q k + 1 ∧ P q k + 1 < 24*q+12 ∨ P q k = P q (k+1) + 1 ∧ P q k < 24*q+12 ∨ (P q k, P q (k+1)) ∈ J q := by
  intro k h1 h2 h3
  rcases (show (0 ≤ k ∧ k+1 < 2) ∨ (2 ≤ k ∧ k+1 < 6*q-6) ∨ (6*q-6 ≤ k ∧ k+1 < 6*q-4) ∨ (6*q-4 ≤ k ∧ k+1 < 12*q-4) ∨ (12*q-4 ≤ k ∧ k+1 < 12*q-2) ∨ (12*q-2 ≤ k ∧ k+1 < 18*q-6) ∨ (18*q-6 ≤ k ∧ k+1 < 18*q-2) ∨ (18*q-2 ≤ k ∧ k+1 < 18*q+2) ∨ (18*q+3 ≤ k ∧ k+1 < 18*q+5) ∨ (18*q+10 ≤ k ∧ k+1 < 18*q+16) ∨ (18*q+16 ≤ k ∧ k+1 < 24*q+12) ∨ (24*q+12 ≤ k ∧ k+1 < 24*q+16) ∨ (24*q+16 ≤ k ∧ k+1 < 24*q+18) ∨ k+1 = 6*q-6 ∨ k+1 = 6*q-4 ∨ k+1 = 12*q-4 ∨ k+1 = 12*q-2 ∨ k+1 = 18*q-2 ∨ k+1 = 18*q+2 ∨ k+1 = 18*q+3 ∨ k+1 = 18*q+5 ∨ k+1 = 18*q+6 ∨ k+1 = 18*q+7 ∨ k+1 = 18*q+8 ∨ k+1 = 18*q+9 ∨ k+1 = 18*q+10 ∨ k+1 = 18*q+16 ∨ k+1 = 24*q+12 ∨ k+1 = 24*q+16 by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [Pe0 q hq k (by omega), Pe0 q hq (k+1) (by omega)]; left; omega
  · rw [Pe1 q hq k (by omega), Pe1 q hq (k+1) (by omega)]; left; omega
  · rw [Pe2 q hq k (by omega), Pe2 q hq (k+1) (by omega)]; left; omega
  · rw [Pe3 q hq k (by omega), Pe3 q hq (k+1) (by omega)]; left; omega
  · rw [Pe4 q hq k (by omega), Pe4 q hq (k+1) (by omega)]; left; omega
  · rw [Pe5 q hq k (by omega), Pe5 q hq (k+1) (by omega)]; left; omega
  · rw [Pe6 q hq k (by omega), Pe6 q hq (k+1) (by omega)]; left; omega
  · rw [Pe7 q hq k (by omega), Pe7 q hq (k+1) (by omega)]; left; omega
  · rw [Pe9 q hq k (by omega), Pe9 q hq (k+1) (by omega)]; left; omega
  · rw [Pe15 q hq k (by omega), Pe15 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe16 q hq k (by omega), Pe16 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe17 q hq k (by omega), Pe17 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe18 q hq k (by omega), Pe18 q hq (k+1) (by omega)]; left; omega
  · rw [(Pe1 q hq k (by omega)).trans (show _ = 12*q-1 by omega), (Pe2 q hq (k+1) (by omega)).trans (show _ = 18*q+8 by omega)]; right; right; exact .head _
  · rw [(Pe2 q hq k (by omega)).trans (show _ = 18*q+9 by omega), (Pe3 q hq (k+1) (by omega)).trans (show _ = 12*q+8 by omega)]; right; right; exact .tail _ (.head _)
  · rw [(Pe3 q hq k (by omega)).trans (show _ = 18*q+7 by omega), (Pe4 q hq (k+1) (by omega)).trans (show _ = 24*q+10 by omega)]; right; right; exact .tail _ (.tail _ (.head _))
  · rw [(Pe4 q hq k (by omega)).trans (show _ = 24*q+11 by omega), (Pe5 q hq (k+1) (by omega)).trans (show _ = 18*q+12 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.head _)))
  · rw [(Pe6 q hq k (by omega)).trans (show _ = 6*q+7 by omega), (Pe7 q hq (k+1) (by omega)).trans (show _ = 0 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · rw [(Pe7 q hq k (by omega)).trans (show _ = 3 by omega), (Pe8 q hq (k+1) (by omega)).trans (show _ = 24*q+13 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · rw [(Pe8 q hq k (by omega)).trans (show _ = 24*q+13 by omega), (Pe9 q hq (k+1) (by omega)).trans (show _ = 24*q+8 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  · rw [(Pe9 q hq k (by omega)).trans (show _ = 24*q+9 by omega), (Pe10 q hq (k+1) (by omega)).trans (show _ = 24*q+15 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · rw [(Pe10 q hq k (by omega)).trans (show _ = 24*q+15 by omega), (Pe11 q hq (k+1) (by omega)).trans (show _ = 24*q+17 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  · rw [(Pe11 q hq k (by omega)).trans (show _ = 24*q+17 by omega), (Pe12 q hq (k+1) (by omega)).trans (show _ = 24*q+12 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  · rw [(Pe12 q hq k (by omega)).trans (show _ = 24*q+12 by omega), (Pe13 q hq (k+1) (by omega)).trans (show _ = 24*q+16 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
  · rw [(Pe13 q hq k (by omega)).trans (show _ = 24*q+16 by omega), (Pe14 q hq (k+1) (by omega)).trans (show _ = 24*q+14 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
  · rw [(Pe14 q hq k (by omega)).trans (show _ = 24*q+14 by omega), (Pe15 q hq (k+1) (by omega)).trans (show _ = 12*q+7 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
  · rw [(Pe15 q hq k (by omega)).trans (show _ = 12*q+2 by omega), (Pe16 q hq (k+1) (by omega)).trans (show _ = 6*q-1 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
  · rw [(Pe16 q hq k (by omega)).trans (show _ = 4 by omega), (Pe17 q hq (k+1) (by omega)).trans (show _ = 6*q+3 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
  · rw [(Pe17 q hq k (by omega)).trans (show _ = 6*q by omega), (Pe18 q hq (k+1) (by omega)).trans (show _ = 18*q+10 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))

lemma hJ (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ J q, GB (24*q+12) p.1 p.2 → Pr (L q) dh p.1 p.2 :=
  List.forall_mem_cons.2 ⟨fun _ => ⟨(14, 29), by decide, Or.inl ⟨show 12*q-1 = 12*q-1 by omega, show 18*q+8 = 18*q+8 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(21, 30), by decide, Or.inr ⟨show 18*q+9 = 18*q+9 by omega, show 12*q+8 = 12*q+8 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(28, 40), by decide, Or.inl ⟨show 18*q+7 = 18*q+7 by omega, show 24*q+10 = 24*q+10 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(33, 41), by decide, Or.inr ⟨show 24*q+11 = 24*q+11 by omega, show 18*q+12 = 18*q+12 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(0, 11), by decide, Or.inr ⟨show 6*q+7 = 6*q+7 by omega, show 0 = 0 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(2, 43), by decide, Or.inl ⟨show 3 = 3 by omega, show 24*q+13 = 24*q+13 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(38, 43), by decide, Or.inr ⟨show 24*q+13 = 24*q+13 by omega, show 24*q+8 = 24*q+8 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(39, 45), by decide, Or.inl ⟨show 24*q+9 = 24*q+9 by omega, show 24*q+15 = 24*q+15 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (24*q+12) (24*q+15) (24*q+17) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (24*q+12) (24*q+17) (24*q+12) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (24*q+12) (24*q+12) (24*q+16) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (24*q+12) (24*q+16) (24*q+14) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun _ => ⟨(20, 44), by decide, Or.inr ⟨show 24*q+14 = 24*q+14 by omega, show 12*q+7 = 12*q+7 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(4, 17), by decide, Or.inr ⟨show 12*q+2 = 12*q+2 by omega, show 6*q-1 = 6*q-1 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(3, 7), by decide, Or.inl ⟨show 4 = 4 by omega, show 6*q+3 = 6*q+3 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(5, 31), by decide, Or.inl ⟨show 6*q = 6*q by omega, show 18*q+10 = 18*q+10 by omega⟩⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

lemma h1 (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ nh, Br (1) (18*q-7) (pos q (L q p.1)) (pos q (L q p.2)) :=
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (0)) (pos q (24*q+11)) by rw [pe7 q hq (0) (by omega), pe4 q hq (24*q+11) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (3)) (pos q (4)) by rw [pe7 q hq (3) (by omega), pe16 q hq (4) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (6*q-1)) (pos q (6*q)) by rw [pe16 q hq (6*q-1) (by omega), pe17 q hq (6*q) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (6*q+3)) (pos q (6*q+4)) by rw [pe17 q hq (6*q+3) (by omega), pe6 q hq (6*q+4) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (6*q+7)) (pos q (6*q+8)) by rw [pe6 q hq (6*q+7) (by omega), pe1 q hq (6*q+8) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (12*q-1)) (pos q (12*q)) by rw [pe1 q hq (12*q-1) (by omega), pe0 q hq (12*q) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (12*q+1)) (pos q (12*q+2)) by rw [pe0 q hq (12*q+1) (by omega), pe15 q hq (12*q+2) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (12*q+7)) (pos q (12*q+8)) by rw [pe15 q hq (12*q+7) (by omega), pe3 q hq (12*q+8) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (18*q+7)) (pos q (18*q+8)) by rw [pe3 q hq (18*q+7) (by omega), pe2 q hq (18*q+8) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (18*q+9)) (pos q (18*q+10)) by rw [pe2 q hq (18*q+9) (by omega), pe18 q hq (18*q+10) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (18*q+11)) (pos q (18*q+12)) by rw [pe18 q hq (18*q+11) (by omega), pe5 q hq (18*q+12) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (24*q+7)) (pos q (24*q+8)) by rw [pe5 q hq (24*q+7) (by omega), pe9 q hq (24*q+8) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (24*q+9)) (pos q (24*q+10)) by rw [pe9 q hq (24*q+9) (by omega), pe4 q hq (24*q+10) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (24*q+12)) (pos q (24*q+13)) by rw [pe12 q hq (24*q+12) (by omega), pe8 q hq (24*q+13) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (24*q+12)) (pos q (24*q+14)) by rw [pe12 q hq (24*q+12) (by omega), pe14 q hq (24*q+14) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (24*q+12)) (pos q (24*q+15)) by rw [pe12 q hq (24*q+12) (by omega), pe10 q hq (24*q+15) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (24*q+13)) (pos q (24*q+14)) by rw [pe8 q hq (24*q+13) (by omega), pe14 q hq (24*q+14) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (24*q+13)) (pos q (24*q+15)) by rw [pe8 q hq (24*q+13) (by omega), pe10 q hq (24*q+15) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (24*q+13)) (pos q (24*q+16)) by rw [pe8 q hq (24*q+13) (by omega), pe13 q hq (24*q+16) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (24*q+13)) (pos q (24*q+17)) by rw [pe8 q hq (24*q+13) (by omega), pe11 q hq (24*q+17) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (24*q+14)) (pos q (24*q+15)) by rw [pe14 q hq (24*q+14) (by omega), pe10 q hq (24*q+15) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (24*q+14)) (pos q (24*q+17)) by rw [pe14 q hq (24*q+14) (by omega), pe11 q hq (24*q+17) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (24*q+15)) (pos q (24*q+16)) by rw [pe10 q hq (24*q+15) (by omega), pe13 q hq (24*q+16) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (1) (18*q-7) (pos q (24*q+16)) (pos q (24*q+17)) by rw [pe13 q hq (24*q+16) (by omega), pe11 q hq (24*q+17) (by omega)]; unfold Br; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

lemma h0 (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ dh, ¬ Br (1) (18*q-7) (pos q (L q p.1)) (pos q (L q p.2)) :=
  List.forall_mem_cons.2 ⟨show ¬ Br (1) (18*q-7) (pos q (0)) (pos q (6*q+7)) by rw [pe7 q hq (0) (by omega), pe6 q hq (6*q+7) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (1) (18*q-7) (pos q (3)) (pos q (24*q+13)) by rw [pe7 q hq (3) (by omega), pe8 q hq (24*q+13) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (1) (18*q-7) (pos q (4)) (pos q (6*q+3)) by rw [pe16 q hq (4) (by omega), pe17 q hq (6*q+3) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (1) (18*q-7) (pos q (6*q-1)) (pos q (12*q+2)) by rw [pe16 q hq (6*q-1) (by omega), pe15 q hq (12*q+2) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (1) (18*q-7) (pos q (6*q)) (pos q (18*q+10)) by rw [pe17 q hq (6*q) (by omega), pe18 q hq (18*q+10) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (1) (18*q-7) (pos q (12*q-1)) (pos q (18*q+8)) by rw [pe1 q hq (12*q-1) (by omega), pe2 q hq (18*q+8) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (1) (18*q-7) (pos q (12*q+7)) (pos q (24*q+14)) by rw [pe15 q hq (12*q+7) (by omega), pe14 q hq (24*q+14) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (1) (18*q-7) (pos q (12*q+8)) (pos q (18*q+9)) by rw [pe3 q hq (12*q+8) (by omega), pe2 q hq (18*q+9) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (1) (18*q-7) (pos q (18*q+7)) (pos q (24*q+10)) by rw [pe3 q hq (18*q+7) (by omega), pe4 q hq (24*q+10) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (1) (18*q-7) (pos q (18*q+12)) (pos q (24*q+11)) by rw [pe5 q hq (18*q+12) (by omega), pe4 q hq (24*q+11) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (1) (18*q-7) (pos q (24*q+8)) (pos q (24*q+13)) by rw [pe9 q hq (24*q+8) (by omega), pe8 q hq (24*q+13) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (1) (18*q-7) (pos q (24*q+9)) (pos q (24*q+15)) by rw [pe9 q hq (24*q+9) (by omega), pe10 q hq (24*q+15) (by omega)]; unfold Br; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

lemma hR (q : ℕ) (hq : 7 ≤ q) : ∀ v, v+1 < 24*q+12 → ¬ Br (1) (18*q-7) (pos q v) (pos q (v+1)) ∨ Pr (L q) nh v (v+1) := by
  intro v hv
  rcases (show (0 ≤ v ∧ v < 3) ∨ v = 3 ∨ (4 ≤ v ∧ v < 6*q-1) ∨ v = 6*q-1 ∨ (6*q ≤ v ∧ v < 6*q+3) ∨ v = 6*q+3 ∨ (6*q+4 ≤ v ∧ v < 6*q+7) ∨ v = 6*q+7 ∨ (6*q+8 ≤ v ∧ v < 12*q-1) ∨ v = 12*q-1 ∨ (12*q ≤ v ∧ v < 12*q+1) ∨ v = 12*q+1 ∨ (12*q+2 ≤ v ∧ v < 12*q+7) ∨ v = 12*q+7 ∨ (12*q+8 ≤ v ∧ v < 18*q+7) ∨ v = 18*q+7 ∨ (18*q+8 ≤ v ∧ v < 18*q+9) ∨ v = 18*q+9 ∨ (18*q+10 ≤ v ∧ v < 18*q+11) ∨ v = 18*q+11 ∨ (18*q+12 ≤ v ∧ v < 24*q+7) ∨ v = 24*q+7 ∨ (24*q+8 ≤ v ∧ v < 24*q+9) ∨ v = 24*q+9 ∨ (24*q+10 ≤ v ∧ v < 24*q+11) by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · left; rw [pe7 q hq v (by omega), pe7 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(2, 3), by decide, Or.inl ⟨show 3 = 3 by omega, show 3+1 = 4 by omega⟩⟩
  · left; rw [pe16 q hq v (by omega), pe16 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(4, 5), by decide, Or.inl ⟨show 6*q-1 = 6*q-1 by omega, show 6*q-1+1 = 6*q by omega⟩⟩
  · left; rw [pe17 q hq v (by omega), pe17 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(7, 8), by decide, Or.inl ⟨show 6*q+3 = 6*q+3 by omega, show 6*q+3+1 = 6*q+4 by omega⟩⟩
  · left; rw [pe6 q hq v (by omega), pe6 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(11, 12), by decide, Or.inl ⟨show 6*q+7 = 6*q+7 by omega, show 6*q+7+1 = 6*q+8 by omega⟩⟩
  · left; rw [pe1 q hq v (by omega), pe1 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(14, 15), by decide, Or.inl ⟨show 12*q-1 = 12*q-1 by omega, show 12*q-1+1 = 12*q by omega⟩⟩
  · left; rw [pe0 q hq v (by omega), pe0 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(16, 17), by decide, Or.inl ⟨show 12*q+1 = 12*q+1 by omega, show 12*q+1+1 = 12*q+2 by omega⟩⟩
  · left; rw [pe15 q hq v (by omega), pe15 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(20, 21), by decide, Or.inl ⟨show 12*q+7 = 12*q+7 by omega, show 12*q+7+1 = 12*q+8 by omega⟩⟩
  · left; rw [pe3 q hq v (by omega), pe3 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(28, 29), by decide, Or.inl ⟨show 18*q+7 = 18*q+7 by omega, show 18*q+7+1 = 18*q+8 by omega⟩⟩
  · left; rw [pe2 q hq v (by omega), pe2 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(30, 31), by decide, Or.inl ⟨show 18*q+9 = 18*q+9 by omega, show 18*q+9+1 = 18*q+10 by omega⟩⟩
  · left; rw [pe18 q hq v (by omega), pe18 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(32, 33), by decide, Or.inl ⟨show 18*q+11 = 18*q+11 by omega, show 18*q+11+1 = 18*q+12 by omega⟩⟩
  · left; rw [pe5 q hq v (by omega), pe5 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(37, 38), by decide, Or.inl ⟨show 24*q+7 = 24*q+7 by omega, show 24*q+7+1 = 24*q+8 by omega⟩⟩
  · left; rw [pe9 q hq v (by omega), pe9 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(39, 40), by decide, Or.inl ⟨show 24*q+9 = 24*q+9 by omega, show 24*q+9+1 = 24*q+10 by omega⟩⟩
  · left; rw [pe4 q hq v (by omega), pe4 q hq (v+1) (by omega)]; unfold Br; omega

lemma hX (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ Xs (24*q+12), ¬ Br (1) (18*q-7) (pos q p.1) (pos q p.2) ∨ Pr (L q) nh p.1 p.2 :=
  List.forall_mem_cons.2 ⟨Or.inr ⟨(0, 41), by decide, Or.inl ⟨show 0 = 0 by omega, show 24*q+11 = 24*q+11 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(42, 43), by decide, Or.inl ⟨show 24*q+12 = 24*q+12 by omega, show 24*q+13 = 24*q+13 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(42, 44), by decide, Or.inl ⟨show 24*q+12 = 24*q+12 by omega, show 24*q+14 = 24*q+14 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(42, 45), by decide, Or.inl ⟨show 24*q+12 = 24*q+12 by omega, show 24*q+15 = 24*q+15 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (1) (18*q-7) (pos q (24*q+12)) (pos q (24*q+16)) by rw [pe12 q hq (24*q+12) (by omega), pe13 q hq (24*q+16) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (1) (18*q-7) (pos q (24*q+12)) (pos q (24*q+17)) by rw [pe12 q hq (24*q+12) (by omega), pe11 q hq (24*q+17) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(43, 44), by decide, Or.inl ⟨show 24*q+13 = 24*q+13 by omega, show 24*q+14 = 24*q+14 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(43, 45), by decide, Or.inl ⟨show 24*q+13 = 24*q+13 by omega, show 24*q+15 = 24*q+15 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(43, 46), by decide, Or.inl ⟨show 24*q+13 = 24*q+13 by omega, show 24*q+16 = 24*q+16 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(43, 47), by decide, Or.inl ⟨show 24*q+13 = 24*q+13 by omega, show 24*q+17 = 24*q+17 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(44, 45), by decide, Or.inl ⟨show 24*q+14 = 24*q+14 by omega, show 24*q+15 = 24*q+15 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (1) (18*q-7) (pos q (24*q+14)) (pos q (24*q+16)) by rw [pe14 q hq (24*q+14) (by omega), pe13 q hq (24*q+16) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(44, 47), by decide, Or.inl ⟨show 24*q+14 = 24*q+14 by omega, show 24*q+17 = 24*q+17 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(45, 46), by decide, Or.inl ⟨show 24*q+15 = 24*q+15 by omega, show 24*q+16 = 24*q+16 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (1) (18*q-7) (pos q (24*q+15)) (pos q (24*q+17)) by rw [pe10 q hq (24*q+15) (by omega), pe11 q hq (24*q+17) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(46, 47), by decide, Or.inl ⟨show 24*q+16 = 24*q+16 by omega, show 24*q+17 = 24*q+17 by omega⟩⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

lemma pos_inj (q : ℕ) (hq : 7 ≤ q) : ∀ v < 24*q+18, ∀ u < 24*q+18, pos q v = pos q u → v = u := by
  intro v hv u hu e
  rw [← (posP q hq v hv).2, e, (posP q hq u hu).2]

lemma x0_6 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+12) (L q 0) (L q 6) = 6*q+1 := by
  show xc (24*q+12) (0) (6*q+1) = _
  unfold xc df; split_ifs <;> omega

lemma x0_11 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+12) (L q 0) (L q 11) = 6*q+7 := by
  show xc (24*q+12) (0) (6*q+7) = _
  unfold xc df; split_ifs <;> omega

lemma x0_24 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+12) (L q 0) (L q 24) = 18*q+3 := by
  show xc (24*q+12) (0) (18*q+3) = _
  unfold xc df; split_ifs <;> omega

lemma x0_44 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+12) (L q 0) (L q 44) = 24*q+14 := by
  show xc (24*q+12) (0) (24*q+14) = _
  unfold xc df; split_ifs <;> omega

lemma x0_46 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+12) (L q 0) (L q 46) = 24*q+16 := by
  show xc (24*q+12) (0) (24*q+16) = _
  unfold xc df; split_ifs <;> omega

lemma x0_47 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+12) (L q 0) (L q 47) = 24*q+17 := by
  show xc (24*q+12) (0) (24*q+17) = _
  unfold xc df; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem result (q : ℕ) (hq : 7 ≤ q) : ∃ τ : Fin (24*q+12+6) → Perm (Fin (24*q+12+6)),
    TriRot (fun i j => Br (1) (18*q-7) i.val j.val) τ := by
  have B := bas q hq
  refine asm B 48 (L q) (by omega) (hL q hq) (show 24*q+17 < 24*q+12 + 6 by omega) T0 T1 new del ck (hold q hq B) (hnew q hq)
    W ?_ os fc (pos q) (fun v hv => (posP q hq v hv).1) (pos_inj q hq) _ _
    (adj_of (L q) (pos q) (P q) nh dh (J q) (Xs (24*q+12)) (by omega) (fun v hv => (posP q hq v hv).1) (fun v hv => (posP q hq v hv).2) (hN q hq) (hJ q hq) (h1 q hq) (h0 q hq)
      (hR q hq) (hX q hq) (.head _) (Xs2 _))
  intro a ha
  by_cases c0 : a = 0
  · subst c0; right
    refine ⟨show 0 < 24*q+12 by omega, by decide +kernel, 2, by unfold dom; omega, (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (24*q+12) (L q 0) (L q 44) by rw [x0_44 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (24*q+12) (L q 0) (L q 46) by rw [x0_46 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (24*q+12) (L q 0) (L q 47) by rw [x0_47 q hq]; omega), List.forall_mem_nil _⟩)⟩)⟩), ?_⟩
    intro R hR st al
    refine connH0 q hq R hR ?_ ?_ ?_ ?_
    · intro x hx n0 n1 n2
      have h := st x hx (List.forall_mem_cons.2 ⟨(show x ≠ xc (24*q+12) (L q 0) (L q 44) by rw [x0_44 q hq]; exact n0), (List.forall_mem_cons.2 ⟨(show x ≠ xc (24*q+12) (L q 0) (L q 46) by rw [x0_46 q hq]; exact n1), (List.forall_mem_cons.2 ⟨(show x ≠ xc (24*q+12) (L q 0) (L q 47) by rw [x0_47 q hq]; exact n2), List.forall_mem_nil _⟩)⟩)⟩)
      rw [show L q 0 % 2 = 0 from (show (0) % 2 = 0 by omega)] at h
      exact h
    · have h : R (xc (24*q+12) (L q 0) (L q 44)) (xc (24*q+12) (L q 0) (L q 6)) := al (44, 6) (by decide)
      rw [x0_44 q hq, x0_6 q hq] at h; exact h
    · have h : R (xc (24*q+12) (L q 0) (L q 46)) (xc (24*q+12) (L q 0) (L q 11)) := al (46, 11) (by decide)
      rw [x0_46 q hq, x0_11 q hq] at h; exact h
    · have h : R (xc (24*q+12) (L q 0) (L q 47)) (xc (24*q+12) (L q 0) (L q 24)) := al (47, 24) (by decide)
      rw [x0_47 q hq, x0_24 q hq] at h; exact h
  · skip
    left; exact (show ∀ a < 48, a ≠ 0 → W a = [] by decide) a ha c0

end C6.B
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
theorem tri_66 : ∃ τ : Fin 66 → Perm (Fin 66), TriRot (fun i j => Br 3 39 i.val j.val) τ := by
  refine rowsN 66 3 39 [199309691991253037656724973822724768832518280346983934763093292731107179577062012559381379154306827505788885276651730291861293364108616660204725517684886667264,99727960180230277215133028067590929906149696256785027034779076285722675314130203524739092715507239084762157628179595601691800700999274336921017972256713736192,123876580834535654581092251975926004846055920060043141199532304129231181070194275651605388694224493227599493997252533842231981366615382685210478309204312457234,120698974550660729715255240919312708784008899640614465341935573466395271520834347083892784766290589509920244148889633361682383105480192233220016050668702796595,171984321029569442361832991803373895692805756837663667884101407442717210877003956143371319539616204936293529108651963889959480977802839302301818626607283317511,6881139079924057159067053311625176159229449070446009349019694658222722651148379257926130578128111509445068027015610781299430971093626150774163098474382036790,155115087065101422829794475761542630535614869386081677598235519754855422290713527352975263781136290010349175598420533152150438794132890317700017801552171573812,113900126079654723217152880774639499826901484685833527041456645183140106977248576731673276634933593820539158460733805651734626031897801228098086257650703413794,82916403363036968683693711603011507791882456211874894324986100433508767755566022482825483955780531091590576061356786456072308279067849751387680281220790629431,209806269263272898954854086699023252906787379659443804873091457510873550988173138579710110761411330509983008522184829633497295664425331023042878918672641701938,206225866570358713937474965312522120741959695186626794392347740972599219479240356625491257849051477655270928467041406130804268057753204576407755522703101008430,48323789369592973961486201720044666840426405112863869468793700475446428707132220993830240415394262901467879420900776933220263519559830861882834636743492705302,134549556424087847118614016807923245212706820996860762671712304952532470982957560321579855005927648746100007444966994448701552441921003205421067762187976390189,161619450497914328014594809310217746676255998752050155875875726731032997696278287136887125539684960553723256475327427028495626523157898678015326601978920517386,175844034026820847705859700594424647469685832290383321992712884821765907249259935971412029230544866327480001469269553577408806074945723782383331680726782394408,72417981503471338278932192441631676497516967064928393436560702866269715373978251177655050960884380976352767853642073823775058348315864079789129740957499526205,27942926818449755100824502585936349420350499723273051812583415386062983950523058942390260567686677167433543395393050298552525425493008114180164755294384100912,110427971328492172911006720473441667451387979571260428140602369076498304262761051065365882775781826996520098461367819457669727905002898876709801701798690368064,14279422480401350627447089557214576903709433184893767239332732580706312170911711349230117232550484345070447571925729312677985835002746958242697266315608990506,203237810644623798606913361167848818576650000338632288244774845561414407901861885387871247346334103721219101643568203333742157464597706963190676709289671147038,17269736607573788551377593391409122086009185111889663064064858171553404759118601268531444473753692679641215625550676223886474799010431832180994472898467668240,151403440428107531720927187097268153965358596591281094498700971715706234905611757269851526124801298437424591785811948070335811088970962197489255931981448093207,34580160623484094786664331546524376136584280860431358965858704783355135590793893391514750463717295244520316582189855493515361570282119480674642150207253655849,158294055702761045871522472578057156218027100668050431504981399097780357334274762120597876876937243704457408139722585139102175179108781366049287434037933128211,137942304688172973889666362833465515902673935178017106487659533294029064469399049510988426717784408666597622056016543643970185668644657297868696202806303399718,41941940988550701914921839801629869527688371239501053734303826981466146966703315915611291984486665704795813475308603788499731958041655720329681621034850661640,182040690100128214490681675164334850045577930826741679364352642017434163783686763981067042079071315176647305333232403576706994290710694146537578538780461377547,106796604935746826094360096981379904624449637923545754906143580983187269759529290973401901676537241380153737463597789678966610397090536793762458224930302799364,196345727831294354372758619251871193498648051282858729513608489752867466803675141933056882646123178034125592725285121221323320862849128725672550693091457577741,65299222970042456855205796413581696779469737216189826228510958512014168634116776375808988162522354739639868410950014041511138196204201625677155586133395652873,24376496533348953276439669841697394072916154994688816759497838608201230263115631429893495950068510334707557614813665563856314196019340140991293235153122560545,178485946649850780333782401382743670867167866949076608409403676567631506271659159524542384324349663617403239031169084725337504958417686868734139814115450163202,96271206694273294596959331701062599421644460962319186690750299512480266322325449454159335209024352416275735296317326791465834841987575534601329959455924553509,141439549143062145954712320152827577835180104159535973187347332167223680477028314671826770545357990456000329572827029143071780033059191439963063697010188629796,31656679068690892439286184877192020296205155029600035296293643974363971456353393478957076256313591511399056117371324637635045810326764614976218945353945654298,131036192499066089758879226492055495157091149826082165811029553081698232432161645972569572064429214899383499331997618778237866288426720554123689957462894383380,52318004507694978941525947030188435377848999539684028123141247074992116726818369957826245965609449779940607779759934122609198898585325258935059572933554934587,21214255338801891541959659397805267949528208835389875860789512200536301641455286840267017746099025961478785329119170835903753504681298190162023268232254464039,144202347297457720697983817931945319184638342605433128956481627124008790097797042674528343937794106192976783670315128081459064939570621207973928222315275824956,3580882285567988687929854287104418798466325348654918860887333415237254111557724325274393328055277713997122706187278851601895815907803528056428515838780910883,76293264343175152273064251288218963658509461971474222652180306290129125862905857278785565066933061497858123939833742693026522216011581731154593968213156370744,89660583744656270917904321411170905440843895959875590472183010235600606632710199227955098851833612960299302704850980075572252421471440014016895221622696642622,127470129271478987174861881547601063584490340578065923164938014645944704760187193641459222222663669782623912093757366114581270624076315313093504008061072707084,37972229394328962535679612099801940042321189185937741585755710199859130450275049043766202357860911124596913791481474798896460140643705915085054600277734597941,79617138418909136556277334550049536731878343752499643273948627410684276272853115398925649308570950888556685211958083190551382301539771055794393234550156559133,165333620526591410140124975873499964586111932730354480041652125115777518653860323406422055507765789342550905642552533984230536530905698582330993368415557523205,213050389042895259316059901854282219110594238659549019833727781537635922249048006423038756111374921152440295876543129717560318364841305735288812716980159785987,55092695094556505836222056171259728763929396560868357433843793858789472369498274779204739639664940576763664913064003491761357100728229303573972564816238547514,148051005618078775812432673842927276961284864555706766594015863769824577138838350175619257525844645657033700250616134692044284775455752758043519952270520812561,67573443105631257520369353461396214696139809886245310364987469605516648917536527027516879906773530381390006692664850411196542779874233387724508276513838363,185377300708560171275313272083812608010498018209394031747036478261244626143546210347458400677566521003530021783324242415717823033264958842602402742601777036095,188983326110318698810141681944603203002492519219103833859545627785756854830605505278723038369996311350167891586342149216163022649979760105596651931718107599897,10820316856435339995165620250393084303332919458272943691427414115507356895249654303378006310971634386044830355521767313139053574785205649347892682864524598549,192308610823981206124634453270950209004616524080698071122989474177881069103840593162571180500698190760887377128497980240263754039406852364629869882287166667791,117522116824003179509503194824414769046905685809755936678836942987136450689670604730345153087545379780005499505703659022996080756355012569802556569189285890328,45133667881730104339649990097088660776268790735704078237757101855207337070117228896835958228693129002311695336870057215746035758705484457937876522179309414700,69453607362689948532168180368360360419483093389397402956394551566572750226211715289529485478686061071288301300006176921158185951458918716421367044791436197152,168241227711356015744008229157903600791972721824698317087250606527350280594532723865223298188460908530811734639660289924322217324898192610922331043834773641244,216685218403984244320295166837318604846019916603731102393347549223609964893309480794777256685531040493089238409381300215075295781325259330000995234037739234881,62522138303831059866649336154357585427966961993179990659659571545667612734023005249271082872660460144383024551918397052540801502751009890368232546287246445838,103108771352330254943092528838057657925390840309717161444009108022966561768968464996020595479921577443923546446210022868837157438352704779621042565069254171435,58674714845667853196460388325000918984874863604270716828983344137917296996301047027148665481905112715288398735270616123475860622826137809333517303305835578937,86306059645187305266615846096732602236378342005546319013818385017713538389862150513438905737019278624310457895212096400569637206552852720042378665185400926214,92674768435039442640086130722368896925285918025706012351233098896775792714068383331014683382160001340709686555334698932228257258578163593436973153219295459631,7408458910277037873474700161864850103223560623479434774320004960676832506963629038488516019917488362002102815774485603393094971675649076923906586182943,3047124706083164018321100130747649370663170108381841150876565711170054081394813630300340441495616558752856901130607160615358511319847421361555888058738481] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_90 : ∃ τ : Fin 90 → Perm (Fin 90), TriRot (fun i j => Br 16 62 i.val j.val) τ := by
  refine rowsN 90 16 62 [1447097646892588194232377720195847567355996314644924766584002192615919585892247078953529934177110346449364494132241938780297671612779477148023334136478557203052295782392209546420695103838165915930732094689817481641984,434887729469031050146659140408561700998704090257744392897746836168587881484618098807147008117296037768080173027646939852642573052700200997191649669130575652941194906478173495152805086186922232373070010279389950902272,1512823000075956053155714573325109325991954253128257170213323267283367105624205431087207108127797429244774797973447377021714393470105144561004000849585362209705173330563360616374158847080985217951482799375631008137264,1794091001760052171161034708195569857518596339675460983124571883507159403853065449985374981164513718454938854485851680151929585622382149413703936824228855162893259830774967937524769859748535084398957735273612510769996,1579749753557688963110494495877507584661097118238398809694173888659433959861853853948839719843745587118911123581378694944715004446455396254268378820818734573723221703912521700479124713136267042658767579466923971138358,824723889087134113488903696921797185885861401500618705536528772115307178104963242002917725509177994931904390892264709860993850055132187232783272571395303108560507878051872739231929162600228090677662545236221636975875,1687552933406528750818675252712229196101727750693066085788353210963813073489483092960832677825840895860503259076536644409271740104523460241952605963508030829068395366129843810938105523570096159304688982370073506096177,195013649366036231007837172995481299545002923119428807401410085849427836614603685913340301612831352396159503208849444484117215093221781115854207755379903566136894593009697752631124953113866506612713835018717460384514,1706557738788757419571862198892917161142442278405563774092320847426233086906236106136064973701036921698793757732831246800258151744299396934642178456309932581568293557338068554608949789977613209220355163695353386897686,1163809442568071106220489748399850991721092765465468659373489423746010136178669976705277394184937603162633269699075741238506438802225475236335157207307963435086989661814463855041038604649498285207672791254047280801808,906182768428327712564919127414825402662486472044903121389882446364800926052547295245966782182741218472539386038389617247342388263183098699589202099239549688989925401485076582183100727932291931583348222211305728122680,585862495868180321279280096927601197532732967958861472136590574699620061293295031129405742616421111897736687172272750419993535230612868193386521590406603934663218291973626621063248778070428371429131693714835459817807,1402915083964640588746372482152101574189603532972802924262673492749326701191351323595590881781241794717931858566481582005517759904659083377334086758110650502783648698418662899322331959323574421783291482249718783154199,1771875172213776133598958440499798245323982658898582893442538851443271406061965056495917247433590896058080402535817110291569196934031762261298835352277925837155826072596890920599263911093844684187192111510806454155051,1662314066776923861994957848784482813809300005680046088549715490465890520690216862926611570121652627913635526323286500490435187231284957780308789816855627277513639457580680304400028478974665144617910921861575587529748,1643195115427707976623884020255184219296658752988503697511493569759335440500433174984500320314830504079735223127046435347782621684361373694485189079756163354963217447807520780585850189520494180095343153822498368787540,240621385246350396783245797890269748136149217386211800744110664426507897438546318207742099575050912939267064411970844463073274098878498100508955707628429273107922510619343592273214838582786047828911718019778629353529,153607509989284854091427113068005270950363276282001377594338718446402567730150110097426001676893796203180389770694941443915240438671602848200537207404658677238370825515857242906639284445002010246890688477364717423880,1724500410309385363986681253062416503896089271201481989208491330662137766226763732970657826980672708668635791514111182511468688828102289171789964841668047150251522925791939196555073804548639177246962297619857473145116,1209160664599502672185138711217447167937265557858737155031218069608530255568200236877637893319728665737087844734403535451042941835347677895759198736746055243474931063751418286279433423863342530331194791471309802318673,1319941376696932897484996496015239851108006586612157944389946526749321022190886483907549536246217345176993534299101508532038682011099004943223088902867982192943960315748196997361552254684250462523405162628324781545765,349022548532349476665818621249829158669025032789958657344191522786761440585415563687521060533703287023632049070974451713791434289882579648435351142981115164958226401899041146818637767134833762592404778988949074024972,540915967763873029750000476111034725470477255912810370654120337725357843955239687062140222400057558345148941784603021276484477791682845737920220964141036947813928813646378923661575410830942544065127638382984840290884,1810417892198999579057149996049318081265418430971600754029670012191938679578579670376318779728077381109057128861400921210958496503771266406927195534068781022647508575450229721584865029273662435245569628217295194555191,1466118591038145722365497004188238016112732110129772985288521144042357063121247472554687045178781638737950648822332135155009875238308466142575331513357661322575538142476515840718843399048659872072629787705156763601163,1271690870676638695015854271517635519734999563606460134105282980493582556261104213144359342680694544558032992931802307896730507632145217350321491029705744543872872685254964819003017550473079869946615899134713755947335,46225165141317549628128237730573985435575357270669565823599528942481434243715270054511970564770710381388570556126348537290827762457924575095793887283302474872840726389764420016064222986606561185617804041398168523552,220025296547420437385119851692399242608880718123745031924809091645421977965324203938583870530593774620444431985567696422461288366200940362710860486816600352247139269616105331653658400106251682017817503627780493751329,647306479758571255639531517126887412336646541935869054798876927717907857397567765638800788603845729875851684361608389527281515282562767562176645698403234401505059699884627905015967161268665781205764452171793108185391,371755221177358207923903154923793240595729319907388359572099362247504483122892765357151288913122593022287394225715300105060443032328401437317272198667453702808461684390559827407423601422441523255995136527311183679573,1489586397232123605961893602765837744935936222215358557664689528085536080193481700281667282190605189549665526702900347340054013259923405721443390369562915730211377133585490632757031942865605030077240144782307366215975,738880546476178496455395502437130963927548990736095378030293595498572907641664804819818452238906000790829642354349757294813085383312599025541454744710918877700894359470444718414365793375274299613051608204781434981382,1837791640560788134847819338522561998757882568545182380338416439612968783224470424296593194265621865470304906544029425036360050792091736013349536607194862119701821408434176270334428006928796130720993087026854229583149,1422678418931824958221842526629163906058357976539890800646243652121329413889401825493881077293667309724608433249602549651245027468250972849643701400846657548960954667189620294150936812507351125707268388634306821495616,1232996247469573332938001925700104668581358194703590422090844041224862253126704403842956579166427283855345676246183119302521223891799476735748853848199594581367405163530721731397125184807718669264794660659308791930898,564078918406665079406290024272268378893922685332823252084162512629937688620471702811858389405865072568953041975587269103839830500727671779661291769943958106742031168094918625473478118095621098245278161695241146418200,1103629823945057832045566912945996496784170391240135023656211322865777226676653842356190365157475037858092510598101525491938761361674191131953155829399045259868775456754265278546156452077036404519663201602257243228712,928483418896811656630627451917041192210225032868094202491318001896609226192421009470990144520394850829189949017722131824821429174117641684729805986413538676973180726828207540437257003343876616211028486546635598675469,412065013065640741821968360634214054576507962278546568845543036552981377853221799070723826123308719394010155384567392971357012533172316153216457029313602271207827576265623386313618526919099935236586754870156011517986,393722491519869359717645410739674089666805658439780299713162957548663495820448930088208920154626620300296076039016787830475617526554072174348988216434157887329136738902788466625578293451812185268500415572064304838933,1595142475698651735773847553996847242938684893782923420279162299084693332734245919990387375356895616504728209728438086511302650002701769697332326064150855609556978186782304345869608222560976941048294844049596636538455,1294839059136964200964772796159071451421820174263182091599921776263524281076860906745799353643132742789268069223565982514675312575439653838375913138710364987388655070733274203245642862348221745327910505500526795117637,283891521530660176242115086902968887249578188524702203273131490217822300928021027979153347969190584724640939302417594036609625803860967748309089219095375766488698840428521659543136856920007172713084974759456356962904,89572944653482085053686380589874772955879931945944582135405605828361690862445881076877428628143453857409631470338507586711696217485249117978923745551518677315889579003971402320074094670970414814676317139940428102451,1192251661295594184439949136302330104794291548561021257732970190700720256966663339865364798760809142357810031381572365818665179873507401603821703159358138835162910815904961333211009628902269130392208583807363335602953,1747716337392005326162460880465962406057916624526647059426136879221088027220282570292092238023647547229581295200418287870788615368476480176369084587892934830004760567943284242579058274402740789456043175098907049201435,475364491780657103379428412728351664100300719299872937525720359450539588854333782063662240699765270599776966123842129773000221756530555313632641062456194858564482663315945197575633973038367938708829824198745197644307,1252867470545656129275310922172336992432573290082396797473967057931824558014620252992432288738938971956869910951417392582540452540392743233990761067850733328892384531180619564738676939933952375441330652945572905113644,27619356936179107159257628817346005181506109480395752355144233489234184456537579527856247881834000926550568928424503124818663995139366189273181467440737585430688044711707900202477396551690990178428865487839277633041,1364455303862740803205570929252797822414260459473629472747756678863678990904861378968553256724634379900461057909152971627072903355769412263026749286623862131789099319250478629073803702415158981073800857716078597770318,6249129044251415106485583711889145592372409829651071256884414839482088198450450472352357525071882297208150836611882132746051129412728129173199321039950459828381740834643787199837551371738643815232563301022589064970,800662107530480555844594063849232164350302857862272992515471741928985482776970647425538474453051554289310464291673470250167285347149898222137680422339929228841268803856226805861926974499269778155224230765315434035777,1618277893700209875661504507785353085973756504745428886369902342079936527490191814284578043585444622788699396474454839215327421309625551214180118354023896503916980425604132899126571639849545994834439403977762945584954,948278346634660396421063912824531832271225366961655926570931801116032741875816577729203537276095890533344654236676878226424601056446864740318134687818151833444558686537966193364896573202073531356579345056664341710141,519977599723990675144630312942135988575867292040736387701901742625652274634719723164677753461303981485600049948513113240866145268720289252309292344943251092089361233122416372379501082511552227431212002322666822774358,66165356621082846246265945329607748466168942718393845038253788786069960206474770955753033114942213605767463221022482942333271623261508330464900263303193282213372774607006762200695134328368027650876590364865867548490,1058783501646112380458280362409005755201913335103798216888125158493155945722688862403150070623498681218101740793658928575939621258578393514268320287894798309266552218697784150223607934611075043626494655405550176045862,262274046673776180165623744265067707485954554068321269453625207695315581294144158865954951095649732595781698095656401453800033921433548546281958537618069426897494907778963470987599218677082317593225862031682452855844,1127114409502903962980064296077182747502351900853588175937000385118582456595421318479704731472183681520852882609945722461121257654430265923764031448823511703840305934082408181043373333525989913110609832581723835352861,973588782879774339749445839488531805848688531596512021164014969296924842950442117363409402678113489847386474843117885285903365115048941287832357317164394327099792446170831846487416781198940956158777071406228002592338,693850725538429442291222305410698409043013328722679769253019830000139038182210691955375901396722571698442387431248328932447031462263693837491458215993425792617255153254554764698021151368853329991936268149950000280915,883469506752775140451527894842057539044562529690932246505908881854438587685909179229096257743540210442429487719626525418612523470993243642612100553713540489699628002599250041378368400512318562511178980347570403362842,846783621422777359478234341934659090501642204779348066988257972302838436944754293708891826332655319994826443276432524703039619120962475972009704022042952486300950725739589375958689407449893639666685747682581922726452,780710753936174038054543276266758312201527871174153334461676114010229258573131401167548809840366134554682244134338356946883404766045679867537302271569889863513081332864533571554808588643965467688740350216451950326313,1536299732807352077029934848969354542037650919106457472376767390141387765331295081924822827544526949622161218056241877258024398314835821000513366291418151915321838548655951829710233025644680265455257342672271572284988,112465731759546355980795534435784465730210276108360061352903884850402640094239243899242546922154912969167630633520572164251508405326158019670235145005997548801758717959810703799918061156110620207017741000058429058335,1337596044496689035075272610192563693234509829643160408997160833023671921898830145542149738945734536360200909953871213301229038922047972151921022584784302164155179312651274046925742263828269232496026145131471930021657,1551287781048370527300627008012417527916201358352539689546122331630078795403533355353650147765185441826359063164016331888271031709626371505260532877671898500430591131152250838689684122652254751596688376448006586377049,497762760560847050211491405661035429627997232019214916863319142104746542356411901573925140236715157905004146487008501770274324594249246901305229006858839524847264638688801303871403186320208148937883893247216945006596,1379097566095407849370839429479873235889554894334913033281329514834945242704355893937411113272203363076649701494658685010652391795322203229666361887552716691751701054215798834941853165537337731640914772700169251399998,1857126922646916782583540404426104601865853344091586454708473039782820949821535997248485248868099366004528540087585297254316249181926929355648366593094388227571970088845020152270362175970483618832858301079572536962875,992696558795715983073032627972979491690078330877861965154117068229566104438123174960309644253807445814395501066657487882635321822986599369877059947539735261950447928467628542493050795819390166446109310983805484080682,760932954985529797166296492934822439226273907616923531824107014953015309158868049098578040787615954442403177410351478624763301585771318709239149222273649319443738144931433487046763227247736862189806760480210041318414,626006494547431842661915984526268943266476597749574083166475888115473444863049367652164501358648911827249618787648670360493632771612708912553417515834768492052929133537034252376204474278721485489822009214072756583501,669866542684854006974482735056121240546548903535117366443366843003623659705679625648718413470744037236241025847437487750651562856661390483569962667666859551675068144602653265623218901901622479958342959773007715636543,717653182118442164553178766229165023361025641583061209669639639733678087012933927388811833760595693030851776128363911189150466819097780495062417399354386814580173723054489730617843447646329919039180687735491235550725,177688421039378171436631452644239417001304040875714509813570226541088866001273450644854602119516353689678004290202853471350368550296327753975501780187706940114764518013829575537946069019342978176446454447184878044707,457424435929515006373778593413963396740243493543140601240706086259663827358731135636160652909127325758728819274477287336961869310001250830157575010253366793389090876482061909688312501294032142046439358196666692228359,608847588161982818214693880819069935555803001588792733260758321043394475096599171398690172564978105870062528496401736161107917471031369741596841915105985564342965234375699750813706651634934805533934325795499297755206,1084441828036112268147136809276510759274143785026924013193176624587584085436185857918187020711305375563087653733691003336250701298133051904070230930788990958029727636101143862210436003339518912478139798793831045998408,1035873004015680629789463777506147794217797977881743952978157843328454146990187944445148051625102660525804696910888675999588726053857028410270364638248447296140018359228377651818905412091025735025564043808803323727170,1874888041328628306171198242095260707336406333847153742971652668932740746357197302393143854966430958051502449421945156684637754515167254407497606660685021521398189338822580190585635262378418511311999565844477532711497,329348059284896538242792527318094831445780751688328785541338042582943380789271923299638360828110568090281316764449295075683414466425752729766282061997439172453119976618919817643661812426227268892671841582572473894224,131133883566315887841309922392766025123831220689883896653879014206423428920145508213662764377619887334824623288954524248111043889427059825422057332587081072453482141670325898210727082347790837268673137944201189803566,306870780696748469454570175794397363557825093435949822583284670742367684397042912279455975349166410705186464891262056166520796175475254162138347659950116792830689256508959839797344389434212159806928241484097892532043,863270819826046548268416573856690610743817733552546547532502702014368383122975523976417561398315265396197668765919647631662382926123521536053934951493756716940036826780489968546996256226563253952681939654259533107765,1147298761759893907057652229027122000634131470232088175307460244123600689205465417735012490883408498966269633099924767598521325847015303291587843263348548466789511745084519393675460115865720286597094941596236915215887,1012639282991237188601282296471625586552040331554070055770886555937150924827014753942859466830347165047812177926275374685711120036632991722481412375239668963142866095286647357529418500971583906423206122050376406079774,56902626835892681423248864365476300530917143878669698479638437819458398813573885345624204731016944943852975968755728406498098598745260613627436709041918460757378235967820302146535938044673878318300444490022211,26719493879789031017163398593737348289938232378193523899655435164527132565771369710406777999695224451909919127680861315744071791458269762330863347779916043017596573636183320425179316039198593323686562958163980338] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_114 : ∃ τ : Fin 114 → Perm (Fin 114), TriRot (fun i j => Br 1 65 i.val j.val) τ := by
  refine fixed 114 1 65 108 2
    [(48,2,true),(32,16,true),(80,2,true),(56,24,true),(106,2,true),(84,20,true),(28,4,true),(0,4,true),(109,1,true),(104,2,true),(111,1,true),(113,1,true),(108,1,true),(112,1,true),(110,1,true),(55,6,false),(23,20,false),(27,4,false),(82,2,true)]
    [[(2,10),(3,8),(4,58),(5,64),(6,4),(7,68),(8,106),(9,72),(10,83),(11,76),(12,33),(13,80),(14,85),(15,84),(16,35),(17,88),(18,87),(19,92),(20,37),(21,96),(22,89),(23,105),(24,39),(26,91),(27,79),(28,41),(29,60),(30,93),(32,43),(33,5),(34,95),(35,14),(36,45),(37,18),(38,97),(39,22),(40,47),(41,26),(42,99),(43,30),(44,49),(45,34),(46,101),(47,38),(48,77),(49,42),(50,54),(51,53),(52,6),(53,50),(54,104),(55,62),(56,27),(57,66),(58,3),(59,70),(60,55),(61,74),(62,56),(63,78),(64,57),(65,82),(66,7),(67,86),(68,59),(69,90),(70,9),(71,94),(72,61),(73,98),(74,11),(76,63),(78,13),(79,52),(80,65),(82,15),(84,67),(85,12),(86,17),(87,16),(88,69),(89,20),(90,19),(91,24),(92,71),(93,28),(94,21),(95,32),(96,73),(97,36),(98,100),(99,40),(100,103),(101,44),(102,46),(103,48),(104,2),(105,51),(106,102)],[(2,57),(3,26),(4,66),(5,105),(6,30),(7,53),(8,68),(9,51),(10,32),(11,49),(12,70),(13,47),(14,34),(15,45),(16,72),(17,43),(18,82),(19,41),(20,94),(21,39),(22,98),(23,37),(24,102),(25,35),(26,44),(28,24),(29,56),(30,8),(31,79),(32,12),(34,18),(35,23),(36,52),(37,21),(38,50),(39,19),(40,48),(41,17),(42,46),(43,15),(44,42),(45,13),(46,6),(47,11),(48,10),(49,9),(50,14),(51,7),(52,81),(53,5),(54,3),(55,106),(56,92),(57,54),(58,96),(59,103),(60,100),(61,101),(62,104),(63,99),(64,90),(65,97),(66,2),(67,95),(68,62),(69,93),(70,60),(71,91),(72,58),(73,89),(74,88),(75,87),(76,86),(78,84),(80,75),(81,29),(82,85),(84,4),(86,78),(87,73),(88,76),(89,71),(90,16),(91,69),(92,74),(93,67),(94,36),(95,65),(96,20),(97,63),(98,38),(99,61),(100,22),(101,59),(102,40),(103,28),(104,80),(105,55),(106,64)]]
    [[(25,112),(31,109),(75,111),(77,110),(81,108),(83,113),(108,23),(109,81),(110,31),(111,29),(112,75),(113,25)],[(27,109),(33,112),(77,110),(79,111),(83,113),(85,108),(108,27),(109,77),(110,31),(111,33),(112,83),(113,25)]]
    [[81,85],[31,27],[77,77],[75,79],[25,33],[83,83]]
    [(0,4,3),(0,54,107),(0,55,56),(0,58,108),(0,62,29),(0,81,58),(0,107,104),(0,110,25),(0,111,62),(0,112,109),(0,113,75),(1,4,108),(1,86,28),(1,108,27),(3,4,58),(3,30,80),(4,50,111),(4,79,50),(4,106,105),(23,24,76),(23,30,24),(23,108,109),(24,28,27),(24,79,80),(24,86,55),(24,110,86),(25,102,56),(25,110,113),(27,28,82),(27,54,104),(27,106,109),(27,109,111),(28,32,31),(28,78,51),(28,81,82),(28,86,108),(28,108,78),(29,106,111),(29,111,110),(30,76,111),(30,83,84),(30,105,76),(30,109,80),(31,32,86),(31,109,110),(44,48,47),(44,75,102),(44,102,109),(47,48,102),(47,111,112),(49,50,102),(49,56,50),(50,100,75),(50,103,104),(50,105,106),(50,109,108),(50,113,100),(51,54,108),(51,108,77),(54,77,104),(54,109,77),(55,62,56),(56,102,110),(56,113,112),(75,109,112),(75,113,109),(78,82,81),(79,86,80),(79,108,111),(79,111,109),(80,84,83),(80,112,111),(81,84,108),(81,108,107),(81,112,113),(100,104,103),(106,110,108),(108,110,111),(109,113,110)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_138 : ∃ τ : Fin 138 → Perm (Fin 138), TriRot (fun i j => Br 1 83 i.val j.val) τ := by
  refine fixed 138 1 83 132 2
    [(60,2,true),(38,22,true),(98,2,true),(68,30,true),(130,2,true),(102,26,true),(34,4,true),(0,4,true),(133,1,true),(128,2,true),(135,1,true),(137,1,true),(132,1,true),(136,1,true),(134,1,true),(67,6,false),(29,26,false),(33,4,false),(100,2,true)]
    [[(2,10),(3,8),(4,70),(5,76),(6,4),(7,80),(8,130),(9,84),(10,101),(11,88),(12,39),(13,92),(14,103),(15,96),(16,41),(17,100),(18,105),(19,104),(20,43),(21,108),(22,107),(23,112),(24,45),(25,116),(26,109),(27,120),(28,47),(29,129),(30,111),(32,49),(33,97),(34,113),(35,72),(36,51),(38,115),(39,5),(40,53),(41,14),(42,117),(43,18),(44,55),(45,22),(46,119),(47,26),(48,57),(49,30),(50,121),(51,34),(52,59),(53,38),(54,123),(55,42),(56,61),(57,46),(58,125),(59,50),(60,95),(61,54),(62,66),(63,65),(64,6),(65,62),(66,128),(67,74),(68,33),(69,78),(70,3),(71,82),(72,67),(73,86),(74,68),(75,90),(76,69),(77,94),(78,7),(79,98),(80,71),(81,102),(82,9),(83,106),(84,73),(85,110),(86,11),(87,114),(88,75),(89,118),(90,13),(91,122),(92,77),(94,15),(96,79),(97,64),(98,17),(100,81),(102,19),(103,12),(104,83),(105,16),(106,21),(107,20),(108,85),(109,24),(110,23),(111,28),(112,87),(113,32),(114,25),(115,36),(116,89),(117,40),(118,27),(119,44),(120,91),(121,48),(122,124),(123,52),(124,127),(125,56),(126,58),(127,60),(128,2),(129,63),(130,126)],[(2,69),(3,32),(4,80),(5,129),(6,36),(7,65),(8,82),(9,63),(10,38),(11,61),(12,84),(13,59),(14,40),(15,57),(16,86),(17,55),(18,42),(19,53),(20,88),(21,51),(22,100),(23,49),(24,114),(25,47),(26,118),(27,45),(28,122),(29,43),(30,126),(31,41),(32,54),(34,30),(35,68),(36,8),(37,97),(38,12),(40,16),(41,29),(42,22),(43,27),(44,64),(45,25),(46,62),(47,23),(48,60),(49,21),(50,58),(51,19),(52,56),(53,17),(54,52),(55,15),(56,6),(57,13),(58,10),(59,11),(60,14),(61,9),(62,18),(63,7),(64,99),(65,5),(66,3),(67,130),(68,112),(69,66),(70,116),(71,127),(72,120),(73,125),(74,124),(75,123),(76,128),(77,121),(78,110),(79,119),(80,2),(81,117),(82,76),(83,115),(84,74),(85,113),(86,72),(87,111),(88,70),(89,109),(90,108),(91,107),(92,106),(93,105),(94,104),(96,102),(98,93),(99,35),(100,103),(102,4),(104,96),(105,91),(106,94),(107,89),(108,92),(109,87),(110,20),(111,85),(112,90),(113,83),(114,44),(115,81),(116,24),(117,79),(118,46),(119,77),(120,26),(121,75),(122,48),(123,73),(124,28),(125,71),(126,50),(127,34),(128,98),(129,67),(130,78)]]
    [[(31,136),(37,133),(93,135),(95,134),(99,132),(101,137),(132,29),(133,99),(134,37),(135,35),(136,93),(137,31)],[(33,133),(39,136),(95,134),(97,135),(101,137),(103,132),(132,33),(133,95),(134,37),(135,39),(136,101),(137,31)]]
    [[99,103],[37,33],[95,95],[93,97],[31,39],[101,101]]
    [(0,4,3),(0,66,131),(0,67,68),(0,70,132),(0,74,35),(0,99,70),(0,131,128),(0,134,31),(0,135,74),(0,136,133),(0,137,93),(1,4,132),(1,104,34),(1,132,33),(3,4,70),(3,36,98),(4,62,135),(4,97,62),(4,130,129),(29,30,94),(29,36,30),(29,132,133),(30,34,33),(30,97,98),(30,104,67),(30,134,104),(31,126,68),(31,134,137),(33,34,100),(33,66,128),(33,130,133),(33,133,135),(34,38,37),(34,96,63),(34,99,100),(34,104,132),(34,132,96),(35,130,135),(35,135,134),(36,94,135),(36,101,102),(36,129,94),(36,133,98),(37,38,104),(37,133,134),(56,60,59),(56,93,126),(56,126,133),(59,60,126),(59,135,136),(61,62,126),(61,68,62),(62,124,93),(62,127,128),(62,129,130),(62,133,132),(62,137,124),(63,66,132),(63,132,95),(66,95,128),(66,133,95),(67,74,68),(68,126,134),(68,137,136),(93,133,136),(93,137,133),(96,100,99),(97,104,98),(97,132,135),(97,135,133),(98,102,101),(98,136,135),(99,102,132),(99,132,131),(99,136,137),(124,128,127),(130,134,132),(132,134,135),(133,137,134)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_162 : ∃ τ : Fin 162 → Perm (Fin 162), TriRot (fun i j => Br 1 101 i.val j.val) τ := by
  refine fixed 162 1 101 156 2
    [(72,2,true),(44,28,true),(116,2,true),(80,36,true),(154,2,true),(120,32,true),(40,4,true),(0,4,true),(157,1,true),(152,2,true),(159,1,true),(161,1,true),(156,1,true),(160,1,true),(158,1,true),(79,6,false),(35,32,false),(39,4,false),(118,2,true)]
    [[(2,10),(3,8),(4,82),(5,88),(6,4),(7,92),(8,154),(9,96),(10,119),(11,100),(12,45),(13,104),(14,121),(15,108),(16,47),(17,112),(18,123),(19,116),(20,49),(21,120),(22,125),(23,124),(24,51),(25,128),(26,127),(27,132),(28,53),(29,136),(30,129),(31,140),(32,55),(33,144),(34,131),(35,153),(36,57),(38,133),(39,115),(40,59),(41,84),(42,135),(44,61),(45,5),(46,137),(47,14),(48,63),(49,18),(50,139),(51,22),(52,65),(53,26),(54,141),(55,30),(56,67),(57,34),(58,143),(59,38),(60,69),(61,42),(62,145),(63,46),(64,71),(65,50),(66,147),(67,54),(68,73),(69,58),(70,149),(71,62),(72,113),(73,66),(74,78),(75,77),(76,6),(77,74),(78,152),(79,86),(80,39),(81,90),(82,3),(83,94),(84,79),(85,98),(86,80),(87,102),(88,81),(89,106),(90,7),(91,110),(92,83),(93,114),(94,9),(95,118),(96,85),(97,122),(98,11),(99,126),(100,87),(101,130),(102,13),(103,134),(104,89),(105,138),(106,15),(107,142),(108,91),(109,146),(110,17),(112,93),(114,19),(115,76),(116,95),(118,21),(120,97),(121,12),(122,23),(123,16),(124,99),(125,20),(126,25),(127,24),(128,101),(129,28),(130,27),(131,32),(132,103),(133,36),(134,29),(135,40),(136,105),(137,44),(138,31),(139,48),(140,107),(141,52),(142,33),(143,56),(144,109),(145,60),(146,148),(147,64),(148,151),(149,68),(150,70),(151,72),(152,2),(153,75),(154,150)],[(2,81),(3,38),(4,94),(5,153),(6,42),(7,77),(8,96),(9,75),(10,44),(11,73),(12,98),(13,71),(14,46),(15,69),(16,100),(17,67),(18,48),(19,65),(20,102),(21,63),(22,50),(23,61),(24,104),(25,59),(26,118),(27,57),(28,134),(29,55),(30,138),(31,53),(32,142),(33,51),(34,146),(35,49),(36,150),(37,47),(38,64),(40,36),(41,80),(42,8),(43,115),(44,12),(46,16),(47,35),(48,20),(49,33),(50,26),(51,31),(52,76),(53,29),(54,74),(55,27),(56,72),(57,25),(58,70),(59,23),(60,68),(61,21),(62,66),(63,19),(64,62),(65,17),(66,6),(67,15),(68,10),(69,13),(70,14),(71,11),(72,18),(73,9),(74,22),(75,7),(76,117),(77,5),(78,3),(79,154),(80,132),(81,78),(82,136),(83,151),(84,140),(85,149),(86,144),(87,147),(88,148),(89,145),(90,152),(91,143),(92,130),(93,141),(94,2),(95,139),(96,90),(97,137),(98,88),(99,135),(100,86),(101,133),(102,84),(103,131),(104,82),(105,129),(106,128),(107,127),(108,126),(109,125),(110,124),(111,123),(112,122),(114,120),(116,111),(117,41),(118,121),(120,4),(122,114),(123,109),(124,112),(125,107),(126,110),(127,105),(128,108),(129,103),(130,24),(131,101),(132,106),(133,99),(134,52),(135,97),(136,28),(137,95),(138,54),(139,93),(140,30),(141,91),(142,56),(143,89),(144,32),(145,87),(146,58),(147,85),(148,34),(149,83),(150,60),(151,40),(152,116),(153,79),(154,92)]]
    [[(37,160),(43,157),(111,159),(113,158),(117,156),(119,161),(156,35),(157,117),(158,43),(159,41),(160,111),(161,37)],[(39,157),(45,160),(113,158),(115,159),(119,161),(121,156),(156,39),(157,113),(158,43),(159,45),(160,119),(161,37)]]
    [[117,121],[43,39],[113,113],[111,115],[37,45],[119,119]]
    [(0,4,3),(0,78,155),(0,79,80),(0,82,156),(0,86,41),(0,117,82),(0,155,152),(0,158,37),(0,159,86),(0,160,157),(0,161,111),(1,4,156),(1,122,40),(1,156,39),(3,4,82),(3,42,116),(4,74,159),(4,115,74),(4,154,153),(35,36,112),(35,42,36),(35,156,157),(36,40,39),(36,115,116),(36,122,79),(36,158,122),(37,150,80),(37,158,161),(39,40,118),(39,78,152),(39,154,157),(39,157,159),(40,44,43),(40,114,75),(40,117,118),(40,122,156),(40,156,114),(41,154,159),(41,159,158),(42,112,159),(42,119,120),(42,153,112),(42,157,116),(43,44,122),(43,157,158),(68,72,71),(68,111,150),(68,150,157),(71,72,150),(71,159,160),(73,74,150),(73,80,74),(74,148,111),(74,151,152),(74,153,154),(74,157,156),(74,161,148),(75,78,156),(75,156,113),(78,113,152),(78,157,113),(79,86,80),(80,150,158),(80,161,160),(111,157,160),(111,161,157),(114,118,117),(115,122,116),(115,156,159),(115,159,157),(116,120,119),(116,160,159),(117,120,156),(117,156,155),(117,160,161),(148,152,151),(154,158,156),(156,158,159),(157,161,158)] ?_
  decide +kernel

end C7
end

section
open OMA.S_oeis_a394083
/-- The cycle complement of order `n`, n % 24 = 18, has a rotation with the step's number of faces. -/
theorem famB (n : ℕ) (hn : 43 ≤ n) (h : n % 24 = 18) :
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 3) / 3 := by
  have G : ∃ b1 b2, 1 ≤ b1 ∧ b1 + 2 ≤ b2 ∧ b2 + 3 ≤ n ∧ ∃ τ : Fin n → Equiv.Perm (Fin n), TriRot (fun i j => C7.Br b1 b2 i.val j.val) τ := by
    rcases (show n = 66 ∨ n = 90 ∨ n = 114 ∨ n = 138 ∨ n = 162 ∨ 186 ≤ n by omega) with e | e | e | e | e | e
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_66⟩ <;> omega
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_90⟩ <;> omega
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_114⟩ <;> omega
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_138⟩ <;> omega
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_162⟩ <;> omega
    · obtain ⟨q, rfl⟩ : ∃ q, n = 24*q+12+6 := ⟨(n-18)/24, by omega⟩
      refine ⟨_, _, ?_, ?_, ?_, C6.B.result q (by omega)⟩ <;> omega
  obtain ⟨b1, b2, h1, h2, h3, τ, hτ⟩ := G
  obtain ⟨r, hr, hf⟩ := Del.cycle_of_br (by omega) ⟨h1, h2, h3⟩ τ hτ.cyc hτ.supp hτ.tri
  exact ⟨r, hr, by omega⟩
end

end Cyc3B

theorem OMA.solution : OMA.R_oeis_a394083_R1_H3_R1_H2_R1.H2 := by
  intro n hn h
  exact Cyc3B.famB n hn h
