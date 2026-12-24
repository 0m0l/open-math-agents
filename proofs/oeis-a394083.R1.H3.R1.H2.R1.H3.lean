import OMAReductions.R_oeis_a394083_R1_H3_R1_H2_R1
import Mathlib

-- Step oeis-a394083.R1.H3.R1.H2.R1.H3: hypothesis H3 of reduction oeis-a394083.R1.H3.R1.H2.R1
-- Credit: @doncan-orozco

/-! The complement of the n-cycle for n % 36 = 15. A cyclic pattern of index two or three on a ring
with six further vertices, patched, gives a triangular rotation system of K_n minus three paths; deleting three
disjoint edges leaves the cycle complement with the required number of faces. Small orders are given as tables. -/

namespace Cyc3C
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
namespace C3.C
open C7

def ph0 (q x : ℕ) : ℕ :=
  if x < 21*q+5 then
    if x < 12*q+2 then
      if x < 6*q+2 then
        if 2 ≤ x ∧ x ≤ 6*q-4 ∧ (x-(2))%2 = 0 then 9*q+3 + 1*((x-(2))/2) else
        if 3 ≤ x ∧ x ≤ 6*q-3 ∧ (x-(3))%2 = 0 then 15*q+6 + 1*((x-(3))/2) else
        if x = 6*q-2 then 30*q+6 else
        if x = 6*q-1 then 24*q+4 else
        if x = 6*q then 30*q+7 else
        if x = 6*q+1 then 36*q+10 else
        x
      else
        if 6*q+4 ≤ x ∧ x ≤ 9*q+1 ∧ ((9*q+1)-x)%1 = 0 then 36*q+7 - 2*(((9*q+1)-x)) else
        if 9*q+3 ≤ x ∧ x ≤ 12*q ∧ (x-(9*q+3))%1 = 0 then 3 + 2*((x-(9*q+3))) else
        if x = 6*q+3 then 12*q+1 else
        if x = 12*q+1 then 24*q+5 else
        if x = 9*q+2 then 24*q+6 else
        if x = 6*q+2 then 12*q+2 else
        x
    else
      if x < 15*q+5 then
        if 12*q+6 ≤ x ∧ x ≤ 15*q+3 ∧ ((15*q+3)-x)%1 = 0 then 36*q+6 - 2*(((15*q+3)-x)) else
        if x = 12*q+2 then 6*q else
        if x = 12*q+3 then 21*q+5 else
        if x = 12*q+5 then 30*q+8 else
        if x = 15*q+4 then 27*q+7 else
        if x = 12*q+4 then 36*q+12 else
        x
      else
        if 15*q+5 ≤ x ∧ x ≤ 18*q+2 ∧ (x-(15*q+5))%1 = 0 then 15*q+3 - 1*((x-(15*q+5))) else
        if 18*q+6 ≤ x ∧ x ≤ 21*q+3 ∧ ((21*q+3)-x)%1 = 0 then 21*q+6 + 1*(((21*q+3)-x)) else
        if x = 18*q+3 then 12*q+5 else
        if x = 18*q+4 then 9*q+2 else
        if x = 18*q+5 then 36*q+11 else
        if x = 21*q+4 then 36*q+14 else
        x
  else
    if x < 30*q+8 then
      if x < 24*q+8 then
        if 21*q+6 ≤ x ∧ x ≤ 24*q+3 ∧ (x-(21*q+6))%1 = 0 then 2 + 2*((x-(21*q+6))) else
        if x = 24*q+7 then 30*q+9 else
        if x = 24*q+4 then 6*q-2 else
        if x = 24*q+5 then 9*q+1 else
        if x = 21*q+5 then 12*q+4 else
        if x = 24*q+6 then 15*q+4 else
        x
      else
        if 24*q+9 ≤ x ∧ x ≤ 27*q+6 ∧ ((27*q+6)-x)%1 = 0 then 27*q+8 + 1*(((27*q+6)-x)) else
        if 27*q+9 ≤ x ∧ x ≤ 30*q+6 ∧ (x-(27*q+9))%1 = 0 then 27*q+6 - 1*((x-(27*q+9))) else
        if x = 30*q+7 then 6*q-1 else
        if x = 27*q+7 then 12*q+3 else
        if x = 27*q+8 then 36*q+9 else
        if x = 24*q+8 then 36*q+13 else
        x
    else
      if x < 36*q+8 then
        if 30*q+12 ≤ x ∧ x ≤ 36*q+6 ∧ ((36*q+6)-x)%2 = 0 then 9*q - 1*(((36*q+6)-x)/2) else
        if 30*q+13 ≤ x ∧ x ≤ 36*q+7 ∧ ((36*q+7)-x)%2 = 0 then 21*q+4 - 1*(((36*q+7)-x)/2) else
        if x = 30*q+9 then 6*q+2 else
        if x = 30*q+11 then 18*q+6 else
        if x = 30*q+10 then 15*q+5 else
        if x = 30*q+8 then 24*q+7 else
        x
      else
        if x = 36*q+9 then 30*q+10 else
        if x = 36*q+10 then 30*q+11 else
        if x = 36*q+11 then 6*q+1 else
        if x = 36*q+12 then 18*q+5 else
        if x = 36*q+13 then 18*q+4 else
        if x = 36*q+14 then 24*q+8 else
        x

def ph1 (q x : ℕ) : ℕ :=
  if x < 21*q+5 then
    if x < 12*q+2 then
      if x < 6*q+2 then
        if 2 ≤ x ∧ x ≤ 6*q-4 ∧ (x-(2))%2 = 0 then 9*q+3 + 1*((x-(2))/2) else
        if 3 ≤ x ∧ x ≤ 6*q-3 ∧ (x-(3))%2 = 0 then 15*q+6 + 1*((x-(3))/2) else
        if x = 6*q+1 then 30*q+7 else
        if x = 6*q then 12*q+3 else
        if x = 6*q-1 then 36*q+9 else
        if x = 6*q-2 then 36*q+12 else
        x
      else
        if 6*q+4 ≤ x ∧ x ≤ 9*q+1 ∧ ((9*q+1)-x)%1 = 0 then 36*q+7 - 2*(((9*q+1)-x)) else
        if 9*q+3 ≤ x ∧ x ≤ 12*q ∧ (x-(9*q+3))%1 = 0 then 3 + 2*((x-(9*q+3))) else
        if x = 6*q+2 then 12*q+2 else
        if x = 12*q+1 then 6*q+2 else
        if x = 9*q+2 then 24*q+6 else
        if x = 6*q+3 then 30*q+9 else
        x
    else
      if x < 15*q+5 then
        if 12*q+6 ≤ x ∧ x ≤ 15*q+3 ∧ ((15*q+3)-x)%1 = 0 then 36*q+6 - 2*(((15*q+3)-x)) else
        if x = 12*q+5 then 18*q+4 else
        if x = 12*q+4 then 24*q+8 else
        if x = 12*q+3 then 21*q+5 else
        if x = 15*q+4 then 27*q+7 else
        if x = 12*q+2 then 6*q+1 else
        x
      else
        if 15*q+5 ≤ x ∧ x ≤ 18*q+2 ∧ (x-(15*q+5))%1 = 0 then 15*q+3 - 1*((x-(15*q+5))) else
        if 18*q+6 ≤ x ∧ x ≤ 21*q+3 ∧ ((21*q+3)-x)%1 = 0 then 21*q+6 + 1*(((21*q+3)-x)) else
        if x = 18*q+3 then 12*q+5 else
        if x = 21*q+4 then 6*q-1 else
        if x = 18*q+4 then 6*q else
        if x = 18*q+5 then 36*q+13 else
        x
  else
    if x < 30*q+8 then
      if x < 24*q+8 then
        if 21*q+6 ≤ x ∧ x ≤ 24*q+3 ∧ (x-(21*q+6))%1 = 0 then 2 + 2*((x-(21*q+6))) else
        if x = 24*q+5 then 9*q+1 else
        if x = 21*q+5 then 9*q+2 else
        if x = 24*q+7 then 30*q+10 else
        if x = 24*q+6 then 30*q+6 else
        if x = 24*q+4 then 36*q+10 else
        x
      else
        if 24*q+9 ≤ x ∧ x ≤ 27*q+6 ∧ ((27*q+6)-x)%1 = 0 then 27*q+8 + 1*(((27*q+6)-x)) else
        if 27*q+9 ≤ x ∧ x ≤ 30*q+6 ∧ (x-(27*q+9))%1 = 0 then 27*q+6 - 1*((x-(27*q+9))) else
        if x = 24*q+8 then 30*q+11 else
        if x = 27*q+8 then 15*q+4 else
        if x = 27*q+7 then 18*q+5 else
        if x = 30*q+7 then 24*q+7 else
        x
    else
      if x < 36*q+8 then
        if 30*q+12 ≤ x ∧ x ≤ 36*q+6 ∧ ((36*q+6)-x)%2 = 0 then 9*q - 1*(((36*q+6)-x)/2) else
        if 30*q+13 ≤ x ∧ x ≤ 36*q+7 ∧ ((36*q+7)-x)%2 = 0 then 21*q+4 - 1*(((36*q+7)-x)/2) else
        if x = 30*q+11 then 18*q+6 else
        if x = 30*q+9 then 12*q+4 else
        if x = 30*q+8 then 36*q+11 else
        if x = 30*q+10 then 36*q+14 else
        x
      else
        if x = 36*q+9 then 24*q+4 else
        if x = 36*q+10 then 30*q+8 else
        if x = 36*q+11 then 12*q+1 else
        if x = 36*q+12 then 24*q+5 else
        if x = 36*q+13 then 6*q-2 else
        if x = 36*q+14 then 15*q+5 else
        x

def ph2 (q x : ℕ) : ℕ :=
  if x < 21*q+5 then
    if x < 12*q+2 then
      if x < 6*q+2 then
        if 2 ≤ x ∧ x ≤ 6*q-4 ∧ (x-(2))%2 = 0 then 9*q+3 + 1*((x-(2))/2) else
        if 3 ≤ x ∧ x ≤ 6*q-3 ∧ (x-(3))%2 = 0 then 15*q+6 + 1*((x-(3))/2) else
        if x = 6*q+1 then 18*q+6 else
        if x = 6*q then 30*q+7 else
        if x = 6*q-1 then 30*q+6 else
        if x = 6*q-2 then 36*q+10 else
        x
      else
        if 6*q+4 ≤ x ∧ x ≤ 9*q+1 ∧ ((9*q+1)-x)%1 = 0 then 36*q+7 - 2*(((9*q+1)-x)) else
        if 9*q+3 ≤ x ∧ x ≤ 12*q ∧ (x-(9*q+3))%1 = 0 then 3 + 2*((x-(9*q+3))) else
        if x = 9*q+2 then 24*q+6 else
        if x = 6*q+3 then 12*q+2 else
        if x = 6*q+2 then 12*q+3 else
        if x = 12*q+1 then 36*q+14 else
        x
    else
      if x < 15*q+5 then
        if 12*q+6 ≤ x ∧ x ≤ 15*q+3 ∧ ((15*q+3)-x)%1 = 0 then 36*q+6 - 2*(((15*q+3)-x)) else
        if x = 12*q+4 then 24*q+5 else
        if x = 15*q+4 then 27*q+7 else
        if x = 12*q+3 then 21*q+5 else
        if x = 12*q+2 then 6*q else
        if x = 12*q+5 then 36*q+9 else
        x
      else
        if 15*q+5 ≤ x ∧ x ≤ 18*q+2 ∧ (x-(15*q+5))%1 = 0 then 15*q+3 - 1*((x-(15*q+5))) else
        if 18*q+6 ≤ x ∧ x ≤ 21*q+3 ∧ ((21*q+3)-x)%1 = 0 then 21*q+6 + 1*(((21*q+3)-x)) else
        if x = 18*q+5 then 30*q+10 else
        if x = 21*q+4 then 15*q+5 else
        if x = 18*q+3 then 24*q+4 else
        if x = 18*q+4 then 36*q+12 else
        x
  else
    if x < 30*q+8 then
      if x < 24*q+8 then
        if 21*q+6 ≤ x ∧ x ≤ 24*q+3 ∧ (x-(21*q+6))%1 = 0 then 2 + 2*((x-(21*q+6))) else
        if x = 24*q+4 then 6*q-2 else
        if x = 24*q+7 then 30*q+9 else
        if x = 21*q+5 then 12*q+4 else
        if x = 24*q+5 then 18*q+5 else
        if x = 24*q+6 then 30*q+8 else
        x
      else
        if 24*q+9 ≤ x ∧ x ≤ 27*q+6 ∧ ((27*q+6)-x)%1 = 0 then 27*q+8 + 1*(((27*q+6)-x)) else
        if 27*q+9 ≤ x ∧ x ≤ 30*q+6 ∧ (x-(27*q+9))%1 = 0 then 27*q+6 - 1*((x-(27*q+9))) else
        if x = 30*q+7 then 24*q+7 else
        if x = 27*q+7 then 9*q+2 else
        if x = 27*q+8 then 15*q+4 else
        if x = 24*q+8 then 36*q+11 else
        x
    else
      if x < 36*q+8 then
        if 30*q+12 ≤ x ∧ x ≤ 36*q+6 ∧ ((36*q+6)-x)%2 = 0 then 9*q - 1*(((36*q+6)-x)/2) else
        if 30*q+13 ≤ x ∧ x ≤ 36*q+7 ∧ ((36*q+7)-x)%2 = 0 then 21*q+4 - 1*(((36*q+7)-x)/2) else
        if x = 30*q+10 then 24*q+8 else
        if x = 30*q+8 then 6*q+1 else
        if x = 30*q+9 then 6*q+2 else
        if x = 30*q+11 then 36*q+13 else
        x
      else
        if x = 36*q+9 then 9*q+1 else
        if x = 36*q+10 then 12*q+5 else
        if x = 36*q+11 then 18*q+4 else
        if x = 36*q+12 then 30*q+11 else
        if x = 36*q+13 then 12*q+1 else
        if x = 36*q+14 then 6*q-1 else
        x

def ph (q p x : ℕ) : ℕ := if p = 0 then ph0 q x else if p = 1 then ph1 q x else ph2 q x

lemma phr0 (q x : ℕ) : ph q 0 x = ph0 q x := rfl
lemma phr1 (q x : ℕ) : ph q 1 x = ph1 q x := rfl
lemma phr2 (q x : ℕ) : ph q 2 x = ph2 q x := rfl
def D (q j p : ℕ) : ℕ :=
  if j = 0 then (if p = 0 then 27*q+8 else if p = 1 then 6*q-1 else 12*q+5)
  else if j = 1 then (if p = 0 then 6*q+1 else if p = 1 then 24*q+4 else 6*q-2)
  else if j = 2 then (if p = 0 then 18*q+5 else if p = 1 then 30*q+8 else 24*q+8)
  else if j = 3 then (if p = 0 then 12*q+4 else if p = 1 then 6*q-2 else 18*q+4)
  else if j = 4 then (if p = 0 then 24*q+8 else if p = 1 then 18*q+5 else 30*q+11)
  else if j = 5 then (if p = 0 then 21*q+4 else if p = 1 then 30*q+10 else 12*q+1)
  else 0

lemma z0 (q : ℕ) (hq : 3 ≤ q) (x : ℕ) (hx : ¬ dom (36*q+9) x) : ph0 q x = x := by
  unfold dom at hx
  unfold ph0
  by_cases h : x < 21*q+5
  · refine (if_pos h).trans ?_
    by_cases h : x < 12*q+2
    · refine (if_pos h).trans ?_
      by_cases h : x < 6*q+2
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 15*q+5
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 30*q+8
    · refine (if_pos h).trans ?_
      by_cases h : x < 24*q+8
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 36*q+8
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl

lemma z1 (q : ℕ) (hq : 3 ≤ q) (x : ℕ) (hx : ¬ dom (36*q+9) x) : ph1 q x = x := by
  unfold dom at hx
  unfold ph1
  by_cases h : x < 21*q+5
  · refine (if_pos h).trans ?_
    by_cases h : x < 12*q+2
    · refine (if_pos h).trans ?_
      by_cases h : x < 6*q+2
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 15*q+5
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 30*q+8
    · refine (if_pos h).trans ?_
      by_cases h : x < 24*q+8
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 36*q+8
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl

lemma z2 (q : ℕ) (hq : 3 ≤ q) (x : ℕ) (hx : ¬ dom (36*q+9) x) : ph2 q x = x := by
  unfold dom at hx
  unfold ph2
  by_cases h : x < 21*q+5
  · refine (if_pos h).trans ?_
    by_cases h : x < 12*q+2
    · refine (if_pos h).trans ?_
      by_cases h : x < 6*q+2
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 15*q+5
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 30*q+8
    · refine (if_pos h).trans ?_
      by_cases h : x < 24*q+8
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 36*q+8
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl

lemma l0r0 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-2) :
    ph q 0 (2 + 2*j) = 9*q+3 + 1*j ∧ ph q 0 (9*q+1 - 1*j) = 36*q+7 - 2*j ∧ ph q 0 (27*q+6 - 1*j) = 27*q+8 + 1*j := by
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
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l0r1 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-2) :
    ph q 1 (2 + 2*j) = 9*q+3 + 1*j ∧ ph q 1 (9*q+1 - 1*j) = 36*q+7 - 2*j ∧ ph q 1 (27*q+6 - 1*j) = 27*q+8 + 1*j := by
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
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l0r2 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-2) :
    ph q 2 (2 + 2*j) = 9*q+3 + 1*j ∧ ph q 2 (9*q+1 - 1*j) = 36*q+7 - 2*j ∧ ph q 2 (27*q+6 - 1*j) = 27*q+8 + 1*j := by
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
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l0 (q : ℕ) (hq : 3 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-2) :
    ph q p (2 + 2*j) = 9*q+3 + 1*j ∧ ph q p (9*q+1 - 1*j) = 36*q+7 - 2*j ∧ ph q p (27*q+6 - 1*j) = 27*q+8 + 1*j := by
  interval_cases p
  · exact l0r0 q hq j hj
  · exact l0r1 q hq j hj
  · exact l0r2 q hq j hj

lemma l1r0 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-2) :
    ph q 0 (36*q+6 - 2*j) = 9*q - 1*j ∧ ph q 0 (9*q+3 + 1*j) = 3 + 2*j ∧ ph q 0 (27*q+9 + 1*j) = 27*q+6 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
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
lemma l1r1 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-2) :
    ph q 1 (36*q+6 - 2*j) = 9*q - 1*j ∧ ph q 1 (9*q+3 + 1*j) = 3 + 2*j ∧ ph q 1 (27*q+9 + 1*j) = 27*q+6 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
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
lemma l1r2 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-2) :
    ph q 2 (36*q+6 - 2*j) = 9*q - 1*j ∧ ph q 2 (9*q+3 + 1*j) = 3 + 2*j ∧ ph q 2 (27*q+9 + 1*j) = 27*q+6 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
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
lemma l1 (q : ℕ) (hq : 3 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-2) :
    ph q p (36*q+6 - 2*j) = 9*q - 1*j ∧ ph q p (9*q+3 + 1*j) = 3 + 2*j ∧ ph q p (27*q+9 + 1*j) = 27*q+6 - 1*j := by
  interval_cases p
  · exact l1r0 q hq j hj
  · exact l1r1 q hq j hj
  · exact l1r2 q hq j hj

lemma l2r0 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-2) :
    ph q 0 (15*q+5 + 1*j) = 15*q+3 - 1*j ∧ ph q 0 (36*q+7 - 2*j) = 21*q+4 - 1*j ∧ ph q 0 (21*q+6 + 1*j) = 2 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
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
    exact (if_pos (by omega)).trans (by omega)
lemma l2r1 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-2) :
    ph q 1 (15*q+5 + 1*j) = 15*q+3 - 1*j ∧ ph q 1 (36*q+7 - 2*j) = 21*q+4 - 1*j ∧ ph q 1 (21*q+6 + 1*j) = 2 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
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
    exact (if_pos (by omega)).trans (by omega)
lemma l2r2 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-2) :
    ph q 2 (15*q+5 + 1*j) = 15*q+3 - 1*j ∧ ph q 2 (36*q+7 - 2*j) = 21*q+4 - 1*j ∧ ph q 2 (21*q+6 + 1*j) = 2 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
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
    exact (if_pos (by omega)).trans (by omega)
lemma l2 (q : ℕ) (hq : 3 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-2) :
    ph q p (15*q+5 + 1*j) = 15*q+3 - 1*j ∧ ph q p (36*q+7 - 2*j) = 21*q+4 - 1*j ∧ ph q p (21*q+6 + 1*j) = 2 + 2*j := by
  interval_cases p
  · exact l2r0 q hq j hj
  · exact l2r1 q hq j hj
  · exact l2r2 q hq j hj

lemma l3r0 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-2) :
    ph q 0 (3 + 2*j) = 15*q+6 + 1*j ∧ ph q 0 (15*q+3 - 1*j) = 36*q+6 - 2*j ∧ ph q 0 (21*q+3 - 1*j) = 21*q+6 + 1*j := by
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
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l3r1 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-2) :
    ph q 1 (3 + 2*j) = 15*q+6 + 1*j ∧ ph q 1 (15*q+3 - 1*j) = 36*q+6 - 2*j ∧ ph q 1 (21*q+3 - 1*j) = 21*q+6 + 1*j := by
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
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l3r2 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-2) :
    ph q 2 (3 + 2*j) = 15*q+6 + 1*j ∧ ph q 2 (15*q+3 - 1*j) = 36*q+6 - 2*j ∧ ph q 2 (21*q+3 - 1*j) = 21*q+6 + 1*j := by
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
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l3 (q : ℕ) (hq : 3 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-2) :
    ph q p (3 + 2*j) = 15*q+6 + 1*j ∧ ph q p (15*q+3 - 1*j) = 36*q+6 - 2*j ∧ ph q p (21*q+3 - 1*j) = 21*q+6 + 1*j := by
  interval_cases p
  · exact l3r0 q hq j hj
  · exact l3r1 q hq j hj
  · exact l3r2 q hq j hj

lemma l4 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (6*q-2) = 30*q+6 ∧ ph q 1 (24*q+8) = 30*q+11 ∧ ph q 0 (6*q+3) = 12*q+1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l5 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (6*q-1) = 24*q+4 ∧ ph q 2 (18*q+5) = 30*q+10 ∧ ph q 1 (12*q+5) = 18*q+4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l6 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (6*q) = 30*q+7 ∧ ph q 0 (24*q+7) = 30*q+9 ∧ ph q 1 (6*q+2) = 12*q+2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l7 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (12*q+1) = 24*q+5 ∧ ph q 1 (12*q+4) = 24*q+8 ∧ ph q 2 (12*q+4) = 24*q+5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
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
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l8 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (12*q+2) = 6*q ∧ ph q 2 (30*q+7) = 24*q+7 ∧ ph q 0 (30*q+9) = 6*q+2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l9 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (9*q+2) = 24*q+6 ∧ ph q 2 (15*q+4) = 27*q+7 ∧ ph q 0 (12*q+3) = 21*q+5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l10 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (18*q+3) = 12*q+5 ∧ ph q 0 (30*q+11) = 18*q+6 ∧ ph q 2 (24*q+4) = 6*q-2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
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
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l11 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (24*q+4) = 6*q-2 ∧ ph q 1 (18*q+3) = 12*q+5 ∧ ph q 1 (30*q+11) = 18*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l12 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (30*q+10) = 15*q+5 ∧ ph q 1 (21*q+4) = 6*q-1 ∧ ph q 2 (21*q+4) = 15*q+5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l13 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (12*q+5) = 30*q+8 ∧ ph q 2 (18*q+3) = 24*q+4 ∧ ph q 2 (6*q+1) = 18*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l14 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (30*q+7) = 6*q-1 ∧ ph q 1 (12*q+1) = 6*q+2 ∧ ph q 2 (30*q+10) = 24*q+8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l15 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (15*q+4) = 27*q+7 ∧ ph q 1 (12*q+3) = 21*q+5 ∧ ph q 1 (9*q+2) = 24*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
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
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l16 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (15*q+4) = 27*q+7 ∧ ph q 2 (12*q+3) = 21*q+5 ∧ ph q 2 (9*q+2) = 24*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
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
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l17 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (6*q+2) = 12*q+2 ∧ ph q 2 (6*q) = 30*q+7 ∧ ph q 2 (24*q+7) = 30*q+9 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l18 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (24*q+5) = 9*q+1 ∧ ph q 2 (21*q+5) = 12*q+4 ∧ ph q 1 (27*q+8) = 15*q+4 := by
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
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l19 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (30*q+8) = 24*q+7 ∧ ph q 2 (30*q+8) = 6*q+1 ∧ ph q 1 (12*q+2) = 6*q+1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l20 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (18*q+4) = 9*q+2 ∧ ph q 1 (27*q+7) = 18*q+5 ∧ ph q 2 (27*q+7) = 9*q+2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l21 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (21*q+5) = 12*q+4 ∧ ph q 2 (27*q+8) = 15*q+4 ∧ ph q 1 (24*q+5) = 9*q+1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l22 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (24*q+6) = 15*q+4 ∧ ph q 0 (27*q+7) = 12*q+3 ∧ ph q 1 (21*q+5) = 9*q+2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l23 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (30*q+7) = 24*q+7 ∧ ph q 2 (30*q+9) = 6*q+2 ∧ ph q 2 (12*q+2) = 6*q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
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
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l24 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (18*q+4) = 6*q ∧ ph q 2 (24*q+5) = 18*q+5 ∧ ph q 1 (30*q+9) = 12*q+4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l25 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (24*q+7) = 30*q+10 ∧ ph q 2 (6*q+3) = 12*q+2 ∧ ph q 2 (6*q-1) = 30*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l26 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (6*q+1) = 30*q+7 ∧ ph q 2 (24*q+6) = 30*q+8 ∧ ph q 2 (6*q+2) = 12*q+3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l27 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (6*q) = 12*q+3 ∧ ph q 1 (6*q+3) = 30*q+9 ∧ ph q 1 (24*q+6) = 30*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l28 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (27*q+8) = 36*q+9 ∧ ph q 2 (36*q+9) = 9*q+1 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l29 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (6*q-1) = 36*q+9 ∧ ph q 0 (36*q+9) = 30*q+10 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l30 (q : ℕ) (hq : 3 ≤ q) :
    ph q 2 (12*q+5) = 36*q+9 ∧ ph q 1 (36*q+9) = 24*q+4 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l31 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (6*q+1) = 36*q+10 ∧ ph q 1 (36*q+10) = 30*q+8 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l32 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (24*q+4) = 36*q+10 ∧ ph q 2 (36*q+10) = 12*q+5 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l33 (q : ℕ) (hq : 3 ≤ q) :
    ph q 2 (6*q-2) = 36*q+10 ∧ ph q 0 (36*q+10) = 30*q+11 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l34 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (18*q+5) = 36*q+11 ∧ ph q 2 (36*q+11) = 18*q+4 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l35 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (30*q+8) = 36*q+11 ∧ ph q 0 (36*q+11) = 6*q+1 := by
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

lemma l36 (q : ℕ) (hq : 3 ≤ q) :
    ph q 2 (24*q+8) = 36*q+11 ∧ ph q 1 (36*q+11) = 12*q+1 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l37 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (12*q+4) = 36*q+12 ∧ ph q 1 (36*q+12) = 24*q+5 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l38 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (6*q-2) = 36*q+12 ∧ ph q 2 (36*q+12) = 30*q+11 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l39 (q : ℕ) (hq : 3 ≤ q) :
    ph q 2 (18*q+4) = 36*q+12 ∧ ph q 0 (36*q+12) = 18*q+5 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l40 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (24*q+8) = 36*q+13 ∧ ph q 2 (36*q+13) = 12*q+1 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l41 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (18*q+5) = 36*q+13 ∧ ph q 0 (36*q+13) = 18*q+4 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l42 (q : ℕ) (hq : 3 ≤ q) :
    ph q 2 (30*q+11) = 36*q+13 ∧ ph q 1 (36*q+13) = 6*q-2 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l43 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (21*q+4) = 36*q+14 ∧ ph q 1 (36*q+14) = 15*q+5 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l44 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (30*q+10) = 36*q+14 ∧ ph q 2 (36*q+14) = 6*q-1 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l45 (q : ℕ) (hq : 3 ≤ q) :
    ph q 2 (12*q+1) = 36*q+14 ∧ ph q 0 (36*q+14) = 24*q+8 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma f0 (q : ℕ) (hq : 3 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-2) :
    FF (36*q+9) (ph q) (D q) p (2 + 2*j) ∧ FF (36*q+9) (ph q) (D q) p (9*q+1 - 1*j) ∧ FF (36*q+9) (ph q) (D q) p (27*q+6 - 1*j) :=
  ⟨(tri3 (by omega) (p1 := p) (p2 := (p + (2 + 2*j)) % 3) (p3 := (p + (9*q+3 + 1*j)) % 3) ⟨(l0 q hq p hp j hj).1, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (9*q+1 - 1*j)) % 3) (p3 := (p + (36*q+7 - 2*j)) % 3) ⟨(l0 q hq p hp j hj).2.1, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (27*q+6 - 1*j)) % 3) (p3 := (p + (27*q+8 + 1*j)) % 3) ⟨(l0 q hq p hp j hj).2.2, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).1, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1⟩

lemma f1 (q : ℕ) (hq : 3 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-2) :
    FF (36*q+9) (ph q) (D q) p (36*q+6 - 2*j) ∧ FF (36*q+9) (ph q) (D q) p (9*q+3 + 1*j) ∧ FF (36*q+9) (ph q) (D q) p (27*q+9 + 1*j) :=
  ⟨(tri3 (by omega) (p1 := p) (p2 := (p + (36*q+6 - 2*j)) % 3) (p3 := (p + (9*q - 1*j)) % 3) ⟨(l1 q hq p hp j hj).1, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (9*q+3 + 1*j)) % 3) (p3 := (p + (3 + 2*j)) % 3) ⟨(l1 q hq p hp j hj).2.1, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (27*q+9 + 1*j)) % 3) (p3 := (p + (27*q+6 - 1*j)) % 3) ⟨(l1 q hq p hp j hj).2.2, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).1, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1⟩

lemma f2 (q : ℕ) (hq : 3 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-2) :
    FF (36*q+9) (ph q) (D q) p (15*q+5 + 1*j) ∧ FF (36*q+9) (ph q) (D q) p (36*q+7 - 2*j) ∧ FF (36*q+9) (ph q) (D q) p (21*q+6 + 1*j) :=
  ⟨(tri3 (by omega) (p1 := p) (p2 := (p + (15*q+5 + 1*j)) % 3) (p3 := (p + (15*q+3 - 1*j)) % 3) ⟨(l2 q hq p hp j hj).1, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (36*q+7 - 2*j)) % 3) (p3 := (p + (21*q+4 - 1*j)) % 3) ⟨(l2 q hq p hp j hj).2.1, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (21*q+6 + 1*j)) % 3) (p3 := (p + (2 + 2*j)) % 3) ⟨(l2 q hq p hp j hj).2.2, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).1, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1⟩

lemma f3 (q : ℕ) (hq : 3 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q-2) :
    FF (36*q+9) (ph q) (D q) p (3 + 2*j) ∧ FF (36*q+9) (ph q) (D q) p (15*q+3 - 1*j) ∧ FF (36*q+9) (ph q) (D q) p (21*q+3 - 1*j) :=
  ⟨(tri3 (by omega) (p1 := p) (p2 := (p + (3 + 2*j)) % 3) (p3 := (p + (15*q+6 + 1*j)) % 3) ⟨(l3 q hq p hp j hj).1, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (15*q+3 - 1*j)) % 3) (p3 := (p + (36*q+6 - 2*j)) % 3) ⟨(l3 q hq p hp j hj).2.1, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (21*q+3 - 1*j)) % 3) (p3 := (p + (21*q+6 + 1*j)) % 3) ⟨(l3 q hq p hp j hj).2.2, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).1, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1⟩

lemma f4 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (6*q-2) ∧ FF (36*q+9) (ph q) (D q) 1 (24*q+8) ∧ FF (36*q+9) (ph q) (D q) 0 (6*q+3) :=
  tri3 (by omega) (l4 q hq) (by omega) (by omega) (by omega)

lemma f5 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (6*q-1) ∧ FF (36*q+9) (ph q) (D q) 2 (18*q+5) ∧ FF (36*q+9) (ph q) (D q) 1 (12*q+5) :=
  tri3 (by omega) (l5 q hq) (by omega) (by omega) (by omega)

lemma f6 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (6*q) ∧ FF (36*q+9) (ph q) (D q) 0 (24*q+7) ∧ FF (36*q+9) (ph q) (D q) 1 (6*q+2) :=
  tri3 (by omega) (l6 q hq) (by omega) (by omega) (by omega)

lemma f7 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (12*q+1) ∧ FF (36*q+9) (ph q) (D q) 1 (12*q+4) ∧ FF (36*q+9) (ph q) (D q) 2 (12*q+4) :=
  tri3 (by omega) (l7 q hq) (by omega) (by omega) (by omega)

lemma f8 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (12*q+2) ∧ FF (36*q+9) (ph q) (D q) 2 (30*q+7) ∧ FF (36*q+9) (ph q) (D q) 0 (30*q+9) :=
  tri3 (by omega) (l8 q hq) (by omega) (by omega) (by omega)

lemma f9 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (9*q+2) ∧ FF (36*q+9) (ph q) (D q) 2 (15*q+4) ∧ FF (36*q+9) (ph q) (D q) 0 (12*q+3) :=
  tri3 (by omega) (l9 q hq) (by omega) (by omega) (by omega)

lemma f10 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (18*q+3) ∧ FF (36*q+9) (ph q) (D q) 0 (30*q+11) ∧ FF (36*q+9) (ph q) (D q) 2 (24*q+4) :=
  tri3 (by omega) (l10 q hq) (by omega) (by omega) (by omega)

lemma f11 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (24*q+4) ∧ FF (36*q+9) (ph q) (D q) 1 (18*q+3) ∧ FF (36*q+9) (ph q) (D q) 1 (30*q+11) :=
  tri3 (by omega) (l11 q hq) (by omega) (by omega) (by omega)

lemma f12 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (30*q+10) ∧ FF (36*q+9) (ph q) (D q) 1 (21*q+4) ∧ FF (36*q+9) (ph q) (D q) 2 (21*q+4) :=
  tri3 (by omega) (l12 q hq) (by omega) (by omega) (by omega)

lemma f13 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (12*q+5) ∧ FF (36*q+9) (ph q) (D q) 2 (18*q+3) ∧ FF (36*q+9) (ph q) (D q) 2 (6*q+1) :=
  tri3 (by omega) (l13 q hq) (by omega) (by omega) (by omega)

lemma f14 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (30*q+7) ∧ FF (36*q+9) (ph q) (D q) 1 (12*q+1) ∧ FF (36*q+9) (ph q) (D q) 2 (30*q+10) :=
  tri3 (by omega) (l14 q hq) (by omega) (by omega) (by omega)

lemma f15 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (15*q+4) ∧ FF (36*q+9) (ph q) (D q) 1 (12*q+3) ∧ FF (36*q+9) (ph q) (D q) 1 (9*q+2) :=
  tri3 (by omega) (l15 q hq) (by omega) (by omega) (by omega)

lemma f16 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 1 (15*q+4) ∧ FF (36*q+9) (ph q) (D q) 2 (12*q+3) ∧ FF (36*q+9) (ph q) (D q) 2 (9*q+2) :=
  tri3 (by omega) (l16 q hq) (by omega) (by omega) (by omega)

lemma f17 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (6*q+2) ∧ FF (36*q+9) (ph q) (D q) 2 (6*q) ∧ FF (36*q+9) (ph q) (D q) 2 (24*q+7) :=
  tri3 (by omega) (l17 q hq) (by omega) (by omega) (by omega)

lemma f18 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (24*q+5) ∧ FF (36*q+9) (ph q) (D q) 2 (21*q+5) ∧ FF (36*q+9) (ph q) (D q) 1 (27*q+8) :=
  tri3 (by omega) (l18 q hq) (by omega) (by omega) (by omega)

lemma f19 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (30*q+8) ∧ FF (36*q+9) (ph q) (D q) 2 (30*q+8) ∧ FF (36*q+9) (ph q) (D q) 1 (12*q+2) :=
  tri3 (by omega) (l19 q hq) (by omega) (by omega) (by omega)

lemma f20 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (18*q+4) ∧ FF (36*q+9) (ph q) (D q) 1 (27*q+7) ∧ FF (36*q+9) (ph q) (D q) 2 (27*q+7) :=
  tri3 (by omega) (l20 q hq) (by omega) (by omega) (by omega)

lemma f21 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (21*q+5) ∧ FF (36*q+9) (ph q) (D q) 2 (27*q+8) ∧ FF (36*q+9) (ph q) (D q) 1 (24*q+5) :=
  tri3 (by omega) (l21 q hq) (by omega) (by omega) (by omega)

lemma f22 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (24*q+6) ∧ FF (36*q+9) (ph q) (D q) 0 (27*q+7) ∧ FF (36*q+9) (ph q) (D q) 1 (21*q+5) :=
  tri3 (by omega) (l22 q hq) (by omega) (by omega) (by omega)

lemma f23 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 1 (30*q+7) ∧ FF (36*q+9) (ph q) (D q) 2 (30*q+9) ∧ FF (36*q+9) (ph q) (D q) 2 (12*q+2) :=
  tri3 (by omega) (l23 q hq) (by omega) (by omega) (by omega)

lemma f24 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 1 (18*q+4) ∧ FF (36*q+9) (ph q) (D q) 2 (24*q+5) ∧ FF (36*q+9) (ph q) (D q) 1 (30*q+9) :=
  tri3 (by omega) (l24 q hq) (by omega) (by omega) (by omega)

lemma f25 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 1 (24*q+7) ∧ FF (36*q+9) (ph q) (D q) 2 (6*q+3) ∧ FF (36*q+9) (ph q) (D q) 2 (6*q-1) :=
  tri3 (by omega) (l25 q hq) (by omega) (by omega) (by omega)

lemma f26 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 1 (6*q+1) ∧ FF (36*q+9) (ph q) (D q) 2 (24*q+6) ∧ FF (36*q+9) (ph q) (D q) 2 (6*q+2) :=
  tri3 (by omega) (l26 q hq) (by omega) (by omega) (by omega)

lemma f27 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 1 (6*q) ∧ FF (36*q+9) (ph q) (D q) 1 (6*q+3) ∧ FF (36*q+9) (ph q) (D q) 1 (24*q+6) :=
  tri3 (by omega) (l27 q hq) (by omega) (by omega) (by omega)

lemma f28 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (27*q+8) ∧ FF (36*q+9) (ph q) (D q) 2 (36*q+9) :=
  tri2 (by omega) (j := 0) (by omega) ⟨(l28 q hq).1, (l28 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f29 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 1 (6*q-1) ∧ FF (36*q+9) (ph q) (D q) 0 (36*q+9) :=
  tri2 (by omega) (j := 0) (by omega) ⟨(l29 q hq).1, (l29 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f30 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 2 (12*q+5) ∧ FF (36*q+9) (ph q) (D q) 1 (36*q+9) :=
  tri2 (by omega) (j := 0) (by omega) ⟨(l30 q hq).1, (l30 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f31 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (6*q+1) ∧ FF (36*q+9) (ph q) (D q) 1 (36*q+10) :=
  tri2 (by omega) (j := 1) (by omega) ⟨(l31 q hq).1, (l31 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f32 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 1 (24*q+4) ∧ FF (36*q+9) (ph q) (D q) 2 (36*q+10) :=
  tri2 (by omega) (j := 1) (by omega) ⟨(l32 q hq).1, (l32 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f33 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 2 (6*q-2) ∧ FF (36*q+9) (ph q) (D q) 0 (36*q+10) :=
  tri2 (by omega) (j := 1) (by omega) ⟨(l33 q hq).1, (l33 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f34 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (18*q+5) ∧ FF (36*q+9) (ph q) (D q) 2 (36*q+11) :=
  tri2 (by omega) (j := 2) (by omega) ⟨(l34 q hq).1, (l34 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f35 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 1 (30*q+8) ∧ FF (36*q+9) (ph q) (D q) 0 (36*q+11) :=
  tri2 (by omega) (j := 2) (by omega) ⟨(l35 q hq).1, (l35 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f36 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 2 (24*q+8) ∧ FF (36*q+9) (ph q) (D q) 1 (36*q+11) :=
  tri2 (by omega) (j := 2) (by omega) ⟨(l36 q hq).1, (l36 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f37 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (12*q+4) ∧ FF (36*q+9) (ph q) (D q) 1 (36*q+12) :=
  tri2 (by omega) (j := 3) (by omega) ⟨(l37 q hq).1, (l37 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f38 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 1 (6*q-2) ∧ FF (36*q+9) (ph q) (D q) 2 (36*q+12) :=
  tri2 (by omega) (j := 3) (by omega) ⟨(l38 q hq).1, (l38 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f39 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 2 (18*q+4) ∧ FF (36*q+9) (ph q) (D q) 0 (36*q+12) :=
  tri2 (by omega) (j := 3) (by omega) ⟨(l39 q hq).1, (l39 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f40 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (24*q+8) ∧ FF (36*q+9) (ph q) (D q) 2 (36*q+13) :=
  tri2 (by omega) (j := 4) (by omega) ⟨(l40 q hq).1, (l40 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f41 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 1 (18*q+5) ∧ FF (36*q+9) (ph q) (D q) 0 (36*q+13) :=
  tri2 (by omega) (j := 4) (by omega) ⟨(l41 q hq).1, (l41 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f42 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 2 (30*q+11) ∧ FF (36*q+9) (ph q) (D q) 1 (36*q+13) :=
  tri2 (by omega) (j := 4) (by omega) ⟨(l42 q hq).1, (l42 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f43 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 0 (21*q+4) ∧ FF (36*q+9) (ph q) (D q) 1 (36*q+14) :=
  tri2 (by omega) (j := 5) (by omega) ⟨(l43 q hq).1, (l43 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f44 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 1 (30*q+10) ∧ FF (36*q+9) (ph q) (D q) 2 (36*q+14) :=
  tri2 (by omega) (j := 5) (by omega) ⟨(l44 q hq).1, (l44 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f45 (q : ℕ) (hq : 3 ≤ q) :
    FF (36*q+9) (ph q) (D q) 2 (12*q+1) ∧ FF (36*q+9) (ph q) (D q) 0 (36*q+14) :=
  tri2 (by omega) (j := 5) (by omega) ⟨(l45 q hq).1, (l45 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

end C3.C
end

section
open Equiv
namespace C3.C
open C7

/-- Every dart of a ring vertex of parity 0 lies on a ladder or in the core. -/
lemma cov0 (q : ℕ) (hq : 5 ≤ q) (P : ℕ → Prop)
    (h0_0 : ∀ j, j < 3*q-2 → P (2 + 2*j))
    (h0_1 : ∀ j, j < 3*q-2 → P (9*q+1 - 1*j))
    (h0_2 : ∀ j, j < 3*q-2 → P (27*q+6 - 1*j))
    (h1_0 : ∀ j, j < 3*q-2 → P (36*q+6 - 2*j))
    (h1_1 : ∀ j, j < 3*q-2 → P (9*q+3 + 1*j))
    (h1_2 : ∀ j, j < 3*q-2 → P (27*q+9 + 1*j))
    (h2_0 : ∀ j, j < 3*q-2 → P (15*q+5 + 1*j))
    (h2_1 : ∀ j, j < 3*q-2 → P (36*q+7 - 2*j))
    (h2_2 : ∀ j, j < 3*q-2 → P (21*q+6 + 1*j))
    (h3_0 : ∀ j, j < 3*q-2 → P (3 + 2*j))
    (h3_1 : ∀ j, j < 3*q-2 → P (15*q+3 - 1*j))
    (h3_2 : ∀ j, j < 3*q-2 → P (21*q+3 - 1*j))
    (k4_0 : P (6*q-2)) (k4_2 : P (6*q+3)) (k5_0 : P (6*q-1)) (k6_0 : P (6*q)) (k6_1 : P (24*q+7)) (k7_0 : P (12*q+1)) (k8_0 : P (12*q+2)) (k8_2 : P (30*q+9)) (k9_0 : P (9*q+2)) (k9_2 : P (12*q+3)) (k10_0 : P (18*q+3)) (k10_1 : P (30*q+11)) (k11_0 : P (24*q+4)) (k12_0 : P (30*q+10)) (k13_0 : P (12*q+5)) (k14_0 : P (30*q+7)) (k15_0 : P (15*q+4)) (k17_0 : P (6*q+2)) (k18_0 : P (24*q+5)) (k19_0 : P (30*q+8)) (k20_0 : P (18*q+4)) (k21_0 : P (21*q+5)) (k22_0 : P (24*q+6)) (k22_1 : P (27*q+7)) (k28_0 : P (27*q+8)) (k29_1 : P (36*q+9)) (k31_0 : P (6*q+1)) (k33_1 : P (36*q+10)) (k34_0 : P (18*q+5)) (k35_1 : P (36*q+11)) (k37_0 : P (12*q+4)) (k39_1 : P (36*q+12)) (k40_0 : P (24*q+8)) (k41_1 : P (36*q+13)) (k43_0 : P (21*q+4)) (k45_1 : P (36*q+14))
    (x : ℕ) (hx : dom (36*q+9) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 3) ∨ (3 ≤ x ∧ x < 6*q-3) ∨ (6*q-3 ≤ x ∧ x < 6*q+4) ∨ (6*q+4 ≤ x ∧ x < 9*q+2) ∨ (9*q+2 ≤ x ∧ x < 9*q+3) ∨ (9*q+3 ≤ x ∧ x < 12*q+1) ∨ (12*q+1 ≤ x ∧ x < 12*q+6) ∨ (12*q+6 ≤ x ∧ x < 15*q+4) ∨ (15*q+4 ≤ x ∧ x < 15*q+5) ∨ (15*q+5 ≤ x ∧ x < 18*q+3) ∨ (18*q+3 ≤ x ∧ x < 18*q+6) ∨ (18*q+6 ≤ x ∧ x < 21*q+4) ∨ (21*q+4 ≤ x ∧ x < 21*q+6) ∨ (21*q+6 ≤ x ∧ x < 24*q+4) ∨ (24*q+4 ≤ x ∧ x < 24*q+9) ∨ (24*q+9 ≤ x ∧ x < 27*q+7) ∨ (27*q+7 ≤ x ∧ x < 27*q+9) ∨ (27*q+9 ≤ x ∧ x < 30*q+7) ∨ (30*q+7 ≤ x ∧ x < 30*q+13) ∨ (30*q+13 ≤ x ∧ x < 36*q+7) ∨ (36*q+7 ≤ x ∧ x < 36*q+8) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 by omega) with e
      · exact cst (h0_0 (0) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h0_0 ((x-(2))/2) (by omega)) (by omega)
      · exact cst (h3_0 ((x-(3))/2) (by omega)) (by omega)
      · exact cst (h0_0 ((x-(2))/2) (by omega)) (by omega)
      · exact cst (h3_0 ((x-(3))/2) (by omega)) (by omega)
    · rcases (show x = 6*q-3 ∨ x = 6*q-2 ∨ x = 6*q-1 ∨ x = 6*q ∨ x = 6*q+1 ∨ x = 6*q+2 ∨ x = 6*q+3 by omega) with e | e | e | e | e | e | e
      · exact cst (h3_0 (3*q-3) (by omega)) (by omega)
      · exact cst k4_0 (by omega)
      · exact cst k5_0 (by omega)
      · exact cst k6_0 (by omega)
      · exact cst k31_0 (by omega)
      · exact cst k17_0 (by omega)
      · exact cst k4_2 (by omega)
    · exact cst (h0_1 (((9*q+1)-x)) (by omega)) (by omega)
    · rcases (show x = 9*q+2 by omega) with e
      · exact cst k9_0 (by omega)
    · exact cst (h1_1 ((x-(9*q+3))) (by omega)) (by omega)
    · rcases (show x = 12*q+1 ∨ x = 12*q+2 ∨ x = 12*q+3 ∨ x = 12*q+4 ∨ x = 12*q+5 by omega) with e | e | e | e | e
      · exact cst k7_0 (by omega)
      · exact cst k8_0 (by omega)
      · exact cst k9_2 (by omega)
      · exact cst k37_0 (by omega)
      · exact cst k13_0 (by omega)
    · exact cst (h3_1 (((15*q+3)-x)) (by omega)) (by omega)
    · rcases (show x = 15*q+4 by omega) with e
      · exact cst k15_0 (by omega)
    · exact cst (h2_0 ((x-(15*q+5))) (by omega)) (by omega)
    · rcases (show x = 18*q+3 ∨ x = 18*q+4 ∨ x = 18*q+5 by omega) with e | e | e
      · exact cst k10_0 (by omega)
      · exact cst k20_0 (by omega)
      · exact cst k34_0 (by omega)
    · exact cst (h3_2 (((21*q+3)-x)) (by omega)) (by omega)
    · rcases (show x = 21*q+4 ∨ x = 21*q+5 by omega) with e | e
      · exact cst k43_0 (by omega)
      · exact cst k21_0 (by omega)
    · exact cst (h2_2 ((x-(21*q+6))) (by omega)) (by omega)
    · rcases (show x = 24*q+4 ∨ x = 24*q+5 ∨ x = 24*q+6 ∨ x = 24*q+7 ∨ x = 24*q+8 by omega) with e | e | e | e | e
      · exact cst k11_0 (by omega)
      · exact cst k18_0 (by omega)
      · exact cst k22_0 (by omega)
      · exact cst k6_1 (by omega)
      · exact cst k40_0 (by omega)
    · exact cst (h0_2 (((27*q+6)-x)) (by omega)) (by omega)
    · rcases (show x = 27*q+7 ∨ x = 27*q+8 by omega) with e | e
      · exact cst k22_1 (by omega)
      · exact cst k28_0 (by omega)
    · exact cst (h1_2 ((x-(27*q+9))) (by omega)) (by omega)
    · rcases (show x = 30*q+7 ∨ x = 30*q+8 ∨ x = 30*q+9 ∨ x = 30*q+10 ∨ x = 30*q+11 ∨ x = 30*q+12 by omega) with e | e | e | e | e | e
      · exact cst k14_0 (by omega)
      · exact cst k19_0 (by omega)
      · exact cst k8_2 (by omega)
      · exact cst k12_0 (by omega)
      · exact cst k10_1 (by omega)
      · exact cst (h1_0 (3*q-3) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_0 (((36*q+6)-x)/2) (by omega)) (by omega)
      · exact cst (h2_1 (((36*q+7)-x)/2) (by omega)) (by omega)
      · exact cst (h1_0 (((36*q+6)-x)/2) (by omega)) (by omega)
      · exact cst (h2_1 (((36*q+7)-x)/2) (by omega)) (by omega)
    · rcases (show x = 36*q+7 by omega) with e
      · exact cst (h2_1 (0) (by omega)) (by omega)
  · rcases (show x = 36*q+9 ∨ x = 36*q+10 ∨ x = 36*q+11 ∨ x = 36*q+12 ∨ x = 36*q+13 ∨ x = 36*q+14 by omega) with e | e | e | e | e | e
    · exact cst k29_1 (by omega)
    · exact cst k33_1 (by omega)
    · exact cst k35_1 (by omega)
    · exact cst k39_1 (by omega)
    · exact cst k41_1 (by omega)
    · exact cst k45_1 (by omega)

lemma facts0 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (hx : dom (36*q+9) x) : FF (36*q+9) (ph q) (D q) 0 x :=
  cov0 q hq (fun x => FF (36*q+9) (ph q) (D q) 0 x)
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
    (f4 q (by omega)).2.2
    (f5 q (by omega)).1
    (f6 q (by omega)).1
    (f6 q (by omega)).2.1
    (f7 q (by omega)).1
    (f8 q (by omega)).1
    (f8 q (by omega)).2.2
    (f9 q (by omega)).1
    (f9 q (by omega)).2.2
    (f10 q (by omega)).1
    (f10 q (by omega)).2.1
    (f11 q (by omega)).1
    (f12 q (by omega)).1
    (f13 q (by omega)).1
    (f14 q (by omega)).1
    (f15 q (by omega)).1
    (f17 q (by omega)).1
    (f18 q (by omega)).1
    (f19 q (by omega)).1
    (f20 q (by omega)).1
    (f21 q (by omega)).1
    (f22 q (by omega)).1
    (f22 q (by omega)).2.1
    (f28 q (by omega)).1
    (f29 q (by omega)).2
    (f31 q (by omega)).1
    (f33 q (by omega)).2
    (f34 q (by omega)).1
    (f35 q (by omega)).2
    (f37 q (by omega)).1
    (f39 q (by omega)).2
    (f40 q (by omega)).1
    (f41 q (by omega)).2
    (f43 q (by omega)).1
    (f45 q (by omega)).2
    x hx

end C3.C
end

section
open Equiv
namespace C3.C
open C7

set_option maxHeartbeats 4000000 in
theorem conn0 (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (36*q+9) x → R x (ph q 0 x)) :
    ∀ y, dom (36*q+9) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 3*q-2 → R (2 + 2*j) (9*q+3 + 1*j) := by
    intro j hj
    exact cst (st (2 + 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 3*q-2 → R (9*q+1 - 1*j) (36*q+7 - 2*j) := by
    intro j hj
    exact cst (st (9*q+1 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 3*q-2 → R (27*q+6 - 1*j) (27*q+8 + 1*j) := by
    intro j hj
    exact cst (st (27*q+6 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 3*q-2 → R (36*q+6 - 2*j) (9*q - 1*j) := by
    intro j hj
    exact cst (st (36*q+6 - 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 3*q-2 → R (9*q+3 + 1*j) (3 + 2*j) := by
    intro j hj
    exact cst (st (9*q+3 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 3*q-2 → R (27*q+9 + 1*j) (27*q+6 - 1*j) := by
    intro j hj
    exact cst (st (27*q+9 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 3*q-2 → R (15*q+5 + 1*j) (15*q+3 - 1*j) := by
    intro j hj
    exact cst (st (15*q+5 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 3*q-2 → R (36*q+7 - 2*j) (21*q+4 - 1*j) := by
    intro j hj
    exact cst (st (36*q+7 - 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 3*q-2 → R (21*q+6 + 1*j) (2 + 2*j) := by
    intro j hj
    exact cst (st (21*q+6 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 3*q-2 → R (3 + 2*j) (15*q+6 + 1*j) := by
    intro j hj
    exact cst (st (3 + 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 3*q-2 → R (15*q+3 - 1*j) (36*q+6 - 2*j) := by
    intro j hj
    exact cst (st (15*q+3 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 3*q-2 → R (21*q+3 - 1*j) (21*q+6 + 1*j) := by
    intro j hj
    exact cst (st (21*q+3 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 0 < 3*q-4 → R (2 + 2*(j+0)) (2 + 2*(j+1)) := by
    intro j hj
    have w0 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (21*q+6 + 1*(j+1)) (2 + 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_0_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (2 + 2*(0)) (2 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 1 < 3*q-3 → R (9*q+1 - 1*(j+1)) (9*q+1 - 1*(j+2)) := by
    intro j hj
    have w0 : R (9*q+1 - 1*(j+1)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_1_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (9*q+1 - 1*(1)) (9*q+1 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 3*q-2 → R (27*q+6 - 1*(j+1)) (27*q+6 - 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+6 - 1*(j+1)) (27*q+8 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+8 + 1*(j+1)) (27*q+6 - 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (27*q+6 - 1*(0)) (27*q+6 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < 3*q-3 → R (36*q+6 - 2*(j+0)) (36*q+6 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+6 - 2*(j+0)) (9*q - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q - 1*(j+0)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (36*q+6 - 2*(0)) (36*q+6 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 0 < 3*q-4 → R (9*q+3 + 1*(j+0)) (9*q+3 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (21*q+6 + 1*(j+1)) (2 + 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (2 + 2*(j+1)) (9*q+3 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_1_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (9*q+3 + 1*(0)) (9*q+3 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 3*q-2 → R (27*q+9 + 1*(j+1)) (27*q+9 + 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+9 + 1*(j+1)) (27*q+6 - 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+6 - 1*(j+1)) (27*q+8 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (27*q+9 + 1*(0)) (27*q+9 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 3*q-3 → R (15*q+5 + 1*(j+0)) (15*q+5 + 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+5 + 1*(j+0)) (15*q+3 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+3 - 1*(j+0)) (36*q+6 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+6 - 2*(j+0)) (9*q - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q - 1*(j+0)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (15*q+5 + 1*(0)) (15*q+5 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 1 < 3*q-3 → R (36*q+7 - 2*(j+1)) (36*q+7 - 2*(j+2)) := by
    intro j hj
    have w0 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_1_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (36*q+7 - 2*(1)) (36*q+7 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 0 < 3*q-4 → R (21*q+6 + 1*(j+0)) (21*q+6 + 1*(j+1)) := by
    intro j hj
    have w0 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_2_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (21*q+6 + 1*(0)) (21*q+6 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 3*q-4 → R (3 + 2*(j+0)) (3 + 2*(j+1)) := by
    intro j hj
    have w0 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (21*q+6 + 1*(j+1)) (2 + 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (2 + 2*(j+1)) (9*q+3 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (9*q+3 + 1*(j+1)) (3 + 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (3 + 2*(0)) (3 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 0 < 3*q-3 → R (15*q+3 - 1*(j+0)) (15*q+3 - 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+3 - 1*(j+0)) (36*q+6 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+6 - 2*(j+0)) (9*q - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q - 1*(j+0)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_1_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (15*q+3 - 1*(0)) (15*q+3 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 0 < 3*q-4 → R (21*q+3 - 1*(j+0)) (21*q+3 - 1*(j+1)) := by
    intro j hj
    have w0 : R (21*q+3 - 1*(j+0)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_2_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (21*q+3 - 1*(0)) (21*q+3 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (6*q-6) := tr n0 (cst (G0_0_0 (3*q-4) (by omega)) (by omega) (by omega) : R (2) (6*q-6))
  have n2 : R 2 (9*q+3) := tr n0 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (2) (9*q+3))
  have n3 : R 2 (21*q+6) := tr n0 (hR.symm (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (21*q+6) (2)))
  have n4 : R 2 (12*q-1) := tr n1 (cst (e0_0 (3*q-4) (by omega)) (by omega) (by omega) : R (6*q-6) (12*q-1))
  have n5 : R 2 (3) := tr n2 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (9*q+3) (3))
  have n6 : R 2 (21*q+3) := tr n3 (hR.symm (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (21*q+3) (21*q+6)))
  have n7 : R 2 (6*q-5) := tr n4 (cst (e1_1 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q-1) (6*q-5))
  have n8 : R 2 (36*q+5) := tr n6 (hR.symm (cst (e2_1 (1) (by omega)) (by omega) (by omega) : R (36*q+5) (21*q+3)))
  have n9 : R 2 (18*q+2) := tr n7 (cst (e3_0 (3*q-4) (by omega)) (by omega) (by omega) : R (6*q-5) (18*q+2))
  have n10 : R 2 (9*q) := tr n8 (hR.symm (cst (e0_1 (1) (by omega)) (by omega) (by omega) : R (9*q) (36*q+5)))
  have n11 : R 2 (15*q+5) := tr n9 (hR.symm (cst (G2_0_0 (3*q-3) (by omega)) (by omega) (by omega) : R (15*q+5) (18*q+2)))
  have n12 : R 2 (12*q+6) := tr n9 (cst (e2_0 (3*q-3) (by omega)) (by omega) (by omega) : R (18*q+2) (12*q+6))
  have n13 : R 2 (36*q+6) := tr n10 (hR.symm (cst (e1_0 (0) (by omega)) (by omega) (by omega) : R (36*q+6) (9*q)))
  have n14 : R 2 (15*q+3) := tr n11 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (15*q+5) (15*q+3))
  have n15 : R 2 (30*q+10) := tr n11 (hR.symm (cst (st (30*q+10) (by unfold dom; omega)) rfl (l12 q (by omega)).1 : R (30*q+10) (15*q+5)))
  have n16 : R 2 (30*q+12) := tr n12 (cst (e3_1 (3*q-3) (by omega)) (by omega) (by omega) : R (12*q+6) (30*q+12))
  have n17 : R 2 (36*q+9) := tr n15 (hR.symm (cst (st (36*q+9) (by unfold dom; omega)) rfl (l29 q (by omega)).2 : R (36*q+9) (30*q+10)))
  have n18 : R 2 (6*q+3) := tr n16 (cst (e1_0 (3*q-3) (by omega)) (by omega) (by omega) : R (30*q+12) (6*q+3))
  have n19 : R 2 (27*q+8) := tr n17 (hR.symm (cst (st (27*q+8) (by unfold dom; omega)) rfl (l28 q (by omega)).1 : R (27*q+8) (36*q+9)))
  have n20 : R 2 (12*q+1) := tr n18 (cst (st (6*q+3) (by unfold dom; omega)) rfl (l4 q (by omega)).2.2 : R (6*q+3) (12*q+1))
  have n21 : R 2 (27*q+6) := tr n19 (hR.symm (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (27*q+6) (27*q+8)))
  have n22 : R 2 (24*q+5) := tr n20 (cst (st (12*q+1) (by unfold dom; omega)) rfl (l7 q (by omega)).1 : R (12*q+1) (24*q+5))
  have n23 : R 2 (24*q+9) := tr n21 (cst (G0_2_0 (3*q-3) (by omega)) (by omega) (by omega) : R (27*q+6) (24*q+9))
  have n24 : R 2 (27*q+9) := tr n21 (hR.symm (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (27*q+9) (27*q+6)))
  have n25 : R 2 (9*q+1) := tr n22 (cst (st (24*q+5) (by unfold dom; omega)) rfl (l18 q (by omega)).1 : R (24*q+5) (9*q+1))
  have n26 : R 2 (30*q+6) := tr n23 (hR.symm (cst (e1_2 (3*q-3) (by omega)) (by omega) (by omega) : R (30*q+6) (24*q+9)))
  have n27 : R 2 (36*q+7) := tr n25 (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (9*q+1) (36*q+7))
  have n28 : R 2 (6*q-2) := tr n26 (hR.symm (cst (st (6*q-2) (by unfold dom; omega)) rfl (l4 q (by omega)).1 : R (6*q-2) (30*q+6)))
  have n29 : R 2 (21*q+4) := tr n27 (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (36*q+7) (21*q+4))
  have n30 : R 2 (24*q+4) := tr n28 (hR.symm (cst (st (24*q+4) (by unfold dom; omega)) rfl (l11 q (by omega)).1 : R (24*q+4) (6*q-2)))
  have n31 : R 2 (36*q+14) := tr n29 (cst (st (21*q+4) (by unfold dom; omega)) rfl (l43 q (by omega)).1 : R (21*q+4) (36*q+14))
  have n32 : R 2 (6*q-1) := tr n30 (hR.symm (cst (st (6*q-1) (by unfold dom; omega)) rfl (l5 q (by omega)).1 : R (6*q-1) (24*q+4)))
  have n33 : R 2 (24*q+8) := tr n31 (cst (st (36*q+14) (by unfold dom; omega)) rfl (l45 q (by omega)).2 : R (36*q+14) (24*q+8))
  have n34 : R 2 (30*q+7) := tr n32 (hR.symm (cst (st (30*q+7) (by unfold dom; omega)) rfl (l14 q (by omega)).1 : R (30*q+7) (6*q-1)))
  have n35 : R 2 (36*q+13) := tr n33 (cst (st (24*q+8) (by unfold dom; omega)) rfl (l40 q (by omega)).1 : R (24*q+8) (36*q+13))
  have n36 : R 2 (6*q) := tr n34 (hR.symm (cst (st (6*q) (by unfold dom; omega)) rfl (l6 q (by omega)).1 : R (6*q) (30*q+7)))
  have n37 : R 2 (18*q+4) := tr n35 (cst (st (36*q+13) (by unfold dom; omega)) rfl (l41 q (by omega)).2 : R (36*q+13) (18*q+4))
  have n38 : R 2 (12*q+2) := tr n36 (hR.symm (cst (st (12*q+2) (by unfold dom; omega)) rfl (l8 q (by omega)).1 : R (12*q+2) (6*q)))
  have n39 : R 2 (9*q+2) := tr n37 (cst (st (18*q+4) (by unfold dom; omega)) rfl (l20 q (by omega)).1 : R (18*q+4) (9*q+2))
  have n40 : R 2 (6*q+2) := tr n38 (hR.symm (cst (st (6*q+2) (by unfold dom; omega)) rfl (l17 q (by omega)).1 : R (6*q+2) (12*q+2)))
  have n41 : R 2 (24*q+6) := tr n39 (cst (st (9*q+2) (by unfold dom; omega)) rfl (l9 q (by omega)).1 : R (9*q+2) (24*q+6))
  have n42 : R 2 (30*q+9) := tr n40 (hR.symm (cst (st (30*q+9) (by unfold dom; omega)) rfl (l8 q (by omega)).2.2 : R (30*q+9) (6*q+2)))
  have n43 : R 2 (15*q+4) := tr n41 (cst (st (24*q+6) (by unfold dom; omega)) rfl (l22 q (by omega)).1 : R (24*q+6) (15*q+4))
  have n44 : R 2 (24*q+7) := tr n42 (hR.symm (cst (st (24*q+7) (by unfold dom; omega)) rfl (l6 q (by omega)).2.1 : R (24*q+7) (30*q+9)))
  have n45 : R 2 (27*q+7) := tr n43 (cst (st (15*q+4) (by unfold dom; omega)) rfl (l15 q (by omega)).1 : R (15*q+4) (27*q+7))
  have n46 : R 2 (30*q+8) := tr n44 (hR.symm (cst (st (30*q+8) (by unfold dom; omega)) rfl (l19 q (by omega)).1 : R (30*q+8) (24*q+7)))
  have n47 : R 2 (12*q+3) := tr n45 (cst (st (27*q+7) (by unfold dom; omega)) rfl (l22 q (by omega)).2.1 : R (27*q+7) (12*q+3))
  have n48 : R 2 (12*q+5) := tr n46 (hR.symm (cst (st (12*q+5) (by unfold dom; omega)) rfl (l13 q (by omega)).1 : R (12*q+5) (30*q+8)))
  have n49 : R 2 (21*q+5) := tr n47 (cst (st (12*q+3) (by unfold dom; omega)) rfl (l9 q (by omega)).2.2 : R (12*q+3) (21*q+5))
  have n50 : R 2 (18*q+3) := tr n48 (hR.symm (cst (st (18*q+3) (by unfold dom; omega)) rfl (l10 q (by omega)).1 : R (18*q+3) (12*q+5)))
  have n51 : R 2 (12*q+4) := tr n49 (cst (st (21*q+5) (by unfold dom; omega)) rfl (l21 q (by omega)).1 : R (21*q+5) (12*q+4))
  have n52 : R 2 (6*q-3) := tr n50 (hR.symm (cst (e3_0 (3*q-3) (by omega)) (by omega) (by omega) : R (6*q-3) (18*q+3)))
  have n53 : R 2 (36*q+12) := tr n51 (cst (st (12*q+4) (by unfold dom; omega)) rfl (l37 q (by omega)).1 : R (12*q+4) (36*q+12))
  have n54 : R 2 (12*q) := tr n52 (hR.symm (cst (e1_1 (3*q-3) (by omega)) (by omega) (by omega) : R (12*q) (6*q-3)))
  have n55 : R 2 (18*q+5) := tr n53 (cst (st (36*q+12) (by unfold dom; omega)) rfl (l39 q (by omega)).2 : R (36*q+12) (18*q+5))
  have n56 : R 2 (6*q-4) := tr n54 (hR.symm (cst (e0_0 (3*q-3) (by omega)) (by omega) (by omega) : R (6*q-4) (12*q)))
  have n57 : R 2 (36*q+11) := tr n55 (cst (st (18*q+5) (by unfold dom; omega)) rfl (l34 q (by omega)).1 : R (18*q+5) (36*q+11))
  have n58 : R 2 (24*q+3) := tr n56 (hR.symm (cst (e2_2 (3*q-3) (by omega)) (by omega) (by omega) : R (24*q+3) (6*q-4)))
  have n59 : R 2 (6*q+1) := tr n57 (cst (st (36*q+11) (by unfold dom; omega)) rfl (l35 q (by omega)).2 : R (36*q+11) (6*q+1))
  have n60 : R 2 (18*q+6) := tr n58 (hR.symm (cst (e3_2 (3*q-3) (by omega)) (by omega) (by omega) : R (18*q+6) (24*q+3)))
  have n61 : R 2 (36*q+10) := tr n59 (cst (st (6*q+1) (by unfold dom; omega)) rfl (l31 q (by omega)).1 : R (6*q+1) (36*q+10))
  have n62 : R 2 (30*q+11) := tr n60 (hR.symm (cst (st (30*q+11) (by unfold dom; omega)) rfl (l10 q (by omega)).2.1 : R (30*q+11) (18*q+6)))
  have A0_0 : ∀ j, j < 3*q-2 → R 2 (2 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n0 (cst (G0_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n56 rfl (by omega)
  have A0_1 : ∀ j, j < 3*q-2 → R 2 (9*q+1 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-3) ∨ j = 0 by omega) with e | e
    · exact tr n10 (cst (G0_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n25 rfl (by omega)
  have A0_2 : ∀ j, j < 3*q-2 → R 2 (27*q+6 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n21 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < 3*q-2 → R 2 (36*q+6 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n13 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < 3*q-2 → R 2 (9*q+3 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n2 (cst (G1_1_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n54 rfl (by omega)
  have A1_2 : ∀ j, j < 3*q-2 → R 2 (27*q+9 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n24 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 3*q-2 → R 2 (15*q+5 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n11 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < 3*q-2 → R 2 (36*q+7 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-3) ∨ j = 0 by omega) with e | e
    · exact tr n8 (cst (G2_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n27 rfl (by omega)
  have A2_2 : ∀ j, j < 3*q-2 → R 2 (21*q+6 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n3 (cst (G2_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n58 rfl (by omega)
  have A3_0 : ∀ j, j < 3*q-2 → R 2 (3 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n5 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n52 rfl (by omega)
  have A3_1 : ∀ j, j < 3*q-2 → R 2 (15*q+3 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n14 (cst (G3_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_2 : ∀ j, j < 3*q-2 → R 2 (21*q+3 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n6 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n60 rfl (by omega)
  exact cov0 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n28 n18 n32 n36 n44 n20 n38 n42 n39 n47 n50 n62 n30 n15 n48 n34 n43 n40 n22 n46 n37 n49 n41 n45 n19 n17 n59 n61 n55 n57 n51 n53 n33 n35 n29 n31

end C3.C
end

section
open Equiv
namespace C3.C
open C7

/-- Every dart of a ring vertex of parity 1 lies on a ladder or in the core. -/
lemma cov1 (q : ℕ) (hq : 5 ≤ q) (P : ℕ → Prop)
    (h0_0 : ∀ j, j < 3*q-2 → P (2 + 2*j))
    (h0_1 : ∀ j, j < 3*q-2 → P (9*q+1 - 1*j))
    (h0_2 : ∀ j, j < 3*q-2 → P (27*q+6 - 1*j))
    (h1_0 : ∀ j, j < 3*q-2 → P (36*q+6 - 2*j))
    (h1_1 : ∀ j, j < 3*q-2 → P (9*q+3 + 1*j))
    (h1_2 : ∀ j, j < 3*q-2 → P (27*q+9 + 1*j))
    (h2_0 : ∀ j, j < 3*q-2 → P (15*q+5 + 1*j))
    (h2_1 : ∀ j, j < 3*q-2 → P (36*q+7 - 2*j))
    (h2_2 : ∀ j, j < 3*q-2 → P (21*q+6 + 1*j))
    (h3_0 : ∀ j, j < 3*q-2 → P (3 + 2*j))
    (h3_1 : ∀ j, j < 3*q-2 → P (15*q+3 - 1*j))
    (h3_2 : ∀ j, j < 3*q-2 → P (21*q+3 - 1*j))
    (k4_1 : P (24*q+8)) (k5_2 : P (12*q+5)) (k6_2 : P (6*q+2)) (k7_1 : P (12*q+4)) (k11_1 : P (18*q+3)) (k11_2 : P (30*q+11)) (k12_1 : P (21*q+4)) (k14_1 : P (12*q+1)) (k15_1 : P (12*q+3)) (k15_2 : P (9*q+2)) (k16_0 : P (15*q+4)) (k18_2 : P (27*q+8)) (k19_2 : P (12*q+2)) (k20_1 : P (27*q+7)) (k21_2 : P (24*q+5)) (k22_2 : P (21*q+5)) (k23_0 : P (30*q+7)) (k24_0 : P (18*q+4)) (k24_2 : P (30*q+9)) (k25_0 : P (24*q+7)) (k26_0 : P (6*q+1)) (k27_0 : P (6*q)) (k27_1 : P (6*q+3)) (k27_2 : P (24*q+6)) (k29_0 : P (6*q-1)) (k30_1 : P (36*q+9)) (k31_1 : P (36*q+10)) (k32_0 : P (24*q+4)) (k35_0 : P (30*q+8)) (k36_1 : P (36*q+11)) (k37_1 : P (36*q+12)) (k38_0 : P (6*q-2)) (k41_0 : P (18*q+5)) (k42_1 : P (36*q+13)) (k43_1 : P (36*q+14)) (k44_0 : P (30*q+10))
    (x : ℕ) (hx : dom (36*q+9) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 3) ∨ (3 ≤ x ∧ x < 6*q-3) ∨ (6*q-3 ≤ x ∧ x < 6*q+4) ∨ (6*q+4 ≤ x ∧ x < 9*q+2) ∨ (9*q+2 ≤ x ∧ x < 9*q+3) ∨ (9*q+3 ≤ x ∧ x < 12*q+1) ∨ (12*q+1 ≤ x ∧ x < 12*q+6) ∨ (12*q+6 ≤ x ∧ x < 15*q+4) ∨ (15*q+4 ≤ x ∧ x < 15*q+5) ∨ (15*q+5 ≤ x ∧ x < 18*q+3) ∨ (18*q+3 ≤ x ∧ x < 18*q+6) ∨ (18*q+6 ≤ x ∧ x < 21*q+4) ∨ (21*q+4 ≤ x ∧ x < 21*q+6) ∨ (21*q+6 ≤ x ∧ x < 24*q+4) ∨ (24*q+4 ≤ x ∧ x < 24*q+9) ∨ (24*q+9 ≤ x ∧ x < 27*q+7) ∨ (27*q+7 ≤ x ∧ x < 27*q+9) ∨ (27*q+9 ≤ x ∧ x < 30*q+7) ∨ (30*q+7 ≤ x ∧ x < 30*q+13) ∨ (30*q+13 ≤ x ∧ x < 36*q+7) ∨ (36*q+7 ≤ x ∧ x < 36*q+8) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 by omega) with e
      · exact cst (h0_0 (0) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h0_0 ((x-(2))/2) (by omega)) (by omega)
      · exact cst (h3_0 ((x-(3))/2) (by omega)) (by omega)
      · exact cst (h0_0 ((x-(2))/2) (by omega)) (by omega)
      · exact cst (h3_0 ((x-(3))/2) (by omega)) (by omega)
    · rcases (show x = 6*q-3 ∨ x = 6*q-2 ∨ x = 6*q-1 ∨ x = 6*q ∨ x = 6*q+1 ∨ x = 6*q+2 ∨ x = 6*q+3 by omega) with e | e | e | e | e | e | e
      · exact cst (h3_0 (3*q-3) (by omega)) (by omega)
      · exact cst k38_0 (by omega)
      · exact cst k29_0 (by omega)
      · exact cst k27_0 (by omega)
      · exact cst k26_0 (by omega)
      · exact cst k6_2 (by omega)
      · exact cst k27_1 (by omega)
    · exact cst (h0_1 (((9*q+1)-x)) (by omega)) (by omega)
    · rcases (show x = 9*q+2 by omega) with e
      · exact cst k15_2 (by omega)
    · exact cst (h1_1 ((x-(9*q+3))) (by omega)) (by omega)
    · rcases (show x = 12*q+1 ∨ x = 12*q+2 ∨ x = 12*q+3 ∨ x = 12*q+4 ∨ x = 12*q+5 by omega) with e | e | e | e | e
      · exact cst k14_1 (by omega)
      · exact cst k19_2 (by omega)
      · exact cst k15_1 (by omega)
      · exact cst k7_1 (by omega)
      · exact cst k5_2 (by omega)
    · exact cst (h3_1 (((15*q+3)-x)) (by omega)) (by omega)
    · rcases (show x = 15*q+4 by omega) with e
      · exact cst k16_0 (by omega)
    · exact cst (h2_0 ((x-(15*q+5))) (by omega)) (by omega)
    · rcases (show x = 18*q+3 ∨ x = 18*q+4 ∨ x = 18*q+5 by omega) with e | e | e
      · exact cst k11_1 (by omega)
      · exact cst k24_0 (by omega)
      · exact cst k41_0 (by omega)
    · exact cst (h3_2 (((21*q+3)-x)) (by omega)) (by omega)
    · rcases (show x = 21*q+4 ∨ x = 21*q+5 by omega) with e | e
      · exact cst k12_1 (by omega)
      · exact cst k22_2 (by omega)
    · exact cst (h2_2 ((x-(21*q+6))) (by omega)) (by omega)
    · rcases (show x = 24*q+4 ∨ x = 24*q+5 ∨ x = 24*q+6 ∨ x = 24*q+7 ∨ x = 24*q+8 by omega) with e | e | e | e | e
      · exact cst k32_0 (by omega)
      · exact cst k21_2 (by omega)
      · exact cst k27_2 (by omega)
      · exact cst k25_0 (by omega)
      · exact cst k4_1 (by omega)
    · exact cst (h0_2 (((27*q+6)-x)) (by omega)) (by omega)
    · rcases (show x = 27*q+7 ∨ x = 27*q+8 by omega) with e | e
      · exact cst k20_1 (by omega)
      · exact cst k18_2 (by omega)
    · exact cst (h1_2 ((x-(27*q+9))) (by omega)) (by omega)
    · rcases (show x = 30*q+7 ∨ x = 30*q+8 ∨ x = 30*q+9 ∨ x = 30*q+10 ∨ x = 30*q+11 ∨ x = 30*q+12 by omega) with e | e | e | e | e | e
      · exact cst k23_0 (by omega)
      · exact cst k35_0 (by omega)
      · exact cst k24_2 (by omega)
      · exact cst k44_0 (by omega)
      · exact cst k11_2 (by omega)
      · exact cst (h1_0 (3*q-3) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_0 (((36*q+6)-x)/2) (by omega)) (by omega)
      · exact cst (h2_1 (((36*q+7)-x)/2) (by omega)) (by omega)
      · exact cst (h1_0 (((36*q+6)-x)/2) (by omega)) (by omega)
      · exact cst (h2_1 (((36*q+7)-x)/2) (by omega)) (by omega)
    · rcases (show x = 36*q+7 by omega) with e
      · exact cst (h2_1 (0) (by omega)) (by omega)
  · rcases (show x = 36*q+9 ∨ x = 36*q+10 ∨ x = 36*q+11 ∨ x = 36*q+12 ∨ x = 36*q+13 ∨ x = 36*q+14 by omega) with e | e | e | e | e | e
    · exact cst k30_1 (by omega)
    · exact cst k31_1 (by omega)
    · exact cst k36_1 (by omega)
    · exact cst k37_1 (by omega)
    · exact cst k42_1 (by omega)
    · exact cst k43_1 (by omega)

lemma facts1 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (hx : dom (36*q+9) x) : FF (36*q+9) (ph q) (D q) 1 x :=
  cov1 q hq (fun x => FF (36*q+9) (ph q) (D q) 1 x)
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
    (f4 q (by omega)).2.1
    (f5 q (by omega)).2.2
    (f6 q (by omega)).2.2
    (f7 q (by omega)).2.1
    (f11 q (by omega)).2.1
    (f11 q (by omega)).2.2
    (f12 q (by omega)).2.1
    (f14 q (by omega)).2.1
    (f15 q (by omega)).2.1
    (f15 q (by omega)).2.2
    (f16 q (by omega)).1
    (f18 q (by omega)).2.2
    (f19 q (by omega)).2.2
    (f20 q (by omega)).2.1
    (f21 q (by omega)).2.2
    (f22 q (by omega)).2.2
    (f23 q (by omega)).1
    (f24 q (by omega)).1
    (f24 q (by omega)).2.2
    (f25 q (by omega)).1
    (f26 q (by omega)).1
    (f27 q (by omega)).1
    (f27 q (by omega)).2.1
    (f27 q (by omega)).2.2
    (f29 q (by omega)).1
    (f30 q (by omega)).2
    (f31 q (by omega)).2
    (f32 q (by omega)).1
    (f35 q (by omega)).1
    (f36 q (by omega)).2
    (f37 q (by omega)).2
    (f38 q (by omega)).1
    (f41 q (by omega)).1
    (f42 q (by omega)).2
    (f43 q (by omega)).2
    (f44 q (by omega)).1
    x hx

end C3.C
end

section
open Equiv
namespace C3.C
open C7

set_option maxHeartbeats 4000000 in
theorem conn1 (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (36*q+9) x → R x (ph q 1 x)) :
    ∀ y, dom (36*q+9) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 3*q-2 → R (2 + 2*j) (9*q+3 + 1*j) := by
    intro j hj
    exact cst (st (2 + 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) 1 (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 3*q-2 → R (9*q+1 - 1*j) (36*q+7 - 2*j) := by
    intro j hj
    exact cst (st (9*q+1 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 1 (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 3*q-2 → R (27*q+6 - 1*j) (27*q+8 + 1*j) := by
    intro j hj
    exact cst (st (27*q+6 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 1 (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 3*q-2 → R (36*q+6 - 2*j) (9*q - 1*j) := by
    intro j hj
    exact cst (st (36*q+6 - 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) 1 (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 3*q-2 → R (9*q+3 + 1*j) (3 + 2*j) := by
    intro j hj
    exact cst (st (9*q+3 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 1 (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 3*q-2 → R (27*q+9 + 1*j) (27*q+6 - 1*j) := by
    intro j hj
    exact cst (st (27*q+9 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 1 (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 3*q-2 → R (15*q+5 + 1*j) (15*q+3 - 1*j) := by
    intro j hj
    exact cst (st (15*q+5 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 1 (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 3*q-2 → R (36*q+7 - 2*j) (21*q+4 - 1*j) := by
    intro j hj
    exact cst (st (36*q+7 - 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) 1 (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 3*q-2 → R (21*q+6 + 1*j) (2 + 2*j) := by
    intro j hj
    exact cst (st (21*q+6 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 1 (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 3*q-2 → R (3 + 2*j) (15*q+6 + 1*j) := by
    intro j hj
    exact cst (st (3 + 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) 1 (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 3*q-2 → R (15*q+3 - 1*j) (36*q+6 - 2*j) := by
    intro j hj
    exact cst (st (15*q+3 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 1 (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 3*q-2 → R (21*q+3 - 1*j) (21*q+6 + 1*j) := by
    intro j hj
    exact cst (st (21*q+3 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 1 (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 0 < 3*q-4 → R (2 + 2*(j+0)) (2 + 2*(j+1)) := by
    intro j hj
    have w0 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (21*q+6 + 1*(j+1)) (2 + 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_0_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (2 + 2*(0)) (2 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 1 < 3*q-3 → R (9*q+1 - 1*(j+1)) (9*q+1 - 1*(j+2)) := by
    intro j hj
    have w0 : R (9*q+1 - 1*(j+1)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_1_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (9*q+1 - 1*(1)) (9*q+1 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 3*q-2 → R (27*q+6 - 1*(j+1)) (27*q+6 - 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+6 - 1*(j+1)) (27*q+8 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+8 + 1*(j+1)) (27*q+6 - 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (27*q+6 - 1*(0)) (27*q+6 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < 3*q-3 → R (36*q+6 - 2*(j+0)) (36*q+6 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+6 - 2*(j+0)) (9*q - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q - 1*(j+0)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (36*q+6 - 2*(0)) (36*q+6 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 0 < 3*q-4 → R (9*q+3 + 1*(j+0)) (9*q+3 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (21*q+6 + 1*(j+1)) (2 + 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (2 + 2*(j+1)) (9*q+3 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_1_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (9*q+3 + 1*(0)) (9*q+3 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 3*q-2 → R (27*q+9 + 1*(j+1)) (27*q+9 + 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+9 + 1*(j+1)) (27*q+6 - 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+6 - 1*(j+1)) (27*q+8 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (27*q+9 + 1*(0)) (27*q+9 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 3*q-3 → R (15*q+5 + 1*(j+0)) (15*q+5 + 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+5 + 1*(j+0)) (15*q+3 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+3 - 1*(j+0)) (36*q+6 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+6 - 2*(j+0)) (9*q - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q - 1*(j+0)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (15*q+5 + 1*(0)) (15*q+5 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 1 < 3*q-3 → R (36*q+7 - 2*(j+1)) (36*q+7 - 2*(j+2)) := by
    intro j hj
    have w0 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_1_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (36*q+7 - 2*(1)) (36*q+7 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 0 < 3*q-4 → R (21*q+6 + 1*(j+0)) (21*q+6 + 1*(j+1)) := by
    intro j hj
    have w0 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_2_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (21*q+6 + 1*(0)) (21*q+6 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 3*q-4 → R (3 + 2*(j+0)) (3 + 2*(j+1)) := by
    intro j hj
    have w0 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (21*q+6 + 1*(j+1)) (2 + 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (2 + 2*(j+1)) (9*q+3 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (9*q+3 + 1*(j+1)) (3 + 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (3 + 2*(0)) (3 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 0 < 3*q-3 → R (15*q+3 - 1*(j+0)) (15*q+3 - 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+3 - 1*(j+0)) (36*q+6 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+6 - 2*(j+0)) (9*q - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q - 1*(j+0)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_1_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (15*q+3 - 1*(0)) (15*q+3 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 0 < 3*q-4 → R (21*q+3 - 1*(j+0)) (21*q+3 - 1*(j+1)) := by
    intro j hj
    have w0 : R (21*q+3 - 1*(j+0)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_2_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (21*q+3 - 1*(0)) (21*q+3 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (6*q-6) := tr n0 (cst (G0_0_0 (3*q-4) (by omega)) (by omega) (by omega) : R (2) (6*q-6))
  have n2 : R 2 (9*q+3) := tr n0 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (2) (9*q+3))
  have n3 : R 2 (21*q+6) := tr n0 (hR.symm (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (21*q+6) (2)))
  have n4 : R 2 (12*q-1) := tr n1 (cst (e0_0 (3*q-4) (by omega)) (by omega) (by omega) : R (6*q-6) (12*q-1))
  have n5 : R 2 (3) := tr n2 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (9*q+3) (3))
  have n6 : R 2 (21*q+3) := tr n3 (hR.symm (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (21*q+3) (21*q+6)))
  have n7 : R 2 (6*q-5) := tr n4 (cst (e1_1 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q-1) (6*q-5))
  have n8 : R 2 (36*q+5) := tr n6 (hR.symm (cst (e2_1 (1) (by omega)) (by omega) (by omega) : R (36*q+5) (21*q+3)))
  have n9 : R 2 (18*q+2) := tr n7 (cst (e3_0 (3*q-4) (by omega)) (by omega) (by omega) : R (6*q-5) (18*q+2))
  have n10 : R 2 (9*q) := tr n8 (hR.symm (cst (e0_1 (1) (by omega)) (by omega) (by omega) : R (9*q) (36*q+5)))
  have n11 : R 2 (15*q+5) := tr n9 (hR.symm (cst (G2_0_0 (3*q-3) (by omega)) (by omega) (by omega) : R (15*q+5) (18*q+2)))
  have n12 : R 2 (12*q+6) := tr n9 (cst (e2_0 (3*q-3) (by omega)) (by omega) (by omega) : R (18*q+2) (12*q+6))
  have n13 : R 2 (36*q+6) := tr n10 (hR.symm (cst (e1_0 (0) (by omega)) (by omega) (by omega) : R (36*q+6) (9*q)))
  have n14 : R 2 (15*q+3) := tr n11 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (15*q+5) (15*q+3))
  have n15 : R 2 (36*q+14) := tr n11 (hR.symm (cst (st (36*q+14) (by unfold dom; omega)) rfl (l43 q (by omega)).2 : R (36*q+14) (15*q+5)))
  have n16 : R 2 (30*q+12) := tr n12 (cst (e3_1 (3*q-3) (by omega)) (by omega) (by omega) : R (12*q+6) (30*q+12))
  have n17 : R 2 (30*q+10) := tr n15 (hR.symm (cst (st (30*q+10) (by unfold dom; omega)) rfl (l44 q (by omega)).1 : R (30*q+10) (36*q+14)))
  have n18 : R 2 (6*q+3) := tr n16 (cst (e1_0 (3*q-3) (by omega)) (by omega) (by omega) : R (30*q+12) (6*q+3))
  have n19 : R 2 (24*q+7) := tr n17 (hR.symm (cst (st (24*q+7) (by unfold dom; omega)) rfl (l25 q (by omega)).1 : R (24*q+7) (30*q+10)))
  have n20 : R 2 (30*q+9) := tr n18 (cst (st (6*q+3) (by unfold dom; omega)) rfl (l27 q (by omega)).2.1 : R (6*q+3) (30*q+9))
  have n21 : R 2 (30*q+7) := tr n19 (hR.symm (cst (st (30*q+7) (by unfold dom; omega)) rfl (l23 q (by omega)).1 : R (30*q+7) (24*q+7)))
  have n22 : R 2 (12*q+4) := tr n20 (cst (st (30*q+9) (by unfold dom; omega)) rfl (l24 q (by omega)).2.2 : R (30*q+9) (12*q+4))
  have n23 : R 2 (6*q+1) := tr n21 (hR.symm (cst (st (6*q+1) (by unfold dom; omega)) rfl (l26 q (by omega)).1 : R (6*q+1) (30*q+7)))
  have n24 : R 2 (24*q+8) := tr n22 (cst (st (12*q+4) (by unfold dom; omega)) rfl (l7 q (by omega)).2.1 : R (12*q+4) (24*q+8))
  have n25 : R 2 (12*q+2) := tr n23 (hR.symm (cst (st (12*q+2) (by unfold dom; omega)) rfl (l19 q (by omega)).2.2 : R (12*q+2) (6*q+1)))
  have n26 : R 2 (30*q+11) := tr n24 (cst (st (24*q+8) (by unfold dom; omega)) rfl (l4 q (by omega)).2.1 : R (24*q+8) (30*q+11))
  have n27 : R 2 (6*q+2) := tr n25 (hR.symm (cst (st (6*q+2) (by unfold dom; omega)) rfl (l6 q (by omega)).2.2 : R (6*q+2) (12*q+2)))
  have n28 : R 2 (18*q+6) := tr n26 (cst (st (30*q+11) (by unfold dom; omega)) rfl (l11 q (by omega)).2.2 : R (30*q+11) (18*q+6))
  have n29 : R 2 (12*q+1) := tr n27 (hR.symm (cst (st (12*q+1) (by unfold dom; omega)) rfl (l14 q (by omega)).2.1 : R (12*q+1) (6*q+2)))
  have n30 : R 2 (24*q+3) := tr n28 (cst (e3_2 (3*q-3) (by omega)) (by omega) (by omega) : R (18*q+6) (24*q+3))
  have n31 : R 2 (36*q+11) := tr n29 (hR.symm (cst (st (36*q+11) (by unfold dom; omega)) rfl (l36 q (by omega)).2 : R (36*q+11) (12*q+1)))
  have n32 : R 2 (6*q-4) := tr n30 (cst (e2_2 (3*q-3) (by omega)) (by omega) (by omega) : R (24*q+3) (6*q-4))
  have n33 : R 2 (30*q+8) := tr n31 (hR.symm (cst (st (30*q+8) (by unfold dom; omega)) rfl (l35 q (by omega)).1 : R (30*q+8) (36*q+11)))
  have n34 : R 2 (12*q) := tr n32 (cst (e0_0 (3*q-3) (by omega)) (by omega) (by omega) : R (6*q-4) (12*q))
  have n35 : R 2 (36*q+10) := tr n33 (hR.symm (cst (st (36*q+10) (by unfold dom; omega)) rfl (l31 q (by omega)).2 : R (36*q+10) (30*q+8)))
  have n36 : R 2 (6*q-3) := tr n34 (cst (e1_1 (3*q-3) (by omega)) (by omega) (by omega) : R (12*q) (6*q-3))
  have n37 : R 2 (24*q+4) := tr n35 (hR.symm (cst (st (24*q+4) (by unfold dom; omega)) rfl (l32 q (by omega)).1 : R (24*q+4) (36*q+10)))
  have n38 : R 2 (18*q+3) := tr n36 (cst (e3_0 (3*q-3) (by omega)) (by omega) (by omega) : R (6*q-3) (18*q+3))
  have n39 : R 2 (36*q+9) := tr n37 (hR.symm (cst (st (36*q+9) (by unfold dom; omega)) rfl (l30 q (by omega)).2 : R (36*q+9) (24*q+4)))
  have n40 : R 2 (12*q+5) := tr n38 (cst (st (18*q+3) (by unfold dom; omega)) rfl (l11 q (by omega)).2.1 : R (18*q+3) (12*q+5))
  have n41 : R 2 (6*q-1) := tr n39 (hR.symm (cst (st (6*q-1) (by unfold dom; omega)) rfl (l29 q (by omega)).1 : R (6*q-1) (36*q+9)))
  have n42 : R 2 (18*q+4) := tr n40 (cst (st (12*q+5) (by unfold dom; omega)) rfl (l5 q (by omega)).2.2 : R (12*q+5) (18*q+4))
  have n43 : R 2 (21*q+4) := tr n41 (hR.symm (cst (st (21*q+4) (by unfold dom; omega)) rfl (l12 q (by omega)).2.1 : R (21*q+4) (6*q-1)))
  have n44 : R 2 (6*q) := tr n42 (cst (st (18*q+4) (by unfold dom; omega)) rfl (l24 q (by omega)).1 : R (18*q+4) (6*q))
  have n45 : R 2 (36*q+7) := tr n43 (hR.symm (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (36*q+7) (21*q+4)))
  have n46 : R 2 (12*q+3) := tr n44 (cst (st (6*q) (by unfold dom; omega)) rfl (l27 q (by omega)).1 : R (6*q) (12*q+3))
  have n47 : R 2 (9*q+1) := tr n45 (hR.symm (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (9*q+1) (36*q+7)))
  have n48 : R 2 (21*q+5) := tr n46 (cst (st (12*q+3) (by unfold dom; omega)) rfl (l15 q (by omega)).2.1 : R (12*q+3) (21*q+5))
  have n49 : R 2 (24*q+5) := tr n47 (hR.symm (cst (st (24*q+5) (by unfold dom; omega)) rfl (l21 q (by omega)).2.2 : R (24*q+5) (9*q+1)))
  have n50 : R 2 (9*q+2) := tr n48 (cst (st (21*q+5) (by unfold dom; omega)) rfl (l22 q (by omega)).2.2 : R (21*q+5) (9*q+2))
  have n51 : R 2 (36*q+12) := tr n49 (hR.symm (cst (st (36*q+12) (by unfold dom; omega)) rfl (l37 q (by omega)).2 : R (36*q+12) (24*q+5)))
  have n52 : R 2 (24*q+6) := tr n50 (cst (st (9*q+2) (by unfold dom; omega)) rfl (l15 q (by omega)).2.2 : R (9*q+2) (24*q+6))
  have n53 : R 2 (6*q-2) := tr n51 (hR.symm (cst (st (6*q-2) (by unfold dom; omega)) rfl (l38 q (by omega)).1 : R (6*q-2) (36*q+12)))
  have n54 : R 2 (30*q+6) := tr n52 (cst (st (24*q+6) (by unfold dom; omega)) rfl (l27 q (by omega)).2.2 : R (24*q+6) (30*q+6))
  have n55 : R 2 (36*q+13) := tr n53 (hR.symm (cst (st (36*q+13) (by unfold dom; omega)) rfl (l42 q (by omega)).2 : R (36*q+13) (6*q-2)))
  have n56 : R 2 (27*q+9) := tr n54 (hR.symm (cst (G1_2_0 (3*q-3) (by omega)) (by omega) (by omega) : R (27*q+9) (30*q+6)))
  have n57 : R 2 (18*q+5) := tr n55 (hR.symm (cst (st (18*q+5) (by unfold dom; omega)) rfl (l41 q (by omega)).1 : R (18*q+5) (36*q+13)))
  have n58 : R 2 (27*q+6) := tr n56 (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (27*q+9) (27*q+6))
  have n59 : R 2 (27*q+7) := tr n57 (hR.symm (cst (st (27*q+7) (by unfold dom; omega)) rfl (l20 q (by omega)).2.1 : R (27*q+7) (18*q+5)))
  have n60 : R 2 (27*q+8) := tr n58 (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (27*q+6) (27*q+8))
  have n61 : R 2 (15*q+4) := tr n59 (hR.symm (cst (st (15*q+4) (by unfold dom; omega)) rfl (l16 q (by omega)).1 : R (15*q+4) (27*q+7)))
  have A0_0 : ∀ j, j < 3*q-2 → R 2 (2 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n0 (cst (G0_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n32 rfl (by omega)
  have A0_1 : ∀ j, j < 3*q-2 → R 2 (9*q+1 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-3) ∨ j = 0 by omega) with e | e
    · exact tr n10 (cst (G0_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n47 rfl (by omega)
  have A0_2 : ∀ j, j < 3*q-2 → R 2 (27*q+6 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n58 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < 3*q-2 → R 2 (36*q+6 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n13 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < 3*q-2 → R 2 (9*q+3 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n2 (cst (G1_1_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n34 rfl (by omega)
  have A1_2 : ∀ j, j < 3*q-2 → R 2 (27*q+9 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n56 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 3*q-2 → R 2 (15*q+5 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n11 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < 3*q-2 → R 2 (36*q+7 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-3) ∨ j = 0 by omega) with e | e
    · exact tr n8 (cst (G2_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n45 rfl (by omega)
  have A2_2 : ∀ j, j < 3*q-2 → R 2 (21*q+6 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n3 (cst (G2_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n30 rfl (by omega)
  have A3_0 : ∀ j, j < 3*q-2 → R 2 (3 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n5 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n36 rfl (by omega)
  have A3_1 : ∀ j, j < 3*q-2 → R 2 (15*q+3 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n14 (cst (G3_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_2 : ∀ j, j < 3*q-2 → R 2 (21*q+3 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n6 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n28 rfl (by omega)
  exact cov1 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n24 n40 n27 n22 n38 n26 n43 n29 n46 n50 n61 n60 n25 n59 n49 n48 n21 n42 n20 n19 n23 n44 n18 n52 n41 n39 n35 n37 n33 n31 n51 n53 n57 n55 n15 n17

end C3.C
end

section
open Equiv
namespace C3.C
open C7

/-- Every dart of a ring vertex of parity 2 lies on a ladder or in the core. -/
lemma cov2 (q : ℕ) (hq : 5 ≤ q) (P : ℕ → Prop)
    (h0_0 : ∀ j, j < 3*q-2 → P (2 + 2*j))
    (h0_1 : ∀ j, j < 3*q-2 → P (9*q+1 - 1*j))
    (h0_2 : ∀ j, j < 3*q-2 → P (27*q+6 - 1*j))
    (h1_0 : ∀ j, j < 3*q-2 → P (36*q+6 - 2*j))
    (h1_1 : ∀ j, j < 3*q-2 → P (9*q+3 + 1*j))
    (h1_2 : ∀ j, j < 3*q-2 → P (27*q+9 + 1*j))
    (h2_0 : ∀ j, j < 3*q-2 → P (15*q+5 + 1*j))
    (h2_1 : ∀ j, j < 3*q-2 → P (36*q+7 - 2*j))
    (h2_2 : ∀ j, j < 3*q-2 → P (21*q+6 + 1*j))
    (h3_0 : ∀ j, j < 3*q-2 → P (3 + 2*j))
    (h3_1 : ∀ j, j < 3*q-2 → P (15*q+3 - 1*j))
    (h3_2 : ∀ j, j < 3*q-2 → P (21*q+3 - 1*j))
    (k5_1 : P (18*q+5)) (k7_2 : P (12*q+4)) (k8_1 : P (30*q+7)) (k9_1 : P (15*q+4)) (k10_2 : P (24*q+4)) (k12_2 : P (21*q+4)) (k13_1 : P (18*q+3)) (k13_2 : P (6*q+1)) (k14_2 : P (30*q+10)) (k16_1 : P (12*q+3)) (k16_2 : P (9*q+2)) (k17_1 : P (6*q)) (k17_2 : P (24*q+7)) (k18_1 : P (21*q+5)) (k19_1 : P (30*q+8)) (k20_2 : P (27*q+7)) (k21_1 : P (27*q+8)) (k23_1 : P (30*q+9)) (k23_2 : P (12*q+2)) (k24_1 : P (24*q+5)) (k25_1 : P (6*q+3)) (k25_2 : P (6*q-1)) (k26_1 : P (24*q+6)) (k26_2 : P (6*q+2)) (k28_1 : P (36*q+9)) (k30_0 : P (12*q+5)) (k32_1 : P (36*q+10)) (k33_0 : P (6*q-2)) (k34_1 : P (36*q+11)) (k36_0 : P (24*q+8)) (k38_1 : P (36*q+12)) (k39_0 : P (18*q+4)) (k40_1 : P (36*q+13)) (k42_0 : P (30*q+11)) (k44_1 : P (36*q+14)) (k45_0 : P (12*q+1))
    (x : ℕ) (hx : dom (36*q+9) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 3) ∨ (3 ≤ x ∧ x < 6*q-3) ∨ (6*q-3 ≤ x ∧ x < 6*q+4) ∨ (6*q+4 ≤ x ∧ x < 9*q+2) ∨ (9*q+2 ≤ x ∧ x < 9*q+3) ∨ (9*q+3 ≤ x ∧ x < 12*q+1) ∨ (12*q+1 ≤ x ∧ x < 12*q+6) ∨ (12*q+6 ≤ x ∧ x < 15*q+4) ∨ (15*q+4 ≤ x ∧ x < 15*q+5) ∨ (15*q+5 ≤ x ∧ x < 18*q+3) ∨ (18*q+3 ≤ x ∧ x < 18*q+6) ∨ (18*q+6 ≤ x ∧ x < 21*q+4) ∨ (21*q+4 ≤ x ∧ x < 21*q+6) ∨ (21*q+6 ≤ x ∧ x < 24*q+4) ∨ (24*q+4 ≤ x ∧ x < 24*q+9) ∨ (24*q+9 ≤ x ∧ x < 27*q+7) ∨ (27*q+7 ≤ x ∧ x < 27*q+9) ∨ (27*q+9 ≤ x ∧ x < 30*q+7) ∨ (30*q+7 ≤ x ∧ x < 30*q+13) ∨ (30*q+13 ≤ x ∧ x < 36*q+7) ∨ (36*q+7 ≤ x ∧ x < 36*q+8) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 by omega) with e
      · exact cst (h0_0 (0) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h0_0 ((x-(2))/2) (by omega)) (by omega)
      · exact cst (h3_0 ((x-(3))/2) (by omega)) (by omega)
      · exact cst (h0_0 ((x-(2))/2) (by omega)) (by omega)
      · exact cst (h3_0 ((x-(3))/2) (by omega)) (by omega)
    · rcases (show x = 6*q-3 ∨ x = 6*q-2 ∨ x = 6*q-1 ∨ x = 6*q ∨ x = 6*q+1 ∨ x = 6*q+2 ∨ x = 6*q+3 by omega) with e | e | e | e | e | e | e
      · exact cst (h3_0 (3*q-3) (by omega)) (by omega)
      · exact cst k33_0 (by omega)
      · exact cst k25_2 (by omega)
      · exact cst k17_1 (by omega)
      · exact cst k13_2 (by omega)
      · exact cst k26_2 (by omega)
      · exact cst k25_1 (by omega)
    · exact cst (h0_1 (((9*q+1)-x)) (by omega)) (by omega)
    · rcases (show x = 9*q+2 by omega) with e
      · exact cst k16_2 (by omega)
    · exact cst (h1_1 ((x-(9*q+3))) (by omega)) (by omega)
    · rcases (show x = 12*q+1 ∨ x = 12*q+2 ∨ x = 12*q+3 ∨ x = 12*q+4 ∨ x = 12*q+5 by omega) with e | e | e | e | e
      · exact cst k45_0 (by omega)
      · exact cst k23_2 (by omega)
      · exact cst k16_1 (by omega)
      · exact cst k7_2 (by omega)
      · exact cst k30_0 (by omega)
    · exact cst (h3_1 (((15*q+3)-x)) (by omega)) (by omega)
    · rcases (show x = 15*q+4 by omega) with e
      · exact cst k9_1 (by omega)
    · exact cst (h2_0 ((x-(15*q+5))) (by omega)) (by omega)
    · rcases (show x = 18*q+3 ∨ x = 18*q+4 ∨ x = 18*q+5 by omega) with e | e | e
      · exact cst k13_1 (by omega)
      · exact cst k39_0 (by omega)
      · exact cst k5_1 (by omega)
    · exact cst (h3_2 (((21*q+3)-x)) (by omega)) (by omega)
    · rcases (show x = 21*q+4 ∨ x = 21*q+5 by omega) with e | e
      · exact cst k12_2 (by omega)
      · exact cst k18_1 (by omega)
    · exact cst (h2_2 ((x-(21*q+6))) (by omega)) (by omega)
    · rcases (show x = 24*q+4 ∨ x = 24*q+5 ∨ x = 24*q+6 ∨ x = 24*q+7 ∨ x = 24*q+8 by omega) with e | e | e | e | e
      · exact cst k10_2 (by omega)
      · exact cst k24_1 (by omega)
      · exact cst k26_1 (by omega)
      · exact cst k17_2 (by omega)
      · exact cst k36_0 (by omega)
    · exact cst (h0_2 (((27*q+6)-x)) (by omega)) (by omega)
    · rcases (show x = 27*q+7 ∨ x = 27*q+8 by omega) with e | e
      · exact cst k20_2 (by omega)
      · exact cst k21_1 (by omega)
    · exact cst (h1_2 ((x-(27*q+9))) (by omega)) (by omega)
    · rcases (show x = 30*q+7 ∨ x = 30*q+8 ∨ x = 30*q+9 ∨ x = 30*q+10 ∨ x = 30*q+11 ∨ x = 30*q+12 by omega) with e | e | e | e | e | e
      · exact cst k8_1 (by omega)
      · exact cst k19_1 (by omega)
      · exact cst k23_1 (by omega)
      · exact cst k14_2 (by omega)
      · exact cst k42_0 (by omega)
      · exact cst (h1_0 (3*q-3) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_0 (((36*q+6)-x)/2) (by omega)) (by omega)
      · exact cst (h2_1 (((36*q+7)-x)/2) (by omega)) (by omega)
      · exact cst (h1_0 (((36*q+6)-x)/2) (by omega)) (by omega)
      · exact cst (h2_1 (((36*q+7)-x)/2) (by omega)) (by omega)
    · rcases (show x = 36*q+7 by omega) with e
      · exact cst (h2_1 (0) (by omega)) (by omega)
  · rcases (show x = 36*q+9 ∨ x = 36*q+10 ∨ x = 36*q+11 ∨ x = 36*q+12 ∨ x = 36*q+13 ∨ x = 36*q+14 by omega) with e | e | e | e | e | e
    · exact cst k28_1 (by omega)
    · exact cst k32_1 (by omega)
    · exact cst k34_1 (by omega)
    · exact cst k38_1 (by omega)
    · exact cst k40_1 (by omega)
    · exact cst k44_1 (by omega)

lemma facts2 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (hx : dom (36*q+9) x) : FF (36*q+9) (ph q) (D q) 2 x :=
  cov2 q hq (fun x => FF (36*q+9) (ph q) (D q) 2 x)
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
    (f5 q (by omega)).2.1
    (f7 q (by omega)).2.2
    (f8 q (by omega)).2.1
    (f9 q (by omega)).2.1
    (f10 q (by omega)).2.2
    (f12 q (by omega)).2.2
    (f13 q (by omega)).2.1
    (f13 q (by omega)).2.2
    (f14 q (by omega)).2.2
    (f16 q (by omega)).2.1
    (f16 q (by omega)).2.2
    (f17 q (by omega)).2.1
    (f17 q (by omega)).2.2
    (f18 q (by omega)).2.1
    (f19 q (by omega)).2.1
    (f20 q (by omega)).2.2
    (f21 q (by omega)).2.1
    (f23 q (by omega)).2.1
    (f23 q (by omega)).2.2
    (f24 q (by omega)).2.1
    (f25 q (by omega)).2.1
    (f25 q (by omega)).2.2
    (f26 q (by omega)).2.1
    (f26 q (by omega)).2.2
    (f28 q (by omega)).2
    (f30 q (by omega)).1
    (f32 q (by omega)).2
    (f33 q (by omega)).1
    (f34 q (by omega)).2
    (f36 q (by omega)).1
    (f38 q (by omega)).2
    (f39 q (by omega)).1
    (f40 q (by omega)).2
    (f42 q (by omega)).1
    (f44 q (by omega)).2
    (f45 q (by omega)).1
    x hx

end C3.C
end

section
open Equiv
namespace C3.C
open C7

set_option maxHeartbeats 4000000 in
theorem conn2 (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (36*q+9) x → R x (ph q 2 x)) :
    ∀ y, dom (36*q+9) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 3*q-2 → R (2 + 2*j) (9*q+3 + 1*j) := by
    intro j hj
    exact cst (st (2 + 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) 2 (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 3*q-2 → R (9*q+1 - 1*j) (36*q+7 - 2*j) := by
    intro j hj
    exact cst (st (9*q+1 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 2 (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 3*q-2 → R (27*q+6 - 1*j) (27*q+8 + 1*j) := by
    intro j hj
    exact cst (st (27*q+6 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 2 (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 3*q-2 → R (36*q+6 - 2*j) (9*q - 1*j) := by
    intro j hj
    exact cst (st (36*q+6 - 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) 2 (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 3*q-2 → R (9*q+3 + 1*j) (3 + 2*j) := by
    intro j hj
    exact cst (st (9*q+3 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 2 (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 3*q-2 → R (27*q+9 + 1*j) (27*q+6 - 1*j) := by
    intro j hj
    exact cst (st (27*q+9 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 2 (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 3*q-2 → R (15*q+5 + 1*j) (15*q+3 - 1*j) := by
    intro j hj
    exact cst (st (15*q+5 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 2 (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 3*q-2 → R (36*q+7 - 2*j) (21*q+4 - 1*j) := by
    intro j hj
    exact cst (st (36*q+7 - 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) 2 (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 3*q-2 → R (21*q+6 + 1*j) (2 + 2*j) := by
    intro j hj
    exact cst (st (21*q+6 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 2 (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 3*q-2 → R (3 + 2*j) (15*q+6 + 1*j) := by
    intro j hj
    exact cst (st (3 + 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) 2 (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 3*q-2 → R (15*q+3 - 1*j) (36*q+6 - 2*j) := by
    intro j hj
    exact cst (st (15*q+3 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 2 (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 3*q-2 → R (21*q+3 - 1*j) (21*q+6 + 1*j) := by
    intro j hj
    exact cst (st (21*q+3 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 2 (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 0 < 3*q-4 → R (2 + 2*(j+0)) (2 + 2*(j+1)) := by
    intro j hj
    have w0 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (21*q+6 + 1*(j+1)) (2 + 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_0_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (2 + 2*(0)) (2 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 1 < 3*q-3 → R (9*q+1 - 1*(j+1)) (9*q+1 - 1*(j+2)) := by
    intro j hj
    have w0 : R (9*q+1 - 1*(j+1)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_1_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (9*q+1 - 1*(1)) (9*q+1 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 3*q-2 → R (27*q+6 - 1*(j+1)) (27*q+6 - 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+6 - 1*(j+1)) (27*q+8 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+8 + 1*(j+1)) (27*q+6 - 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (27*q+6 - 1*(0)) (27*q+6 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < 3*q-3 → R (36*q+6 - 2*(j+0)) (36*q+6 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+6 - 2*(j+0)) (9*q - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q - 1*(j+0)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (36*q+6 - 2*(0)) (36*q+6 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 0 < 3*q-4 → R (9*q+3 + 1*(j+0)) (9*q+3 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (21*q+6 + 1*(j+1)) (2 + 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (2 + 2*(j+1)) (9*q+3 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_1_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (9*q+3 + 1*(0)) (9*q+3 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 3*q-2 → R (27*q+9 + 1*(j+1)) (27*q+9 + 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+9 + 1*(j+1)) (27*q+6 - 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+6 - 1*(j+1)) (27*q+8 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (27*q+9 + 1*(0)) (27*q+9 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 3*q-3 → R (15*q+5 + 1*(j+0)) (15*q+5 + 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+5 + 1*(j+0)) (15*q+3 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+3 - 1*(j+0)) (36*q+6 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+6 - 2*(j+0)) (9*q - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q - 1*(j+0)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (15*q+5 + 1*(0)) (15*q+5 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 1 < 3*q-3 → R (36*q+7 - 2*(j+1)) (36*q+7 - 2*(j+2)) := by
    intro j hj
    have w0 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_1_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (36*q+7 - 2*(1)) (36*q+7 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 0 < 3*q-4 → R (21*q+6 + 1*(j+0)) (21*q+6 + 1*(j+1)) := by
    intro j hj
    have w0 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_2_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (21*q+6 + 1*(0)) (21*q+6 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 3*q-4 → R (3 + 2*(j+0)) (3 + 2*(j+1)) := by
    intro j hj
    have w0 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (21*q+6 + 1*(j+1)) (2 + 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (2 + 2*(j+1)) (9*q+3 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (9*q+3 + 1*(j+1)) (3 + 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (3 + 2*(0)) (3 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 0 < 3*q-3 → R (15*q+3 - 1*(j+0)) (15*q+3 - 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+3 - 1*(j+0)) (36*q+6 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+6 - 2*(j+0)) (9*q - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q - 1*(j+0)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_1_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (15*q+3 - 1*(0)) (15*q+3 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 0 < 3*q-4 → R (21*q+3 - 1*(j+0)) (21*q+3 - 1*(j+1)) := by
    intro j hj
    have w0 : R (21*q+3 - 1*(j+0)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_2_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (21*q+3 - 1*(0)) (21*q+3 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (6*q-6) := tr n0 (cst (G0_0_0 (3*q-4) (by omega)) (by omega) (by omega) : R (2) (6*q-6))
  have n2 : R 2 (9*q+3) := tr n0 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (2) (9*q+3))
  have n3 : R 2 (21*q+6) := tr n0 (hR.symm (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (21*q+6) (2)))
  have n4 : R 2 (12*q-1) := tr n1 (cst (e0_0 (3*q-4) (by omega)) (by omega) (by omega) : R (6*q-6) (12*q-1))
  have n5 : R 2 (3) := tr n2 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (9*q+3) (3))
  have n6 : R 2 (21*q+3) := tr n3 (hR.symm (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (21*q+3) (21*q+6)))
  have n7 : R 2 (6*q-5) := tr n4 (cst (e1_1 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q-1) (6*q-5))
  have n8 : R 2 (36*q+5) := tr n6 (hR.symm (cst (e2_1 (1) (by omega)) (by omega) (by omega) : R (36*q+5) (21*q+3)))
  have n9 : R 2 (18*q+2) := tr n7 (cst (e3_0 (3*q-4) (by omega)) (by omega) (by omega) : R (6*q-5) (18*q+2))
  have n10 : R 2 (9*q) := tr n8 (hR.symm (cst (e0_1 (1) (by omega)) (by omega) (by omega) : R (9*q) (36*q+5)))
  have n11 : R 2 (15*q+5) := tr n9 (hR.symm (cst (G2_0_0 (3*q-3) (by omega)) (by omega) (by omega) : R (15*q+5) (18*q+2)))
  have n12 : R 2 (12*q+6) := tr n9 (cst (e2_0 (3*q-3) (by omega)) (by omega) (by omega) : R (18*q+2) (12*q+6))
  have n13 : R 2 (36*q+6) := tr n10 (hR.symm (cst (e1_0 (0) (by omega)) (by omega) (by omega) : R (36*q+6) (9*q)))
  have n14 : R 2 (15*q+3) := tr n11 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (15*q+5) (15*q+3))
  have n15 : R 2 (21*q+4) := tr n11 (hR.symm (cst (st (21*q+4) (by unfold dom; omega)) rfl (l12 q (by omega)).2.2 : R (21*q+4) (15*q+5)))
  have n16 : R 2 (30*q+12) := tr n12 (cst (e3_1 (3*q-3) (by omega)) (by omega) (by omega) : R (12*q+6) (30*q+12))
  have n17 : R 2 (36*q+7) := tr n15 (hR.symm (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (36*q+7) (21*q+4)))
  have n18 : R 2 (6*q+3) := tr n16 (cst (e1_0 (3*q-3) (by omega)) (by omega) (by omega) : R (30*q+12) (6*q+3))
  have n19 : R 2 (9*q+1) := tr n17 (hR.symm (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (9*q+1) (36*q+7)))
  have n20 : R 2 (12*q+2) := tr n18 (cst (st (6*q+3) (by unfold dom; omega)) rfl (l25 q (by omega)).2.1 : R (6*q+3) (12*q+2))
  have n21 : R 2 (36*q+9) := tr n19 (hR.symm (cst (st (36*q+9) (by unfold dom; omega)) rfl (l28 q (by omega)).2 : R (36*q+9) (9*q+1)))
  have n22 : R 2 (6*q) := tr n20 (cst (st (12*q+2) (by unfold dom; omega)) rfl (l23 q (by omega)).2.2 : R (12*q+2) (6*q))
  have n23 : R 2 (12*q+5) := tr n21 (hR.symm (cst (st (12*q+5) (by unfold dom; omega)) rfl (l30 q (by omega)).1 : R (12*q+5) (36*q+9)))
  have n24 : R 2 (30*q+7) := tr n22 (cst (st (6*q) (by unfold dom; omega)) rfl (l17 q (by omega)).2.1 : R (6*q) (30*q+7))
  have n25 : R 2 (36*q+10) := tr n23 (hR.symm (cst (st (36*q+10) (by unfold dom; omega)) rfl (l32 q (by omega)).2 : R (36*q+10) (12*q+5)))
  have n26 : R 2 (24*q+7) := tr n24 (cst (st (30*q+7) (by unfold dom; omega)) rfl (l8 q (by omega)).2.1 : R (30*q+7) (24*q+7))
  have n27 : R 2 (6*q-2) := tr n25 (hR.symm (cst (st (6*q-2) (by unfold dom; omega)) rfl (l33 q (by omega)).1 : R (6*q-2) (36*q+10)))
  have n28 : R 2 (30*q+9) := tr n26 (cst (st (24*q+7) (by unfold dom; omega)) rfl (l17 q (by omega)).2.2 : R (24*q+7) (30*q+9))
  have n29 : R 2 (24*q+4) := tr n27 (hR.symm (cst (st (24*q+4) (by unfold dom; omega)) rfl (l10 q (by omega)).2.2 : R (24*q+4) (6*q-2)))
  have n30 : R 2 (6*q+2) := tr n28 (cst (st (30*q+9) (by unfold dom; omega)) rfl (l23 q (by omega)).2.1 : R (30*q+9) (6*q+2))
  have n31 : R 2 (18*q+3) := tr n29 (hR.symm (cst (st (18*q+3) (by unfold dom; omega)) rfl (l13 q (by omega)).2.1 : R (18*q+3) (24*q+4)))
  have n32 : R 2 (12*q+3) := tr n30 (cst (st (6*q+2) (by unfold dom; omega)) rfl (l26 q (by omega)).2.2 : R (6*q+2) (12*q+3))
  have n33 : R 2 (6*q-3) := tr n31 (hR.symm (cst (e3_0 (3*q-3) (by omega)) (by omega) (by omega) : R (6*q-3) (18*q+3)))
  have n34 : R 2 (21*q+5) := tr n32 (cst (st (12*q+3) (by unfold dom; omega)) rfl (l16 q (by omega)).2.1 : R (12*q+3) (21*q+5))
  have n35 : R 2 (12*q) := tr n33 (hR.symm (cst (e1_1 (3*q-3) (by omega)) (by omega) (by omega) : R (12*q) (6*q-3)))
  have n36 : R 2 (12*q+4) := tr n34 (cst (st (21*q+5) (by unfold dom; omega)) rfl (l18 q (by omega)).2.1 : R (21*q+5) (12*q+4))
  have n37 : R 2 (6*q-4) := tr n35 (hR.symm (cst (e0_0 (3*q-3) (by omega)) (by omega) (by omega) : R (6*q-4) (12*q)))
  have n38 : R 2 (24*q+5) := tr n36 (cst (st (12*q+4) (by unfold dom; omega)) rfl (l7 q (by omega)).2.2 : R (12*q+4) (24*q+5))
  have n39 : R 2 (24*q+3) := tr n37 (hR.symm (cst (e2_2 (3*q-3) (by omega)) (by omega) (by omega) : R (24*q+3) (6*q-4)))
  have n40 : R 2 (18*q+5) := tr n38 (cst (st (24*q+5) (by unfold dom; omega)) rfl (l24 q (by omega)).2.1 : R (24*q+5) (18*q+5))
  have n41 : R 2 (18*q+6) := tr n39 (hR.symm (cst (e3_2 (3*q-3) (by omega)) (by omega) (by omega) : R (18*q+6) (24*q+3)))
  have n42 : R 2 (30*q+10) := tr n40 (cst (st (18*q+5) (by unfold dom; omega)) rfl (l5 q (by omega)).2.1 : R (18*q+5) (30*q+10))
  have n43 : R 2 (6*q+1) := tr n41 (hR.symm (cst (st (6*q+1) (by unfold dom; omega)) rfl (l13 q (by omega)).2.2 : R (6*q+1) (18*q+6)))
  have n44 : R 2 (24*q+8) := tr n42 (cst (st (30*q+10) (by unfold dom; omega)) rfl (l14 q (by omega)).2.2 : R (30*q+10) (24*q+8))
  have n45 : R 2 (30*q+8) := tr n43 (hR.symm (cst (st (30*q+8) (by unfold dom; omega)) rfl (l19 q (by omega)).2.1 : R (30*q+8) (6*q+1)))
  have n46 : R 2 (36*q+11) := tr n44 (cst (st (24*q+8) (by unfold dom; omega)) rfl (l36 q (by omega)).1 : R (24*q+8) (36*q+11))
  have n47 : R 2 (24*q+6) := tr n45 (hR.symm (cst (st (24*q+6) (by unfold dom; omega)) rfl (l26 q (by omega)).2.1 : R (24*q+6) (30*q+8)))
  have n48 : R 2 (18*q+4) := tr n46 (cst (st (36*q+11) (by unfold dom; omega)) rfl (l34 q (by omega)).2 : R (36*q+11) (18*q+4))
  have n49 : R 2 (9*q+2) := tr n47 (hR.symm (cst (st (9*q+2) (by unfold dom; omega)) rfl (l16 q (by omega)).2.2 : R (9*q+2) (24*q+6)))
  have n50 : R 2 (36*q+12) := tr n48 (cst (st (18*q+4) (by unfold dom; omega)) rfl (l39 q (by omega)).1 : R (18*q+4) (36*q+12))
  have n51 : R 2 (27*q+7) := tr n49 (hR.symm (cst (st (27*q+7) (by unfold dom; omega)) rfl (l20 q (by omega)).2.2 : R (27*q+7) (9*q+2)))
  have n52 : R 2 (30*q+11) := tr n50 (cst (st (36*q+12) (by unfold dom; omega)) rfl (l38 q (by omega)).2 : R (36*q+12) (30*q+11))
  have n53 : R 2 (15*q+4) := tr n51 (hR.symm (cst (st (15*q+4) (by unfold dom; omega)) rfl (l9 q (by omega)).2.1 : R (15*q+4) (27*q+7)))
  have n54 : R 2 (36*q+13) := tr n52 (cst (st (30*q+11) (by unfold dom; omega)) rfl (l42 q (by omega)).1 : R (30*q+11) (36*q+13))
  have n55 : R 2 (27*q+8) := tr n53 (hR.symm (cst (st (27*q+8) (by unfold dom; omega)) rfl (l21 q (by omega)).2.1 : R (27*q+8) (15*q+4)))
  have n56 : R 2 (12*q+1) := tr n54 (cst (st (36*q+13) (by unfold dom; omega)) rfl (l40 q (by omega)).2 : R (36*q+13) (12*q+1))
  have n57 : R 2 (27*q+6) := tr n55 (hR.symm (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (27*q+6) (27*q+8)))
  have n58 : R 2 (36*q+14) := tr n56 (cst (st (12*q+1) (by unfold dom; omega)) rfl (l45 q (by omega)).1 : R (12*q+1) (36*q+14))
  have n59 : R 2 (27*q+9) := tr n57 (hR.symm (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (27*q+9) (27*q+6)))
  have n60 : R 2 (6*q-1) := tr n58 (cst (st (36*q+14) (by unfold dom; omega)) rfl (l44 q (by omega)).2 : R (36*q+14) (6*q-1))
  have A0_0 : ∀ j, j < 3*q-2 → R 2 (2 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n0 (cst (G0_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n37 rfl (by omega)
  have A0_1 : ∀ j, j < 3*q-2 → R 2 (9*q+1 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-3) ∨ j = 0 by omega) with e | e
    · exact tr n10 (cst (G0_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n19 rfl (by omega)
  have A0_2 : ∀ j, j < 3*q-2 → R 2 (27*q+6 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n57 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < 3*q-2 → R 2 (36*q+6 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n13 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < 3*q-2 → R 2 (9*q+3 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n2 (cst (G1_1_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n35 rfl (by omega)
  have A1_2 : ∀ j, j < 3*q-2 → R 2 (27*q+9 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n59 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 3*q-2 → R 2 (15*q+5 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n11 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < 3*q-2 → R 2 (36*q+7 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-3) ∨ j = 0 by omega) with e | e
    · exact tr n8 (cst (G2_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n17 rfl (by omega)
  have A2_2 : ∀ j, j < 3*q-2 → R 2 (21*q+6 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n3 (cst (G2_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n39 rfl (by omega)
  have A3_0 : ∀ j, j < 3*q-2 → R 2 (3 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n5 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n33 rfl (by omega)
  have A3_1 : ∀ j, j < 3*q-2 → R 2 (15*q+3 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n14 (cst (G3_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_2 : ∀ j, j < 3*q-2 → R 2 (21*q+3 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n6 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n41 rfl (by omega)
  exact cov2 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n40 n36 n24 n53 n29 n15 n31 n43 n42 n32 n49 n22 n26 n34 n45 n51 n55 n28 n20 n38 n18 n60 n47 n30 n21 n23 n25 n27 n46 n44 n50 n48 n54 n52 n58 n56

end C3.C
end

section
open Equiv
namespace C3.C
open C7

lemma apx (q : ℕ) (hq : 5 ≤ q) : ∀ j < 6, ∀ p < 3, 2 ≤ D q j p ∧ D q j p + 2 ≤ 36*q+9 ∧ D q j p % 3 = D q j 0 % 3 ∧ D q j p % 3 ≠ 0 ∧
    ph q ((p + D q j p) % 3) (36*q+9 + j) = 36*q+9 - D q j p := by
  intro j hj p hp
  interval_cases j <;> interval_cases p
  · have e : D q 0 0 = 27*q+8 := by unfold D; simp
    rw [e, show (0 + (27*q+8)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l28 q (by omega)).2.trans (by omega)
  · have e : D q 0 1 = 6*q-1 := by unfold D; simp
    have e0 : D q 0 0 = 27*q+8 := by unfold D; simp
    rw [e0, e, show (1 + (6*q-1)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l29 q (by omega)).2.trans (by omega)
  · have e : D q 0 2 = 12*q+5 := by unfold D; simp
    have e0 : D q 0 0 = 27*q+8 := by unfold D; simp
    rw [e0, e, show (2 + (12*q+5)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l30 q (by omega)).2.trans (by omega)
  · have e : D q 1 0 = 6*q+1 := by unfold D; simp
    rw [e, show (0 + (6*q+1)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l31 q (by omega)).2.trans (by omega)
  · have e : D q 1 1 = 24*q+4 := by unfold D; simp
    have e0 : D q 1 0 = 6*q+1 := by unfold D; simp
    rw [e0, e, show (1 + (24*q+4)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l32 q (by omega)).2.trans (by omega)
  · have e : D q 1 2 = 6*q-2 := by unfold D; simp
    have e0 : D q 1 0 = 6*q+1 := by unfold D; simp
    rw [e0, e, show (2 + (6*q-2)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l33 q (by omega)).2.trans (by omega)
  · have e : D q 2 0 = 18*q+5 := by unfold D; simp
    rw [e, show (0 + (18*q+5)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l34 q (by omega)).2.trans (by omega)
  · have e : D q 2 1 = 30*q+8 := by unfold D; simp
    have e0 : D q 2 0 = 18*q+5 := by unfold D; simp
    rw [e0, e, show (1 + (30*q+8)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l35 q (by omega)).2.trans (by omega)
  · have e : D q 2 2 = 24*q+8 := by unfold D; simp
    have e0 : D q 2 0 = 18*q+5 := by unfold D; simp
    rw [e0, e, show (2 + (24*q+8)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l36 q (by omega)).2.trans (by omega)
  · have e : D q 3 0 = 12*q+4 := by unfold D; simp
    rw [e, show (0 + (12*q+4)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l37 q (by omega)).2.trans (by omega)
  · have e : D q 3 1 = 6*q-2 := by unfold D; simp
    have e0 : D q 3 0 = 12*q+4 := by unfold D; simp
    rw [e0, e, show (1 + (6*q-2)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l38 q (by omega)).2.trans (by omega)
  · have e : D q 3 2 = 18*q+4 := by unfold D; simp
    have e0 : D q 3 0 = 12*q+4 := by unfold D; simp
    rw [e0, e, show (2 + (18*q+4)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l39 q (by omega)).2.trans (by omega)
  · have e : D q 4 0 = 24*q+8 := by unfold D; simp
    rw [e, show (0 + (24*q+8)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l40 q (by omega)).2.trans (by omega)
  · have e : D q 4 1 = 18*q+5 := by unfold D; simp
    have e0 : D q 4 0 = 24*q+8 := by unfold D; simp
    rw [e0, e, show (1 + (18*q+5)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l41 q (by omega)).2.trans (by omega)
  · have e : D q 4 2 = 30*q+11 := by unfold D; simp
    have e0 : D q 4 0 = 24*q+8 := by unfold D; simp
    rw [e0, e, show (2 + (30*q+11)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l42 q (by omega)).2.trans (by omega)
  · have e : D q 5 0 = 21*q+4 := by unfold D; simp
    rw [e, show (0 + (21*q+4)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l43 q (by omega)).2.trans (by omega)
  · have e : D q 5 1 = 30*q+10 := by unfold D; simp
    have e0 : D q 5 0 = 21*q+4 := by unfold D; simp
    rw [e0, e, show (1 + (30*q+10)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l44 q (by omega)).2.trans (by omega)
  · have e : D q 5 2 = 12*q+1 := by unfold D; simp
    have e0 : D q 5 0 = 21*q+4 := by unfold D; simp
    rw [e0, e, show (2 + (12*q+1)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l45 q (by omega)).2.trans (by omega)

lemma sums (q : ℕ) (hq : 5 ≤ q) : ∀ j < 6, Nat.gcd (D q j 0 + D q j 1 + D q j 2) (36*q+9) = 3 := by
  intro j hj
  interval_cases j
  · have e : D q 0 0 + D q 0 1 + D q 0 2 = 45*q+12 := by unfold D; simp; omega
    rw [e]; exact gcd_three 4 5 3 (by omega) (by omega) (by omega)
  · have e : D q 1 0 + D q 1 1 + D q 1 2 = 36*q+3 := by unfold D; simp; omega
    rw [e]; exact gcd_three 1 1 6 (by omega) (by omega) (by omega)
  · have e : D q 2 0 + D q 2 1 + D q 2 2 = 72*q+21 := by unfold D; simp; omega
    rw [e]; exact gcd_three 1 2 3 (by omega) (by omega) (by omega)
  · have e : D q 3 0 + D q 3 1 + D q 3 2 = 36*q+6 := by unfold D; simp; omega
    rw [e]; exact gcd_three 1 1 3 (by omega) (by omega) (by omega)
  · have e : D q 4 0 + D q 4 1 + D q 4 2 = 72*q+24 := by unfold D; simp; omega
    rw [e]; exact gcd_three 1 2 6 (by omega) (by omega) (by omega)
  · have e : D q 5 0 + D q 5 1 + D q 5 2 = 63*q+15 := by unfold D; simp; omega
    rw [e]; exact gcd_three 4 7 3 (by omega) (by omega) (by omega)

theorem bas (q : ℕ) (hq : 5 ≤ q) : Bas (36*q+9) (ph q) (D q) where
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

end C3.C
end

section
open Equiv
namespace C3.C
open C7

set_option maxHeartbeats 4000000 in
theorem connH0 (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (36*q+9) x → x ≠ 18*q+5 → x ≠ 36*q+9 → x ≠ 36*q+13 → R x (ph q 0 x)) (a0 : R (18*q+5) (30*q+10)) (a1 : R (36*q+9) (18*q+4)) (a2 : R (36*q+13) (36*q+11)) :
    ∀ y, dom (36*q+9) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 3*q-2 → R (2 + 2*j) (9*q+3 + 1*j) := by
    intro j hj
    exact cst (st (2 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 3*q-2 → R (9*q+1 - 1*j) (36*q+7 - 2*j) := by
    intro j hj
    exact cst (st (9*q+1 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 3*q-2 → R (27*q+6 - 1*j) (27*q+8 + 1*j) := by
    intro j hj
    exact cst (st (27*q+6 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 3*q-2 → R (36*q+6 - 2*j) (9*q - 1*j) := by
    intro j hj
    exact cst (st (36*q+6 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 3*q-2 → R (9*q+3 + 1*j) (3 + 2*j) := by
    intro j hj
    exact cst (st (9*q+3 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 3*q-2 → R (27*q+9 + 1*j) (27*q+6 - 1*j) := by
    intro j hj
    exact cst (st (27*q+9 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 3*q-2 → R (15*q+5 + 1*j) (15*q+3 - 1*j) := by
    intro j hj
    exact cst (st (15*q+5 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 3*q-2 → R (36*q+7 - 2*j) (21*q+4 - 1*j) := by
    intro j hj
    exact cst (st (36*q+7 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 3*q-2 → R (21*q+6 + 1*j) (2 + 2*j) := by
    intro j hj
    exact cst (st (21*q+6 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 3*q-2 → R (3 + 2*j) (15*q+6 + 1*j) := by
    intro j hj
    exact cst (st (3 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 3*q-2 → R (15*q+3 - 1*j) (36*q+6 - 2*j) := by
    intro j hj
    exact cst (st (15*q+3 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 3*q-2 → R (21*q+3 - 1*j) (21*q+6 + 1*j) := by
    intro j hj
    exact cst (st (21*q+3 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 0 < 3*q-4 → R (2 + 2*(j+0)) (2 + 2*(j+1)) := by
    intro j hj
    have w0 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (21*q+6 + 1*(j+1)) (2 + 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_0_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (2 + 2*(0)) (2 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 1 < 3*q-3 → R (9*q+1 - 1*(j+1)) (9*q+1 - 1*(j+2)) := by
    intro j hj
    have w0 : R (9*q+1 - 1*(j+1)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_1_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (9*q+1 - 1*(1)) (9*q+1 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 3*q-2 → R (27*q+6 - 1*(j+1)) (27*q+6 - 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+6 - 1*(j+1)) (27*q+8 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+8 + 1*(j+1)) (27*q+6 - 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (27*q+6 - 1*(0)) (27*q+6 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < 3*q-3 → R (36*q+6 - 2*(j+0)) (36*q+6 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+6 - 2*(j+0)) (9*q - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q - 1*(j+0)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (36*q+6 - 2*(0)) (36*q+6 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 0 < 3*q-4 → R (9*q+3 + 1*(j+0)) (9*q+3 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (21*q+6 + 1*(j+1)) (2 + 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (2 + 2*(j+1)) (9*q+3 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_1_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (9*q+3 + 1*(0)) (9*q+3 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 3*q-2 → R (27*q+9 + 1*(j+1)) (27*q+9 + 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+9 + 1*(j+1)) (27*q+6 - 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+6 - 1*(j+1)) (27*q+8 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (27*q+9 + 1*(0)) (27*q+9 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 3*q-3 → R (15*q+5 + 1*(j+0)) (15*q+5 + 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+5 + 1*(j+0)) (15*q+3 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+3 - 1*(j+0)) (36*q+6 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+6 - 2*(j+0)) (9*q - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q - 1*(j+0)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (15*q+5 + 1*(0)) (15*q+5 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 1 < 3*q-3 → R (36*q+7 - 2*(j+1)) (36*q+7 - 2*(j+2)) := by
    intro j hj
    have w0 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_1_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (36*q+7 - 2*(1)) (36*q+7 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 0 < 3*q-4 → R (21*q+6 + 1*(j+0)) (21*q+6 + 1*(j+1)) := by
    intro j hj
    have w0 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_2_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (21*q+6 + 1*(0)) (21*q+6 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 3*q-4 → R (3 + 2*(j+0)) (3 + 2*(j+1)) := by
    intro j hj
    have w0 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (21*q+6 + 1*(j+1)) (2 + 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (2 + 2*(j+1)) (9*q+3 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (9*q+3 + 1*(j+1)) (3 + 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (3 + 2*(0)) (3 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 0 < 3*q-3 → R (15*q+3 - 1*(j+0)) (15*q+3 - 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+3 - 1*(j+0)) (36*q+6 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+6 - 2*(j+0)) (9*q - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q - 1*(j+0)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_1_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (15*q+3 - 1*(0)) (15*q+3 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 0 < 3*q-4 → R (21*q+3 - 1*(j+0)) (21*q+3 - 1*(j+1)) := by
    intro j hj
    have w0 : R (21*q+3 - 1*(j+0)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_2_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (21*q+3 - 1*(0)) (21*q+3 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (6*q-6) := tr n0 (cst (G0_0_0 (3*q-4) (by omega)) (by omega) (by omega) : R (2) (6*q-6))
  have n2 : R 2 (9*q+3) := tr n0 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (2) (9*q+3))
  have n3 : R 2 (21*q+6) := tr n0 (hR.symm (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (21*q+6) (2)))
  have n4 : R 2 (12*q-1) := tr n1 (cst (e0_0 (3*q-4) (by omega)) (by omega) (by omega) : R (6*q-6) (12*q-1))
  have n5 : R 2 (3) := tr n2 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (9*q+3) (3))
  have n6 : R 2 (21*q+3) := tr n3 (hR.symm (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (21*q+3) (21*q+6)))
  have n7 : R 2 (6*q-5) := tr n4 (cst (e1_1 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q-1) (6*q-5))
  have n8 : R 2 (36*q+5) := tr n6 (hR.symm (cst (e2_1 (1) (by omega)) (by omega) (by omega) : R (36*q+5) (21*q+3)))
  have n9 : R 2 (18*q+2) := tr n7 (cst (e3_0 (3*q-4) (by omega)) (by omega) (by omega) : R (6*q-5) (18*q+2))
  have n10 : R 2 (9*q) := tr n8 (hR.symm (cst (e0_1 (1) (by omega)) (by omega) (by omega) : R (9*q) (36*q+5)))
  have n11 : R 2 (15*q+5) := tr n9 (hR.symm (cst (G2_0_0 (3*q-3) (by omega)) (by omega) (by omega) : R (15*q+5) (18*q+2)))
  have n12 : R 2 (12*q+6) := tr n9 (cst (e2_0 (3*q-3) (by omega)) (by omega) (by omega) : R (18*q+2) (12*q+6))
  have n13 : R 2 (36*q+6) := tr n10 (hR.symm (cst (e1_0 (0) (by omega)) (by omega) (by omega) : R (36*q+6) (9*q)))
  have n14 : R 2 (15*q+3) := tr n11 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (15*q+5) (15*q+3))
  have n15 : R 2 (30*q+10) := tr n11 (hR.symm (cst (st (30*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).1 : R (30*q+10) (15*q+5)))
  have n16 : R 2 (30*q+12) := tr n12 (cst (e3_1 (3*q-3) (by omega)) (by omega) (by omega) : R (12*q+6) (30*q+12))
  have n17 : R 2 (18*q+5) := tr n15 (hR.symm (a0 : R (18*q+5) (30*q+10)))
  have n18 : R 2 (6*q+3) := tr n16 (cst (e1_0 (3*q-3) (by omega)) (by omega) (by omega) : R (30*q+12) (6*q+3))
  have n19 : R 2 (36*q+12) := tr n17 (hR.symm (cst (st (36*q+12) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l39 q (by omega)).2 : R (36*q+12) (18*q+5)))
  have n20 : R 2 (12*q+1) := tr n18 (cst (st (6*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega)).2.2 : R (6*q+3) (12*q+1))
  have n21 : R 2 (12*q+4) := tr n19 (hR.symm (cst (st (12*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l37 q (by omega)).1 : R (12*q+4) (36*q+12)))
  have n22 : R 2 (24*q+5) := tr n20 (cst (st (12*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega)).1 : R (12*q+1) (24*q+5))
  have n23 : R 2 (21*q+5) := tr n21 (hR.symm (cst (st (21*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l21 q (by omega)).1 : R (21*q+5) (12*q+4)))
  have n24 : R 2 (9*q+1) := tr n22 (cst (st (24*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l18 q (by omega)).1 : R (24*q+5) (9*q+1))
  have n25 : R 2 (12*q+3) := tr n23 (hR.symm (cst (st (12*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).2.2 : R (12*q+3) (21*q+5)))
  have n26 : R 2 (36*q+7) := tr n24 (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (9*q+1) (36*q+7))
  have n27 : R 2 (27*q+7) := tr n25 (hR.symm (cst (st (27*q+7) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l22 q (by omega)).2.1 : R (27*q+7) (12*q+3)))
  have n28 : R 2 (21*q+4) := tr n26 (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (36*q+7) (21*q+4))
  have n29 : R 2 (15*q+4) := tr n27 (hR.symm (cst (st (15*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l15 q (by omega)).1 : R (15*q+4) (27*q+7)))
  have n30 : R 2 (36*q+14) := tr n28 (cst (st (21*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l43 q (by omega)).1 : R (21*q+4) (36*q+14))
  have n31 : R 2 (24*q+6) := tr n29 (hR.symm (cst (st (24*q+6) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l22 q (by omega)).1 : R (24*q+6) (15*q+4)))
  have n32 : R 2 (24*q+8) := tr n30 (cst (st (36*q+14) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l45 q (by omega)).2 : R (36*q+14) (24*q+8))
  have n33 : R 2 (9*q+2) := tr n31 (hR.symm (cst (st (9*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).1 : R (9*q+2) (24*q+6)))
  have n34 : R 2 (36*q+13) := tr n32 (cst (st (24*q+8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l40 q (by omega)).1 : R (24*q+8) (36*q+13))
  have n35 : R 2 (18*q+4) := tr n33 (hR.symm (cst (st (18*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l20 q (by omega)).1 : R (18*q+4) (9*q+2)))
  have n36 : R 2 (36*q+11) := tr n34 (a2 : R (36*q+13) (36*q+11))
  have n37 : R 2 (36*q+9) := tr n35 (hR.symm (a1 : R (36*q+9) (18*q+4)))
  have n38 : R 2 (6*q+1) := tr n36 (cst (st (36*q+11) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l35 q (by omega)).2 : R (36*q+11) (6*q+1))
  have n39 : R 2 (27*q+8) := tr n37 (hR.symm (cst (st (27*q+8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l28 q (by omega)).1 : R (27*q+8) (36*q+9)))
  have n40 : R 2 (36*q+10) := tr n38 (cst (st (6*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l31 q (by omega)).1 : R (6*q+1) (36*q+10))
  have n41 : R 2 (27*q+6) := tr n39 (hR.symm (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (27*q+6) (27*q+8)))
  have n42 : R 2 (30*q+11) := tr n40 (cst (st (36*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l33 q (by omega)).2 : R (36*q+10) (30*q+11))
  have n43 : R 2 (24*q+9) := tr n41 (cst (G0_2_0 (3*q-3) (by omega)) (by omega) (by omega) : R (27*q+6) (24*q+9))
  have n44 : R 2 (27*q+9) := tr n41 (hR.symm (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (27*q+9) (27*q+6)))
  have n45 : R 2 (18*q+6) := tr n42 (cst (st (30*q+11) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).2.1 : R (30*q+11) (18*q+6))
  have n46 : R 2 (30*q+6) := tr n43 (hR.symm (cst (e1_2 (3*q-3) (by omega)) (by omega) (by omega) : R (30*q+6) (24*q+9)))
  have n47 : R 2 (24*q+3) := tr n45 (cst (e3_2 (3*q-3) (by omega)) (by omega) (by omega) : R (18*q+6) (24*q+3))
  have n48 : R 2 (6*q-2) := tr n46 (hR.symm (cst (st (6*q-2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega)).1 : R (6*q-2) (30*q+6)))
  have n49 : R 2 (6*q-4) := tr n47 (cst (e2_2 (3*q-3) (by omega)) (by omega) (by omega) : R (24*q+3) (6*q-4))
  have n50 : R 2 (24*q+4) := tr n48 (hR.symm (cst (st (24*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).1 : R (24*q+4) (6*q-2)))
  have n51 : R 2 (12*q) := tr n49 (cst (e0_0 (3*q-3) (by omega)) (by omega) (by omega) : R (6*q-4) (12*q))
  have n52 : R 2 (6*q-1) := tr n50 (hR.symm (cst (st (6*q-1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l5 q (by omega)).1 : R (6*q-1) (24*q+4)))
  have n53 : R 2 (6*q-3) := tr n51 (cst (e1_1 (3*q-3) (by omega)) (by omega) (by omega) : R (12*q) (6*q-3))
  have n54 : R 2 (30*q+7) := tr n52 (hR.symm (cst (st (30*q+7) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).1 : R (30*q+7) (6*q-1)))
  have n55 : R 2 (18*q+3) := tr n53 (cst (e3_0 (3*q-3) (by omega)) (by omega) (by omega) : R (6*q-3) (18*q+3))
  have n56 : R 2 (6*q) := tr n54 (hR.symm (cst (st (6*q) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega)).1 : R (6*q) (30*q+7)))
  have n57 : R 2 (12*q+5) := tr n55 (cst (st (18*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).1 : R (18*q+3) (12*q+5))
  have n58 : R 2 (12*q+2) := tr n56 (hR.symm (cst (st (12*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l8 q (by omega)).1 : R (12*q+2) (6*q)))
  have n59 : R 2 (30*q+8) := tr n57 (cst (st (12*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l13 q (by omega)).1 : R (12*q+5) (30*q+8))
  have n60 : R 2 (6*q+2) := tr n58 (hR.symm (cst (st (6*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l17 q (by omega)).1 : R (6*q+2) (12*q+2)))
  have n61 : R 2 (24*q+7) := tr n59 (cst (st (30*q+8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l19 q (by omega)).1 : R (30*q+8) (24*q+7))
  have n62 : R 2 (30*q+9) := tr n60 (hR.symm (cst (st (30*q+9) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l8 q (by omega)).2.2 : R (30*q+9) (6*q+2)))
  have A0_0 : ∀ j, j < 3*q-2 → R 2 (2 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n0 (cst (G0_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n49 rfl (by omega)
  have A0_1 : ∀ j, j < 3*q-2 → R 2 (9*q+1 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-3) ∨ j = 0 by omega) with e | e
    · exact tr n10 (cst (G0_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n24 rfl (by omega)
  have A0_2 : ∀ j, j < 3*q-2 → R 2 (27*q+6 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n41 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < 3*q-2 → R 2 (36*q+6 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n13 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < 3*q-2 → R 2 (9*q+3 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n2 (cst (G1_1_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n51 rfl (by omega)
  have A1_2 : ∀ j, j < 3*q-2 → R 2 (27*q+9 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n44 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 3*q-2 → R 2 (15*q+5 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n11 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < 3*q-2 → R 2 (36*q+7 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-3) ∨ j = 0 by omega) with e | e
    · exact tr n8 (cst (G2_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n26 rfl (by omega)
  have A2_2 : ∀ j, j < 3*q-2 → R 2 (21*q+6 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n3 (cst (G2_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n47 rfl (by omega)
  have A3_0 : ∀ j, j < 3*q-2 → R 2 (3 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n5 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n53 rfl (by omega)
  have A3_1 : ∀ j, j < 3*q-2 → R 2 (15*q+3 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n14 (cst (G3_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_2 : ∀ j, j < 3*q-2 → R 2 (21*q+3 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n6 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n45 rfl (by omega)
  exact cov0 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n48 n18 n52 n56 n61 n20 n58 n62 n33 n25 n55 n42 n50 n15 n57 n54 n29 n60 n22 n59 n35 n23 n31 n27 n39 n37 n38 n40 n17 n36 n21 n19 n32 n34 n28 n30

end C3.C
end

section
open Equiv
namespace C3.C
open C7

set_option maxHeartbeats 4000000 in
theorem connH1 (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (36*q+9) x → x ≠ 6*q-2 → x ≠ 24*q+4 → x ≠ 36*q+14 → R x (ph q 1 x)) (a0 : R (6*q-2) (36*q+10)) (a1 : R (24*q+4) (15*q+5)) (a2 : R (36*q+14) (36*q+12)) :
    ∀ y, dom (36*q+9) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 3*q-2 → R (2 + 2*j) (9*q+3 + 1*j) := by
    intro j hj
    exact cst (st (2 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) 1 (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 3*q-2 → R (9*q+1 - 1*j) (36*q+7 - 2*j) := by
    intro j hj
    exact cst (st (9*q+1 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) 1 (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 3*q-2 → R (27*q+6 - 1*j) (27*q+8 + 1*j) := by
    intro j hj
    exact cst (st (27*q+6 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) 1 (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 3*q-2 → R (36*q+6 - 2*j) (9*q - 1*j) := by
    intro j hj
    exact cst (st (36*q+6 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) 1 (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 3*q-2 → R (9*q+3 + 1*j) (3 + 2*j) := by
    intro j hj
    exact cst (st (9*q+3 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) 1 (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 3*q-2 → R (27*q+9 + 1*j) (27*q+6 - 1*j) := by
    intro j hj
    exact cst (st (27*q+9 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) 1 (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 3*q-2 → R (15*q+5 + 1*j) (15*q+3 - 1*j) := by
    intro j hj
    exact cst (st (15*q+5 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) 1 (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 3*q-2 → R (36*q+7 - 2*j) (21*q+4 - 1*j) := by
    intro j hj
    exact cst (st (36*q+7 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) 1 (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 3*q-2 → R (21*q+6 + 1*j) (2 + 2*j) := by
    intro j hj
    exact cst (st (21*q+6 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) 1 (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 3*q-2 → R (3 + 2*j) (15*q+6 + 1*j) := by
    intro j hj
    exact cst (st (3 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) 1 (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 3*q-2 → R (15*q+3 - 1*j) (36*q+6 - 2*j) := by
    intro j hj
    exact cst (st (15*q+3 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) 1 (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 3*q-2 → R (21*q+3 - 1*j) (21*q+6 + 1*j) := by
    intro j hj
    exact cst (st (21*q+3 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) 1 (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 0 < 3*q-4 → R (2 + 2*(j+0)) (2 + 2*(j+1)) := by
    intro j hj
    have w0 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (21*q+6 + 1*(j+1)) (2 + 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_0_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (2 + 2*(0)) (2 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 1 < 3*q-3 → R (9*q+1 - 1*(j+1)) (9*q+1 - 1*(j+2)) := by
    intro j hj
    have w0 : R (9*q+1 - 1*(j+1)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_1_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (9*q+1 - 1*(1)) (9*q+1 - 1*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 3*q-2 → R (27*q+6 - 1*(j+1)) (27*q+6 - 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+6 - 1*(j+1)) (27*q+8 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+8 + 1*(j+1)) (27*q+6 - 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (27*q+6 - 1*(0)) (27*q+6 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < 3*q-3 → R (36*q+6 - 2*(j+0)) (36*q+6 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+6 - 2*(j+0)) (9*q - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q - 1*(j+0)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (36*q+6 - 2*(0)) (36*q+6 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 0 < 3*q-4 → R (9*q+3 + 1*(j+0)) (9*q+3 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (21*q+6 + 1*(j+1)) (2 + 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (2 + 2*(j+1)) (9*q+3 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_1_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (9*q+3 + 1*(0)) (9*q+3 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 3*q-2 → R (27*q+9 + 1*(j+1)) (27*q+9 + 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+9 + 1*(j+1)) (27*q+6 - 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+6 - 1*(j+1)) (27*q+8 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 3*q-2+0 → R (27*q+9 + 1*(0)) (27*q+9 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 3*q-3 → R (15*q+5 + 1*(j+0)) (15*q+5 + 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+5 + 1*(j+0)) (15*q+3 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+3 - 1*(j+0)) (36*q+6 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+6 - 2*(j+0)) (9*q - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q - 1*(j+0)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (15*q+5 + 1*(0)) (15*q+5 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 1 < 3*q-3 → R (36*q+7 - 2*(j+1)) (36*q+7 - 2*(j+2)) := by
    intro j hj
    have w0 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_1_0 : ∀ j, j + 1 ≤ 3*q-3+0 → R (36*q+7 - 2*(1)) (36*q+7 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 0 < 3*q-4 → R (21*q+6 + 1*(j+0)) (21*q+6 + 1*(j+1)) := by
    intro j hj
    have w0 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_2_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (21*q+6 + 1*(0)) (21*q+6 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 3*q-4 → R (3 + 2*(j+0)) (3 + 2*(j+1)) := by
    intro j hj
    have w0 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (21*q+4 - 1*(j+2)) (21*q+6 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (21*q+6 + 1*(j+1)) (2 + 2*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (2 + 2*(j+1)) (9*q+3 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (9*q+3 + 1*(j+1)) (3 + 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (3 + 2*(0)) (3 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 0 < 3*q-3 → R (15*q+3 - 1*(j+0)) (15*q+3 - 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+3 - 1*(j+0)) (36*q+6 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+6 - 2*(j+0)) (9*q - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q - 1*(j+0)) (36*q+7 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+7 - 2*(j+1)) (21*q+4 - 1*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (21*q+4 - 1*(j+1)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_1_0 : ∀ j, j + 0 ≤ 3*q-3+0 → R (15*q+3 - 1*(0)) (15*q+3 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 0 < 3*q-4 → R (21*q+3 - 1*(j+0)) (21*q+3 - 1*(j+1)) := by
    intro j hj
    have w0 : R (21*q+3 - 1*(j+0)) (21*q+6 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+6 + 1*(j+0)) (2 + 2*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (2 + 2*(j+0)) (9*q+3 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+3 + 1*(j+0)) (3 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (3 + 2*(j+0)) (15*q+6 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (15*q+6 + 1*(j+0)) (15*q+3 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (15*q+3 - 1*(j+1)) (36*q+6 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (36*q+6 - 2*(j+1)) (9*q - 1*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (9*q - 1*(j+1)) (36*q+7 - 2*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (36*q+7 - 2*(j+2)) (21*q+4 - 1*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_2_0 : ∀ j, j + 0 ≤ 3*q-4+0 → R (21*q+3 - 1*(0)) (21*q+3 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (6*q-6) := tr n0 (cst (G0_0_0 (3*q-4) (by omega)) (by omega) (by omega) : R (2) (6*q-6))
  have n2 : R 2 (9*q+3) := tr n0 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (2) (9*q+3))
  have n3 : R 2 (21*q+6) := tr n0 (hR.symm (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (21*q+6) (2)))
  have n4 : R 2 (12*q-1) := tr n1 (cst (e0_0 (3*q-4) (by omega)) (by omega) (by omega) : R (6*q-6) (12*q-1))
  have n5 : R 2 (3) := tr n2 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (9*q+3) (3))
  have n6 : R 2 (21*q+3) := tr n3 (hR.symm (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (21*q+3) (21*q+6)))
  have n7 : R 2 (6*q-5) := tr n4 (cst (e1_1 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q-1) (6*q-5))
  have n8 : R 2 (36*q+5) := tr n6 (hR.symm (cst (e2_1 (1) (by omega)) (by omega) (by omega) : R (36*q+5) (21*q+3)))
  have n9 : R 2 (18*q+2) := tr n7 (cst (e3_0 (3*q-4) (by omega)) (by omega) (by omega) : R (6*q-5) (18*q+2))
  have n10 : R 2 (9*q) := tr n8 (hR.symm (cst (e0_1 (1) (by omega)) (by omega) (by omega) : R (9*q) (36*q+5)))
  have n11 : R 2 (15*q+5) := tr n9 (hR.symm (cst (G2_0_0 (3*q-3) (by omega)) (by omega) (by omega) : R (15*q+5) (18*q+2)))
  have n12 : R 2 (12*q+6) := tr n9 (cst (e2_0 (3*q-3) (by omega)) (by omega) (by omega) : R (18*q+2) (12*q+6))
  have n13 : R 2 (36*q+6) := tr n10 (hR.symm (cst (e1_0 (0) (by omega)) (by omega) (by omega) : R (36*q+6) (9*q)))
  have n14 : R 2 (15*q+3) := tr n11 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (15*q+5) (15*q+3))
  have n15 : R 2 (24*q+4) := tr n11 (hR.symm (a1 : R (24*q+4) (15*q+5)))
  have n16 : R 2 (30*q+12) := tr n12 (cst (e3_1 (3*q-3) (by omega)) (by omega) (by omega) : R (12*q+6) (30*q+12))
  have n17 : R 2 (36*q+9) := tr n15 (hR.symm (cst (st (36*q+9) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l30 q (by omega)).2 : R (36*q+9) (24*q+4)))
  have n18 : R 2 (6*q+3) := tr n16 (cst (e1_0 (3*q-3) (by omega)) (by omega) (by omega) : R (30*q+12) (6*q+3))
  have n19 : R 2 (6*q-1) := tr n17 (hR.symm (cst (st (6*q-1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l29 q (by omega)).1 : R (6*q-1) (36*q+9)))
  have n20 : R 2 (30*q+9) := tr n18 (cst (st (6*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l27 q (by omega)).2.1 : R (6*q+3) (30*q+9))
  have n21 : R 2 (21*q+4) := tr n19 (hR.symm (cst (st (21*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).2.1 : R (21*q+4) (6*q-1)))
  have n22 : R 2 (12*q+4) := tr n20 (cst (st (30*q+9) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l24 q (by omega)).2.2 : R (30*q+9) (12*q+4))
  have n23 : R 2 (36*q+7) := tr n21 (hR.symm (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (36*q+7) (21*q+4)))
  have n24 : R 2 (24*q+8) := tr n22 (cst (st (12*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega)).2.1 : R (12*q+4) (24*q+8))
  have n25 : R 2 (9*q+1) := tr n23 (hR.symm (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (9*q+1) (36*q+7)))
  have n26 : R 2 (30*q+11) := tr n24 (cst (st (24*q+8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega)).2.1 : R (24*q+8) (30*q+11))
  have n27 : R 2 (24*q+5) := tr n25 (hR.symm (cst (st (24*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l21 q (by omega)).2.2 : R (24*q+5) (9*q+1)))
  have n28 : R 2 (18*q+6) := tr n26 (cst (st (30*q+11) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).2.2 : R (30*q+11) (18*q+6))
  have n29 : R 2 (36*q+12) := tr n27 (hR.symm (cst (st (36*q+12) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l37 q (by omega)).2 : R (36*q+12) (24*q+5)))
  have n30 : R 2 (24*q+3) := tr n28 (cst (e3_2 (3*q-3) (by omega)) (by omega) (by omega) : R (18*q+6) (24*q+3))
  have n31 : R 2 (36*q+14) := tr n29 (hR.symm (a2 : R (36*q+14) (36*q+12)))
  have n32 : R 2 (6*q-4) := tr n30 (cst (e2_2 (3*q-3) (by omega)) (by omega) (by omega) : R (24*q+3) (6*q-4))
  have n33 : R 2 (30*q+10) := tr n31 (hR.symm (cst (st (30*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l44 q (by omega)).1 : R (30*q+10) (36*q+14)))
  have n34 : R 2 (12*q) := tr n32 (cst (e0_0 (3*q-3) (by omega)) (by omega) (by omega) : R (6*q-4) (12*q))
  have n35 : R 2 (24*q+7) := tr n33 (hR.symm (cst (st (24*q+7) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l25 q (by omega)).1 : R (24*q+7) (30*q+10)))
  have n36 : R 2 (6*q-3) := tr n34 (cst (e1_1 (3*q-3) (by omega)) (by omega) (by omega) : R (12*q) (6*q-3))
  have n37 : R 2 (30*q+7) := tr n35 (hR.symm (cst (st (30*q+7) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l23 q (by omega)).1 : R (30*q+7) (24*q+7)))
  have n38 : R 2 (18*q+3) := tr n36 (cst (e3_0 (3*q-3) (by omega)) (by omega) (by omega) : R (6*q-3) (18*q+3))
  have n39 : R 2 (6*q+1) := tr n37 (hR.symm (cst (st (6*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l26 q (by omega)).1 : R (6*q+1) (30*q+7)))
  have n40 : R 2 (12*q+5) := tr n38 (cst (st (18*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).2.1 : R (18*q+3) (12*q+5))
  have n41 : R 2 (12*q+2) := tr n39 (hR.symm (cst (st (12*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l19 q (by omega)).2.2 : R (12*q+2) (6*q+1)))
  have n42 : R 2 (18*q+4) := tr n40 (cst (st (12*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l5 q (by omega)).2.2 : R (12*q+5) (18*q+4))
  have n43 : R 2 (6*q+2) := tr n41 (hR.symm (cst (st (6*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega)).2.2 : R (6*q+2) (12*q+2)))
  have n44 : R 2 (6*q) := tr n42 (cst (st (18*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l24 q (by omega)).1 : R (18*q+4) (6*q))
  have n45 : R 2 (12*q+1) := tr n43 (hR.symm (cst (st (12*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).2.1 : R (12*q+1) (6*q+2)))
  have n46 : R 2 (12*q+3) := tr n44 (cst (st (6*q) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l27 q (by omega)).1 : R (6*q) (12*q+3))
  have n47 : R 2 (36*q+11) := tr n45 (hR.symm (cst (st (36*q+11) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l36 q (by omega)).2 : R (36*q+11) (12*q+1)))
  have n48 : R 2 (21*q+5) := tr n46 (cst (st (12*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l15 q (by omega)).2.1 : R (12*q+3) (21*q+5))
  have n49 : R 2 (30*q+8) := tr n47 (hR.symm (cst (st (30*q+8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l35 q (by omega)).1 : R (30*q+8) (36*q+11)))
  have n50 : R 2 (9*q+2) := tr n48 (cst (st (21*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l22 q (by omega)).2.2 : R (21*q+5) (9*q+2))
  have n51 : R 2 (36*q+10) := tr n49 (hR.symm (cst (st (36*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l31 q (by omega)).2 : R (36*q+10) (30*q+8)))
  have n52 : R 2 (24*q+6) := tr n50 (cst (st (9*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l15 q (by omega)).2.2 : R (9*q+2) (24*q+6))
  have n53 : R 2 (6*q-2) := tr n51 (hR.symm (a0 : R (6*q-2) (36*q+10)))
  have n54 : R 2 (30*q+6) := tr n52 (cst (st (24*q+6) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l27 q (by omega)).2.2 : R (24*q+6) (30*q+6))
  have n55 : R 2 (36*q+13) := tr n53 (hR.symm (cst (st (36*q+13) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l42 q (by omega)).2 : R (36*q+13) (6*q-2)))
  have n56 : R 2 (27*q+9) := tr n54 (hR.symm (cst (G1_2_0 (3*q-3) (by omega)) (by omega) (by omega) : R (27*q+9) (30*q+6)))
  have n57 : R 2 (18*q+5) := tr n55 (hR.symm (cst (st (18*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l41 q (by omega)).1 : R (18*q+5) (36*q+13)))
  have n58 : R 2 (27*q+6) := tr n56 (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (27*q+9) (27*q+6))
  have n59 : R 2 (27*q+7) := tr n57 (hR.symm (cst (st (27*q+7) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l20 q (by omega)).2.1 : R (27*q+7) (18*q+5)))
  have n60 : R 2 (27*q+8) := tr n58 (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (27*q+6) (27*q+8))
  have n61 : R 2 (15*q+4) := tr n59 (hR.symm (cst (st (15*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l16 q (by omega)).1 : R (15*q+4) (27*q+7)))
  have A0_0 : ∀ j, j < 3*q-2 → R 2 (2 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n0 (cst (G0_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n32 rfl (by omega)
  have A0_1 : ∀ j, j < 3*q-2 → R 2 (9*q+1 - 1*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-3) ∨ j = 0 by omega) with e | e
    · exact tr n10 (cst (G0_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n25 rfl (by omega)
  have A0_2 : ∀ j, j < 3*q-2 → R 2 (27*q+6 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n58 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < 3*q-2 → R 2 (36*q+6 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n13 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < 3*q-2 → R 2 (9*q+3 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n2 (cst (G1_1_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n34 rfl (by omega)
  have A1_2 : ∀ j, j < 3*q-2 → R 2 (27*q+9 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n56 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 3*q-2 → R 2 (15*q+5 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n11 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < 3*q-2 → R 2 (36*q+7 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-3) ∨ j = 0 by omega) with e | e
    · exact tr n8 (cst (G2_1_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n23 rfl (by omega)
  have A2_2 : ∀ j, j < 3*q-2 → R 2 (21*q+6 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n3 (cst (G2_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n30 rfl (by omega)
  have A3_0 : ∀ j, j < 3*q-2 → R 2 (3 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n5 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n36 rfl (by omega)
  have A3_1 : ∀ j, j < 3*q-2 → R 2 (15*q+3 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n14 (cst (G3_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_2 : ∀ j, j < 3*q-2 → R 2 (21*q+3 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 by omega) with e | e
    · exact tr n6 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n28 rfl (by omega)
  exact cov1 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n24 n40 n43 n22 n38 n26 n21 n45 n46 n50 n61 n60 n41 n59 n27 n48 n37 n42 n20 n35 n39 n44 n18 n52 n19 n17 n51 n15 n49 n47 n29 n53 n57 n55 n31 n33

end C3.C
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
namespace C3.C
open C7

private lemma iffA {G D N A : Prop} (n : ¬ N) (d : ¬ D) (h : G ↔ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
private lemma iffN {G D N A : Prop} (n : N) (h : A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
private lemma iffD {G D N A : Prop} (d : D) (n : ¬ N) (h : ¬ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto

def L (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 6*q-1
  | 3 => 6*q+7
  | 4 => 6*q+8
  | 5 => 9*q
  | 6 => 9*q+8
  | 7 => 12*q-3
  | 8 => 15*q
  | 9 => 15*q+1
  | 10 => 15*q+2
  | 11 => 15*q+3
  | 12 => 15*q+6
  | 13 => 18*q+4
  | 14 => 18*q+5
  | 15 => 21*q+1
  | 16 => 21*q+7
  | 17 => 21*q+8
  | 18 => 24*q+3
  | 19 => 24*q+5
  | 20 => 27*q+2
  | 21 => 27*q+3
  | 22 => 27*q+6
  | 23 => 30*q+10
  | 24 => 33*q+5
  | 25 => 33*q+7
  | 26 => 36*q+9
  | 27 => 36*q+10
  | 28 => 36*q+11
  | 29 => 36*q+12
  | 30 => 36*q+13
  | 31 => 36*q+14
  | _ => 0

def T0 : List Cor := [(0, 14, 28), (0, 26, 23), (0, 30, 13), (1, 2, 29), (1, 19, 27), (1, 31, 12), (2, 7, 27), (2, 13, 26), (2, 18, 29), (2, 27, 13), (2, 28, 18), (3, 7, 13), (4, 13, 7), (5, 9, 27), (5, 15, 24), (5, 28, 9), (6, 10, 16), (6, 12, 27), (6, 16, 11), (8, 12, 19), (8, 24, 28), (8, 28, 15), (9, 19, 12), (9, 24, 15), (10, 21, 31), (10, 30, 21), (12, 16, 27), (13, 18, 26), (14, 23, 26), (14, 26, 22), (14, 27, 23), (17, 20, 25), (17, 22, 27), (17, 25, 21), (22, 25, 27)]
def T1 : List Cor := [(0, 14, 23), (0, 26, 13), (0, 30, 28), (1, 2, 27), (1, 19, 12), (1, 31, 29), (2, 7, 13), (2, 13, 18), (2, 18, 26), (2, 28, 29), (2, 29, 27), (3, 4, 13), (3, 7, 4), (5, 9, 24), (5, 15, 9), (5, 28, 27), (6, 10, 11), (6, 12, 16), (6, 16, 27), (7, 27, 13), (8, 9, 19), (8, 12, 9), (8, 24, 15), (9, 27, 28), (10, 16, 11), (10, 30, 31), (12, 19, 27), (12, 27, 31), (13, 26, 30), (14, 26, 23), (14, 27, 22), (14, 28, 26), (15, 24, 28), (17, 20, 21), (17, 22, 25), (17, 25, 27), (18, 29, 28), (20, 25, 21), (21, 31, 30), (22, 27, 26), (23, 26, 27), (26, 28, 30), (27, 29, 31)]
def nh : List (ℕ × ℕ) := [(3, 4), (8, 9), (10, 11), (20, 21), (26, 27), (26, 28), (26, 30), (27, 28), (27, 29), (27, 31), (28, 29), (28, 30), (29, 31), (30, 31)]
def dh : List (ℕ × ℕ) := [(8, 28), (10, 21)]
def new := nh ++ nh.map Prod.swap
def del := dh ++ dh.map Prod.swap

def os : ℕ → List Op
  | 0 => []
  | 1 => []
  | 2 => [(true, 28, 18, 29), (true, 7, 27, 13), (false, 13, 18, 26), (false, 29, 27, 1)]
  | 3 => [(false, 7, 4, 13)]
  | 4 => [(false, 13, 3, 7)]
  | 5 => [(true, 28, 9, 27), (false, 15, 9, 24)]
  | 6 => [(true, 10, 16, 11), (false, 12, 16, 27)]
  | 7 => [(true, 4, 13, 3), (false, 27, 13, 2)]
  | 8 => [(true, 24, 28, 15), (false, 12, 9, 19)]
  | 9 => [(true, 27, 5, 28), (false, 19, 8, 12), (false, 24, 5, 15)]
  | 10 => [(true, 30, 21, 31), (false, 16, 11, 6)]
  | 11 => [(false, 6, 10, 16)]
  | 12 => [(true, 9, 19, 8), (true, 16, 27, 6), (false, 1, 19, 31), (false, 19, 27, 31)]
  | 13 => [(true, 3, 7, 4), (true, 18, 26, 2), (false, 0, 26, 30), (false, 2, 7, 27)]
  | 14 => [(true, 27, 23, 26), (true, 27, 26, 22), (false, 28, 26, 0), (false, 26, 23, 0)]
  | 15 => [(true, 9, 24, 5), (false, 8, 24, 28)]
  | 16 => [(true, 11, 6, 10), (false, 27, 6, 12)]
  | 17 => [(true, 20, 25, 21), (false, 22, 25, 27)]
  | 18 => [(true, 29, 2, 28), (false, 26, 2, 13)]
  | 19 => [(true, 8, 12, 9), (false, 27, 12, 1)]
  | 20 => [(false, 25, 21, 17)]
  | 21 => [(true, 31, 10, 30), (false, 17, 20, 25)]
  | 22 => [(true, 25, 27, 17), (false, 14, 27, 26)]
  | 23 => [(true, 26, 14, 27), (false, 0, 14, 26)]
  | 24 => [(true, 5, 15, 9), (false, 28, 15, 8)]
  | 25 => [(true, 21, 17, 20), (false, 27, 17, 22)]
  | 26 => [(true, 2, 13, 18), (true, 22, 14, 23), (false, 22, 27, 23), (false, 23, 14, 0), (false, 14, 28, 0), (false, 28, 30, 0), (false, 30, 13, 0)]
  | 27 => [(true, 13, 2, 7), (true, 6, 12, 16), (true, 17, 22, 25), (false, 1, 2, 19), (false, 2, 29, 19), (false, 29, 31, 19), (false, 31, 12, 19), (false, 5, 28, 9), (false, 23, 26, 14), (false, 26, 22, 14)]
  | 28 => [(true, 15, 8, 24), (false, 0, 30, 14), (false, 30, 26, 14), (false, 9, 27, 5), (false, 18, 29, 2)]
  | 29 => [(false, 1, 31, 2), (false, 31, 27, 2), (false, 2, 28, 18)]
  | 30 => [(false, 13, 26, 0), (false, 26, 28, 0), (false, 21, 31, 10)]
  | 31 => [(false, 10, 30, 21), (false, 12, 27, 1), (false, 27, 29, 1)]
  | _ => []

set_option maxHeartbeats 4000000 in
theorem ck : Chk 32 (rots T0) (rots T1) new del := chk_of (by decide +kernel)

def W : ℕ → List (ℕ × ℕ)
  | 0 => [(14, 23), (26, 13), (30, 28)]
  | 1 => [(2, 27), (19, 12), (31, 29)]
  | _ => []

set_option maxHeartbeats 4000000 in
theorem fc : ∀ a < 32, fin (rots T0) (rots T1) a (RW (W a) (K0 (rots T0) (rots T1) a)) (os a) := fin_of (by decide +kernel)

lemma o0 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (0) (18*q+5) = 36*q+11 := by
  have h : ph q 0 (18*q+5) = 36*q+11 := by
      have h := (l34 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o1 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (0) (36*q+9) = 30*q+10 := by
  have h : ph q 0 (36*q+9) = 30*q+10 := by
      have h := (l29 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o2 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (0) (36*q+13) = 18*q+4 := by
  have h : ph q 0 (36*q+13) = 18*q+4 := by
      have h := (l41 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o3 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (1) (6*q-1) = 36*q+12 := by
  have h : ph q 1 (6*q-2) = 36*q+12 := by
      have h := (l38 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o4 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (1) (24*q+5) = 36*q+10 := by
  have h : ph q 1 (24*q+4) = 36*q+10 := by
      have h := (l32 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o5 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (1) (36*q+14) = 15*q+6 := by
  have h : ph q 1 (36*q+14) = 15*q+5 := by
      have h := (l43 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o6 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (6*q-1) (12*q-3) = 36*q+10 := by
  have h : ph q 2 (6*q-2) = 36*q+10 := by
      have h := (l33 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o7 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (6*q-1) (18*q+4) = 36*q+9 := by
  have h : ph q 2 (12*q+5) = 36*q+9 := by
      have h := (l30 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o8 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (6*q-1) (24*q+3) = 36*q+12 := by
  have h : ph q 2 (18*q+4) = 36*q+12 := by
      have h := (l39 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o9 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (6*q-1) (36*q+10) = 18*q+4 := by
  have h : ph q 2 (36*q+10) = 12*q+5 := by
      have h := (l32 q (by omega)).2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o10 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (6*q-1) (36*q+11) = 24*q+3 := by
  have h : ph q 2 (36*q+11) = 18*q+4 := by
      have h := (l34 q (by omega)).2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o11 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (6*q+7) (12*q-3) = 18*q+4 := by
  have h : ph q 1 (6*q-10) = 12*q-3 := by
      have h := (l0 q (by omega) 1 (by omega) (3*q-6) (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o12 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (6*q+8) (18*q+4) = 12*q-3 := by
  have h : ph q 2 (12*q-4) = 6*q-11 := by
      have h := (l1 q (by omega) 2 (by omega) (3*q-7) (by omega)).2.1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o13 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (9*q) (15*q+1) = 36*q+10 := by
  have h : ph q 0 (6*q+1) = 36*q+10 := by
      have h := (l31 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o14 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (9*q) (21*q+1) = 33*q+5 := by
  have h : ph q 0 (12*q+1) = 24*q+5 := by
      have h := (l7 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o15 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (9*q) (36*q+11) = 15*q+1 := by
  have h : ph q 0 (36*q+11) = 6*q+1 := by
      have h := (l35 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o16 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (9*q+8) (15*q+2) = 21*q+7 := by
  have h : ph q 2 (6*q-6) = 12*q-1 := by
      have h := (l0 q (by omega) 2 (by omega) (3*q-4) (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o17 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (9*q+8) (15*q+6) = 36*q+10 := by
  have h : ph q 2 (6*q-2) = 36*q+10 := by
      have h := (l33 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o18 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (9*q+8) (21*q+7) = 15*q+3 := by
  have h : ph q 2 (12*q-1) = 6*q-5 := by
      have h := (l1 q (by omega) 2 (by omega) (3*q-4) (by omega)).2.1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o19 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (15*q) (15*q+6) = 24*q+5 := by
  have h : ph q 0 (6) = 9*q+5 := by
      have h := (l0 q (by omega) 0 (by omega) (2) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o20 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (15*q) (33*q+5) = 36*q+11 := by
  have h : ph q 0 (18*q+5) = 36*q+11 := by
      have h := (l34 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o21 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (15*q) (36*q+11) = 21*q+1 := by
  have h : ph q 0 (36*q+11) = 6*q+1 := by
      have h := (l35 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o22 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (15*q+1) (24*q+5) = 15*q+6 := by
  have h : ph q 1 (9*q+4) = 5 := by
      have h := (l1 q (by omega) 1 (by omega) (1) (by omega)).2.1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o23 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (15*q+1) (33*q+5) = 21*q+1 := by
  have h : ph q 1 (18*q+4) = 6*q := by
      have h := (l24 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o24 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (15*q+2) (27*q+3) = 36*q+14 := by
  have h : ph q 2 (12*q+1) = 36*q+14 := by
      have h := (l45 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o25 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (15*q+2) (36*q+13) = 27*q+3 := by
  have h : ph q 2 (36*q+13) = 12*q+1 := by
      have h := (l40 q (by omega)).2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o26 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (15*q+6) (21*q+7) = 36*q+10 := by
  have h : ph q 0 (6*q+1) = 36*q+10 := by
      have h := (l31 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o27 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (18*q+4) (24*q+3) = 36*q+9 := by
  have h : ph q 1 (6*q-1) = 36*q+9 := by
      have h := (l29 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o28 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (18*q+5) (30*q+10) = 36*q+9 := by
  have h : ph q 2 (12*q+5) = 36*q+9 := by
      have h := (l30 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o29 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (18*q+5) (36*q+9) = 27*q+6 := by
  have h : ph q 2 (36*q+9) = 9*q+1 := by
      have h := (l28 q (by omega)).2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o30 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (18*q+5) (36*q+10) = 30*q+10 := by
  have h : ph q 2 (36*q+10) = 12*q+5 := by
      have h := (l32 q (by omega)).2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o31 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (21*q+8) (27*q+2) = 33*q+7 := by
  have h : ph q 2 (6*q-6) = 12*q-1 := by
      have h := (l0 q (by omega) 2 (by omega) (3*q-4) (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o32 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (21*q+8) (27*q+6) = 36*q+10 := by
  have h : ph q 2 (6*q-2) = 36*q+10 := by
      have h := (l33 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o33 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (21*q+8) (33*q+7) = 27*q+3 := by
  have h : ph q 2 (12*q-1) = 6*q-5 := by
      have h := (l1 q (by omega) 2 (by omega) (3*q-4) (by omega)).2.1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o34 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : fB (36*q+9) (ph q) (D q) (27*q+6) (33*q+7) = 36*q+10 := by
  have h : ph q 0 (6*q+1) = 36*q+10 := by
      have h := (l31 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem hold (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+9) (ph q) (D q)) : ∀ t ∈ T0, fB (36*q+9) (ph q) (D q) (L q t.1) (L q t.2.1) = L q t.2.2 :=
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
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem hnew (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ new, ¬ GB (36*q+9) (L q p.1) (L q p.2) := nGB2 <|
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+9) (6*q+7) (6*q+8) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+9) (15*q) (15*q+1) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+9) (15*q+2) (15*q+3) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+9) (27*q+2) (27*q+3) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+9) (36*q+9) (36*q+10) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+9) (36*q+9) (36*q+11) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+9) (36*q+9) (36*q+13) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+9) (36*q+10) (36*q+11) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+9) (36*q+10) (36*q+12) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+9) (36*q+10) (36*q+14) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+9) (36*q+11) (36*q+12) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+9) (36*q+11) (36*q+13) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+9) (36*q+12) (36*q+14) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+9) (36*q+13) (36*q+14) by unfold GB; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem hL (q : ℕ) (hq : 5 ≤ q) : ∀ i, i + 1 < 32 → L q i < L q (i+1) := by
  intro i hi
  have : i < 31 := by omega
  interval_cases i
  · show 0 < 1; omega
  · show 1 < 6*q-1; omega
  · show 6*q-1 < 6*q+7; omega
  · show 6*q+7 < 6*q+8; omega
  · show 6*q+8 < 9*q; omega
  · show 9*q < 9*q+8; omega
  · show 9*q+8 < 12*q-3; omega
  · show 12*q-3 < 15*q; omega
  · show 15*q < 15*q+1; omega
  · show 15*q+1 < 15*q+2; omega
  · show 15*q+2 < 15*q+3; omega
  · show 15*q+3 < 15*q+6; omega
  · show 15*q+6 < 18*q+4; omega
  · show 18*q+4 < 18*q+5; omega
  · show 18*q+5 < 21*q+1; omega
  · show 21*q+1 < 21*q+7; omega
  · show 21*q+7 < 21*q+8; omega
  · show 21*q+8 < 24*q+3; omega
  · show 24*q+3 < 24*q+5; omega
  · show 24*q+5 < 27*q+2; omega
  · show 27*q+2 < 27*q+3; omega
  · show 27*q+3 < 27*q+6; omega
  · show 27*q+6 < 30*q+10; omega
  · show 30*q+10 < 33*q+5; omega
  · show 33*q+5 < 33*q+7; omega
  · show 33*q+7 < 36*q+9; omega
  · show 36*q+9 < 36*q+10; omega
  · show 36*q+10 < 36*q+11; omega
  · show 36*q+11 < 36*q+12; omega
  · show 36*q+12 < 36*q+13; omega
  · show 36*q+13 < 36*q+14; omega

def pos (q x : ℕ) : ℕ :=
  if 6*q+8 ≤ x ∧ x ≤ 15*q then 0 + (x - (6*q+8))
  else if x = 36*q+11 then 9*q-7
  else if x = 36*q+14 then 9*q-6
  else if x = 36*q+9 then 9*q-5
  else if x = 36*q+12 then 9*q-4
  else if x = 36*q+13 then 9*q-3
  else if x = 36*q+10 then 9*q-2
  else if 0 ≤ x ∧ x ≤ 6*q+7 then 9*q-1 + (6*q+7 - x)
  else if 27*q+3 ≤ x ∧ x ≤ 36*q+8 then 15*q+7 + (36*q+8 - x)
  else if 15*q+1 ≤ x ∧ x ≤ 15*q+2 then 24*q+13 + (15*q+2 - x)
  else if 15*q+3 ≤ x ∧ x ≤ 27*q+2 then 24*q+15 + (x - (15*q+3))
  else x

/-- The vertex at the place `k` along the paths. -/
def P (q k : ℕ) : ℕ :=
  if k < 9*q-7 then 6*q+8 + (k - (0))
  else if k < 9*q-6 then 36*q+11
  else if k < 9*q-5 then 36*q+14
  else if k < 9*q-4 then 36*q+9
  else if k < 9*q-3 then 36*q+12
  else if k < 9*q-2 then 36*q+13
  else if k < 9*q-1 then 36*q+10
  else if k < 15*q+7 then 6*q+7 - (k - (9*q-1))
  else if k < 24*q+13 then 36*q+8 - (k - (15*q+7))
  else if k < 24*q+15 then 15*q+2 - (k - (24*q+13))
  else if k < 36*q+15 then 15*q+3 + (k - (24*q+15))
  else k

lemma pe0 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 6*q+8 ≤ x ∧ x ≤ 15*q) : pos q x = 0 + (x - (6*q+8)) := by
  unfold pos
  rw [if_pos (by omega)]

lemma Pe0 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 0 ≤ k ∧ k < 9*q-7) : P q k = 6*q+8 + (k - (0)) := by
  unfold P
  rw [if_pos (by omega)]

lemma pe1 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+11) : pos q x = 9*q-7 := by
  unfold pos
  iterate 1 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe1 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 9*q-7 ≤ k ∧ k < 9*q-6) : P q k = 36*q+11 := by
  unfold P
  iterate 1 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe2 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+14) : pos q x = 9*q-6 := by
  unfold pos
  iterate 2 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe2 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 9*q-6 ≤ k ∧ k < 9*q-5) : P q k = 36*q+14 := by
  unfold P
  iterate 2 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe3 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+9) : pos q x = 9*q-5 := by
  unfold pos
  iterate 3 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe3 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 9*q-5 ≤ k ∧ k < 9*q-4) : P q k = 36*q+9 := by
  unfold P
  iterate 3 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe4 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+12) : pos q x = 9*q-4 := by
  unfold pos
  iterate 4 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe4 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 9*q-4 ≤ k ∧ k < 9*q-3) : P q k = 36*q+12 := by
  unfold P
  iterate 4 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe5 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+13) : pos q x = 9*q-3 := by
  unfold pos
  iterate 5 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe5 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 9*q-3 ≤ k ∧ k < 9*q-2) : P q k = 36*q+13 := by
  unfold P
  iterate 5 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe6 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+10) : pos q x = 9*q-2 := by
  unfold pos
  iterate 6 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe6 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 9*q-2 ≤ k ∧ k < 9*q-1) : P q k = 36*q+10 := by
  unfold P
  iterate 6 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe7 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 0 ≤ x ∧ x ≤ 6*q+7) : pos q x = 9*q-1 + (6*q+7 - x) := by
  unfold pos
  iterate 7 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe7 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 9*q-1 ≤ k ∧ k < 15*q+7) : P q k = 6*q+7 - (k - (9*q-1)) := by
  unfold P
  iterate 7 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe8 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 27*q+3 ≤ x ∧ x ≤ 36*q+8) : pos q x = 15*q+7 + (36*q+8 - x) := by
  unfold pos
  iterate 8 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe8 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 15*q+7 ≤ k ∧ k < 24*q+13) : P q k = 36*q+8 - (k - (15*q+7)) := by
  unfold P
  iterate 8 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe9 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 15*q+1 ≤ x ∧ x ≤ 15*q+2) : pos q x = 24*q+13 + (15*q+2 - x) := by
  unfold pos
  iterate 9 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe9 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 24*q+13 ≤ k ∧ k < 24*q+15) : P q k = 15*q+2 - (k - (24*q+13)) := by
  unfold P
  iterate 9 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe10 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 15*q+3 ≤ x ∧ x ≤ 27*q+2) : pos q x = 24*q+15 + (x - (15*q+3)) := by
  unfold pos
  iterate 10 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe10 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 24*q+15 ≤ k ∧ k < 36*q+15) : P q k = 15*q+3 + (k - (24*q+15)) := by
  unfold P
  iterate 10 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma posP (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (hx : x < 36*q+15) : pos q x < 36*q+15 ∧ P q (pos q x) = x := by
  rcases (show (6*q+8 ≤ x ∧ x ≤ 15*q) ∨ (x = 36*q+11) ∨ (x = 36*q+14) ∨ (x = 36*q+9) ∨ (x = 36*q+12) ∨ (x = 36*q+13) ∨ (x = 36*q+10) ∨ (0 ≤ x ∧ x ≤ 6*q+7) ∨ (27*q+3 ≤ x ∧ x ≤ 36*q+8) ∨ (15*q+1 ≤ x ∧ x ≤ 15*q+2) ∨ (15*q+3 ≤ x ∧ x ≤ 27*q+2) by omega) with h | h | h | h | h | h | h | h | h | h | h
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

def J (q : ℕ) : List (ℕ × ℕ) := [(15*q, 36*q+11), (36*q+11, 36*q+14), (36*q+14, 36*q+9), (36*q+9, 36*q+12), (36*q+12, 36*q+13), (36*q+13, 36*q+10), (0, 36*q+8), (27*q+3, 15*q+2)]

lemma hN (q : ℕ) (hq : 5 ≤ q) : ∀ k, k+1 < 36*q+15 → k ≠ 9*q-2 → k ≠ 24*q+14 →
    P q (k+1) = P q k + 1 ∧ P q k + 1 < 36*q+9 ∨ P q k = P q (k+1) + 1 ∧ P q k < 36*q+9 ∨ (P q k, P q (k+1)) ∈ J q := by
  intro k h1 h2 h3
  rcases (show (0 ≤ k ∧ k+1 < 9*q-7) ∨ (9*q-1 ≤ k ∧ k+1 < 15*q+7) ∨ (15*q+7 ≤ k ∧ k+1 < 24*q+13) ∨ (24*q+13 ≤ k ∧ k+1 < 24*q+15) ∨ (24*q+15 ≤ k ∧ k+1 < 36*q+15) ∨ k+1 = 9*q-7 ∨ k+1 = 9*q-6 ∨ k+1 = 9*q-5 ∨ k+1 = 9*q-4 ∨ k+1 = 9*q-3 ∨ k+1 = 9*q-2 ∨ k+1 = 15*q+7 ∨ k+1 = 24*q+13 by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [Pe0 q hq k (by omega), Pe0 q hq (k+1) (by omega)]; left; omega
  · rw [Pe7 q hq k (by omega), Pe7 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe8 q hq k (by omega), Pe8 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe9 q hq k (by omega), Pe9 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe10 q hq k (by omega), Pe10 q hq (k+1) (by omega)]; left; omega
  · rw [(Pe0 q hq k (by omega)).trans (show _ = 15*q by omega), (Pe1 q hq (k+1) (by omega)).trans (show _ = 36*q+11 by omega)]; right; right; exact .head _
  · rw [(Pe1 q hq k (by omega)).trans (show _ = 36*q+11 by omega), (Pe2 q hq (k+1) (by omega)).trans (show _ = 36*q+14 by omega)]; right; right; exact .tail _ (.head _)
  · rw [(Pe2 q hq k (by omega)).trans (show _ = 36*q+14 by omega), (Pe3 q hq (k+1) (by omega)).trans (show _ = 36*q+9 by omega)]; right; right; exact .tail _ (.tail _ (.head _))
  · rw [(Pe3 q hq k (by omega)).trans (show _ = 36*q+9 by omega), (Pe4 q hq (k+1) (by omega)).trans (show _ = 36*q+12 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.head _)))
  · rw [(Pe4 q hq k (by omega)).trans (show _ = 36*q+12 by omega), (Pe5 q hq (k+1) (by omega)).trans (show _ = 36*q+13 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · rw [(Pe5 q hq k (by omega)).trans (show _ = 36*q+13 by omega), (Pe6 q hq (k+1) (by omega)).trans (show _ = 36*q+10 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · rw [(Pe7 q hq k (by omega)).trans (show _ = 0 by omega), (Pe8 q hq (k+1) (by omega)).trans (show _ = 36*q+8 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  · rw [(Pe8 q hq k (by omega)).trans (show _ = 27*q+3 by omega), (Pe9 q hq (k+1) (by omega)).trans (show _ = 15*q+2 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

lemma hJ (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ J q, GB (36*q+9) p.1 p.2 → Pr (L q) dh p.1 p.2 :=
  List.forall_mem_cons.2 ⟨fun _ => ⟨(8, 28), by decide, Or.inl ⟨show 15*q = 15*q by omega, show 36*q+11 = 36*q+11 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+9) (36*q+11) (36*q+14) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+9) (36*q+14) (36*q+9) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+9) (36*q+9) (36*q+12) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+9) (36*q+12) (36*q+13) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+9) (36*q+13) (36*q+10) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+9) (0) (36*q+8) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun _ => ⟨(10, 21), by decide, Or.inr ⟨show 27*q+3 = 27*q+3 by omega, show 15*q+2 = 15*q+2 by omega⟩⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩

lemma h1 (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ nh, Br (9*q-2) (24*q+14) (pos q (L q p.1)) (pos q (L q p.2)) :=
  List.forall_mem_cons.2 ⟨show Br (9*q-2) (24*q+14) (pos q (6*q+7)) (pos q (6*q+8)) by rw [pe7 q hq (6*q+7) (by omega), pe0 q hq (6*q+8) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (9*q-2) (24*q+14) (pos q (15*q)) (pos q (15*q+1)) by rw [pe0 q hq (15*q) (by omega), pe9 q hq (15*q+1) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (9*q-2) (24*q+14) (pos q (15*q+2)) (pos q (15*q+3)) by rw [pe9 q hq (15*q+2) (by omega), pe10 q hq (15*q+3) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (9*q-2) (24*q+14) (pos q (27*q+2)) (pos q (27*q+3)) by rw [pe10 q hq (27*q+2) (by omega), pe8 q hq (27*q+3) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (9*q-2) (24*q+14) (pos q (36*q+9)) (pos q (36*q+10)) by rw [pe3 q hq (36*q+9) (by omega), pe6 q hq (36*q+10) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (9*q-2) (24*q+14) (pos q (36*q+9)) (pos q (36*q+11)) by rw [pe3 q hq (36*q+9) (by omega), pe1 q hq (36*q+11) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (9*q-2) (24*q+14) (pos q (36*q+9)) (pos q (36*q+13)) by rw [pe3 q hq (36*q+9) (by omega), pe5 q hq (36*q+13) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (9*q-2) (24*q+14) (pos q (36*q+10)) (pos q (36*q+11)) by rw [pe6 q hq (36*q+10) (by omega), pe1 q hq (36*q+11) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (9*q-2) (24*q+14) (pos q (36*q+10)) (pos q (36*q+12)) by rw [pe6 q hq (36*q+10) (by omega), pe4 q hq (36*q+12) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (9*q-2) (24*q+14) (pos q (36*q+10)) (pos q (36*q+14)) by rw [pe6 q hq (36*q+10) (by omega), pe2 q hq (36*q+14) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (9*q-2) (24*q+14) (pos q (36*q+11)) (pos q (36*q+12)) by rw [pe1 q hq (36*q+11) (by omega), pe4 q hq (36*q+12) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (9*q-2) (24*q+14) (pos q (36*q+11)) (pos q (36*q+13)) by rw [pe1 q hq (36*q+11) (by omega), pe5 q hq (36*q+13) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (9*q-2) (24*q+14) (pos q (36*q+12)) (pos q (36*q+14)) by rw [pe4 q hq (36*q+12) (by omega), pe2 q hq (36*q+14) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (9*q-2) (24*q+14) (pos q (36*q+13)) (pos q (36*q+14)) by rw [pe5 q hq (36*q+13) (by omega), pe2 q hq (36*q+14) (by omega)]; unfold Br; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

lemma h0 (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ dh, ¬ Br (9*q-2) (24*q+14) (pos q (L q p.1)) (pos q (L q p.2)) :=
  List.forall_mem_cons.2 ⟨show ¬ Br (9*q-2) (24*q+14) (pos q (15*q)) (pos q (36*q+11)) by rw [pe0 q hq (15*q) (by omega), pe1 q hq (36*q+11) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (9*q-2) (24*q+14) (pos q (15*q+2)) (pos q (27*q+3)) by rw [pe9 q hq (15*q+2) (by omega), pe8 q hq (27*q+3) (by omega)]; unfold Br; omega,
  List.forall_mem_nil _⟩⟩

lemma hR (q : ℕ) (hq : 5 ≤ q) : ∀ v, v+1 < 36*q+9 → ¬ Br (9*q-2) (24*q+14) (pos q v) (pos q (v+1)) ∨ Pr (L q) nh v (v+1) := by
  intro v hv
  rcases (show (0 ≤ v ∧ v < 6*q+7) ∨ v = 6*q+7 ∨ (6*q+8 ≤ v ∧ v < 15*q) ∨ v = 15*q ∨ (15*q+1 ≤ v ∧ v < 15*q+2) ∨ v = 15*q+2 ∨ (15*q+3 ≤ v ∧ v < 27*q+2) ∨ v = 27*q+2 ∨ (27*q+3 ≤ v ∧ v < 36*q+8) by omega) with h | h | h | h | h | h | h | h | h
  · left; rw [pe7 q hq v (by omega), pe7 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(3, 4), by decide, Or.inl ⟨show 6*q+7 = 6*q+7 by omega, show 6*q+7+1 = 6*q+8 by omega⟩⟩
  · left; rw [pe0 q hq v (by omega), pe0 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(8, 9), by decide, Or.inl ⟨show 15*q = 15*q by omega, show 15*q+1 = 15*q+1 by omega⟩⟩
  · left; rw [pe9 q hq v (by omega), pe9 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(10, 11), by decide, Or.inl ⟨show 15*q+2 = 15*q+2 by omega, show 15*q+2+1 = 15*q+3 by omega⟩⟩
  · left; rw [pe10 q hq v (by omega), pe10 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(20, 21), by decide, Or.inl ⟨show 27*q+2 = 27*q+2 by omega, show 27*q+2+1 = 27*q+3 by omega⟩⟩
  · left; rw [pe8 q hq v (by omega), pe8 q hq (v+1) (by omega)]; unfold Br; omega

lemma hX (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ Xs (36*q+9), ¬ Br (9*q-2) (24*q+14) (pos q p.1) (pos q p.2) ∨ Pr (L q) nh p.1 p.2 :=
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (9*q-2) (24*q+14) (pos q (0)) (pos q (36*q+8)) by rw [pe7 q hq (0) (by omega), pe8 q hq (36*q+8) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(26, 27), by decide, Or.inl ⟨show 36*q+9 = 36*q+9 by omega, show 36*q+10 = 36*q+10 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(26, 28), by decide, Or.inl ⟨show 36*q+9 = 36*q+9 by omega, show 36*q+11 = 36*q+11 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (9*q-2) (24*q+14) (pos q (36*q+9)) (pos q (36*q+12)) by rw [pe3 q hq (36*q+9) (by omega), pe4 q hq (36*q+12) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(26, 30), by decide, Or.inl ⟨show 36*q+9 = 36*q+9 by omega, show 36*q+13 = 36*q+13 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (9*q-2) (24*q+14) (pos q (36*q+9)) (pos q (36*q+14)) by rw [pe3 q hq (36*q+9) (by omega), pe2 q hq (36*q+14) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(27, 28), by decide, Or.inl ⟨show 36*q+10 = 36*q+10 by omega, show 36*q+11 = 36*q+11 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(27, 29), by decide, Or.inl ⟨show 36*q+10 = 36*q+10 by omega, show 36*q+12 = 36*q+12 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (9*q-2) (24*q+14) (pos q (36*q+10)) (pos q (36*q+13)) by rw [pe6 q hq (36*q+10) (by omega), pe5 q hq (36*q+13) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(27, 31), by decide, Or.inl ⟨show 36*q+10 = 36*q+10 by omega, show 36*q+14 = 36*q+14 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(28, 29), by decide, Or.inl ⟨show 36*q+11 = 36*q+11 by omega, show 36*q+12 = 36*q+12 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(28, 30), by decide, Or.inl ⟨show 36*q+11 = 36*q+11 by omega, show 36*q+13 = 36*q+13 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (9*q-2) (24*q+14) (pos q (36*q+11)) (pos q (36*q+14)) by rw [pe1 q hq (36*q+11) (by omega), pe2 q hq (36*q+14) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (9*q-2) (24*q+14) (pos q (36*q+12)) (pos q (36*q+13)) by rw [pe4 q hq (36*q+12) (by omega), pe5 q hq (36*q+13) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(29, 31), by decide, Or.inl ⟨show 36*q+12 = 36*q+12 by omega, show 36*q+14 = 36*q+14 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(30, 31), by decide, Or.inl ⟨show 36*q+13 = 36*q+13 by omega, show 36*q+14 = 36*q+14 by omega⟩⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

lemma pos_inj (q : ℕ) (hq : 5 ≤ q) : ∀ v < 36*q+15, ∀ u < 36*q+15, pos q v = pos q u → v = u := by
  intro v hv u hu e
  rw [← (posP q hq v hv).2, e, (posP q hq u hu).2]

lemma x0_13 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+9) (L q 0) (L q 13) = 18*q+4 := by
  show xc (36*q+9) (0) (18*q+4) = _
  unfold xc df; split_ifs <;> omega

lemma x0_14 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+9) (L q 0) (L q 14) = 18*q+5 := by
  show xc (36*q+9) (0) (18*q+5) = _
  unfold xc df; split_ifs <;> omega

lemma x0_23 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+9) (L q 0) (L q 23) = 30*q+10 := by
  show xc (36*q+9) (0) (30*q+10) = _
  unfold xc df; split_ifs <;> omega

lemma x0_26 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+9) (L q 0) (L q 26) = 36*q+9 := by
  show xc (36*q+9) (0) (36*q+9) = _
  unfold xc df; split_ifs <;> omega

lemma x0_28 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+9) (L q 0) (L q 28) = 36*q+11 := by
  show xc (36*q+9) (0) (36*q+11) = _
  unfold xc df; split_ifs <;> omega

lemma x0_30 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+9) (L q 0) (L q 30) = 36*q+13 := by
  show xc (36*q+9) (0) (36*q+13) = _
  unfold xc df; split_ifs <;> omega

lemma x1_2 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+9) (L q 1) (L q 2) = 6*q-2 := by
  show xc (36*q+9) (1) (6*q-1) = _
  unfold xc df; split_ifs <;> omega

lemma x1_12 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+9) (L q 1) (L q 12) = 15*q+5 := by
  show xc (36*q+9) (1) (15*q+6) = _
  unfold xc df; split_ifs <;> omega

lemma x1_19 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+9) (L q 1) (L q 19) = 24*q+4 := by
  show xc (36*q+9) (1) (24*q+5) = _
  unfold xc df; split_ifs <;> omega

lemma x1_27 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+9) (L q 1) (L q 27) = 36*q+10 := by
  show xc (36*q+9) (1) (36*q+10) = _
  unfold xc df; split_ifs <;> omega

lemma x1_29 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+9) (L q 1) (L q 29) = 36*q+12 := by
  show xc (36*q+9) (1) (36*q+12) = _
  unfold xc df; split_ifs <;> omega

lemma x1_31 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+9) (L q 1) (L q 31) = 36*q+14 := by
  show xc (36*q+9) (1) (36*q+14) = _
  unfold xc df; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem result (q : ℕ) (hq : 5 ≤ q) : ∃ τ : Fin (36*q+9+6) → Perm (Fin (36*q+9+6)),
    TriRot (fun i j => Br (9*q-2) (24*q+14) i.val j.val) τ := by
  have B := bas q hq
  refine asm B 32 (L q) (by omega) (hL q hq) (show 36*q+14 < 36*q+9 + 6 by omega) T0 T1 new del ck (hold q hq B) (hnew q hq)
    W ?_ os fc (pos q) (fun v hv => (posP q hq v hv).1) (pos_inj q hq) _ _
    (adj_of (L q) (pos q) (P q) nh dh (J q) (Xs (36*q+9)) (by omega) (fun v hv => (posP q hq v hv).1) (fun v hv => (posP q hq v hv).2) (hN q hq) (hJ q hq) (h1 q hq) (h0 q hq)
      (hR q hq) (hX q hq) (.head _) (Xs2 _))
  intro a ha
  by_cases c0 : a = 0
  · subst c0; right
    refine ⟨show 0 < 36*q+9 by omega, by decide +kernel, 2, by unfold dom; omega, (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (36*q+9) (L q 0) (L q 14) by rw [x0_14 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (36*q+9) (L q 0) (L q 26) by rw [x0_26 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (36*q+9) (L q 0) (L q 30) by rw [x0_30 q hq]; omega), List.forall_mem_nil _⟩)⟩)⟩), ?_⟩
    intro R hR st al
    refine connH0 q hq R hR ?_ ?_ ?_ ?_
    · intro x hx n0 n1 n2
      have h := st x hx (List.forall_mem_cons.2 ⟨(show x ≠ xc (36*q+9) (L q 0) (L q 14) by rw [x0_14 q hq]; exact n0), (List.forall_mem_cons.2 ⟨(show x ≠ xc (36*q+9) (L q 0) (L q 26) by rw [x0_26 q hq]; exact n1), (List.forall_mem_cons.2 ⟨(show x ≠ xc (36*q+9) (L q 0) (L q 30) by rw [x0_30 q hq]; exact n2), List.forall_mem_nil _⟩)⟩)⟩)
      rw [show L q 0 % 3 = 0 from (show (0) % 3 = 0 by omega)] at h
      exact h
    · have h : R (xc (36*q+9) (L q 0) (L q 14)) (xc (36*q+9) (L q 0) (L q 23)) := al (14, 23) (by decide)
      rw [x0_14 q hq, x0_23 q hq] at h; exact h
    · have h : R (xc (36*q+9) (L q 0) (L q 26)) (xc (36*q+9) (L q 0) (L q 13)) := al (26, 13) (by decide)
      rw [x0_26 q hq, x0_13 q hq] at h; exact h
    · have h : R (xc (36*q+9) (L q 0) (L q 30)) (xc (36*q+9) (L q 0) (L q 28)) := al (30, 28) (by decide)
      rw [x0_30 q hq, x0_28 q hq] at h; exact h
  · skip
    by_cases c1 : a = 1
    · subst c1; right
      refine ⟨show 1 < 36*q+9 by omega, by decide +kernel, 2, by unfold dom; omega, (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (36*q+9) (L q 1) (L q 2) by rw [x1_2 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (36*q+9) (L q 1) (L q 19) by rw [x1_19 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (36*q+9) (L q 1) (L q 31) by rw [x1_31 q hq]; omega), List.forall_mem_nil _⟩)⟩)⟩), ?_⟩
      intro R hR st al
      refine connH1 q hq R hR ?_ ?_ ?_ ?_
      · intro x hx n0 n1 n2
        have h := st x hx (List.forall_mem_cons.2 ⟨(show x ≠ xc (36*q+9) (L q 1) (L q 2) by rw [x1_2 q hq]; exact n0), (List.forall_mem_cons.2 ⟨(show x ≠ xc (36*q+9) (L q 1) (L q 19) by rw [x1_19 q hq]; exact n1), (List.forall_mem_cons.2 ⟨(show x ≠ xc (36*q+9) (L q 1) (L q 31) by rw [x1_31 q hq]; exact n2), List.forall_mem_nil _⟩)⟩)⟩)
        rw [show L q 1 % 3 = 1 from (show (1) % 3 = 1 by omega)] at h
        exact h
      · have h : R (xc (36*q+9) (L q 1) (L q 2)) (xc (36*q+9) (L q 1) (L q 27)) := al (2, 27) (by decide)
        rw [x1_2 q hq, x1_27 q hq] at h; exact h
      · have h : R (xc (36*q+9) (L q 1) (L q 19)) (xc (36*q+9) (L q 1) (L q 12)) := al (19, 12) (by decide)
        rw [x1_19 q hq, x1_12 q hq] at h; exact h
      · have h : R (xc (36*q+9) (L q 1) (L q 31)) (xc (36*q+9) (L q 1) (L q 29)) := al (31, 29) (by decide)
        rw [x1_31 q hq, x1_29 q hq] at h; exact h
    · skip
      left; exact (show ∀ a < 32, a ≠ 0 → a ≠ 1 → W a = [] by decide) a ha c0 c1

end C3.C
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
theorem tri_51 : ∃ τ : Fin 51 → Perm (Fin 51), TriRot (fun i j => Br 6 39 i.val j.val) τ := by
  refine rowsN 51 6 39 [82722862519296699874598115114513362894165187610403719533910778591413769697731698602325490948960025057875688713702788235264,41589450310654344316563543327427716189833090681154331386043883296177332461871713460674619085565418745962475832017831329792,51757143217433433114799246605306473195544072670642118903085314654447128777493995500115884895938970117229104155334904119344,108768218128568372790001986928355326230635053359421106349458595125080525835521021717264652671635915899886566566789220669211,23644674330232565013662383077474045658428445485043589459432913238450004181121142001273154075003975064961511776677902291218,80312914081509352460216087864501859145316627113101754362306997883707909233331634370029708966283006414561359142298270115595,20900559949576714480989209475808449928016701661331766879497015359916033418533607531213087683366832464860418476834097536029,111230051006156235825845722306117787319119285053608444873001510110499863498159814044047113471434030501221242802163292184325,59755591804271932645267848043213486948771843951845242005475188916941480630554922029202798238314762479568035091123127851821,49235211034418671491020777853213893858234036374848556729398848153783431232314784177290185304159347598010726994907507403313,113842683681909093915859923624933928779043698014558156008520878031499014065674829416658856976644263085242264068079472157210,64708382740785575653734008007341130219499459574955950671911978846486707867607831369737996090774453896029836211265308001062,100778715205822551212613405215208305017495562882671887256471085298379912704095876547447263017981213271135916625984349673774,57253441432252877180243884577793608517233849818238826623379545184714977919268207634736452689338201779254542809861880093201,212497500197108279951257162093733855663870275061068462007249019815576108093262291376786931514838686479201589958005238053,103371087082079785858408449035389006177039942218504103770583191235370709274624778613363532519951677818920197803889410453250,124342884759734524407284049471487089502159084416164888707373820257903772868578091352552549135900368597024450473910360224297,98590719184516397075557803641213046498914832937900763234727116102743264702238697844182024380381091597484787917470842424099,5195276263702210488464126317698609765519871824311227760352964781015087949475825997213240373128130760781745293917520342046,121658265858399851409547699556638848602632821290741712073147166256685542530977913298327946657880398525272509049714481243158,10330306093841889499027319596051084685781305186288581774844785390397450359225173378678544560484897554489077669479524215565,2624218579675367548759824318022740062241153417756248454482675407309872706849152777748053042807437050616646638023553129772,8201094343356796308401607511025620176967791283667764893727094198655403294252237503919171458868503144078834937078280096004,90501328462293184304816662429211119454867496416678029841850548536999135304466742800961385890239682305120876596371046795016,18358499493130589201270117694543795905832923657554533648768455746208670978799592413110605527804152595137251259895083311403,46643234711276772962716521029382369888194976023314819550511241914014384470647144631501711009606678984418500775664198887430,62307067023061381716889104521774124600679096474673755085664422428367223484804934142220929099567180158441492776770415175202,88211643094614383235242550938149008754861601780077850887872245708582953420303939609208414375708089427463667227922157351184,31169357816826317562868446524084654138447071236873276249743888479902420399170954405850525454805762427155695227675641262111,15918573968579414719488281085976902543150197495865509450171433213101125350757824350109645068387414424150762333683873025303,72434172037940214799403002660015236441447885211034062075773049923167297613037027381940778200960058694020360528436728433185,93213760430882971684338846140494682110943215734910897386620099649636080884506810261191445284347476768048320895402469950762,95684738712242320931010164507982527571341636858080050864453359399768650062441278182071349029835137985618933832458221654834,67241337312829641765002541675462965516982337370913424687751569673919725957771503547936029927569491490993716258194539351591,39208701347108539650863950166055672397906073683346863223017324388796893064762924364970641596308948748850141820629640553753,33944200702469237468754918612352375126223164599698531180109194807632247766723231293265960463574292979759267289004233924655,26025304306777557529479487205945069641136216722060283914424884655058614374845785958682672701524450933702992455078133499907,119127005112685813544777508198828051379316210082244381536106360535167494461993220525494886185399243540872254137894790300684,75188095234051823047171341072174995561607793100899441771217712879357435275654045692777042698769512165405908000124347886876,116525842412379719421009746264210074517202559460747592514738601630726788476495864955076362878596706404173032117310290463768,13265986116368024937947355366312469955693470325126752666245602966160621411514355662686248387808044215523318550755784331029,54611934335556144671784354410816141787175440198983783219097571518880610237331077841663820994489343449049973863167729274912,77529162488643434152069012250547674832010162590031839185584283836620045370199150383091973442694582497046164548217751741199,28637496630127113595815730258830901831579664721035706247204390959344848525681261124997618861254593180011507977747999622666,43948845799457278415248324307181800940038687918953212547625234881548679807108965322394010052577890621366888464984373205028,36586502444274297361879043215300901584222412433138498908771438414381435690618357780918175187414331670114860306528326784040,105883789789379081407947970848587597982019980514978498461005461211622978670180071468177018529780869175429997528405685047817,69740920535547526173933551351219415475539590980995486110146884047868084587267975751065458521598938638003041362245619226119,85214246000339640555121324814523488677281836169628586617822767470118995422456369090480978523619976381074098842529674829331,5243351594094313072737713881358795207737053206436322607542289687074295868136990421486293089621298379441038292889108,633378803870196323266721189433070164826714385150100463055126218024785121066809191864165981737481400144893549802034446] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_87 : ∃ τ : Fin 87 → Perm (Fin 87), TriRot (fun i j => Br 2 83 i.val j.val) τ := by
  refine rowsN 87 2 83 [6822818006229304028391448497728834448257956125400305699870060447481697183332610277516924947455583847737311177492203805959284891750474586284854732083546812747615338930374835097348398639080491457966994587975680,71991857825288562662132674991758796239229704466901024079029833881385039658189439977979332511810499212441515487544501057719975537357266382983530788482790923735474516067126035118680529519752300097880519174258688,81072229525777330221186098015026003724562714670681057486052663866741383730627771333300779876106743904605500721953738050602847867409736081358625458439221081807972272737068234524018200774878112617180575861571653,101668726566523586325051701737998408104407943036800589630179254195093977368607356576762872556531340955119342796864434346307216436339384811702230524703239486118658493725946934564129113445961474639316730381737004,38908030839154443497816077719013392859308145829964636317021397232750887421332157107323529945806028799560810564649513505849978412721054925881226699260868754069888126220854072204166547661581058358678456518387234,24570780890596731583629798018460309523530488410457594143867875776855532563636184942993629997227182100641460612924694729553599128806025340977813723354164314591821556797716111787671081070835878485624082690949206,96367662990508673631806417147819143168187199933389627204812775767317711802349237697403371062286895616980226221895393939435523734855386488111901066504134515748779127560979607575844558810219799032442740823048778,84784505551159346750053332347326505610418126416367650198991413439799314876201616481105993613223936260794050161981163242315879625105397320664564524655631680232329357799171134881209757522856301210565510673608985,91455256998714745671705991307617642920538306340389481125280213102518817087112409382789476283389758137790504820680375022544260080622233052643691320041832033230827266676983645306925275060150385534302030555264262,40173002808678195009581788528112724668275933726906074724436778927276799620863534380112127535231939219392486005172329366714911459530211849428132675808090734194437073006944244318530896642812338665962750389325844,37377662869056356595529434811192968259337346207749351038027320379636966332728885021931144260563604524889042726956678033252419334043564981050952002564851281775333329530481853319137293150084277905391007526822736,50165468190449687984316025988553297637661849365179033749208782368508392850054417590600547486179073372881887288480812573230108030889612120051521787401117932505028072189259423167604430258249373233213983494311743,82330185913220045352999234759530760722479538225796779751516852757855903083542106836575213817026722919553273141911173050712768518882358442109946034402960470895010293837047567701657005588138298581267729871341650,3943056380061857836267030689049340315999974610898319109158288054302937505721296592333878237072458606901989454364722631135051730042988282399627229237060932601135486259521349349865906673752385299801752196287292,95188012650618155265986159779296188585333170490054560401403612584824398254163147473222501407216302569737708019951144696231124797478236193673492162679452254637938082154862892780267181702182592783678778930042944,111249365477283058542017640522412533672552951881289253170153936380420383157624965625031713169581849620916663105112124995951666124966991228056777331549338712880659718773863670728963903066424389820310362215701,41291594984723384294834643869320021702746215420405610803283567284842244802399962346714732410289658948913873261587209829526510879924419988824144113387081210661527022980570131716717639902748960586242889246577228,86269002307916869315448249790340911586875152140066237749212414232610283746344389801070187716710274204267014164983013685659080353181457488831364599892750519570728270007140988381675865312329226212689032743237890,69529028298954237638365291408920648334230514951648097639353061633890234952238381930752792194969865353448887763622040405646487525849638580699326608088955025037954816862637125227715636217711915965549638728896327,65580412834861216808229506195517475973357502130553266904081394611552132181258755398716007602539581919712749662840609668566466076269048011317910352608145021263730798730115873526393064867520984645005874772985899,87367766337247545779637379787149095866305777737785896786480152725571666568095584093321073755021869688258839895877996740250199869786097873276780929689450449451446094870276814221753189780101214408366930853962016,32367021332201845041710076385915390603355410409282223150031736273241533967858545585523375698219960984746074324706518605581764994885257890091058569592778080583811000271422978425034898447455574222870313693883723,36330591691717153790065705227169600055885800141074163288149073615638884973072713609023183423584636980809733727189102329067297624697307776807592070673357678321255524315248789304941189972384411209932360735926100,51696172801487820243904081894849436623724764689444401239100826701973427042745918885740365399290777896878978541745850675187365119769042386274790206723475633889579619056098346596307265281583988954049105991444747,23176640391223957521244485214203503348720044383856370549440909850179203574046086009650138478000642786041906921152932761981423460342188365102017146616106123190487083266478845852712992213086264724819182968047949,2854721156936903834272452250811509926226150785594974139769260271322352899022879327345883155547172897785102098027165500447628312470730666804794968909978914554092673731679833947076554361499734871729360643838281,73412397360902827733026432380138633519211628231582006188697035291160103461384875645453783495612421025082235648427942353439242505286946669744779375708356544681319300565620841821876710703459665640862368166726168,44030403032697777546363887197088250894239886807984652812707991279167995982529760142839950725942878128664129215533749075796557740149818343820570761382347956508406621707107940916644338830002525483013129618333240,58106384283920380690329795966827430970220328138464522599911934468519629061876445855075415327415808735432200827647489612918127720367661153725999920749699699878683036442776862587574557676991599628484909961782312,5549007248186783094944478969977767225929893492026987591335748216118744430666881717244945677965456925366689119391544911963482824662776844180581753104405749087080776531296002686231632255878172515621069044718369,106997101322450304373681232994313078178603495226061436695924814576474011009425932658836314814428683081392235758976550948191074692140559811899162965319245269197716583596462500655572731155117957873433649448817731,83724680222553174561966086449386066171153287852523532137953588021324524337668294181289450329902406497658973760965304619056603652372273825319785253888645269852194579748224847331048701837712581270939050336861263,102929147698937018302543051664526255829489884278152092884890723949202091876682299302418454150303063290126254640864910262428215399912654013162316951377890223961985751179896615698770864231719930868958813672184105,60388263223063013736393284807115008077922638027666534707132532788556468294236950189622953710541963232054230623215387257791701968041241961892295883130240576727389156393938217976139541247069185585720005135510342,17041046372429267323587391163032129781865224263291272273083055014737724455734716911492565772695507075965087068469714705964399898445173062405305291416520189534331581947133392667777879225094515753280816410339374,78408900871161134964113256327516121921417163293905847404387902905159726161827655690262408885687812222760622700692271332668590770358857424186163264135693129451031361724378120527303536398416242680410374469407816,11779621055548685508492636636402776125135612332285815251306651085371101819928814174283442991527647489312399831571657685454363856799951324532789656554658417320944918797875997851525261084440859013582942550169383,61643826509295023151277826275357252556353375401502385279340636632381508741038986114044232217223975592020590340707310850963924512762188129578520124214389387735331105137545843067355481136242787056068874113797645,63319226465771743858587848613147686179620328799959834737792346732142553610699910257627489550772821420114204842180152756625082404166745310091787675922875749700714791441367749119156805919008445234590978775140637,25694878960936874360077111372287322465569886998207601321514756061401273906756147939424303114627980354191584003610235716458823414920117044806264727062286423912290407777679889681574825428011587826182226578312714,93979022217708080350525426189628555929628876196107406006036885615767717735895735580594399572619625861481182525155211436178611433814963722571596031916526661399249688655780513564403382135823458549304495720121901,76124944094117513701117134535613428177624906378549077379344560650100514069782074260274369278545660463053167831192270004465605843137218039398469141687048863655498816249598364605591088277323401946768444143981108,46328059078253221648555673849342534406234940070465378263859109895189056915677222044986171358890400085289490225801875499731789044945514390031280457057947748494452473123886473983005940349442287228064964381981505,74821156905921403222221052725078458752059235816494567030425822292107483270736739039508619112269460534965987596355720094017050693949485409250676204752949926758746708359780958583604985612093191602531783704448282,108060509809560313866025717444515393794470240427446783304894036753023885225487034624567582026792201135738703297352325627580977322239922895614748334122150456020441946338303344672572446156544539302333700950000904,15741722205308316067484956961484396701693020926989105406253500018007384337683406260674694071483154140395119867489146562696846560055688733082998675509373237188207370242381499501822541399759581293631484758328881,7997623572682250193745210286942081276618887926830907814626737291822807901623230875992171762890931557216938907646915953201801634195589211383846845536747305433099056838721300905828343697582727191623197611409683,70932697892064822474633181409678327400556089535855448479002170742174821598827365917052163670904452215113185756446190635602303414254054220938730767054378589463822107751557861243412711620105330158658521686487630,20814455339816823984502149016226274624576347419041116996803724604470553372917563418198459041683368542141057928005719158503248980109017282056253556400705976825975097544298573517761186250367760850744283824529947,97752142846230161153076704638516017609243820890013295441716026337508861535785740735717587776856149610734343137553498858739413145962452119739376057210048805381890878452061067288270582942576823237391843519178039,59235577812751784881571968324163718192818785427358283439168681121563431424722404777157432334081679933421579547782199159675132972752368822313715476242741548555291773781896079798770525844930173628254300187406366,9311901276383972693088033213483438290395346949658965394944060186065573258171108438571294634983555489206788140217518107632453633417272498513620911921214145647932471272140232251967926242460697618614242254082083,47763021533218145655852551296387491712144583266987358012180972882588818720968462948085021044500285767002626253990464368551926235721927470821364455238672306616817636274482389750012352872037957912205793126466820,19440224880622586933066492457049700341259276684400822173722580867805492603226235332748634548804115453969773387292746470461851211132718118509223060137989998647314102573137573697230482467848053993723783300986942,104122397017825634790238681692042228644954762639038661734605438562145580916420673547341700236692310819477855088653428553230299862857377347929327485108125842900097444708511019442787471561390828413328326222545714,21897405381238734746464312798023928085992886592269912412931480975388605954152351532468726255605399235545885117864159793958155227331573646626776474557947592707984322592480463890189456515001802471472027541058326,105577541512207529047689303998969743771055133134118327879628081623597342923219134770698593344864308719595347360570633070821663469979005812873461275801019030925498288586048984606565983093053290617615793813214788,90281953629757215557576122548064978379433255315244537705017911883165426740781145356514969968735957413598196352932316006920462920040215923921915889074091043682409562671817511873296867974011995820406792872461335,18330587546591174890110229495415910594227491497232045519688835878701848860815916106997081457442841298694800586596071149429591493548258296129697783678515971712498917578071433004860424923759673594137675030334512,53993674758784333099019359319866333081648450194531234212358241257985383842542924378137545203657272258414301116105497192964275493646094297357454068010157828334331174264344836797272379588292045042083454041135654,27366200893038348846752225560610173451855066132439126027438950733733899878559213070125921305084823981460065059326620073831346926957497384516780188198126398201506555223542519698696999965739034353004865899746106,1525416146025337759660149476322959708655200503347022844981675348827713470303240751339581359350934313474673588937485595871401902633461279027904629540360486062025496086442549640905542929564148058483762633443868,42636157878678492247843180686344988674290365302520855115360332457289066037590595200749337923981806291024894775032248759993314917943591294378119769191112516102867717818911921058345507543488860893817978416215865,68480296392087014220187294989323452195316928446472352630505229565558962919162463197005385128382269803978547453805390766479251740603815458142114854867640503320013727867528627157857589660427029146505044783673097,14502889534938028521806106826762047419367840815252213187544341073758762257954482309793125671654720648892047363924536090392773145437781724270979297746109799070806277424676175153892723511931820859991445970040379,88737142308365032799409444102962381415909864733853101627578778666772790671203851294711617509466390373235212052107189407244753078206941983316681359388698161084486389412126968909235385709035688558554776866138641,34970780408734492716836891914710393603951833264564776696995908811332628769329645255212486264050830667714352140041931569053596434951964808713784781506095573578290517346172780130311397028054513169429796640664583,55227409599292001717146025701405557889653396345180842771041677016349012694365998243556447614301346897994572781820442251300726443847366193701083174584936379393560361322849366464022278898492732322408456256703760,29668446742222243099435957381096957764509018673995489042996367969001502587994678774793775880804043532115718168599418090979426857666930607367031375456917783471400377686196762372131794384036555085874637591745797,92744508366453279069502477710451239413991388707088414790704935041968482157508846067327286789139247495108909482456286100661302722263985715107991101074072507010302585290300459426444247412913163963737600033824834,100289923003357443295212705621759563485601125963890394506073664491715924879329134619216532675425071482198402224207563257313232873131618605812289576969166538782106547731756943597204361373487134390756271734209066,98920035768436747364599522134310858342676976605255844624549789019977039099710207654337650073453859421158998978502741914765070873451346974657976494232055124700932158644614084847702520618927747624859536374043428,79857520938564943245801892820041022347651201819860383146598926292963214886815832542529058648405542498774596385072531059507494165205983275212728468707719559791173613933867751985427207645051502357636745565785100,10380676710177305616371817900599476013098144191621230102899461262839620031788299298482428146812242218616466887427018406185266418988894726574658289570874780957762981251386006882304730422097031255749654189065247,48946059445603563441072179671808489159951620055861220239812027581021157251827825352354414672736315515276835663919409830450579683776915346867359568875924600985764679887984553648613269935019045822011699999934269,77098547259407984765584007825904901473519892243666569241682279230323137048202348789712933290624634405465328302937116880053927043321859968924536464998687323162232218928008712932929616081656016201335069593452086,13048181831475223736291838291894400258134931807502739108782596837632595771240457222793541489388019625396577229567621517919281333457595739837392467784913613048949925020299272306724316936315966666993433726685493,33695835451947063948824585105067490418586493013233544592382461413778111897478164467599182428087250644230524002705170159679086049989852925158870424490450723586122071945173240801350889623536515043926032106132995,64522980764198780150232968859950498576691568413547465738735575475028818294014546788718007411048562200260136447488246552544861734038165777682474983459299169488012074756250796398043756188764898521135966852166707,52853449639674198853701628381637783002521629585474204370234432116783952073758687361570419084694179150834092440822866848406834805881565318438248299412382399659325088583328674449218235079468705290276795867021139,56621219308236854155512076873836178612079123525101294833005459565419603821063424576310427195333364101061494646474838963362512569247214788170628717973848452734032519127793022263612282389226949790765729680607061,28273258374861845856970968656028397169985296827531429876326721300101075685870219977556162406140397372422678618625598742272775231388361432429900000299098396693901873798808969426945891262527817575921206038437138,31162560964887901001824704705248391809387262651527433271101640660512349420019814091400973172261012419913425895005411948602123813096289212577662106223065369194267376826224521846056755658678550132403181671886350,66794784680298450893899063309922894670458489585708618970452436888362415518965724514696112237369641718610054260313706242441434542625088712869490557121171800918583487981283865538032856398890924277801255178095441,44947455929492454704675961053840226975614342677622098822899433039936506599206095918158585187051523096448936425921280490843951443434736277927949106222023562421904758643225820317060454696901080469879069998718767,4831044418685425940342642401868206905191577536793715110540248008693844797748757840751897609988548299624646971533745405257049634421719423138553604136361210388943825592666951776907040920642580453387617061,864516621674864177955007800004434395762339866506890551019552455964509907407191996434410888867637452460548950065739571125971279829319773514050722256648148514066095173346626919300888939544112096772405935375] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_123 : ∃ τ : Fin 123 → Perm (Fin 123), TriRot (fun i j => Br 25 86 i.val j.val) τ := by
  refine fixed 123 25 86 117 3
    [(26,20,true),(119,1,true),(122,1,true),(117,1,true),(120,1,true),(121,1,true),(118,1,true),(25,26,false),(116,33,false),(47,2,false),(48,36,true)]
    [[(2,30),(3,51),(4,31),(5,52),(6,32),(7,53),(8,33),(9,54),(10,34),(11,55),(12,35),(13,56),(14,36),(15,57),(16,96),(17,76),(18,97),(20,38),(21,37),(22,103),(23,105),(24,107),(25,109),(26,111),(27,113),(28,115),(29,78),(30,3),(31,5),(32,7),(33,9),(34,11),(35,13),(36,15),(37,77),(38,18),(39,68),(41,98),(42,102),(43,104),(44,106),(45,108),(46,110),(47,112),(48,114),(49,88),(50,48),(51,47),(52,46),(53,45),(54,44),(55,43),(56,42),(57,41),(58,29),(60,75),(61,74),(62,73),(63,72),(64,71),(65,70),(66,69),(68,40),(69,2),(70,4),(71,6),(72,8),(73,10),(74,12),(75,14),(76,16),(77,28),(78,49),(79,99),(81,95),(82,94),(83,93),(84,92),(85,91),(86,90),(87,89),(88,39),(90,87),(91,86),(92,85),(93,84),(94,83),(95,82),(96,81),(97,17),(98,79),(99,20),(100,50),(101,60),(102,21),(103,61),(104,22),(105,62),(106,23),(107,63),(108,24),(109,64),(110,25),(111,65),(112,26),(113,66),(114,27),(115,67)],[(2,30),(3,51),(4,31),(5,52),(6,32),(7,53),(8,33),(9,54),(10,34),(11,55),(12,35),(13,56),(14,36),(15,57),(18,39),(19,97),(20,38),(21,99),(22,103),(23,105),(24,107),(25,109),(26,111),(27,113),(28,115),(29,78),(30,3),(31,5),(32,7),(33,9),(34,11),(35,13),(36,15),(37,20),(38,19),(39,68),(40,80),(41,58),(42,102),(43,104),(44,106),(45,108),(46,110),(47,112),(48,114),(49,88),(50,48),(51,47),(52,46),(53,45),(54,44),(55,43),(56,42),(57,41),(58,18),(60,75),(61,74),(62,73),(63,72),(64,71),(65,70),(66,69),(67,17),(68,29),(69,2),(70,4),(71,6),(72,8),(73,10),(74,12),(75,14),(77,28),(78,96),(79,100),(80,101),(81,95),(82,94),(83,93),(84,92),(85,91),(86,90),(87,89),(88,59),(89,49),(90,87),(91,86),(92,85),(93,84),(94,83),(95,82),(96,81),(97,79),(99,40),(101,60),(102,21),(103,61),(104,22),(105,62),(106,23),(107,63),(108,24),(109,64),(110,25),(111,65),(112,26),(113,66),(114,27),(115,67)],[(2,30),(3,51),(4,31),(5,52),(6,32),(7,53),(8,33),(9,54),(10,34),(11,55),(12,35),(13,56),(14,36),(15,57),(17,96),(18,97),(19,60),(20,39),(21,38),(22,103),(23,105),(24,107),(25,109),(26,111),(27,113),(28,115),(29,78),(30,3),(31,5),(32,7),(33,9),(34,11),(35,13),(36,15),(38,18),(39,68),(40,77),(42,102),(43,104),(44,106),(45,108),(46,110),(47,112),(48,114),(49,88),(50,48),(51,47),(52,46),(53,45),(54,44),(55,43),(56,42),(57,76),(59,100),(60,75),(61,74),(62,73),(63,72),(64,71),(65,70),(66,69),(67,50),(68,40),(69,2),(70,4),(71,6),(72,8),(73,10),(74,12),(75,14),(76,16),(77,59),(78,98),(79,99),(81,95),(82,94),(83,93),(84,92),(85,91),(86,90),(87,89),(88,29),(89,49),(90,87),(91,86),(92,85),(93,84),(94,83),(95,82),(96,81),(97,79),(98,19),(99,20),(100,80),(102,21),(103,61),(104,22),(105,62),(106,23),(107,63),(108,24),(109,64),(110,25),(111,65),(112,26),(113,66),(114,27),(115,67)]]
    [[(19,118),(40,120),(59,119),(67,122),(80,121),(89,117),(117,100),(118,101),(119,19),(120,59),(121,58),(122,80)],[(16,120),(17,117),(59,121),(76,118),(98,119),(100,122),(117,76),(118,98),(119,37),(120,77),(121,16),(122,50)],[(16,118),(37,122),(41,117),(58,120),(80,119),(101,121),(117,28),(118,41),(119,58),(120,101),(121,37),(122,17)]]
    [[89,17,41],[19,76,16],[59,98,80],[40,16,58],[80,59,101],[67,100,37]]
    [(0,59,100),(0,117,58),(0,121,119),(1,17,118),(1,77,51),(1,122,120),(17,33,58),(17,58,75),(17,75,117),(17,119,120),(17,120,118),(25,26,58),(25,33,26),(27,46,104),(27,64,46),(27,119,118),(33,118,58),(35,47,48),(35,51,70),(35,70,118),(45,46,77),(45,51,46),(45,104,64),(46,118,119),(47,70,48),(47,121,122),(51,77,118),(51,118,122),(58,117,121),(59,117,100),(59,118,87),(59,119,117),(64,104,119),(71,83,84),(71,87,106),(71,106,118),(75,120,119),(83,106,84),(84,122,121),(87,118,117),(100,117,118),(117,119,121),(118,120,122)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_159 : ∃ τ : Fin 159 → Perm (Fin 159), TriRot (fun i j => Br 34 110 i.val j.val) τ := by
  refine fixed 159 34 110 153 3
    [(32,29,true),(155,1,true),(158,1,true),(153,1,true),(156,1,true),(157,1,true),(154,1,true),(31,32,false),(152,42,false),(62,2,false),(63,48,true)]
    [[(2,39),(3,66),(4,40),(5,67),(6,41),(7,68),(8,42),(9,69),(10,43),(11,70),(12,44),(13,71),(14,45),(15,72),(16,46),(17,73),(18,47),(19,74),(20,48),(21,75),(22,126),(23,100),(24,127),(26,50),(27,49),(28,133),(29,135),(30,137),(31,139),(32,141),(33,143),(34,145),(35,147),(36,149),(37,151),(38,102),(39,3),(40,5),(41,7),(42,9),(43,11),(44,13),(45,15),(46,17),(47,19),(48,21),(49,101),(50,24),(51,89),(53,128),(54,132),(55,134),(56,136),(57,138),(58,140),(59,142),(60,144),(61,146),(62,148),(63,150),(64,115),(65,63),(66,62),(67,61),(68,60),(69,59),(70,58),(71,57),(72,56),(73,55),(74,54),(75,53),(76,38),(78,99),(79,98),(80,97),(81,96),(82,95),(83,94),(84,93),(85,92),(86,91),(87,90),(89,52),(90,2),(91,4),(92,6),(93,8),(94,10),(95,12),(96,14),(97,16),(98,18),(99,20),(100,22),(101,37),(102,64),(103,129),(105,125),(106,124),(107,123),(108,122),(109,121),(110,120),(111,119),(112,118),(113,117),(114,116),(115,51),(117,114),(118,113),(119,112),(120,111),(121,110),(122,109),(123,108),(124,107),(125,106),(126,105),(127,23),(128,103),(129,26),(130,65),(131,78),(132,27),(133,79),(134,28),(135,80),(136,29),(137,81),(138,30),(139,82),(140,31),(141,83),(142,32),(143,84),(144,33),(145,85),(146,34),(147,86),(148,35),(149,87),(150,36),(151,88)],[(2,39),(3,66),(4,40),(5,67),(6,41),(7,68),(8,42),(9,69),(10,43),(11,70),(12,44),(13,71),(14,45),(15,72),(16,46),(17,73),(18,47),(19,74),(20,48),(21,75),(24,51),(25,127),(26,50),(27,129),(28,133),(29,135),(30,137),(31,139),(32,141),(33,143),(34,145),(35,147),(36,149),(37,151),(38,102),(39,3),(40,5),(41,7),(42,9),(43,11),(44,13),(45,15),(46,17),(47,19),(48,21),(49,26),(50,25),(51,89),(52,104),(53,76),(54,132),(55,134),(56,136),(57,138),(58,140),(59,142),(60,144),(61,146),(62,148),(63,150),(64,115),(65,63),(66,62),(67,61),(68,60),(69,59),(70,58),(71,57),(72,56),(73,55),(74,54),(75,53),(76,24),(78,99),(79,98),(80,97),(81,96),(82,95),(83,94),(84,93),(85,92),(86,91),(87,90),(88,23),(89,38),(90,2),(91,4),(92,6),(93,8),(94,10),(95,12),(96,14),(97,16),(98,18),(99,20),(101,37),(102,126),(103,130),(104,131),(105,125),(106,124),(107,123),(108,122),(109,121),(110,120),(111,119),(112,118),(113,117),(114,116),(115,77),(116,64),(117,114),(118,113),(119,112),(120,111),(121,110),(122,109),(123,108),(124,107),(125,106),(126,105),(127,103),(129,52),(131,78),(132,27),(133,79),(134,28),(135,80),(136,29),(137,81),(138,30),(139,82),(140,31),(141,83),(142,32),(143,84),(144,33),(145,85),(146,34),(147,86),(148,35),(149,87),(150,36),(151,88)],[(2,39),(3,66),(4,40),(5,67),(6,41),(7,68),(8,42),(9,69),(10,43),(11,70),(12,44),(13,71),(14,45),(15,72),(16,46),(17,73),(18,47),(19,74),(20,48),(21,75),(23,126),(24,127),(25,78),(26,51),(27,50),(28,133),(29,135),(30,137),(31,139),(32,141),(33,143),(34,145),(35,147),(36,149),(37,151),(38,102),(39,3),(40,5),(41,7),(42,9),(43,11),(44,13),(45,15),(46,17),(47,19),(48,21),(50,24),(51,89),(52,101),(54,132),(55,134),(56,136),(57,138),(58,140),(59,142),(60,144),(61,146),(62,148),(63,150),(64,115),(65,63),(66,62),(67,61),(68,60),(69,59),(70,58),(71,57),(72,56),(73,55),(74,54),(75,100),(77,130),(78,99),(79,98),(80,97),(81,96),(82,95),(83,94),(84,93),(85,92),(86,91),(87,90),(88,65),(89,52),(90,2),(91,4),(92,6),(93,8),(94,10),(95,12),(96,14),(97,16),(98,18),(99,20),(100,22),(101,77),(102,128),(103,129),(105,125),(106,124),(107,123),(108,122),(109,121),(110,120),(111,119),(112,118),(113,117),(114,116),(115,38),(116,64),(117,114),(118,113),(119,112),(120,111),(121,110),(122,109),(123,108),(124,107),(125,106),(126,105),(127,103),(128,25),(129,26),(130,104),(132,27),(133,79),(134,28),(135,80),(136,29),(137,81),(138,30),(139,82),(140,31),(141,83),(142,32),(143,84),(144,33),(145,85),(146,34),(147,86),(148,35),(149,87),(150,36),(151,88)]]
    [[(25,154),(52,156),(77,155),(88,158),(104,157),(116,153),(153,130),(154,131),(155,25),(156,77),(157,76),(158,104)],[(22,156),(23,153),(77,157),(100,154),(128,155),(130,158),(153,100),(154,128),(155,49),(156,101),(157,22),(158,65)],[(22,154),(49,158),(53,153),(76,156),(104,155),(131,157),(153,37),(154,53),(155,76),(156,131),(157,49),(158,23)]]
    [[116,23,53],[25,100,22],[77,128,104],[52,22,76],[104,77,131],[88,130,49]]
    [(0,77,130),(0,153,76),(0,157,155),(1,23,154),(1,101,66),(1,158,156),(23,45,76),(23,76,99),(23,99,153),(23,155,156),(23,156,154),(31,32,76),(31,45,32),(36,61,137),(36,85,61),(36,155,154),(44,62,63),(44,66,91),(44,91,154),(45,154,76),(60,61,101),(60,66,61),(60,137,85),(61,154,155),(62,91,63),(62,157,158),(66,101,154),(66,154,158),(76,153,157),(77,153,130),(77,154,114),(77,155,153),(85,137,155),(92,110,111),(92,114,139),(92,139,154),(99,156,155),(110,139,111),(111,158,157),(114,154,153),(130,153,154),(153,155,157),(154,156,158)] ?_
  decide +kernel

end C7
end

section
open OMA.S_oeis_a394083
/-- The cycle complement of order `n`, n % 36 = 15, has a rotation with the step's number of faces. -/
theorem famC (n : ℕ) (hn : 43 ≤ n) (h : n % 36 = 15) :
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 3) / 3 := by
  have G : ∃ b1 b2, 1 ≤ b1 ∧ b1 + 2 ≤ b2 ∧ b2 + 3 ≤ n ∧ ∃ τ : Fin n → Equiv.Perm (Fin n), TriRot (fun i j => C7.Br b1 b2 i.val j.val) τ := by
    rcases (show n = 51 ∨ n = 87 ∨ n = 123 ∨ n = 159 ∨ 195 ≤ n by omega) with e | e | e | e | e
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_51⟩ <;> omega
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_87⟩ <;> omega
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_123⟩ <;> omega
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_159⟩ <;> omega
    · obtain ⟨q, rfl⟩ : ∃ q, n = 36*q+9+6 := ⟨(n-15)/36, by omega⟩
      refine ⟨_, _, ?_, ?_, ?_, C3.C.result q (by omega)⟩ <;> omega
  obtain ⟨b1, b2, h1, h2, h3, τ, hτ⟩ := G
  obtain ⟨r, hr, hf⟩ := Del.cycle_of_br (by omega) ⟨h1, h2, h3⟩ τ hτ.cyc hτ.supp hτ.tri
  exact ⟨r, hr, by omega⟩
end

end Cyc3C

theorem OMA.solution : OMA.R_oeis_a394083_R1_H3_R1_H2_R1.H3 := by
  intro n hn h
  exact Cyc3C.famC n hn h
