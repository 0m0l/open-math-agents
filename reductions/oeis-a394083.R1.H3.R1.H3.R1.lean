import OMAReductions.R_oeis_a394083_R1_H3_R1
import Mathlib

-- Reduction oeis-a394083.R1.H3.R1.H3.R1 of step oeis-a394083.R1.H3.R1.H3
-- Credit: @doncan-orozco
-- The orders n % 24 = 8 are proved here; the hypotheses are the other classes of orders.

/-! The complement of the n-cycle for n % 24 = 8. A triangular rotation system of K_n minus four
paths comes from a cyclic pattern on a ring with four further vertices, one added handle and a few edge
flips; deleting four disjoint edges leaves the cycle complement with the required number of faces.
The small orders are given as tables. -/

namespace Cyc4S1
section
namespace PathDefs

/-- Adjacency in the complement of the path on Fin n. -/
private def adj (n : ℕ) (i j : Fin n) : Prop :=
  i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val

open Classical in
/-- A rotation system: at each vertex a cyclic permutation whose support is exactly the neighbours. -/
private def IsRot (n : ℕ) (σ : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ v, (σ v).IsCycle ∧ (σ v).support = Finset.univ.filter (fun u => adj n v u)

/-- Darts (ordered adjacent pairs). -/
private abbrev Dart (n : ℕ) := {p : Fin n × Fin n // adj n p.1 p.2}

/-- Number of faces: orbits of the face-tracing map (u,v) ↦ (v, σ_v u) on darts. -/
private noncomputable def faces (n : ℕ) (σ : Fin n → Equiv.Perm (Fin n)) : ℕ :=
  Nat.card (Quot (fun p q : Dart n => q.1 = (p.1.2, σ p.1.2 p.1.1)))

/-- Genus: least g such that some rotation system has 2V - D + 2F = 4 - 4g (D = number of darts). -/
private noncomputable def genus (n : ℕ) : ℕ :=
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
private def Br (b1 b2 b3 i j : ℕ) : Prop := i ≠ j ∧ (i + 1 = j → i = b1 ∨ i = b2 ∨ i = b3) ∧ (j + 1 = i → j = b1 ∨ j = b2 ∨ j = b3)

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
private structure TriRot {V : Type} (G : V → V → Prop) (σ : V → Perm V) : Prop where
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
private abbrev Op := Bool × ℕ × ℕ × ℕ

private def step (K : List (ℕ × ℕ)) : Op → List (ℕ × ℕ)
  | (true, p, x, s) => K.map fun k => if k.1 = p then (p, s) else if k.1 = x then (x, x) else k
  | (false, p, w, x) => K.map fun k => if k.1 = p then (p, w) else if k.1 = w then (w, x) else k

private def okS (K : List (ℕ × ℕ)) : Op → Prop
  | (true, p, x, s) => (p, x) ∈ K ∧ (x, s) ∈ K ∧ p ≠ x ∧ p ≠ s ∧ x ≠ s
  | (false, p, w, x) => (p, x) ∈ K ∧ (w, w) ∈ K ∧ p ≠ x ∧ w ≠ x

private instance (K : List (ℕ × ℕ)) (o : Op) : Decidable (okS K o) := by
  rcases o with ⟨b, p, x, s⟩
  cases b <;> (unfold okS; infer_instance)

private def run : List (ℕ × ℕ) → List Op → Option (List (ℕ × ℕ))
  | K, [] => some K
  | K, o :: os => if okS K o then run (step K o) os else none

/-- `g` is one cycle, has the values `K` on labels and agrees with `h` elsewhere. -/
private structure Inv {V : Type} (N : ℕ) (e : ℕ → V) (h : V → V) (K : List (ℕ × ℕ)) (g : Perm V) : Prop where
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

private abbrev Cor := ℕ × ℕ × ℕ

private def key (C : List Cor) (a b : ℕ) : Prop := ∃ t ∈ C, t.1 = a ∧ t.2.1 = b
private instance (C : List Cor) (a b : ℕ) : Decidable (key C a b) := by unfold key; infer_instance

/-- Values of the rotation at `a` on its labelled neighbours before the patch. -/
private def K0 (C0 C1 : List Cor) (a : ℕ) : List (ℕ × ℕ) :=
  (C0.filter fun t => t.1 = a).map (fun t => t.2) ++
  ((C1.filter fun t => t.1 = a ∧ ¬ key C0 t.1 t.2.1).map fun t => (t.2.1, t.2.1))

/-- The combinatorial conditions on the corners removed (`C0`) and added (`C1`). -/
private structure Chk (N : ℕ) (C0 C1 : List Cor) (new del : List (ℕ × ℕ)) : Prop where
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
private def fin (C0 C1 : List Cor) (a : ℕ) (K : List (ℕ × ℕ)) (os : List Op) : Prop :=
  match run K os with
  | none => False
  | some K' => (∀ k ∈ K', (a, k.1, k.2) ∈ C1 ∨ (k.1 = k.2 ∧ ¬ key C1 a k.1 ∧ key C0 a k.1)) ∧
      (∀ t ∈ C0, t.1 = a → t.2.1 ∈ K'.map Prod.fst) ∧ (∀ t ∈ C1, t.1 = a → t.2.1 ∈ K'.map Prod.fst)

private instance (C0 C1 : List Cor) (a : ℕ) (K : List (ℕ × ℕ)) (os : List Op) : Decidable (fin C0 C1 a K os) := by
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
private def up (m i y : ℕ) : ℕ := if i + y < m then i + y else i + y - m
/-- `k - i` modulo `m`. -/
private def df (m i k : ℕ) : ℕ := if i ≤ k then k - i else k + m - i

private def rots (T : List Cor) : List Cor := T ++ T.map (fun t => (t.2.1, t.2.2, t.1)) ++ T.map (fun t => (t.2.2, t.1, t.2.1))

/-- The code of the vertex at the dart `x` of the ring vertex `v`. -/
private def dc (m v x : ℕ) : ℕ := if x < m then up m v x else x

/-- Values after some corners at one vertex are joined crosswise: `(b, d)` sends `b` to `d`. -/
private def RW (W K : List (ℕ × ℕ)) : List (ℕ × ℕ) := K.map fun k => (k.1, (W.lookup k.1).getD k.2)

/-- The combinatorial conditions on the rewiring `W` at the label `h`. -/
private def RWok (C0 : List Cor) (h : ℕ) (W : List (ℕ × ℕ)) : Prop :=
  (∀ w ∈ W, key C0 h w.1) ∧ (∀ w ∈ W, ∃ w' ∈ W, (h, w'.1, w.2) ∈ C0) ∧ (W.map Prod.fst).Nodup ∧ (W.map Prod.snd).Nodup

private instance (C0 : List Cor) (h : ℕ) (W : List (ℕ × ℕ)) : Decidable (RWok C0 h W) := by unfold RWok; infer_instance

/-- Neighbours along the numbering, but for the two steps after `b1` and `b2`, are the missing edges. -/
private def Br (b1 b2 b3 i j : ℕ) : Prop := i ≠ j ∧ (i + 1 = j → i = b1 ∨ i = b2 ∨ i = b3) ∧ (j + 1 = i → j = b1 ∨ j = b2 ∨ j = b3)

/-- The dart of the vertex `u` at the ring vertex `v`. -/
private def xc (m v u : ℕ) : ℕ := if u < m then df m v u else u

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
private def fB (m : ℕ) (ph D : ℕ → ℕ → ℕ) (v u : ℕ) : ℕ :=
  if v < m then
    let y := ph (v % 1) (if u < m then df m v u else u)
    if y < m then up m v y else y
  else if u < m then up m u (D (v - m) (u % 1)) else u

/-- Base graph: all pairs but ring neighbours and pairs of apexes. -/
private def GB (m v u : ℕ) : Prop :=
  (v < m ∧ u < m ∧ v ≠ u ∧ v + 1 ≠ u ∧ u + 1 ≠ v ∧ ¬ (v = 0 ∧ u + 1 = m) ∧ ¬ (u = 0 ∧ v + 1 = m)) ∨
  (v < m ∧ m ≤ u) ∨ (m ≤ v ∧ u < m)

private def dom (m x : ℕ) : Prop := (2 ≤ x ∧ x + 2 ≤ m) ∨ (m ≤ x ∧ x < m + 4)

/-- The face at the dart `x` of a ring vertex of parity `p` closes. -/
private def FF (m : ℕ) (ph D : ℕ → ℕ → ℕ) (p x : ℕ) : Prop :=
  dom m (ph p x) ∧ ph p x ≠ x ∧
  (ph p x < m → x < m → ph ((p + ph p x) % 1) (m - ph p x) < m ∧
    (ph p x + ph ((p + ph p x) % 1) (m - ph p x) = x ∨
    ph p x + ph ((p + ph p x) % 1) (m - ph p x) = x + m)) ∧
  (ph p x < m → m ≤ x → ph ((p + ph p x) % 1) (m - ph p x) = x) ∧
  (m ≤ ph p x → x < m ∧ D (ph p x - m) p = x)

private structure Bas (m : ℕ) (ph D : ℕ → ℕ → ℕ) : Prop where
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
namespace C1.S1
open C7

private def ph0 (q x : ℕ) : ℕ :=
  if x < 14*q then
    if x < 6*q+3 then
      if x < 4*q then
        if 5 ≤ x ∧ x ≤ 4*q-3 ∧ (x-(5))%2 = 0 then 6*q+5 + 1*((x-(5))/2) else
        if 6 ≤ x ∧ x ≤ 4*q-2 ∧ (x-(6))%2 = 0 then 10*q+5 + 1*((x-(6))/2) else
        if x = 4 then 14*q+4 else
        if x = 2 then 6*q+4 else
        if x = 3 then 4*q+2 else
        if x = 4*q-1 then 24*q+1 else
        x
      else
        if x < 4*q+3 then
          if x = 4*q then 8*q+2 else
          if x = 4*q+2 then 20*q+4 else
          if x = 4*q+1 then 24*q+6 else
          x
        else
          if 4*q+4 ≤ x ∧ x ≤ 6*q ∧ ((6*q)-x)%1 = 0 then 24*q-1 - 2*(((6*q)-x)) else
          if x = 4*q+3 then 4 else
          if x = 6*q+2 then 24*q+2 else
          if x = 6*q+1 then 16*q+2 else
          x
    else
      if x < 10*q+1 then
        if 6*q+5 ≤ x ∧ x ≤ 8*q+1 ∧ (x-(6*q+5))%1 = 0 then 6 + 2*((x-(6*q+5))) else
        if 8*q+3 ≤ x ∧ x ≤ 10*q-1 ∧ ((10*q-1)-x)%1 = 0 then 24*q-2 - 2*(((10*q-1)-x)) else
        if x = 10*q then 10*q+4 else
        if x = 6*q+4 then 6*q+1 else
        if x = 8*q+2 then 14*q+3 else
        if x = 6*q+3 then 24*q+4 else
        x
      else
        if x < 10*q+4 then
          if x = 10*q+3 then 6*q+3 else
          if x = 10*q+2 then 2 else
          if x = 10*q+1 then 18*q+3 else
          x
        else
          if 10*q+4 ≤ x ∧ x ≤ 12*q ∧ (x-(10*q+4))%1 = 0 then 5 + 2*((x-(10*q+4))) else
          if 12*q+3 ≤ x ∧ x ≤ 14*q-1 ∧ ((14*q-1)-x)%1 = 0 then 14*q+5 + 1*(((14*q-1)-x)) else
          if x = 12*q+2 then 6*q+2 else
          if x = 12*q+1 then 24*q+7 else
          x
  else
    if x < 18*q+5 then
      if x < 16*q+2 then
        if 14*q+5 ≤ x ∧ x ≤ 16*q+1 ∧ (x-(14*q+5))%1 = 0 then 14*q - 1*((x-(14*q+5))) else
        if x = 14*q then 24*q else
        if x = 14*q+4 then 14*q+2 else
        if x = 14*q+2 then 10*q+1 else
        if x = 14*q+3 then 4*q+1 else
        if x = 14*q+1 then 24*q+5 else
        x
      else
        if x < 18*q+1 then
          if 16*q+3 ≤ x ∧ x ≤ 18*q-1 ∧ ((18*q-1)-x)%1 = 0 then 18*q+4 + 1*(((18*q-1)-x)) else
          if x = 18*q then 18*q+2 else
          if x = 16*q+2 then 20*q+2 else
          x
        else
          if x = 18*q+1 then 4*q else
          if x = 18*q+2 then 6*q else
          if x = 18*q+4 then 12*q+2 else
          if x = 18*q+3 then 3 else
          x
    else
      if x < 24*q then
        if x < 20*q+4 then
          if 18*q+5 ≤ x ∧ x ≤ 20*q+1 ∧ (x-(18*q+5))%1 = 0 then 18*q-1 - 1*((x-(18*q+5))) else
          if x = 20*q+2 then 20*q+5 else
          if x = 20*q+3 then 10*q+2 else
          x
        else
          if 20*q+6 ≤ x ∧ x ≤ 24*q-2 ∧ ((24*q-2)-x)%2 = 0 then 6*q-1 - 1*(((24*q-2)-x)/2) else
          if 20*q+7 ≤ x ∧ x ≤ 24*q-1 ∧ ((24*q-1)-x)%2 = 0 then 10*q-1 - 1*(((24*q-1)-x)/2) else
          if x = 20*q+5 then 20*q+1 else
          if x = 20*q+4 then 14*q+1 else
          x
      else
        if x < 24*q+3 then
          if x = 24*q then 4*q-1 else
          if x = 24*q+1 then 18*q else
          if x = 24*q+2 then 10*q else
          x
        else
          if x = 24*q+4 then 18*q+1 else
          if x = 24*q+5 then 10*q+3 else
          if x = 24*q+6 then 20*q+3 else
          if x = 24*q+7 then 12*q+3 else
          x

private def ph (q p x : ℕ) : ℕ := ph0 q x

set_option maxHeartbeats 4000000 in
lemma phr0 (q x : ℕ) : ph q 0 x = ph0 q x := rfl
private def D (q j p : ℕ) : ℕ :=
  if j = 0 then (6*q+3)
  else if j = 1 then (14*q+1)
  else if j = 2 then (4*q+1)
  else if j = 3 then (12*q+1)
  else 0

set_option maxHeartbeats 4000000 in
lemma z0 (q : ℕ) (hq : 3 ≤ q) (x : ℕ) (hx : ¬ dom (24*q+4) x) : ph0 q x = x := by
  unfold dom at hx
  unfold ph0
  by_cases h : x < 14*q
  · refine (if_pos h).trans ?_
    by_cases h : x < 6*q+3
    · refine (if_pos h).trans ?_
      by_cases h : x < 4*q
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 4*q+3
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 10*q+1
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 10*q+4
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 18*q+5
    · refine (if_pos h).trans ?_
      by_cases h : x < 16*q+2
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 18*q+1
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 24*q
      · refine (if_pos h).trans ?_
        by_cases h : x < 20*q+4
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 24*q+3
        · refine (if_pos h).trans ?_
          iterate 3 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl

set_option maxHeartbeats 4000000 in
lemma l0 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 2*q-3) :
    ph q 0 (5 + 2*j) = 6*q+5 + 1*j ∧ ph q 0 (6*q - 1*j) = 24*q-1 - 2*j ∧ ph q 0 (18*q-1 - 1*j) = 18*q+4 + 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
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
lemma l1 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 2*q-3) :
    ph q 0 (24*q-2 - 2*j) = 6*q-1 - 1*j ∧ ph q 0 (6*q+5 + 1*j) = 6 + 2*j ∧ ph q 0 (18*q+5 + 1*j) = 18*q-1 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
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
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

set_option maxHeartbeats 4000000 in
lemma l2 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 2*q-3) :
    ph q 0 (24*q-1 - 2*j) = 10*q-1 - 1*j ∧ ph q 0 (10*q+4 + 1*j) = 5 + 2*j ∧ ph q 0 (14*q+5 + 1*j) = 14*q - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

set_option maxHeartbeats 4000000 in
lemma l3 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 2*q-3) :
    ph q 0 (6 + 2*j) = 10*q+5 + 1*j ∧ ph q 0 (10*q-1 - 1*j) = 24*q-2 - 2*j ∧ ph q 0 (14*q-1 - 1*j) = 14*q+5 + 1*j := by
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
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

set_option maxHeartbeats 4000000 in
lemma l4 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (10*q) = 10*q+4 ∧ ph q 0 (4) = 14*q+4 ∧ ph q 0 (14*q) = 24*q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l5 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (4*q+3) = 4 ∧ ph q 0 (20*q+5) = 20*q+1 ∧ ph q 0 (24*q) = 4*q-1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l6 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (18*q) = 18*q+2 ∧ ph q 0 (2) = 6*q+4 ∧ ph q 0 (6*q+2) = 24*q+2 := by
  refine ⟨?_, ?_, ?_⟩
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
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l7 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (20*q+2) = 20*q+5 ∧ ph q 0 (3) = 4*q+2 ∧ ph q 0 (4*q-1) = 24*q+1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l8 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (18*q+1) = 4*q ∧ ph q 0 (10*q+3) = 6*q+3 ∧ ph q 0 (20*q+4) = 14*q+1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l9 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (16*q+2) = 20*q+2 ∧ ph q 0 (4*q) = 8*q+2 ∧ ph q 0 (4*q+2) = 20*q+4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l10 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (18*q+2) = 6*q ∧ ph q 0 (12*q+2) = 6*q+2 ∧ ph q 0 (18*q+4) = 12*q+2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l11 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (6*q+4) = 6*q+1 ∧ ph q 0 (24*q+1) = 18*q ∧ ph q 0 (18*q+3) = 3 := by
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
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l12 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (24*q+2) = 10*q ∧ ph q 0 (10*q+2) = 2 ∧ ph q 0 (14*q+4) = 14*q+2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l13 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (8*q+2) = 14*q+3 ∧ ph q 0 (6*q+1) = 16*q+2 ∧ ph q 0 (10*q+1) = 18*q+3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l14 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (14*q+2) = 10*q+1 ∧ ph q 0 (20*q+3) = 10*q+2 ∧ ph q 0 (14*q+3) = 4*q+1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l15 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (6*q+3) = 24*q+4 ∧ ph q 0 (24*q+4) = 18*q+1 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l16 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (14*q+1) = 24*q+5 ∧ ph q 0 (24*q+5) = 10*q+3 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l17 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (4*q+1) = 24*q+6 ∧ ph q 0 (24*q+6) = 20*q+3 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma l18 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (12*q+1) = 24*q+7 ∧ ph q 0 (24*q+7) = 12*q+3 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

set_option maxHeartbeats 4000000 in
lemma f0 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 2*q-3) :
    FF (24*q+4) (ph q) (D q) 0 (5 + 2*j) ∧ FF (24*q+4) (ph q) (D q) 0 (6*q - 1*j) ∧ FF (24*q+4) (ph q) (D q) 0 (18*q-1 - 1*j) :=
  tri3 (by omega) (l0 q hq j hj) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f1 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 2*q-3) :
    FF (24*q+4) (ph q) (D q) 0 (24*q-2 - 2*j) ∧ FF (24*q+4) (ph q) (D q) 0 (6*q+5 + 1*j) ∧ FF (24*q+4) (ph q) (D q) 0 (18*q+5 + 1*j) :=
  tri3 (by omega) (l1 q hq j hj) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f2 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 2*q-3) :
    FF (24*q+4) (ph q) (D q) 0 (24*q-1 - 2*j) ∧ FF (24*q+4) (ph q) (D q) 0 (10*q+4 + 1*j) ∧ FF (24*q+4) (ph q) (D q) 0 (14*q+5 + 1*j) :=
  tri3 (by omega) (l2 q hq j hj) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f3 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 2*q-3) :
    FF (24*q+4) (ph q) (D q) 0 (6 + 2*j) ∧ FF (24*q+4) (ph q) (D q) 0 (10*q-1 - 1*j) ∧ FF (24*q+4) (ph q) (D q) 0 (14*q-1 - 1*j) :=
  tri3 (by omega) (l3 q hq j hj) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f4 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+4) (ph q) (D q) 0 (10*q) ∧ FF (24*q+4) (ph q) (D q) 0 (4) ∧ FF (24*q+4) (ph q) (D q) 0 (14*q) :=
  tri3 (by omega) (l4 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f5 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+4) (ph q) (D q) 0 (4*q+3) ∧ FF (24*q+4) (ph q) (D q) 0 (20*q+5) ∧ FF (24*q+4) (ph q) (D q) 0 (24*q) :=
  tri3 (by omega) (l5 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f6 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+4) (ph q) (D q) 0 (18*q) ∧ FF (24*q+4) (ph q) (D q) 0 (2) ∧ FF (24*q+4) (ph q) (D q) 0 (6*q+2) :=
  tri3 (by omega) (l6 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f7 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+4) (ph q) (D q) 0 (20*q+2) ∧ FF (24*q+4) (ph q) (D q) 0 (3) ∧ FF (24*q+4) (ph q) (D q) 0 (4*q-1) :=
  tri3 (by omega) (l7 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f8 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+4) (ph q) (D q) 0 (18*q+1) ∧ FF (24*q+4) (ph q) (D q) 0 (10*q+3) ∧ FF (24*q+4) (ph q) (D q) 0 (20*q+4) :=
  tri3 (by omega) (l8 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f9 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+4) (ph q) (D q) 0 (16*q+2) ∧ FF (24*q+4) (ph q) (D q) 0 (4*q) ∧ FF (24*q+4) (ph q) (D q) 0 (4*q+2) :=
  tri3 (by omega) (l9 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f10 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+4) (ph q) (D q) 0 (18*q+2) ∧ FF (24*q+4) (ph q) (D q) 0 (12*q+2) ∧ FF (24*q+4) (ph q) (D q) 0 (18*q+4) :=
  tri3 (by omega) (l10 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f11 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+4) (ph q) (D q) 0 (6*q+4) ∧ FF (24*q+4) (ph q) (D q) 0 (24*q+1) ∧ FF (24*q+4) (ph q) (D q) 0 (18*q+3) :=
  tri3 (by omega) (l11 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f12 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+4) (ph q) (D q) 0 (24*q+2) ∧ FF (24*q+4) (ph q) (D q) 0 (10*q+2) ∧ FF (24*q+4) (ph q) (D q) 0 (14*q+4) :=
  tri3 (by omega) (l12 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f13 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+4) (ph q) (D q) 0 (8*q+2) ∧ FF (24*q+4) (ph q) (D q) 0 (6*q+1) ∧ FF (24*q+4) (ph q) (D q) 0 (10*q+1) :=
  tri3 (by omega) (l13 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f14 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+4) (ph q) (D q) 0 (14*q+2) ∧ FF (24*q+4) (ph q) (D q) 0 (20*q+3) ∧ FF (24*q+4) (ph q) (D q) 0 (14*q+3) :=
  tri3 (by omega) (l14 q hq) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f15 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+4) (ph q) (D q) 0 (6*q+3) ∧ FF (24*q+4) (ph q) (D q) 0 (24*q+4) :=
  tri2 (by omega) (j := 0) (by omega) ⟨(l15 q hq).1, (l15 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f16 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+4) (ph q) (D q) 0 (14*q+1) ∧ FF (24*q+4) (ph q) (D q) 0 (24*q+5) :=
  tri2 (by omega) (j := 1) (by omega) ⟨(l16 q hq).1, (l16 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f17 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+4) (ph q) (D q) 0 (4*q+1) ∧ FF (24*q+4) (ph q) (D q) 0 (24*q+6) :=
  tri2 (by omega) (j := 2) (by omega) ⟨(l17 q hq).1, (l17 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma f18 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+4) (ph q) (D q) 0 (12*q+1) ∧ FF (24*q+4) (ph q) (D q) 0 (24*q+7) :=
  tri2 (by omega) (j := 3) (by omega) ⟨(l18 q hq).1, (l18 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

end C1.S1
end

section
open Equiv
namespace C1.S1
open C7

set_option maxHeartbeats 4000000 in
/-- Every dart of a ring vertex of parity 0 lies on a ladder or in the core. -/
lemma cov0 (q : ℕ) (hq : 7 ≤ q) (P : ℕ → Prop)
    (h0_0 : ∀ j, j < 2*q-3 → P (5 + 2*j))
    (h0_1 : ∀ j, j < 2*q-3 → P (6*q - 1*j))
    (h0_2 : ∀ j, j < 2*q-3 → P (18*q-1 - 1*j))
    (h1_0 : ∀ j, j < 2*q-3 → P (24*q-2 - 2*j))
    (h1_1 : ∀ j, j < 2*q-3 → P (6*q+5 + 1*j))
    (h1_2 : ∀ j, j < 2*q-3 → P (18*q+5 + 1*j))
    (h2_0 : ∀ j, j < 2*q-3 → P (24*q-1 - 2*j))
    (h2_1 : ∀ j, j < 2*q-3 → P (10*q+4 + 1*j))
    (h2_2 : ∀ j, j < 2*q-3 → P (14*q+5 + 1*j))
    (h3_0 : ∀ j, j < 2*q-3 → P (6 + 2*j))
    (h3_1 : ∀ j, j < 2*q-3 → P (10*q-1 - 1*j))
    (h3_2 : ∀ j, j < 2*q-3 → P (14*q-1 - 1*j))
    (k4_0 : P (10*q)) (k4_1 : P (4)) (k4_2 : P (14*q)) (k5_0 : P (4*q+3)) (k5_1 : P (20*q+5)) (k5_2 : P (24*q)) (k6_0 : P (18*q)) (k6_1 : P (2)) (k6_2 : P (6*q+2)) (k7_0 : P (20*q+2)) (k7_1 : P (3)) (k7_2 : P (4*q-1)) (k8_0 : P (18*q+1)) (k8_1 : P (10*q+3)) (k8_2 : P (20*q+4)) (k9_0 : P (16*q+2)) (k9_1 : P (4*q)) (k9_2 : P (4*q+2)) (k10_0 : P (18*q+2)) (k10_1 : P (12*q+2)) (k10_2 : P (18*q+4)) (k11_0 : P (6*q+4)) (k11_1 : P (24*q+1)) (k11_2 : P (18*q+3)) (k12_0 : P (24*q+2)) (k12_1 : P (10*q+2)) (k12_2 : P (14*q+4)) (k13_0 : P (8*q+2)) (k13_1 : P (6*q+1)) (k13_2 : P (10*q+1)) (k14_0 : P (14*q+2)) (k14_1 : P (20*q+3)) (k14_2 : P (14*q+3)) (k15_0 : P (6*q+3)) (k15_1 : P (24*q+4)) (k16_0 : P (14*q+1)) (k16_1 : P (24*q+5)) (k17_0 : P (4*q+1)) (k17_1 : P (24*q+6)) (k18_0 : P (12*q+1)) (k18_1 : P (24*q+7))
    (x : ℕ) (hx : dom (24*q+4) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 6) ∨ (6 ≤ x ∧ x < 4*q-2) ∨ (4*q-2 ≤ x ∧ x < 4*q+4) ∨ (4*q+4 ≤ x ∧ x < 6*q+1) ∨ (6*q+1 ≤ x ∧ x < 6*q+5) ∨ (6*q+5 ≤ x ∧ x < 8*q+2) ∨ (8*q+2 ≤ x ∧ x < 8*q+3) ∨ (8*q+3 ≤ x ∧ x < 10*q) ∨ (10*q ≤ x ∧ x < 10*q+4) ∨ (10*q+4 ≤ x ∧ x < 12*q+1) ∨ (12*q+1 ≤ x ∧ x < 12*q+3) ∨ (12*q+3 ≤ x ∧ x < 14*q) ∨ (14*q ≤ x ∧ x < 14*q+5) ∨ (14*q+5 ≤ x ∧ x < 16*q+2) ∨ (16*q+2 ≤ x ∧ x < 16*q+3) ∨ (16*q+3 ≤ x ∧ x < 18*q) ∨ (18*q ≤ x ∧ x < 18*q+5) ∨ (18*q+5 ≤ x ∧ x < 20*q+2) ∨ (20*q+2 ≤ x ∧ x < 20*q+7) ∨ (20*q+7 ≤ x ∧ x < 24*q-1) ∨ (24*q-1 ≤ x ∧ x < 24*q+3) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 by omega) with e | e | e | e
      · exact cst k6_1 (by omega)
      · exact cst k7_1 (by omega)
      · exact cst k4_1 (by omega)
      · exact cst (h0_0 (0) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h3_0 ((x-(6))/2) (by omega)) (by omega)
      · exact cst (h0_0 ((x-(5))/2) (by omega)) (by omega)
      · exact cst (h3_0 ((x-(6))/2) (by omega)) (by omega)
      · exact cst (h0_0 ((x-(5))/2) (by omega)) (by omega)
    · rcases (show x = 4*q-2 ∨ x = 4*q-1 ∨ x = 4*q ∨ x = 4*q+1 ∨ x = 4*q+2 ∨ x = 4*q+3 by omega) with e | e | e | e | e | e
      · exact cst (h3_0 (2*q-4) (by omega)) (by omega)
      · exact cst k7_2 (by omega)
      · exact cst k9_1 (by omega)
      · exact cst k17_0 (by omega)
      · exact cst k9_2 (by omega)
      · exact cst k5_0 (by omega)
    · exact cst (h0_1 (((6*q)-x)) (by omega)) (by omega)
    · rcases (show x = 6*q+1 ∨ x = 6*q+2 ∨ x = 6*q+3 ∨ x = 6*q+4 by omega) with e | e | e | e
      · exact cst k13_1 (by omega)
      · exact cst k6_2 (by omega)
      · exact cst k15_0 (by omega)
      · exact cst k11_0 (by omega)
    · exact cst (h1_1 ((x-(6*q+5))) (by omega)) (by omega)
    · rcases (show x = 8*q+2 by omega) with e
      · exact cst k13_0 (by omega)
    · exact cst (h3_1 (((10*q-1)-x)) (by omega)) (by omega)
    · rcases (show x = 10*q ∨ x = 10*q+1 ∨ x = 10*q+2 ∨ x = 10*q+3 by omega) with e | e | e | e
      · exact cst k4_0 (by omega)
      · exact cst k13_2 (by omega)
      · exact cst k12_1 (by omega)
      · exact cst k8_1 (by omega)
    · exact cst (h2_1 ((x-(10*q+4))) (by omega)) (by omega)
    · rcases (show x = 12*q+1 ∨ x = 12*q+2 by omega) with e | e
      · exact cst k18_0 (by omega)
      · exact cst k10_1 (by omega)
    · exact cst (h3_2 (((14*q-1)-x)) (by omega)) (by omega)
    · rcases (show x = 14*q ∨ x = 14*q+1 ∨ x = 14*q+2 ∨ x = 14*q+3 ∨ x = 14*q+4 by omega) with e | e | e | e | e
      · exact cst k4_2 (by omega)
      · exact cst k16_0 (by omega)
      · exact cst k14_0 (by omega)
      · exact cst k14_2 (by omega)
      · exact cst k12_2 (by omega)
    · exact cst (h2_2 ((x-(14*q+5))) (by omega)) (by omega)
    · rcases (show x = 16*q+2 by omega) with e
      · exact cst k9_0 (by omega)
    · exact cst (h0_2 (((18*q-1)-x)) (by omega)) (by omega)
    · rcases (show x = 18*q ∨ x = 18*q+1 ∨ x = 18*q+2 ∨ x = 18*q+3 ∨ x = 18*q+4 by omega) with e | e | e | e | e
      · exact cst k6_0 (by omega)
      · exact cst k8_0 (by omega)
      · exact cst k10_0 (by omega)
      · exact cst k11_2 (by omega)
      · exact cst k10_2 (by omega)
    · exact cst (h1_2 ((x-(18*q+5))) (by omega)) (by omega)
    · rcases (show x = 20*q+2 ∨ x = 20*q+3 ∨ x = 20*q+4 ∨ x = 20*q+5 ∨ x = 20*q+6 by omega) with e | e | e | e | e
      · exact cst k7_0 (by omega)
      · exact cst k14_1 (by omega)
      · exact cst k8_2 (by omega)
      · exact cst k5_1 (by omega)
      · exact cst (h1_0 (2*q-4) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_0 (((24*q-2)-x)/2) (by omega)) (by omega)
      · exact cst (h2_0 (((24*q-1)-x)/2) (by omega)) (by omega)
      · exact cst (h1_0 (((24*q-2)-x)/2) (by omega)) (by omega)
      · exact cst (h2_0 (((24*q-1)-x)/2) (by omega)) (by omega)
    · rcases (show x = 24*q-1 ∨ x = 24*q ∨ x = 24*q+1 ∨ x = 24*q+2 by omega) with e | e | e | e
      · exact cst (h2_0 (0) (by omega)) (by omega)
      · exact cst k5_2 (by omega)
      · exact cst k11_1 (by omega)
      · exact cst k12_0 (by omega)
  · rcases (show x = 24*q+4 ∨ x = 24*q+5 ∨ x = 24*q+6 ∨ x = 24*q+7 by omega) with e | e | e | e
    · exact cst k15_1 (by omega)
    · exact cst k16_1 (by omega)
    · exact cst k17_1 (by omega)
    · exact cst k18_1 (by omega)

set_option maxHeartbeats 4000000 in
lemma facts0 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (hx : dom (24*q+4) x) : FF (24*q+4) (ph q) (D q) 0 x :=
  cov0 q hq (fun x => FF (24*q+4) (ph q) (D q) 0 x)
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
    (f15 q (by omega)).2
    (f16 q (by omega)).1
    (f16 q (by omega)).2
    (f17 q (by omega)).1
    (f17 q (by omega)).2
    (f18 q (by omega)).1
    (f18 q (by omega)).2
    x hx

end C1.S1
end

section
open Equiv
namespace C1.S1
open C7

set_option maxHeartbeats 4000000 in
theorem conn0 (q : ℕ) (hq : 7 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q+4) x → R x (ph q 0 x)) :
    ∀ y, dom (24*q+4) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 2*q-3 → R (5 + 2*j) (6*q+5 + 1*j) := by
    intro j hj
    exact cst (st (5 + 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 2*q-3 → R (6*q - 1*j) (24*q-1 - 2*j) := by
    intro j hj
    exact cst (st (6*q - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 2*q-3 → R (18*q-1 - 1*j) (18*q+4 + 1*j) := by
    intro j hj
    exact cst (st (18*q-1 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 2*q-3 → R (24*q-2 - 2*j) (6*q-1 - 1*j) := by
    intro j hj
    exact cst (st (24*q-2 - 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 2*q-3 → R (6*q+5 + 1*j) (6 + 2*j) := by
    intro j hj
    exact cst (st (6*q+5 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 2*q-3 → R (18*q+5 + 1*j) (18*q-1 - 1*j) := by
    intro j hj
    exact cst (st (18*q+5 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 2*q-3 → R (24*q-1 - 2*j) (10*q-1 - 1*j) := by
    intro j hj
    exact cst (st (24*q-1 - 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 2*q-3 → R (10*q+4 + 1*j) (5 + 2*j) := by
    intro j hj
    exact cst (st (10*q+4 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 2*q-3 → R (14*q+5 + 1*j) (14*q - 1*j) := by
    intro j hj
    exact cst (st (14*q+5 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 2*q-3 → R (6 + 2*j) (10*q+5 + 1*j) := by
    intro j hj
    exact cst (st (6 + 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 2*q-3 → R (10*q-1 - 1*j) (24*q-2 - 2*j) := by
    intro j hj
    exact cst (st (10*q-1 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 2*q-3 → R (14*q-1 - 1*j) (14*q+5 + 1*j) := by
    intro j hj
    exact cst (st (14*q-1 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 0 < 2*q-4 → R (5 + 2*(j+0)) (5 + 2*(j+1)) := by
    intro j hj
    have w0 : R (5 + 2*(j+0)) (6*q+5 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+5 + 1*(j+0)) (6 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (6 + 2*(j+0)) (10*q+5 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (10*q+5 + 1*(j+0)) (5 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G0_0_0 : ∀ j, j + 0 ≤ 2*q-4+0 → R (5 + 2*(0)) (5 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 0 < 2*q-4 → R (6*q - 1*(j+0)) (6*q - 1*(j+1)) := by
    intro j hj
    have w0 : R (6*q - 1*(j+0)) (24*q-1 - 2*(j+0)) := cst (e0_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-1 - 2*(j+0)) (10*q-1 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (10*q-1 - 1*(j+0)) (24*q-2 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-2 - 2*(j+0)) (6*q-1 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G0_1_0 : ∀ j, j + 0 ≤ 2*q-4+0 → R (6*q - 1*(0)) (6*q - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 2*q-3 → R (18*q-1 - 1*(j+1)) (18*q-1 - 1*(j+0)) := by
    intro j hj
    have w0 : R (18*q-1 - 1*(j+1)) (18*q+4 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+4 + 1*(j+1)) (18*q-1 - 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 2*q-3+0 → R (18*q-1 - 1*(0)) (18*q-1 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < 2*q-4 → R (24*q-2 - 2*(j+0)) (24*q-2 - 2*(j+1)) := by
    intro j hj
    have w0 : R (24*q-2 - 2*(j+0)) (6*q-1 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q-1 - 1*(j+0)) (24*q-1 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-1 - 2*(j+1)) (10*q-1 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (10*q-1 - 1*(j+1)) (24*q-2 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ 2*q-4+0 → R (24*q-2 - 2*(0)) (24*q-2 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 0 < 2*q-4 → R (6*q+5 + 1*(j+0)) (6*q+5 + 1*(j+1)) := by
    intro j hj
    have w0 : R (6*q+5 + 1*(j+0)) (6 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6 + 2*(j+0)) (10*q+5 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (10*q+5 + 1*(j+0)) (5 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (5 + 2*(j+1)) (6*q+5 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G1_1_0 : ∀ j, j + 0 ≤ 2*q-4+0 → R (6*q+5 + 1*(0)) (6*q+5 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 2*q-3 → R (18*q+5 + 1*(j+1)) (18*q+5 + 1*(j+0)) := by
    intro j hj
    have w0 : R (18*q+5 + 1*(j+1)) (18*q-1 - 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q-1 - 1*(j+1)) (18*q+4 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 2*q-3+0 → R (18*q+5 + 1*(0)) (18*q+5 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 2*q-4 → R (24*q-1 - 2*(j+0)) (24*q-1 - 2*(j+1)) := by
    intro j hj
    have w0 : R (24*q-1 - 2*(j+0)) (10*q-1 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (10*q-1 - 1*(j+0)) (24*q-2 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-2 - 2*(j+0)) (6*q-1 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (6*q-1 - 1*(j+0)) (24*q-1 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 2*q-4+0 → R (24*q-1 - 2*(0)) (24*q-1 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 0 < 2*q-4 → R (10*q+4 + 1*(j+0)) (10*q+4 + 1*(j+1)) := by
    intro j hj
    have w0 : R (10*q+4 + 1*(j+0)) (5 + 2*(j+0)) := cst (e2_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (5 + 2*(j+0)) (6*q+5 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+5 + 1*(j+0)) (6 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (6 + 2*(j+0)) (10*q+5 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G2_1_0 : ∀ j, j + 0 ≤ 2*q-4+0 → R (10*q+4 + 1*(0)) (10*q+4 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 1 < 2*q-3 → R (14*q+5 + 1*(j+1)) (14*q+5 + 1*(j+0)) := by
    intro j hj
    have w0 : R (14*q+5 + 1*(j+1)) (14*q - 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (14*q - 1*(j+1)) (14*q+5 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G2_2_0 : ∀ j, j + 1 ≤ 2*q-3+0 → R (14*q+5 + 1*(0)) (14*q+5 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 2*q-4 → R (6 + 2*(j+0)) (6 + 2*(j+1)) := by
    intro j hj
    have w0 : R (6 + 2*(j+0)) (10*q+5 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (10*q+5 + 1*(j+0)) (5 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (5 + 2*(j+1)) (6*q+5 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+5 + 1*(j+1)) (6 + 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 2*q-4+0 → R (6 + 2*(0)) (6 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 0 < 2*q-4 → R (10*q-1 - 1*(j+0)) (10*q-1 - 1*(j+1)) := by
    intro j hj
    have w0 : R (10*q-1 - 1*(j+0)) (24*q-2 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-2 - 2*(j+0)) (6*q-1 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (6*q-1 - 1*(j+0)) (24*q-1 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-1 - 2*(j+1)) (10*q-1 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G3_1_0 : ∀ j, j + 0 ≤ 2*q-4+0 → R (10*q-1 - 1*(0)) (10*q-1 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 1 < 2*q-3 → R (14*q-1 - 1*(j+1)) (14*q-1 - 1*(j+0)) := by
    intro j hj
    have w0 : R (14*q-1 - 1*(j+1)) (14*q+5 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (14*q+5 + 1*(j+1)) (14*q - 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G3_2_0 : ∀ j, j + 1 ≤ 2*q-3+0 → R (14*q-1 - 1*(0)) (14*q-1 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (6*q+4) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l6 q (by omega)).2.1 : R (2) (6*q+4))
  have n2 : R 2 (10*q+2) := tr n0 (hR.symm (cst (st (10*q+2) (by unfold dom; omega)) rfl (l12 q (by omega)).2.1 : R (10*q+2) (2)))
  have n3 : R 2 (6*q+1) := tr n1 (cst (st (6*q+4) (by unfold dom; omega)) rfl (l11 q (by omega)).1 : R (6*q+4) (6*q+1))
  have n4 : R 2 (20*q+3) := tr n2 (hR.symm (cst (st (20*q+3) (by unfold dom; omega)) rfl (l14 q (by omega)).2.1 : R (20*q+3) (10*q+2)))
  have n5 : R 2 (16*q+2) := tr n3 (cst (st (6*q+1) (by unfold dom; omega)) rfl (l13 q (by omega)).2.1 : R (6*q+1) (16*q+2))
  have n6 : R 2 (24*q+6) := tr n4 (hR.symm (cst (st (24*q+6) (by unfold dom; omega)) rfl (l17 q (by omega)).2 : R (24*q+6) (20*q+3)))
  have n7 : R 2 (20*q+2) := tr n5 (cst (st (16*q+2) (by unfold dom; omega)) rfl (l9 q (by omega)).1 : R (16*q+2) (20*q+2))
  have n8 : R 2 (4*q+1) := tr n6 (hR.symm (cst (st (4*q+1) (by unfold dom; omega)) rfl (l17 q (by omega)).1 : R (4*q+1) (24*q+6)))
  have n9 : R 2 (20*q+5) := tr n7 (cst (st (20*q+2) (by unfold dom; omega)) rfl (l7 q (by omega)).1 : R (20*q+2) (20*q+5))
  have n10 : R 2 (14*q+3) := tr n8 (hR.symm (cst (st (14*q+3) (by unfold dom; omega)) rfl (l14 q (by omega)).2.2 : R (14*q+3) (4*q+1)))
  have n11 : R 2 (20*q+1) := tr n9 (cst (st (20*q+5) (by unfold dom; omega)) rfl (l5 q (by omega)).2.1 : R (20*q+5) (20*q+1))
  have n12 : R 2 (8*q+2) := tr n10 (hR.symm (cst (st (8*q+2) (by unfold dom; omega)) rfl (l13 q (by omega)).1 : R (8*q+2) (14*q+3)))
  have n13 : R 2 (18*q+5) := tr n11 (hR.symm (cst (G1_2_0 (2*q-4) (by omega)) (by omega) (by omega) : R (18*q+5) (20*q+1)))
  have n14 : R 2 (4*q) := tr n12 (hR.symm (cst (st (4*q) (by unfold dom; omega)) rfl (l9 q (by omega)).2.1 : R (4*q) (8*q+2)))
  have n15 : R 2 (18*q-1) := tr n13 (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (18*q+5) (18*q-1))
  have n16 : R 2 (18*q+1) := tr n14 (hR.symm (cst (st (18*q+1) (by unfold dom; omega)) rfl (l8 q (by omega)).1 : R (18*q+1) (4*q)))
  have n17 : R 2 (18*q+4) := tr n15 (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (18*q-1) (18*q+4))
  have n18 : R 2 (24*q+4) := tr n16 (hR.symm (cst (st (24*q+4) (by unfold dom; omega)) rfl (l15 q (by omega)).2 : R (24*q+4) (18*q+1)))
  have n19 : R 2 (12*q+2) := tr n17 (cst (st (18*q+4) (by unfold dom; omega)) rfl (l10 q (by omega)).2.2 : R (18*q+4) (12*q+2))
  have n20 : R 2 (6*q+3) := tr n18 (hR.symm (cst (st (6*q+3) (by unfold dom; omega)) rfl (l15 q (by omega)).1 : R (6*q+3) (24*q+4)))
  have n21 : R 2 (6*q+2) := tr n19 (cst (st (12*q+2) (by unfold dom; omega)) rfl (l10 q (by omega)).2.1 : R (12*q+2) (6*q+2))
  have n22 : R 2 (10*q+3) := tr n20 (hR.symm (cst (st (10*q+3) (by unfold dom; omega)) rfl (l8 q (by omega)).2.1 : R (10*q+3) (6*q+3)))
  have n23 : R 2 (24*q+2) := tr n21 (cst (st (6*q+2) (by unfold dom; omega)) rfl (l6 q (by omega)).2.2 : R (6*q+2) (24*q+2))
  have n24 : R 2 (24*q+5) := tr n22 (hR.symm (cst (st (24*q+5) (by unfold dom; omega)) rfl (l16 q (by omega)).2 : R (24*q+5) (10*q+3)))
  have n25 : R 2 (10*q) := tr n23 (cst (st (24*q+2) (by unfold dom; omega)) rfl (l12 q (by omega)).1 : R (24*q+2) (10*q))
  have n26 : R 2 (14*q+1) := tr n24 (hR.symm (cst (st (14*q+1) (by unfold dom; omega)) rfl (l16 q (by omega)).1 : R (14*q+1) (24*q+5)))
  have n27 : R 2 (10*q+4) := tr n25 (cst (st (10*q) (by unfold dom; omega)) rfl (l4 q (by omega)).1 : R (10*q) (10*q+4))
  have n28 : R 2 (20*q+4) := tr n26 (hR.symm (cst (st (20*q+4) (by unfold dom; omega)) rfl (l8 q (by omega)).2.2 : R (20*q+4) (14*q+1)))
  have n29 : R 2 (12*q) := tr n27 (cst (G2_1_0 (2*q-4) (by omega)) (by omega) (by omega) : R (10*q+4) (12*q))
  have n30 : R 2 (5) := tr n27 (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (10*q+4) (5))
  have n31 : R 2 (4*q+2) := tr n28 (hR.symm (cst (st (4*q+2) (by unfold dom; omega)) rfl (l9 q (by omega)).2.2 : R (4*q+2) (20*q+4)))
  have n32 : R 2 (4*q-3) := tr n29 (cst (e2_1 (2*q-4) (by omega)) (by omega) (by omega) : R (12*q) (4*q-3))
  have n33 : R 2 (6*q+5) := tr n30 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (5) (6*q+5))
  have n34 : R 2 (3) := tr n31 (hR.symm (cst (st (3) (by unfold dom; omega)) rfl (l7 q (by omega)).2.1 : R (3) (4*q+2)))
  have n35 : R 2 (8*q+1) := tr n32 (cst (e0_0 (2*q-4) (by omega)) (by omega) (by omega) : R (4*q-3) (8*q+1))
  have n36 : R 2 (6) := tr n33 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (6*q+5) (6))
  have n37 : R 2 (18*q+3) := tr n34 (hR.symm (cst (st (18*q+3) (by unfold dom; omega)) rfl (l11 q (by omega)).2.2 : R (18*q+3) (3)))
  have n38 : R 2 (4*q-2) := tr n35 (cst (e1_1 (2*q-4) (by omega)) (by omega) (by omega) : R (8*q+1) (4*q-2))
  have n39 : R 2 (10*q+1) := tr n37 (hR.symm (cst (st (10*q+1) (by unfold dom; omega)) rfl (l13 q (by omega)).2.2 : R (10*q+1) (18*q+3)))
  have n40 : R 2 (12*q+1) := tr n38 (cst (e3_0 (2*q-4) (by omega)) (by omega) (by omega) : R (4*q-2) (12*q+1))
  have n41 : R 2 (14*q+2) := tr n39 (hR.symm (cst (st (14*q+2) (by unfold dom; omega)) rfl (l14 q (by omega)).1 : R (14*q+2) (10*q+1)))
  have n42 : R 2 (24*q+7) := tr n40 (cst (st (12*q+1) (by unfold dom; omega)) rfl (l18 q (by omega)).1 : R (12*q+1) (24*q+7))
  have n43 : R 2 (14*q+4) := tr n41 (hR.symm (cst (st (14*q+4) (by unfold dom; omega)) rfl (l12 q (by omega)).2.2 : R (14*q+4) (14*q+2)))
  have n44 : R 2 (12*q+3) := tr n42 (cst (st (24*q+7) (by unfold dom; omega)) rfl (l18 q (by omega)).2 : R (24*q+7) (12*q+3))
  have n45 : R 2 (4) := tr n43 (hR.symm (cst (st (4) (by unfold dom; omega)) rfl (l4 q (by omega)).2.1 : R (4) (14*q+4)))
  have n46 : R 2 (14*q-1) := tr n44 (hR.symm (cst (G3_2_0 (2*q-4) (by omega)) (by omega) (by omega) : R (14*q-1) (12*q+3)))
  have n47 : R 2 (4*q+3) := tr n45 (hR.symm (cst (st (4*q+3) (by unfold dom; omega)) rfl (l5 q (by omega)).1 : R (4*q+3) (4)))
  have n48 : R 2 (14*q+5) := tr n46 (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (14*q-1) (14*q+5))
  have n49 : R 2 (20*q+6) := tr n47 (hR.symm (cst (e1_0 (2*q-4) (by omega)) (by omega) (by omega) : R (20*q+6) (4*q+3)))
  have n50 : R 2 (14*q) := tr n48 (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (14*q+5) (14*q))
  have n51 : R 2 (24*q-2) := tr n49 (hR.symm (cst (G1_0_0 (2*q-4) (by omega)) (by omega) (by omega) : R (24*q-2) (20*q+6)))
  have n52 : R 2 (24*q) := tr n50 (cst (st (14*q) (by unfold dom; omega)) rfl (l4 q (by omega)).2.2 : R (14*q) (24*q))
  have n53 : R 2 (10*q-1) := tr n51 (hR.symm (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (10*q-1) (24*q-2)))
  have n54 : R 2 (4*q-1) := tr n52 (cst (st (24*q) (by unfold dom; omega)) rfl (l5 q (by omega)).2.2 : R (24*q) (4*q-1))
  have n55 : R 2 (24*q-1) := tr n53 (hR.symm (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (24*q-1) (10*q-1)))
  have n56 : R 2 (24*q+1) := tr n54 (cst (st (4*q-1) (by unfold dom; omega)) rfl (l7 q (by omega)).2.2 : R (4*q-1) (24*q+1))
  have n57 : R 2 (6*q) := tr n55 (hR.symm (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (6*q) (24*q-1)))
  have n58 : R 2 (18*q) := tr n56 (cst (st (24*q+1) (by unfold dom; omega)) rfl (l11 q (by omega)).2.1 : R (24*q+1) (18*q))
  have n59 : R 2 (18*q+2) := tr n57 (hR.symm (cst (st (18*q+2) (by unfold dom; omega)) rfl (l10 q (by omega)).1 : R (18*q+2) (6*q)))
  have A0_0 : ∀ j, j < 2*q-3 → R 2 (5 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n30 (cst (G0_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_1 : ∀ j, j < 2*q-3 → R 2 (6*q - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n57 (cst (G0_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_2 : ∀ j, j < 2*q-3 → R 2 (18*q-1 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n15 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < 2*q-3 → R 2 (24*q-2 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n51 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < 2*q-3 → R 2 (6*q+5 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n33 (cst (G1_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_2 : ∀ j, j < 2*q-3 → R 2 (18*q+5 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n13 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 2*q-3 → R 2 (24*q-1 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n55 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < 2*q-3 → R 2 (10*q+4 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n27 (cst (G2_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_2 : ∀ j, j < 2*q-3 → R 2 (14*q+5 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n48 (cst (G2_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_0 : ∀ j, j < 2*q-3 → R 2 (6 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n36 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_1 : ∀ j, j < 2*q-3 → R 2 (10*q-1 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n53 (cst (G3_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_2 : ∀ j, j < 2*q-3 → R 2 (14*q-1 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n46 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
  exact cov0 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n25 n45 n50 n47 n9 n52 n58 n0 n21 n7 n34 n54 n16 n22 n28 n5 n14 n31 n59 n19 n17 n1 n56 n37 n23 n2 n43 n12 n3 n39 n41 n4 n10 n20 n18 n26 n24 n8 n6 n40 n42

end C1.S1
end

section
open Equiv
namespace C1.S1
open C7

set_option maxHeartbeats 4000000 in
lemma apx (q : ℕ) (hq : 7 ≤ q) : ∀ j < 4, ∀ p < 1, 2 ≤ D q j p ∧ D q j p + 2 ≤ 24*q+4 ∧ 
    ph q ((p + D q j p) % 1) (24*q+4 + j) = 24*q+4 - D q j p := by
  intro j hj p hp
  interval_cases j <;> interval_cases p
  · have e : D q 0 0 = 6*q+3 := by unfold D; simp
    rw [e, show (0 + (6*q+3)) % 1 = 0 by omega]
    refine ⟨by omega, by omega, ?_⟩
    exact (l15 q (by omega)).2.trans (by omega)
  · have e : D q 1 0 = 14*q+1 := by unfold D; simp
    rw [e, show (0 + (14*q+1)) % 1 = 0 by omega]
    refine ⟨by omega, by omega, ?_⟩
    exact (l16 q (by omega)).2.trans (by omega)
  · have e : D q 2 0 = 4*q+1 := by unfold D; simp
    rw [e, show (0 + (4*q+1)) % 1 = 0 by omega]
    refine ⟨by omega, by omega, ?_⟩
    exact (l17 q (by omega)).2.trans (by omega)
  · have e : D q 3 0 = 12*q+1 := by unfold D; simp
    rw [e, show (0 + (12*q+1)) % 1 = 0 by omega]
    refine ⟨by omega, by omega, ?_⟩
    exact (l18 q (by omega)).2.trans (by omega)

set_option maxHeartbeats 4000000 in
lemma sums (q : ℕ) (hq : 7 ≤ q) : ∀ j < 4, Nat.gcd (D q j 0) (24*q+4) = 1 := by
  intro j hj
  interval_cases j
  · have e : D q 0 0 = 6*q+3 := by unfold D; simp
    rw [e]; exact gcd_one 4 1 8 (by omega) (by omega) (fun g h1 h2 h3 => by interval_cases g <;> omega)
  · have e : D q 1 0 = 14*q+1 := by unfold D; simp
    rw [e]; exact gcd_one 12 7 16 (by omega) (by omega) (fun g h1 h2 h3 => by interval_cases g <;> omega)
  · have e : D q 2 0 = 4*q+1 := by unfold D; simp
    rw [e]; exact gcd_one 6 1 2 (by omega) (by omega) (fun g h1 h2 h3 => by interval_cases g <;> omega)
  · have e : D q 3 0 = 12*q+1 := by unfold D; simp
    rw [e]; exact gcd_one 2 1 2 (by omega) (by omega) (fun g h1 h2 h3 => by interval_cases g <;> omega)

set_option maxHeartbeats 4000000 in
theorem bas (q : ℕ) (hq : 7 ≤ q) : Bas (24*q+4) (ph q) (D q) where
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

end C1.S1
end

section
open Equiv
namespace C1.S1
open C7

set_option maxHeartbeats 4000000 in
theorem connH0 (q : ℕ) (hq : 7 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q+4) x → x ≠ 4*q+1 → x ≠ 6*q+3 → x ≠ 24*q+6 → x ≠ 24*q+7 → R x (ph q 0 x)) (a0 : R (4*q+1) (12*q+3)) (a1 : R (6*q+3) (20*q+3)) (a2 : R (24*q+6) (24*q+4)) (a3 : R (24*q+7) (24*q+6)) :
    ∀ y, dom (24*q+4) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 2*q-3 → R (5 + 2*j) (6*q+5 + 1*j) := by
    intro j hj
    exact cst (st (5 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 2*q-3 → R (6*q - 1*j) (24*q-1 - 2*j) := by
    intro j hj
    exact cst (st (6*q - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 2*q-3 → R (18*q-1 - 1*j) (18*q+4 + 1*j) := by
    intro j hj
    exact cst (st (18*q-1 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 2*q-3 → R (24*q-2 - 2*j) (6*q-1 - 1*j) := by
    intro j hj
    exact cst (st (24*q-2 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 2*q-3 → R (6*q+5 + 1*j) (6 + 2*j) := by
    intro j hj
    exact cst (st (6*q+5 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 2*q-3 → R (18*q+5 + 1*j) (18*q-1 - 1*j) := by
    intro j hj
    exact cst (st (18*q+5 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 2*q-3 → R (24*q-1 - 2*j) (10*q-1 - 1*j) := by
    intro j hj
    exact cst (st (24*q-1 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 2*q-3 → R (10*q+4 + 1*j) (5 + 2*j) := by
    intro j hj
    exact cst (st (10*q+4 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 2*q-3 → R (14*q+5 + 1*j) (14*q - 1*j) := by
    intro j hj
    exact cst (st (14*q+5 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 2*q-3 → R (6 + 2*j) (10*q+5 + 1*j) := by
    intro j hj
    exact cst (st (6 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 2*q-3 → R (10*q-1 - 1*j) (24*q-2 - 2*j) := by
    intro j hj
    exact cst (st (10*q-1 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 2*q-3 → R (14*q-1 - 1*j) (14*q+5 + 1*j) := by
    intro j hj
    exact cst (st (14*q-1 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 0 < 2*q-4 → R (5 + 2*(j+0)) (5 + 2*(j+1)) := by
    intro j hj
    have w0 : R (5 + 2*(j+0)) (6*q+5 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+5 + 1*(j+0)) (6 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (6 + 2*(j+0)) (10*q+5 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (10*q+5 + 1*(j+0)) (5 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G0_0_0 : ∀ j, j + 0 ≤ 2*q-4+0 → R (5 + 2*(0)) (5 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 0 < 2*q-4 → R (6*q - 1*(j+0)) (6*q - 1*(j+1)) := by
    intro j hj
    have w0 : R (6*q - 1*(j+0)) (24*q-1 - 2*(j+0)) := cst (e0_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-1 - 2*(j+0)) (10*q-1 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (10*q-1 - 1*(j+0)) (24*q-2 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-2 - 2*(j+0)) (6*q-1 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G0_1_0 : ∀ j, j + 0 ≤ 2*q-4+0 → R (6*q - 1*(0)) (6*q - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 2*q-3 → R (18*q-1 - 1*(j+1)) (18*q-1 - 1*(j+0)) := by
    intro j hj
    have w0 : R (18*q-1 - 1*(j+1)) (18*q+4 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+4 + 1*(j+1)) (18*q-1 - 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 2*q-3+0 → R (18*q-1 - 1*(0)) (18*q-1 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < 2*q-4 → R (24*q-2 - 2*(j+0)) (24*q-2 - 2*(j+1)) := by
    intro j hj
    have w0 : R (24*q-2 - 2*(j+0)) (6*q-1 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q-1 - 1*(j+0)) (24*q-1 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-1 - 2*(j+1)) (10*q-1 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (10*q-1 - 1*(j+1)) (24*q-2 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ 2*q-4+0 → R (24*q-2 - 2*(0)) (24*q-2 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 0 < 2*q-4 → R (6*q+5 + 1*(j+0)) (6*q+5 + 1*(j+1)) := by
    intro j hj
    have w0 : R (6*q+5 + 1*(j+0)) (6 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6 + 2*(j+0)) (10*q+5 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (10*q+5 + 1*(j+0)) (5 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (5 + 2*(j+1)) (6*q+5 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G1_1_0 : ∀ j, j + 0 ≤ 2*q-4+0 → R (6*q+5 + 1*(0)) (6*q+5 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 2*q-3 → R (18*q+5 + 1*(j+1)) (18*q+5 + 1*(j+0)) := by
    intro j hj
    have w0 : R (18*q+5 + 1*(j+1)) (18*q-1 - 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q-1 - 1*(j+1)) (18*q+4 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 2*q-3+0 → R (18*q+5 + 1*(0)) (18*q+5 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 2*q-4 → R (24*q-1 - 2*(j+0)) (24*q-1 - 2*(j+1)) := by
    intro j hj
    have w0 : R (24*q-1 - 2*(j+0)) (10*q-1 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (10*q-1 - 1*(j+0)) (24*q-2 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-2 - 2*(j+0)) (6*q-1 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (6*q-1 - 1*(j+0)) (24*q-1 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 2*q-4+0 → R (24*q-1 - 2*(0)) (24*q-1 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 0 < 2*q-4 → R (10*q+4 + 1*(j+0)) (10*q+4 + 1*(j+1)) := by
    intro j hj
    have w0 : R (10*q+4 + 1*(j+0)) (5 + 2*(j+0)) := cst (e2_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (5 + 2*(j+0)) (6*q+5 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+5 + 1*(j+0)) (6 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (6 + 2*(j+0)) (10*q+5 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G2_1_0 : ∀ j, j + 0 ≤ 2*q-4+0 → R (10*q+4 + 1*(0)) (10*q+4 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 1 < 2*q-3 → R (14*q+5 + 1*(j+1)) (14*q+5 + 1*(j+0)) := by
    intro j hj
    have w0 : R (14*q+5 + 1*(j+1)) (14*q - 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (14*q - 1*(j+1)) (14*q+5 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G2_2_0 : ∀ j, j + 1 ≤ 2*q-3+0 → R (14*q+5 + 1*(0)) (14*q+5 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 2*q-4 → R (6 + 2*(j+0)) (6 + 2*(j+1)) := by
    intro j hj
    have w0 : R (6 + 2*(j+0)) (10*q+5 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (10*q+5 + 1*(j+0)) (5 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (5 + 2*(j+1)) (6*q+5 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+5 + 1*(j+1)) (6 + 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 2*q-4+0 → R (6 + 2*(0)) (6 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 0 < 2*q-4 → R (10*q-1 - 1*(j+0)) (10*q-1 - 1*(j+1)) := by
    intro j hj
    have w0 : R (10*q-1 - 1*(j+0)) (24*q-2 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-2 - 2*(j+0)) (6*q-1 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (6*q-1 - 1*(j+0)) (24*q-1 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-1 - 2*(j+1)) (10*q-1 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G3_1_0 : ∀ j, j + 0 ≤ 2*q-4+0 → R (10*q-1 - 1*(0)) (10*q-1 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 1 < 2*q-3 → R (14*q-1 - 1*(j+1)) (14*q-1 - 1*(j+0)) := by
    intro j hj
    have w0 : R (14*q-1 - 1*(j+1)) (14*q+5 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (14*q+5 + 1*(j+1)) (14*q - 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G3_2_0 : ∀ j, j + 1 ≤ 2*q-3+0 → R (14*q-1 - 1*(0)) (14*q-1 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (6*q+4) := tr n0 (cst (st (2) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega)).2.1 : R (2) (6*q+4))
  have n2 : R 2 (10*q+2) := tr n0 (hR.symm (cst (st (10*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).2.1 : R (10*q+2) (2)))
  have n3 : R 2 (6*q+1) := tr n1 (cst (st (6*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).1 : R (6*q+4) (6*q+1))
  have n4 : R 2 (20*q+3) := tr n2 (hR.symm (cst (st (20*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).2.1 : R (20*q+3) (10*q+2)))
  have n5 : R 2 (16*q+2) := tr n3 (cst (st (6*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l13 q (by omega)).2.1 : R (6*q+1) (16*q+2))
  have n6 : R 2 (6*q+3) := tr n4 (hR.symm (a1 : R (6*q+3) (20*q+3)))
  have n7 : R 2 (20*q+2) := tr n5 (cst (st (16*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).1 : R (16*q+2) (20*q+2))
  have n8 : R 2 (10*q+3) := tr n6 (hR.symm (cst (st (10*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l8 q (by omega)).2.1 : R (10*q+3) (6*q+3)))
  have n9 : R 2 (20*q+5) := tr n7 (cst (st (20*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega)).1 : R (20*q+2) (20*q+5))
  have n10 : R 2 (24*q+5) := tr n8 (hR.symm (cst (st (24*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l16 q (by omega)).2 : R (24*q+5) (10*q+3)))
  have n11 : R 2 (20*q+1) := tr n9 (cst (st (20*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l5 q (by omega)).2.1 : R (20*q+5) (20*q+1))
  have n12 : R 2 (14*q+1) := tr n10 (hR.symm (cst (st (14*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l16 q (by omega)).1 : R (14*q+1) (24*q+5)))
  have n13 : R 2 (18*q+5) := tr n11 (hR.symm (cst (G1_2_0 (2*q-4) (by omega)) (by omega) (by omega) : R (18*q+5) (20*q+1)))
  have n14 : R 2 (20*q+4) := tr n12 (hR.symm (cst (st (20*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l8 q (by omega)).2.2 : R (20*q+4) (14*q+1)))
  have n15 : R 2 (18*q-1) := tr n13 (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (18*q+5) (18*q-1))
  have n16 : R 2 (4*q+2) := tr n14 (hR.symm (cst (st (4*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).2.2 : R (4*q+2) (20*q+4)))
  have n17 : R 2 (18*q+4) := tr n15 (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (18*q-1) (18*q+4))
  have n18 : R 2 (3) := tr n16 (hR.symm (cst (st (3) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega)).2.1 : R (3) (4*q+2)))
  have n19 : R 2 (12*q+2) := tr n17 (cst (st (18*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).2.2 : R (18*q+4) (12*q+2))
  have n20 : R 2 (18*q+3) := tr n18 (hR.symm (cst (st (18*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).2.2 : R (18*q+3) (3)))
  have n21 : R 2 (6*q+2) := tr n19 (cst (st (12*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).2.1 : R (12*q+2) (6*q+2))
  have n22 : R 2 (10*q+1) := tr n20 (hR.symm (cst (st (10*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l13 q (by omega)).2.2 : R (10*q+1) (18*q+3)))
  have n23 : R 2 (24*q+2) := tr n21 (cst (st (6*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega)).2.2 : R (6*q+2) (24*q+2))
  have n24 : R 2 (14*q+2) := tr n22 (hR.symm (cst (st (14*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).1 : R (14*q+2) (10*q+1)))
  have n25 : R 2 (10*q) := tr n23 (cst (st (24*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).1 : R (24*q+2) (10*q))
  have n26 : R 2 (14*q+4) := tr n24 (hR.symm (cst (st (14*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).2.2 : R (14*q+4) (14*q+2)))
  have n27 : R 2 (10*q+4) := tr n25 (cst (st (10*q) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega)).1 : R (10*q) (10*q+4))
  have n28 : R 2 (4) := tr n26 (hR.symm (cst (st (4) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega)).2.1 : R (4) (14*q+4)))
  have n29 : R 2 (12*q) := tr n27 (cst (G2_1_0 (2*q-4) (by omega)) (by omega) (by omega) : R (10*q+4) (12*q))
  have n30 : R 2 (5) := tr n27 (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (10*q+4) (5))
  have n31 : R 2 (4*q+3) := tr n28 (hR.symm (cst (st (4*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l5 q (by omega)).1 : R (4*q+3) (4)))
  have n32 : R 2 (4*q-3) := tr n29 (cst (e2_1 (2*q-4) (by omega)) (by omega) (by omega) : R (12*q) (4*q-3))
  have n33 : R 2 (6*q+5) := tr n30 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (5) (6*q+5))
  have n34 : R 2 (20*q+6) := tr n31 (hR.symm (cst (e1_0 (2*q-4) (by omega)) (by omega) (by omega) : R (20*q+6) (4*q+3)))
  have n35 : R 2 (8*q+1) := tr n32 (cst (e0_0 (2*q-4) (by omega)) (by omega) (by omega) : R (4*q-3) (8*q+1))
  have n36 : R 2 (6) := tr n33 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (6*q+5) (6))
  have n37 : R 2 (24*q-2) := tr n34 (hR.symm (cst (G1_0_0 (2*q-4) (by omega)) (by omega) (by omega) : R (24*q-2) (20*q+6)))
  have n38 : R 2 (4*q-2) := tr n35 (cst (e1_1 (2*q-4) (by omega)) (by omega) (by omega) : R (8*q+1) (4*q-2))
  have n39 : R 2 (10*q-1) := tr n37 (hR.symm (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (10*q-1) (24*q-2)))
  have n40 : R 2 (12*q+1) := tr n38 (cst (e3_0 (2*q-4) (by omega)) (by omega) (by omega) : R (4*q-2) (12*q+1))
  have n41 : R 2 (24*q-1) := tr n39 (hR.symm (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (24*q-1) (10*q-1)))
  have n42 : R 2 (24*q+7) := tr n40 (cst (st (12*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l18 q (by omega)).1 : R (12*q+1) (24*q+7))
  have n43 : R 2 (6*q) := tr n41 (hR.symm (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (6*q) (24*q-1)))
  have n44 : R 2 (24*q+6) := tr n42 (a3 : R (24*q+7) (24*q+6))
  have n45 : R 2 (18*q+2) := tr n43 (hR.symm (cst (st (18*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).1 : R (18*q+2) (6*q)))
  have n46 : R 2 (24*q+4) := tr n44 (a2 : R (24*q+6) (24*q+4))
  have n47 : R 2 (18*q) := tr n45 (hR.symm (cst (st (18*q) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega)).1 : R (18*q) (18*q+2)))
  have n48 : R 2 (18*q+1) := tr n46 (cst (st (24*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l15 q (by omega)).2 : R (24*q+4) (18*q+1))
  have n49 : R 2 (24*q+1) := tr n47 (hR.symm (cst (st (24*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).2.1 : R (24*q+1) (18*q)))
  have n50 : R 2 (4*q) := tr n48 (cst (st (18*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l8 q (by omega)).1 : R (18*q+1) (4*q))
  have n51 : R 2 (4*q-1) := tr n49 (hR.symm (cst (st (4*q-1) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega)).2.2 : R (4*q-1) (24*q+1)))
  have n52 : R 2 (8*q+2) := tr n50 (cst (st (4*q) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).2.1 : R (4*q) (8*q+2))
  have n53 : R 2 (24*q) := tr n51 (hR.symm (cst (st (24*q) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l5 q (by omega)).2.2 : R (24*q) (4*q-1)))
  have n54 : R 2 (14*q+3) := tr n52 (cst (st (8*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l13 q (by omega)).1 : R (8*q+2) (14*q+3))
  have n55 : R 2 (14*q) := tr n53 (hR.symm (cst (st (14*q) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega)).2.2 : R (14*q) (24*q)))
  have n56 : R 2 (4*q+1) := tr n54 (cst (st (14*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).2.2 : R (14*q+3) (4*q+1))
  have n57 : R 2 (14*q+5) := tr n55 (hR.symm (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (14*q+5) (14*q)))
  have n58 : R 2 (14*q-1) := tr n57 (hR.symm (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (14*q-1) (14*q+5)))
  have A0_0 : ∀ j, j < 2*q-3 → R 2 (5 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n30 (cst (G0_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_1 : ∀ j, j < 2*q-3 → R 2 (6*q - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n43 (cst (G0_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_2 : ∀ j, j < 2*q-3 → R 2 (18*q-1 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n15 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < 2*q-3 → R 2 (24*q-2 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n37 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < 2*q-3 → R 2 (6*q+5 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n33 (cst (G1_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_2 : ∀ j, j < 2*q-3 → R 2 (18*q+5 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n13 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 2*q-3 → R 2 (24*q-1 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n41 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < 2*q-3 → R 2 (10*q+4 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n27 (cst (G2_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_2 : ∀ j, j < 2*q-3 → R 2 (14*q+5 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n57 (cst (G2_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_0 : ∀ j, j < 2*q-3 → R 2 (6 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n36 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_1 : ∀ j, j < 2*q-3 → R 2 (10*q-1 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n39 (cst (G3_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_2 : ∀ j, j < 2*q-3 → R 2 (14*q-1 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 2*q-4) by omega) with e
    · exact tr n58 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
  exact cov0 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n25 n28 n55 n31 n9 n53 n47 n0 n21 n7 n18 n51 n48 n8 n14 n5 n50 n16 n45 n19 n17 n1 n49 n20 n23 n2 n26 n52 n3 n22 n24 n4 n54 n6 n46 n12 n10 n56 n44 n40 n42

end C1.S1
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
private def Pr (L : ℕ → ℕ) (l : List (ℕ × ℕ)) (a b : ℕ) : Prop := ∃ p ∈ l, (a = L p.1 ∧ b = L p.2) ∨ (a = L p.2 ∧ b = L p.1)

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

private def Xs (m : ℕ) : List (ℕ × ℕ) := [(0,m-1),(m,m+1),(m,m+2),(m,m+3),(m+1,m+2),(m+1,m+3),(m+2,m+3)]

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
private def fc (x : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun k _ => f (k+1)) x
lemma fc_eq (x : ℕ) (f : ℕ → Bool) : fc x f = f x := by cases x <;> rfl
private def bt (M x : ℕ) : Bool := Nat.beq ((M >>> x) % 2) 1
private def mk : List ℕ → ℕ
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
private def c2 (t : Cor) : ℕ := 64*t.1 + t.2.1
private def c3 (t : Cor) : ℕ := 64*(64*t.1 + t.2.1) + t.2.2
private def p2 (t : ℕ × ℕ) : ℕ := 64*t.1 + t.2
/-- All entries below 64. -/
private def sm : List Cor → Bool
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
private def smp : List (ℕ × ℕ) → Bool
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
private def dg : List Cor → ℕ
  | [] => 0
  | t :: l => dg l + (t.2.2 <<< (6*(64*t.1 + t.2.1)))

private def chkB (N : ℕ) (C0 C1 : List Cor) (new del : List (ℕ × ℕ)) : Bool :=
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
private def kA (a : ℕ) : List Cor → List (ℕ × ℕ)
  | [] => []
  | t :: l => bif Nat.beq t.1 a then t.2 :: kA a l else kA a l
private def kB (A0 a : ℕ) : List Cor → List (ℕ × ℕ)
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

private def smk : List (ℕ × ℕ) → Bool
  | [] => true
  | t :: l => (Nat.blt t.1 64 && Nat.blt t.2 64) && smk l
lemma smk_ok (l : List (ℕ × ℕ)) (h : smk l = true) : ∀ t ∈ l, t.1 < 64 ∧ t.2 < 64 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [smk, Bool.and_eq_true, Nat.blt_eq] at h
    exact List.forall_mem_cons.2 ⟨h.1, ih h.2⟩
/-- Every corner at `a` has its second entry in the set `M`. -/
private def allA (M a : ℕ) : List Cor → Bool
  | [] => true
  | t :: l => (!Nat.beq t.1 a || bt M t.2.1) && allA M a l
lemma allA_ok (M a : ℕ) (C : List Cor) (h : allA M a C = true) : ∀ t ∈ C, t.1 = a → bt M t.2.1 = true := by
  induction C with
  | nil => simp
  | cons t l ih =>
    simp only [allA, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at h
    exact List.forall_mem_cons.2 ⟨fun e => h.1.resolve_left (fun n => n e), ih h.2⟩
private def finB (A0 A1 B1 : ℕ) (C0 C1 : List Cor) (a : ℕ) (K : List (ℕ × ℕ)) (os : List Op) : Bool :=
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
namespace C1.S1
open C7

set_option maxHeartbeats 4000000 in
private lemma iffA {G D N A : Prop} (n : ¬ N) (d : ¬ D) (h : G ↔ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
set_option maxHeartbeats 4000000 in
private lemma iffN {G D N A : Prop} (n : N) (h : A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
set_option maxHeartbeats 4000000 in
private lemma iffD {G D N A : Prop} (d : D) (n : ¬ N) (h : ¬ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto

private def L (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 2*q-1
  | 5 => 2*q+1
  | 6 => 2*q+2
  | 7 => 4*q+1
  | 8 => 4*q+4
  | 9 => 6*q-1
  | 10 => 6*q+2
  | 11 => 6*q+3
  | 12 => 6*q+5
  | 13 => 6*q+6
  | 14 => 8*q+1
  | 15 => 8*q+2
  | 16 => 8*q+4
  | 17 => 10*q
  | 18 => 10*q+4
  | 19 => 10*q+5
  | 20 => 12*q
  | 21 => 12*q+2
  | 22 => 12*q+3
  | 23 => 12*q+4
  | 24 => 12*q+5
  | 25 => 14*q+1
  | 26 => 14*q+2
  | 27 => 14*q+4
  | 28 => 14*q+7
  | 29 => 16*q
  | 30 => 16*q+1
  | 31 => 16*q+3
  | 32 => 16*q+4
  | 33 => 16*q+5
  | 34 => 16*q+6
  | 35 => 18*q+4
  | 36 => 18*q+5
  | 37 => 18*q+7
  | 38 => 20*q-6
  | 39 => 20*q-5
  | 40 => 20*q+2
  | 41 => 20*q+3
  | 42 => 20*q+7
  | 43 => 20*q+8
  | 44 => 22*q+3
  | 45 => 22*q+4
  | 46 => 22*q+5
  | 47 => 22*q+8
  | 48 => 22*q+9
  | 49 => 24*q-1
  | 50 => 24*q
  | 51 => 24*q+4
  | 52 => 24*q+5
  | 53 => 24*q+6
  | 54 => 24*q+7
  | _ => 0

private def T0 : List Cor := [(0, 7, 53), (0, 11, 51), (0, 53, 41), (0, 54, 22), (1, 17, 49), (1, 31, 41), (1, 50, 17), (2, 19, 12), (2, 25, 28), (2, 28, 26), (3, 7, 23), (3, 16, 7), (3, 27, 52), (4, 20, 40), (4, 29, 52), (4, 44, 29), (5, 23, 16), (5, 29, 34), (5, 34, 30), (6, 10, 18), (6, 11, 53), (6, 18, 33), (6, 19, 47), (6, 47, 12), (6, 52, 24), (7, 14, 22), (7, 22, 35), (7, 52, 27), (8, 15, 33), (8, 24, 15), (8, 36, 52), (9, 11, 41), (9, 38, 43), (9, 43, 39), (10, 33, 24), (10, 52, 33), (11, 18, 53), (11, 43, 41), (12, 19, 28), (13, 18, 37), (13, 28, 18), (13, 42, 52), (14, 35, 27), (14, 52, 35), (15, 20, 41), (15, 21, 32), (15, 22, 53), (15, 31, 20), (15, 32, 46), (15, 44, 52), (15, 52, 36), (16, 23, 34), (16, 37, 28), (16, 44, 48), (16, 48, 45), (17, 41, 31), (18, 52, 42), (20, 29, 40), (20, 30, 53), (20, 52, 44), (21, 46, 36), (21, 52, 46), (22, 32, 53), (24, 33, 42), (24, 52, 47), (28, 37, 48), (29, 44, 51), (30, 40, 53)]
private def T1 : List Cor := [(0, 7, 22), (0, 11, 41), (0, 53, 51), (0, 54, 53), (1, 17, 41), (1, 31, 17), (1, 50, 49), (2, 19, 28), (2, 25, 26), (2, 28, 12), (3, 7, 52), (3, 16, 23), (3, 27, 7), (4, 20, 29), (4, 29, 40), (4, 44, 52), (5, 23, 34), (5, 29, 30), (5, 34, 16), (6, 10, 33), (6, 11, 18), (6, 18, 53), (6, 19, 12), (6, 47, 24), (6, 52, 47), (7, 14, 35), (7, 23, 16), (7, 53, 22), (8, 15, 52), (8, 24, 33), (8, 36, 15), (9, 11, 43), (9, 38, 39), (9, 43, 41), (10, 18, 33), (10, 52, 24), (11, 51, 53), (11, 53, 41), (12, 19, 47), (13, 18, 52), (13, 28, 37), (13, 42, 18), (14, 22, 35), (14, 52, 27), (15, 20, 52), (15, 21, 46), (15, 22, 32), (15, 31, 41), (15, 32, 53), (15, 33, 24), (15, 44, 20), (16, 37, 48), (16, 44, 45), (16, 48, 28), (17, 49, 50), (18, 37, 28), (20, 30, 40), (20, 40, 53), (20, 41, 31), (21, 32, 46), (21, 52, 36), (22, 53, 54), (24, 52, 42), (25, 28, 26), (27, 52, 35), (29, 34, 30), (29, 52, 51), (33, 42, 52), (36, 52, 46), (38, 43, 39), (44, 48, 45), (44, 51, 52)]
private def nh : List (ℕ × ℕ) := [(25, 26), (29, 30), (38, 39), (44, 45), (49, 50), (51, 52), (51, 53), (53, 54)]
private def dh : List (ℕ × ℕ) := [(29, 44), (30, 53)]
private def new := nh ++ nh.map Prod.swap
private def del := dh ++ dh.map Prod.swap

private def os : ℕ → List Op
  | 0 => []
  | 1 => [(true, 50, 17, 49), (false, 31, 17, 41)]
  | 2 => [(true, 25, 28, 26), (false, 19, 28, 12)]
  | 3 => [(true, 16, 7, 23), (false, 27, 7, 52)]
  | 4 => [(true, 44, 29, 52), (false, 20, 29, 40)]
  | 5 => [(true, 29, 34, 30), (false, 23, 34, 16)]
  | 6 => [(true, 10, 18, 33), (true, 19, 47, 12), (false, 11, 18, 53), (false, 52, 47, 24)]
  | 7 => [(true, 23, 3, 16), (true, 14, 22, 35), (false, 52, 3, 27), (false, 53, 22, 0)]
  | 8 => [(true, 24, 15, 33), (false, 36, 15, 52)]
  | 9 => [(true, 38, 43, 39), (false, 11, 43, 41)]
  | 10 => [(true, 52, 33, 24), (false, 18, 33, 6)]
  | 11 => [(true, 43, 41, 9), (true, 18, 53, 6), (false, 51, 53, 0), (false, 53, 41, 0)]
  | 12 => [(true, 2, 19, 28), (false, 6, 19, 47)]
  | 13 => [(true, 28, 18, 37), (false, 42, 18, 52)]
  | 14 => [(true, 52, 35, 27), (false, 22, 35, 7)]
  | 15 => [(true, 33, 8, 24), (true, 31, 20, 41), (true, 21, 32, 46), (false, 22, 32, 53), (false, 44, 20, 52), (false, 52, 8, 36)]
  | 16 => [(true, 5, 23, 34), (true, 44, 48, 45), (false, 7, 23, 3), (false, 37, 48, 28)]
  | 17 => [(true, 49, 1, 50), (false, 41, 1, 31)]
  | 18 => [(true, 33, 6, 10), (true, 37, 13, 28), (false, 52, 13, 42), (false, 53, 6, 11)]
  | 19 => [(true, 28, 12, 2), (false, 47, 12, 6)]
  | 20 => [(true, 41, 15, 31), (true, 29, 40, 4), (false, 30, 40, 53), (false, 52, 15, 44)]
  | 21 => [(true, 52, 46, 36), (false, 32, 46, 15)]
  | 22 => [(true, 35, 7, 14), (true, 32, 53, 15), (false, 0, 7, 54), (false, 7, 53, 54)]
  | 23 => [(true, 34, 16, 5), (false, 3, 16, 7)]
  | 24 => [(true, 10, 33, 42), (true, 6, 52, 47), (false, 10, 52, 42), (false, 15, 33, 8)]
  | 25 => [(false, 28, 26, 2)]
  | 26 => [(false, 2, 25, 28)]
  | 27 => [(true, 7, 52, 3), (false, 14, 52, 35)]
  | 28 => [(true, 26, 2, 25), (true, 16, 37, 48), (false, 12, 2, 19), (false, 18, 37, 13)]
  | 29 => [(true, 52, 4, 44), (true, 52, 44, 51), (false, 34, 30, 5), (false, 40, 4, 20)]
  | 30 => [(true, 40, 53, 20), (false, 5, 29, 34)]
  | 31 => [(true, 17, 41, 1), (false, 20, 41, 15)]
  | 32 => [(true, 46, 15, 21), (false, 53, 15, 22)]
  | 33 => [(true, 24, 10, 52), (true, 42, 24, 52), (false, 6, 10, 18), (false, 8, 24, 15)]
  | 34 => [(true, 30, 5, 29), (false, 16, 5, 23)]
  | 35 => [(true, 27, 14, 52), (false, 7, 14, 22)]
  | 36 => [(true, 15, 52, 8), (false, 21, 52, 46)]
  | 37 => [(true, 48, 28, 16), (false, 13, 28, 18)]
  | 38 => [(false, 43, 39, 9)]
  | 39 => [(false, 9, 38, 43)]
  | 40 => [(true, 4, 20, 29), (false, 53, 20, 30)]
  | 41 => [(true, 9, 11, 43), (true, 1, 31, 17), (false, 0, 11, 53), (false, 15, 31, 20)]
  | 42 => [(true, 18, 52, 13), (false, 24, 52, 33)]
  | 43 => [(true, 39, 9, 38), (false, 41, 9, 11)]
  | 44 => [(true, 51, 29, 4), (true, 20, 52, 15), (false, 48, 45, 16), (false, 51, 52, 4)]
  | 45 => [(false, 16, 44, 48)]
  | 46 => [(true, 36, 21, 52), (false, 15, 21, 32)]
  | 47 => [(true, 12, 6, 19), (false, 24, 6, 52)]
  | 48 => [(true, 45, 16, 44), (false, 28, 16, 37)]
  | 49 => [(false, 1, 50, 17)]
  | 50 => [(false, 17, 49, 1)]
  | 51 => [(false, 0, 53, 11), (false, 29, 52, 44)]
  | 52 => [(true, 47, 24, 6), (true, 3, 27, 7), (true, 8, 36, 15), (true, 13, 42, 18), (true, 15, 44, 20), (false, 4, 44, 29), (false, 44, 51, 29), (false, 33, 42, 10), (false, 42, 24, 10), (false, 35, 27, 14), (false, 46, 36, 21)]
  | 53 => [(true, 6, 11, 18), (true, 15, 22, 32), (true, 20, 30, 40), (false, 0, 54, 7), (false, 54, 22, 7), (false, 41, 11, 0), (false, 11, 51, 0)]
  | 54 => [(false, 22, 53, 0)]
  | _ => []

set_option maxHeartbeats 4000000 in
theorem ck : Chk 55 (rots T0) (rots T1) new del := chk_of (by decide +kernel)

private def W : ℕ → List (ℕ × ℕ)
  | 0 => [(7, 22), (11, 41), (53, 51), (54, 53)]
  | _ => []

set_option maxHeartbeats 4000000 in
theorem fc : ∀ a < 55, fin (rots T0) (rots T1) a (RW (W a) (K0 (rots T0) (rots T1) a)) (os a) := fin_of (by decide +kernel)

set_option maxHeartbeats 4000000 in
lemma o0 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (0) (4*q+1) = 24*q+6 := by
  have h : ph q 0 (4*q+1) = 24*q+6 := by
      have h := (l17 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o1 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (0) (6*q+3) = 24*q+4 := by
  have h : ph q 0 (6*q+3) = 24*q+4 := by
      have h := (l15 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o2 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (0) (24*q+6) = 20*q+3 := by
  have h : ph q 0 (24*q+6) = 20*q+3 := by
      have h := (l17 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o3 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (0) (24*q+7) = 12*q+3 := by
  have h : ph q 0 (24*q+7) = 12*q+3 := by
      have h := (l18 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o4 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (1) (10*q) = 24*q-1 := by
  have h : ph q 0 (10*q-1) = 24*q-2 := by
      have h := (l3 q (by omega) (0) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o5 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (1) (16*q+3) = 20*q+3 := by
  have h : ph q 0 (16*q+2) = 20*q+2 := by
      have h := (l9 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o6 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (1) (24*q) = 10*q := by
  have h : ph q 0 (24*q-1) = 10*q-1 := by
      have h := (l2 q (by omega) (0) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o7 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (2) (10*q+5) = 6*q+5 := by
  have h : ph q 0 (10*q+3) = 6*q+3 := by
      have h := (l8 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o8 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (2) (14*q+1) = 14*q+7 := by
  have h : ph q 0 (14*q-1) = 14*q+5 := by
      have h := (l3 q (by omega) (0) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o9 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (2) (14*q+7) = 14*q+2 := by
  have h : ph q 0 (14*q+5) = 14*q := by
      have h := (l2 q (by omega) (0) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o10 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (3) (4*q+1) = 12*q+4 := by
  have h : ph q 0 (4*q-2) = 12*q+1 := by
      have h := (l3 q (by omega) (2*q-4) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o11 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (3) (8*q+4) = 4*q+1 := by
  have h : ph q 0 (8*q+1) = 4*q-2 := by
      have h := (l1 q (by omega) (2*q-4) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o12 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (3) (14*q+4) = 24*q+5 := by
  have h : ph q 0 (14*q+1) = 24*q+5 := by
      have h := (l16 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o13 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (2*q-1) (12*q) = 20*q+2 := by
  have h : ph q 0 (10*q+1) = 18*q+3 := by
      have h := (l13 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o14 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (2*q-1) (16*q) = 24*q+5 := by
  have h : ph q 0 (14*q+1) = 24*q+5 := by
      have h := (l16 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o15 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (2*q-1) (22*q+3) = 16*q := by
  have h : ph q 0 (20*q+4) = 14*q+1 := by
      have h := (l8 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o16 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (2*q+1) (12*q+4) = 8*q+4 := by
  have h : ph q 0 (10*q+3) = 6*q+3 := by
      have h := (l8 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o17 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (2*q+1) (16*q) = 16*q+6 := by
  have h : ph q 0 (14*q-1) = 14*q+5 := by
      have h := (l3 q (by omega) (0) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o18 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (2*q+1) (16*q+6) = 16*q+1 := by
  have h : ph q 0 (14*q+5) = 14*q := by
      have h := (l2 q (by omega) (0) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o19 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (2*q+2) (6*q+2) = 10*q+4 := by
  have h : ph q 0 (4*q) = 8*q+2 := by
      have h := (l9 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o20 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (2*q+2) (6*q+3) = 24*q+6 := by
  have h : ph q 0 (4*q+1) = 24*q+6 := by
      have h := (l17 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o21 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (2*q+2) (10*q+4) = 16*q+5 := by
  have h : ph q 0 (8*q+2) = 14*q+3 := by
      have h := (l13 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o22 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (2*q+2) (10*q+5) = 22*q+8 := by
  have h : ph q 0 (8*q+3) = 20*q+6 := by
      have h := (l3 q (by omega) (2*q-4) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o23 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (2*q+2) (22*q+8) = 6*q+5 := by
  have h : ph q 0 (20*q+6) = 4*q+3 := by
      have h := (l1 q (by omega) (2*q-4) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o24 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (2*q+2) (24*q+5) = 12*q+5 := by
  have h : ph q 0 (24*q+5) = 10*q+3 := by
      have h := (l16 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o25 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (4*q+1) (8*q+1) = 12*q+3 := by
  have h : ph q 0 (4*q) = 8*q+2 := by
      have h := (l9 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o26 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (4*q+1) (12*q+3) = 18*q+4 := by
  have h : ph q 0 (8*q+2) = 14*q+3 := by
      have h := (l13 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o27 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (4*q+1) (24*q+5) = 14*q+4 := by
  have h : ph q 0 (24*q+5) = 10*q+3 := by
      have h := (l16 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o28 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (4*q+4) (8*q+2) = 16*q+5 := by
  have h : ph q 0 (4*q-2) = 12*q+1 := by
      have h := (l3 q (by omega) (2*q-4) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o29 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (4*q+4) (12*q+5) = 8*q+2 := by
  have h : ph q 0 (8*q+1) = 4*q-2 := by
      have h := (l1 q (by omega) (2*q-4) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o30 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (4*q+4) (18*q+5) = 24*q+5 := by
  have h : ph q 0 (14*q+1) = 24*q+5 := by
      have h := (l16 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o31 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (6*q-1) (6*q+3) = 20*q+3 := by
  have h : ph q 0 (4) = 14*q+4 := by
      have h := (l4 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o32 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (6*q-1) (20*q-6) = 20*q+8 := by
  have h : ph q 0 (14*q-5) = 14*q+9 := by
      have h := (l3 q (by omega) (4) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o33 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (6*q-1) (20*q+8) = 20*q-5 := by
  have h : ph q 0 (14*q+9) = 14*q-4 := by
      have h := (l2 q (by omega) (4) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o34 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (6*q+2) (16*q+5) = 12*q+5 := by
  have h : ph q 0 (10*q+3) = 6*q+3 := by
      have h := (l8 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o35 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (6*q+2) (24*q+5) = 16*q+5 := by
  have h : ph q 0 (24*q+5) = 10*q+3 := by
      have h := (l16 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o36 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (6*q+3) (10*q+4) = 24*q+6 := by
  have h : ph q 0 (4*q+1) = 24*q+6 := by
      have h := (l17 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o37 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (6*q+3) (20*q+8) = 20*q+3 := by
  have h : ph q 0 (14*q+5) = 14*q := by
      have h := (l2 q (by omega) (0) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o38 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (6*q+5) (10*q+5) = 14*q+7 := by
  have h : ph q 0 (4*q) = 8*q+2 := by
      have h := (l9 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o39 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (6*q+6) (10*q+4) = 18*q+7 := by
  have h : ph q 0 (4*q-2) = 12*q+1 := by
      have h := (l3 q (by omega) (2*q-4) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o40 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (6*q+6) (14*q+7) = 10*q+4 := by
  have h : ph q 0 (8*q+1) = 4*q-2 := by
      have h := (l1 q (by omega) (2*q-4) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o41 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (6*q+6) (20*q+7) = 24*q+5 := by
  have h : ph q 0 (14*q+1) = 24*q+5 := by
      have h := (l16 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o42 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (8*q+1) (18*q+4) = 14*q+4 := by
  have h : ph q 0 (10*q+3) = 6*q+3 := by
      have h := (l8 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o43 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (8*q+1) (24*q+5) = 18*q+4 := by
  have h : ph q 0 (24*q+5) = 10*q+3 := by
      have h := (l16 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o44 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (8*q+2) (12*q) = 20*q+3 := by
  have h : ph q 0 (4*q-2) = 12*q+1 := by
      have h := (l3 q (by omega) (2*q-4) (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o45 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (8*q+2) (12*q+2) = 16*q+4 := by
  have h : ph q 0 (4*q) = 8*q+2 := by
      have h := (l9 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o46 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (8*q+2) (12*q+3) = 24*q+6 := by
  have h : ph q 0 (4*q+1) = 24*q+6 := by
      have h := (l17 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o47 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (8*q+2) (16*q+3) = 12*q := by
  have h : ph q 0 (8*q+1) = 4*q-2 := by
      have h := (l1 q (by omega) (2*q-4) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o48 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (8*q+2) (16*q+4) = 22*q+5 := by
  have h : ph q 0 (8*q+2) = 14*q+3 := by
      have h := (l13 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o49 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (8*q+2) (22*q+3) = 24*q+5 := by
  have h : ph q 0 (14*q+1) = 24*q+5 := by
      have h := (l16 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o50 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (8*q+2) (24*q+5) = 18*q+5 := by
  have h : ph q 0 (24*q+5) = 10*q+3 := by
      have h := (l16 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o51 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (8*q+4) (12*q+4) = 16*q+6 := by
  have h : ph q 0 (4*q) = 8*q+2 := by
      have h := (l9 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o52 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (8*q+4) (18*q+7) = 14*q+7 := by
  have h : ph q 0 (10*q+3) = 6*q+3 := by
      have h := (l8 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o53 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (8*q+4) (22*q+3) = 22*q+9 := by
  have h : ph q 0 (14*q-1) = 14*q+5 := by
      have h := (l3 q (by omega) (0) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o54 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (8*q+4) (22*q+9) = 22*q+4 := by
  have h : ph q 0 (14*q+5) = 14*q := by
      have h := (l2 q (by omega) (0) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o55 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (10*q) (20*q+3) = 16*q+3 := by
  have h : ph q 0 (10*q+3) = 6*q+3 := by
      have h := (l8 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o56 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (10*q+4) (24*q+5) = 20*q+7 := by
  have h : ph q 0 (24*q+5) = 10*q+3 := by
      have h := (l16 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o57 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (12*q) (16*q) = 20*q+2 := by
  have h : ph q 0 (4*q) = 8*q+2 := by
      have h := (l9 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o58 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (12*q) (16*q+1) = 24*q+6 := by
  have h : ph q 0 (4*q+1) = 24*q+6 := by
      have h := (l17 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o59 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (12*q) (24*q+5) = 22*q+3 := by
  have h : ph q 0 (24*q+5) = 10*q+3 := by
      have h := (l16 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o60 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (12*q+2) (22*q+5) = 18*q+5 := by
  have h : ph q 0 (10*q+3) = 6*q+3 := by
      have h := (l8 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o61 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (12*q+2) (24*q+5) = 22*q+5 := by
  have h : ph q 0 (24*q+5) = 10*q+3 := by
      have h := (l16 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o62 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (12*q+3) (16*q+4) = 24*q+6 := by
  have h : ph q 0 (4*q+1) = 24*q+6 := by
      have h := (l17 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o63 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (12*q+5) (16*q+5) = 20*q+7 := by
  have h : ph q 0 (4*q) = 8*q+2 := by
      have h := (l9 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o64 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (12*q+5) (24*q+5) = 22*q+8 := by
  have h : ph q 0 (24*q+5) = 10*q+3 := by
      have h := (l16 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o65 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (14*q+7) (18*q+7) = 22*q+9 := by
  have h : ph q 0 (4*q) = 8*q+2 := by
      have h := (l9 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o66 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (16*q) (22*q+3) = 24*q+4 := by
  have h : ph q 0 (6*q+3) = 24*q+4 := by
      have h := (l15 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
lemma o67 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : fB (24*q+4) (ph q) (D q) (16*q+1) (20*q+2) = 24*q+6 := by
  have h : ph q 0 (4*q+1) = 24*q+6 := by
      have h := (l17 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem hold (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+4) (ph q) (D q)) : ∀ t ∈ T0, fB (24*q+4) (ph q) (D q) (L q t.1) (L q t.2.1) = L q t.2.2 :=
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
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem hnew (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ new, ¬ GB (24*q+4) (L q p.1) (L q p.2) := nGB2 <|
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+4) (14*q+1) (14*q+2) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+4) (16*q) (16*q+1) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+4) (20*q-6) (20*q-5) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+4) (22*q+3) (22*q+4) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+4) (24*q-1) (24*q) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+4) (24*q+4) (24*q+5) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+4) (24*q+4) (24*q+6) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+4) (24*q+6) (24*q+7) by unfold GB; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem hL (q : ℕ) (hq : 7 ≤ q) : ∀ i, i + 1 < 55 → L q i < L q (i+1) := by
  intro i hi
  have : i < 54 := by omega
  interval_cases i
  · show 0 < 1; omega
  · show 1 < 2; omega
  · show 2 < 3; omega
  · show 3 < 2*q-1; omega
  · show 2*q-1 < 2*q+1; omega
  · show 2*q+1 < 2*q+2; omega
  · show 2*q+2 < 4*q+1; omega
  · show 4*q+1 < 4*q+4; omega
  · show 4*q+4 < 6*q-1; omega
  · show 6*q-1 < 6*q+2; omega
  · show 6*q+2 < 6*q+3; omega
  · show 6*q+3 < 6*q+5; omega
  · show 6*q+5 < 6*q+6; omega
  · show 6*q+6 < 8*q+1; omega
  · show 8*q+1 < 8*q+2; omega
  · show 8*q+2 < 8*q+4; omega
  · show 8*q+4 < 10*q; omega
  · show 10*q < 10*q+4; omega
  · show 10*q+4 < 10*q+5; omega
  · show 10*q+5 < 12*q; omega
  · show 12*q < 12*q+2; omega
  · show 12*q+2 < 12*q+3; omega
  · show 12*q+3 < 12*q+4; omega
  · show 12*q+4 < 12*q+5; omega
  · show 12*q+5 < 14*q+1; omega
  · show 14*q+1 < 14*q+2; omega
  · show 14*q+2 < 14*q+4; omega
  · show 14*q+4 < 14*q+7; omega
  · show 14*q+7 < 16*q; omega
  · show 16*q < 16*q+1; omega
  · show 16*q+1 < 16*q+3; omega
  · show 16*q+3 < 16*q+4; omega
  · show 16*q+4 < 16*q+5; omega
  · show 16*q+5 < 16*q+6; omega
  · show 16*q+6 < 18*q+4; omega
  · show 18*q+4 < 18*q+5; omega
  · show 18*q+5 < 18*q+7; omega
  · show 18*q+7 < 20*q-6; omega
  · show 20*q-6 < 20*q-5; omega
  · show 20*q-5 < 20*q+2; omega
  · show 20*q+2 < 20*q+3; omega
  · show 20*q+3 < 20*q+7; omega
  · show 20*q+7 < 20*q+8; omega
  · show 20*q+8 < 22*q+3; omega
  · show 22*q+3 < 22*q+4; omega
  · show 22*q+4 < 22*q+5; omega
  · show 22*q+5 < 22*q+8; omega
  · show 22*q+8 < 22*q+9; omega
  · show 22*q+9 < 24*q-1; omega
  · show 24*q-1 < 24*q; omega
  · show 24*q < 24*q+4; omega
  · show 24*q+4 < 24*q+5; omega
  · show 24*q+5 < 24*q+6; omega
  · show 24*q+6 < 24*q+7; omega

private def pos (q x : ℕ) : ℕ :=
  if 22*q+4 ≤ x ∧ x ≤ 24*q-1 then 0 + (x - (22*q+4))
  else if 0 ≤ x ∧ x ≤ 14*q+1 then 2*q-4 + (14*q+1 - x)
  else if 24*q ≤ x ∧ x ≤ 24*q+3 then 16*q-2 + (24*q+3 - x)
  else if 16*q+1 ≤ x ∧ x ≤ 20*q-6 then 16*q+2 + (20*q-6 - x)
  else if x = 24*q+6 then 20*q-4
  else if x = 24*q+5 then 20*q-3
  else if x = 24*q+7 then 20*q-2
  else if x = 24*q+4 then 20*q-1
  else if 14*q+2 ≤ x ∧ x ≤ 16*q then 20*q + (x - (14*q+2))
  else if 20*q-5 ≤ x ∧ x ≤ 22*q+3 then 22*q-1 + (22*q+3 - x)
  else x

/-- The vertex at the place `k` along the paths. -/
private def P (q k : ℕ) : ℕ :=
  if k < 2*q-4 then 22*q+4 + (k - (0))
  else if k < 16*q-2 then 14*q+1 - (k - (2*q-4))
  else if k < 16*q+2 then 24*q+3 - (k - (16*q-2))
  else if k < 20*q-4 then 20*q-6 - (k - (16*q+2))
  else if k < 20*q-3 then 24*q+6
  else if k < 20*q-2 then 24*q+5
  else if k < 20*q-1 then 24*q+7
  else if k < 20*q then 24*q+4
  else if k < 22*q-1 then 14*q+2 + (k - (20*q))
  else if k < 24*q+8 then 22*q+3 - (k - (22*q-1))
  else k

set_option maxHeartbeats 4000000 in
lemma pe0 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 22*q+4 ≤ x ∧ x ≤ 24*q-1) : pos q x = 0 + (x - (22*q+4)) := by
  unfold pos
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe0 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 0 ≤ k ∧ k < 2*q-4) : P q k = 22*q+4 + (k - (0)) := by
  unfold P
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe1 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 0 ≤ x ∧ x ≤ 14*q+1) : pos q x = 2*q-4 + (14*q+1 - x) := by
  unfold pos
  iterate 1 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe1 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 2*q-4 ≤ k ∧ k < 16*q-2) : P q k = 14*q+1 - (k - (2*q-4)) := by
  unfold P
  iterate 1 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe2 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 24*q ≤ x ∧ x ≤ 24*q+3) : pos q x = 16*q-2 + (24*q+3 - x) := by
  unfold pos
  iterate 2 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe2 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 16*q-2 ≤ k ∧ k < 16*q+2) : P q k = 24*q+3 - (k - (16*q-2)) := by
  unfold P
  iterate 2 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe3 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 16*q+1 ≤ x ∧ x ≤ 20*q-6) : pos q x = 16*q+2 + (20*q-6 - x) := by
  unfold pos
  iterate 3 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe3 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 16*q+2 ≤ k ∧ k < 20*q-4) : P q k = 20*q-6 - (k - (16*q+2)) := by
  unfold P
  iterate 3 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe4 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+6) : pos q x = 20*q-4 := by
  unfold pos
  iterate 4 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe4 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 20*q-4 ≤ k ∧ k < 20*q-3) : P q k = 24*q+6 := by
  unfold P
  iterate 4 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe5 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+5) : pos q x = 20*q-3 := by
  unfold pos
  iterate 5 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe5 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 20*q-3 ≤ k ∧ k < 20*q-2) : P q k = 24*q+5 := by
  unfold P
  iterate 5 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe6 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+7) : pos q x = 20*q-2 := by
  unfold pos
  iterate 6 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe6 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 20*q-2 ≤ k ∧ k < 20*q-1) : P q k = 24*q+7 := by
  unfold P
  iterate 6 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe7 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+4) : pos q x = 20*q-1 := by
  unfold pos
  iterate 7 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe7 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 20*q-1 ≤ k ∧ k < 20*q) : P q k = 24*q+4 := by
  unfold P
  iterate 7 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe8 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 14*q+2 ≤ x ∧ x ≤ 16*q) : pos q x = 20*q + (x - (14*q+2)) := by
  unfold pos
  iterate 8 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe8 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 20*q ≤ k ∧ k < 22*q-1) : P q k = 14*q+2 + (k - (20*q)) := by
  unfold P
  iterate 8 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma pe9 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 20*q-5 ≤ x ∧ x ≤ 22*q+3) : pos q x = 22*q-1 + (22*q+3 - x) := by
  unfold pos
  iterate 9 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma Pe9 (q : ℕ) (hq : 7 ≤ q) (k : ℕ) (h : 22*q-1 ≤ k ∧ k < 24*q+8) : P q k = 22*q+3 - (k - (22*q-1)) := by
  unfold P
  iterate 9 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

set_option maxHeartbeats 4000000 in
lemma posP (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (hx : x < 24*q+8) : pos q x < 24*q+8 ∧ P q (pos q x) = x := by
  rcases (show (22*q+4 ≤ x ∧ x ≤ 24*q-1) ∨ (0 ≤ x ∧ x ≤ 14*q+1) ∨ (24*q ≤ x ∧ x ≤ 24*q+3) ∨ (16*q+1 ≤ x ∧ x ≤ 20*q-6) ∨ (x = 24*q+6) ∨ (x = 24*q+5) ∨ (x = 24*q+7) ∨ (x = 24*q+4) ∨ (14*q+2 ≤ x ∧ x ≤ 16*q) ∨ (20*q-5 ≤ x ∧ x ≤ 22*q+3) by omega) with h | h | h | h | h | h | h | h | h | h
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

private def J (q : ℕ) : List (ℕ × ℕ) := [(0, 24*q+3), (16*q+1, 24*q+6), (24*q+6, 24*q+5), (24*q+5, 24*q+7), (24*q+7, 24*q+4), (16*q, 22*q+3)]

set_option maxHeartbeats 4000000 in
lemma hN (q : ℕ) (hq : 7 ≤ q) : ∀ k, k+1 < 24*q+8 → k ≠ 2*q-5 → k ≠ 16*q+1 → k ≠ 20*q-1 →
    P q (k+1) = P q k + 1 ∧ P q k + 1 < 24*q+4 ∨ P q k = P q (k+1) + 1 ∧ P q k < 24*q+4 ∨ (P q k, P q (k+1)) ∈ J q := by
  intro k h1 h2 h3 h4
  rcases (show (0 ≤ k ∧ k+1 < 2*q-4) ∨ (2*q-4 ≤ k ∧ k+1 < 16*q-2) ∨ (16*q-2 ≤ k ∧ k+1 < 16*q+2) ∨ (16*q+2 ≤ k ∧ k+1 < 20*q-4) ∨ (20*q ≤ k ∧ k+1 < 22*q-1) ∨ (22*q-1 ≤ k ∧ k+1 < 24*q+8) ∨ k+1 = 16*q-2 ∨ k+1 = 20*q-4 ∨ k+1 = 20*q-3 ∨ k+1 = 20*q-2 ∨ k+1 = 20*q-1 ∨ k+1 = 22*q-1 by omega) with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [Pe0 q hq k (by omega), Pe0 q hq (k+1) (by omega)]; left; omega
  · rw [Pe1 q hq k (by omega), Pe1 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe2 q hq k (by omega), Pe2 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe3 q hq k (by omega), Pe3 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe8 q hq k (by omega), Pe8 q hq (k+1) (by omega)]; left; omega
  · rw [Pe9 q hq k (by omega), Pe9 q hq (k+1) (by omega)]; right; left; omega
  · rw [(Pe1 q hq k (by omega)).trans (show _ = 0 by omega), (Pe2 q hq (k+1) (by omega)).trans (show _ = 24*q+3 by omega)]; right; right; exact .head _
  · rw [(Pe3 q hq k (by omega)).trans (show _ = 16*q+1 by omega), (Pe4 q hq (k+1) (by omega)).trans (show _ = 24*q+6 by omega)]; right; right; exact .tail _ (.head _)
  · rw [(Pe4 q hq k (by omega)).trans (show _ = 24*q+6 by omega), (Pe5 q hq (k+1) (by omega)).trans (show _ = 24*q+5 by omega)]; right; right; exact .tail _ (.tail _ (.head _))
  · rw [(Pe5 q hq k (by omega)).trans (show _ = 24*q+5 by omega), (Pe6 q hq (k+1) (by omega)).trans (show _ = 24*q+7 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.head _)))
  · rw [(Pe6 q hq k (by omega)).trans (show _ = 24*q+7 by omega), (Pe7 q hq (k+1) (by omega)).trans (show _ = 24*q+4 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · rw [(Pe8 q hq k (by omega)).trans (show _ = 16*q by omega), (Pe9 q hq (k+1) (by omega)).trans (show _ = 22*q+3 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

set_option maxHeartbeats 4000000 in
lemma hJ (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ J q, GB (24*q+4) p.1 p.2 → Pr (L q) dh p.1 p.2 :=
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (24*q+4) (0) (24*q+3) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun _ => ⟨(30, 53), by decide, Or.inl ⟨show 16*q+1 = 16*q+1 by omega, show 24*q+6 = 24*q+6 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (24*q+4) (24*q+6) (24*q+5) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (24*q+4) (24*q+5) (24*q+7) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (24*q+4) (24*q+7) (24*q+4) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun _ => ⟨(29, 44), by decide, Or.inl ⟨show 16*q = 16*q by omega, show 22*q+3 = 22*q+3 by omega⟩⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
lemma h1 (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ nh, Br (2*q-5) (16*q+1) (20*q-1) (pos q (L q p.1)) (pos q (L q p.2)) :=
  List.forall_mem_cons.2 ⟨show Br (2*q-5) (16*q+1) (20*q-1) (pos q (14*q+1)) (pos q (14*q+2)) by rw [pe1 q hq (14*q+1) (by omega), pe8 q hq (14*q+2) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (2*q-5) (16*q+1) (20*q-1) (pos q (16*q)) (pos q (16*q+1)) by rw [pe8 q hq (16*q) (by omega), pe3 q hq (16*q+1) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (2*q-5) (16*q+1) (20*q-1) (pos q (20*q-6)) (pos q (20*q-5)) by rw [pe3 q hq (20*q-6) (by omega), pe9 q hq (20*q-5) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (2*q-5) (16*q+1) (20*q-1) (pos q (22*q+3)) (pos q (22*q+4)) by rw [pe9 q hq (22*q+3) (by omega), pe0 q hq (22*q+4) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (2*q-5) (16*q+1) (20*q-1) (pos q (24*q-1)) (pos q (24*q)) by rw [pe0 q hq (24*q-1) (by omega), pe2 q hq (24*q) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (2*q-5) (16*q+1) (20*q-1) (pos q (24*q+4)) (pos q (24*q+5)) by rw [pe7 q hq (24*q+4) (by omega), pe5 q hq (24*q+5) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (2*q-5) (16*q+1) (20*q-1) (pos q (24*q+4)) (pos q (24*q+6)) by rw [pe7 q hq (24*q+4) (by omega), pe4 q hq (24*q+6) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (2*q-5) (16*q+1) (20*q-1) (pos q (24*q+6)) (pos q (24*q+7)) by rw [pe4 q hq (24*q+6) (by omega), pe6 q hq (24*q+7) (by omega)]; unfold Br; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
lemma h0 (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ dh, ¬ Br (2*q-5) (16*q+1) (20*q-1) (pos q (L q p.1)) (pos q (L q p.2)) :=
  List.forall_mem_cons.2 ⟨show ¬ Br (2*q-5) (16*q+1) (20*q-1) (pos q (16*q)) (pos q (22*q+3)) by rw [pe8 q hq (16*q) (by omega), pe9 q hq (22*q+3) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (2*q-5) (16*q+1) (20*q-1) (pos q (16*q+1)) (pos q (24*q+6)) by rw [pe3 q hq (16*q+1) (by omega), pe4 q hq (24*q+6) (by omega)]; unfold Br; omega,
  List.forall_mem_nil _⟩⟩

set_option maxHeartbeats 4000000 in
lemma hR (q : ℕ) (hq : 7 ≤ q) : ∀ v, v+1 < 24*q+4 → ¬ Br (2*q-5) (16*q+1) (20*q-1) (pos q v) (pos q (v+1)) ∨ Pr (L q) nh v (v+1) := by
  intro v hv
  rcases (show (0 ≤ v ∧ v < 14*q+1) ∨ v = 14*q+1 ∨ (14*q+2 ≤ v ∧ v < 16*q) ∨ v = 16*q ∨ (16*q+1 ≤ v ∧ v < 20*q-6) ∨ v = 20*q-6 ∨ (20*q-5 ≤ v ∧ v < 22*q+3) ∨ v = 22*q+3 ∨ (22*q+4 ≤ v ∧ v < 24*q-1) ∨ v = 24*q-1 ∨ (24*q ≤ v ∧ v < 24*q+3) by omega) with h | h | h | h | h | h | h | h | h | h | h
  · left; rw [pe1 q hq v (by omega), pe1 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(25, 26), by decide, Or.inl ⟨show 14*q+1 = 14*q+1 by omega, show 14*q+1+1 = 14*q+2 by omega⟩⟩
  · left; rw [pe8 q hq v (by omega), pe8 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(29, 30), by decide, Or.inl ⟨show 16*q = 16*q by omega, show 16*q+1 = 16*q+1 by omega⟩⟩
  · left; rw [pe3 q hq v (by omega), pe3 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(38, 39), by decide, Or.inl ⟨show 20*q-6 = 20*q-6 by omega, show 20*q-6+1 = 20*q-5 by omega⟩⟩
  · left; rw [pe9 q hq v (by omega), pe9 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(44, 45), by decide, Or.inl ⟨show 22*q+3 = 22*q+3 by omega, show 22*q+3+1 = 22*q+4 by omega⟩⟩
  · left; rw [pe0 q hq v (by omega), pe0 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(49, 50), by decide, Or.inl ⟨show 24*q-1 = 24*q-1 by omega, show 24*q-1+1 = 24*q by omega⟩⟩
  · left; rw [pe2 q hq v (by omega), pe2 q hq (v+1) (by omega)]; unfold Br; omega

set_option maxHeartbeats 4000000 in
lemma hX (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ Xs (24*q+4), ¬ Br (2*q-5) (16*q+1) (20*q-1) (pos q p.1) (pos q p.2) ∨ Pr (L q) nh p.1 p.2 :=
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (2*q-5) (16*q+1) (20*q-1) (pos q (0)) (pos q (24*q+3)) by rw [pe1 q hq (0) (by omega), pe2 q hq (24*q+3) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(51, 52), by decide, Or.inl ⟨show 24*q+4 = 24*q+4 by omega, show 24*q+5 = 24*q+5 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(51, 53), by decide, Or.inl ⟨show 24*q+4 = 24*q+4 by omega, show 24*q+6 = 24*q+6 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (2*q-5) (16*q+1) (20*q-1) (pos q (24*q+4)) (pos q (24*q+7)) by rw [pe7 q hq (24*q+4) (by omega), pe6 q hq (24*q+7) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (2*q-5) (16*q+1) (20*q-1) (pos q (24*q+5)) (pos q (24*q+6)) by rw [pe5 q hq (24*q+5) (by omega), pe4 q hq (24*q+6) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (2*q-5) (16*q+1) (20*q-1) (pos q (24*q+5)) (pos q (24*q+7)) by rw [pe5 q hq (24*q+5) (by omega), pe6 q hq (24*q+7) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(53, 54), by decide, Or.inl ⟨show 24*q+6 = 24*q+6 by omega, show 24*q+7 = 24*q+7 by omega⟩⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
lemma pos_inj (q : ℕ) (hq : 7 ≤ q) : ∀ v < 24*q+8, ∀ u < 24*q+8, pos q v = pos q u → v = u := by
  intro v hv u hu e
  rw [← (posP q hq v hv).2, e, (posP q hq u hu).2]

set_option maxHeartbeats 4000000 in
lemma x0_7 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+4) (L q 0) (L q 7) = 4*q+1 := by
  show xc (24*q+4) (0) (4*q+1) = _
  unfold xc df; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma x0_11 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+4) (L q 0) (L q 11) = 6*q+3 := by
  show xc (24*q+4) (0) (6*q+3) = _
  unfold xc df; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma x0_22 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+4) (L q 0) (L q 22) = 12*q+3 := by
  show xc (24*q+4) (0) (12*q+3) = _
  unfold xc df; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma x0_41 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+4) (L q 0) (L q 41) = 20*q+3 := by
  show xc (24*q+4) (0) (20*q+3) = _
  unfold xc df; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma x0_51 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+4) (L q 0) (L q 51) = 24*q+4 := by
  show xc (24*q+4) (0) (24*q+4) = _
  unfold xc df; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma x0_53 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+4) (L q 0) (L q 53) = 24*q+6 := by
  show xc (24*q+4) (0) (24*q+6) = _
  unfold xc df; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma x0_54 (q : ℕ) (hq : 7 ≤ q) : xc (24*q+4) (L q 0) (L q 54) = 24*q+7 := by
  show xc (24*q+4) (0) (24*q+7) = _
  unfold xc df; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem result (q : ℕ) (hq : 7 ≤ q) : ∃ τ : Fin (24*q+4+4) → Perm (Fin (24*q+4+4)),
    TriRot (fun i j => Br (2*q-5) (16*q+1) (20*q-1) i.val j.val) τ := by
  have B := bas q hq
  refine asm B 55 (L q) (by omega) (hL q hq) (show 24*q+7 < 24*q+4 + 4 by omega) T0 T1 new del ck (hold q hq B) (hnew q hq)
    W ?_ os fc (pos q) (fun v hv => (posP q hq v hv).1) (pos_inj q hq) _ _ _
    (adj_of (L q) (pos q) (P q) nh dh (J q) (Xs (24*q+4)) (by omega) (fun v hv => (posP q hq v hv).1) (fun v hv => (posP q hq v hv).2) (hN q hq) (hJ q hq) (h1 q hq) (h0 q hq)
      (hR q hq) (hX q hq) (.head _) (Xs2 _))
  intro a ha
  by_cases c0 : a = 0
  · subst c0; right
    refine ⟨show 0 < 24*q+4 by omega, by decide +kernel, 2, by unfold dom; omega, (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (24*q+4) (L q 0) (L q 7) by rw [x0_7 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (24*q+4) (L q 0) (L q 11) by rw [x0_11 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (24*q+4) (L q 0) (L q 53) by rw [x0_53 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (24*q+4) (L q 0) (L q 54) by rw [x0_54 q hq]; omega), List.forall_mem_nil _⟩)⟩)⟩)⟩), ?_⟩
    intro R hR st al
    refine connH0 q hq R hR ?_ ?_ ?_ ?_ ?_
    · intro x hx n0 n1 n2 n3
      have h := st x hx (List.forall_mem_cons.2 ⟨(show x ≠ xc (24*q+4) (L q 0) (L q 7) by rw [x0_7 q hq]; exact n0), (List.forall_mem_cons.2 ⟨(show x ≠ xc (24*q+4) (L q 0) (L q 11) by rw [x0_11 q hq]; exact n1), (List.forall_mem_cons.2 ⟨(show x ≠ xc (24*q+4) (L q 0) (L q 53) by rw [x0_53 q hq]; exact n2), (List.forall_mem_cons.2 ⟨(show x ≠ xc (24*q+4) (L q 0) (L q 54) by rw [x0_54 q hq]; exact n3), List.forall_mem_nil _⟩)⟩)⟩)⟩)
      rw [show L q 0 % 1 = 0 from (show (0) % 1 = 0 by omega)] at h
      exact h
    · have h : R (xc (24*q+4) (L q 0) (L q 7)) (xc (24*q+4) (L q 0) (L q 22)) := al (7, 22) (by decide)
      rw [x0_7 q hq, x0_22 q hq] at h; exact h
    · have h : R (xc (24*q+4) (L q 0) (L q 11)) (xc (24*q+4) (L q 0) (L q 41)) := al (11, 41) (by decide)
      rw [x0_11 q hq, x0_41 q hq] at h; exact h
    · have h : R (xc (24*q+4) (L q 0) (L q 53)) (xc (24*q+4) (L q 0) (L q 51)) := al (53, 51) (by decide)
      rw [x0_53 q hq, x0_51 q hq] at h; exact h
    · have h : R (xc (24*q+4) (L q 0) (L q 54)) (xc (24*q+4) (L q 0) (L q 53)) := al (54, 53) (by decide)
      rw [x0_54 q hq, x0_53 q hq] at h; exact h
  · skip
    left; exact (show ∀ a < 55, a ≠ 0 → W a = [] by decide) a ha c0

end C1.S1
end

section
open Equiv
namespace C7

lemma Br_symm {b1 b2 b3 v u : ℕ} (h : Br b1 b2 b3 v u) : Br b1 b2 b3 u v := by unfold Br at *; omega

private def nxt {n : ℕ} (l : List (Fin n)) (u : Fin n) : Fin n := l.getD ((l.idxOf u + 1) % l.length) u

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
private def ix (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => bif Nat.beq a k then 0 else ix k l + 1
private def nodB : List ℕ → Bool
  | [] => true
  | a :: l => l.all (fun b => !Nat.beq a b) && nodB l
private def adB (b1 b2 b3 v u : ℕ) : Bool := !Nat.beq v u && ((!Nat.beq (v+1) u || (Nat.beq v b1 || (Nat.beq v b2 || Nat.beq v b3))) && (!Nat.beq (u+1) v || (Nat.beq u b1 || (Nat.beq u b2 || Nat.beq u b3))))
private def nxN (l : List ℕ) (k : ℕ) : ℕ := l.getD ((ix k l + 1) % l.length) k
private def rowOK (n b1 b2 b3 : ℕ) (d : List (List ℕ)) (v : ℕ) : Bool :=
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
private def dig (R u : ℕ) : ℕ := Nat.mod (Nat.shiftRight R (Nat.mul 8 u)) 256
/-- Row `w`; `G` holds the rows in groups of 16. -/
private def gr (G : List ℕ) (w : ℕ) : ℕ := Nat.mod (Nat.shiftRight (List.rec (fun _ => 0) (fun a _ ih k => Nat.rec a (fun k _ => ih k) k) G (Nat.div w 16)) (Nat.mul 2048 (Nat.mod w 16))) (Nat.pow 2 2048)
/-- The neighbours of `v` as a set of bits, and their number. -/
private def nb (n b1 b2 b3 v : ℕ) : ℕ := (2^n-1) ^^^ ((1 <<< v) ^^^ ((bif Nat.beq v b1 || (Nat.beq v b2 || (Nat.beq v b3 || Nat.ble n (v+1))) then 0 else 1 <<< (v+1)) ^^^
  (bif Nat.beq v 0 || (Nat.beq v (b1+1) || (Nat.beq v (b2+1) || Nat.beq v (b3+1))) then 0 else 1 <<< (v-1))))
private def dn (n b1 b2 b3 v : ℕ) : ℕ := n - 1 - (bif Nat.beq v b1 || (Nat.beq v b2 || (Nat.beq v b3 || Nat.ble n (v+1))) then 0 else 1) -
  (bif Nat.beq v 0 || (Nat.beq v (b1+1) || (Nat.beq v (b2+1) || Nat.beq v (b3+1))) then 0 else 1)
private def go (G : List ℕ) (R v s M k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun u a => Nat.beq u s && Nat.beq a M) (fun _ ih u a => Nat.beq (Nat.mod (Nat.shiftRight a u) 2) 0 && fc (dig R u) fun w =>
      Nat.beq (dig (gr G w) v) u && fc (Nat.lor a (Nat.shiftLeft 1 u)) fun a' => ih w a') k
private def rowF (n b1 b2 b3 : ℕ) (G : List ℕ) (v : ℕ) : Bool :=
  fc (dn n b1 b2 b3 v) fun d => fc (gr G v) fun R => fc ((v+2)%n) fun s => fc (nb n b1 b2 b3 v) fun M =>
    Nat.ble 2 d && go G R v s M d s 0
private def walk (R : ℕ) : ℕ → ℕ → List ℕ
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
private def arcL : List (ℕ × ℕ × Bool) → List ℕ
  | [] => []
  | (a, k, b) :: l => (List.range k).map (fun i => bif b then a + i else a - i) ++ arcL l
private def rot3 : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | [] => []
  | (a, b, c) :: l => (a, b, c) :: (b, c, a) :: (c, a, b) :: rot3 l
private def sh (m t x : ℕ) : ℕ := bif Nat.blt x m then (x+t) % m else x
/-- Row of the vertex `x` of the base drawing, renumbered by the digits of `p`: at a ring vertex the pairs of its class
moved by `x` (those with an apex apart, in `D`), at an apex the steps of its list. -/
private def bs (m r p x : ℕ) (C D : List (List (ℕ × ℕ))) (E : List (List ℕ)) : ℕ :=
  bif Nat.blt x m then
    Nat.add (List.rec 0 (fun c _ ih => Nat.add ih (Nat.shiftLeft (dig p (Nat.mod (Nat.add x c.2) m)) (Nat.mul 8 (dig p (Nat.mod (Nat.add x c.1) m))))) (C.getD (x%r) []))
      ((D.getD (x%r) []).foldl (fun s c => s + (dig p (sh m x c.2) <<< (8*dig p (sh m x c.1)))) 0)
  else fc' (E.getD (x-m) []) m p
where fc' (l : List ℕ) (m p : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih => Nat.add ih (Nat.shiftLeft (dig p (Nat.mod (Nat.add i (l.getD (Nat.mod i l.length) 0)) m)) (Nat.mul 8 (dig p i)))) m
/-- The corners of the patch at `x` replace the digits of the row. -/
private def pt (p x : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → (ℕ → Bool) → Bool
  | [], R, f => f R
  | (a, b, c) :: l, R, f => bif Nat.beq a x then
      fc (R ^^^ ((dig R (dig p b) ^^^ dig p c) <<< (8*dig p b))) fun R' => pt p x l R' f else pt p x l R f
/-- All rows in the order of the paths, grouped by 16. -/
private def mkG (m r p : ℕ) (C D : List (List (ℕ × ℕ))) (E : List (List ℕ)) (A : List (ℕ × ℕ × ℕ)) : List ℕ → ℕ → ℕ → List ℕ → (List ℕ → Bool) → Bool
  | [], _, g, G, f => f (G ++ [g])
  | x :: l, i, g, G, f => fc (bs m r p x C D E) fun R0 => pt p x A R0 fun R =>
      bif Nat.beq i 15 then fc (g + (R <<< (2048*15))) fun g' => mkG m r p C D E A l 0 0 (G ++ [g']) f
      else fc (g + (R <<< (2048*i))) fun g' => mkG m r p C D E A l (i+1) g' G f
private def inst (m r : ℕ) (arcs : List (ℕ × ℕ × Bool)) (C D : List (List (ℕ × ℕ))) (E : List (List ℕ)) (A : List (ℕ × ℕ × ℕ)) (f : List ℕ → Bool) : Bool :=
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
private def pk : List ℕ → ℕ → ℕ → List ℕ → (List ℕ → Bool) → Bool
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
theorem tri_56 : ∃ τ : Fin 56 → Perm (Fin 56), TriRot (fun i j => Br 1 24 39 i.val j.val) τ := by
  refine rowsN 56 1 24 39 [0x201f1327231d0b050d2612210f372204312c192d02160914100324300e33062b29281b350a25182a1e3236150834112e171c072f1a0c0000,0x181d332d0e36021a0328272f1131241c061030321f2c230d0835122b16140b2037042e1b07212a2919261e13050c1715092534220a0f0000,0x130c062614200e1f1c1b30171e241933292228122f271d102b112a080f070425340b1a2e0915212d013518002c053616370a320d00003123,0x2d150e09110a1c07140f322412261b2b172013330b2a16183531371f30002e190522341006230c362508271d1a01210d2c28290000002f1e,0x1e0922062f251424000817351f361a2018231134320110372e292d0b271c2b0e13071d0c330d31260a2a02300f122c21151b000000191628,0x320d0f010802190e2b112a331b23030c1e36211615141c22072f27181025092c26122031281f2d242e341d1a3735132900000000170a0b30,0x16102f11372b1f150b331d1a08322c03283101142d1e250c17180a0004210d262e1c0e232a0f36122209301b290224200000003413352719,0x20b121c2e2f371d343126031814251723293621352d332c150c0f0e3210242a002b040d22200a09282711191b1e010000001f16301a1305,0x152927221d192c1b1600110d1321050a1028141e203104062430261a232d352f0f020112343732252a0c033618170000002b332e0e1c1f0b,0xc02231d12272f222d172004301e0d1f35241c061a0b0328251431292618371b012c0f16052b0015112e33322a000000100e193634130721,0x232a05002c2e2d25241a181237271c362230331f0c1b2f350d07163121171514080e262b2004291e3410190100000028111d020f32060313,0x5273715261f2e17202c3402350906101d110e180f0d303212251a28070314081b2a13291e2d243304212b0000002200362f011c23161931,0x3008322f1b091a041024210f15172716252a3422311f122d192c0335060507331c2e001d0126132b291800000023370e1e20281411360a02,0x2800243709262106273231300b341623031b2b0f2e33181d1a01052a11150a022d10351e251c071713000000221f292c141936120804202f,0x1f1702051a001227290928363404232107012c371d2f0b2b1332102e2d2a1e0c142422201119260a00000008251606031c1530183531331b,0x2f1c290a221a13203105143436080c072118031930061e2a2d001f3225280137272633110d1609000000242c230415171d12350b2e1b022b,0x330331170b3524321829022a0c00012d370408051c122b15220a2c252e1e23130d30093419060000001d162f280e07271a361b211420261f,0x210618311708041c1f35051622010a24320e200b361d022f2c1a231528302a00192729370c00000014131b0326070f2d0d342e25331e2b09,0x8202e28271b2636251e0b19093037322f0c0017031801070515290d2a340e1c230f021a00000022063104211f2c33143510160a2b241d2d,0x2a342c080422292328301c1e26062d0520320d273307240a160b2e361d2f101a211b190000000e18311f0f111500022b0103091725370c35,0x112800101f2c05162102362e0a1b0b301c37352b0632260e270d0c23011234291d09000000080f032d17070419181e252a2422312f331a20,0x26180d030f241b2a1d012522333511312d0a2f2e2c0e28052927041700021321320000000b1e1c2009061a2b341910371f3023073612080c,0x25191e36202d1810260c1a09070b3500110f2a0e3403322e31233306132b1c27000000301f052c0d120a2928021d142f0437240121081b22,0x121250235151d291b060d20322f001e0f052231122b13192637140c0b23110000001c0e042433340836102a301a2e0a281f032d272c0907,0xf321d230c292533081f19050007142e1606022c1b301501342a2812091303000031360a1022352f2604210e242d1a0b2b1e1c27200d3711,0x93308143037233422032b2804111e1b2a2e1d071026271c2f0e21163500002d20360a0b152c17132412061f010d05320c00310218290f25,0x222f281200212711132b0837160e340f24350526172006362a102504000000090a2d0d0118141e0732331f311d2e231c022c0c290b153003,0x242519211e0720032c100e271d121f1104090f3508370a34362d1300000028232f01312a16320d0502002633172218300b0c2b06292e1415,0x2e130c2c240f0a00320e1e26010d090b2b1f102a143537330322000000082005151911272d18302336071217042925023416211a312f2806,0x32c1f24162a0926371304102802121805081a00112e19290f0000002b0b2535310a2f171b01220e0723201427063433302d0d150c213632,0x17300132310e030805361b0c23180426152f0b20161c34250000002d33112906283512092c2e021a2119140713102a240a222737002b0d0f,0x271b03182a34162119040f11021a152c1417090825102d0000003526290d0c2e061307330e0b2f001d370a22322428010531122b1c302336,0x41a0a1b1c0b2b3511160c070e0f1d092e341e292a05000000240d19312217032c33100027362502301401062f132d231208152826321837,0x1c2e261e0716350b0a231f2910332b151914061301000000300f020534321d0d3603182f170c37042728312d0e1b002a241a25080911122c,0x1b311c2e0d1408180e1d07011703362a02192d280000001a0c06111e0a372f1225002c0532102b1f33150b2409273034130f203516260429,0x2c11071613040c0f020d06152520322f362d1f0000002e08012b0e10180931341a1e051c30171d190b29280a0337351b27142a2612002133,0xe2d1b040301172b36150018141c2022131a0000000c071e0a08343337270f0b12053206210228310d16352e112f261f190910302c2a291d,0x3407140c0a283301152a220e0d162e022c0000002b17051123201909361d003135372d08032f041c1b0b13271e301f1029211a320f180612,0x14051a203613060a1e192300290c070800000009040235031c28302c0d24220f1f2f37212b310b011611321233151b1d2d1817102a340e2e,0x1023092b2811002e122015251c19020600000c1a070a0f1337050b142c31210403181e1f2433160817302f29362a32350e011d1b0d222d34,0x310a2a30021215142318101f03220000331e32110d240e0409172b0119352c1d070c21362f341b0b1a2d37051c0820260f27130006252e16,0x1222161a2d23343733251306210000000c2b07010e002c241b19200a03040232300d1f18311d152e352f090f14111c36260b081e05271017,0x4150d2106011217342f31000000350a032e020528082333093224141f271e0c253007371b192c201a1c2616360b0f18132d0e221d1110,0xa0f0b0e15173609353733000000261d341323301e11293104021b27052e2d07221a0c2408030121002025100d14120616322f19281f1c18,0x1a0e040f05302a0d01140000001021191b1c270337150017281336342f06122402112332350a1f1d0c25081e2e33163120291809070b2226,0x3514300b2b030d022a0000001905330e0107153626250c09211c06131e16180a0432270f290008281f1b172012312f1a2223111d37103424,0x2b1e112a060d07130000000b1a2510013000290c2134362718122237020a26280920242c1d35051b031c231631320e0433170f1f19141508,0x1d242b07291c0f000000091b052d0e130d16120a2819140b1126150217361f102a0825031a27200c372200340621311832351e3301232c04,0x291220191810000000273532241517340e1d0a0413091f0f02360711080133220b1406282e2a1a1623052c3721262b1e030d000c1b2d251c,0x72b212925000000090b0a08202c13371a12181019360d1b06331703150c0516241f28040f0e34352f022d23001c1d222e2614111e012a27,0x1901101f0000002c070a1614061d1825090d041529131a020b34002f120f08362b211722262827301c1e2e3520030c111b2a37232d05240e,0x626170000001e190407290a2d1f2f27120b311c000f2a16141b08200c0e3630111d2b02230903371501221810250d05212e2c132428351a,0xd160000001e11280c22011c272e31120002371d18081b26322109072029301f10230b19361a06142c2b2a252d0f03132f040e241517050a,0xb000000010c102d061237132f280f1a0821170d090431301d16182224261b1133292a2500072e320503151c2b20271923020a2c1f0e1e14,0x131918221e1a21241d310a08140b331b2f27291712002e010f1f2016150e34032d1c3023062b2c05020728040c2511262a1009320d,0x2d251005280c0f1c03232e13300d1f15161b0a1a11000e042f21222c32011e0608260229142718243409352b191231330b201d07172a] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_80 : ∃ τ : Fin 80 → Perm (Fin 80), TriRot (fun i j => Br 1 43 49 i.val j.val) τ := by
  refine fixed 80 1 43 49 76 1
    [(70,2,true),(2,42,true),(1,2,false),(75,4,false),(44,5,true),(69,21,false),(78,1,true),(77,1,true),(79,1,true),(76,1,true)]
    [[(2,22),(3,14),(4,46),(5,23),(6,35),(7,24),(8,36),(9,25),(10,37),(11,73),(12,26),(14,64),(15,4),(16,67),(17,69),(18,71),(19,50),(20,74),(22,19),(23,6),(24,8),(25,10),(26,45),(27,66),(28,68),(29,70),(30,34),(31,57),(32,2),(33,21),(34,5),(35,7),(36,9),(38,20),(39,49),(40,48),(41,47),(42,72),(44,31),(45,13),(46,44),(47,42),(48,41),(49,40),(50,62),(51,60),(52,59),(53,58),(54,56),(55,12),(56,18),(57,3),(58,38),(59,53),(60,52),(61,51),(62,65),(63,32),(64,43),(65,61),(66,15),(67,27),(68,16),(69,28),(70,17),(71,29),(72,11),(73,54),(74,30)]]
    [[(13,78),(21,76),(37,79),(43,77),(76,55),(77,33),(78,63),(79,39)]]
    [[21],[43],[13],[37]]
    [(0,13,39),(0,21,63),(0,78,76),(0,79,78),(1,2,68),(1,17,2),(1,30,63),(1,51,30),(1,72,71),(2,35,49),(2,43,44),(2,49,23),(3,13,77),(3,28,40),(3,46,13),(5,36,48),(5,48,62),(5,69,77),(7,40,54),(7,48,49),(7,54,28),(8,20,53),(8,21,34),(8,34,78),(8,35,23),(8,74,41),(8,77,74),(13,25,58),(13,40,28),(13,78,39),(16,26,77),(16,41,53),(16,59,26),(17,21,68),(17,68,63),(20,34,53),(20,77,41),(21,76,78),(21,78,63),(23,35,74),(24,34,77),(24,49,61),(24,67,34),(25,39,58),(25,77,46),(26,36,77),(26,38,71),(26,39,52),(26,51,63),(26,52,78),(26,53,41),(26,69,36),(28,61,75),(28,69,70),(28,75,49),(30,71,72),(34,61,49),(36,49,62),(36,62,78),(36,63,51),(38,52,71),(38,77,59),(39,78,79),(41,77,67),(43,49,44),(46,77,58),(48,54,49),(48,77,76),(53,67,77),(59,77,71),(69,75,70),(69,76,77)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_104 : ∃ τ : Fin 104 → Perm (Fin 104), TriRot (fun i j => Br 3 65 79 i.val j.val) τ := by
  refine fixed 104 3 65 79 100 1
    [(92,4,true),(57,58,false),(99,4,false),(74,10,false),(102,1,true),(101,1,true),(103,1,true),(100,1,true),(58,7,true),(91,17,false)]
    [[(2,28),(3,18),(4,60),(5,29),(6,45),(7,30),(8,46),(9,31),(10,47),(11,32),(12,48),(13,33),(14,49),(15,97),(16,34),(18,84),(19,4),(20,87),(21,89),(22,91),(23,93),(24,95),(25,66),(26,98),(28,25),(29,6),(30,8),(31,10),(32,12),(33,14),(34,59),(35,86),(36,88),(37,90),(38,92),(39,94),(40,44),(41,75),(42,2),(43,27),(44,5),(45,7),(46,9),(47,11),(48,13),(50,26),(51,65),(52,64),(53,63),(54,62),(55,61),(56,96),(58,41),(59,17),(60,58),(61,56),(62,55),(63,54),(64,53),(65,52),(66,82),(67,80),(68,79),(69,78),(70,77),(71,76),(72,74),(73,16),(74,24),(75,3),(76,50),(77,71),(78,70),(79,69),(80,68),(81,67),(82,85),(83,42),(84,57),(85,81),(86,19),(87,35),(88,20),(89,36),(90,21),(91,37),(92,22),(93,38),(94,23),(95,39),(96,15),(97,72),(98,40)]]
    [[(17,102),(27,100),(49,103),(57,101),(100,73),(101,43),(102,83),(103,51)]]
    [[27],[57],[17],[49]]
    [(0,17,51),(0,27,83),(0,102,100),(0,103,102),(1,40,83),(1,67,40),(1,96,95),(2,45,63),(2,57,58),(2,63,29),(3,17,101),(3,36,52),(3,60,17),(7,48,64),(7,64,82),(7,91,101),(9,52,70),(9,64,65),(9,70,36),(10,26,69),(10,27,44),(10,44,102),(10,45,29),(10,96,53),(10,101,96),(17,33,76),(17,52,36),(17,102,51),(20,34,101),(20,53,69),(20,77,34),(23,27,88),(23,74,75),(23,88,83),(26,44,69),(26,101,53),(27,100,102),(27,102,83),(29,45,96),(30,44,101),(30,63,79),(30,87,44),(33,51,76),(33,101,60),(34,48,101),(34,50,93),(34,51,68),(34,67,83),(34,68,102),(34,69,53),(34,91,48),(36,79,97),(36,91,92),(36,97,63),(40,95,96),(44,79,63),(48,65,82),(48,82,102),(48,83,67),(50,68,93),(50,101,77),(51,102,103),(53,101,87),(57,63,58),(60,101,76),(64,70,65),(64,101,100),(69,87,101),(74,88,75),(77,101,93),(91,97,92),(91,100,101)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_128 : ∃ τ : Fin 128 → Perm (Fin 128), TriRot (fun i j => Br 5 81 99 i.val j.val) τ := by
  refine fixed 128 5 81 99 124 1
    [(114,6,true),(71,72,false),(123,4,false),(94,14,false),(126,1,true),(125,1,true),(127,1,true),(124,1,true),(72,9,true),(113,19,false)]
    [[(2,34),(3,22),(4,74),(5,35),(6,55),(7,36),(8,56),(9,37),(10,57),(11,38),(12,58),(13,39),(14,59),(15,40),(16,60),(17,41),(18,61),(19,121),(20,42),(22,104),(23,4),(24,107),(25,109),(26,111),(27,113),(28,115),(29,117),(30,119),(31,82),(32,122),(34,31),(35,6),(36,8),(37,10),(38,12),(39,14),(40,16),(41,18),(42,73),(43,106),(44,108),(45,110),(46,112),(47,114),(48,116),(49,118),(50,54),(51,93),(52,2),(53,33),(54,5),(55,7),(56,9),(57,11),(58,13),(59,15),(60,17),(62,32),(63,81),(64,80),(65,79),(66,78),(67,77),(68,76),(69,75),(70,120),(72,51),(73,21),(74,72),(75,70),(76,69),(77,68),(78,67),(79,66),(80,65),(81,64),(82,102),(83,100),(84,99),(85,98),(86,97),(87,96),(88,95),(89,94),(90,92),(91,20),(92,30),(93,3),(94,62),(95,89),(96,88),(97,87),(98,86),(99,85),(100,84),(101,83),(102,105),(103,52),(104,71),(105,101),(106,23),(107,43),(108,24),(109,44),(110,25),(111,45),(112,26),(113,46),(114,27),(115,47),(116,28),(117,48),(118,29),(119,49),(120,19),(121,90),(122,50)]]
    [[(21,126),(33,124),(61,127),(71,125),(124,91),(125,53),(126,103),(127,63)]]
    [[33],[71],[21],[61]]
    [(0,21,63),(0,33,103),(0,126,124),(0,127,126),(1,50,103),(1,83,50),(1,120,119),(2,55,77),(2,71,72),(2,77,35),(3,21,125),(3,44,64),(3,74,21),(9,60,80),(9,80,102),(9,113,125),(11,64,86),(11,80,81),(11,86,44),(12,32,85),(12,33,54),(12,54,126),(12,55,35),(12,118,65),(12,125,118),(21,41,94),(21,64,44),(21,126,63),(24,42,125),(24,65,85),(24,95,42),(29,33,108),(29,94,95),(29,108,103),(32,54,85),(32,125,65),(33,124,126),(33,126,103),(35,55,118),(36,54,125),(36,77,97),(36,107,54),(41,63,94),(41,125,74),(42,60,125),(42,62,115),(42,63,84),(42,83,103),(42,84,126),(42,85,65),(42,113,60),(44,97,119),(44,113,114),(44,119,77),(50,119,120),(54,97,77),(60,81,102),(60,102,126),(60,103,83),(62,84,115),(62,125,95),(63,126,127),(65,125,107),(71,77,72),(74,125,94),(80,86,81),(80,125,124),(85,107,125),(94,108,95),(95,125,115),(113,119,114),(113,124,125)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_152 : ∃ τ : Fin 152 → Perm (Fin 152), TriRot (fun i j => Br 7 97 119 i.val j.val) τ := by
  refine fixed 152 7 97 119 148 1
    [(136,8,true),(85,86,false),(147,4,false),(114,18,false),(150,1,true),(149,1,true),(151,1,true),(148,1,true),(86,11,true),(135,21,false)]
    [[(2,40),(3,26),(4,88),(5,41),(6,65),(7,42),(8,66),(9,43),(10,67),(11,44),(12,68),(13,45),(14,69),(15,46),(16,70),(17,47),(18,71),(19,48),(20,72),(21,49),(22,73),(23,145),(24,50),(26,124),(27,4),(28,127),(29,129),(30,131),(31,133),(32,135),(33,137),(34,139),(35,141),(36,143),(37,98),(38,146),(40,37),(41,6),(42,8),(43,10),(44,12),(45,14),(46,16),(47,18),(48,20),(49,22),(50,87),(51,126),(52,128),(53,130),(54,132),(55,134),(56,136),(57,138),(58,140),(59,142),(60,64),(61,111),(62,2),(63,39),(64,5),(65,7),(66,9),(67,11),(68,13),(69,15),(70,17),(71,19),(72,21),(74,38),(75,97),(76,96),(77,95),(78,94),(79,93),(80,92),(81,91),(82,90),(83,89),(84,144),(86,61),(87,25),(88,86),(89,84),(90,83),(91,82),(92,81),(93,80),(94,79),(95,78),(96,77),(97,76),(98,122),(99,120),(100,119),(101,118),(102,117),(103,116),(104,115),(105,114),(106,113),(107,112),(108,110),(109,24),(110,36),(111,3),(112,74),(113,107),(114,106),(115,105),(116,104),(117,103),(118,102),(119,101),(120,100),(121,99),(122,125),(123,62),(124,85),(125,121),(126,27),(127,51),(128,28),(129,52),(130,29),(131,53),(132,30),(133,54),(134,31),(135,55),(136,32),(137,56),(138,33),(139,57),(140,34),(141,58),(142,35),(143,59),(144,23),(145,108),(146,60)]]
    [[(25,150),(39,148),(73,151),(85,149),(148,109),(149,63),(150,123),(151,75)]]
    [[39],[85],[25],[73]]
    [(0,25,75),(0,39,123),(0,150,148),(0,151,150),(1,60,123),(1,99,60),(1,144,143),(2,65,91),(2,85,86),(2,91,41),(3,25,149),(3,52,76),(3,88,25),(11,72,96),(11,96,122),(11,135,149),(13,76,102),(13,96,97),(13,102,52),(14,38,101),(14,39,64),(14,64,150),(14,65,41),(14,140,77),(14,149,140),(25,49,112),(25,76,52),(25,150,75),(28,50,149),(28,77,101),(28,113,50),(35,39,128),(35,114,115),(35,128,123),(38,64,101),(38,149,77),(39,148,150),(39,150,123),(41,65,140),(42,64,149),(42,91,115),(42,127,64),(49,75,112),(49,149,88),(50,72,149),(50,74,137),(50,75,100),(50,99,123),(50,100,150),(50,101,77),(50,135,72),(52,115,141),(52,135,136),(52,141,91),(60,143,144),(64,115,91),(72,97,122),(72,122,150),(72,123,99),(74,100,137),(74,149,113),(75,150,151),(77,149,127),(85,91,86),(88,149,112),(96,102,97),(96,149,148),(101,127,149),(113,149,137),(114,128,115),(135,141,136),(135,148,149)] ?_
  decide +kernel

end C7
end

section
open OMA.S_oeis_a394083
private def Good (n : ℕ) : Prop := ∃ b1 b2 b3, 1 ≤ b1 ∧ b1 + 2 ≤ b2 ∧ b2 + 2 ≤ b3 ∧ b3 + 3 ≤ n ∧ ∃ τ : Fin n → Equiv.Perm (Fin n), TriRot (fun i j => C7.Br b1 b2 b3 i.val j.val) τ

theorem goodS1 (n : ℕ) (hn : n % 24 = 8) (h : 56 ≤ n) : Good n := by
  rcases (show n = 56 ∨ n = 80 ∨ n = 104 ∨ n = 128 ∨ n = 152 ∨ 176 ≤ n by omega) with e | e | e | e | e | e
  · subst e; refine ⟨_, _, _, ?_, ?_, ?_, ?_, C7.tri_56⟩ <;> omega
  · subst e; refine ⟨_, _, _, ?_, ?_, ?_, ?_, C7.tri_80⟩ <;> omega
  · subst e; refine ⟨_, _, _, ?_, ?_, ?_, ?_, C7.tri_104⟩ <;> omega
  · subst e; refine ⟨_, _, _, ?_, ?_, ?_, ?_, C7.tri_128⟩ <;> omega
  · subst e; refine ⟨_, _, _, ?_, ?_, ?_, ?_, C7.tri_152⟩ <;> omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 24*q+4+4 := ⟨(n-8)/24, by omega⟩
    refine ⟨_, _, _, ?_, ?_, ?_, ?_, C1.S1.result q (by omega)⟩ <;> omega

/-- The cycle complement of order `n`, `n % 24 = 8`, has a rotation with the step's number of faces. -/
theorem fam (n : ℕ) (hn : 33 ≤ n) (h : n % 24 = 8) :
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 4) / 3 := by
  obtain ⟨b1, b2, b3, h1, h2, h3, h4, τ, hτ⟩ := goodS1 n h (by omega)
  obtain ⟨r, hr, hf⟩ := Del.cycle_of_br (by omega) ⟨h1, h2, h3, h4⟩ τ hτ.cyc hτ.supp hτ.tri
  exact ⟨r, hr, by omega⟩
end

end Cyc4S1

namespace OMA.R_oeis_a394083_R1_H3_R1_H3_R1
open OMA.S_oeis_a394083

/-- The orders n % 12 = 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → n % 12 = 1 →
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 4) / 3

/-- The orders n % 12 = 4. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n → n % 12 = 4 →
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 4) / 3

/-- The orders n % 12 = 5. -/
def H3 : Prop :=
  ∀ n : ℕ, 33 ≤ n → n % 12 = 5 →
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 4) / 3

/-- The orders n % 24 = 20. -/
def H4 : Prop :=
  ∀ n : ℕ, 33 ≤ n → n % 24 = 20 →
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 4) / 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a394083_R1_H3_R1.H3 := by
  intro a b c d n hn hl h
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
  obtain ⟨-, l13, -, -, l16, l17, -, -, l20, -, -, l25, -, -, l29, -, l32, -, -, -⟩ := hl
  rcases h with h | h | h | h
  · exact a n (by omega) h
  · exact b n (by omega) h
  · exact c n (by omega) h
  · rcases (show n % 24 = 8 ∨ n % 24 = 20 by omega) with e | e
    · exact Cyc4S1.fam n (by omega) e
    · exact d n (by omega) e

end OMA.R_oeis_a394083_R1_H3_R1_H3_R1
