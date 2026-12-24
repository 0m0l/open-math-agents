import OMAReductions.R_oeis_a394083_R1_H3_R1
import Mathlib

-- Reduction oeis-a394083.R1.H3.R1.H2.R1 of step oeis-a394083.R1.H3.R1.H2
-- Credit: @doncan-orozco
-- The orders n % 36 = 3 are proved here; the hypotheses are the four other classes of orders.

/-! The complement of the n-cycle for n % 36 = 3. A cyclic pattern of index two or three on a ring
with six further vertices, patched, gives a triangular rotation system of K_n minus three paths; deleting three
disjoint edges leaves the cycle complement with the required number of faces. Small orders are given as tables. -/

namespace Cyc3E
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

/-! The three missing paths `0 … b1`, `b1+1 … b2`, `b2+1 … n-1`. -/

/-- Neighbours along the numbering, but for the two steps after `b1` and `b2`, are the missing edges. -/
private def Br (b1 b2 i j : ℕ) : Prop := i ≠ j ∧ (i + 1 = j → i = b1 ∨ i = b2) ∧ (j + 1 = i → j = b1 ∨ j = b2)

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
private def Br (b1 b2 i j : ℕ) : Prop := i ≠ j ∧ (i + 1 = j → i = b1 ∨ i = b2) ∧ (j + 1 = i → j = b1 ∨ j = b2)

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
namespace C3
open C7

/-- Codes: `x < m` a ring vertex (or a ring difference), `m + j` the apex `j`. -/
private def fB (m : ℕ) (ph D : ℕ → ℕ → ℕ) (v u : ℕ) : ℕ :=
  if v < m then
    let y := ph (v % 3) (if u < m then df m v u else u)
    if y < m then up m v y else y
  else if u < m then up m u (D (v - m) (u % 3)) else u

/-- Base graph: all pairs but ring neighbours and pairs of apexes. -/
private def GB (m v u : ℕ) : Prop :=
  (v < m ∧ u < m ∧ v ≠ u ∧ v + 1 ≠ u ∧ u + 1 ≠ v ∧ ¬ (v = 0 ∧ u + 1 = m) ∧ ¬ (u = 0 ∧ v + 1 = m)) ∨
  (v < m ∧ m ≤ u) ∨ (m ≤ v ∧ u < m)

private def dom (m x : ℕ) : Prop := (2 ≤ x ∧ x + 2 ≤ m) ∨ (m ≤ x ∧ x < m + 6)

/-- The face at the dart `x` of a ring vertex of parity `p` closes. -/
private def FF (m : ℕ) (ph D : ℕ → ℕ → ℕ) (p x : ℕ) : Prop :=
  dom m (ph p x) ∧ ph p x ≠ x ∧
  (ph p x < m → x < m → ph ((p + ph p x) % 3) (m - ph p x) < m ∧
    (ph p x + ph ((p + ph p x) % 3) (m - ph p x) = x ∨
    ph p x + ph ((p + ph p x) % 3) (m - ph p x) = x + m)) ∧
  (ph p x < m → m ≤ x → ph ((p + ph p x) % 3) (m - ph p x) = x) ∧
  (m ≤ ph p x → x < m ∧ D (ph p x - m) p = x)

private structure Bas (m : ℕ) (ph D : ℕ → ℕ → ℕ) : Prop where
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
namespace C3.E
open C7

private def ph0 (q x : ℕ) : ℕ :=
  if x < 21*q+19 then
    if x < 12*q+10 then
      if x < 6*q+6 then
        if 3 ≤ x ∧ x ≤ 6*q+1 ∧ (x-(3))%2 = 0 then 9*q+10 + 1*((x-(3))/2) else
        if 4 ≤ x ∧ x ≤ 6*q+2 ∧ (x-(4))%2 = 0 then 15*q+16 + 1*((x-(4))/2) else
        if x = 6*q+3 then 12*q+10 else
        if x = 6*q+5 then 6*q+3 else
        if x = 2 then 12*q+12 else
        if x = 6*q+4 then 15*q+13 else
        x
      else
        if 6*q+8 ≤ x ∧ x ≤ 9*q+7 ∧ ((9*q+7)-x)%1 = 0 then 36*q+30 - 2*(((9*q+7)-x)) else
        if 9*q+10 ≤ x ∧ x ≤ 12*q+9 ∧ (x-(9*q+10))%1 = 0 then 4 + 2*((x-(9*q+10))) else
        if x = 6*q+7 then 30*q+30 else
        if x = 9*q+8 then 24*q+21 else
        if x = 6*q+6 then 15*q+15 else
        if x = 9*q+9 then 30*q+27 else
        x
    else
      if x < 15*q+15 then
        if 12*q+13 ≤ x ∧ x ≤ 15*q+12 ∧ ((15*q+12)-x)%1 = 0 then 36*q+29 - 2*(((15*q+12)-x)) else
        if x = 15*q+13 then 27*q+25 else
        if x = 12*q+12 then 21*q+20 else
        if x = 15*q+14 then 9*q+9 else
        if x = 12*q+10 then 6*q+6 else
        if x = 12*q+11 then 36*q+36 else
        x
      else
        if 15*q+15 ≤ x ∧ x ≤ 18*q+14 ∧ (x-(15*q+15))%1 = 0 then 3 + 2*((x-(15*q+15))) else
        if 18*q+18 ≤ x ∧ x ≤ 21*q+17 ∧ ((21*q+17)-x)%1 = 0 then 21*q+21 + 1*(((21*q+17)-x)) else
        if x = 21*q+18 then 27*q+24 else
        if x = 18*q+15 then 36*q+31 else
        if x = 18*q+16 then 18*q+18 else
        if x = 18*q+17 then 36*q+33 else
        x
  else
    if x < 30*q+28 then
      if x < 24*q+24 then
        if 21*q+21 ≤ x ∧ x ≤ 24*q+20 ∧ (x-(21*q+21))%1 = 0 then 21*q+18 - 1*((x-(21*q+21))) else
        if x = 24*q+23 then 30*q+26 else
        if x = 24*q+21 then 24*q+23 else
        if x = 24*q+22 then 9*q+7 else
        if x = 21*q+20 then 15*q+14 else
        if x = 21*q+19 then 36*q+34 else
        x
      else
        if 24*q+24 ≤ x ∧ x ≤ 27*q+23 ∧ ((27*q+23)-x)%1 = 0 then 27*q+26 + 1*(((27*q+23)-x)) else
        if 27*q+27 ≤ x ∧ x ≤ 30*q+26 ∧ (x-(27*q+27))%1 = 0 then 27*q+23 - 1*((x-(27*q+27))) else
        if x = 27*q+24 then 6*q+5 else
        if x = 27*q+26 then 18*q+17 else
        if x = 30*q+27 then 6*q+4 else
        if x = 27*q+25 then 21*q+19 else
        x
    else
      if x < 36*q+32 then
        if 30*q+31 ≤ x ∧ x ≤ 36*q+29 ∧ ((36*q+29)-x)%2 = 0 then 9*q+6 - 1*(((36*q+29)-x)/2) else
        if 30*q+32 ≤ x ∧ x ≤ 36*q+30 ∧ ((36*q+30)-x)%2 = 0 then 15*q+12 - 1*(((36*q+30)-x)/2) else
        if x = 30*q+30 then 2 else
        if x = 36*q+31 then 36*q+35 else
        if x = 30*q+28 then 36*q+37 else
        if x = 30*q+29 then 36*q+38 else
        x
      else
        if x = 36*q+33 then 18*q+16 else
        if x = 36*q+34 then 9*q+8 else
        if x = 36*q+35 then 30*q+29 else
        if x = 36*q+36 then 24*q+22 else
        if x = 36*q+37 then 12*q+11 else
        if x = 36*q+38 then 30*q+28 else
        x

private def ph1 (q x : ℕ) : ℕ :=
  if x < 21*q+19 then
    if x < 12*q+10 then
      if x < 6*q+6 then
        if 3 ≤ x ∧ x ≤ 6*q+1 ∧ (x-(3))%2 = 0 then 9*q+10 + 1*((x-(3))/2) else
        if 4 ≤ x ∧ x ≤ 6*q+2 ∧ (x-(4))%2 = 0 then 15*q+16 + 1*((x-(4))/2) else
        if x = 6*q+3 then 36*q+31 else
        if x = 2 then 18*q+17 else
        if x = 6*q+4 then 30*q+27 else
        if x = 6*q+5 then 36*q+38 else
        x
      else
        if 6*q+8 ≤ x ∧ x ≤ 9*q+7 ∧ ((9*q+7)-x)%1 = 0 then 36*q+30 - 2*(((9*q+7)-x)) else
        if 9*q+10 ≤ x ∧ x ≤ 12*q+9 ∧ (x-(9*q+10))%1 = 0 then 4 + 2*((x-(9*q+10))) else
        if x = 9*q+8 then 24*q+21 else
        if x = 9*q+9 then 30*q+29 else
        if x = 6*q+6 then 12*q+10 else
        if x = 6*q+7 then 36*q+37 else
        x
    else
      if x < 15*q+15 then
        if 12*q+13 ≤ x ∧ x ≤ 15*q+12 ∧ ((15*q+12)-x)%1 = 0 then 36*q+29 - 2*(((15*q+12)-x)) else
        if x = 12*q+12 then 21*q+20 else
        if x = 15*q+14 then 6*q+6 else
        if x = 12*q+10 then 24*q+22 else
        if x = 15*q+13 then 21*q+19 else
        if x = 12*q+11 then 36*q+36 else
        x
      else
        if 15*q+15 ≤ x ∧ x ≤ 18*q+14 ∧ (x-(15*q+15))%1 = 0 then 3 + 2*((x-(15*q+15))) else
        if 18*q+18 ≤ x ∧ x ≤ 21*q+17 ∧ ((21*q+17)-x)%1 = 0 then 21*q+21 + 1*(((21*q+17)-x)) else
        if x = 18*q+15 then 6*q+3 else
        if x = 21*q+18 then 12*q+11 else
        if x = 18*q+17 then 36*q+33 else
        if x = 18*q+16 then 36*q+35 else
        x
  else
    if x < 30*q+28 then
      if x < 24*q+24 then
        if 21*q+21 ≤ x ∧ x ≤ 24*q+20 ∧ (x-(21*q+21))%1 = 0 then 21*q+18 - 1*((x-(21*q+21))) else
        if x = 24*q+21 then 18*q+18 else
        if x = 24*q+23 then 30*q+26 else
        if x = 21*q+20 then 27*q+24 else
        if x = 21*q+19 then 6*q+4 else
        if x = 24*q+22 then 9*q+9 else
        x
      else
        if 24*q+24 ≤ x ∧ x ≤ 27*q+23 ∧ ((27*q+23)-x)%1 = 0 then 27*q+26 + 1*(((27*q+23)-x)) else
        if 27*q+27 ≤ x ∧ x ≤ 30*q+26 ∧ (x-(27*q+27))%1 = 0 then 27*q+23 - 1*((x-(27*q+27))) else
        if x = 27*q+26 then 15*q+15 else
        if x = 30*q+27 then 9*q+8 else
        if x = 27*q+24 then 15*q+13 else
        if x = 27*q+25 then 36*q+34 else
        x
    else
      if x < 36*q+32 then
        if 30*q+31 ≤ x ∧ x ≤ 36*q+29 ∧ ((36*q+29)-x)%2 = 0 then 9*q+6 - 1*(((36*q+29)-x)/2) else
        if 30*q+32 ≤ x ∧ x ≤ 36*q+30 ∧ ((36*q+30)-x)%2 = 0 then 15*q+12 - 1*(((36*q+30)-x)/2) else
        if x = 30*q+28 then 30*q+30 else
        if x = 30*q+30 then 12*q+12 else
        if x = 30*q+29 then 24*q+23 else
        if x = 36*q+31 then 9*q+7 else
        x
      else
        if x = 36*q+33 then 27*q+25 else
        if x = 36*q+34 then 15*q+14 else
        if x = 36*q+35 then 2 else
        if x = 36*q+36 then 18*q+16 else
        if x = 36*q+37 then 6*q+5 else
        if x = 36*q+38 then 30*q+28 else
        x

private def ph2 (q x : ℕ) : ℕ :=
  if x < 21*q+19 then
    if x < 12*q+10 then
      if x < 6*q+6 then
        if 3 ≤ x ∧ x ≤ 6*q+1 ∧ (x-(3))%2 = 0 then 9*q+10 + 1*((x-(3))/2) else
        if 4 ≤ x ∧ x ≤ 6*q+2 ∧ (x-(4))%2 = 0 then 15*q+16 + 1*((x-(4))/2) else
        if x = 2 then 6*q+5 else
        if x = 6*q+3 then 12*q+10 else
        if x = 6*q+4 then 36*q+35 else
        if x = 6*q+5 then 36*q+38 else
        x
      else
        if 6*q+8 ≤ x ∧ x ≤ 9*q+7 ∧ ((9*q+7)-x)%1 = 0 then 36*q+30 - 2*(((9*q+7)-x)) else
        if 9*q+10 ≤ x ∧ x ≤ 12*q+9 ∧ (x-(9*q+10))%1 = 0 then 4 + 2*((x-(9*q+10))) else
        if x = 6*q+7 then 30*q+30 else
        if x = 9*q+9 then 2 else
        if x = 6*q+6 then 21*q+20 else
        if x = 9*q+8 then 36*q+33 else
        x
    else
      if x < 15*q+15 then
        if 12*q+13 ≤ x ∧ x ≤ 15*q+12 ∧ ((15*q+12)-x)%1 = 0 then 36*q+29 - 2*(((15*q+12)-x)) else
        if x = 15*q+13 then 27*q+25 else
        if x = 12*q+10 then 36*q+31 else
        if x = 12*q+12 then 24*q+23 else
        if x = 12*q+11 then 24*q+21 else
        if x = 15*q+14 then 30*q+27 else
        x
      else
        if 15*q+15 ≤ x ∧ x ≤ 18*q+14 ∧ (x-(15*q+15))%1 = 0 then 3 + 2*((x-(15*q+15))) else
        if 18*q+18 ≤ x ∧ x ≤ 21*q+17 ∧ ((21*q+17)-x)%1 = 0 then 21*q+21 + 1*(((21*q+17)-x)) else
        if x = 18*q+15 then 6*q+3 else
        if x = 18*q+16 then 9*q+9 else
        if x = 21*q+18 then 15*q+14 else
        if x = 18*q+17 then 36*q+36 else
        x
  else
    if x < 30*q+28 then
      if x < 24*q+24 then
        if 21*q+21 ≤ x ∧ x ≤ 24*q+20 ∧ (x-(21*q+21))%1 = 0 then 21*q+18 - 1*((x-(21*q+21))) else
        if x = 24*q+21 then 18*q+18 else
        if x = 21*q+19 then 6*q+6 else
        if x = 21*q+20 then 12*q+11 else
        if x = 24*q+23 then 30*q+29 else
        if x = 24*q+22 then 36*q+37 else
        x
      else
        if 24*q+24 ≤ x ∧ x ≤ 27*q+23 ∧ ((27*q+23)-x)%1 = 0 then 27*q+26 + 1*(((27*q+23)-x)) else
        if 27*q+27 ≤ x ∧ x ≤ 30*q+26 ∧ (x-(27*q+27))%1 = 0 then 27*q+23 - 1*((x-(27*q+27))) else
        if x = 27*q+24 then 9*q+7 else
        if x = 30*q+27 then 15*q+13 else
        if x = 27*q+26 then 27*q+24 else
        if x = 27*q+25 then 36*q+34 else
        x
    else
      if x < 36*q+32 then
        if 30*q+31 ≤ x ∧ x ≤ 36*q+29 ∧ ((36*q+29)-x)%2 = 0 then 9*q+6 - 1*(((36*q+29)-x)/2) else
        if 30*q+32 ≤ x ∧ x ≤ 36*q+30 ∧ ((36*q+30)-x)%2 = 0 then 15*q+12 - 1*(((36*q+30)-x)/2) else
        if x = 36*q+31 then 30*q+28 else
        if x = 30*q+30 then 12*q+12 else
        if x = 30*q+28 then 21*q+19 else
        if x = 30*q+29 then 15*q+15 else
        x
      else
        if x = 36*q+33 then 18*q+16 else
        if x = 36*q+34 then 9*q+8 else
        if x = 36*q+35 then 18*q+17 else
        if x = 36*q+36 then 24*q+22 else
        if x = 36*q+37 then 30*q+26 else
        if x = 36*q+38 then 6*q+4 else
        x

private def ph (q p x : ℕ) : ℕ := if p = 0 then ph0 q x else if p = 1 then ph1 q x else ph2 q x

lemma phr0 (q x : ℕ) : ph q 0 x = ph0 q x := rfl
lemma phr1 (q x : ℕ) : ph q 1 x = ph1 q x := rfl
lemma phr2 (q x : ℕ) : ph q 2 x = ph2 q x := rfl
private def D (q j p : ℕ) : ℕ :=
  if j = 0 then (if p = 0 then 18*q+17 else if p = 1 then 18*q+17 else 9*q+8)
  else if j = 1 then (if p = 0 then 21*q+19 else if p = 1 then 27*q+25 else 27*q+25)
  else if j = 2 then (if p = 0 then 36*q+31 else if p = 1 then 18*q+16 else 6*q+4)
  else if j = 3 then (if p = 0 then 12*q+11 else if p = 1 then 12*q+11 else 18*q+17)
  else if j = 4 then (if p = 0 then 30*q+28 else if p = 1 then 6*q+7 else 24*q+22)
  else if j = 5 then (if p = 0 then 30*q+29 else if p = 1 then 6*q+5 else 6*q+5)
  else 0

lemma z0 (q : ℕ) (hq : 1 ≤ q) (x : ℕ) (hx : ¬ dom (36*q+33) x) : ph0 q x = x := by
  unfold dom at hx
  unfold ph0
  by_cases h : x < 21*q+19
  · refine (if_pos h).trans ?_
    by_cases h : x < 12*q+10
    · refine (if_pos h).trans ?_
      by_cases h : x < 6*q+6
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 15*q+15
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 30*q+28
    · refine (if_pos h).trans ?_
      by_cases h : x < 24*q+24
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 36*q+32
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl

lemma z1 (q : ℕ) (hq : 1 ≤ q) (x : ℕ) (hx : ¬ dom (36*q+33) x) : ph1 q x = x := by
  unfold dom at hx
  unfold ph1
  by_cases h : x < 21*q+19
  · refine (if_pos h).trans ?_
    by_cases h : x < 12*q+10
    · refine (if_pos h).trans ?_
      by_cases h : x < 6*q+6
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 15*q+15
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 30*q+28
    · refine (if_pos h).trans ?_
      by_cases h : x < 24*q+24
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 36*q+32
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl

lemma z2 (q : ℕ) (hq : 1 ≤ q) (x : ℕ) (hx : ¬ dom (36*q+33) x) : ph2 q x = x := by
  unfold dom at hx
  unfold ph2
  by_cases h : x < 21*q+19
  · refine (if_pos h).trans ?_
    by_cases h : x < 12*q+10
    · refine (if_pos h).trans ?_
      by_cases h : x < 6*q+6
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 15*q+15
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 30*q+28
    · refine (if_pos h).trans ?_
      by_cases h : x < 24*q+24
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 36*q+32
      · refine (if_pos h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl

lemma l0r0 (q : ℕ) (hq : 1 ≤ q) (j : ℕ) (hj : j < 3*q) :
    ph q 0 (3 + 2*j) = 9*q+10 + 1*j ∧ ph q 0 (9*q+7 - 1*j) = 36*q+30 - 2*j ∧ ph q 0 (27*q+23 - 1*j) = 27*q+26 + 1*j := by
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
lemma l0r1 (q : ℕ) (hq : 1 ≤ q) (j : ℕ) (hj : j < 3*q) :
    ph q 1 (3 + 2*j) = 9*q+10 + 1*j ∧ ph q 1 (9*q+7 - 1*j) = 36*q+30 - 2*j ∧ ph q 1 (27*q+23 - 1*j) = 27*q+26 + 1*j := by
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
lemma l0r2 (q : ℕ) (hq : 1 ≤ q) (j : ℕ) (hj : j < 3*q) :
    ph q 2 (3 + 2*j) = 9*q+10 + 1*j ∧ ph q 2 (9*q+7 - 1*j) = 36*q+30 - 2*j ∧ ph q 2 (27*q+23 - 1*j) = 27*q+26 + 1*j := by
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
lemma l0 (q : ℕ) (hq : 1 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q) :
    ph q p (3 + 2*j) = 9*q+10 + 1*j ∧ ph q p (9*q+7 - 1*j) = 36*q+30 - 2*j ∧ ph q p (27*q+23 - 1*j) = 27*q+26 + 1*j := by
  interval_cases p
  · exact l0r0 q hq j hj
  · exact l0r1 q hq j hj
  · exact l0r2 q hq j hj

lemma l1r0 (q : ℕ) (hq : 1 ≤ q) (j : ℕ) (hj : j < 3*q) :
    ph q 0 (36*q+29 - 2*j) = 9*q+6 - 1*j ∧ ph q 0 (9*q+10 + 1*j) = 4 + 2*j ∧ ph q 0 (27*q+27 + 1*j) = 27*q+23 - 1*j := by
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
lemma l1r1 (q : ℕ) (hq : 1 ≤ q) (j : ℕ) (hj : j < 3*q) :
    ph q 1 (36*q+29 - 2*j) = 9*q+6 - 1*j ∧ ph q 1 (9*q+10 + 1*j) = 4 + 2*j ∧ ph q 1 (27*q+27 + 1*j) = 27*q+23 - 1*j := by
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
lemma l1r2 (q : ℕ) (hq : 1 ≤ q) (j : ℕ) (hj : j < 3*q) :
    ph q 2 (36*q+29 - 2*j) = 9*q+6 - 1*j ∧ ph q 2 (9*q+10 + 1*j) = 4 + 2*j ∧ ph q 2 (27*q+27 + 1*j) = 27*q+23 - 1*j := by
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
lemma l1 (q : ℕ) (hq : 1 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q) :
    ph q p (36*q+29 - 2*j) = 9*q+6 - 1*j ∧ ph q p (9*q+10 + 1*j) = 4 + 2*j ∧ ph q p (27*q+27 + 1*j) = 27*q+23 - 1*j := by
  interval_cases p
  · exact l1r0 q hq j hj
  · exact l1r1 q hq j hj
  · exact l1r2 q hq j hj

lemma l2r0 (q : ℕ) (hq : 1 ≤ q) (j : ℕ) (hj : j < 3*q) :
    ph q 0 (36*q+30 - 2*j) = 15*q+12 - 1*j ∧ ph q 0 (15*q+15 + 1*j) = 3 + 2*j ∧ ph q 0 (21*q+21 + 1*j) = 21*q+18 - 1*j := by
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
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l2r1 (q : ℕ) (hq : 1 ≤ q) (j : ℕ) (hj : j < 3*q) :
    ph q 1 (36*q+30 - 2*j) = 15*q+12 - 1*j ∧ ph q 1 (15*q+15 + 1*j) = 3 + 2*j ∧ ph q 1 (21*q+21 + 1*j) = 21*q+18 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l2r2 (q : ℕ) (hq : 1 ≤ q) (j : ℕ) (hj : j < 3*q) :
    ph q 2 (36*q+30 - 2*j) = 15*q+12 - 1*j ∧ ph q 2 (15*q+15 + 1*j) = 3 + 2*j ∧ ph q 2 (21*q+21 + 1*j) = 21*q+18 - 1*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
lemma l2 (q : ℕ) (hq : 1 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q) :
    ph q p (36*q+30 - 2*j) = 15*q+12 - 1*j ∧ ph q p (15*q+15 + 1*j) = 3 + 2*j ∧ ph q p (21*q+21 + 1*j) = 21*q+18 - 1*j := by
  interval_cases p
  · exact l2r0 q hq j hj
  · exact l2r1 q hq j hj
  · exact l2r2 q hq j hj

lemma l3r0 (q : ℕ) (hq : 1 ≤ q) (j : ℕ) (hj : j < 3*q) :
    ph q 0 (4 + 2*j) = 15*q+16 + 1*j ∧ ph q 0 (15*q+12 - 1*j) = 36*q+29 - 2*j ∧ ph q 0 (21*q+17 - 1*j) = 21*q+21 + 1*j := by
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
lemma l3r1 (q : ℕ) (hq : 1 ≤ q) (j : ℕ) (hj : j < 3*q) :
    ph q 1 (4 + 2*j) = 15*q+16 + 1*j ∧ ph q 1 (15*q+12 - 1*j) = 36*q+29 - 2*j ∧ ph q 1 (21*q+17 - 1*j) = 21*q+21 + 1*j := by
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
lemma l3r2 (q : ℕ) (hq : 1 ≤ q) (j : ℕ) (hj : j < 3*q) :
    ph q 2 (4 + 2*j) = 15*q+16 + 1*j ∧ ph q 2 (15*q+12 - 1*j) = 36*q+29 - 2*j ∧ ph q 2 (21*q+17 - 1*j) = 21*q+21 + 1*j := by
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
lemma l3 (q : ℕ) (hq : 1 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q) :
    ph q p (4 + 2*j) = 15*q+16 + 1*j ∧ ph q p (15*q+12 - 1*j) = 36*q+29 - 2*j ∧ ph q p (21*q+17 - 1*j) = 21*q+21 + 1*j := by
  interval_cases p
  · exact l3r0 q hq j hj
  · exact l3r1 q hq j hj
  · exact l3r2 q hq j hj

lemma l4 (q : ℕ) (hq : 1 ≤ q) :
    ph q 1 (6*q+3) = 36*q+31 ∧ ph q 1 (30*q+28) = 30*q+30 ∧ ph q 2 (2) = 6*q+5 := by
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
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l5 (q : ℕ) (hq : 1 ≤ q) :
    ph q 1 (30*q+30) = 12*q+12 ∧ ph q 1 (18*q+15) = 6*q+3 ∧ ph q 1 (24*q+21) = 18*q+18 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l6 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (24*q+23) = 30*q+26 ∧ ph q 2 (6*q+3) = 12*q+10 ∧ ph q 2 (6*q+7) = 30*q+30 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l7 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (6*q+3) = 12*q+10 ∧ ph q 0 (6*q+7) = 30*q+30 ∧ ph q 1 (24*q+23) = 30*q+26 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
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

lemma l8 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (6*q+5) = 6*q+3 ∧ ph q 2 (36*q+31) = 30*q+28 ∧ ph q 0 (30*q+30) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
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

lemma l9 (q : ℕ) (hq : 1 ≤ q) :
    ph q 2 (18*q+15) = 6*q+3 ∧ ph q 2 (24*q+21) = 18*q+18 ∧ ph q 2 (30*q+30) = 12*q+12 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l10 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (15*q+13) = 27*q+25 ∧ ph q 1 (12*q+12) = 21*q+20 ∧ ph q 1 (9*q+8) = 24*q+21 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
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
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l11 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (9*q+8) = 24*q+21 ∧ ph q 2 (15*q+13) = 27*q+25 ∧ ph q 0 (12*q+12) = 21*q+20 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l12 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (2) = 12*q+12 ∧ ph q 2 (12*q+10) = 36*q+31 ∧ ph q 0 (24*q+21) = 24*q+23 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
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
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l13 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (6*q+6) = 15*q+15 ∧ ph q 0 (9*q+9) = 30*q+27 ∧ ph q 0 (21*q+18) = 27*q+24 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l14 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (15*q+14) = 9*q+9 ∧ ph q 2 (30*q+28) = 21*q+19 ∧ ph q 0 (27*q+24) = 6*q+5 := by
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
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l15 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (27*q+26) = 18*q+17 ∧ ph q 2 (27*q+24) = 9*q+7 ∧ ph q 2 (18*q+16) = 9*q+9 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l16 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (18*q+15) = 36*q+31 ∧ ph q 0 (18*q+16) = 18*q+18 ∧ ph q 1 (2) = 18*q+17 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l17 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (6*q+4) = 15*q+13 ∧ ph q 1 (9*q+9) = 30*q+29 ∧ ph q 1 (21*q+20) = 27*q+24 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l18 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (24*q+22) = 9*q+7 ∧ ph q 1 (21*q+18) = 12*q+11 ∧ ph q 1 (27*q+26) = 15*q+15 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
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

lemma l19 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (12*q+10) = 6*q+6 ∧ ph q 1 (30*q+29) = 24*q+23 ∧ ph q 0 (30*q+27) = 6*q+4 := by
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
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l20 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (21*q+20) = 15*q+14 ∧ ph q 2 (30*q+27) = 15*q+13 ∧ ph q 2 (21*q+19) = 6*q+6 := by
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
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l21 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (27*q+25) = 21*q+19 ∧ ph q 1 (30*q+27) = 9*q+8 ∧ ph q 1 (15*q+14) = 6*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l22 (q : ℕ) (hq : 1 ≤ q) :
    ph q 1 (12*q+10) = 24*q+22 ∧ ph q 2 (12*q+12) = 24*q+23 ∧ ph q 2 (12*q+11) = 24*q+21 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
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
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l23 (q : ℕ) (hq : 1 ≤ q) :
    ph q 1 (21*q+19) = 6*q+4 ∧ ph q 2 (21*q+18) = 15*q+14 ∧ ph q 2 (30*q+29) = 15*q+15 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l24 (q : ℕ) (hq : 1 ≤ q) :
    ph q 1 (24*q+22) = 9*q+9 ∧ ph q 2 (21*q+20) = 12*q+11 ∧ ph q 1 (27*q+24) = 15*q+13 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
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
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l25 (q : ℕ) (hq : 1 ≤ q) :
    ph q 1 (36*q+31) = 9*q+7 ∧ ph q 2 (9*q+9) = 2 ∧ ph q 2 (27*q+26) = 27*q+24 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l26 (q : ℕ) (hq : 1 ≤ q) :
    ph q 1 (6*q+4) = 30*q+27 ∧ ph q 2 (24*q+23) = 30*q+29 ∧ ph q 1 (6*q+6) = 12*q+10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l27 (q : ℕ) (hq : 1 ≤ q) :
    ph q 1 (15*q+13) = 21*q+19 ∧ ph q 2 (6*q+6) = 21*q+20 ∧ ph q 2 (15*q+14) = 30*q+27 := by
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
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l28 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (18*q+17) = 36*q+33 ∧ ph q 2 (36*q+33) = 18*q+16 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l29 (q : ℕ) (hq : 1 ≤ q) :
    ph q 1 (18*q+17) = 36*q+33 ∧ ph q 0 (36*q+33) = 18*q+16 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l30 (q : ℕ) (hq : 1 ≤ q) :
    ph q 2 (9*q+8) = 36*q+33 ∧ ph q 1 (36*q+33) = 27*q+25 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l31 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (21*q+19) = 36*q+34 ∧ ph q 1 (36*q+34) = 15*q+14 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l32 (q : ℕ) (hq : 1 ≤ q) :
    ph q 1 (27*q+25) = 36*q+34 ∧ ph q 2 (36*q+34) = 9*q+8 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l33 (q : ℕ) (hq : 1 ≤ q) :
    ph q 2 (27*q+25) = 36*q+34 ∧ ph q 0 (36*q+34) = 9*q+8 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l34 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (36*q+31) = 36*q+35 ∧ ph q 1 (36*q+35) = 2 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l35 (q : ℕ) (hq : 1 ≤ q) :
    ph q 1 (18*q+16) = 36*q+35 ∧ ph q 2 (36*q+35) = 18*q+17 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l36 (q : ℕ) (hq : 1 ≤ q) :
    ph q 2 (6*q+4) = 36*q+35 ∧ ph q 0 (36*q+35) = 30*q+29 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l37 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (12*q+11) = 36*q+36 ∧ ph q 2 (36*q+36) = 24*q+22 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l38 (q : ℕ) (hq : 1 ≤ q) :
    ph q 1 (12*q+11) = 36*q+36 ∧ ph q 0 (36*q+36) = 24*q+22 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l39 (q : ℕ) (hq : 1 ≤ q) :
    ph q 2 (18*q+17) = 36*q+36 ∧ ph q 1 (36*q+36) = 18*q+16 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l40 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (30*q+28) = 36*q+37 ∧ ph q 1 (36*q+37) = 6*q+5 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l41 (q : ℕ) (hq : 1 ≤ q) :
    ph q 1 (6*q+7) = 36*q+37 ∧ ph q 2 (36*q+37) = 30*q+26 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l42 (q : ℕ) (hq : 1 ≤ q) :
    ph q 2 (24*q+22) = 36*q+37 ∧ ph q 0 (36*q+37) = 12*q+11 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l43 (q : ℕ) (hq : 1 ≤ q) :
    ph q 0 (30*q+29) = 36*q+38 ∧ ph q 2 (36*q+38) = 6*q+4 := by
  refine ⟨?_, ?_⟩
  · rw [phr0]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr2]
    unfold ph2
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l44 (q : ℕ) (hq : 1 ≤ q) :
    ph q 1 (6*q+5) = 36*q+38 ∧ ph q 0 (36*q+38) = 30*q+28 := by
  refine ⟨?_, ?_⟩
  · rw [phr1]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr0]
    unfold ph0
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l45 (q : ℕ) (hq : 1 ≤ q) :
    ph q 2 (6*q+5) = 36*q+38 ∧ ph q 1 (36*q+38) = 30*q+28 := by
  refine ⟨?_, ?_⟩
  · rw [phr2]
    unfold ph2
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phr1]
    unfold ph1
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma f0 (q : ℕ) (hq : 1 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q) :
    FF (36*q+33) (ph q) (D q) p (3 + 2*j) ∧ FF (36*q+33) (ph q) (D q) p (9*q+7 - 1*j) ∧ FF (36*q+33) (ph q) (D q) p (27*q+23 - 1*j) :=
  ⟨(tri3 (by omega) (p1 := p) (p2 := (p + (3 + 2*j)) % 3) (p3 := (p + (9*q+10 + 1*j)) % 3) ⟨(l0 q hq p hp j hj).1, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (9*q+7 - 1*j)) % 3) (p3 := (p + (36*q+30 - 2*j)) % 3) ⟨(l0 q hq p hp j hj).2.1, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (27*q+23 - 1*j)) % 3) (p3 := (p + (27*q+26 + 1*j)) % 3) ⟨(l0 q hq p hp j hj).2.2, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).1, (l0 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1⟩

lemma f1 (q : ℕ) (hq : 1 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q) :
    FF (36*q+33) (ph q) (D q) p (36*q+29 - 2*j) ∧ FF (36*q+33) (ph q) (D q) p (9*q+10 + 1*j) ∧ FF (36*q+33) (ph q) (D q) p (27*q+27 + 1*j) :=
  ⟨(tri3 (by omega) (p1 := p) (p2 := (p + (36*q+29 - 2*j)) % 3) (p3 := (p + (9*q+6 - 1*j)) % 3) ⟨(l1 q hq p hp j hj).1, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (9*q+10 + 1*j)) % 3) (p3 := (p + (4 + 2*j)) % 3) ⟨(l1 q hq p hp j hj).2.1, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (27*q+27 + 1*j)) % 3) (p3 := (p + (27*q+23 - 1*j)) % 3) ⟨(l1 q hq p hp j hj).2.2, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).1, (l1 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1⟩

lemma f2 (q : ℕ) (hq : 1 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q) :
    FF (36*q+33) (ph q) (D q) p (36*q+30 - 2*j) ∧ FF (36*q+33) (ph q) (D q) p (15*q+15 + 1*j) ∧ FF (36*q+33) (ph q) (D q) p (21*q+21 + 1*j) :=
  ⟨(tri3 (by omega) (p1 := p) (p2 := (p + (36*q+30 - 2*j)) % 3) (p3 := (p + (15*q+12 - 1*j)) % 3) ⟨(l2 q hq p hp j hj).1, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (15*q+15 + 1*j)) % 3) (p3 := (p + (3 + 2*j)) % 3) ⟨(l2 q hq p hp j hj).2.1, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (21*q+21 + 1*j)) % 3) (p3 := (p + (21*q+18 - 1*j)) % 3) ⟨(l2 q hq p hp j hj).2.2, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).1, (l2 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1⟩

lemma f3 (q : ℕ) (hq : 1 ≤ q) (p : ℕ) (hp : p < 3) (j : ℕ) (hj : j < 3*q) :
    FF (36*q+33) (ph q) (D q) p (4 + 2*j) ∧ FF (36*q+33) (ph q) (D q) p (15*q+12 - 1*j) ∧ FF (36*q+33) (ph q) (D q) p (21*q+17 - 1*j) :=
  ⟨(tri3 (by omega) (p1 := p) (p2 := (p + (4 + 2*j)) % 3) (p3 := (p + (15*q+16 + 1*j)) % 3) ⟨(l3 q hq p hp j hj).1, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (15*q+12 - 1*j)) % 3) (p3 := (p + (36*q+29 - 2*j)) % 3) ⟨(l3 q hq p hp j hj).2.1, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.2, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1,
    (tri3 (by omega) (p1 := p) (p2 := (p + (21*q+17 - 1*j)) % 3) (p3 := (p + (21*q+21 + 1*j)) % 3) ⟨(l3 q hq p hp j hj).2.2, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).1, (l3 q hq _ (Nat.mod_lt _ (by omega)) j hj).2.1⟩ ⟨hp, rfl, rfl⟩ (by omega) (by omega)).1⟩

lemma f4 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (6*q+3) ∧ FF (36*q+33) (ph q) (D q) 1 (30*q+28) ∧ FF (36*q+33) (ph q) (D q) 2 (2) :=
  tri3 (by omega) (l4 q hq) (by omega) (by omega) (by omega)

lemma f5 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (30*q+30) ∧ FF (36*q+33) (ph q) (D q) 1 (18*q+15) ∧ FF (36*q+33) (ph q) (D q) 1 (24*q+21) :=
  tri3 (by omega) (l5 q hq) (by omega) (by omega) (by omega)

lemma f6 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (24*q+23) ∧ FF (36*q+33) (ph q) (D q) 2 (6*q+3) ∧ FF (36*q+33) (ph q) (D q) 2 (6*q+7) :=
  tri3 (by omega) (l6 q hq) (by omega) (by omega) (by omega)

lemma f7 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (6*q+3) ∧ FF (36*q+33) (ph q) (D q) 0 (6*q+7) ∧ FF (36*q+33) (ph q) (D q) 1 (24*q+23) :=
  tri3 (by omega) (l7 q hq) (by omega) (by omega) (by omega)

lemma f8 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (6*q+5) ∧ FF (36*q+33) (ph q) (D q) 2 (36*q+31) ∧ FF (36*q+33) (ph q) (D q) 0 (30*q+30) :=
  tri3 (by omega) (l8 q hq) (by omega) (by omega) (by omega)

lemma f9 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 2 (18*q+15) ∧ FF (36*q+33) (ph q) (D q) 2 (24*q+21) ∧ FF (36*q+33) (ph q) (D q) 2 (30*q+30) :=
  tri3 (by omega) (l9 q hq) (by omega) (by omega) (by omega)

lemma f10 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (15*q+13) ∧ FF (36*q+33) (ph q) (D q) 1 (12*q+12) ∧ FF (36*q+33) (ph q) (D q) 1 (9*q+8) :=
  tri3 (by omega) (l10 q hq) (by omega) (by omega) (by omega)

lemma f11 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (9*q+8) ∧ FF (36*q+33) (ph q) (D q) 2 (15*q+13) ∧ FF (36*q+33) (ph q) (D q) 0 (12*q+12) :=
  tri3 (by omega) (l11 q hq) (by omega) (by omega) (by omega)

lemma f12 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (2) ∧ FF (36*q+33) (ph q) (D q) 2 (12*q+10) ∧ FF (36*q+33) (ph q) (D q) 0 (24*q+21) :=
  tri3 (by omega) (l12 q hq) (by omega) (by omega) (by omega)

lemma f13 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (6*q+6) ∧ FF (36*q+33) (ph q) (D q) 0 (9*q+9) ∧ FF (36*q+33) (ph q) (D q) 0 (21*q+18) :=
  tri3 (by omega) (l13 q hq) (by omega) (by omega) (by omega)

lemma f14 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (15*q+14) ∧ FF (36*q+33) (ph q) (D q) 2 (30*q+28) ∧ FF (36*q+33) (ph q) (D q) 0 (27*q+24) :=
  tri3 (by omega) (l14 q hq) (by omega) (by omega) (by omega)

lemma f15 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (27*q+26) ∧ FF (36*q+33) (ph q) (D q) 2 (27*q+24) ∧ FF (36*q+33) (ph q) (D q) 2 (18*q+16) :=
  tri3 (by omega) (l15 q hq) (by omega) (by omega) (by omega)

lemma f16 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (18*q+15) ∧ FF (36*q+33) (ph q) (D q) 0 (18*q+16) ∧ FF (36*q+33) (ph q) (D q) 1 (2) :=
  tri3 (by omega) (l16 q hq) (by omega) (by omega) (by omega)

lemma f17 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (6*q+4) ∧ FF (36*q+33) (ph q) (D q) 1 (9*q+9) ∧ FF (36*q+33) (ph q) (D q) 1 (21*q+20) :=
  tri3 (by omega) (l17 q hq) (by omega) (by omega) (by omega)

lemma f18 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (24*q+22) ∧ FF (36*q+33) (ph q) (D q) 1 (21*q+18) ∧ FF (36*q+33) (ph q) (D q) 1 (27*q+26) :=
  tri3 (by omega) (l18 q hq) (by omega) (by omega) (by omega)

lemma f19 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (12*q+10) ∧ FF (36*q+33) (ph q) (D q) 1 (30*q+29) ∧ FF (36*q+33) (ph q) (D q) 0 (30*q+27) :=
  tri3 (by omega) (l19 q hq) (by omega) (by omega) (by omega)

lemma f20 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (21*q+20) ∧ FF (36*q+33) (ph q) (D q) 2 (30*q+27) ∧ FF (36*q+33) (ph q) (D q) 2 (21*q+19) :=
  tri3 (by omega) (l20 q hq) (by omega) (by omega) (by omega)

lemma f21 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (27*q+25) ∧ FF (36*q+33) (ph q) (D q) 1 (30*q+27) ∧ FF (36*q+33) (ph q) (D q) 1 (15*q+14) :=
  tri3 (by omega) (l21 q hq) (by omega) (by omega) (by omega)

lemma f22 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (12*q+10) ∧ FF (36*q+33) (ph q) (D q) 2 (12*q+12) ∧ FF (36*q+33) (ph q) (D q) 2 (12*q+11) :=
  tri3 (by omega) (l22 q hq) (by omega) (by omega) (by omega)

lemma f23 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (21*q+19) ∧ FF (36*q+33) (ph q) (D q) 2 (21*q+18) ∧ FF (36*q+33) (ph q) (D q) 2 (30*q+29) :=
  tri3 (by omega) (l23 q hq) (by omega) (by omega) (by omega)

lemma f24 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (24*q+22) ∧ FF (36*q+33) (ph q) (D q) 2 (21*q+20) ∧ FF (36*q+33) (ph q) (D q) 1 (27*q+24) :=
  tri3 (by omega) (l24 q hq) (by omega) (by omega) (by omega)

lemma f25 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (36*q+31) ∧ FF (36*q+33) (ph q) (D q) 2 (9*q+9) ∧ FF (36*q+33) (ph q) (D q) 2 (27*q+26) :=
  tri3 (by omega) (l25 q hq) (by omega) (by omega) (by omega)

lemma f26 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (6*q+4) ∧ FF (36*q+33) (ph q) (D q) 2 (24*q+23) ∧ FF (36*q+33) (ph q) (D q) 1 (6*q+6) :=
  tri3 (by omega) (l26 q hq) (by omega) (by omega) (by omega)

lemma f27 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (15*q+13) ∧ FF (36*q+33) (ph q) (D q) 2 (6*q+6) ∧ FF (36*q+33) (ph q) (D q) 2 (15*q+14) :=
  tri3 (by omega) (l27 q hq) (by omega) (by omega) (by omega)

lemma f28 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (18*q+17) ∧ FF (36*q+33) (ph q) (D q) 2 (36*q+33) :=
  tri2 (by omega) (j := 0) (by omega) ⟨(l28 q hq).1, (l28 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f29 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (18*q+17) ∧ FF (36*q+33) (ph q) (D q) 0 (36*q+33) :=
  tri2 (by omega) (j := 0) (by omega) ⟨(l29 q hq).1, (l29 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f30 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 2 (9*q+8) ∧ FF (36*q+33) (ph q) (D q) 1 (36*q+33) :=
  tri2 (by omega) (j := 0) (by omega) ⟨(l30 q hq).1, (l30 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f31 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (21*q+19) ∧ FF (36*q+33) (ph q) (D q) 1 (36*q+34) :=
  tri2 (by omega) (j := 1) (by omega) ⟨(l31 q hq).1, (l31 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f32 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (27*q+25) ∧ FF (36*q+33) (ph q) (D q) 2 (36*q+34) :=
  tri2 (by omega) (j := 1) (by omega) ⟨(l32 q hq).1, (l32 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f33 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 2 (27*q+25) ∧ FF (36*q+33) (ph q) (D q) 0 (36*q+34) :=
  tri2 (by omega) (j := 1) (by omega) ⟨(l33 q hq).1, (l33 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f34 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (36*q+31) ∧ FF (36*q+33) (ph q) (D q) 1 (36*q+35) :=
  tri2 (by omega) (j := 2) (by omega) ⟨(l34 q hq).1, (l34 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f35 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (18*q+16) ∧ FF (36*q+33) (ph q) (D q) 2 (36*q+35) :=
  tri2 (by omega) (j := 2) (by omega) ⟨(l35 q hq).1, (l35 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f36 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 2 (6*q+4) ∧ FF (36*q+33) (ph q) (D q) 0 (36*q+35) :=
  tri2 (by omega) (j := 2) (by omega) ⟨(l36 q hq).1, (l36 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f37 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (12*q+11) ∧ FF (36*q+33) (ph q) (D q) 2 (36*q+36) :=
  tri2 (by omega) (j := 3) (by omega) ⟨(l37 q hq).1, (l37 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f38 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (12*q+11) ∧ FF (36*q+33) (ph q) (D q) 0 (36*q+36) :=
  tri2 (by omega) (j := 3) (by omega) ⟨(l38 q hq).1, (l38 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f39 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 2 (18*q+17) ∧ FF (36*q+33) (ph q) (D q) 1 (36*q+36) :=
  tri2 (by omega) (j := 3) (by omega) ⟨(l39 q hq).1, (l39 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f40 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (30*q+28) ∧ FF (36*q+33) (ph q) (D q) 1 (36*q+37) :=
  tri2 (by omega) (j := 4) (by omega) ⟨(l40 q hq).1, (l40 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f41 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (6*q+7) ∧ FF (36*q+33) (ph q) (D q) 2 (36*q+37) :=
  tri2 (by omega) (j := 4) (by omega) ⟨(l41 q hq).1, (l41 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f42 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 2 (24*q+22) ∧ FF (36*q+33) (ph q) (D q) 0 (36*q+37) :=
  tri2 (by omega) (j := 4) (by omega) ⟨(l42 q hq).1, (l42 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f43 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 0 (30*q+29) ∧ FF (36*q+33) (ph q) (D q) 2 (36*q+38) :=
  tri2 (by omega) (j := 5) (by omega) ⟨(l43 q hq).1, (l43 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f44 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 1 (6*q+5) ∧ FF (36*q+33) (ph q) (D q) 0 (36*q+38) :=
  tri2 (by omega) (j := 5) (by omega) ⟨(l44 q hq).1, (l44 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f45 (q : ℕ) (hq : 1 ≤ q) :
    FF (36*q+33) (ph q) (D q) 2 (6*q+5) ∧ FF (36*q+33) (ph q) (D q) 1 (36*q+38) :=
  tri2 (by omega) (j := 5) (by omega) ⟨(l45 q hq).1, (l45 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

end C3.E
end

section
open Equiv
namespace C3.E
open C7

/-- Every dart of a ring vertex of parity 0 lies on a ladder or in the core. -/
lemma cov0 (q : ℕ) (hq : 5 ≤ q) (P : ℕ → Prop)
    (h0_0 : ∀ j, j < 3*q → P (3 + 2*j))
    (h0_1 : ∀ j, j < 3*q → P (9*q+7 - 1*j))
    (h0_2 : ∀ j, j < 3*q → P (27*q+23 - 1*j))
    (h1_0 : ∀ j, j < 3*q → P (36*q+29 - 2*j))
    (h1_1 : ∀ j, j < 3*q → P (9*q+10 + 1*j))
    (h1_2 : ∀ j, j < 3*q → P (27*q+27 + 1*j))
    (h2_0 : ∀ j, j < 3*q → P (36*q+30 - 2*j))
    (h2_1 : ∀ j, j < 3*q → P (15*q+15 + 1*j))
    (h2_2 : ∀ j, j < 3*q → P (21*q+21 + 1*j))
    (h3_0 : ∀ j, j < 3*q → P (4 + 2*j))
    (h3_1 : ∀ j, j < 3*q → P (15*q+12 - 1*j))
    (h3_2 : ∀ j, j < 3*q → P (21*q+17 - 1*j))
    (k6_0 : P (24*q+23)) (k7_0 : P (6*q+3)) (k7_1 : P (6*q+7)) (k8_0 : P (6*q+5)) (k8_2 : P (30*q+30)) (k10_0 : P (15*q+13)) (k11_0 : P (9*q+8)) (k11_2 : P (12*q+12)) (k12_0 : P (2)) (k12_2 : P (24*q+21)) (k13_0 : P (6*q+6)) (k13_1 : P (9*q+9)) (k13_2 : P (21*q+18)) (k14_0 : P (15*q+14)) (k14_2 : P (27*q+24)) (k15_0 : P (27*q+26)) (k16_0 : P (18*q+15)) (k16_1 : P (18*q+16)) (k17_0 : P (6*q+4)) (k18_0 : P (24*q+22)) (k19_0 : P (12*q+10)) (k19_2 : P (30*q+27)) (k20_0 : P (21*q+20)) (k21_0 : P (27*q+25)) (k28_0 : P (18*q+17)) (k29_1 : P (36*q+33)) (k31_0 : P (21*q+19)) (k33_1 : P (36*q+34)) (k34_0 : P (36*q+31)) (k36_1 : P (36*q+35)) (k37_0 : P (12*q+11)) (k38_1 : P (36*q+36)) (k40_0 : P (30*q+28)) (k42_1 : P (36*q+37)) (k43_0 : P (30*q+29)) (k44_1 : P (36*q+38))
    (x : ℕ) (hx : dom (36*q+33) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 4) ∨ (4 ≤ x ∧ x < 6*q+2) ∨ (6*q+2 ≤ x ∧ x < 6*q+8) ∨ (6*q+8 ≤ x ∧ x < 9*q+8) ∨ (9*q+8 ≤ x ∧ x < 9*q+10) ∨ (9*q+10 ≤ x ∧ x < 12*q+10) ∨ (12*q+10 ≤ x ∧ x < 12*q+13) ∨ (12*q+13 ≤ x ∧ x < 15*q+13) ∨ (15*q+13 ≤ x ∧ x < 15*q+15) ∨ (15*q+15 ≤ x ∧ x < 18*q+15) ∨ (18*q+15 ≤ x ∧ x < 18*q+18) ∨ (18*q+18 ≤ x ∧ x < 21*q+18) ∨ (21*q+18 ≤ x ∧ x < 21*q+21) ∨ (21*q+21 ≤ x ∧ x < 24*q+21) ∨ (24*q+21 ≤ x ∧ x < 24*q+24) ∨ (24*q+24 ≤ x ∧ x < 27*q+24) ∨ (27*q+24 ≤ x ∧ x < 27*q+27) ∨ (27*q+27 ≤ x ∧ x < 30*q+27) ∨ (30*q+27 ≤ x ∧ x < 30*q+32) ∨ (30*q+32 ≤ x ∧ x < 36*q+30) ∨ (36*q+30 ≤ x ∧ x < 36*q+32) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 by omega) with e | e
      · exact cst k12_0 (by omega)
      · exact cst (h0_0 (0) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h3_0 ((x-(4))/2) (by omega)) (by omega)
      · exact cst (h0_0 ((x-(3))/2) (by omega)) (by omega)
      · exact cst (h3_0 ((x-(4))/2) (by omega)) (by omega)
      · exact cst (h0_0 ((x-(3))/2) (by omega)) (by omega)
    · rcases (show x = 6*q+2 ∨ x = 6*q+3 ∨ x = 6*q+4 ∨ x = 6*q+5 ∨ x = 6*q+6 ∨ x = 6*q+7 by omega) with e | e | e | e | e | e
      · exact cst (h3_0 (3*q-1) (by omega)) (by omega)
      · exact cst k7_0 (by omega)
      · exact cst k17_0 (by omega)
      · exact cst k8_0 (by omega)
      · exact cst k13_0 (by omega)
      · exact cst k7_1 (by omega)
    · exact cst (h0_1 (((9*q+7)-x)) (by omega)) (by omega)
    · rcases (show x = 9*q+8 ∨ x = 9*q+9 by omega) with e | e
      · exact cst k11_0 (by omega)
      · exact cst k13_1 (by omega)
    · exact cst (h1_1 ((x-(9*q+10))) (by omega)) (by omega)
    · rcases (show x = 12*q+10 ∨ x = 12*q+11 ∨ x = 12*q+12 by omega) with e | e | e
      · exact cst k19_0 (by omega)
      · exact cst k37_0 (by omega)
      · exact cst k11_2 (by omega)
    · exact cst (h3_1 (((15*q+12)-x)) (by omega)) (by omega)
    · rcases (show x = 15*q+13 ∨ x = 15*q+14 by omega) with e | e
      · exact cst k10_0 (by omega)
      · exact cst k14_0 (by omega)
    · exact cst (h2_1 ((x-(15*q+15))) (by omega)) (by omega)
    · rcases (show x = 18*q+15 ∨ x = 18*q+16 ∨ x = 18*q+17 by omega) with e | e | e
      · exact cst k16_0 (by omega)
      · exact cst k16_1 (by omega)
      · exact cst k28_0 (by omega)
    · exact cst (h3_2 (((21*q+17)-x)) (by omega)) (by omega)
    · rcases (show x = 21*q+18 ∨ x = 21*q+19 ∨ x = 21*q+20 by omega) with e | e | e
      · exact cst k13_2 (by omega)
      · exact cst k31_0 (by omega)
      · exact cst k20_0 (by omega)
    · exact cst (h2_2 ((x-(21*q+21))) (by omega)) (by omega)
    · rcases (show x = 24*q+21 ∨ x = 24*q+22 ∨ x = 24*q+23 by omega) with e | e | e
      · exact cst k12_2 (by omega)
      · exact cst k18_0 (by omega)
      · exact cst k6_0 (by omega)
    · exact cst (h0_2 (((27*q+23)-x)) (by omega)) (by omega)
    · rcases (show x = 27*q+24 ∨ x = 27*q+25 ∨ x = 27*q+26 by omega) with e | e | e
      · exact cst k14_2 (by omega)
      · exact cst k21_0 (by omega)
      · exact cst k15_0 (by omega)
    · exact cst (h1_2 ((x-(27*q+27))) (by omega)) (by omega)
    · rcases (show x = 30*q+27 ∨ x = 30*q+28 ∨ x = 30*q+29 ∨ x = 30*q+30 ∨ x = 30*q+31 by omega) with e | e | e | e | e
      · exact cst k19_2 (by omega)
      · exact cst k40_0 (by omega)
      · exact cst k43_0 (by omega)
      · exact cst k8_2 (by omega)
      · exact cst (h1_0 (3*q-1) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h2_0 (((36*q+30)-x)/2) (by omega)) (by omega)
      · exact cst (h1_0 (((36*q+29)-x)/2) (by omega)) (by omega)
      · exact cst (h2_0 (((36*q+30)-x)/2) (by omega)) (by omega)
      · exact cst (h1_0 (((36*q+29)-x)/2) (by omega)) (by omega)
    · rcases (show x = 36*q+30 ∨ x = 36*q+31 by omega) with e | e
      · exact cst (h2_0 (0) (by omega)) (by omega)
      · exact cst k34_0 (by omega)
  · rcases (show x = 36*q+33 ∨ x = 36*q+34 ∨ x = 36*q+35 ∨ x = 36*q+36 ∨ x = 36*q+37 ∨ x = 36*q+38 by omega) with e | e | e | e | e | e
    · exact cst k29_1 (by omega)
    · exact cst k33_1 (by omega)
    · exact cst k36_1 (by omega)
    · exact cst k38_1 (by omega)
    · exact cst k42_1 (by omega)
    · exact cst k44_1 (by omega)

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
    (f6 q (by omega)).1
    (f7 q (by omega)).1
    (f7 q (by omega)).2.1
    (f8 q (by omega)).1
    (f8 q (by omega)).2.2
    (f10 q (by omega)).1
    (f11 q (by omega)).1
    (f11 q (by omega)).2.2
    (f12 q (by omega)).1
    (f12 q (by omega)).2.2
    (f13 q (by omega)).1
    (f13 q (by omega)).2.1
    (f13 q (by omega)).2.2
    (f14 q (by omega)).1
    (f14 q (by omega)).2.2
    (f15 q (by omega)).1
    (f16 q (by omega)).1
    (f16 q (by omega)).2.1
    (f17 q (by omega)).1
    (f18 q (by omega)).1
    (f19 q (by omega)).1
    (f19 q (by omega)).2.2
    (f20 q (by omega)).1
    (f21 q (by omega)).1
    (f28 q (by omega)).1
    (f29 q (by omega)).2
    (f31 q (by omega)).1
    (f33 q (by omega)).2
    (f34 q (by omega)).1
    (f36 q (by omega)).2
    (f37 q (by omega)).1
    (f38 q (by omega)).2
    (f40 q (by omega)).1
    (f42 q (by omega)).2
    (f43 q (by omega)).1
    (f44 q (by omega)).2
    x hx

end C3.E
end

section
open Equiv
namespace C3.E
open C7

set_option maxHeartbeats 4000000 in
theorem conn0 (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (36*q+33) x → R x (ph q 0 x)) :
    ∀ y, dom (36*q+33) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 3*q → R (3 + 2*j) (9*q+10 + 1*j) := by
    intro j hj
    exact cst (st (3 + 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 3*q → R (9*q+7 - 1*j) (36*q+30 - 2*j) := by
    intro j hj
    exact cst (st (9*q+7 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 3*q → R (27*q+23 - 1*j) (27*q+26 + 1*j) := by
    intro j hj
    exact cst (st (27*q+23 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 3*q → R (36*q+29 - 2*j) (9*q+6 - 1*j) := by
    intro j hj
    exact cst (st (36*q+29 - 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 3*q → R (9*q+10 + 1*j) (4 + 2*j) := by
    intro j hj
    exact cst (st (9*q+10 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 3*q → R (27*q+27 + 1*j) (27*q+23 - 1*j) := by
    intro j hj
    exact cst (st (27*q+27 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 3*q → R (36*q+30 - 2*j) (15*q+12 - 1*j) := by
    intro j hj
    exact cst (st (36*q+30 - 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 3*q → R (15*q+15 + 1*j) (3 + 2*j) := by
    intro j hj
    exact cst (st (15*q+15 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 3*q → R (21*q+21 + 1*j) (21*q+18 - 1*j) := by
    intro j hj
    exact cst (st (21*q+21 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 3*q → R (4 + 2*j) (15*q+16 + 1*j) := by
    intro j hj
    exact cst (st (4 + 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 3*q → R (15*q+12 - 1*j) (36*q+29 - 2*j) := by
    intro j hj
    exact cst (st (15*q+12 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 3*q → R (21*q+17 - 1*j) (21*q+21 + 1*j) := by
    intro j hj
    exact cst (st (21*q+17 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 0 < 3*q-1 → R (3 + 2*(j+0)) (3 + 2*(j+1)) := by
    intro j hj
    have w0 : R (3 + 2*(j+0)) (9*q+10 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+10 + 1*(j+0)) (4 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (4 + 2*(j+0)) (15*q+16 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+16 + 1*(j+0)) (3 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G0_0_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (3 + 2*(0)) (3 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 0 < 3*q-1 → R (9*q+7 - 1*(j+0)) (9*q+7 - 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+7 - 1*(j+0)) (36*q+30 - 2*(j+0)) := cst (e0_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+30 - 2*(j+0)) (15*q+12 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+12 - 1*(j+0)) (36*q+29 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+29 - 2*(j+0)) (9*q+6 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G0_1_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (9*q+7 - 1*(0)) (9*q+7 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 3*q → R (27*q+23 - 1*(j+1)) (27*q+23 - 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+23 - 1*(j+1)) (27*q+26 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+26 + 1*(j+1)) (27*q+23 - 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (27*q+23 - 1*(0)) (27*q+23 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < 3*q-1 → R (36*q+29 - 2*(j+0)) (36*q+29 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+29 - 2*(j+0)) (9*q+6 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+6 - 1*(j+0)) (36*q+30 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+30 - 2*(j+1)) (15*q+12 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+12 - 1*(j+1)) (36*q+29 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (36*q+29 - 2*(0)) (36*q+29 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 0 < 3*q-1 → R (9*q+10 + 1*(j+0)) (9*q+10 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+10 + 1*(j+0)) (4 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (4 + 2*(j+0)) (15*q+16 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+16 + 1*(j+0)) (3 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (3 + 2*(j+1)) (9*q+10 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G1_1_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (9*q+10 + 1*(0)) (9*q+10 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 3*q → R (27*q+27 + 1*(j+1)) (27*q+27 + 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+27 + 1*(j+1)) (27*q+23 - 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+23 - 1*(j+1)) (27*q+26 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (27*q+27 + 1*(0)) (27*q+27 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 3*q-1 → R (36*q+30 - 2*(j+0)) (36*q+30 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+30 - 2*(j+0)) (15*q+12 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+12 - 1*(j+0)) (36*q+29 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+29 - 2*(j+0)) (9*q+6 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+6 - 1*(j+0)) (36*q+30 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (36*q+30 - 2*(0)) (36*q+30 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 0 < 3*q-1 → R (15*q+15 + 1*(j+0)) (15*q+15 + 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+15 + 1*(j+0)) (3 + 2*(j+0)) := cst (e2_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (3 + 2*(j+0)) (9*q+10 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+10 + 1*(j+0)) (4 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (4 + 2*(j+0)) (15*q+16 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G2_1_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (15*q+15 + 1*(0)) (15*q+15 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 1 < 3*q → R (21*q+21 + 1*(j+1)) (21*q+21 + 1*(j+0)) := by
    intro j hj
    have w0 : R (21*q+21 + 1*(j+1)) (21*q+18 - 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+18 - 1*(j+1)) (21*q+21 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G2_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (21*q+21 + 1*(0)) (21*q+21 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 3*q-1 → R (4 + 2*(j+0)) (4 + 2*(j+1)) := by
    intro j hj
    have w0 : R (4 + 2*(j+0)) (15*q+16 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+16 + 1*(j+0)) (3 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (3 + 2*(j+1)) (9*q+10 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+10 + 1*(j+1)) (4 + 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (4 + 2*(0)) (4 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 0 < 3*q-1 → R (15*q+12 - 1*(j+0)) (15*q+12 - 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+12 - 1*(j+0)) (36*q+29 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+29 - 2*(j+0)) (9*q+6 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+6 - 1*(j+0)) (36*q+30 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+30 - 2*(j+1)) (15*q+12 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G3_1_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (15*q+12 - 1*(0)) (15*q+12 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 1 < 3*q → R (21*q+17 - 1*(j+1)) (21*q+17 - 1*(j+0)) := by
    intro j hj
    have w0 : R (21*q+17 - 1*(j+1)) (21*q+21 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+21 + 1*(j+1)) (21*q+18 - 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G3_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (21*q+17 - 1*(0)) (21*q+17 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (12*q+12) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l12 q (by omega)).1 : R (2) (12*q+12))
  have n2 : R 2 (30*q+30) := tr n0 (hR.symm (cst (st (30*q+30) (by unfold dom; omega)) rfl (l8 q (by omega)).2.2 : R (30*q+30) (2)))
  have n3 : R 2 (21*q+20) := tr n1 (cst (st (12*q+12) (by unfold dom; omega)) rfl (l11 q (by omega)).2.2 : R (12*q+12) (21*q+20))
  have n4 : R 2 (6*q+7) := tr n2 (hR.symm (cst (st (6*q+7) (by unfold dom; omega)) rfl (l7 q (by omega)).2.1 : R (6*q+7) (30*q+30)))
  have n5 : R 2 (15*q+14) := tr n3 (cst (st (21*q+20) (by unfold dom; omega)) rfl (l20 q (by omega)).1 : R (21*q+20) (15*q+14))
  have n6 : R 2 (30*q+31) := tr n4 (hR.symm (cst (e1_0 (3*q-1) (by omega)) (by omega) (by omega) : R (30*q+31) (6*q+7)))
  have n7 : R 2 (9*q+9) := tr n5 (cst (st (15*q+14) (by unfold dom; omega)) rfl (l14 q (by omega)).1 : R (15*q+14) (9*q+9))
  have n8 : R 2 (36*q+29) := tr n6 (hR.symm (cst (G1_0_0 (3*q-1) (by omega)) (by omega) (by omega) : R (36*q+29) (30*q+31)))
  have n9 : R 2 (30*q+27) := tr n7 (cst (st (9*q+9) (by unfold dom; omega)) rfl (l13 q (by omega)).2.1 : R (9*q+9) (30*q+27))
  have n10 : R 2 (15*q+12) := tr n8 (hR.symm (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (15*q+12) (36*q+29)))
  have n11 : R 2 (6*q+4) := tr n9 (cst (st (30*q+27) (by unfold dom; omega)) rfl (l19 q (by omega)).2.2 : R (30*q+27) (6*q+4))
  have n12 : R 2 (36*q+30) := tr n10 (hR.symm (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (36*q+30) (15*q+12)))
  have n13 : R 2 (15*q+13) := tr n11 (cst (st (6*q+4) (by unfold dom; omega)) rfl (l17 q (by omega)).1 : R (6*q+4) (15*q+13))
  have n14 : R 2 (9*q+7) := tr n12 (hR.symm (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (9*q+7) (36*q+30)))
  have n15 : R 2 (27*q+25) := tr n13 (cst (st (15*q+13) (by unfold dom; omega)) rfl (l10 q (by omega)).1 : R (15*q+13) (27*q+25))
  have n16 : R 2 (24*q+22) := tr n14 (hR.symm (cst (st (24*q+22) (by unfold dom; omega)) rfl (l18 q (by omega)).1 : R (24*q+22) (9*q+7)))
  have n17 : R 2 (21*q+19) := tr n15 (cst (st (27*q+25) (by unfold dom; omega)) rfl (l21 q (by omega)).1 : R (27*q+25) (21*q+19))
  have n18 : R 2 (36*q+36) := tr n16 (hR.symm (cst (st (36*q+36) (by unfold dom; omega)) rfl (l38 q (by omega)).2 : R (36*q+36) (24*q+22)))
  have n19 : R 2 (36*q+34) := tr n17 (cst (st (21*q+19) (by unfold dom; omega)) rfl (l31 q (by omega)).1 : R (21*q+19) (36*q+34))
  have n20 : R 2 (12*q+11) := tr n18 (hR.symm (cst (st (12*q+11) (by unfold dom; omega)) rfl (l37 q (by omega)).1 : R (12*q+11) (36*q+36)))
  have n21 : R 2 (9*q+8) := tr n19 (cst (st (36*q+34) (by unfold dom; omega)) rfl (l33 q (by omega)).2 : R (36*q+34) (9*q+8))
  have n22 : R 2 (36*q+37) := tr n20 (hR.symm (cst (st (36*q+37) (by unfold dom; omega)) rfl (l42 q (by omega)).2 : R (36*q+37) (12*q+11)))
  have n23 : R 2 (24*q+21) := tr n21 (cst (st (9*q+8) (by unfold dom; omega)) rfl (l11 q (by omega)).1 : R (9*q+8) (24*q+21))
  have n24 : R 2 (30*q+28) := tr n22 (hR.symm (cst (st (30*q+28) (by unfold dom; omega)) rfl (l40 q (by omega)).1 : R (30*q+28) (36*q+37)))
  have n25 : R 2 (24*q+23) := tr n23 (cst (st (24*q+21) (by unfold dom; omega)) rfl (l12 q (by omega)).2.2 : R (24*q+21) (24*q+23))
  have n26 : R 2 (36*q+38) := tr n24 (hR.symm (cst (st (36*q+38) (by unfold dom; omega)) rfl (l44 q (by omega)).2 : R (36*q+38) (30*q+28)))
  have n27 : R 2 (30*q+26) := tr n25 (cst (st (24*q+23) (by unfold dom; omega)) rfl (l6 q (by omega)).1 : R (24*q+23) (30*q+26))
  have n28 : R 2 (30*q+29) := tr n26 (hR.symm (cst (st (30*q+29) (by unfold dom; omega)) rfl (l43 q (by omega)).1 : R (30*q+29) (36*q+38)))
  have n29 : R 2 (27*q+27) := tr n27 (hR.symm (cst (G1_2_0 (3*q-1) (by omega)) (by omega) (by omega) : R (27*q+27) (30*q+26)))
  have n30 : R 2 (36*q+35) := tr n28 (hR.symm (cst (st (36*q+35) (by unfold dom; omega)) rfl (l36 q (by omega)).2 : R (36*q+35) (30*q+29)))
  have n31 : R 2 (27*q+23) := tr n29 (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (27*q+27) (27*q+23))
  have n32 : R 2 (36*q+31) := tr n30 (hR.symm (cst (st (36*q+31) (by unfold dom; omega)) rfl (l34 q (by omega)).1 : R (36*q+31) (36*q+35)))
  have n33 : R 2 (27*q+26) := tr n31 (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (27*q+23) (27*q+26))
  have n34 : R 2 (18*q+15) := tr n32 (hR.symm (cst (st (18*q+15) (by unfold dom; omega)) rfl (l16 q (by omega)).1 : R (18*q+15) (36*q+31)))
  have n35 : R 2 (18*q+17) := tr n33 (cst (st (27*q+26) (by unfold dom; omega)) rfl (l15 q (by omega)).1 : R (27*q+26) (18*q+17))
  have n36 : R 2 (6*q+2) := tr n34 (hR.symm (cst (e3_0 (3*q-1) (by omega)) (by omega) (by omega) : R (6*q+2) (18*q+15)))
  have n37 : R 2 (36*q+33) := tr n35 (cst (st (18*q+17) (by unfold dom; omega)) rfl (l28 q (by omega)).1 : R (18*q+17) (36*q+33))
  have n38 : R 2 (4) := tr n36 (hR.symm (cst (G3_0_0 (3*q-1) (by omega)) (by omega) (by omega) : R (4) (6*q+2)))
  have n39 : R 2 (18*q+16) := tr n37 (cst (st (36*q+33) (by unfold dom; omega)) rfl (l29 q (by omega)).2 : R (36*q+33) (18*q+16))
  have n40 : R 2 (9*q+10) := tr n38 (hR.symm (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (9*q+10) (4)))
  have n41 : R 2 (18*q+18) := tr n39 (cst (st (18*q+16) (by unfold dom; omega)) rfl (l16 q (by omega)).2.1 : R (18*q+16) (18*q+18))
  have n42 : R 2 (3) := tr n40 (hR.symm (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (3) (9*q+10)))
  have n43 : R 2 (21*q+17) := tr n41 (hR.symm (cst (G3_2_0 (3*q-1) (by omega)) (by omega) (by omega) : R (21*q+17) (18*q+18)))
  have n44 : R 2 (15*q+15) := tr n42 (hR.symm (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (15*q+15) (3)))
  have n45 : R 2 (21*q+21) := tr n43 (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (21*q+17) (21*q+21))
  have n46 : R 2 (6*q+6) := tr n44 (hR.symm (cst (st (6*q+6) (by unfold dom; omega)) rfl (l13 q (by omega)).1 : R (6*q+6) (15*q+15)))
  have n47 : R 2 (21*q+18) := tr n45 (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (21*q+21) (21*q+18))
  have n48 : R 2 (12*q+10) := tr n46 (hR.symm (cst (st (12*q+10) (by unfold dom; omega)) rfl (l19 q (by omega)).1 : R (12*q+10) (6*q+6)))
  have n49 : R 2 (27*q+24) := tr n47 (cst (st (21*q+18) (by unfold dom; omega)) rfl (l13 q (by omega)).2.2 : R (21*q+18) (27*q+24))
  have n50 : R 2 (6*q+3) := tr n48 (hR.symm (cst (st (6*q+3) (by unfold dom; omega)) rfl (l7 q (by omega)).1 : R (6*q+3) (12*q+10)))
  have n51 : R 2 (6*q+5) := tr n49 (cst (st (27*q+24) (by unfold dom; omega)) rfl (l14 q (by omega)).2.2 : R (27*q+24) (6*q+5))
  have A0_0 : ∀ j, j < 3*q → R 2 (3 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n42 (cst (G0_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_1 : ∀ j, j < 3*q → R 2 (9*q+7 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n14 (cst (G0_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_2 : ∀ j, j < 3*q → R 2 (27*q+23 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n31 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < 3*q → R 2 (36*q+29 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n8 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < 3*q → R 2 (9*q+10 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n40 (cst (G1_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_2 : ∀ j, j < 3*q → R 2 (27*q+27 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n29 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 3*q → R 2 (36*q+30 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n12 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < 3*q → R 2 (15*q+15 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n44 (cst (G2_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_2 : ∀ j, j < 3*q → R 2 (21*q+21 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n45 (cst (G2_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_0 : ∀ j, j < 3*q → R 2 (4 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n38 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_1 : ∀ j, j < 3*q → R 2 (15*q+12 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n10 (cst (G3_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_2 : ∀ j, j < 3*q → R 2 (21*q+17 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n43 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
  exact cov0 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n25 n50 n4 n51 n2 n13 n21 n1 n0 n23 n46 n7 n47 n5 n49 n33 n34 n39 n11 n16 n48 n9 n3 n15 n35 n37 n17 n19 n32 n30 n20 n18 n24 n22 n28 n26

end C3.E
end

section
open Equiv
namespace C3.E
open C7

/-- Every dart of a ring vertex of parity 1 lies on a ladder or in the core. -/
lemma cov1 (q : ℕ) (hq : 5 ≤ q) (P : ℕ → Prop)
    (h0_0 : ∀ j, j < 3*q → P (3 + 2*j))
    (h0_1 : ∀ j, j < 3*q → P (9*q+7 - 1*j))
    (h0_2 : ∀ j, j < 3*q → P (27*q+23 - 1*j))
    (h1_0 : ∀ j, j < 3*q → P (36*q+29 - 2*j))
    (h1_1 : ∀ j, j < 3*q → P (9*q+10 + 1*j))
    (h1_2 : ∀ j, j < 3*q → P (27*q+27 + 1*j))
    (h2_0 : ∀ j, j < 3*q → P (36*q+30 - 2*j))
    (h2_1 : ∀ j, j < 3*q → P (15*q+15 + 1*j))
    (h2_2 : ∀ j, j < 3*q → P (21*q+21 + 1*j))
    (h3_0 : ∀ j, j < 3*q → P (4 + 2*j))
    (h3_1 : ∀ j, j < 3*q → P (15*q+12 - 1*j))
    (h3_2 : ∀ j, j < 3*q → P (21*q+17 - 1*j))
    (k4_0 : P (6*q+3)) (k4_1 : P (30*q+28)) (k5_0 : P (30*q+30)) (k5_1 : P (18*q+15)) (k5_2 : P (24*q+21)) (k7_2 : P (24*q+23)) (k10_1 : P (12*q+12)) (k10_2 : P (9*q+8)) (k16_2 : P (2)) (k17_1 : P (9*q+9)) (k17_2 : P (21*q+20)) (k18_1 : P (21*q+18)) (k18_2 : P (27*q+26)) (k19_1 : P (30*q+29)) (k21_1 : P (30*q+27)) (k21_2 : P (15*q+14)) (k22_0 : P (12*q+10)) (k23_0 : P (21*q+19)) (k24_0 : P (24*q+22)) (k24_2 : P (27*q+24)) (k25_0 : P (36*q+31)) (k26_0 : P (6*q+4)) (k26_2 : P (6*q+6)) (k27_0 : P (15*q+13)) (k29_0 : P (18*q+17)) (k30_1 : P (36*q+33)) (k31_1 : P (36*q+34)) (k32_0 : P (27*q+25)) (k34_1 : P (36*q+35)) (k35_0 : P (18*q+16)) (k38_0 : P (12*q+11)) (k39_1 : P (36*q+36)) (k40_1 : P (36*q+37)) (k41_0 : P (6*q+7)) (k44_0 : P (6*q+5)) (k45_1 : P (36*q+38))
    (x : ℕ) (hx : dom (36*q+33) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 4) ∨ (4 ≤ x ∧ x < 6*q+2) ∨ (6*q+2 ≤ x ∧ x < 6*q+8) ∨ (6*q+8 ≤ x ∧ x < 9*q+8) ∨ (9*q+8 ≤ x ∧ x < 9*q+10) ∨ (9*q+10 ≤ x ∧ x < 12*q+10) ∨ (12*q+10 ≤ x ∧ x < 12*q+13) ∨ (12*q+13 ≤ x ∧ x < 15*q+13) ∨ (15*q+13 ≤ x ∧ x < 15*q+15) ∨ (15*q+15 ≤ x ∧ x < 18*q+15) ∨ (18*q+15 ≤ x ∧ x < 18*q+18) ∨ (18*q+18 ≤ x ∧ x < 21*q+18) ∨ (21*q+18 ≤ x ∧ x < 21*q+21) ∨ (21*q+21 ≤ x ∧ x < 24*q+21) ∨ (24*q+21 ≤ x ∧ x < 24*q+24) ∨ (24*q+24 ≤ x ∧ x < 27*q+24) ∨ (27*q+24 ≤ x ∧ x < 27*q+27) ∨ (27*q+27 ≤ x ∧ x < 30*q+27) ∨ (30*q+27 ≤ x ∧ x < 30*q+32) ∨ (30*q+32 ≤ x ∧ x < 36*q+30) ∨ (36*q+30 ≤ x ∧ x < 36*q+32) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 by omega) with e | e
      · exact cst k16_2 (by omega)
      · exact cst (h0_0 (0) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h3_0 ((x-(4))/2) (by omega)) (by omega)
      · exact cst (h0_0 ((x-(3))/2) (by omega)) (by omega)
      · exact cst (h3_0 ((x-(4))/2) (by omega)) (by omega)
      · exact cst (h0_0 ((x-(3))/2) (by omega)) (by omega)
    · rcases (show x = 6*q+2 ∨ x = 6*q+3 ∨ x = 6*q+4 ∨ x = 6*q+5 ∨ x = 6*q+6 ∨ x = 6*q+7 by omega) with e | e | e | e | e | e
      · exact cst (h3_0 (3*q-1) (by omega)) (by omega)
      · exact cst k4_0 (by omega)
      · exact cst k26_0 (by omega)
      · exact cst k44_0 (by omega)
      · exact cst k26_2 (by omega)
      · exact cst k41_0 (by omega)
    · exact cst (h0_1 (((9*q+7)-x)) (by omega)) (by omega)
    · rcases (show x = 9*q+8 ∨ x = 9*q+9 by omega) with e | e
      · exact cst k10_2 (by omega)
      · exact cst k17_1 (by omega)
    · exact cst (h1_1 ((x-(9*q+10))) (by omega)) (by omega)
    · rcases (show x = 12*q+10 ∨ x = 12*q+11 ∨ x = 12*q+12 by omega) with e | e | e
      · exact cst k22_0 (by omega)
      · exact cst k38_0 (by omega)
      · exact cst k10_1 (by omega)
    · exact cst (h3_1 (((15*q+12)-x)) (by omega)) (by omega)
    · rcases (show x = 15*q+13 ∨ x = 15*q+14 by omega) with e | e
      · exact cst k27_0 (by omega)
      · exact cst k21_2 (by omega)
    · exact cst (h2_1 ((x-(15*q+15))) (by omega)) (by omega)
    · rcases (show x = 18*q+15 ∨ x = 18*q+16 ∨ x = 18*q+17 by omega) with e | e | e
      · exact cst k5_1 (by omega)
      · exact cst k35_0 (by omega)
      · exact cst k29_0 (by omega)
    · exact cst (h3_2 (((21*q+17)-x)) (by omega)) (by omega)
    · rcases (show x = 21*q+18 ∨ x = 21*q+19 ∨ x = 21*q+20 by omega) with e | e | e
      · exact cst k18_1 (by omega)
      · exact cst k23_0 (by omega)
      · exact cst k17_2 (by omega)
    · exact cst (h2_2 ((x-(21*q+21))) (by omega)) (by omega)
    · rcases (show x = 24*q+21 ∨ x = 24*q+22 ∨ x = 24*q+23 by omega) with e | e | e
      · exact cst k5_2 (by omega)
      · exact cst k24_0 (by omega)
      · exact cst k7_2 (by omega)
    · exact cst (h0_2 (((27*q+23)-x)) (by omega)) (by omega)
    · rcases (show x = 27*q+24 ∨ x = 27*q+25 ∨ x = 27*q+26 by omega) with e | e | e
      · exact cst k24_2 (by omega)
      · exact cst k32_0 (by omega)
      · exact cst k18_2 (by omega)
    · exact cst (h1_2 ((x-(27*q+27))) (by omega)) (by omega)
    · rcases (show x = 30*q+27 ∨ x = 30*q+28 ∨ x = 30*q+29 ∨ x = 30*q+30 ∨ x = 30*q+31 by omega) with e | e | e | e | e
      · exact cst k21_1 (by omega)
      · exact cst k4_1 (by omega)
      · exact cst k19_1 (by omega)
      · exact cst k5_0 (by omega)
      · exact cst (h1_0 (3*q-1) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h2_0 (((36*q+30)-x)/2) (by omega)) (by omega)
      · exact cst (h1_0 (((36*q+29)-x)/2) (by omega)) (by omega)
      · exact cst (h2_0 (((36*q+30)-x)/2) (by omega)) (by omega)
      · exact cst (h1_0 (((36*q+29)-x)/2) (by omega)) (by omega)
    · rcases (show x = 36*q+30 ∨ x = 36*q+31 by omega) with e | e
      · exact cst (h2_0 (0) (by omega)) (by omega)
      · exact cst k25_0 (by omega)
  · rcases (show x = 36*q+33 ∨ x = 36*q+34 ∨ x = 36*q+35 ∨ x = 36*q+36 ∨ x = 36*q+37 ∨ x = 36*q+38 by omega) with e | e | e | e | e | e
    · exact cst k30_1 (by omega)
    · exact cst k31_1 (by omega)
    · exact cst k34_1 (by omega)
    · exact cst k39_1 (by omega)
    · exact cst k40_1 (by omega)
    · exact cst k45_1 (by omega)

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
    (f4 q (by omega)).1
    (f4 q (by omega)).2.1
    (f5 q (by omega)).1
    (f5 q (by omega)).2.1
    (f5 q (by omega)).2.2
    (f7 q (by omega)).2.2
    (f10 q (by omega)).2.1
    (f10 q (by omega)).2.2
    (f16 q (by omega)).2.2
    (f17 q (by omega)).2.1
    (f17 q (by omega)).2.2
    (f18 q (by omega)).2.1
    (f18 q (by omega)).2.2
    (f19 q (by omega)).2.1
    (f21 q (by omega)).2.1
    (f21 q (by omega)).2.2
    (f22 q (by omega)).1
    (f23 q (by omega)).1
    (f24 q (by omega)).1
    (f24 q (by omega)).2.2
    (f25 q (by omega)).1
    (f26 q (by omega)).1
    (f26 q (by omega)).2.2
    (f27 q (by omega)).1
    (f29 q (by omega)).1
    (f30 q (by omega)).2
    (f31 q (by omega)).2
    (f32 q (by omega)).1
    (f34 q (by omega)).2
    (f35 q (by omega)).1
    (f38 q (by omega)).1
    (f39 q (by omega)).2
    (f40 q (by omega)).2
    (f41 q (by omega)).1
    (f44 q (by omega)).1
    (f45 q (by omega)).2
    x hx

end C3.E
end

section
open Equiv
namespace C3.E
open C7

set_option maxHeartbeats 4000000 in
theorem conn1 (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (36*q+33) x → R x (ph q 1 x)) :
    ∀ y, dom (36*q+33) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 3*q → R (3 + 2*j) (9*q+10 + 1*j) := by
    intro j hj
    exact cst (st (3 + 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) 1 (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 3*q → R (9*q+7 - 1*j) (36*q+30 - 2*j) := by
    intro j hj
    exact cst (st (9*q+7 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 1 (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 3*q → R (27*q+23 - 1*j) (27*q+26 + 1*j) := by
    intro j hj
    exact cst (st (27*q+23 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 1 (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 3*q → R (36*q+29 - 2*j) (9*q+6 - 1*j) := by
    intro j hj
    exact cst (st (36*q+29 - 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) 1 (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 3*q → R (9*q+10 + 1*j) (4 + 2*j) := by
    intro j hj
    exact cst (st (9*q+10 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 1 (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 3*q → R (27*q+27 + 1*j) (27*q+23 - 1*j) := by
    intro j hj
    exact cst (st (27*q+27 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 1 (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 3*q → R (36*q+30 - 2*j) (15*q+12 - 1*j) := by
    intro j hj
    exact cst (st (36*q+30 - 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) 1 (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 3*q → R (15*q+15 + 1*j) (3 + 2*j) := by
    intro j hj
    exact cst (st (15*q+15 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 1 (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 3*q → R (21*q+21 + 1*j) (21*q+18 - 1*j) := by
    intro j hj
    exact cst (st (21*q+21 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 1 (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 3*q → R (4 + 2*j) (15*q+16 + 1*j) := by
    intro j hj
    exact cst (st (4 + 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) 1 (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 3*q → R (15*q+12 - 1*j) (36*q+29 - 2*j) := by
    intro j hj
    exact cst (st (15*q+12 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 1 (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 3*q → R (21*q+17 - 1*j) (21*q+21 + 1*j) := by
    intro j hj
    exact cst (st (21*q+17 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 1 (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 0 < 3*q-1 → R (3 + 2*(j+0)) (3 + 2*(j+1)) := by
    intro j hj
    have w0 : R (3 + 2*(j+0)) (9*q+10 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+10 + 1*(j+0)) (4 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (4 + 2*(j+0)) (15*q+16 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+16 + 1*(j+0)) (3 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G0_0_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (3 + 2*(0)) (3 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 0 < 3*q-1 → R (9*q+7 - 1*(j+0)) (9*q+7 - 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+7 - 1*(j+0)) (36*q+30 - 2*(j+0)) := cst (e0_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+30 - 2*(j+0)) (15*q+12 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+12 - 1*(j+0)) (36*q+29 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+29 - 2*(j+0)) (9*q+6 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G0_1_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (9*q+7 - 1*(0)) (9*q+7 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 3*q → R (27*q+23 - 1*(j+1)) (27*q+23 - 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+23 - 1*(j+1)) (27*q+26 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+26 + 1*(j+1)) (27*q+23 - 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (27*q+23 - 1*(0)) (27*q+23 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < 3*q-1 → R (36*q+29 - 2*(j+0)) (36*q+29 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+29 - 2*(j+0)) (9*q+6 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+6 - 1*(j+0)) (36*q+30 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+30 - 2*(j+1)) (15*q+12 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+12 - 1*(j+1)) (36*q+29 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (36*q+29 - 2*(0)) (36*q+29 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 0 < 3*q-1 → R (9*q+10 + 1*(j+0)) (9*q+10 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+10 + 1*(j+0)) (4 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (4 + 2*(j+0)) (15*q+16 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+16 + 1*(j+0)) (3 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (3 + 2*(j+1)) (9*q+10 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G1_1_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (9*q+10 + 1*(0)) (9*q+10 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 3*q → R (27*q+27 + 1*(j+1)) (27*q+27 + 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+27 + 1*(j+1)) (27*q+23 - 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+23 - 1*(j+1)) (27*q+26 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (27*q+27 + 1*(0)) (27*q+27 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 3*q-1 → R (36*q+30 - 2*(j+0)) (36*q+30 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+30 - 2*(j+0)) (15*q+12 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+12 - 1*(j+0)) (36*q+29 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+29 - 2*(j+0)) (9*q+6 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+6 - 1*(j+0)) (36*q+30 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (36*q+30 - 2*(0)) (36*q+30 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 0 < 3*q-1 → R (15*q+15 + 1*(j+0)) (15*q+15 + 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+15 + 1*(j+0)) (3 + 2*(j+0)) := cst (e2_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (3 + 2*(j+0)) (9*q+10 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+10 + 1*(j+0)) (4 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (4 + 2*(j+0)) (15*q+16 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G2_1_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (15*q+15 + 1*(0)) (15*q+15 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 1 < 3*q → R (21*q+21 + 1*(j+1)) (21*q+21 + 1*(j+0)) := by
    intro j hj
    have w0 : R (21*q+21 + 1*(j+1)) (21*q+18 - 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+18 - 1*(j+1)) (21*q+21 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G2_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (21*q+21 + 1*(0)) (21*q+21 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 3*q-1 → R (4 + 2*(j+0)) (4 + 2*(j+1)) := by
    intro j hj
    have w0 : R (4 + 2*(j+0)) (15*q+16 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+16 + 1*(j+0)) (3 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (3 + 2*(j+1)) (9*q+10 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+10 + 1*(j+1)) (4 + 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (4 + 2*(0)) (4 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 0 < 3*q-1 → R (15*q+12 - 1*(j+0)) (15*q+12 - 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+12 - 1*(j+0)) (36*q+29 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+29 - 2*(j+0)) (9*q+6 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+6 - 1*(j+0)) (36*q+30 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+30 - 2*(j+1)) (15*q+12 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G3_1_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (15*q+12 - 1*(0)) (15*q+12 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 1 < 3*q → R (21*q+17 - 1*(j+1)) (21*q+17 - 1*(j+0)) := by
    intro j hj
    have w0 : R (21*q+17 - 1*(j+1)) (21*q+21 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+21 + 1*(j+1)) (21*q+18 - 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G3_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (21*q+17 - 1*(0)) (21*q+17 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (18*q+17) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l16 q (by omega)).2.2 : R (2) (18*q+17))
  have n2 : R 2 (36*q+35) := tr n0 (hR.symm (cst (st (36*q+35) (by unfold dom; omega)) rfl (l34 q (by omega)).2 : R (36*q+35) (2)))
  have n3 : R 2 (36*q+33) := tr n1 (cst (st (18*q+17) (by unfold dom; omega)) rfl (l29 q (by omega)).1 : R (18*q+17) (36*q+33))
  have n4 : R 2 (18*q+16) := tr n2 (hR.symm (cst (st (18*q+16) (by unfold dom; omega)) rfl (l35 q (by omega)).1 : R (18*q+16) (36*q+35)))
  have n5 : R 2 (27*q+25) := tr n3 (cst (st (36*q+33) (by unfold dom; omega)) rfl (l30 q (by omega)).2 : R (36*q+33) (27*q+25))
  have n6 : R 2 (36*q+36) := tr n4 (hR.symm (cst (st (36*q+36) (by unfold dom; omega)) rfl (l39 q (by omega)).2 : R (36*q+36) (18*q+16)))
  have n7 : R 2 (36*q+34) := tr n5 (cst (st (27*q+25) (by unfold dom; omega)) rfl (l32 q (by omega)).1 : R (27*q+25) (36*q+34))
  have n8 : R 2 (12*q+11) := tr n6 (hR.symm (cst (st (12*q+11) (by unfold dom; omega)) rfl (l38 q (by omega)).1 : R (12*q+11) (36*q+36)))
  have n9 : R 2 (15*q+14) := tr n7 (cst (st (36*q+34) (by unfold dom; omega)) rfl (l31 q (by omega)).2 : R (36*q+34) (15*q+14))
  have n10 : R 2 (21*q+18) := tr n8 (hR.symm (cst (st (21*q+18) (by unfold dom; omega)) rfl (l18 q (by omega)).2.1 : R (21*q+18) (12*q+11)))
  have n11 : R 2 (6*q+6) := tr n9 (cst (st (15*q+14) (by unfold dom; omega)) rfl (l21 q (by omega)).2.2 : R (15*q+14) (6*q+6))
  have n12 : R 2 (21*q+21) := tr n10 (hR.symm (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (21*q+21) (21*q+18)))
  have n13 : R 2 (12*q+10) := tr n11 (cst (st (6*q+6) (by unfold dom; omega)) rfl (l26 q (by omega)).2.2 : R (6*q+6) (12*q+10))
  have n14 : R 2 (24*q+20) := tr n12 (cst (G2_2_0 (3*q-1) (by omega)) (by omega) (by omega) : R (21*q+21) (24*q+20))
  have n15 : R 2 (21*q+17) := tr n12 (hR.symm (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (21*q+17) (21*q+21)))
  have n16 : R 2 (24*q+22) := tr n13 (cst (st (12*q+10) (by unfold dom; omega)) rfl (l22 q (by omega)).1 : R (12*q+10) (24*q+22))
  have n17 : R 2 (18*q+18) := tr n14 (hR.symm (cst (e3_2 (3*q-1) (by omega)) (by omega) (by omega) : R (18*q+18) (24*q+20)))
  have n18 : R 2 (9*q+9) := tr n16 (cst (st (24*q+22) (by unfold dom; omega)) rfl (l24 q (by omega)).1 : R (24*q+22) (9*q+9))
  have n19 : R 2 (24*q+21) := tr n17 (hR.symm (cst (st (24*q+21) (by unfold dom; omega)) rfl (l5 q (by omega)).2.2 : R (24*q+21) (18*q+18)))
  have n20 : R 2 (30*q+29) := tr n18 (cst (st (9*q+9) (by unfold dom; omega)) rfl (l17 q (by omega)).2.1 : R (9*q+9) (30*q+29))
  have n21 : R 2 (9*q+8) := tr n19 (hR.symm (cst (st (9*q+8) (by unfold dom; omega)) rfl (l10 q (by omega)).2.2 : R (9*q+8) (24*q+21)))
  have n22 : R 2 (24*q+23) := tr n20 (cst (st (30*q+29) (by unfold dom; omega)) rfl (l19 q (by omega)).2.1 : R (30*q+29) (24*q+23))
  have n23 : R 2 (30*q+27) := tr n21 (hR.symm (cst (st (30*q+27) (by unfold dom; omega)) rfl (l21 q (by omega)).2.1 : R (30*q+27) (9*q+8)))
  have n24 : R 2 (30*q+26) := tr n22 (cst (st (24*q+23) (by unfold dom; omega)) rfl (l7 q (by omega)).2.2 : R (24*q+23) (30*q+26))
  have n25 : R 2 (6*q+4) := tr n23 (hR.symm (cst (st (6*q+4) (by unfold dom; omega)) rfl (l26 q (by omega)).1 : R (6*q+4) (30*q+27)))
  have n26 : R 2 (27*q+27) := tr n24 (hR.symm (cst (G1_2_0 (3*q-1) (by omega)) (by omega) (by omega) : R (27*q+27) (30*q+26)))
  have n27 : R 2 (21*q+19) := tr n25 (hR.symm (cst (st (21*q+19) (by unfold dom; omega)) rfl (l23 q (by omega)).1 : R (21*q+19) (6*q+4)))
  have n28 : R 2 (27*q+23) := tr n26 (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (27*q+27) (27*q+23))
  have n29 : R 2 (15*q+13) := tr n27 (hR.symm (cst (st (15*q+13) (by unfold dom; omega)) rfl (l27 q (by omega)).1 : R (15*q+13) (21*q+19)))
  have n30 : R 2 (27*q+26) := tr n28 (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (27*q+23) (27*q+26))
  have n31 : R 2 (27*q+24) := tr n29 (hR.symm (cst (st (27*q+24) (by unfold dom; omega)) rfl (l24 q (by omega)).2.2 : R (27*q+24) (15*q+13)))
  have n32 : R 2 (15*q+15) := tr n30 (cst (st (27*q+26) (by unfold dom; omega)) rfl (l18 q (by omega)).2.2 : R (27*q+26) (15*q+15))
  have n33 : R 2 (21*q+20) := tr n31 (hR.symm (cst (st (21*q+20) (by unfold dom; omega)) rfl (l17 q (by omega)).2.2 : R (21*q+20) (27*q+24)))
  have n34 : R 2 (18*q+14) := tr n32 (cst (G2_1_0 (3*q-1) (by omega)) (by omega) (by omega) : R (15*q+15) (18*q+14))
  have n35 : R 2 (3) := tr n32 (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (15*q+15) (3))
  have n36 : R 2 (12*q+12) := tr n33 (hR.symm (cst (st (12*q+12) (by unfold dom; omega)) rfl (l10 q (by omega)).2.1 : R (12*q+12) (21*q+20)))
  have n37 : R 2 (6*q+1) := tr n34 (cst (e2_1 (3*q-1) (by omega)) (by omega) (by omega) : R (18*q+14) (6*q+1))
  have n38 : R 2 (9*q+10) := tr n35 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (3) (9*q+10))
  have n39 : R 2 (30*q+30) := tr n36 (hR.symm (cst (st (30*q+30) (by unfold dom; omega)) rfl (l5 q (by omega)).1 : R (30*q+30) (12*q+12)))
  have n40 : R 2 (12*q+9) := tr n37 (cst (e0_0 (3*q-1) (by omega)) (by omega) (by omega) : R (6*q+1) (12*q+9))
  have n41 : R 2 (4) := tr n38 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (9*q+10) (4))
  have n42 : R 2 (30*q+28) := tr n39 (hR.symm (cst (st (30*q+28) (by unfold dom; omega)) rfl (l4 q (by omega)).2.1 : R (30*q+28) (30*q+30)))
  have n43 : R 2 (6*q+2) := tr n40 (cst (e1_1 (3*q-1) (by omega)) (by omega) (by omega) : R (12*q+9) (6*q+2))
  have n44 : R 2 (36*q+38) := tr n42 (hR.symm (cst (st (36*q+38) (by unfold dom; omega)) rfl (l45 q (by omega)).2 : R (36*q+38) (30*q+28)))
  have n45 : R 2 (18*q+15) := tr n43 (cst (e3_0 (3*q-1) (by omega)) (by omega) (by omega) : R (6*q+2) (18*q+15))
  have n46 : R 2 (6*q+5) := tr n44 (hR.symm (cst (st (6*q+5) (by unfold dom; omega)) rfl (l44 q (by omega)).1 : R (6*q+5) (36*q+38)))
  have n47 : R 2 (6*q+3) := tr n45 (cst (st (18*q+15) (by unfold dom; omega)) rfl (l5 q (by omega)).2.1 : R (18*q+15) (6*q+3))
  have n48 : R 2 (36*q+37) := tr n46 (hR.symm (cst (st (36*q+37) (by unfold dom; omega)) rfl (l40 q (by omega)).2 : R (36*q+37) (6*q+5)))
  have n49 : R 2 (36*q+31) := tr n47 (cst (st (6*q+3) (by unfold dom; omega)) rfl (l4 q (by omega)).1 : R (6*q+3) (36*q+31))
  have n50 : R 2 (6*q+7) := tr n48 (hR.symm (cst (st (6*q+7) (by unfold dom; omega)) rfl (l41 q (by omega)).1 : R (6*q+7) (36*q+37)))
  have n51 : R 2 (9*q+7) := tr n49 (cst (st (36*q+31) (by unfold dom; omega)) rfl (l25 q (by omega)).1 : R (36*q+31) (9*q+7))
  have n52 : R 2 (30*q+31) := tr n50 (hR.symm (cst (e1_0 (3*q-1) (by omega)) (by omega) (by omega) : R (30*q+31) (6*q+7)))
  have n53 : R 2 (36*q+30) := tr n51 (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (9*q+7) (36*q+30))
  have n54 : R 2 (36*q+29) := tr n52 (hR.symm (cst (G1_0_0 (3*q-1) (by omega)) (by omega) (by omega) : R (36*q+29) (30*q+31)))
  have n55 : R 2 (15*q+12) := tr n53 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (36*q+30) (15*q+12))
  have A0_0 : ∀ j, j < 3*q → R 2 (3 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n35 (cst (G0_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_1 : ∀ j, j < 3*q → R 2 (9*q+7 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n51 (cst (G0_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_2 : ∀ j, j < 3*q → R 2 (27*q+23 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n28 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < 3*q → R 2 (36*q+29 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n54 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < 3*q → R 2 (9*q+10 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n38 (cst (G1_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_2 : ∀ j, j < 3*q → R 2 (27*q+27 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n26 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 3*q → R 2 (36*q+30 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n53 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < 3*q → R 2 (15*q+15 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n32 (cst (G2_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_2 : ∀ j, j < 3*q → R 2 (21*q+21 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n12 (cst (G2_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_0 : ∀ j, j < 3*q → R 2 (4 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n41 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_1 : ∀ j, j < 3*q → R 2 (15*q+12 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n55 (cst (G3_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_2 : ∀ j, j < 3*q → R 2 (21*q+17 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n15 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
  exact cov1 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n47 n42 n39 n45 n19 n22 n36 n21 n0 n18 n33 n10 n30 n20 n23 n9 n13 n27 n16 n31 n49 n25 n11 n29 n1 n3 n7 n5 n2 n4 n8 n6 n48 n50 n46 n44

end C3.E
end

section
open Equiv
namespace C3.E
open C7

/-- Every dart of a ring vertex of parity 2 lies on a ladder or in the core. -/
lemma cov2 (q : ℕ) (hq : 5 ≤ q) (P : ℕ → Prop)
    (h0_0 : ∀ j, j < 3*q → P (3 + 2*j))
    (h0_1 : ∀ j, j < 3*q → P (9*q+7 - 1*j))
    (h0_2 : ∀ j, j < 3*q → P (27*q+23 - 1*j))
    (h1_0 : ∀ j, j < 3*q → P (36*q+29 - 2*j))
    (h1_1 : ∀ j, j < 3*q → P (9*q+10 + 1*j))
    (h1_2 : ∀ j, j < 3*q → P (27*q+27 + 1*j))
    (h2_0 : ∀ j, j < 3*q → P (36*q+30 - 2*j))
    (h2_1 : ∀ j, j < 3*q → P (15*q+15 + 1*j))
    (h2_2 : ∀ j, j < 3*q → P (21*q+21 + 1*j))
    (h3_0 : ∀ j, j < 3*q → P (4 + 2*j))
    (h3_1 : ∀ j, j < 3*q → P (15*q+12 - 1*j))
    (h3_2 : ∀ j, j < 3*q → P (21*q+17 - 1*j))
    (k4_2 : P (2)) (k6_1 : P (6*q+3)) (k6_2 : P (6*q+7)) (k8_1 : P (36*q+31)) (k9_0 : P (18*q+15)) (k9_1 : P (24*q+21)) (k9_2 : P (30*q+30)) (k11_1 : P (15*q+13)) (k12_1 : P (12*q+10)) (k14_1 : P (30*q+28)) (k15_1 : P (27*q+24)) (k15_2 : P (18*q+16)) (k20_1 : P (30*q+27)) (k20_2 : P (21*q+19)) (k22_1 : P (12*q+12)) (k22_2 : P (12*q+11)) (k23_1 : P (21*q+18)) (k23_2 : P (30*q+29)) (k24_1 : P (21*q+20)) (k25_1 : P (9*q+9)) (k25_2 : P (27*q+26)) (k26_1 : P (24*q+23)) (k27_1 : P (6*q+6)) (k27_2 : P (15*q+14)) (k28_1 : P (36*q+33)) (k30_0 : P (9*q+8)) (k32_1 : P (36*q+34)) (k33_0 : P (27*q+25)) (k35_1 : P (36*q+35)) (k36_0 : P (6*q+4)) (k37_1 : P (36*q+36)) (k39_0 : P (18*q+17)) (k41_1 : P (36*q+37)) (k42_0 : P (24*q+22)) (k43_1 : P (36*q+38)) (k45_0 : P (6*q+5))
    (x : ℕ) (hx : dom (36*q+33) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 4) ∨ (4 ≤ x ∧ x < 6*q+2) ∨ (6*q+2 ≤ x ∧ x < 6*q+8) ∨ (6*q+8 ≤ x ∧ x < 9*q+8) ∨ (9*q+8 ≤ x ∧ x < 9*q+10) ∨ (9*q+10 ≤ x ∧ x < 12*q+10) ∨ (12*q+10 ≤ x ∧ x < 12*q+13) ∨ (12*q+13 ≤ x ∧ x < 15*q+13) ∨ (15*q+13 ≤ x ∧ x < 15*q+15) ∨ (15*q+15 ≤ x ∧ x < 18*q+15) ∨ (18*q+15 ≤ x ∧ x < 18*q+18) ∨ (18*q+18 ≤ x ∧ x < 21*q+18) ∨ (21*q+18 ≤ x ∧ x < 21*q+21) ∨ (21*q+21 ≤ x ∧ x < 24*q+21) ∨ (24*q+21 ≤ x ∧ x < 24*q+24) ∨ (24*q+24 ≤ x ∧ x < 27*q+24) ∨ (27*q+24 ≤ x ∧ x < 27*q+27) ∨ (27*q+27 ≤ x ∧ x < 30*q+27) ∨ (30*q+27 ≤ x ∧ x < 30*q+32) ∨ (30*q+32 ≤ x ∧ x < 36*q+30) ∨ (36*q+30 ≤ x ∧ x < 36*q+32) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 by omega) with e | e
      · exact cst k4_2 (by omega)
      · exact cst (h0_0 (0) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h3_0 ((x-(4))/2) (by omega)) (by omega)
      · exact cst (h0_0 ((x-(3))/2) (by omega)) (by omega)
      · exact cst (h3_0 ((x-(4))/2) (by omega)) (by omega)
      · exact cst (h0_0 ((x-(3))/2) (by omega)) (by omega)
    · rcases (show x = 6*q+2 ∨ x = 6*q+3 ∨ x = 6*q+4 ∨ x = 6*q+5 ∨ x = 6*q+6 ∨ x = 6*q+7 by omega) with e | e | e | e | e | e
      · exact cst (h3_0 (3*q-1) (by omega)) (by omega)
      · exact cst k6_1 (by omega)
      · exact cst k36_0 (by omega)
      · exact cst k45_0 (by omega)
      · exact cst k27_1 (by omega)
      · exact cst k6_2 (by omega)
    · exact cst (h0_1 (((9*q+7)-x)) (by omega)) (by omega)
    · rcases (show x = 9*q+8 ∨ x = 9*q+9 by omega) with e | e
      · exact cst k30_0 (by omega)
      · exact cst k25_1 (by omega)
    · exact cst (h1_1 ((x-(9*q+10))) (by omega)) (by omega)
    · rcases (show x = 12*q+10 ∨ x = 12*q+11 ∨ x = 12*q+12 by omega) with e | e | e
      · exact cst k12_1 (by omega)
      · exact cst k22_2 (by omega)
      · exact cst k22_1 (by omega)
    · exact cst (h3_1 (((15*q+12)-x)) (by omega)) (by omega)
    · rcases (show x = 15*q+13 ∨ x = 15*q+14 by omega) with e | e
      · exact cst k11_1 (by omega)
      · exact cst k27_2 (by omega)
    · exact cst (h2_1 ((x-(15*q+15))) (by omega)) (by omega)
    · rcases (show x = 18*q+15 ∨ x = 18*q+16 ∨ x = 18*q+17 by omega) with e | e | e
      · exact cst k9_0 (by omega)
      · exact cst k15_2 (by omega)
      · exact cst k39_0 (by omega)
    · exact cst (h3_2 (((21*q+17)-x)) (by omega)) (by omega)
    · rcases (show x = 21*q+18 ∨ x = 21*q+19 ∨ x = 21*q+20 by omega) with e | e | e
      · exact cst k23_1 (by omega)
      · exact cst k20_2 (by omega)
      · exact cst k24_1 (by omega)
    · exact cst (h2_2 ((x-(21*q+21))) (by omega)) (by omega)
    · rcases (show x = 24*q+21 ∨ x = 24*q+22 ∨ x = 24*q+23 by omega) with e | e | e
      · exact cst k9_1 (by omega)
      · exact cst k42_0 (by omega)
      · exact cst k26_1 (by omega)
    · exact cst (h0_2 (((27*q+23)-x)) (by omega)) (by omega)
    · rcases (show x = 27*q+24 ∨ x = 27*q+25 ∨ x = 27*q+26 by omega) with e | e | e
      · exact cst k15_1 (by omega)
      · exact cst k33_0 (by omega)
      · exact cst k25_2 (by omega)
    · exact cst (h1_2 ((x-(27*q+27))) (by omega)) (by omega)
    · rcases (show x = 30*q+27 ∨ x = 30*q+28 ∨ x = 30*q+29 ∨ x = 30*q+30 ∨ x = 30*q+31 by omega) with e | e | e | e | e
      · exact cst k20_1 (by omega)
      · exact cst k14_1 (by omega)
      · exact cst k23_2 (by omega)
      · exact cst k9_2 (by omega)
      · exact cst (h1_0 (3*q-1) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h2_0 (((36*q+30)-x)/2) (by omega)) (by omega)
      · exact cst (h1_0 (((36*q+29)-x)/2) (by omega)) (by omega)
      · exact cst (h2_0 (((36*q+30)-x)/2) (by omega)) (by omega)
      · exact cst (h1_0 (((36*q+29)-x)/2) (by omega)) (by omega)
    · rcases (show x = 36*q+30 ∨ x = 36*q+31 by omega) with e | e
      · exact cst (h2_0 (0) (by omega)) (by omega)
      · exact cst k8_1 (by omega)
  · rcases (show x = 36*q+33 ∨ x = 36*q+34 ∨ x = 36*q+35 ∨ x = 36*q+36 ∨ x = 36*q+37 ∨ x = 36*q+38 by omega) with e | e | e | e | e | e
    · exact cst k28_1 (by omega)
    · exact cst k32_1 (by omega)
    · exact cst k35_1 (by omega)
    · exact cst k37_1 (by omega)
    · exact cst k41_1 (by omega)
    · exact cst k43_1 (by omega)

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
    (f6 q (by omega)).2.1
    (f6 q (by omega)).2.2
    (f8 q (by omega)).2.1
    (f9 q (by omega)).1
    (f9 q (by omega)).2.1
    (f9 q (by omega)).2.2
    (f11 q (by omega)).2.1
    (f12 q (by omega)).2.1
    (f14 q (by omega)).2.1
    (f15 q (by omega)).2.1
    (f15 q (by omega)).2.2
    (f20 q (by omega)).2.1
    (f20 q (by omega)).2.2
    (f22 q (by omega)).2.1
    (f22 q (by omega)).2.2
    (f23 q (by omega)).2.1
    (f23 q (by omega)).2.2
    (f24 q (by omega)).2.1
    (f25 q (by omega)).2.1
    (f25 q (by omega)).2.2
    (f26 q (by omega)).2.1
    (f27 q (by omega)).2.1
    (f27 q (by omega)).2.2
    (f28 q (by omega)).2
    (f30 q (by omega)).1
    (f32 q (by omega)).2
    (f33 q (by omega)).1
    (f35 q (by omega)).2
    (f36 q (by omega)).1
    (f37 q (by omega)).2
    (f39 q (by omega)).1
    (f41 q (by omega)).2
    (f42 q (by omega)).1
    (f43 q (by omega)).2
    (f45 q (by omega)).1
    x hx

end C3.E
end

section
open Equiv
namespace C3.E
open C7

set_option maxHeartbeats 4000000 in
theorem conn2 (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (36*q+33) x → R x (ph q 2 x)) :
    ∀ y, dom (36*q+33) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 3*q → R (3 + 2*j) (9*q+10 + 1*j) := by
    intro j hj
    exact cst (st (3 + 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) 2 (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 3*q → R (9*q+7 - 1*j) (36*q+30 - 2*j) := by
    intro j hj
    exact cst (st (9*q+7 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 2 (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 3*q → R (27*q+23 - 1*j) (27*q+26 + 1*j) := by
    intro j hj
    exact cst (st (27*q+23 - 1*j) (by unfold dom; omega)) rfl (l0 q (by omega) 2 (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 3*q → R (36*q+29 - 2*j) (9*q+6 - 1*j) := by
    intro j hj
    exact cst (st (36*q+29 - 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) 2 (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 3*q → R (9*q+10 + 1*j) (4 + 2*j) := by
    intro j hj
    exact cst (st (9*q+10 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 2 (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 3*q → R (27*q+27 + 1*j) (27*q+23 - 1*j) := by
    intro j hj
    exact cst (st (27*q+27 + 1*j) (by unfold dom; omega)) rfl (l1 q (by omega) 2 (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 3*q → R (36*q+30 - 2*j) (15*q+12 - 1*j) := by
    intro j hj
    exact cst (st (36*q+30 - 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) 2 (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 3*q → R (15*q+15 + 1*j) (3 + 2*j) := by
    intro j hj
    exact cst (st (15*q+15 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 2 (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 3*q → R (21*q+21 + 1*j) (21*q+18 - 1*j) := by
    intro j hj
    exact cst (st (21*q+21 + 1*j) (by unfold dom; omega)) rfl (l2 q (by omega) 2 (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 3*q → R (4 + 2*j) (15*q+16 + 1*j) := by
    intro j hj
    exact cst (st (4 + 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) 2 (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 3*q → R (15*q+12 - 1*j) (36*q+29 - 2*j) := by
    intro j hj
    exact cst (st (15*q+12 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 2 (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 3*q → R (21*q+17 - 1*j) (21*q+21 + 1*j) := by
    intro j hj
    exact cst (st (21*q+17 - 1*j) (by unfold dom; omega)) rfl (l3 q (by omega) 2 (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 0 < 3*q-1 → R (3 + 2*(j+0)) (3 + 2*(j+1)) := by
    intro j hj
    have w0 : R (3 + 2*(j+0)) (9*q+10 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+10 + 1*(j+0)) (4 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (4 + 2*(j+0)) (15*q+16 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+16 + 1*(j+0)) (3 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G0_0_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (3 + 2*(0)) (3 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 0 < 3*q-1 → R (9*q+7 - 1*(j+0)) (9*q+7 - 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+7 - 1*(j+0)) (36*q+30 - 2*(j+0)) := cst (e0_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+30 - 2*(j+0)) (15*q+12 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+12 - 1*(j+0)) (36*q+29 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+29 - 2*(j+0)) (9*q+6 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G0_1_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (9*q+7 - 1*(0)) (9*q+7 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 3*q → R (27*q+23 - 1*(j+1)) (27*q+23 - 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+23 - 1*(j+1)) (27*q+26 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+26 + 1*(j+1)) (27*q+23 - 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (27*q+23 - 1*(0)) (27*q+23 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < 3*q-1 → R (36*q+29 - 2*(j+0)) (36*q+29 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+29 - 2*(j+0)) (9*q+6 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+6 - 1*(j+0)) (36*q+30 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+30 - 2*(j+1)) (15*q+12 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+12 - 1*(j+1)) (36*q+29 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (36*q+29 - 2*(0)) (36*q+29 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 0 < 3*q-1 → R (9*q+10 + 1*(j+0)) (9*q+10 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+10 + 1*(j+0)) (4 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (4 + 2*(j+0)) (15*q+16 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+16 + 1*(j+0)) (3 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (3 + 2*(j+1)) (9*q+10 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G1_1_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (9*q+10 + 1*(0)) (9*q+10 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 3*q → R (27*q+27 + 1*(j+1)) (27*q+27 + 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+27 + 1*(j+1)) (27*q+23 - 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+23 - 1*(j+1)) (27*q+26 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (27*q+27 + 1*(0)) (27*q+27 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 3*q-1 → R (36*q+30 - 2*(j+0)) (36*q+30 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+30 - 2*(j+0)) (15*q+12 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+12 - 1*(j+0)) (36*q+29 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+29 - 2*(j+0)) (9*q+6 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+6 - 1*(j+0)) (36*q+30 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (36*q+30 - 2*(0)) (36*q+30 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 0 < 3*q-1 → R (15*q+15 + 1*(j+0)) (15*q+15 + 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+15 + 1*(j+0)) (3 + 2*(j+0)) := cst (e2_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (3 + 2*(j+0)) (9*q+10 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+10 + 1*(j+0)) (4 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (4 + 2*(j+0)) (15*q+16 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G2_1_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (15*q+15 + 1*(0)) (15*q+15 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 1 < 3*q → R (21*q+21 + 1*(j+1)) (21*q+21 + 1*(j+0)) := by
    intro j hj
    have w0 : R (21*q+21 + 1*(j+1)) (21*q+18 - 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+18 - 1*(j+1)) (21*q+21 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G2_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (21*q+21 + 1*(0)) (21*q+21 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 3*q-1 → R (4 + 2*(j+0)) (4 + 2*(j+1)) := by
    intro j hj
    have w0 : R (4 + 2*(j+0)) (15*q+16 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+16 + 1*(j+0)) (3 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (3 + 2*(j+1)) (9*q+10 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+10 + 1*(j+1)) (4 + 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (4 + 2*(0)) (4 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 0 < 3*q-1 → R (15*q+12 - 1*(j+0)) (15*q+12 - 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+12 - 1*(j+0)) (36*q+29 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+29 - 2*(j+0)) (9*q+6 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+6 - 1*(j+0)) (36*q+30 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+30 - 2*(j+1)) (15*q+12 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G3_1_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (15*q+12 - 1*(0)) (15*q+12 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 1 < 3*q → R (21*q+17 - 1*(j+1)) (21*q+17 - 1*(j+0)) := by
    intro j hj
    have w0 : R (21*q+17 - 1*(j+1)) (21*q+21 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+21 + 1*(j+1)) (21*q+18 - 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G3_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (21*q+17 - 1*(0)) (21*q+17 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (6*q+5) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l4 q (by omega)).2.2 : R (2) (6*q+5))
  have n2 : R 2 (9*q+9) := tr n0 (hR.symm (cst (st (9*q+9) (by unfold dom; omega)) rfl (l25 q (by omega)).2.1 : R (9*q+9) (2)))
  have n3 : R 2 (36*q+38) := tr n1 (cst (st (6*q+5) (by unfold dom; omega)) rfl (l45 q (by omega)).1 : R (6*q+5) (36*q+38))
  have n4 : R 2 (18*q+16) := tr n2 (hR.symm (cst (st (18*q+16) (by unfold dom; omega)) rfl (l15 q (by omega)).2.2 : R (18*q+16) (9*q+9)))
  have n5 : R 2 (6*q+4) := tr n3 (cst (st (36*q+38) (by unfold dom; omega)) rfl (l43 q (by omega)).2 : R (36*q+38) (6*q+4))
  have n6 : R 2 (36*q+33) := tr n4 (hR.symm (cst (st (36*q+33) (by unfold dom; omega)) rfl (l28 q (by omega)).2 : R (36*q+33) (18*q+16)))
  have n7 : R 2 (36*q+35) := tr n5 (cst (st (6*q+4) (by unfold dom; omega)) rfl (l36 q (by omega)).1 : R (6*q+4) (36*q+35))
  have n8 : R 2 (9*q+8) := tr n6 (hR.symm (cst (st (9*q+8) (by unfold dom; omega)) rfl (l30 q (by omega)).1 : R (9*q+8) (36*q+33)))
  have n9 : R 2 (18*q+17) := tr n7 (cst (st (36*q+35) (by unfold dom; omega)) rfl (l35 q (by omega)).2 : R (36*q+35) (18*q+17))
  have n10 : R 2 (36*q+34) := tr n8 (hR.symm (cst (st (36*q+34) (by unfold dom; omega)) rfl (l32 q (by omega)).2 : R (36*q+34) (9*q+8)))
  have n11 : R 2 (36*q+36) := tr n9 (cst (st (18*q+17) (by unfold dom; omega)) rfl (l39 q (by omega)).1 : R (18*q+17) (36*q+36))
  have n12 : R 2 (27*q+25) := tr n10 (hR.symm (cst (st (27*q+25) (by unfold dom; omega)) rfl (l33 q (by omega)).1 : R (27*q+25) (36*q+34)))
  have n13 : R 2 (24*q+22) := tr n11 (cst (st (36*q+36) (by unfold dom; omega)) rfl (l37 q (by omega)).2 : R (36*q+36) (24*q+22))
  have n14 : R 2 (15*q+13) := tr n12 (hR.symm (cst (st (15*q+13) (by unfold dom; omega)) rfl (l11 q (by omega)).2.1 : R (15*q+13) (27*q+25)))
  have n15 : R 2 (36*q+37) := tr n13 (cst (st (24*q+22) (by unfold dom; omega)) rfl (l42 q (by omega)).1 : R (24*q+22) (36*q+37))
  have n16 : R 2 (30*q+27) := tr n14 (hR.symm (cst (st (30*q+27) (by unfold dom; omega)) rfl (l20 q (by omega)).2.1 : R (30*q+27) (15*q+13)))
  have n17 : R 2 (30*q+26) := tr n15 (cst (st (36*q+37) (by unfold dom; omega)) rfl (l41 q (by omega)).2 : R (36*q+37) (30*q+26))
  have n18 : R 2 (15*q+14) := tr n16 (hR.symm (cst (st (15*q+14) (by unfold dom; omega)) rfl (l27 q (by omega)).2.2 : R (15*q+14) (30*q+27)))
  have n19 : R 2 (27*q+27) := tr n17 (hR.symm (cst (G1_2_0 (3*q-1) (by omega)) (by omega) (by omega) : R (27*q+27) (30*q+26)))
  have n20 : R 2 (21*q+18) := tr n18 (hR.symm (cst (st (21*q+18) (by unfold dom; omega)) rfl (l23 q (by omega)).2.1 : R (21*q+18) (15*q+14)))
  have n21 : R 2 (27*q+23) := tr n19 (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (27*q+27) (27*q+23))
  have n22 : R 2 (21*q+21) := tr n20 (hR.symm (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (21*q+21) (21*q+18)))
  have n23 : R 2 (27*q+26) := tr n21 (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (27*q+23) (27*q+26))
  have n24 : R 2 (24*q+20) := tr n22 (cst (G2_2_0 (3*q-1) (by omega)) (by omega) (by omega) : R (21*q+21) (24*q+20))
  have n25 : R 2 (21*q+17) := tr n22 (hR.symm (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (21*q+17) (21*q+21)))
  have n26 : R 2 (27*q+24) := tr n23 (cst (st (27*q+26) (by unfold dom; omega)) rfl (l25 q (by omega)).2.2 : R (27*q+26) (27*q+24))
  have n27 : R 2 (18*q+18) := tr n24 (hR.symm (cst (e3_2 (3*q-1) (by omega)) (by omega) (by omega) : R (18*q+18) (24*q+20)))
  have n28 : R 2 (9*q+7) := tr n26 (cst (st (27*q+24) (by unfold dom; omega)) rfl (l15 q (by omega)).2.1 : R (27*q+24) (9*q+7))
  have n29 : R 2 (24*q+21) := tr n27 (hR.symm (cst (st (24*q+21) (by unfold dom; omega)) rfl (l9 q (by omega)).2.1 : R (24*q+21) (18*q+18)))
  have n30 : R 2 (6*q+8) := tr n28 (cst (G0_1_0 (3*q-1) (by omega)) (by omega) (by omega) : R (9*q+7) (6*q+8))
  have n31 : R 2 (36*q+30) := tr n28 (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (9*q+7) (36*q+30))
  have n32 : R 2 (12*q+11) := tr n29 (hR.symm (cst (st (12*q+11) (by unfold dom; omega)) rfl (l22 q (by omega)).2.2 : R (12*q+11) (24*q+21)))
  have n33 : R 2 (30*q+32) := tr n30 (cst (e0_1 (3*q-1) (by omega)) (by omega) (by omega) : R (6*q+8) (30*q+32))
  have n34 : R 2 (15*q+12) := tr n31 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (36*q+30) (15*q+12))
  have n35 : R 2 (21*q+20) := tr n32 (hR.symm (cst (st (21*q+20) (by unfold dom; omega)) rfl (l24 q (by omega)).2.1 : R (21*q+20) (12*q+11)))
  have n36 : R 2 (12*q+13) := tr n33 (cst (e2_0 (3*q-1) (by omega)) (by omega) (by omega) : R (30*q+32) (12*q+13))
  have n37 : R 2 (36*q+29) := tr n34 (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (15*q+12) (36*q+29))
  have n38 : R 2 (6*q+6) := tr n35 (hR.symm (cst (st (6*q+6) (by unfold dom; omega)) rfl (l27 q (by omega)).2.1 : R (6*q+6) (21*q+20)))
  have n39 : R 2 (30*q+31) := tr n36 (cst (e3_1 (3*q-1) (by omega)) (by omega) (by omega) : R (12*q+13) (30*q+31))
  have n40 : R 2 (21*q+19) := tr n38 (hR.symm (cst (st (21*q+19) (by unfold dom; omega)) rfl (l20 q (by omega)).2.2 : R (21*q+19) (6*q+6)))
  have n41 : R 2 (6*q+7) := tr n39 (cst (e1_0 (3*q-1) (by omega)) (by omega) (by omega) : R (30*q+31) (6*q+7))
  have n42 : R 2 (30*q+28) := tr n40 (hR.symm (cst (st (30*q+28) (by unfold dom; omega)) rfl (l14 q (by omega)).2.1 : R (30*q+28) (21*q+19)))
  have n43 : R 2 (30*q+30) := tr n41 (cst (st (6*q+7) (by unfold dom; omega)) rfl (l6 q (by omega)).2.2 : R (6*q+7) (30*q+30))
  have n44 : R 2 (36*q+31) := tr n42 (hR.symm (cst (st (36*q+31) (by unfold dom; omega)) rfl (l8 q (by omega)).2.1 : R (36*q+31) (30*q+28)))
  have n45 : R 2 (12*q+12) := tr n43 (cst (st (30*q+30) (by unfold dom; omega)) rfl (l9 q (by omega)).2.2 : R (30*q+30) (12*q+12))
  have n46 : R 2 (12*q+10) := tr n44 (hR.symm (cst (st (12*q+10) (by unfold dom; omega)) rfl (l12 q (by omega)).2.1 : R (12*q+10) (36*q+31)))
  have n47 : R 2 (24*q+23) := tr n45 (cst (st (12*q+12) (by unfold dom; omega)) rfl (l22 q (by omega)).2.1 : R (12*q+12) (24*q+23))
  have n48 : R 2 (6*q+3) := tr n46 (hR.symm (cst (st (6*q+3) (by unfold dom; omega)) rfl (l6 q (by omega)).2.1 : R (6*q+3) (12*q+10)))
  have n49 : R 2 (30*q+29) := tr n47 (cst (st (24*q+23) (by unfold dom; omega)) rfl (l26 q (by omega)).2.1 : R (24*q+23) (30*q+29))
  have n50 : R 2 (18*q+15) := tr n48 (hR.symm (cst (st (18*q+15) (by unfold dom; omega)) rfl (l9 q (by omega)).1 : R (18*q+15) (6*q+3)))
  have n51 : R 2 (15*q+15) := tr n49 (cst (st (30*q+29) (by unfold dom; omega)) rfl (l23 q (by omega)).2.2 : R (30*q+29) (15*q+15))
  have n52 : R 2 (6*q+2) := tr n50 (hR.symm (cst (e3_0 (3*q-1) (by omega)) (by omega) (by omega) : R (6*q+2) (18*q+15)))
  have n53 : R 2 (3) := tr n51 (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (15*q+15) (3))
  have n54 : R 2 (4) := tr n52 (hR.symm (cst (G3_0_0 (3*q-1) (by omega)) (by omega) (by omega) : R (4) (6*q+2)))
  have n55 : R 2 (9*q+10) := tr n53 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (3) (9*q+10))
  have A0_0 : ∀ j, j < 3*q → R 2 (3 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n53 (cst (G0_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_1 : ∀ j, j < 3*q → R 2 (9*q+7 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n28 (cst (G0_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_2 : ∀ j, j < 3*q → R 2 (27*q+23 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n21 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < 3*q → R 2 (36*q+29 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n37 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < 3*q → R 2 (9*q+10 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n55 (cst (G1_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_2 : ∀ j, j < 3*q → R 2 (27*q+27 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n19 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 3*q → R 2 (36*q+30 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n31 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < 3*q → R 2 (15*q+15 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n51 (cst (G2_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_2 : ∀ j, j < 3*q → R 2 (21*q+21 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n22 (cst (G2_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_0 : ∀ j, j < 3*q → R 2 (4 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n54 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_1 : ∀ j, j < 3*q → R 2 (15*q+12 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n34 (cst (G3_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_2 : ∀ j, j < 3*q → R 2 (21*q+17 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n25 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
  exact cov2 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n0 n48 n41 n44 n50 n29 n43 n14 n46 n42 n26 n4 n16 n40 n45 n32 n20 n49 n35 n2 n23 n47 n38 n18 n6 n8 n10 n12 n7 n5 n11 n9 n15 n13 n3 n1

end C3.E
end

section
open Equiv
namespace C3.E
open C7

lemma apx (q : ℕ) (hq : 5 ≤ q) : ∀ j < 6, ∀ p < 3, 2 ≤ D q j p ∧ D q j p + 2 ≤ 36*q+33 ∧ D q j p % 3 = D q j 0 % 3 ∧ D q j p % 3 ≠ 0 ∧
    ph q ((p + D q j p) % 3) (36*q+33 + j) = 36*q+33 - D q j p := by
  intro j hj p hp
  interval_cases j <;> interval_cases p
  · have e : D q 0 0 = 18*q+17 := by unfold D; simp
    rw [e, show (0 + (18*q+17)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l28 q (by omega)).2.trans (by omega)
  · have e : D q 0 1 = 18*q+17 := by unfold D; simp
    have e0 : D q 0 0 = 18*q+17 := by unfold D; simp
    rw [e0, e, show (1 + (18*q+17)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l29 q (by omega)).2.trans (by omega)
  · have e : D q 0 2 = 9*q+8 := by unfold D; simp
    have e0 : D q 0 0 = 18*q+17 := by unfold D; simp
    rw [e0, e, show (2 + (9*q+8)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l30 q (by omega)).2.trans (by omega)
  · have e : D q 1 0 = 21*q+19 := by unfold D; simp
    rw [e, show (0 + (21*q+19)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l31 q (by omega)).2.trans (by omega)
  · have e : D q 1 1 = 27*q+25 := by unfold D; simp
    have e0 : D q 1 0 = 21*q+19 := by unfold D; simp
    rw [e0, e, show (1 + (27*q+25)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l32 q (by omega)).2.trans (by omega)
  · have e : D q 1 2 = 27*q+25 := by unfold D; simp
    have e0 : D q 1 0 = 21*q+19 := by unfold D; simp
    rw [e0, e, show (2 + (27*q+25)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l33 q (by omega)).2.trans (by omega)
  · have e : D q 2 0 = 36*q+31 := by unfold D; simp
    rw [e, show (0 + (36*q+31)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l34 q (by omega)).2.trans (by omega)
  · have e : D q 2 1 = 18*q+16 := by unfold D; simp
    have e0 : D q 2 0 = 36*q+31 := by unfold D; simp
    rw [e0, e, show (1 + (18*q+16)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l35 q (by omega)).2.trans (by omega)
  · have e : D q 2 2 = 6*q+4 := by unfold D; simp
    have e0 : D q 2 0 = 36*q+31 := by unfold D; simp
    rw [e0, e, show (2 + (6*q+4)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l36 q (by omega)).2.trans (by omega)
  · have e : D q 3 0 = 12*q+11 := by unfold D; simp
    rw [e, show (0 + (12*q+11)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l37 q (by omega)).2.trans (by omega)
  · have e : D q 3 1 = 12*q+11 := by unfold D; simp
    have e0 : D q 3 0 = 12*q+11 := by unfold D; simp
    rw [e0, e, show (1 + (12*q+11)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l38 q (by omega)).2.trans (by omega)
  · have e : D q 3 2 = 18*q+17 := by unfold D; simp
    have e0 : D q 3 0 = 12*q+11 := by unfold D; simp
    rw [e0, e, show (2 + (18*q+17)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l39 q (by omega)).2.trans (by omega)
  · have e : D q 4 0 = 30*q+28 := by unfold D; simp
    rw [e, show (0 + (30*q+28)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l40 q (by omega)).2.trans (by omega)
  · have e : D q 4 1 = 6*q+7 := by unfold D; simp
    have e0 : D q 4 0 = 30*q+28 := by unfold D; simp
    rw [e0, e, show (1 + (6*q+7)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l41 q (by omega)).2.trans (by omega)
  · have e : D q 4 2 = 24*q+22 := by unfold D; simp
    have e0 : D q 4 0 = 30*q+28 := by unfold D; simp
    rw [e0, e, show (2 + (24*q+22)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l42 q (by omega)).2.trans (by omega)
  · have e : D q 5 0 = 30*q+29 := by unfold D; simp
    rw [e, show (0 + (30*q+29)) % 3 = 2 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l43 q (by omega)).2.trans (by omega)
  · have e : D q 5 1 = 6*q+5 := by unfold D; simp
    have e0 : D q 5 0 = 30*q+29 := by unfold D; simp
    rw [e0, e, show (1 + (6*q+5)) % 3 = 0 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l44 q (by omega)).2.trans (by omega)
  · have e : D q 5 2 = 6*q+5 := by unfold D; simp
    have e0 : D q 5 0 = 30*q+29 := by unfold D; simp
    rw [e0, e, show (2 + (6*q+5)) % 3 = 1 by omega]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    exact (l45 q (by omega)).2.trans (by omega)

lemma sums (q : ℕ) (hq : 5 ≤ q) : ∀ j < 6, Nat.gcd (D q j 0 + D q j 1 + D q j 2) (36*q+33) = 3 := by
  intro j hj
  interval_cases j
  · have e : D q 0 0 + D q 0 1 + D q 0 2 = 45*q+42 := by unfold D; simp; omega
    rw [e]; exact gcd_three 4 5 3 (by omega) (by omega) (by omega)
  · have e : D q 1 0 + D q 1 1 + D q 1 2 = 75*q+69 := by unfold D; simp; omega
    rw [e]; exact gcd_three 12 25 3 (by omega) (by omega) (by omega)
  · have e : D q 2 0 + D q 2 1 + D q 2 2 = 60*q+51 := by unfold D; simp; omega
    rw [e]; exact gcd_three 3 5 12 (by omega) (by omega) (by omega)
  · have e : D q 3 0 + D q 3 1 + D q 3 2 = 42*q+39 := by unfold D; simp; omega
    rw [e]; exact gcd_three 6 7 3 (by omega) (by omega) (by omega)
  · have e : D q 4 0 + D q 4 1 + D q 4 2 = 60*q+57 := by unfold D; simp; omega
    rw [e]; exact gcd_three 3 5 6 (by omega) (by omega) (by omega)
  · have e : D q 5 0 + D q 5 1 + D q 5 2 = 42*q+39 := by unfold D; simp; omega
    rw [e]; exact gcd_three 6 7 3 (by omega) (by omega) (by omega)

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

end C3.E
end

section
open Equiv
namespace C3.E
open C7

set_option maxHeartbeats 4000000 in
theorem connH0 (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (36*q+33) x → x ≠ 36*q+31 → x ≠ 36*q+33 → x ≠ 36*q+34 → x ≠ 36*q+36 → x ≠ 36*q+37 → x ≠ 36*q+38 → R x (ph q 0 x)) (a0 : R (36*q+31) (12*q+11)) (a1 : R (36*q+33) (36*q+35)) (a2 : R (36*q+34) (30*q+28)) (a3 : R (36*q+36) (9*q+8)) (a4 : R (36*q+37) (18*q+16)) (a5 : R (36*q+38) (24*q+22)) :
    ∀ y, dom (36*q+33) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < 3*q → R (3 + 2*j) (9*q+10 + 1*j) := by
    intro j hj
    exact cst (st (3 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).1
  have e0_1 : ∀ j, j < 3*q → R (9*q+7 - 1*j) (36*q+30 - 2*j) := by
    intro j hj
    exact cst (st (9*q+7 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).2.1
  have e0_2 : ∀ j, j < 3*q → R (27*q+23 - 1*j) (27*q+26 + 1*j) := by
    intro j hj
    exact cst (st (27*q+23 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) 0 (by omega) (j) hj).2.2
  have e1_0 : ∀ j, j < 3*q → R (36*q+29 - 2*j) (9*q+6 - 1*j) := by
    intro j hj
    exact cst (st (36*q+29 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).1
  have e1_1 : ∀ j, j < 3*q → R (9*q+10 + 1*j) (4 + 2*j) := by
    intro j hj
    exact cst (st (9*q+10 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).2.1
  have e1_2 : ∀ j, j < 3*q → R (27*q+27 + 1*j) (27*q+23 - 1*j) := by
    intro j hj
    exact cst (st (27*q+27 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) 0 (by omega) (j) hj).2.2
  have e2_0 : ∀ j, j < 3*q → R (36*q+30 - 2*j) (15*q+12 - 1*j) := by
    intro j hj
    exact cst (st (36*q+30 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).1
  have e2_1 : ∀ j, j < 3*q → R (15*q+15 + 1*j) (3 + 2*j) := by
    intro j hj
    exact cst (st (15*q+15 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).2.1
  have e2_2 : ∀ j, j < 3*q → R (21*q+21 + 1*j) (21*q+18 - 1*j) := by
    intro j hj
    exact cst (st (21*q+21 + 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) 0 (by omega) (j) hj).2.2
  have e3_0 : ∀ j, j < 3*q → R (4 + 2*j) (15*q+16 + 1*j) := by
    intro j hj
    exact cst (st (4 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).1
  have e3_1 : ∀ j, j < 3*q → R (15*q+12 - 1*j) (36*q+29 - 2*j) := by
    intro j hj
    exact cst (st (15*q+12 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).2.1
  have e3_2 : ∀ j, j < 3*q → R (21*q+17 - 1*j) (21*q+21 + 1*j) := by
    intro j hj
    exact cst (st (21*q+17 - 1*j) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) 0 (by omega) (j) hj).2.2
  have g0_0 : ∀ j, j + 0 < 3*q-1 → R (3 + 2*(j+0)) (3 + 2*(j+1)) := by
    intro j hj
    have w0 : R (3 + 2*(j+0)) (9*q+10 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+10 + 1*(j+0)) (4 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (4 + 2*(j+0)) (15*q+16 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+16 + 1*(j+0)) (3 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G0_0_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (3 + 2*(0)) (3 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 0 < 3*q-1 → R (9*q+7 - 1*(j+0)) (9*q+7 - 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+7 - 1*(j+0)) (36*q+30 - 2*(j+0)) := cst (e0_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+30 - 2*(j+0)) (15*q+12 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+12 - 1*(j+0)) (36*q+29 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+29 - 2*(j+0)) (9*q+6 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G0_1_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (9*q+7 - 1*(0)) (9*q+7 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < 3*q → R (27*q+23 - 1*(j+1)) (27*q+23 - 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+23 - 1*(j+1)) (27*q+26 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+26 + 1*(j+1)) (27*q+23 - 1*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (27*q+23 - 1*(0)) (27*q+23 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < 3*q-1 → R (36*q+29 - 2*(j+0)) (36*q+29 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+29 - 2*(j+0)) (9*q+6 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (9*q+6 - 1*(j+0)) (36*q+30 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+30 - 2*(j+1)) (15*q+12 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (15*q+12 - 1*(j+1)) (36*q+29 - 2*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G1_0_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (36*q+29 - 2*(0)) (36*q+29 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 0 < 3*q-1 → R (9*q+10 + 1*(j+0)) (9*q+10 + 1*(j+1)) := by
    intro j hj
    have w0 : R (9*q+10 + 1*(j+0)) (4 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (4 + 2*(j+0)) (15*q+16 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (15*q+16 + 1*(j+0)) (3 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (3 + 2*(j+1)) (9*q+10 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G1_1_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (9*q+10 + 1*(0)) (9*q+10 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < 3*q → R (27*q+27 + 1*(j+1)) (27*q+27 + 1*(j+0)) := by
    intro j hj
    have w0 : R (27*q+27 + 1*(j+1)) (27*q+23 - 1*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (27*q+23 - 1*(j+1)) (27*q+26 + 1*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (27*q+27 + 1*(0)) (27*q+27 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < 3*q-1 → R (36*q+30 - 2*(j+0)) (36*q+30 - 2*(j+1)) := by
    intro j hj
    have w0 : R (36*q+30 - 2*(j+0)) (15*q+12 - 1*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+12 - 1*(j+0)) (36*q+29 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (36*q+29 - 2*(j+0)) (9*q+6 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+6 - 1*(j+0)) (36*q+30 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G2_0_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (36*q+30 - 2*(0)) (36*q+30 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 0 < 3*q-1 → R (15*q+15 + 1*(j+0)) (15*q+15 + 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+15 + 1*(j+0)) (3 + 2*(j+0)) := cst (e2_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (3 + 2*(j+0)) (9*q+10 + 1*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+10 + 1*(j+0)) (4 + 2*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (4 + 2*(j+0)) (15*q+16 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G2_1_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (15*q+15 + 1*(0)) (15*q+15 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 1 < 3*q → R (21*q+21 + 1*(j+1)) (21*q+21 + 1*(j+0)) := by
    intro j hj
    have w0 : R (21*q+21 + 1*(j+1)) (21*q+18 - 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+18 - 1*(j+1)) (21*q+21 + 1*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G2_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (21*q+21 + 1*(0)) (21*q+21 + 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < 3*q-1 → R (4 + 2*(j+0)) (4 + 2*(j+1)) := by
    intro j hj
    have w0 : R (4 + 2*(j+0)) (15*q+16 + 1*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (15*q+16 + 1*(j+0)) (3 + 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (3 + 2*(j+1)) (9*q+10 + 1*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (9*q+10 + 1*(j+1)) (4 + 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G3_0_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (4 + 2*(0)) (4 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 0 < 3*q-1 → R (15*q+12 - 1*(j+0)) (15*q+12 - 1*(j+1)) := by
    intro j hj
    have w0 : R (15*q+12 - 1*(j+0)) (36*q+29 - 2*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (36*q+29 - 2*(j+0)) (9*q+6 - 1*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (9*q+6 - 1*(j+0)) (36*q+30 - 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (36*q+30 - 2*(j+1)) (15*q+12 - 1*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G3_1_0 : ∀ j, j + 0 ≤ 3*q-1+0 → R (15*q+12 - 1*(0)) (15*q+12 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 (j+0) (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 1 < 3*q → R (21*q+17 - 1*(j+1)) (21*q+17 - 1*(j+0)) := by
    intro j hj
    have w0 : R (21*q+17 - 1*(j+1)) (21*q+21 + 1*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (21*q+21 + 1*(j+1)) (21*q+18 - 1*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G3_2_0 : ∀ j, j + 1 ≤ 3*q+0 → R (21*q+17 - 1*(0)) (21*q+17 - 1*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 (j+0) (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (12*q+12) := tr n0 (cst (st (2) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).1 : R (2) (12*q+12))
  have n2 : R 2 (30*q+30) := tr n0 (hR.symm (cst (st (30*q+30) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l8 q (by omega)).2.2 : R (30*q+30) (2)))
  have n3 : R 2 (21*q+20) := tr n1 (cst (st (12*q+12) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).2.2 : R (12*q+12) (21*q+20))
  have n4 : R 2 (6*q+7) := tr n2 (hR.symm (cst (st (6*q+7) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega)).2.1 : R (6*q+7) (30*q+30)))
  have n5 : R 2 (15*q+14) := tr n3 (cst (st (21*q+20) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l20 q (by omega)).1 : R (21*q+20) (15*q+14))
  have n6 : R 2 (30*q+31) := tr n4 (hR.symm (cst (e1_0 (3*q-1) (by omega)) (by omega) (by omega) : R (30*q+31) (6*q+7)))
  have n7 : R 2 (9*q+9) := tr n5 (cst (st (15*q+14) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).1 : R (15*q+14) (9*q+9))
  have n8 : R 2 (36*q+29) := tr n6 (hR.symm (cst (G1_0_0 (3*q-1) (by omega)) (by omega) (by omega) : R (36*q+29) (30*q+31)))
  have n9 : R 2 (30*q+27) := tr n7 (cst (st (9*q+9) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l13 q (by omega)).2.1 : R (9*q+9) (30*q+27))
  have n10 : R 2 (15*q+12) := tr n8 (hR.symm (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (15*q+12) (36*q+29)))
  have n11 : R 2 (6*q+4) := tr n9 (cst (st (30*q+27) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l19 q (by omega)).2.2 : R (30*q+27) (6*q+4))
  have n12 : R 2 (36*q+30) := tr n10 (hR.symm (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (36*q+30) (15*q+12)))
  have n13 : R 2 (15*q+13) := tr n11 (cst (st (6*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l17 q (by omega)).1 : R (6*q+4) (15*q+13))
  have n14 : R 2 (9*q+7) := tr n12 (hR.symm (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (9*q+7) (36*q+30)))
  have n15 : R 2 (27*q+25) := tr n13 (cst (st (15*q+13) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).1 : R (15*q+13) (27*q+25))
  have n16 : R 2 (24*q+22) := tr n14 (hR.symm (cst (st (24*q+22) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l18 q (by omega)).1 : R (24*q+22) (9*q+7)))
  have n17 : R 2 (21*q+19) := tr n15 (cst (st (27*q+25) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l21 q (by omega)).1 : R (27*q+25) (21*q+19))
  have n18 : R 2 (36*q+38) := tr n16 (hR.symm (a5 : R (36*q+38) (24*q+22)))
  have n19 : R 2 (36*q+34) := tr n17 (cst (st (21*q+19) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l31 q (by omega)).1 : R (21*q+19) (36*q+34))
  have n20 : R 2 (30*q+29) := tr n18 (hR.symm (cst (st (30*q+29) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l43 q (by omega)).1 : R (30*q+29) (36*q+38)))
  have n21 : R 2 (30*q+28) := tr n19 (a2 : R (36*q+34) (30*q+28))
  have n22 : R 2 (36*q+35) := tr n20 (hR.symm (cst (st (36*q+35) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l36 q (by omega)).2 : R (36*q+35) (30*q+29)))
  have n23 : R 2 (36*q+37) := tr n21 (cst (st (30*q+28) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l40 q (by omega)).1 : R (30*q+28) (36*q+37))
  have n24 : R 2 (36*q+33) := tr n22 (hR.symm (a1 : R (36*q+33) (36*q+35)))
  have n25 : R 2 (18*q+16) := tr n23 (a4 : R (36*q+37) (18*q+16))
  have n26 : R 2 (18*q+17) := tr n24 (hR.symm (cst (st (18*q+17) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l28 q (by omega)).1 : R (18*q+17) (36*q+33)))
  have n27 : R 2 (18*q+18) := tr n25 (cst (st (18*q+16) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l16 q (by omega)).2.1 : R (18*q+16) (18*q+18))
  have n28 : R 2 (27*q+26) := tr n26 (hR.symm (cst (st (27*q+26) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l15 q (by omega)).1 : R (27*q+26) (18*q+17)))
  have n29 : R 2 (21*q+17) := tr n27 (hR.symm (cst (G3_2_0 (3*q-1) (by omega)) (by omega) (by omega) : R (21*q+17) (18*q+18)))
  have n30 : R 2 (27*q+23) := tr n28 (hR.symm (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (27*q+23) (27*q+26)))
  have n31 : R 2 (21*q+21) := tr n29 (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (21*q+17) (21*q+21))
  have n32 : R 2 (24*q+24) := tr n30 (cst (G0_2_0 (3*q-1) (by omega)) (by omega) (by omega) : R (27*q+23) (24*q+24))
  have n33 : R 2 (27*q+27) := tr n30 (hR.symm (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (27*q+27) (27*q+23)))
  have n34 : R 2 (21*q+18) := tr n31 (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (21*q+21) (21*q+18))
  have n35 : R 2 (30*q+26) := tr n32 (hR.symm (cst (e1_2 (3*q-1) (by omega)) (by omega) (by omega) : R (30*q+26) (24*q+24)))
  have n36 : R 2 (27*q+24) := tr n34 (cst (st (21*q+18) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l13 q (by omega)).2.2 : R (21*q+18) (27*q+24))
  have n37 : R 2 (24*q+23) := tr n35 (hR.symm (cst (st (24*q+23) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega)).1 : R (24*q+23) (30*q+26)))
  have n38 : R 2 (6*q+5) := tr n36 (cst (st (27*q+24) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).2.2 : R (27*q+24) (6*q+5))
  have n39 : R 2 (24*q+21) := tr n37 (hR.symm (cst (st (24*q+21) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).2.2 : R (24*q+21) (24*q+23)))
  have n40 : R 2 (6*q+3) := tr n38 (cst (st (6*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l8 q (by omega)).1 : R (6*q+5) (6*q+3))
  have n41 : R 2 (9*q+8) := tr n39 (hR.symm (cst (st (9*q+8) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).1 : R (9*q+8) (24*q+21)))
  have n42 : R 2 (12*q+10) := tr n40 (cst (st (6*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega)).1 : R (6*q+3) (12*q+10))
  have n43 : R 2 (36*q+36) := tr n41 (hR.symm (a3 : R (36*q+36) (9*q+8)))
  have n44 : R 2 (6*q+6) := tr n42 (cst (st (12*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l19 q (by omega)).1 : R (12*q+10) (6*q+6))
  have n45 : R 2 (12*q+11) := tr n43 (hR.symm (cst (st (12*q+11) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l37 q (by omega)).1 : R (12*q+11) (36*q+36)))
  have n46 : R 2 (15*q+15) := tr n44 (cst (st (6*q+6) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l13 q (by omega)).1 : R (6*q+6) (15*q+15))
  have n47 : R 2 (36*q+31) := tr n45 (hR.symm (a0 : R (36*q+31) (12*q+11)))
  have n48 : R 2 (3) := tr n46 (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (15*q+15) (3))
  have n49 : R 2 (18*q+15) := tr n47 (hR.symm (cst (st (18*q+15) (by unfold dom; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl (l16 q (by omega)).1 : R (18*q+15) (36*q+31)))
  have n50 : R 2 (9*q+10) := tr n48 (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (3) (9*q+10))
  have n51 : R 2 (4) := tr n50 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (9*q+10) (4))
  have A0_0 : ∀ j, j < 3*q → R 2 (3 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n48 (cst (G0_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_1 : ∀ j, j < 3*q → R 2 (9*q+7 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n14 (cst (G0_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_2 : ∀ j, j < 3*q → R 2 (27*q+23 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n30 (cst (G0_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < 3*q → R 2 (36*q+29 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n8 (cst (G1_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < 3*q → R 2 (9*q+10 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n50 (cst (G1_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_2 : ∀ j, j < 3*q → R 2 (27*q+27 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n33 (cst (G1_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < 3*q → R 2 (36*q+30 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n12 (cst (G2_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < 3*q → R 2 (15*q+15 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n46 (cst (G2_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_2 : ∀ j, j < 3*q → R 2 (21*q+21 + 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n31 (cst (G2_2_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_0 : ∀ j, j < 3*q → R 2 (4 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n51 (cst (G3_0_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_1 : ∀ j, j < 3*q → R 2 (15*q+12 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n10 (cst (G3_1_0 (j-0) (by omega)) (by omega) (by omega))
  have A3_2 : ∀ j, j < 3*q → R 2 (21*q+17 - 1*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-1) by omega) with e
    · exact tr n29 (cst (G3_2_0 (j-0) (by omega)) (by omega) (by omega))
  exact cov0 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2
    n37 n40 n4 n38 n2 n13 n41 n1 n0 n39 n44 n7 n34 n5 n36 n28 n49 n25 n11 n16 n42 n9 n3 n15 n26 n24 n17 n19 n47 n22 n45 n43 n21 n23 n20 n18

end C3.E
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

private def Xs (m : ℕ) : List (ℕ × ℕ) := [(0,m-1),(m,m+1),(m,m+2),(m,m+3),(m,m+4),(m,m+5),(m+1,m+2),(m+1,m+3),(m+1,m+4),(m+1,m+5),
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
namespace C3.E
open C7

private lemma iffA {G D N A : Prop} (n : ¬ N) (d : ¬ D) (h : G ↔ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
private lemma iffN {G D N A : Prop} (n : N) (h : A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
private lemma iffD {G D N A : Prop} (d : D) (n : ¬ N) (h : ¬ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto

private def L (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 3*q+2
  | 3 => 3*q+7
  | 4 => 6*q+6
  | 5 => 6*q+8
  | 6 => 9*q+2
  | 7 => 9*q+3
  | 8 => 9*q+6
  | 9 => 9*q+8
  | 10 => 9*q+9
  | 11 => 12*q+10
  | 12 => 12*q+11
  | 13 => 12*q+13
  | 14 => 12*q+14
  | 15 => 12*q+15
  | 16 => 18*q+15
  | 17 => 18*q+16
  | 18 => 18*q+17
  | 19 => 18*q+18
  | 20 => 18*q+21
  | 21 => 21*q+20
  | 22 => 24*q+18
  | 23 => 24*q+20
  | 24 => 24*q+21
  | 25 => 24*q+22
  | 26 => 24*q+23
  | 27 => 24*q+25
  | 28 => 27*q+23
  | 29 => 27*q+24
  | 30 => 27*q+25
  | 31 => 27*q+27
  | 32 => 30*q+27
  | 33 => 30*q+28
  | 34 => 30*q+29
  | 35 => 30*q+30
  | 36 => 30*q+31
  | 37 => 30*q+32
  | 38 => 33*q+30
  | 39 => 33*q+34
  | 40 => 36*q+31
  | 41 => 36*q+33
  | 42 => 36*q+34
  | 43 => 36*q+35
  | 44 => 36*q+36
  | 45 => 36*q+37
  | 46 => 36*q+38
  | _ => 0

private def T0 : List Cor := [(0, 17, 19), (0, 19, 23), (0, 24, 26), (0, 40, 43), (0, 41, 17), (0, 42, 9), (0, 44, 25), (0, 45, 12), (0, 46, 33), (1, 5, 4), (1, 31, 5), (1, 44, 27), (2, 11, 41), (2, 23, 17), (2, 42, 11), (3, 37, 42), (3, 39, 15), (3, 42, 20), (4, 28, 31), (4, 31, 29), (5, 27, 44), (6, 8, 22), (7, 22, 8), (8, 23, 16), (9, 30, 44), (9, 44, 38), (10, 21, 44), (10, 33, 42), (10, 45, 21), (11, 17, 23), (12, 16, 43), (12, 34, 40), (12, 40, 35), (12, 43, 33), (13, 15, 35), (13, 16, 33), (13, 35, 41), (14, 33, 16), (14, 36, 44), (14, 43, 36), (15, 27, 20), (15, 37, 41), (15, 39, 42), (15, 41, 36), (16, 18, 32), (16, 23, 22), (17, 26, 45), (17, 45, 24), (18, 23, 32), (18, 25, 46), (19, 26, 24), (20, 27, 39), (20, 37, 44), (20, 45, 37), (21, 42, 33), (25, 32, 46), (27, 37, 45), (30, 38, 46), (30, 45, 38)]
private def T1 : List Cor := [(0, 17, 23), (0, 19, 26), (0, 24, 19), (0, 40, 12), (0, 41, 43), (0, 42, 33), (0, 44, 9), (0, 45, 17), (0, 46, 25), (1, 5, 27), (1, 31, 4), (1, 44, 5), (2, 11, 17), (2, 23, 11), (2, 42, 41), (3, 37, 20), (3, 39, 42), (3, 42, 15), (4, 28, 29), (4, 31, 5), (6, 7, 22), (6, 8, 7), (8, 22, 16), (8, 23, 22), (9, 30, 38), (9, 44, 42), (10, 21, 42), (10, 33, 21), (10, 45, 44), (11, 41, 42), (12, 16, 33), (12, 34, 35), (12, 40, 43), (12, 43, 45), (13, 14, 33), (13, 15, 41), (13, 16, 14), (14, 43, 44), (15, 27, 39), (15, 35, 41), (15, 37, 36), (15, 39, 20), (16, 18, 23), (16, 23, 32), (16, 43, 33), (17, 19, 23), (17, 26, 24), (17, 45, 41), (18, 25, 32), (18, 32, 46), (20, 27, 44), (20, 37, 42), (20, 45, 27), (21, 44, 45), (24, 26, 45), (25, 46, 44), (27, 37, 44), (28, 31, 29), (30, 44, 38), (30, 45, 46), (33, 42, 46), (34, 40, 35), (36, 37, 41), (36, 44, 43), (38, 46, 45), (41, 45, 43), (42, 44, 46)]
private def nh : List (ℕ × ℕ) := [(6, 7), (13, 14), (28, 29), (34, 35), (36, 37), (41, 42), (41, 43), (41, 45), (42, 44), (42, 46), (43, 44), (43, 45), (44, 45), (44, 46), (45, 46)]
private def dh : List (ℕ × ℕ) := [(13, 35), (14, 36), (37, 45)]
private def new := nh ++ nh.map Prod.swap
private def del := dh ++ dh.map Prod.swap

private def os : ℕ → List Op
  | 0 => [(true, 17, 19, 23), (false, 24, 19, 26)]
  | 1 => [(true, 31, 5, 4), (false, 44, 5, 27)]
  | 2 => [(true, 42, 11, 41), (false, 23, 11, 17)]
  | 3 => [(true, 37, 42, 20), (false, 39, 42, 15)]
  | 4 => [(true, 28, 31, 29), (false, 1, 31, 5)]
  | 5 => [(true, 4, 1, 31), (false, 27, 1, 44)]
  | 6 => [(false, 8, 7, 22)]
  | 7 => [(false, 22, 6, 8)]
  | 8 => [(true, 7, 22, 6), (false, 23, 22, 16)]
  | 9 => [(true, 30, 44, 38), (false, 0, 44, 42)]
  | 10 => [(true, 45, 21, 44), (false, 33, 21, 42)]
  | 11 => [(true, 41, 2, 42), (false, 17, 2, 23)]
  | 12 => [(true, 34, 40, 35), (true, 16, 43, 33), (false, 0, 40, 45), (false, 40, 43, 45)]
  | 13 => [(true, 15, 35, 41), (false, 16, 14, 33)]
  | 14 => [(true, 43, 36, 44), (false, 33, 13, 16)]
  | 15 => [(true, 3, 39, 42), (true, 37, 41, 36), (false, 27, 39, 20), (false, 35, 41, 13)]
  | 16 => [(true, 8, 23, 22), (true, 14, 33, 13), (false, 18, 23, 32), (false, 43, 33, 12)]
  | 17 => [(true, 2, 23, 11), (true, 26, 45, 24), (false, 0, 45, 41), (false, 19, 23, 0)]
  | 18 => [(true, 23, 32, 16), (false, 25, 32, 46)]
  | 19 => [(true, 23, 0, 17), (false, 26, 0, 24)]
  | 20 => [(true, 15, 27, 39), (true, 45, 37, 44), (false, 3, 37, 42), (false, 45, 27, 44)]
  | 21 => [(true, 44, 10, 45), (false, 42, 10, 33)]
  | 22 => [(true, 6, 8, 7), (false, 16, 8, 23)]
  | 23 => [(true, 22, 16, 8), (true, 11, 17, 2), (false, 0, 17, 19), (false, 32, 16, 18)]
  | 24 => [(true, 19, 26, 0), (false, 17, 26, 45)]
  | 25 => [(true, 32, 46, 18), (false, 0, 46, 44)]
  | 26 => [(true, 0, 24, 19), (false, 45, 24, 17)]
  | 27 => [(true, 39, 20, 15), (true, 1, 44, 5), (false, 37, 44, 45), (false, 44, 20, 45)]
  | 28 => [(false, 31, 29, 4)]
  | 29 => [(false, 4, 28, 31)]
  | 30 => [(true, 45, 38, 46), (false, 44, 38, 9)]
  | 31 => [(true, 29, 4, 28), (false, 5, 4, 1)]
  | 32 => [(true, 16, 18, 23), (false, 46, 18, 25)]
  | 33 => [(true, 13, 16, 14), (true, 21, 42, 10), (false, 0, 42, 46), (false, 12, 16, 43)]
  | 34 => [(false, 40, 35, 12)]
  | 35 => [(true, 41, 13, 15), (false, 12, 34, 40)]
  | 36 => [(true, 44, 14, 43), (false, 15, 37, 41)]
  | 37 => [(true, 44, 20, 45), (true, 44, 45, 27), (false, 41, 36, 15), (false, 42, 20, 3)]
  | 38 => [(true, 46, 30, 45), (false, 9, 30, 44)]
  | 39 => [(true, 42, 15, 3), (false, 20, 15, 27)]
  | 40 => [(true, 35, 12, 34), (false, 43, 12, 0)]
  | 41 => [(true, 36, 15, 37), (false, 2, 42, 11), (false, 13, 15, 35), (false, 17, 45, 0), (false, 45, 43, 0)]
  | 42 => [(true, 20, 3, 37), (true, 10, 33, 21), (false, 9, 44, 0), (false, 44, 46, 0), (false, 46, 33, 0), (false, 11, 41, 2), (false, 15, 3, 39)]
  | 43 => [(true, 33, 12, 16), (false, 0, 41, 40), (false, 41, 45, 40), (false, 45, 12, 40), (false, 36, 44, 14)]
  | 44 => [(true, 38, 9, 30), (true, 5, 27, 1), (false, 10, 45, 21), (false, 14, 43, 36), (false, 20, 27, 37), (false, 25, 46, 0), (false, 46, 42, 0), (false, 42, 9, 0)]
  | 45 => [(true, 24, 17, 26), (true, 27, 37, 20), (false, 12, 43, 0), (false, 43, 41, 0), (false, 41, 17, 0), (false, 21, 44, 10), (false, 38, 46, 30)]
  | 46 => [(true, 18, 25, 32), (false, 30, 45, 38), (false, 33, 42, 0), (false, 42, 44, 0), (false, 44, 25, 0)]
  | _ => []

set_option maxHeartbeats 4000000 in
theorem ck : Chk 47 (rots T0) (rots T1) new del := chk_of (by decide +kernel)

private def W : ℕ → List (ℕ × ℕ)
  | 0 => [(40, 12), (41, 43), (42, 33), (44, 9), (45, 17), (46, 25)]
  | _ => []

set_option maxHeartbeats 4000000 in
theorem fc : ∀ a < 47, fin (rots T0) (rots T1) a (RW (W a) (K0 (rots T0) (rots T1) a)) (os a) := fin_of (by decide +kernel)

lemma o0 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (0) (18*q+16) = 18*q+18 := by
  have h : ph q 0 (18*q+16) = 18*q+18 := by
      have h := (l16 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o1 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (0) (18*q+18) = 24*q+20 := by
  have h : ph q 0 (18*q+18) = 24*q+20 := by
      have h := (l3 q (by omega) 0 (by omega) (3*q-1) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o2 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (0) (24*q+21) = 24*q+23 := by
  have h : ph q 0 (24*q+21) = 24*q+23 := by
      have h := (l12 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o3 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (0) (36*q+31) = 36*q+35 := by
  have h : ph q 0 (36*q+31) = 36*q+35 := by
      have h := (l34 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o4 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (0) (36*q+33) = 18*q+16 := by
  have h : ph q 0 (36*q+33) = 18*q+16 := by
      have h := (l29 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o5 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (0) (36*q+34) = 9*q+8 := by
  have h : ph q 0 (36*q+34) = 9*q+8 := by
      have h := (l33 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o6 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (0) (36*q+36) = 24*q+22 := by
  have h : ph q 0 (36*q+36) = 24*q+22 := by
      have h := (l38 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o7 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (0) (36*q+37) = 12*q+11 := by
  have h : ph q 0 (36*q+37) = 12*q+11 := by
      have h := (l42 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o8 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (0) (36*q+38) = 30*q+28 := by
  have h : ph q 0 (36*q+38) = 30*q+28 := by
      have h := (l44 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o9 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (3) (6*q+8) = 6*q+6 := by
  have h : ph q 0 (6*q+5) = 6*q+3 := by
      have h := (l8 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o10 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (3) (27*q+27) = 6*q+8 := by
  have h : ph q 0 (27*q+24) = 6*q+5 := by
      have h := (l14 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o11 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (3) (36*q+36) = 24*q+25 := by
  have h : ph q 0 (36*q+36) = 24*q+22 := by
      have h := (l38 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o12 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (3*q+2) (12*q+10) = 36*q+33 := by
  have h : ph q 2 (9*q+8) = 36*q+33 := by
      have h := (l30 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o13 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (3*q+2) (24*q+20) = 18*q+16 := by
  have h : ph q 2 (21*q+18) = 15*q+14 := by
      have h := (l23 q (by omega)).2.1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o14 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (3*q+2) (36*q+34) = 12*q+10 := by
  have h : ph q 2 (36*q+34) = 9*q+8 := by
      have h := (l32 q (by omega)).2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o15 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (3*q+7) (30*q+32) = 36*q+34 := by
  have h : ph q 1 (27*q+25) = 36*q+34 := by
      have h := (l32 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o16 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (3*q+7) (33*q+34) = 12*q+15 := by
  have h : ph q 1 (30*q+27) = 9*q+8 := by
      have h := (l21 q (by omega)).2.1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o17 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (3*q+7) (36*q+34) = 18*q+21 := by
  have h : ph q 1 (36*q+34) = 15*q+14 := by
      have h := (l31 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o18 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (6*q+6) (27*q+23) = 27*q+27 := by
  have h : ph q 0 (21*q+17) = 21*q+21 := by
      have h := (l3 q (by omega) 0 (by omega) (0) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o19 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (6*q+6) (27*q+27) = 27*q+24 := by
  have h : ph q 0 (21*q+21) = 21*q+18 := by
      have h := (l2 q (by omega) 0 (by omega) (0) (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o20 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (6*q+8) (24*q+25) = 36*q+36 := by
  have h : ph q 2 (18*q+17) = 36*q+36 := by
      have h := (l39 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o21 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (9*q+2) (9*q+6) = 24*q+18 := by
  have h : ph q 2 (4) = 15*q+16 := by
      have h := (l3 q (by omega) 2 (by omega) (0) (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o22 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (9*q+3) (24*q+18) = 9*q+6 := by
  have h : ph q 0 (15*q+15) = 3 := by
      have h := (l2 q (by omega) 0 (by omega) (0) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o23 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (9*q+6) (24*q+20) = 18*q+15 := by
  have h : ph q 0 (15*q+14) = 9*q+9 := by
      have h := (l14 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o24 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (9*q+8) (27*q+25) = 36*q+36 := by
  have h : ph q 2 (18*q+17) = 36*q+36 := by
      have h := (l39 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o25 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (9*q+8) (36*q+36) = 33*q+30 := by
  have h : ph q 2 (36*q+36) = 24*q+22 := by
      have h := (l37 q (by omega)).2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o26 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (9*q+9) (21*q+20) = 36*q+36 := by
  have h : ph q 0 (12*q+11) = 36*q+36 := by
      have h := (l37 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o27 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (9*q+9) (30*q+28) = 36*q+34 := by
  have h : ph q 0 (21*q+19) = 36*q+34 := by
      have h := (l31 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o28 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (9*q+9) (36*q+37) = 21*q+20 := by
  have h : ph q 0 (36*q+37) = 12*q+11 := by
      have h := (l42 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o29 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (12*q+10) (18*q+16) = 24*q+20 := by
  have h : ph q 1 (6*q+6) = 12*q+10 := by
      have h := (l26 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o30 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (12*q+11) (18*q+15) = 36*q+35 := by
  have h : ph q 2 (6*q+4) = 36*q+35 := by
      have h := (l36 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o31 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (12*q+11) (30*q+29) = 36*q+31 := by
  have h : ph q 2 (18*q+18) = 24*q+20 := by
      have h := (l3 q (by omega) 2 (by omega) (3*q-1) (by omega)).2.2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o32 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (12*q+11) (36*q+31) = 30*q+30 := by
  have h : ph q 2 (24*q+20) = 18*q+19 := by
      have h := (l2 q (by omega) 2 (by omega) (3*q-1) (by omega)).2.2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o33 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (12*q+11) (36*q+35) = 30*q+28 := by
  have h : ph q 2 (36*q+35) = 18*q+17 := by
      have h := (l35 q (by omega)).2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o34 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (12*q+13) (12*q+15) = 30*q+30 := by
  have h : ph q 1 (2) = 18*q+17 := by
      have h := (l16 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o35 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (12*q+13) (18*q+15) = 30*q+28 := by
  have h : ph q 1 (6*q+2) = 18*q+15 := by
      have h := (l3 q (by omega) 1 (by omega) (3*q-1) (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o36 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (12*q+13) (30*q+30) = 36*q+33 := by
  have h : ph q 1 (18*q+17) = 36*q+33 := by
      have h := (l29 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o37 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (12*q+14) (30*q+28) = 18*q+15 := by
  have h : ph q 2 (18*q+14) = 6*q+1 := by
      have h := (l2 q (by omega) 2 (by omega) (3*q-1) (by omega)).2.1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o38 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (12*q+14) (30*q+31) = 36*q+36 := by
  have h : ph q 2 (18*q+17) = 36*q+36 := by
      have h := (l39 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o39 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (12*q+14) (36*q+35) = 30*q+31 := by
  have h : ph q 2 (36*q+35) = 18*q+17 := by
      have h := (l35 q (by omega)).2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o40 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (12*q+15) (24*q+25) = 18*q+21 := by
  have h : ph q 0 (12*q+10) = 6*q+6 := by
      have h := (l19 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o41 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (12*q+15) (30*q+32) = 36*q+33 := by
  have h : ph q 0 (18*q+17) = 36*q+33 := by
      have h := (l28 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o42 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (12*q+15) (33*q+34) = 36*q+34 := by
  have h : ph q 0 (21*q+19) = 36*q+34 := by
      have h := (l31 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o43 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (12*q+15) (36*q+33) = 30*q+31 := by
  have h : ph q 0 (36*q+33) = 18*q+16 := by
      have h := (l29 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o44 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (18*q+15) (18*q+17) = 30*q+27 := by
  have h : ph q 0 (2) = 12*q+12 := by
      have h := (l12 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o45 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (18*q+15) (24*q+20) = 24*q+18 := by
  have h : ph q 0 (6*q+5) = 6*q+3 := by
      have h := (l8 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o46 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (18*q+16) (24*q+23) = 36*q+37 := by
  have h : ph q 1 (6*q+7) = 36*q+37 := by
      have h := (l41 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o47 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (18*q+16) (36*q+37) = 24*q+21 := by
  have h : ph q 1 (36*q+37) = 6*q+5 := by
      have h := (l40 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o48 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (18*q+17) (24*q+20) = 30*q+27 := by
  have h : ph q 2 (6*q+3) = 12*q+10 := by
      have h := (l6 q (by omega)).2.1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o49 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (18*q+17) (24*q+22) = 36*q+38 := by
  have h : ph q 2 (6*q+5) = 36*q+38 := by
      have h := (l45 q (by omega)).1
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o50 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (18*q+18) (24*q+23) = 24*q+21 := by
  have h : ph q 0 (6*q+5) = 6*q+3 := by
      have h := (l8 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o51 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (18*q+21) (24*q+25) = 33*q+34 := by
  have h : ph q 0 (6*q+4) = 15*q+13 := by
      have h := (l17 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o52 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (18*q+21) (30*q+32) = 36*q+36 := by
  have h : ph q 0 (12*q+11) = 36*q+36 := by
      have h := (l37 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o53 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (18*q+21) (36*q+37) = 30*q+32 := by
  have h : ph q 0 (36*q+37) = 12*q+11 := by
      have h := (l42 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o54 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (21*q+20) (36*q+34) = 30*q+28 := by
  have h : ph q 2 (36*q+34) = 9*q+8 := by
      have h := (l32 q (by omega)).2
      exact (congrArg (ph q 2) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o55 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (24*q+22) (30*q+27) = 36*q+38 := by
  have h : ph q 1 (6*q+5) = 36*q+38 := by
      have h := (l44 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o56 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (24*q+25) (30*q+32) = 36*q+37 := by
  have h : ph q 1 (6*q+7) = 36*q+37 := by
      have h := (l41 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o57 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (27*q+25) (33*q+30) = 36*q+38 := by
  have h : ph q 1 (6*q+5) = 36*q+38 := by
      have h := (l44 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o58 (q : ℕ) (hq : 5 ≤ q) (B : Bas (36*q+33) (ph q) (D q)) : fB (36*q+33) (ph q) (D q) (27*q+25) (36*q+37) = 33*q+30 := by
  have h : ph q 1 (36*q+37) = 6*q+5 := by
      have h := (l40 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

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
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem hnew (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ new, ¬ GB (36*q+33) (L q p.1) (L q p.2) := nGB2 <|
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (9*q+2) (9*q+3) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (12*q+13) (12*q+14) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (27*q+23) (27*q+24) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (30*q+29) (30*q+30) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (30*q+31) (30*q+32) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (36*q+33) (36*q+34) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (36*q+33) (36*q+35) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (36*q+33) (36*q+37) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (36*q+34) (36*q+36) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (36*q+34) (36*q+38) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (36*q+35) (36*q+36) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (36*q+35) (36*q+37) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (36*q+36) (36*q+37) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (36*q+36) (36*q+38) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (36*q+33) (36*q+37) (36*q+38) by unfold GB; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem hL (q : ℕ) (hq : 5 ≤ q) : ∀ i, i + 1 < 47 → L q i < L q (i+1) := by
  intro i hi
  have : i < 46 := by omega
  interval_cases i
  · show 0 < 3; omega
  · show 3 < 3*q+2; omega
  · show 3*q+2 < 3*q+7; omega
  · show 3*q+7 < 6*q+6; omega
  · show 6*q+6 < 6*q+8; omega
  · show 6*q+8 < 9*q+2; omega
  · show 9*q+2 < 9*q+3; omega
  · show 9*q+3 < 9*q+6; omega
  · show 9*q+6 < 9*q+8; omega
  · show 9*q+8 < 9*q+9; omega
  · show 9*q+9 < 12*q+10; omega
  · show 12*q+10 < 12*q+11; omega
  · show 12*q+11 < 12*q+13; omega
  · show 12*q+13 < 12*q+14; omega
  · show 12*q+14 < 12*q+15; omega
  · show 12*q+15 < 18*q+15; omega
  · show 18*q+15 < 18*q+16; omega
  · show 18*q+16 < 18*q+17; omega
  · show 18*q+17 < 18*q+18; omega
  · show 18*q+18 < 18*q+21; omega
  · show 18*q+21 < 21*q+20; omega
  · show 21*q+20 < 24*q+18; omega
  · show 24*q+18 < 24*q+20; omega
  · show 24*q+20 < 24*q+21; omega
  · show 24*q+21 < 24*q+22; omega
  · show 24*q+22 < 24*q+23; omega
  · show 24*q+23 < 24*q+25; omega
  · show 24*q+25 < 27*q+23; omega
  · show 27*q+23 < 27*q+24; omega
  · show 27*q+24 < 27*q+25; omega
  · show 27*q+25 < 27*q+27; omega
  · show 27*q+27 < 30*q+27; omega
  · show 30*q+27 < 30*q+28; omega
  · show 30*q+28 < 30*q+29; omega
  · show 30*q+29 < 30*q+30; omega
  · show 30*q+30 < 30*q+31; omega
  · show 30*q+31 < 30*q+32; omega
  · show 30*q+32 < 33*q+30; omega
  · show 33*q+30 < 33*q+34; omega
  · show 33*q+34 < 36*q+31; omega
  · show 36*q+31 < 36*q+33; omega
  · show 36*q+33 < 36*q+34; omega
  · show 36*q+34 < 36*q+35; omega
  · show 36*q+35 < 36*q+36; omega
  · show 36*q+36 < 36*q+37; omega
  · show 36*q+37 < 36*q+38; omega

private def pos (q x : ℕ) : ℕ :=
  if 27*q+24 ≤ x ∧ x ≤ 30*q+29 then 0 + (x - (27*q+24))
  else if 9*q+3 ≤ x ∧ x ≤ 12*q+13 then 3*q+6 + (x - (9*q+3))
  else if 30*q+30 ≤ x ∧ x ≤ 30*q+31 then 6*q+17 + (x - (30*q+30))
  else if 12*q+14 ≤ x ∧ x ≤ 27*q+23 then 6*q+19 + (x - (12*q+14))
  else if 0 ≤ x ∧ x ≤ 9*q+2 then 21*q+29 + (9*q+2 - x)
  else if 30*q+32 ≤ x ∧ x ≤ 36*q+32 then 30*q+32 + (36*q+32 - x)
  else if x = 36*q+37 then 36*q+33
  else if x = 36*q+34 then 36*q+34
  else if x = 36*q+35 then 36*q+35
  else if x = 36*q+38 then 36*q+36
  else if x = 36*q+33 then 36*q+37
  else if x = 36*q+36 then 36*q+38
  else x

/-- The vertex at the place `k` along the paths. -/
private def P (q k : ℕ) : ℕ :=
  if k < 3*q+6 then 27*q+24 + (k - (0))
  else if k < 6*q+17 then 9*q+3 + (k - (3*q+6))
  else if k < 6*q+19 then 30*q+30 + (k - (6*q+17))
  else if k < 21*q+29 then 12*q+14 + (k - (6*q+19))
  else if k < 30*q+32 then 9*q+2 - (k - (21*q+29))
  else if k < 36*q+33 then 36*q+32 - (k - (30*q+32))
  else if k < 36*q+34 then 36*q+37
  else if k < 36*q+35 then 36*q+34
  else if k < 36*q+36 then 36*q+35
  else if k < 36*q+37 then 36*q+38
  else if k < 36*q+38 then 36*q+33
  else if k < 36*q+39 then 36*q+36
  else k

lemma pe0 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 27*q+24 ≤ x ∧ x ≤ 30*q+29) : pos q x = 0 + (x - (27*q+24)) := by
  unfold pos
  rw [if_pos (by omega)]

lemma Pe0 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 0 ≤ k ∧ k < 3*q+6) : P q k = 27*q+24 + (k - (0)) := by
  unfold P
  rw [if_pos (by omega)]

lemma pe1 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 9*q+3 ≤ x ∧ x ≤ 12*q+13) : pos q x = 3*q+6 + (x - (9*q+3)) := by
  unfold pos
  iterate 1 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe1 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 3*q+6 ≤ k ∧ k < 6*q+17) : P q k = 9*q+3 + (k - (3*q+6)) := by
  unfold P
  iterate 1 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe2 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 30*q+30 ≤ x ∧ x ≤ 30*q+31) : pos q x = 6*q+17 + (x - (30*q+30)) := by
  unfold pos
  iterate 2 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe2 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 6*q+17 ≤ k ∧ k < 6*q+19) : P q k = 30*q+30 + (k - (6*q+17)) := by
  unfold P
  iterate 2 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe3 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 12*q+14 ≤ x ∧ x ≤ 27*q+23) : pos q x = 6*q+19 + (x - (12*q+14)) := by
  unfold pos
  iterate 3 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe3 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 6*q+19 ≤ k ∧ k < 21*q+29) : P q k = 12*q+14 + (k - (6*q+19)) := by
  unfold P
  iterate 3 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe4 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 0 ≤ x ∧ x ≤ 9*q+2) : pos q x = 21*q+29 + (9*q+2 - x) := by
  unfold pos
  iterate 4 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe4 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 21*q+29 ≤ k ∧ k < 30*q+32) : P q k = 9*q+2 - (k - (21*q+29)) := by
  unfold P
  iterate 4 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe5 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : 30*q+32 ≤ x ∧ x ≤ 36*q+32) : pos q x = 30*q+32 + (36*q+32 - x) := by
  unfold pos
  iterate 5 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe5 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 30*q+32 ≤ k ∧ k < 36*q+33) : P q k = 36*q+32 - (k - (30*q+32)) := by
  unfold P
  iterate 5 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe6 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+37) : pos q x = 36*q+33 := by
  unfold pos
  iterate 6 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe6 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 36*q+33 ≤ k ∧ k < 36*q+34) : P q k = 36*q+37 := by
  unfold P
  iterate 6 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe7 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+34) : pos q x = 36*q+34 := by
  unfold pos
  iterate 7 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe7 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 36*q+34 ≤ k ∧ k < 36*q+35) : P q k = 36*q+34 := by
  unfold P
  iterate 7 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe8 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+35) : pos q x = 36*q+35 := by
  unfold pos
  iterate 8 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe8 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 36*q+35 ≤ k ∧ k < 36*q+36) : P q k = 36*q+35 := by
  unfold P
  iterate 8 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe9 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+38) : pos q x = 36*q+36 := by
  unfold pos
  iterate 9 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe9 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 36*q+36 ≤ k ∧ k < 36*q+37) : P q k = 36*q+38 := by
  unfold P
  iterate 9 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe10 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+33) : pos q x = 36*q+37 := by
  unfold pos
  iterate 10 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe10 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 36*q+37 ≤ k ∧ k < 36*q+38) : P q k = 36*q+33 := by
  unfold P
  iterate 10 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pe11 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (h : x = 36*q+36) : pos q x = 36*q+38 := by
  unfold pos
  iterate 11 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma Pe11 (q : ℕ) (hq : 5 ≤ q) (k : ℕ) (h : 36*q+38 ≤ k ∧ k < 36*q+39) : P q k = 36*q+36 := by
  unfold P
  iterate 11 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma posP (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (hx : x < 36*q+39) : pos q x < 36*q+39 ∧ P q (pos q x) = x := by
  rcases (show (27*q+24 ≤ x ∧ x ≤ 30*q+29) ∨ (9*q+3 ≤ x ∧ x ≤ 12*q+13) ∨ (30*q+30 ≤ x ∧ x ≤ 30*q+31) ∨ (12*q+14 ≤ x ∧ x ≤ 27*q+23) ∨ (0 ≤ x ∧ x ≤ 9*q+2) ∨ (30*q+32 ≤ x ∧ x ≤ 36*q+32) ∨ (x = 36*q+37) ∨ (x = 36*q+34) ∨ (x = 36*q+35) ∨ (x = 36*q+38) ∨ (x = 36*q+33) ∨ (x = 36*q+36) by omega) with h | h | h | h | h | h | h | h | h | h | h | h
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

private def J (q : ℕ) : List (ℕ × ℕ) := [(12*q+13, 30*q+30), (30*q+31, 12*q+14), (0, 36*q+32), (30*q+32, 36*q+37), (36*q+37, 36*q+34), (36*q+34, 36*q+35), (36*q+35, 36*q+38), (36*q+38, 36*q+33), (36*q+33, 36*q+36)]

lemma hN (q : ℕ) (hq : 5 ≤ q) : ∀ k, k+1 < 36*q+39 → k ≠ 3*q+5 → k ≠ 21*q+28 →
    P q (k+1) = P q k + 1 ∧ P q k + 1 < 36*q+33 ∨ P q k = P q (k+1) + 1 ∧ P q k < 36*q+33 ∨ (P q k, P q (k+1)) ∈ J q := by
  intro k h1 h2 h3
  rcases (show (0 ≤ k ∧ k+1 < 3*q+6) ∨ (3*q+6 ≤ k ∧ k+1 < 6*q+17) ∨ (6*q+17 ≤ k ∧ k+1 < 6*q+19) ∨ (6*q+19 ≤ k ∧ k+1 < 21*q+29) ∨ (21*q+29 ≤ k ∧ k+1 < 30*q+32) ∨ (30*q+32 ≤ k ∧ k+1 < 36*q+33) ∨ k+1 = 6*q+17 ∨ k+1 = 6*q+19 ∨ k+1 = 30*q+32 ∨ k+1 = 36*q+33 ∨ k+1 = 36*q+34 ∨ k+1 = 36*q+35 ∨ k+1 = 36*q+36 ∨ k+1 = 36*q+37 ∨ k+1 = 36*q+38 by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [Pe0 q hq k (by omega), Pe0 q hq (k+1) (by omega)]; left; omega
  · rw [Pe1 q hq k (by omega), Pe1 q hq (k+1) (by omega)]; left; omega
  · rw [Pe2 q hq k (by omega), Pe2 q hq (k+1) (by omega)]; left; omega
  · rw [Pe3 q hq k (by omega), Pe3 q hq (k+1) (by omega)]; left; omega
  · rw [Pe4 q hq k (by omega), Pe4 q hq (k+1) (by omega)]; right; left; omega
  · rw [Pe5 q hq k (by omega), Pe5 q hq (k+1) (by omega)]; right; left; omega
  · rw [(Pe1 q hq k (by omega)).trans (show _ = 12*q+13 by omega), (Pe2 q hq (k+1) (by omega)).trans (show _ = 30*q+30 by omega)]; right; right; exact .head _
  · rw [(Pe2 q hq k (by omega)).trans (show _ = 30*q+31 by omega), (Pe3 q hq (k+1) (by omega)).trans (show _ = 12*q+14 by omega)]; right; right; exact .tail _ (.head _)
  · rw [(Pe4 q hq k (by omega)).trans (show _ = 0 by omega), (Pe5 q hq (k+1) (by omega)).trans (show _ = 36*q+32 by omega)]; right; right; exact .tail _ (.tail _ (.head _))
  · rw [(Pe5 q hq k (by omega)).trans (show _ = 30*q+32 by omega), (Pe6 q hq (k+1) (by omega)).trans (show _ = 36*q+37 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.head _)))
  · rw [(Pe6 q hq k (by omega)).trans (show _ = 36*q+37 by omega), (Pe7 q hq (k+1) (by omega)).trans (show _ = 36*q+34 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · rw [(Pe7 q hq k (by omega)).trans (show _ = 36*q+34 by omega), (Pe8 q hq (k+1) (by omega)).trans (show _ = 36*q+35 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · rw [(Pe8 q hq k (by omega)).trans (show _ = 36*q+35 by omega), (Pe9 q hq (k+1) (by omega)).trans (show _ = 36*q+38 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  · rw [(Pe9 q hq k (by omega)).trans (show _ = 36*q+38 by omega), (Pe10 q hq (k+1) (by omega)).trans (show _ = 36*q+33 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · rw [(Pe10 q hq k (by omega)).trans (show _ = 36*q+33 by omega), (Pe11 q hq (k+1) (by omega)).trans (show _ = 36*q+36 by omega)]; right; right; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

lemma hJ (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ J q, GB (36*q+33) p.1 p.2 → Pr (L q) dh p.1 p.2 :=
  List.forall_mem_cons.2 ⟨fun _ => ⟨(13, 35), by decide, Or.inl ⟨show 12*q+13 = 12*q+13 by omega, show 30*q+30 = 30*q+30 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun _ => ⟨(14, 36), by decide, Or.inr ⟨show 30*q+31 = 30*q+31 by omega, show 12*q+14 = 12*q+14 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+33) (0) (36*q+32) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun _ => ⟨(37, 45), by decide, Or.inl ⟨show 30*q+32 = 30*q+32 by omega, show 36*q+37 = 36*q+37 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+33) (36*q+37) (36*q+34) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+33) (36*q+34) (36*q+35) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+33) (36*q+35) (36*q+38) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+33) (36*q+38) (36*q+33) from g) (by unfold GB; omega),
  List.forall_mem_cons.2 ⟨fun g => absurd (show GB (36*q+33) (36*q+33) (36*q+36) from g) (by unfold GB; omega),
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩

lemma h1 (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ nh, Br (3*q+5) (21*q+28) (pos q (L q p.1)) (pos q (L q p.2)) :=
  List.forall_mem_cons.2 ⟨show Br (3*q+5) (21*q+28) (pos q (9*q+2)) (pos q (9*q+3)) by rw [pe4 q hq (9*q+2) (by omega), pe1 q hq (9*q+3) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3*q+5) (21*q+28) (pos q (12*q+13)) (pos q (12*q+14)) by rw [pe1 q hq (12*q+13) (by omega), pe3 q hq (12*q+14) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3*q+5) (21*q+28) (pos q (27*q+23)) (pos q (27*q+24)) by rw [pe3 q hq (27*q+23) (by omega), pe0 q hq (27*q+24) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3*q+5) (21*q+28) (pos q (30*q+29)) (pos q (30*q+30)) by rw [pe0 q hq (30*q+29) (by omega), pe2 q hq (30*q+30) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3*q+5) (21*q+28) (pos q (30*q+31)) (pos q (30*q+32)) by rw [pe2 q hq (30*q+31) (by omega), pe5 q hq (30*q+32) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3*q+5) (21*q+28) (pos q (36*q+33)) (pos q (36*q+34)) by rw [pe10 q hq (36*q+33) (by omega), pe7 q hq (36*q+34) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3*q+5) (21*q+28) (pos q (36*q+33)) (pos q (36*q+35)) by rw [pe10 q hq (36*q+33) (by omega), pe8 q hq (36*q+35) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3*q+5) (21*q+28) (pos q (36*q+33)) (pos q (36*q+37)) by rw [pe10 q hq (36*q+33) (by omega), pe6 q hq (36*q+37) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3*q+5) (21*q+28) (pos q (36*q+34)) (pos q (36*q+36)) by rw [pe7 q hq (36*q+34) (by omega), pe11 q hq (36*q+36) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3*q+5) (21*q+28) (pos q (36*q+34)) (pos q (36*q+38)) by rw [pe7 q hq (36*q+34) (by omega), pe9 q hq (36*q+38) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3*q+5) (21*q+28) (pos q (36*q+35)) (pos q (36*q+36)) by rw [pe8 q hq (36*q+35) (by omega), pe11 q hq (36*q+36) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3*q+5) (21*q+28) (pos q (36*q+35)) (pos q (36*q+37)) by rw [pe8 q hq (36*q+35) (by omega), pe6 q hq (36*q+37) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3*q+5) (21*q+28) (pos q (36*q+36)) (pos q (36*q+37)) by rw [pe11 q hq (36*q+36) (by omega), pe6 q hq (36*q+37) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3*q+5) (21*q+28) (pos q (36*q+36)) (pos q (36*q+38)) by rw [pe11 q hq (36*q+36) (by omega), pe9 q hq (36*q+38) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show Br (3*q+5) (21*q+28) (pos q (36*q+37)) (pos q (36*q+38)) by rw [pe6 q hq (36*q+37) (by omega), pe9 q hq (36*q+38) (by omega)]; unfold Br; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

lemma h0 (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ dh, ¬ Br (3*q+5) (21*q+28) (pos q (L q p.1)) (pos q (L q p.2)) :=
  List.forall_mem_cons.2 ⟨show ¬ Br (3*q+5) (21*q+28) (pos q (12*q+13)) (pos q (30*q+30)) by rw [pe1 q hq (12*q+13) (by omega), pe2 q hq (30*q+30) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (3*q+5) (21*q+28) (pos q (12*q+14)) (pos q (30*q+31)) by rw [pe3 q hq (12*q+14) (by omega), pe2 q hq (30*q+31) (by omega)]; unfold Br; omega,
  List.forall_mem_cons.2 ⟨show ¬ Br (3*q+5) (21*q+28) (pos q (30*q+32)) (pos q (36*q+37)) by rw [pe5 q hq (30*q+32) (by omega), pe6 q hq (36*q+37) (by omega)]; unfold Br; omega,
  List.forall_mem_nil _⟩⟩⟩

lemma hR (q : ℕ) (hq : 5 ≤ q) : ∀ v, v+1 < 36*q+33 → ¬ Br (3*q+5) (21*q+28) (pos q v) (pos q (v+1)) ∨ Pr (L q) nh v (v+1) := by
  intro v hv
  rcases (show (0 ≤ v ∧ v < 9*q+2) ∨ v = 9*q+2 ∨ (9*q+3 ≤ v ∧ v < 12*q+13) ∨ v = 12*q+13 ∨ (12*q+14 ≤ v ∧ v < 27*q+23) ∨ v = 27*q+23 ∨ (27*q+24 ≤ v ∧ v < 30*q+29) ∨ v = 30*q+29 ∨ (30*q+30 ≤ v ∧ v < 30*q+31) ∨ v = 30*q+31 ∨ (30*q+32 ≤ v ∧ v < 36*q+32) by omega) with h | h | h | h | h | h | h | h | h | h | h
  · left; rw [pe4 q hq v (by omega), pe4 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(6, 7), by decide, Or.inl ⟨show 9*q+2 = 9*q+2 by omega, show 9*q+2+1 = 9*q+3 by omega⟩⟩
  · left; rw [pe1 q hq v (by omega), pe1 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(13, 14), by decide, Or.inl ⟨show 12*q+13 = 12*q+13 by omega, show 12*q+13+1 = 12*q+14 by omega⟩⟩
  · left; rw [pe3 q hq v (by omega), pe3 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(28, 29), by decide, Or.inl ⟨show 27*q+23 = 27*q+23 by omega, show 27*q+23+1 = 27*q+24 by omega⟩⟩
  · left; rw [pe0 q hq v (by omega), pe0 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(34, 35), by decide, Or.inl ⟨show 30*q+29 = 30*q+29 by omega, show 30*q+29+1 = 30*q+30 by omega⟩⟩
  · left; rw [pe2 q hq v (by omega), pe2 q hq (v+1) (by omega)]; unfold Br; omega
  · subst h; right; exact ⟨(36, 37), by decide, Or.inl ⟨show 30*q+31 = 30*q+31 by omega, show 30*q+31+1 = 30*q+32 by omega⟩⟩
  · left; rw [pe5 q hq v (by omega), pe5 q hq (v+1) (by omega)]; unfold Br; omega

lemma hX (q : ℕ) (hq : 5 ≤ q) : ∀ p ∈ Xs (36*q+33), ¬ Br (3*q+5) (21*q+28) (pos q p.1) (pos q p.2) ∨ Pr (L q) nh p.1 p.2 :=
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (3*q+5) (21*q+28) (pos q (0)) (pos q (36*q+32)) by rw [pe4 q hq (0) (by omega), pe5 q hq (36*q+32) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(41, 42), by decide, Or.inl ⟨show 36*q+33 = 36*q+33 by omega, show 36*q+34 = 36*q+34 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(41, 43), by decide, Or.inl ⟨show 36*q+33 = 36*q+33 by omega, show 36*q+35 = 36*q+35 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (3*q+5) (21*q+28) (pos q (36*q+33)) (pos q (36*q+36)) by rw [pe10 q hq (36*q+33) (by omega), pe11 q hq (36*q+36) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(41, 45), by decide, Or.inl ⟨show 36*q+33 = 36*q+33 by omega, show 36*q+37 = 36*q+37 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (3*q+5) (21*q+28) (pos q (36*q+33)) (pos q (36*q+38)) by rw [pe10 q hq (36*q+33) (by omega), pe9 q hq (36*q+38) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (3*q+5) (21*q+28) (pos q (36*q+34)) (pos q (36*q+35)) by rw [pe7 q hq (36*q+34) (by omega), pe8 q hq (36*q+35) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(42, 44), by decide, Or.inl ⟨show 36*q+34 = 36*q+34 by omega, show 36*q+36 = 36*q+36 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (3*q+5) (21*q+28) (pos q (36*q+34)) (pos q (36*q+37)) by rw [pe7 q hq (36*q+34) (by omega), pe6 q hq (36*q+37) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(42, 46), by decide, Or.inl ⟨show 36*q+34 = 36*q+34 by omega, show 36*q+38 = 36*q+38 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(43, 44), by decide, Or.inl ⟨show 36*q+35 = 36*q+35 by omega, show 36*q+36 = 36*q+36 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(43, 45), by decide, Or.inl ⟨show 36*q+35 = 36*q+35 by omega, show 36*q+37 = 36*q+37 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inl (show ¬ Br (3*q+5) (21*q+28) (pos q (36*q+35)) (pos q (36*q+38)) by rw [pe8 q hq (36*q+35) (by omega), pe9 q hq (36*q+38) (by omega)]; unfold Br; omega),
  List.forall_mem_cons.2 ⟨Or.inr ⟨(44, 45), by decide, Or.inl ⟨show 36*q+36 = 36*q+36 by omega, show 36*q+37 = 36*q+37 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(44, 46), by decide, Or.inl ⟨show 36*q+36 = 36*q+36 by omega, show 36*q+38 = 36*q+38 by omega⟩⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨(45, 46), by decide, Or.inl ⟨show 36*q+37 = 36*q+37 by omega, show 36*q+38 = 36*q+38 by omega⟩⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

lemma pos_inj (q : ℕ) (hq : 5 ≤ q) : ∀ v < 36*q+39, ∀ u < 36*q+39, pos q v = pos q u → v = u := by
  intro v hv u hu e
  rw [← (posP q hq v hv).2, e, (posP q hq u hu).2]

lemma x0_9 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+33) (L q 0) (L q 9) = 9*q+8 := by
  show xc (36*q+33) (0) (9*q+8) = _
  unfold xc df; split_ifs <;> omega

lemma x0_12 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+33) (L q 0) (L q 12) = 12*q+11 := by
  show xc (36*q+33) (0) (12*q+11) = _
  unfold xc df; split_ifs <;> omega

lemma x0_17 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+33) (L q 0) (L q 17) = 18*q+16 := by
  show xc (36*q+33) (0) (18*q+16) = _
  unfold xc df; split_ifs <;> omega

lemma x0_25 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+33) (L q 0) (L q 25) = 24*q+22 := by
  show xc (36*q+33) (0) (24*q+22) = _
  unfold xc df; split_ifs <;> omega

lemma x0_33 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+33) (L q 0) (L q 33) = 30*q+28 := by
  show xc (36*q+33) (0) (30*q+28) = _
  unfold xc df; split_ifs <;> omega

lemma x0_40 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+33) (L q 0) (L q 40) = 36*q+31 := by
  show xc (36*q+33) (0) (36*q+31) = _
  unfold xc df; split_ifs <;> omega

lemma x0_41 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+33) (L q 0) (L q 41) = 36*q+33 := by
  show xc (36*q+33) (0) (36*q+33) = _
  unfold xc df; split_ifs <;> omega

lemma x0_42 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+33) (L q 0) (L q 42) = 36*q+34 := by
  show xc (36*q+33) (0) (36*q+34) = _
  unfold xc df; split_ifs <;> omega

lemma x0_43 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+33) (L q 0) (L q 43) = 36*q+35 := by
  show xc (36*q+33) (0) (36*q+35) = _
  unfold xc df; split_ifs <;> omega

lemma x0_44 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+33) (L q 0) (L q 44) = 36*q+36 := by
  show xc (36*q+33) (0) (36*q+36) = _
  unfold xc df; split_ifs <;> omega

lemma x0_45 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+33) (L q 0) (L q 45) = 36*q+37 := by
  show xc (36*q+33) (0) (36*q+37) = _
  unfold xc df; split_ifs <;> omega

lemma x0_46 (q : ℕ) (hq : 5 ≤ q) : xc (36*q+33) (L q 0) (L q 46) = 36*q+38 := by
  show xc (36*q+33) (0) (36*q+38) = _
  unfold xc df; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem result (q : ℕ) (hq : 5 ≤ q) : ∃ τ : Fin (36*q+33+6) → Perm (Fin (36*q+33+6)),
    TriRot (fun i j => Br (3*q+5) (21*q+28) i.val j.val) τ := by
  have B := bas q hq
  refine asm B 47 (L q) (by omega) (hL q hq) (show 36*q+38 < 36*q+33 + 6 by omega) T0 T1 new del ck (hold q hq B) (hnew q hq)
    W ?_ os fc (pos q) (fun v hv => (posP q hq v hv).1) (pos_inj q hq) _ _
    (adj_of (L q) (pos q) (P q) nh dh (J q) (Xs (36*q+33)) (by omega) (fun v hv => (posP q hq v hv).1) (fun v hv => (posP q hq v hv).2) (hN q hq) (hJ q hq) (h1 q hq) (h0 q hq)
      (hR q hq) (hX q hq) (.head _) (Xs2 _))
  intro a ha
  by_cases c0 : a = 0
  · subst c0; right
    refine ⟨show 0 < 36*q+33 by omega, by decide +kernel, 2, by unfold dom; omega, (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (36*q+33) (L q 0) (L q 40) by rw [x0_40 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (36*q+33) (L q 0) (L q 41) by rw [x0_41 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (36*q+33) (L q 0) (L q 42) by rw [x0_42 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (36*q+33) (L q 0) (L q 44) by rw [x0_44 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (36*q+33) (L q 0) (L q 45) by rw [x0_45 q hq]; omega), (List.forall_mem_cons.2 ⟨(show 2 ≠ xc (36*q+33) (L q 0) (L q 46) by rw [x0_46 q hq]; omega), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩), ?_⟩
    intro R hR st al
    refine connH0 q hq R hR ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx n0 n1 n2 n3 n4 n5
      have h := st x hx (List.forall_mem_cons.2 ⟨(show x ≠ xc (36*q+33) (L q 0) (L q 40) by rw [x0_40 q hq]; exact n0), (List.forall_mem_cons.2 ⟨(show x ≠ xc (36*q+33) (L q 0) (L q 41) by rw [x0_41 q hq]; exact n1), (List.forall_mem_cons.2 ⟨(show x ≠ xc (36*q+33) (L q 0) (L q 42) by rw [x0_42 q hq]; exact n2), (List.forall_mem_cons.2 ⟨(show x ≠ xc (36*q+33) (L q 0) (L q 44) by rw [x0_44 q hq]; exact n3), (List.forall_mem_cons.2 ⟨(show x ≠ xc (36*q+33) (L q 0) (L q 45) by rw [x0_45 q hq]; exact n4), (List.forall_mem_cons.2 ⟨(show x ≠ xc (36*q+33) (L q 0) (L q 46) by rw [x0_46 q hq]; exact n5), List.forall_mem_nil _⟩)⟩)⟩)⟩)⟩)⟩)
      rw [show L q 0 % 3 = 0 from (show (0) % 3 = 0 by omega)] at h
      exact h
    · have h : R (xc (36*q+33) (L q 0) (L q 40)) (xc (36*q+33) (L q 0) (L q 12)) := al (40, 12) (by decide)
      rw [x0_40 q hq, x0_12 q hq] at h; exact h
    · have h : R (xc (36*q+33) (L q 0) (L q 41)) (xc (36*q+33) (L q 0) (L q 43)) := al (41, 43) (by decide)
      rw [x0_41 q hq, x0_43 q hq] at h; exact h
    · have h : R (xc (36*q+33) (L q 0) (L q 42)) (xc (36*q+33) (L q 0) (L q 33)) := al (42, 33) (by decide)
      rw [x0_42 q hq, x0_33 q hq] at h; exact h
    · have h : R (xc (36*q+33) (L q 0) (L q 44)) (xc (36*q+33) (L q 0) (L q 9)) := al (44, 9) (by decide)
      rw [x0_44 q hq, x0_9 q hq] at h; exact h
    · have h : R (xc (36*q+33) (L q 0) (L q 45)) (xc (36*q+33) (L q 0) (L q 17)) := al (45, 17) (by decide)
      rw [x0_45 q hq, x0_17 q hq] at h; exact h
    · have h : R (xc (36*q+33) (L q 0) (L q 46)) (xc (36*q+33) (L q 0) (L q 25)) := al (46, 25) (by decide)
      rw [x0_46 q hq, x0_25 q hq] at h; exact h
  · skip
    left; exact (show ∀ a < 47, a ≠ 0 → W a = [] by decide) a ha c0

end C3.E
end

section
open Equiv
namespace C7

lemma Br_symm {b1 b2 v u : ℕ} (h : Br b1 b2 v u) : Br b1 b2 u v := by unfold Br at *; omega

private def nxt {n : ℕ} (l : List (Fin n)) (u : Fin n) : Fin n := l.getD ((l.idxOf u + 1) % l.length) u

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
private def ix (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => bif Nat.beq a k then 0 else ix k l + 1
private def nodB : List ℕ → Bool
  | [] => true
  | a :: l => l.all (fun b => !Nat.beq a b) && nodB l
private def adB (b1 b2 v u : ℕ) : Bool := !Nat.beq v u && ((!Nat.beq (v+1) u || (Nat.beq v b1 || Nat.beq v b2)) && (!Nat.beq (u+1) v || (Nat.beq u b1 || Nat.beq u b2)))
private def nxN (l : List ℕ) (k : ℕ) : ℕ := l.getD ((ix k l + 1) % l.length) k
private def rowOK (n b1 b2 : ℕ) (d : List (List ℕ)) (v : ℕ) : Bool :=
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
private def dig (R u : ℕ) : ℕ := Nat.mod (Nat.shiftRight R (Nat.mul 8 u)) 256
/-- Row `w`; `G` holds the rows in groups of 16. -/
private def gr (G : List ℕ) (w : ℕ) : ℕ := Nat.mod (Nat.shiftRight (List.rec (fun _ => 0) (fun a _ ih k => Nat.rec a (fun k _ => ih k) k) G (Nat.div w 16)) (Nat.mul 2048 (Nat.mod w 16))) (Nat.pow 2 2048)
/-- The neighbours of `v` as a set of bits, and their number. -/
private def nb (n b1 b2 v : ℕ) : ℕ := (2^n-1) ^^^ ((1 <<< v) ^^^ ((bif Nat.beq v b1 || (Nat.beq v b2 || Nat.ble n (v+1)) then 0 else 1 <<< (v+1)) ^^^
  (bif Nat.beq v 0 || (Nat.beq v (b1+1) || Nat.beq v (b2+1)) then 0 else 1 <<< (v-1))))
private def dn (n b1 b2 v : ℕ) : ℕ := n - 1 - (bif Nat.beq v b1 || (Nat.beq v b2 || Nat.ble n (v+1)) then 0 else 1) -
  (bif Nat.beq v 0 || (Nat.beq v (b1+1) || Nat.beq v (b2+1)) then 0 else 1)
private def go (G : List ℕ) (R v s M k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun u a => Nat.beq u s && Nat.beq a M) (fun _ ih u a => Nat.beq (Nat.mod (Nat.shiftRight a u) 2) 0 && fc (dig R u) fun w =>
      Nat.beq (dig (gr G w) v) u && fc (Nat.lor a (Nat.shiftLeft 1 u)) fun a' => ih w a') k
private def rowF (n b1 b2 : ℕ) (G : List ℕ) (v : ℕ) : Bool :=
  fc (dn n b1 b2 v) fun d => fc (gr G v) fun R => fc ((v+2)%n) fun s => fc (nb n b1 b2 v) fun M =>
    Nat.ble 2 d && go G R v s M d s 0
private def walk (R : ℕ) : ℕ → ℕ → List ℕ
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
private def pk : List ℕ → ℕ → ℕ → List ℕ → (List ℕ → Bool) → Bool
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
theorem tri_75 : ∃ τ : Fin 75 → Perm (Fin 75), TriRot (fun i j => Br 8 49 i.val j.val) τ := by
  refine fixed 75 8 49 69 3
    [(51,9,true),(12,14,true),(60,2,true),(26,25,true),(11,12,false),(68,7,false),(73,1,true),(70,1,true),(71,1,true),(74,1,true),(69,1,true),(72,1,true)]
    [[(2,24),(3,19),(4,31),(5,20),(6,32),(7,21),(8,33),(9,22),(10,28),(11,9),(12,30),(13,60),(14,62),(15,64),(16,66),(17,45),(18,57),(19,4),(20,6),(21,8),(22,12),(24,41),(25,61),(26,63),(27,65),(28,52),(29,18),(30,3),(31,5),(32,7),(33,67),(34,36),(36,44),(37,43),(38,42),(39,51),(41,29),(42,39),(43,38),(44,37),(45,47),(46,16),(47,56),(48,55),(49,54),(50,53),(51,11),(52,40),(53,35),(54,50),(55,49),(56,48),(57,10),(60,2),(61,13),(62,25),(63,14),(64,26),(65,15),(66,27)],[(2,35),(3,19),(4,31),(5,20),(6,32),(7,21),(8,33),(9,67),(10,57),(12,22),(14,62),(15,64),(16,66),(17,45),(18,59),(19,4),(20,6),(21,8),(22,46),(24,41),(25,61),(26,63),(27,65),(28,40),(29,12),(30,3),(31,5),(32,7),(33,9),(36,44),(37,43),(38,42),(39,23),(40,10),(41,51),(42,39),(43,38),(44,37),(45,36),(46,18),(47,56),(48,55),(49,54),(50,53),(51,28),(53,30),(54,50),(55,49),(56,48),(57,17),(58,60),(59,47),(60,24),(61,13),(62,25),(63,14),(64,26),(65,15),(66,27),(67,16)],[(2,11),(3,19),(4,31),(5,20),(6,32),(7,21),(8,33),(9,22),(12,41),(13,60),(14,62),(15,64),(16,66),(18,2),(19,4),(20,6),(21,8),(22,67),(23,45),(24,47),(25,61),(26,63),(27,65),(28,52),(29,57),(30,3),(31,5),(32,7),(33,9),(34,18),(36,44),(37,43),(38,42),(39,29),(40,12),(41,23),(42,39),(43,38),(44,37),(45,36),(47,59),(48,55),(49,54),(50,53),(51,16),(53,51),(54,50),(55,49),(56,48),(57,28),(58,40),(59,30),(60,24),(61,13),(62,25),(63,14),(64,26),(65,15),(66,27),(67,58)]]
    [[(23,72),(35,69),(40,70),(58,73),(59,74),(67,71),(69,34),(70,17),(71,59),(72,46),(73,23),(74,58)],[(11,74),(13,73),(23,72),(34,71),(35,69),(52,70),(69,52),(70,29),(71,2),(72,34),(73,11),(74,58)],[(10,71),(11,74),(17,69),(35,72),(46,73),(52,70),(69,34),(70,17),(71,35),(72,46),(73,56),(74,10)]]
    [[35,35,17],[40,52,52],[67,34,10],[23,23,35],[58,13,46],[59,11,11]]
    [(0,34,44),(0,36,47),(0,45,36),(0,67,23),(0,69,71),(0,70,58),(0,72,17),(0,73,34),(0,74,46),(3,14,49),(3,54,12),(3,72,14),(5,22,34),(5,44,22),(5,70,69),(10,62,39),(10,67,70),(10,70,27),(11,12,42),(11,15,12),(12,50,51),(12,54,14),(15,42,33),(15,44,42),(17,52,63),(17,72,70),(18,41,70),(18,58,41),(18,73,72),(22,69,70),(23,33,58),(23,59,60),(23,67,71),(23,71,73),(25,26,58),(25,27,69),(25,33,26),(26,71,72),(27,49,67),(27,60,69),(27,62,61),(27,67,39),(33,35,44),(33,44,57),(33,71,58),(34,36,44),(34,47,45),(34,73,69),(35,46,57),(35,57,74),(39,49,72),(39,62,70),(39,73,49),(41,72,73),(45,47,73),(46,74,72),(49,62,72),(50,54,51),(52,72,63),(52,73,74),(58,70,74),(59,67,60),(61,62,69),(61,72,71),(63,74,73),(69,73,71),(70,72,74)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_111 : ∃ τ : Fin 111 → Perm (Fin 111), TriRot (fun i j => Br 11 70 i.val j.val) τ := by
  refine fixed 111 11 70 105 3
    [(78,12,true),(21,17,true),(90,2,true),(38,40,true),(20,21,false),(104,13,false),(109,1,true),(106,1,true),(107,1,true),(110,1,true),(105,1,true),(108,1,true)]
    [[(2,36),(3,28),(4,46),(5,29),(6,47),(7,30),(8,48),(9,31),(10,49),(11,32),(12,50),(13,33),(14,51),(15,34),(16,43),(17,15),(18,45),(19,90),(20,92),(21,94),(22,96),(23,98),(24,100),(25,102),(26,69),(27,87),(28,4),(29,6),(30,8),(31,10),(32,12),(33,14),(34,18),(36,62),(37,91),(38,93),(39,95),(40,97),(41,99),(42,101),(43,79),(44,27),(45,3),(46,5),(47,7),(48,9),(49,11),(50,13),(51,103),(52,54),(54,68),(55,67),(56,66),(57,65),(58,64),(59,63),(60,78),(62,44),(63,60),(64,59),(65,58),(66,57),(67,56),(68,55),(69,71),(70,25),(71,86),(72,85),(73,84),(74,83),(75,82),(76,81),(77,80),(78,17),(79,61),(80,53),(81,77),(82,76),(83,75),(84,74),(85,73),(86,72),(87,16),(90,2),(91,19),(92,37),(93,20),(94,38),(95,21),(96,39),(97,22),(98,40),(99,23),(100,41),(101,24),(102,42)],[(2,53),(3,28),(4,46),(5,29),(6,47),(7,30),(8,48),(9,31),(10,49),(11,32),(12,50),(13,33),(14,51),(15,103),(16,87),(18,34),(20,92),(21,94),(22,96),(23,98),(24,100),(25,102),(26,69),(27,89),(28,4),(29,6),(30,8),(31,10),(32,12),(33,14),(34,70),(36,62),(37,91),(38,93),(39,95),(40,97),(41,99),(42,101),(43,61),(44,18),(45,3),(46,5),(47,7),(48,9),(49,11),(50,13),(51,15),(54,68),(55,67),(56,66),(57,65),(58,64),(59,63),(60,35),(61,16),(62,78),(63,60),(64,59),(65,58),(66,57),(67,56),(68,55),(69,54),(70,27),(71,86),(72,85),(73,84),(74,83),(75,82),(76,81),(77,80),(78,43),(80,45),(81,77),(82,76),(83,75),(84,74),(85,73),(86,72),(87,26),(88,90),(89,71),(90,36),(91,19),(92,37),(93,20),(94,38),(95,21),(96,39),(97,22),(98,40),(99,23),(100,41),(101,24),(102,42),(103,25)],[(2,17),(3,28),(4,46),(5,29),(6,47),(7,30),(8,48),(9,31),(10,49),(11,32),(12,50),(13,33),(14,51),(15,34),(18,62),(19,90),(20,92),(21,94),(22,96),(23,98),(24,100),(25,102),(27,2),(28,4),(29,6),(30,8),(31,10),(32,12),(33,14),(34,103),(35,69),(36,71),(37,91),(38,93),(39,95),(40,97),(41,99),(42,101),(43,79),(44,87),(45,3),(46,5),(47,7),(48,9),(49,11),(50,13),(51,15),(52,27),(54,68),(55,67),(56,66),(57,65),(58,64),(59,63),(60,44),(61,18),(62,35),(63,60),(64,59),(65,58),(66,57),(67,56),(68,55),(69,54),(71,89),(72,85),(73,84),(74,83),(75,82),(76,81),(77,80),(78,25),(80,78),(81,77),(82,76),(83,75),(84,74),(85,73),(86,72),(87,43),(88,61),(89,45),(90,36),(91,19),(92,37),(93,20),(94,38),(95,21),(96,39),(97,22),(98,40),(99,23),(100,41),(101,24),(102,42),(103,88)]]
    [[(35,108),(53,105),(61,106),(88,109),(89,110),(103,107),(105,52),(106,26),(107,89),(108,70),(109,35),(110,88)],[(17,110),(19,109),(35,108),(52,107),(53,105),(79,106),(105,79),(106,44),(107,2),(108,52),(109,17),(110,88)],[(16,107),(17,110),(26,105),(53,108),(70,109),(79,106),(105,52),(106,26),(107,53),(108,70),(109,86),(110,16)]]
    [[53,53,26],[61,79,79],[103,52,16],[35,35,53],[88,19,70],[89,17,17]]
    [(0,52,68),(0,54,71),(0,69,54),(0,103,35),(0,105,107),(0,106,88),(0,108,26),(0,109,52),(0,110,70),(3,20,73),(3,81,18),(3,108,20),(8,34,52),(8,68,34),(8,106,105),(13,92,57),(13,100,106),(13,106,39),(18,77,78),(18,81,20),(20,21,66),(20,24,21),(24,66,51),(24,68,66),(26,79,96),(26,108,106),(27,62,106),(27,88,62),(27,109,108),(34,105,106),(35,51,88),(35,89,90),(35,103,107),(35,107,109),(37,38,88),(37,39,105),(37,51,38),(38,107,108),(39,73,100),(39,90,105),(39,92,91),(39,100,57),(51,53,68),(51,68,87),(51,107,88),(52,54,68),(52,71,69),(52,109,105),(53,70,87),(53,87,110),(57,73,108),(57,92,106),(57,109,73),(62,108,109),(69,71,109),(70,110,108),(73,92,108),(77,81,78),(79,108,96),(79,109,110),(88,106,110),(89,103,90),(91,92,105),(91,108,107),(96,110,109),(105,109,107),(106,108,110)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_147 : ∃ τ : Fin 147 → Perm (Fin 147), TriRot (fun i j => Br 14 91 i.val j.val) τ := by
  refine fixed 147 14 91 141 3
    [(105,15,true),(30,20,true),(120,2,true),(50,55,true),(29,30,false),(140,19,false),(145,1,true),(142,1,true),(143,1,true),(146,1,true),(141,1,true),(144,1,true)]
    [[(2,48),(3,37),(4,61),(5,38),(6,62),(7,39),(8,63),(9,40),(10,64),(11,41),(12,65),(13,42),(14,66),(15,43),(16,67),(17,44),(18,68),(19,45),(20,69),(21,46),(22,58),(23,21),(24,60),(25,120),(26,122),(27,124),(28,126),(29,128),(30,130),(31,132),(32,134),(33,136),(34,138),(35,93),(36,117),(37,4),(38,6),(39,8),(40,10),(41,12),(42,14),(43,16),(44,18),(45,20),(46,24),(48,83),(49,121),(50,123),(51,125),(52,127),(53,129),(54,131),(55,133),(56,135),(57,137),(58,106),(59,36),(60,3),(61,5),(62,7),(63,9),(64,11),(65,13),(66,15),(67,17),(68,19),(69,139),(70,72),(72,92),(73,91),(74,90),(75,89),(76,88),(77,87),(78,86),(79,85),(80,84),(81,105),(83,59),(84,81),(85,80),(86,79),(87,78),(88,77),(89,76),(90,75),(91,74),(92,73),(93,95),(94,34),(95,116),(96,115),(97,114),(98,113),(99,112),(100,111),(101,110),(102,109),(103,108),(104,107),(105,23),(106,82),(107,71),(108,104),(109,103),(110,102),(111,101),(112,100),(113,99),(114,98),(115,97),(116,96),(117,22),(120,2),(121,25),(122,49),(123,26),(124,50),(125,27),(126,51),(127,28),(128,52),(129,29),(130,53),(131,30),(132,54),(133,31),(134,55),(135,32),(136,56),(137,33),(138,57)],[(2,71),(3,37),(4,61),(5,38),(6,62),(7,39),(8,63),(9,40),(10,64),(11,41),(12,65),(13,42),(14,66),(15,43),(16,67),(17,44),(18,68),(19,45),(20,69),(21,139),(22,117),(24,46),(26,122),(27,124),(28,126),(29,128),(30,130),(31,132),(32,134),(33,136),(34,138),(35,93),(36,119),(37,4),(38,6),(39,8),(40,10),(41,12),(42,14),(43,16),(44,18),(45,20),(46,94),(48,83),(49,121),(50,123),(51,125),(52,127),(53,129),(54,131),(55,133),(56,135),(57,137),(58,82),(59,24),(60,3),(61,5),(62,7),(63,9),(64,11),(65,13),(66,15),(67,17),(68,19),(69,21),(72,92),(73,91),(74,90),(75,89),(76,88),(77,87),(78,86),(79,85),(80,84),(81,47),(82,22),(83,105),(84,81),(85,80),(86,79),(87,78),(88,77),(89,76),(90,75),(91,74),(92,73),(93,72),(94,36),(95,116),(96,115),(97,114),(98,113),(99,112),(100,111),(101,110),(102,109),(103,108),(104,107),(105,58),(107,60),(108,104),(109,103),(110,102),(111,101),(112,100),(113,99),(114,98),(115,97),(116,96),(117,35),(118,120),(119,95),(120,48),(121,25),(122,49),(123,26),(124,50),(125,27),(126,51),(127,28),(128,52),(129,29),(130,53),(131,30),(132,54),(133,31),(134,55),(135,32),(136,56),(137,33),(138,57),(139,34)],[(2,23),(3,37),(4,61),(5,38),(6,62),(7,39),(8,63),(9,40),(10,64),(11,41),(12,65),(13,42),(14,66),(15,43),(16,67),(17,44),(18,68),(19,45),(20,69),(21,46),(24,83),(25,120),(26,122),(27,124),(28,126),(29,128),(30,130),(31,132),(32,134),(33,136),(34,138),(36,2),(37,4),(38,6),(39,8),(40,10),(41,12),(42,14),(43,16),(44,18),(45,20),(46,139),(47,93),(48,95),(49,121),(50,123),(51,125),(52,127),(53,129),(54,131),(55,133),(56,135),(57,137),(58,106),(59,117),(60,3),(61,5),(62,7),(63,9),(64,11),(65,13),(66,15),(67,17),(68,19),(69,21),(70,36),(72,92),(73,91),(74,90),(75,89),(76,88),(77,87),(78,86),(79,85),(80,84),(81,59),(82,24),(83,47),(84,81),(85,80),(86,79),(87,78),(88,77),(89,76),(90,75),(91,74),(92,73),(93,72),(95,119),(96,115),(97,114),(98,113),(99,112),(100,111),(101,110),(102,109),(103,108),(104,107),(105,34),(107,105),(108,104),(109,103),(110,102),(111,101),(112,100),(113,99),(114,98),(115,97),(116,96),(117,58),(118,82),(119,60),(120,48),(121,25),(122,49),(123,26),(124,50),(125,27),(126,51),(127,28),(128,52),(129,29),(130,53),(131,30),(132,54),(133,31),(134,55),(135,32),(136,56),(137,33),(138,57),(139,118)]]
    [[(47,144),(71,141),(82,142),(118,145),(119,146),(139,143),(141,70),(142,35),(143,119),(144,94),(145,47),(146,118)],[(23,146),(25,145),(47,144),(70,143),(71,141),(106,142),(141,106),(142,59),(143,2),(144,70),(145,23),(146,118)],[(22,143),(23,146),(35,141),(71,144),(94,145),(106,142),(141,70),(142,35),(143,71),(144,94),(145,116),(146,22)]]
    [[71,71,35],[82,106,106],[139,70,22],[47,47,71],[118,25,94],[119,23,23]]
    [(0,70,92),(0,72,95),(0,93,72),(0,139,47),(0,141,143),(0,142,118),(0,144,35),(0,145,70),(0,146,94),(3,26,97),(3,108,24),(3,144,26),(11,46,70),(11,92,46),(11,142,141),(16,122,75),(16,133,142),(16,142,51),(24,104,105),(24,108,26),(29,30,90),(29,33,30),(33,90,69),(33,92,90),(35,106,129),(35,144,142),(36,83,142),(36,118,83),(36,145,144),(46,141,142),(47,69,118),(47,119,120),(47,139,143),(47,143,145),(49,50,118),(49,51,141),(49,69,50),(50,143,144),(51,97,133),(51,120,141),(51,122,121),(51,133,75),(69,71,92),(69,92,117),(69,143,118),(70,72,92),(70,95,93),(70,145,141),(71,94,117),(71,117,146),(75,97,144),(75,122,142),(75,145,97),(83,144,145),(93,95,145),(94,146,144),(97,122,144),(104,108,105),(106,144,129),(106,145,146),(118,142,146),(119,139,120),(121,122,141),(121,144,143),(129,146,145),(141,145,143),(142,144,146)] ?_
  decide +kernel

end C7
end

section
open Equiv
namespace C7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_183 : ∃ τ : Fin 183 → Perm (Fin 183), TriRot (fun i j => Br 17 112 i.val j.val) τ := by
  refine fixed 183 17 112 177 3
    [(132,18,true),(39,23,true),(150,2,true),(62,70,true),(38,39,false),(176,25,false),(181,1,true),(178,1,true),(179,1,true),(182,1,true),(177,1,true),(180,1,true)]
    [[(2,60),(3,46),(4,76),(5,47),(6,77),(7,48),(8,78),(9,49),(10,79),(11,50),(12,80),(13,51),(14,81),(15,52),(16,82),(17,53),(18,83),(19,54),(20,84),(21,55),(22,85),(23,56),(24,86),(25,57),(26,87),(27,58),(28,73),(29,27),(30,75),(31,150),(32,152),(33,154),(34,156),(35,158),(36,160),(37,162),(38,164),(39,166),(40,168),(41,170),(42,172),(43,174),(44,117),(45,147),(46,4),(47,6),(48,8),(49,10),(50,12),(51,14),(52,16),(53,18),(54,20),(55,22),(56,24),(57,26),(58,30),(60,104),(61,151),(62,153),(63,155),(64,157),(65,159),(66,161),(67,163),(68,165),(69,167),(70,169),(71,171),(72,173),(73,133),(74,45),(75,3),(76,5),(77,7),(78,9),(79,11),(80,13),(81,15),(82,17),(83,19),(84,21),(85,23),(86,25),(87,175),(88,90),(90,116),(91,115),(92,114),(93,113),(94,112),(95,111),(96,110),(97,109),(98,108),(99,107),(100,106),(101,105),(102,132),(104,74),(105,102),(106,101),(107,100),(108,99),(109,98),(110,97),(111,96),(112,95),(113,94),(114,93),(115,92),(116,91),(117,119),(118,43),(119,146),(120,145),(121,144),(122,143),(123,142),(124,141),(125,140),(126,139),(127,138),(128,137),(129,136),(130,135),(131,134),(132,29),(133,103),(134,89),(135,131),(136,130),(137,129),(138,128),(139,127),(140,126),(141,125),(142,124),(143,123),(144,122),(145,121),(146,120),(147,28),(150,2),(151,31),(152,61),(153,32),(154,62),(155,33),(156,63),(157,34),(158,64),(159,35),(160,65),(161,36),(162,66),(163,37),(164,67),(165,38),(166,68),(167,39),(168,69),(169,40),(170,70),(171,41),(172,71),(173,42),(174,72)],[(2,89),(3,46),(4,76),(5,47),(6,77),(7,48),(8,78),(9,49),(10,79),(11,50),(12,80),(13,51),(14,81),(15,52),(16,82),(17,53),(18,83),(19,54),(20,84),(21,55),(22,85),(23,56),(24,86),(25,57),(26,87),(27,175),(28,147),(30,58),(32,152),(33,154),(34,156),(35,158),(36,160),(37,162),(38,164),(39,166),(40,168),(41,170),(42,172),(43,174),(44,117),(45,149),(46,4),(47,6),(48,8),(49,10),(50,12),(51,14),(52,16),(53,18),(54,20),(55,22),(56,24),(57,26),(58,118),(60,104),(61,151),(62,153),(63,155),(64,157),(65,159),(66,161),(67,163),(68,165),(69,167),(70,169),(71,171),(72,173),(73,103),(74,30),(75,3),(76,5),(77,7),(78,9),(79,11),(80,13),(81,15),(82,17),(83,19),(84,21),(85,23),(86,25),(87,27),(90,116),(91,115),(92,114),(93,113),(94,112),(95,111),(96,110),(97,109),(98,108),(99,107),(100,106),(101,105),(102,59),(103,28),(104,132),(105,102),(106,101),(107,100),(108,99),(109,98),(110,97),(111,96),(112,95),(113,94),(114,93),(115,92),(116,91),(117,90),(118,45),(119,146),(120,145),(121,144),(122,143),(123,142),(124,141),(125,140),(126,139),(127,138),(128,137),(129,136),(130,135),(131,134),(132,73),(134,75),(135,131),(136,130),(137,129),(138,128),(139,127),(140,126),(141,125),(142,124),(143,123),(144,122),(145,121),(146,120),(147,44),(148,150),(149,119),(150,60),(151,31),(152,61),(153,32),(154,62),(155,33),(156,63),(157,34),(158,64),(159,35),(160,65),(161,36),(162,66),(163,37),(164,67),(165,38),(166,68),(167,39),(168,69),(169,40),(170,70),(171,41),(172,71),(173,42),(174,72),(175,43)],[(2,29),(3,46),(4,76),(5,47),(6,77),(7,48),(8,78),(9,49),(10,79),(11,50),(12,80),(13,51),(14,81),(15,52),(16,82),(17,53),(18,83),(19,54),(20,84),(21,55),(22,85),(23,56),(24,86),(25,57),(26,87),(27,58),(30,104),(31,150),(32,152),(33,154),(34,156),(35,158),(36,160),(37,162),(38,164),(39,166),(40,168),(41,170),(42,172),(43,174),(45,2),(46,4),(47,6),(48,8),(49,10),(50,12),(51,14),(52,16),(53,18),(54,20),(55,22),(56,24),(57,26),(58,175),(59,117),(60,119),(61,151),(62,153),(63,155),(64,157),(65,159),(66,161),(67,163),(68,165),(69,167),(70,169),(71,171),(72,173),(73,133),(74,147),(75,3),(76,5),(77,7),(78,9),(79,11),(80,13),(81,15),(82,17),(83,19),(84,21),(85,23),(86,25),(87,27),(88,45),(90,116),(91,115),(92,114),(93,113),(94,112),(95,111),(96,110),(97,109),(98,108),(99,107),(100,106),(101,105),(102,74),(103,30),(104,59),(105,102),(106,101),(107,100),(108,99),(109,98),(110,97),(111,96),(112,95),(113,94),(114,93),(115,92),(116,91),(117,90),(119,149),(120,145),(121,144),(122,143),(123,142),(124,141),(125,140),(126,139),(127,138),(128,137),(129,136),(130,135),(131,134),(132,43),(134,132),(135,131),(136,130),(137,129),(138,128),(139,127),(140,126),(141,125),(142,124),(143,123),(144,122),(145,121),(146,120),(147,73),(148,103),(149,75),(150,60),(151,31),(152,61),(153,32),(154,62),(155,33),(156,63),(157,34),(158,64),(159,35),(160,65),(161,36),(162,66),(163,37),(164,67),(165,38),(166,68),(167,39),(168,69),(169,40),(170,70),(171,41),(172,71),(173,42),(174,72),(175,148)]]
    [[(59,180),(89,177),(103,178),(148,181),(149,182),(175,179),(177,88),(178,44),(179,149),(180,118),(181,59),(182,148)],[(29,182),(31,181),(59,180),(88,179),(89,177),(133,178),(177,133),(178,74),(179,2),(180,88),(181,29),(182,148)],[(28,179),(29,182),(44,177),(89,180),(118,181),(133,178),(177,88),(178,44),(179,89),(180,118),(181,146),(182,28)]]
    [[89,89,44],[103,133,133],[175,88,28],[59,59,89],[148,31,118],[149,29,29]]
    [(0,88,116),(0,90,119),(0,117,90),(0,175,59),(0,177,179),(0,178,148),(0,180,44),(0,181,88),(0,182,118),(3,32,121),(3,135,30),(3,180,32),(14,58,88),(14,116,58),(14,178,177),(19,152,93),(19,166,178),(19,178,63),(30,131,132),(30,135,32),(38,39,114),(38,42,39),(42,114,87),(42,116,114),(44,133,162),(44,180,178),(45,104,178),(45,148,104),(45,181,180),(58,177,178),(59,87,148),(59,149,150),(59,175,179),(59,179,181),(61,62,148),(61,63,177),(61,87,62),(62,179,180),(63,121,166),(63,150,177),(63,152,151),(63,166,93),(87,89,116),(87,116,147),(87,179,148),(88,90,116),(88,119,117),(88,181,177),(89,118,147),(89,147,182),(93,121,180),(93,152,178),(93,181,121),(104,180,181),(117,119,181),(118,182,180),(121,152,180),(131,135,132),(133,180,162),(133,181,182),(148,178,182),(149,175,150),(151,152,177),(151,180,179),(162,182,181),(177,181,179),(178,180,182)] ?_
  decide +kernel

end C7
end

section
open OMA.S_oeis_a394083
/-- The cycle complement of order `n`, n % 36 = 3, has a rotation with the step's number of faces. -/
theorem famE (n : ℕ) (hn : 43 ≤ n) (h : n % 36 = 3) :
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 3) / 3 := by
  have G : ∃ b1 b2, 1 ≤ b1 ∧ b1 + 2 ≤ b2 ∧ b2 + 3 ≤ n ∧ ∃ τ : Fin n → Equiv.Perm (Fin n), TriRot (fun i j => C7.Br b1 b2 i.val j.val) τ := by
    rcases (show n = 75 ∨ n = 111 ∨ n = 147 ∨ n = 183 ∨ 219 ≤ n by omega) with e | e | e | e | e
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_75⟩ <;> omega
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_111⟩ <;> omega
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_147⟩ <;> omega
    · subst e; refine ⟨_, _, ?_, ?_, ?_, C7.tri_183⟩ <;> omega
    · obtain ⟨q, rfl⟩ : ∃ q, n = 36*q+33+6 := ⟨(n-39)/36, by omega⟩
      refine ⟨_, _, ?_, ?_, ?_, C3.E.result q (by omega)⟩ <;> omega
  obtain ⟨b1, b2, h1, h2, h3, τ, hτ⟩ := G
  obtain ⟨r, hr, hf⟩ := Del.cycle_of_br (by omega) ⟨h1, h2, h3⟩ τ hτ.cyc hτ.supp hτ.tri
  exact ⟨r, hr, by omega⟩
end

end Cyc3E

namespace OMA.R_oeis_a394083_R1_H3_R1_H2_R1
open OMA.S_oeis_a394083

/-- The orders n % 24 = 6. -/
def H1 : Prop :=
  ∀ n : ℕ, 43 ≤ n → n % 24 = 6 →
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 3) / 3

/-- The orders n % 24 = 18. -/
def H2 : Prop :=
  ∀ n : ℕ, 43 ≤ n → n % 24 = 18 →
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 3) / 3

/-- The orders n % 36 = 15. -/
def H3 : Prop :=
  ∀ n : ℕ, 43 ≤ n → n % 36 = 15 →
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 3) / 3

/-- The orders n % 36 = 27. -/
def H4 : Prop :=
  ∀ n : ℕ, 43 ≤ n → n % 36 = 27 →
    ∃ r : Equiv.Perm (Dart n), IsRotation r ∧ faces r = (n * (n - 3) - 3) / 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a394083_R1_H3_R1.H2 := by
  intro a b c d n hn hl h
  have h43 : 43 ≤ n := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
    omega
  rcases (show n % 24 = 6 ∨ n % 24 = 18 ∨ n % 36 = 15 ∨ n % 36 = 27 ∨ n % 36 = 3 by omega) with e | e | e | e | e
  · exact a n h43 e
  · exact b n h43 e
  · exact c n h43 e
  · exact d n h43 e
  · exact Cyc3E.famE n h43 e

end OMA.R_oeis_a394083_R1_H3_R1_H2_R1
