import OMAStatements.S_mo_484138
import Mathlib.RingTheory.Ideal.Quotient.Defs

open OMA.S_mo_484138

namespace OMA.P_mo_484138

variable {A : Type} [Ring A] {gr : ℤ → AddSubgroup A} {d : A →+ A}

lemma tr (n : ℤ) (x : A) :
    x ∈ truncLe0 A gr d n ↔ x = 0 ∨ (n ≤ 0 ∧ x ∈ gr n ∧ (n = 0 → d x = 0)) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · simp only [truncLe0, if_pos hn, hn.le, hn.ne, false_implies, and_true, true_and]
    exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ zero_mem _) id⟩
  · change (x ∈ gr 0 ∧ d x = 0) ↔ x = 0 ∨ (0 ≤ (0 : ℤ) ∧ x ∈ gr 0 ∧ (0 = (0 : ℤ) → d x = 0))
    simp only [le_refl, true_and, true_implies]
    exact ⟨Or.inr, fun h => h.elim (by rintro rfl; exact ⟨zero_mem _, map_zero _⟩) id⟩
  · simp [truncLe0, hn.not_gt, hn.ne', hn.not_ge]

lemma tr_le {n : ℤ} {x : A} (hx : x ∈ truncLe0 A gr d n) : x ∈ gr n := by
  rcases (tr n x).mp hx with rfl | h
  · exact zero_mem _
  · exact h.2.1

lemma tr_cycle {n : ℤ} {x : A} (hn : n ≤ 0) (hx : x ∈ gr n) (hc : d x = 0) :
    x ∈ truncLe0 A gr d n :=
  (tr n x).mpr (Or.inr ⟨hn, hx, fun _ => hc⟩)

lemma images (dg : IsDGAlgebra A gr d)
    (acy : ∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A gr d n) :
    IsDGAlgebra A (truncLe0 A gr d) d ∧
    IsDGMorphism A A (truncLe0 A gr d) d gr d (RingHom.id A) ∧
    (∀ n : ℤ, IsCohomIsoAt A A (truncLe0 A gr d) d gr d (RingHom.id A) n) ∧
    ∃ (Z0 : Subring A) (H0 : Type) (_ : Ring H0) (π : Z0 →+* H0),
      (∀ x : A, x ∈ Z0 ↔ x ∈ truncLe0 A gr d 0) ∧
      (∀ x : Z0, ∀ y : A, y ∈ gr (-1) →
        ∃ dy : Z0, (dy : A) = d y ∧ π (x + dy) = π x) ∧
      (∀ x : Z0, π x = 0 → ∃ y : A, y ∈ gr (-1) ∧ d y = (x : A)) ∧
      (∀ h : H0, ∃ x : Z0, π x = h) ∧
      (∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A (truncLe0 A gr d) d n ∧
        IsSubAcyclicAt H0 (concDeg0 H0) 0 n) := by
  obtain ⟨one_gr, mul_gr, dd, dg_gr, leib⟩ := dg
  have mul_cycle (a b : A) (ha : a ∈ gr 0) (hda : d a = 0) (hdb : d b = 0) :
      d (a * b) = 0 := by rw [leib 0 a b ha]; simp [hda, hdb]
  have tr_prev {n : ℤ} {x y : A} (hx : x ∈ truncLe0 A gr d n)
      (hy : y ∈ gr (n - 1)) (he : d y = x) :
      ∃ z : A, z ∈ truncLe0 A gr d (n - 1) ∧ d z = x := by
    rcases (tr n x).mp hx with rfl | h
    · exact ⟨0, zero_mem _, map_zero _⟩
    · exact ⟨y, (tr _ _).mpr (Or.inr ⟨by omega, hy, fun e => by omega⟩), he⟩
  refine ⟨⟨tr_cycle le_rfl one_gr (by simpa using leib 0 1 1 one_gr), ?_, dd, ?_, ?_⟩,
    ⟨fun _ _ hx => tr_le hx, fun _ => rfl⟩, ?_, ?_⟩
  · intro m n a b ha hb
    rcases (tr m a).mp ha with rfl | ⟨hm, hga, hda⟩
    · simpa using (zero_mem (truncLe0 A gr d (m + n)))
    rcases (tr n b).mp hb with rfl | ⟨hn, hgb, hdb⟩
    · simpa using (zero_mem (truncLe0 A gr d (m + n)))
    refine (tr _ _).mpr (Or.inr ⟨by omega, mul_gr m n a b hga hgb, fun e => ?_⟩)
    obtain rfl : m = 0 := by omega
    obtain rfl : n = 0 := by omega
    exact mul_cycle a b hga (hda rfl) (hdb rfl)
  · intro n x hx
    rcases (tr n x).mp hx with rfl | ⟨hn, hg, hc⟩
    · simpa using (zero_mem (truncLe0 A gr d (n + 1)))
    by_cases h : n = 0
    · rw [hc h]
      exact zero_mem _
    · exact tr_cycle (by omega) (dg_gr n x hg) (dd x)
  · exact fun m a b ha => leib m a b (tr_le ha)
  · intro n
    constructor
    · rintro x hx _ ⟨y, hy, he⟩
      exact tr_prev hx hy he
    · intro x hx hc
      by_cases h : n ≤ 0
      · exact ⟨x, tr_cycle h hx hc, hc, 0, zero_mem _, by simp⟩
      · obtain ⟨y, hy, he⟩ := acy n (by omega) x hx hc
        exact ⟨0, zero_mem _, map_zero _, y, hy, by simpa using he.symm⟩
  let Z : Subring A :=
    { toAddSubgroup := truncLe0 A gr d 0
      one_mem' := tr_cycle le_rfl one_gr (by simpa using leib 0 1 1 one_gr)
      mul_mem' := by
        intro a b ha hb
        change a ∈ gr 0 ∧ d a = 0 at ha
        change b ∈ gr 0 ∧ d b = 0 at hb
        exact tr_cycle le_rfl (by simpa using mul_gr 0 0 a b ha.1 hb.1)
          (mul_cycle a b ha.1 ha.2 hb.2) }
  have zmem (x : Z) : (x : A) ∈ gr 0 ∧ d (x : A) = 0 := x.property
  let I : Ideal Z :=
    { carrier := {x | ∃ y : A, y ∈ gr (-1) ∧ d y = (x : A)}
      zero_mem' := ⟨0, zero_mem _, map_zero _⟩
      add_mem' := by
        rintro a b ⟨y, hy, hdy⟩ ⟨z, hz, hdz⟩
        exact ⟨y + z, add_mem hy hz, by rw [map_add, hdy, hdz]; rfl⟩
      smul_mem' := by
        rintro a b ⟨y, hy, hdy⟩
        refine ⟨(a : A) * y, by simpa using mul_gr 0 (-1) a y (zmem a).1 hy, ?_⟩
        change d ((a : A) * y) = (a : A) * (b : A)
        rw [leib 0 _ _ (zmem a).1]
        simp [(zmem a).2, hdy] }
  letI : I.IsTwoSided := ⟨by
    rintro a b ⟨y, hy, hdy⟩
    refine ⟨y * b, by simpa using mul_gr (-1) 0 y b hy (zmem b).1, ?_⟩
    change d (y * (b : A)) = (a : A) * (b : A)
    rw [leib (-1) _ _ hy]
    simp [(zmem b).2, hdy]⟩
  refine ⟨Z, Z ⧸ I, inferInstance, Ideal.Quotient.mk I, fun _ => Iff.rfl, ?_,
    fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mp hx, Ideal.Quotient.mk_surjective, ?_⟩
  · intro x y hy
    let dy : Z := ⟨d y, tr_cycle le_rfl (by simpa using dg_gr (-1) y hy) (dd y)⟩
    have hz : Ideal.Quotient.mk I dy = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ⟨y, hy, rfl⟩
    exact ⟨dy, rfl, by rw [map_add, hz, add_zero]⟩
  · intro n hn
    constructor
    · intro x hx hc
      obtain ⟨y, hy, he⟩ := acy n hn x (tr_le hx) hc
      exact tr_prev hx hy he
    · intro x hx _
      have h : x = 0 := by simpa [concDeg0, hn] using hx
      exact ⟨0, zero_mem _, by simp [h]⟩

end OMA.P_mo_484138

theorem OMA.solution : type_of% @OMA.S_mo_484138.main := by
  refine ⟨fun A _ gr d => OMA.P_mo_484138.images, ?_, ?_⟩
  · refine ⟨ℤ, inferInstance, fun _ => ⊤, 0, ⟨by simp, by simp, by simp, by simp, ?_⟩, ?_, ?_⟩
    · intro m a b _
      simp
    · intro h
      obtain ⟨y, _, hy⟩ := h 1 (by simp) (by simp)
      simpa using hy
    · intro H0 _ φ h hIso
      have hz : φ 1 = 0 := by simpa [concDeg0] using h.1 1 1 (by simp)
      obtain ⟨y, _, hy⟩ := hIso.1 1 (by simp) (by simp) ⟨0, zero_mem _, by simpa using hz.symm⟩
      simpa using hy
  · intro R _ B C _ _ _ _ dB dC p σ hB hC hp hσ hc
    obtain ⟨s, hs⟩ := hc
    refine ⟨fun n c hz => ⟨s n c, by simpa [hz] using hs n c⟩, ?_⟩
    let t (n : ℤ) := (dB n).comp ((σ n).comp (s n)) +
      (σ (n + 1)).comp ((s (n + 1)).comp (dC (n + 1)))
    refine ⟨t, ?_, ?_⟩
    · intro n c
      simpa [t, hp, hσ] using hs n c
    · intro n c
      simp [t, hB, hC]
