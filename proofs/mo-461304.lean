/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @huddster2000 (upstream commit 8c97b5e77258d8ca4620c0fd761b3bb32d554041).
Proof from @apullin (PR #186015, commit 3d60d8cc6d4ac42015dbb6beda60bfb55f771421).
Source: https://github.com/apullin/open-math-agents/blob/3d60d8cc6d4ac42015dbb6beda60bfb55f771421/proofs/mo-461304.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_mo_461304

-- Problem: mo-461304
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- The singleton test adapts Li, Tringali, and Wang, On cancellativity and power
-- semigroups, arXiv:2611.40845, Lemma 2.1 and Proposition 2.3.
-- The finite strip argument extends the counting idea in Bhowmik and Tringali,
-- On the automorphisms of numerical power monoids, arXiv:2607.23301, Proposition 2.4.

namespace OMA.PowerCardinal

open OMA.S_mo_461304
open Pointwise

variable {S : Type} [Semigroup S]

/-- The nonempty-set solutions to `A Z = B`. -/
abbrev Fiber (A B : NESet S) := { Z : NESet S // nmul A Z = B }

lemma fiber_val {A B : NESet S} (Z : Fiber A B) : A.1 * Z.1.1 = B.1 :=
  congrArg Subtype.val Z.2

lemma symm_nmul (f : NESet S ≃ NESet S)
    (hf : ∀ X Y, f (nmul X Y) = nmul (f X) (f Y)) (X Y : NESet S) :
    f.symm (nmul X Y) = nmul (f.symm X) (f.symm Y) := by
  apply f.injective
  simp [hf]

/-- A multiplicative equivalence identifies corresponding equation fibers. -/
def fiberEquiv (f : NESet S ≃ NESet S)
    (hf : ∀ X Y, f (nmul X Y) = nmul (f X) (f Y)) (A B : NESet S) :
    Fiber A B ≃ Fiber (f A) (f B) where
  toFun Z := ⟨f Z.1, (hf A Z.1).symm.trans (congrArg f Z.2)⟩
  invFun Z := ⟨f.symm Z.1, f.injective (by simpa [hf] using Z.2)⟩
  left_inv Z := Subtype.ext (f.symm_apply_apply Z.1)
  right_inv Z := Subtype.ext (f.apply_symm_apply Z.1)

variable [IsCancelMul S]

/-- If `B` is finite then all solutions are subsets of a fixed finite carrier. -/
lemma finite_fiber_of_finite_output (A B : NESet S) (hB : B.1.Finite) :
    Finite (Fiber A B) := by
  obtain ⟨a, ha⟩ := A.2
  let D := (a * ·) ⁻¹' B.1
  have hD : D.Finite := hB.preimage (fun _ _ _ _ => mul_left_cancel)
  have : Finite D := hD
  have hsub (Z : Fiber A B) : Z.1.1 ⊆ D := by
    intro z hz
    change a * z ∈ B.1
    rw [← Z.2]
    exact Set.mul_mem_mul ha hz
  apply Finite.of_injective (fun Z : Fiber A B => ({z : D | z.1 ∈ Z.1.1} : Set D))
  intro Z W h
  change {z : D | z.1 ∈ Z.1.1} = {z : D | z.1 ∈ W.1.1} at h
  apply Subtype.ext
  apply Subtype.ext
  ext z
  constructor
  · intro hz
    have : (⟨z, hsub Z hz⟩ : D) ∈ {w : D | w.1 ∈ Z.1.1} := hz
    rwa [h] at this
  · intro hz
    have : (⟨z, hsub W hz⟩ : D) ∈ {w : D | w.1 ∈ W.1.1} := hz
    rwa [← h] at this

/-- Li, Tringali, and Wang, arXiv:2611.40845, Lemma 2.1: deleting one
point for each element of `C` embeds `C` into the product equation fiber. -/
lemma mk_option_le_fiber_of_two (A B C : NESet S) (h : Nontrivial (Fiber A B)) :
    Cardinal.mk (Option C.1) ≤ Cardinal.mk (Fiber A (nmul B C)) := by
  classical
  have hnested : ∃ U V : Fiber A B, U.1.1 ⊆ V.1.1 ∧ ∃ y ∈ V.1.1, y ∉ U.1.1 := by
    obtain ⟨U, V, huv⟩ := h.exists_pair_ne
    let W : Fiber A B := ⟨⟨U.1.1 ∪ V.1.1, U.1.2.inl⟩, Subtype.ext (by
      change A.1 * (U.1.1 ∪ V.1.1) = B.1
      rw [Set.mul_union, fiber_val U, fiber_val V, Set.union_self])⟩
    by_cases hvu : V.1.1 ⊆ U.1.1
    · have huv' : ¬ U.1.1 ⊆ V.1.1 := fun he =>
        huv (Subtype.ext (Subtype.ext (Set.Subset.antisymm he hvu)))
      exact ⟨V, W, Set.subset_union_right, by
        obtain ⟨y, hy, hn⟩ := Set.not_subset.mp huv'
        exact ⟨y, Or.inl hy, hn⟩⟩
    · exact ⟨U, W, Set.subset_union_left, by
        obtain ⟨y, hy, hn⟩ := Set.not_subset.mp hvu
        exact ⟨y, Or.inr hy, hn⟩⟩
  obtain ⟨U, V, hUV, y, hyV, hyU⟩ := hnested
  let Q := V.1.1 * C.1
  let D (c : C.1) := Q \ ({y * (c : S)} : Set S)
  have hQc (c : C.1) : y * (c : S) ∈ Q := Set.mul_mem_mul hyV c.2
  have hUc (c : C.1) : U.1.1 * ({c.1} : Set S) ⊆ D c := by
    intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hw
    have he : v = c.1 := Set.mem_singleton_iff.mp hv
    subst v
    refine ⟨Set.mul_mem_mul (hUV hu) c.2, ?_⟩
    exact fun hh => hyU ((mul_right_cancel (Set.mem_singleton_iff.mp hh) : u = y) ▸ hu)
  have hDC (c : C.1) : A.1 * D c = B.1 * C.1 := by
    have hQ : A.1 * Q = B.1 * C.1 := by
      change A.1 * (V.1.1 * C.1) = B.1 * C.1
      rw [← mul_assoc, fiber_val V]
    rw [← hQ]
    apply Set.Subset.antisymm (Set.mul_subset_mul_left Set.sdiff_subset)
    intro t ht
    obtain ⟨a, ha, w, hw, rfl⟩ := Set.mem_mul.mp ht
    by_cases he : w = y * (c : S)
    · subst w
      have ht' : a * (y * (c : S)) ∈ (A.1 * V.1.1) * ({c.1} : Set S) := by
        rw [mul_assoc]
        exact Set.mul_mem_mul ha (Set.mul_mem_mul hyV rfl)
      rw [fiber_val V, ← fiber_val U, mul_assoc] at ht'
      exact Set.mul_subset_mul_left (hUc c) ht'
    · exact Set.mul_mem_mul ha ⟨hw, he⟩
  let del (c : C.1) : Fiber A (nmul B C) :=
    ⟨⟨D c, (U.1.2.mul (Set.singleton_nonempty _)).mono (hUc c)⟩, Subtype.ext (hDC c)⟩
  have hdel : Function.Injective del := by
    intro c d hcd
    apply Subtype.ext
    by_contra hn
    have he : D c = D d := congrArg (fun t : Fiber A (nmul B C) => t.1.1) hcd
    have hm : y * (c : S) ∈ D d :=
      ⟨hQc c, fun hmem => hn (mul_left_cancel (Set.mem_singleton_iff.mp hmem))⟩
    rw [← he] at hm
    exact hm.2 rfl
  let full : Fiber A (nmul B C) := ⟨nmul V.1 C, Subtype.ext (by
    change A.1 * (V.1.1 * C.1) = B.1 * C.1
    rw [← mul_assoc, fiber_val V])⟩
  have hne (c : C.1) : full ≠ del c := by
    intro he
    have he' : Q = D c := congrArg (fun t : Fiber A (nmul B C) => t.1.1) he
    have hm := hQc c
    rw [he'] at hm
    exact hm.2 rfl
  apply Cardinal.mk_le_of_injective (f := fun z : Option C.1 => z.elim full del)
  intro c d hc
  cases c <;> cases d
  · rfl
  · exact (hne _ hc).elim
  · exact (hne _ hc.symm).elim
  · exact congrArg some (hdel hc)

lemma mk_fiber_le_power (A B : NESet S) :
    Cardinal.mk (Fiber A B) ≤ 2 ^ Cardinal.mk ↥B.1 := by
  obtain ⟨a, ha⟩ := A.2
  have hsub (Z : Fiber A B) : (a * ·) '' Z.1.1 ⊆ B.1 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [← fiber_val Z]
    exact Set.mul_mem_mul ha hz
  rw [← Cardinal.mk_set]
  apply Cardinal.mk_le_of_injective (f := fun Z : Fiber A B =>
    {b : B.1 | b.1 ∈ (a * ·) '' Z.1.1})
  intro Z W h
  change {b : B.1 | b.1 ∈ (a * ·) '' Z.1.1} = {b : B.1 | b.1 ∈ (a * ·) '' W.1.1} at h
  apply Subtype.ext
  apply Subtype.ext
  have aux (U V : Fiber A B)
      (hv : {b : B.1 | b.1 ∈ (a * ·) '' U.1.1} = {b : B.1 | b.1 ∈ (a * ·) '' V.1.1}) :
      U.1.1 ⊆ V.1.1 := by
    intro z hz
    have hm : a * z ∈ (a * ·) '' U.1.1 := ⟨z, hz, rfl⟩
    have ht : (⟨a * z, hsub U hm⟩ : B.1) ∈ {b : B.1 | b.1 ∈ (a * ·) '' U.1.1} := hm
    rw [hv] at ht
    obtain ⟨w, hw, he⟩ := ht
    exact mul_left_cancel he ▸ hw
  exact (aux Z W h).antisymm (aux W Z h.symm)

local instance : Semigroup (NESet S) where
  mul := nmul
  mul_assoc A B C := Subtype.ext (mul_assoc A.1 B.1 C.1)

omit [IsCancelMul S] in
lemma nmul_val (A B : NESet S) : (A * B).1 = A.1 * B.1 := rfl

def shift {T : Type} [Mul T] (a : T) (n : ℕ) (x : T) := ((a * ·)^[n]) x

@[simp] lemma shift_zero {T : Type} [Mul T] (a x : T) : shift a 0 x = x := rfl

lemma shift_succ {T : Type} [Mul T] (a x : T) (n : ℕ) :
    shift a (n + 1) x = a * shift a n x := Function.iterate_succ_apply' ..

lemma shift_add {T : Type} [Mul T] (a x : T) (m n : ℕ) :
    shift a (m + n) x = shift a m (shift a n x) := Function.iterate_add_apply ..

omit [IsCancelMul S] in
lemma shift_mul (a x y : S) (n : ℕ) : shift a n x * y = shift a n (x * y) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [shift_succ, mul_assoc, ih]

def pp {T : Type} [Mul T] (a : T) (n : ℕ) := shift a n a

@[simp] lemma pp_zero {T : Type} [Mul T] (a : T) : pp a 0 = a := rfl

lemma pp_succ {T : Type} [Mul T] (a : T) (n : ℕ) : pp a (n + 1) = a * pp a n :=
  shift_succ ..

omit [IsCancelMul S] in
lemma pp_act (a x : S) (n : ℕ) : pp a n * x = shift a (n+1) x := by
  rw [pp, shift_mul, shift_add]
  rfl

omit [IsCancelMul S] in
lemma pp_mul (a : S) (m n : ℕ) : pp a m * pp a n = pp a (m+n+1) := by
  rw [pp_act, pp, ← shift_add, pp]
  congr 1
  omega

lemma shift_injective (a : S) (n : ℕ) : Function.Injective (shift a n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun x y h => ih (mul_left_cancel (by simpa only [shift_succ] using h))

lemma identity_of_idempotent {a : S} (ha : a * a = a) (x : S) : a * x = x ∧ x * a = x := by
  constructor
  · apply mul_left_cancel (a := a)
    rw [← mul_assoc, ha]
  · exact mul_right_cancel (show (x*a)*a = x*a by rw [mul_assoc, ha])

lemma shift_ne_self {a : S} (ha : ¬ Function.Surjective (a * ·)) (x : S) {n : ℕ}
    (hn : n ≠ 0) : shift a n x ≠ x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  intro h
  rw [← pp_act] at h
  have hi : pp a n * pp a n = pp a n := by
    exact mul_right_cancel (show (pp a n * pp a n) * x = pp a n * x by rw [mul_assoc, h]; exact h)
  apply ha
  intro y
  exact ⟨shift a n y, (shift_succ a y n).symm.trans ((pp_act a y n).symm.trans
    (identity_of_idempotent hi y).1)⟩

lemma orbit_injective {a : S} (ha : ¬ Function.Surjective (a * ·)) (x : S) :
    Function.Injective (fun n => shift a n x) := by
  intro m n he
  rcases lt_trichotomy m n with h | h | h
  · exfalso
    have hmn : n = m + (n-m) := by omega
    apply shift_ne_self ha x (show n-m ≠ 0 by omega)
    apply shift_injective a m
    simpa only [← shift_add, ← hmn] using he.symm
  · exact h
  · exfalso
    have hmn : m = n + (m-n) := by omega
    apply shift_ne_self ha x (show m-n ≠ 0 by omega)
    apply shift_injective a n
    simpa only [← shift_add, ← hmn] using he

def pair (u v : S) : NESet S := ⟨{u, v}, ⟨u, Set.mem_insert _ _⟩⟩

def sing (u : S) : NESet S := ⟨{u}, Set.singleton_nonempty _⟩

def probe (a : S) : NESet S := pair a (a * a)

omit [IsCancelMul S] in
lemma f_pp (f : NESet S ≃ NESet S)
    (hf : ∀ X Y : NESet S, f (X * Y) = f X * f Y) (A : NESet S) (n : ℕ) :
    f (pp A n) = pp (f A) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pp_succ, hf, ih, pp_succ]

omit [IsCancelMul S] in
lemma mem_pp_probe (a : S) (n : ℕ) (z : S) :
    z ∈ (pp (probe a) n).1 ↔ ∃ i, n ≤ i ∧ i ≤ 2*n+1 ∧ pp a i = z := by
  induction n generalizing z with
  | zero =>
    simp only [pp_zero, probe, pair, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, by omega, rfl⟩
      · exact ⟨1, by omega, by omega, rfl⟩
    · rintro ⟨i, _, hi, rfl⟩
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl <;> simp [pp_succ]
  | succ n ih =>
    rw [pp_succ, nmul_val]
    constructor
    · intro h
      obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp h
      obtain ⟨i, hlo, hhi, rfl⟩ := (ih v).mp hv
      change u = a ∨ u = a*a at hu
      rcases hu with rfl | rfl
      · exact ⟨i+1, by omega, by omega, pp_succ ..⟩
      · exact ⟨i+2, by omega, by omega, by simp only [pp_succ, mul_assoc]⟩
    · rintro ⟨i, hlo, hhi, rfl⟩
      by_cases hh : i ≤ 2*n+2
      · have hi : i = (i-1)+1 := by omega
        exact Set.mem_mul.mpr ⟨a, Or.inl rfl, pp a (i-1),
          (ih _).mpr ⟨_, by omega, by omega, rfl⟩, (pp_succ a _).symm.trans (congrArg (pp a) hi.symm)⟩
      · have hi : i = (i-2)+2 := by omega
        exact Set.mem_mul.mpr ⟨a*a, Or.inr rfl, pp a (i-2),
          (ih _).mpr ⟨_, by omega, by omega, rfl⟩, by
            calc
              a * a * pp a (i-2) = pp a ((i-2)+2) := by simp only [pp_succ, mul_assoc]
              _ = pp a i := congrArg (pp a) hi.symm⟩

lemma mem_probe_mul (a : S) (Z : Set S) (z : S) :
    z ∈ (probe a).1 * Z ↔ ∃ w ∈ Z, a*w=z ∨ (a*a)*w=z := by
  simp only [Set.mem_mul, probe, pair, Set.mem_insert_iff, Set.mem_singleton_iff]
  aesop

/-- A length-k interval of input positions covers k+2 adjacent output positions. -/
def Coords (k : ℕ) := {c : Fin (k+1) → Bool // ∀ j : Fin (k+2),
  ∃ i : Fin (k+1), c i = true ∧ (j.val = i.val ∨ j.val = i.val+1)}

instance (k : ℕ) : Fintype (Coords k) := inferInstanceAs (Fintype {c : Fin (k+1) → Bool //
  ∀ j : Fin (k+2), ∃ i : Fin (k+1), c i = true ∧ (j.val = i.val ∨ j.val = i.val+1)})

lemma card_coords₂ : Fintype.card (Coords 2) = 2 := by decide

lemma card_coords₃ : Fintype.card (Coords 3) = 3 := by decide

def window (a x : S) (t k : ℕ) : NESet S :=
  ⟨{z | ∃ i, t ≤ i ∧ i ≤ t+k+1 ∧ shift a i x = z}, ⟨shift a t x, t, le_rfl, by omega, rfl⟩⟩

omit [IsCancelMul S] in
lemma window_pp (a : S) (k : ℕ) : window a a k k = pp (probe a) k := by
  apply Subtype.ext
  ext z
  rw [mem_pp_probe]
  change (∃ i, k ≤ i ∧ i ≤ k+k+1 ∧ pp a i = z) ↔ _
  simp only [two_mul]

omit [IsCancelMul S] in
lemma window_translated (a x : S) (k : ℕ) :
    window a x (k+1) k = pp (probe a) k * sing x := by
  apply Subtype.ext
  ext z
  rw [nmul_val, Set.mem_mul]
  constructor
  · rintro ⟨i, hli, hii, rfl⟩
    have hi : i-1+1=i := by omega
    exact ⟨pp a (i-1), (mem_pp_probe a k _).mpr ⟨_, by omega, by omega, rfl⟩,
      x, rfl, (pp_act a x _).trans (congrArg (fun i => shift a i x) hi)⟩
  · rintro ⟨w, hw, y, hy, rfl⟩
    have he : y = x := hy
    subst y
    obtain ⟨i, hli, hii, rfl⟩ := (mem_pp_probe a k _).mp hw
    exact ⟨i+1, by omega, by omega, (pp_act a x i).symm⟩

noncomputable def probeFiberEquiv (a x : S) (ha : ¬ Function.Surjective (a * ·)) (t₀ k : ℕ)
    (ht₀ : 0 < t₀) : Fiber (probe a) (window a x t₀ k) ≃ Coords k := by
  classical
  let u (i : Fin (k+1)) := shift a (t₀-1+i.val) x
  let v (j : Fin (k+2)) := shift a (t₀+j.val) x
  have hpow : Function.Injective (fun i => shift a i x) := orbit_injective ha x
  have hu : Function.Injective u := by
    intro i j he
    apply Fin.ext
    have := hpow he
    omega
  have hfirst (i : Fin (k+1)) : a * u i = shift a (t₀+i.val) x := by
    change a * shift a (t₀-1+i.val) x = _
    rw [← shift_succ]
    congr 1
    omega
  have hsecond (i : Fin (k+1)) : (a*a) * u i = shift a (t₀+i.val+1) x := by
    change (a*a) * shift a (t₀-1+i.val) x = _
    rw [mul_assoc, ← shift_succ, ← shift_succ]
    congr 1
    omega
  have hv (j : Fin (k+2)) : v j ∈ (window a x t₀ k).1 :=
    ⟨_, by omega, by have := j.isLt; omega, rfl⟩
  have hinput (Z : Fiber (probe a) (window a x t₀ k)) {z : S} (hz : z ∈ Z.1.1) :
      ∃ i : Fin (k+1), u i = z := by
    have h1 : a*z ∈ (window a x t₀ k).1 := by
      rw [← fiber_val Z]
      exact (mem_probe_mul a _ _).mpr ⟨z, hz, Or.inl rfl⟩
    have h2 : (a*a)*z ∈ (window a x t₀ k).1 := by
      rw [← fiber_val Z]
      exact (mem_probe_mul a _ _).mpr ⟨z, hz, Or.inr rfl⟩
    obtain ⟨t, ht, hthi, he⟩ := h1
    obtain ⟨s, _, hshi, hes⟩ := h2
    have hts : s = t+1 := hpow (hes.trans (by
      change a*a*z = shift a (t+1) x
      rw [mul_assoc, ← he, shift_succ]))
    refine ⟨⟨t-t₀, by omega⟩, mul_left_cancel (a := a) ?_⟩
    rw [hfirst, ← he]
    congr 1
    change t₀+(t-t₀)=t
    omega
  let enc (Z : Fiber (probe a) (window a x t₀ k)) : Coords k :=
    ⟨fun i => decide (u i ∈ Z.1.1), by
      intro j
      have hj := hv j
      rw [← fiber_val Z] at hj
      obtain ⟨z, hz, he⟩ := (mem_probe_mul a _ _).mp hj
      obtain ⟨i, rfl⟩ := hinput Z hz
      refine ⟨i, decide_eq_true hz, ?_⟩
      rcases he with he | he
      · rw [hfirst] at he
        left
        have hh : t₀+i.val = t₀+j.val := hpow he
        omega
      · rw [hsecond] at he
        right
        have hh : t₀+i.val+1 = t₀+j.val := hpow he
        omega⟩
  let supp (c : Coords k) : Set S := {z | ∃ i : Fin (k+1), c.1 i = true ∧ u i = z}
  let dec (c : Coords k) : Fiber (probe a) (window a x t₀ k) :=
    ⟨⟨supp c, by obtain ⟨i, hi, _⟩ := c.2 0; exact ⟨u i, i, hi, rfl⟩⟩,
      Subtype.ext (by
        change (probe a).1 * supp c = (window a x t₀ k).1
        ext z
        rw [mem_probe_mul]
        change (∃ w ∈ supp c, a*w=z ∨ (a*a)*w=z) ↔
          ∃ i, t₀ ≤ i ∧ i ≤ t₀+k+1 ∧ shift a i x = z
        constructor
        · rintro ⟨w, ⟨i, hi, rfl⟩, he | he⟩
          · exact ⟨t₀+i.val, by omega, by have := i.isLt; omega, (hfirst i).symm.trans he⟩
          · exact ⟨t₀+i.val+1, by omega, by have := i.isLt; omega, (hsecond i).symm.trans he⟩
        · rintro ⟨t, hlo, hhi, rfl⟩
          obtain ⟨i, hi, he⟩ := c.2 ⟨t-t₀, by omega⟩
          change t-t₀ = i.val ∨ t-t₀ = i.val+1 at he
          refine ⟨u i, ⟨i, hi, rfl⟩, ?_⟩
          rcases he with he | he
          · left
            rw [hfirst]
            congr 1
            omega
          · right
            rw [hsecond]
            congr 1
            omega)⟩
  refine ⟨enc, dec, ?_, ?_⟩
  · intro Z
    apply Subtype.ext
    apply Subtype.ext
    ext z
    change (∃ i : Fin (k+1), decide (u i ∈ Z.1.1) = true ∧ u i = z) ↔ z ∈ Z.1.1
    simp only [decide_eq_true_eq]
    exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hz => by
      obtain ⟨i, rfl⟩ := hinput Z hz
      exact ⟨i, hz, rfl⟩⟩
  · intro c
    apply Subtype.ext
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [enc, decide_eq_true_eq]
    change u i ∈ supp c ↔ c.1 i = true
    exact ⟨by rintro ⟨j, hj, he⟩; exact hu he ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

lemma probe_fiber₂ (a : S) (ha : ¬ Function.Surjective (a * ·)) :
    Cardinal.mk (Fiber (probe a) (pp (probe a) 2)) = 2 := by
  rw [← window_pp, Cardinal.mk_congr (probeFiberEquiv a a ha 2 2 (by decide)), Cardinal.mk_fintype, card_coords₂]
  norm_num

lemma probe_fiber₃ (a : S) (ha : ¬ Function.Surjective (a * ·)) :
    Cardinal.mk (Fiber (probe a) (pp (probe a) 3)) = 3 := by
  rw [← window_pp, Cardinal.mk_congr (probeFiberEquiv a a ha 3 3 (by decide)), Cardinal.mk_fintype, card_coords₃]
  norm_num

lemma probe_fiber₂_translate (a x : S) (ha : ¬ Function.Surjective (a * ·)) :
    Cardinal.mk (Fiber (probe a) (pp (probe a) 2 * sing x)) = 2 := by
  rw [← window_translated, Cardinal.mk_congr (probeFiberEquiv a x ha 3 2 (by decide)),
    Cardinal.mk_fintype, card_coords₂]
  norm_num

lemma nontrivial_of_mk_two {T : Type} (h : Cardinal.mk T = 2) : Nontrivial T := by
  obtain ⟨x, y, hxy, _⟩ := Cardinal.mk_eq_two_iff.mp h
  exact ⟨⟨x, y, hxy⟩⟩

lemma mk_le_of_option_le {T : Type} (n : ℕ)
    (h : Cardinal.mk (Option T) ≤ (n : Cardinal)+1) : Cardinal.mk T ≤ n := by
  rw [Cardinal.mk_option] at h
  by_contra hn
  have h1 : (n : Cardinal)+1 ≤ Cardinal.mk T := Cardinal.natCast_add_one_le_iff.mpr (lt_of_not_ge hn)
  have h2 : (n : Cardinal)+1+1 ≤ (n : Cardinal)+1 := (show _ ≤ _ by gcongr).trans h
  rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add] at h2
  exact (Nat.not_succ_le_self (n+1)) (by exact_mod_cast h2)

omit [Semigroup S] [IsCancelMul S] in
lemma mk_eq_ncard {s : Set S} (hs : s.Finite) : Cardinal.mk ↥s = (s.ncard : Cardinal) := by
  let := hs.fintype
  change Cardinal.mk ↥s = (Nat.card ↥s : Cardinal)
  rw [Nat.card_eq_fintype_card, Cardinal.mk_fintype]

lemma f_singletons (f : NESet S ≃ NESet S)
    (hf : ∀ X Y : NESet S, f (X*Y) = f X * f Y)
    {a : S} (ha : ¬ Function.Surjective (a * ·)) (x : S) :
    ∃ y, f (sing x) = sing y := by
  let A := probe a
  let B := pp A 2
  have h₂ : Cardinal.mk (Fiber (f A) (f B)) = 2 :=
    (Cardinal.mk_congr (fiberEquiv f hf A B)).symm.trans (probe_fiber₂ a ha)
  have h₂' : Cardinal.mk (Fiber (f A) (f B * f (sing x))) = 2 := by
    rw [← hf, ← Cardinal.mk_congr (fiberEquiv f hf A (B * sing x))]
    exact probe_fiber₂_translate a x ha
  have hbound := mk_option_le_fiber_of_two (f A) (f B) (f (sing x)) (nontrivial_of_mk_two h₂)
  change _ ≤ Cardinal.mk (Fiber (f A) (f B * f (sing x))) at hbound
  rw [h₂'] at hbound
  have hc : Cardinal.mk ↥(f (sing x)).1 ≤ 1 :=
    mk_le_of_option_le (T := ↥(f (sing x)).1) 1 (by convert hbound using 1; norm_num)
  have hpos : 1 ≤ Cardinal.mk ↥(f (sing x)).1 :=
    Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_set_ne_zero_iff.mpr (f (sing x)).2)
  obtain ⟨y, hy⟩ := Cardinal.mk_set_eq_one_iff.mp (hc.antisymm hpos)
  exact ⟨y, Subtype.ext hy⟩

lemma f_probe_mk (f : NESet S ≃ NESet S)
    (hf : ∀ X Y : NESet S, f (X*Y) = f X * f Y)
    (a : S) (ha : ¬ Function.Surjective (a * ·)) :
    Cardinal.mk ↥(f (probe a)).1 = 2 := by
  let A := probe a
  let B := pp A 2
  have h₂ : Cardinal.mk (Fiber (f A) (f B)) = 2 :=
    (Cardinal.mk_congr (fiberEquiv f hf A B)).symm.trans (probe_fiber₂ a ha)
  have h₃ : Cardinal.mk (Fiber (f A) (f B * f A)) = 3 := by
    rw [← hf, ← Cardinal.mk_congr (fiberEquiv f hf A (B * A))]
    change Cardinal.mk (Fiber A (pp A 2 * pp A 0)) = 3
    rw [pp_mul]
    exact probe_fiber₃ a ha
  have hbound := mk_option_le_fiber_of_two (f A) (f B) (f A) (nontrivial_of_mk_two h₂)
  change _ ≤ Cardinal.mk (Fiber (f A) (f B * f A)) at hbound
  rw [h₃] at hbound
  have hc : Cardinal.mk ↥(f A).1 ≤ 2 :=
    mk_le_of_option_le (T := ↥(f A).1) 2 (by convert hbound using 1; norm_num)
  have hne : Cardinal.mk ↥(f A).1 ≠ 1 := by
    intro h
    obtain ⟨y, hy⟩ := Cardinal.mk_set_eq_one_iff.mp h
    have he : f A = sing y := Subtype.ext hy
    obtain ⟨z, hz⟩ := f_singletons f.symm (symm_nmul f hf) ha y
    have hf' : A = f.symm (sing y) := by simpa using congrArg f.symm he
    have hA : A = sing z := hf'.trans hz
    have hz₁ : a = z := Set.mem_singleton_iff.mp (show a ∈ (sing z).1 from hA ▸ (Or.inl rfl : a ∈ A.1))
    have hz₂ : a*a = z := Set.mem_singleton_iff.mp (show a*a ∈ (sing z).1 from hA ▸ (Or.inr rfl : a*a ∈ A.1))
    exact shift_ne_self ha a (n := 1) (by decide) (by simpa [shift_succ] using hz₂.trans hz₁.symm)
  have hgt : (1 : Cardinal) < Cardinal.mk ↥(f A).1 := by
    refine lt_of_le_of_ne ?_ hne.symm
    have hp := Cardinal.mk_set_ne_zero_iff.mpr (f A).2
    exact Cardinal.one_le_iff_ne_zero.mpr hp
  have hgt' : ((1 : ℕ) : Cardinal) < Cardinal.mk ↥(f A).1 := by norm_cast
  exact hc.antisymm (by simpa only [Nat.cast_one, one_add_one_eq_two] using
    Cardinal.natCast_add_one_le_iff.mpr hgt')

lemma f_probe_ncard (f : NESet S ≃ NESet S)
    (hf : ∀ X Y : NESet S, f (X*Y) = f X * f Y)
    (a : S) (ha : ¬ Function.Surjective (a * ·)) : (f (probe a)).1.ncard = 2 := by
  have hm := f_probe_mk f hf a ha
  have hfin := Cardinal.lt_aleph0_iff_set_finite.mp (hm.trans_lt (by simp))
  rw [mk_eq_ncard hfin] at hm
  exact_mod_cast hm

lemma finiteness_forward (f : NESet S ≃ NESet S)
    (hf : ∀ X Y : NESet S, f (X*Y) = f X * f Y)
    {a : S} (ha : ¬ Function.Surjective (a * ·)) (X : NESet S) (hX : X.1.Finite) :
    (f X).1.Finite := by
  let A := probe a
  let B := pp A 2
  have hA : A.1.Finite := (Set.finite_singleton _).insert _
  have hB : B.1.Finite := hA.mul (hA.mul hA)
  have h₂ : Cardinal.mk (Fiber (f A) (f B)) = 2 :=
    (Cardinal.mk_congr (fiberEquiv f hf A B)).symm.trans (probe_fiber₂ a ha)
  have hfin := finite_fiber_of_finite_output A (B*X) (hB.mul hX)
  have hlt : Cardinal.mk (Fiber (f A) (f B * f X)) < Cardinal.aleph0 := by
    rw [← hf, ← Cardinal.mk_congr (fiberEquiv f hf A (B*X))]
    exact Cardinal.lt_aleph0_iff_finite.mpr hfin
  apply Cardinal.lt_aleph0_iff_set_finite.mp
  exact (Cardinal.mk_le_of_injective (Option.some_injective _)).trans_lt
    ((mk_option_le_fiber_of_two (f A) (f B) (f X) (nontrivial_of_mk_two h₂)).trans_lt hlt)

omit [IsCancelMul S] in
lemma fiber_two_insert {A B : NESet S} (hcard : Cardinal.mk (Fiber A B) = 2)
    (U V : Fiber A B) (hUV : U ≠ V) :
    ∃ x, U.1.1 = insert x V.1.1 ∨ V.1.1 = insert x U.1.1 := by
  have all : ∀ W : Fiber A B, W = U ∨ W = V := by
    obtain ⟨W, _, hW⟩ := (Cardinal.mk_eq_two_iff' U).mp hcard
    intro Z
    by_cases hZ : Z = U
    · exact Or.inl hZ
    · exact Or.inr ((hW Z hZ).trans (hW V hUV.symm).symm)
  let W : Fiber A B := ⟨⟨U.1.1 ∪ V.1.1, U.1.2.inl⟩, Subtype.ext (by
    change A.1 * (U.1.1 ∪ V.1.1) = B.1
    rw [Set.mul_union, fiber_val U, fiber_val V, Set.union_self])⟩
  have aux (L H : Fiber A B) (hh : L ≠ H) (hsub : L.1.1 ⊆ H.1.1)
      (hall : ∀ Z : Fiber A B, Z = L ∨ Z = H) : ∃ x, H.1.1 = insert x L.1.1 := by
    have hn : ¬ H.1.1 ⊆ L.1.1 := fun he => hh (Subtype.ext (Subtype.ext (hsub.antisymm he)))
    obtain ⟨x, hx, hn⟩ := Set.not_subset.mp hn
    let Z : Fiber A B := ⟨⟨insert x L.1.1, ⟨x, Set.mem_insert _ _⟩⟩, Subtype.ext (by
      apply Set.Subset.antisymm
      · rw [← fiber_val H]
        exact Set.mul_subset_mul_left (Set.insert_subset hx hsub)
      · rw [← fiber_val L]
        exact Set.mul_subset_mul_left (Set.subset_insert _ _))⟩
    have hZ : Z ≠ L := by
      intro he
      exact hn (show x ∈ L.1.1 from he ▸ (Set.mem_insert _ _ : x ∈ Z.1.1))
    exact ⟨x, congrArg (fun t : Fiber A B => t.1.1) ((hall Z).resolve_left hZ).symm⟩
  rcases all W with h | h
  · obtain ⟨x, hx⟩ := aux V U hUV.symm (h ▸ (Set.subset_union_right : V.1.1 ⊆ W.1.1))
      (fun Z => (all Z).symm)
    exact ⟨x, Or.inl hx⟩
  · obtain ⟨x, hx⟩ := aux U V hUV (h ▸ (Set.subset_union_left : U.1.1 ⊆ W.1.1)) all
    exact ⟨x, Or.inr hx⟩

omit [IsCancelMul S] in
lemma probe_even_val (a : S) : (probe (a*a)).1 = {pp a 1, pp a 3} := by
  change {a*a, (a*a)*(a*a)} = _
  change {pp a 1, pp a 1 * pp a 1} = _
  rw [pp_mul]

lemma probe_even_solution (a : S) : probe a * probe (a*a) = pp (probe a) 2 := by
  apply Subtype.ext
  ext z
  rw [nmul_val, mem_probe_mul, mem_pp_probe, probe_even_val]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  change (pp a 0 * pp a 1 = z ∨ pp a 1 * pp a 1 = z) ∨
    (pp a 0 * pp a 3 = z ∨ pp a 1 * pp a 3 = z) ↔ _
  simp only [pp_mul]
  constructor
  · rintro ((h | h) | (h | h))
    · exact ⟨2, by omega, by omega, h⟩
    · exact ⟨3, by omega, by omega, h⟩
    · exact ⟨4, by omega, by omega, h⟩
    · exact ⟨5, by omega, by omega, h⟩
  · rintro ⟨i, hi, hi', he⟩
    interval_cases i <;> aesop

lemma probe_even_ne (a : S) (ha : ¬ Function.Surjective (a * ·)) :
    probe (a*a) ≠ pp (probe a) 1 := by
  intro h
  have hm : pp a 2 ∈ (pp (probe a) 1).1 := (mem_pp_probe a 1 _).mpr ⟨2, by omega, by omega, rfl⟩
  rw [← h, probe_even_val, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  exact hm.elim (fun he => by have := orbit_injective ha a he; omega)
    (fun he => by have := orbit_injective ha a he; omega)

lemma f_probe_square_ncard_le (f : NESet S ≃ NESet S)
    (hf : ∀ X Y : NESet S, f (X*Y) = f X * f Y)
    (a : S) (ha : ¬ Function.Surjective (a * ·)) : (pp (f (probe a)) 1).1.ncard ≤ 3 := by
  let A := probe a
  let B := pp A 2
  have h₂ : Cardinal.mk (Fiber (f A) (f B)) = 2 :=
    (Cardinal.mk_congr (fiberEquiv f hf A B)).symm.trans (probe_fiber₂ a ha)
  let U : Fiber A B := ⟨probe (a*a), probe_even_solution a⟩
  let V : Fiber A B := ⟨pp A 1, (pp_succ A 1).symm⟩
  let e := fiberEquiv f hf A B
  have huv : e U ≠ e V := fun h => probe_even_ne a ha (congrArg Subtype.val (e.injective h))
  have ha2 : ¬ Function.Surjective ((a*a) * ·) := by
    intro hs
    exact ha (fun x => let ⟨y, hy⟩ := hs x; ⟨a*y, by change a*(a*y) = x; rwa [← mul_assoc]⟩)
  have hu : (f (probe (a*a))).1.ncard = 2 := f_probe_ncard f hf _ ha2
  have hfin : (f (probe (a*a))).1.Finite := Set.finite_of_ncard_ne_zero (by omega)
  obtain ⟨x, h | h⟩ := fiber_two_insert h₂ (e U) (e V) huv
  · have hsub : (f (pp A 1)).1 ⊆ (f (probe (a*a))).1 := h.symm ▸ Set.subset_insert _ _
    rw [← f_pp f hf]
    exact (Set.ncard_le_ncard hsub hfin).trans (by omega)
  · change (f (pp A 1)).1 = insert x (f (probe (a*a))).1 at h
    rw [← f_pp f hf, h]
    exact (Set.ncard_insert_le x _).trans (by omega)

omit [IsCancelMul S] in
lemma pp_finite (A : NESet S) (hA : A.1.Finite) (n : ℕ) : (pp A n).1.Finite := by
  induction n with
  | zero => exact hA
  | succ n ih => rw [pp_succ, nmul_val]; exact hA.mul ih

omit [IsCancelMul S] in
lemma pair_mul_val (u v : S) (A : NESet S) : (pair u v * A).1 = (u*·) '' A.1 ∪ (v*·) '' A.1 := by
  rw [nmul_val]
  change ({u} ∪ {v}) * A.1 = _
  rw [Set.union_mul, Set.singleton_mul, Set.singleton_mul]

lemma small_square_rel (u v : S) (huv : u ≠ v) (h : (pp (pair u v) 1).1.ncard ≤ 3) :
    u*v = v*u ∨ u*u = v*v := by
  by_contra! hne
  have he : (pp (pair u v) 1).1 = {u*u, u*v, v*u, v*v} := by
    rw [pp_succ, pp_zero, pair_mul_val]
    change (u * ·) '' ({u, v} : Set S) ∪ (v * ·) '' ({u, v} : Set S) = _
    ext z
    simp only [Set.image_insert_eq, Set.image_singleton, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  have h₁ : u*u ≠ u*v := fun hh => huv (mul_left_cancel hh)
  have h₂ : u*u ≠ v*u := fun hh => huv (mul_right_cancel hh)
  have h₃ : u*v ≠ v*v := fun hh => huv (mul_right_cancel hh)
  have h₄ : v*u ≠ v*v := fun hh => huv (mul_left_cancel hh)
  have hfour : (pp (pair u v) 1).1.ncard = 4 := Set.ncard_eq_four.mpr
    ⟨_,_,_,_,h₁,h₂,hne.2,hne.1,h₃,h₄,he⟩
  omega

lemma pp_ncard_bound (A : NESet S) (hA : A.1.ncard = 2) (hA2 : (pp A 1).1.ncard ≤ 3)
    (n : ℕ) : (pp A n).1.ncard ≤ n+2 := by
  obtain ⟨u, v, huv, he⟩ := Set.ncard_eq_two.mp hA
  have hAc : A = pair u v := Subtype.ext he
  have hrel := small_square_rel u v huv (hAc ▸ hA2)
  have hfin : ∀ n, (pp A n).1.Finite := pp_finite A (Set.finite_of_ncard_ne_zero (by omega))
  let c (n : ℕ) := (pp A n).1.ncard
  have hrec (n : ℕ) : c (n+2) + c n ≤ 2 * c (n+1) := by
    let T := (pp A (n+1)).1
    let L := (u*·) '' T
    let R := (v*·) '' T
    have hL : L.Finite := (hfin _).image _
    have hR : R.Finite := (hfin _).image _
    have hL' : L.ncard = c (n+1) := Set.ncard_image_of_injective _ (mul_right_injective u)
    have hR' : R.ncard = c (n+1) := Set.ncard_image_of_injective _ (mul_right_injective v)
    have hU : (pp A (n+2)).1 = L ∪ R := by
      rw [pp_succ]
      conv_lhs => rw [show A * pp A (n+1) = pair u v * pp A (n+1) from congrArg (· * pp A (n+1)) hAc]
      exact pair_mul_val u v (pp A (n+1))
    have hT : T = (u*·) '' (pp A n).1 ∪ (v*·) '' (pp A n).1 := by
      change (pp A (n+1)).1 = _
      rw [pp_succ]
      conv_lhs => rw [show A * pp A n = pair u v * pp A n from congrArg (· * pp A n) hAc]
      exact pair_mul_val u v (pp A n)
    have hI : c n ≤ (L ∩ R).ncard := by
      rcases hrel with hc | hc
      · have hsub : ((u*v)*·) '' (pp A n).1 ⊆ L ∩ R := by
          rintro _ ⟨x, hx, rfl⟩
          constructor
          · exact ⟨v*x, hT.symm ▸ Or.inr ⟨x, hx, rfl⟩, (mul_assoc ..).symm⟩
          · exact ⟨u*x, hT.symm ▸ Or.inl ⟨x, hx, rfl⟩, by change v*(u*x) = (u*v)*x; rw [hc, mul_assoc]⟩
        have hle := Set.ncard_le_ncard hsub (hL.inter_of_left R)
        rwa [Set.ncard_image_of_injective _ (mul_right_injective (u*v))] at hle
      · have hsub : ((u*u)*·) '' (pp A n).1 ⊆ L ∩ R := by
          rintro _ ⟨x, hx, rfl⟩
          constructor
          · exact ⟨u*x, hT.symm ▸ Or.inl ⟨x, hx, rfl⟩, (mul_assoc ..).symm⟩
          · exact ⟨v*x, hT.symm ▸ Or.inr ⟨x, hx, rfl⟩, by change v*(v*x) = (u*u)*x; rw [hc, mul_assoc]⟩
        have hle := Set.ncard_le_ncard hsub (hL.inter_of_left R)
        rwa [Set.ncard_image_of_injective _ (mul_right_injective (u*u))] at hle
    have heq := Set.ncard_union_add_ncard_inter L R hL hR
    rw [← hU, hL', hR'] at heq
    change c (n+2) + (L∩R).ncard = _ at heq
    omega
  have hstep (n : ℕ) : c (n+1) ≤ c n + 1 := by
    induction n with
    | zero => unfold c; rw [pp_zero, hA]; exact hA2
    | succ n ih =>
      change c (n+2) ≤ c (n+1)+1
      have := hrec n
      omega
  change c n ≤ n+2
  induction n with
  | zero => exact hA.le
  | succ n ih => have := hstep n; omega

omit [IsCancelMul S] in
lemma non_surj_pp {a : S} (ha : ¬ Function.Surjective (a * ·)) (n : ℕ) :
    ¬ Function.Surjective (pp a n * ·) := by
  intro h
  apply ha
  intro x
  obtain ⟨y, hy⟩ := h x
  exact ⟨shift a n y, by change a * shift a n y = x; rwa [← shift_succ, ← pp_act]⟩

omit [IsCancelMul S] in
lemma shift_pp (a x : S) (m n : ℕ) : shift (pp a m) n x = shift a (n*(m+1)) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [shift_succ, pp_act, ih, ← shift_add, Nat.succ_mul, Nat.add_comm (m+1)]

lemma exists_separated (a : S) (ha : ¬ Function.Surjective (a * ·)) (C : NESet S)
    (hC : C.1.Finite) : ∃ b : S, ¬ Function.Surjective (b * ·) ∧
      Function.Injective (fun p : ℕ × C.1 => shift b p.1 p.2.1) := by
  have : Finite C.1 := hC
  let bad := ⋃ p : C.1 × C.1, {n | shift a n p.1.1 = p.2.1}
  have hf : bad.Finite := Set.finite_iUnion (fun p => Set.Subsingleton.finite (by
    intro n hn m hm
    exact orbit_injective ha p.1.1 (hn.trans hm.symm)))
  obtain ⟨N, hN⟩ := hf.bddAbove
  refine ⟨pp a N, non_surj_pp ha N, ?_⟩
  have aux (i j : ℕ) (x y : C.1) (hij : i<j)
      (he : shift a (i*(N+1)) x.1 = shift a (j*(N+1)) y.1) : False := by
    have hji : i+(j-i)=j := by omega
    have ht : shift a ((j-i)*(N+1)) y.1 = x.1 :=
      shift_injective a (i*(N+1)) (by rw [← shift_add, ← Nat.add_mul, hji]; exact he.symm)
    have hb : (j-i)*(N+1) ∈ bad := Set.mem_iUnion.mpr ⟨(y,x), ht⟩
    have hle := hN hb
    have hl := Nat.mul_le_mul_right (N+1) (show 1 ≤ j-i by omega)
    simp only [one_mul] at hl
    omega
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change shift (pp a N) i x.1 = shift (pp a N) j y.1 at h
  rw [shift_pp, shift_pp] at h
  rcases lt_trichotomy i j with hl | rfl | hg
  · exact (aux i j x y hl h).elim
  · exact congrArg (Prod.mk i) (Subtype.ext (shift_injective a _ h))
  · exact (aux j i y x hg h.symm).elim

omit [IsCancelMul S] in
lemma mem_pp_probe_mul (a : S) (n : ℕ) (X : NESet S) (z : S) :
    z ∈ (pp (probe a) n * X).1 ↔
      ∃ i, n+1 ≤ i ∧ i ≤ 2*(n+1) ∧ ∃ x ∈ X.1, shift a i x = z := by
  rw [nmul_val, Set.mem_mul]
  constructor
  · rintro ⟨w, hw, x, hx, rfl⟩
    obtain ⟨i, hi, hj, rfl⟩ := (mem_pp_probe a n w).mp hw
    exact ⟨i+1, by omega, by omega, x, hx, (pp_act a x i).symm⟩
  · rintro ⟨i, hi, hj, x, hx, rfl⟩
    have he : i-1+1=i := by omega
    exact ⟨pp a (i-1), (mem_pp_probe a n _).mpr ⟨i-1, by omega, by omega, rfl⟩,
      x, hx, (pp_act a x _).trans (congrArg (fun k => shift a k x) he)⟩

lemma blocks_cover (m d w : ℕ) (hw : w ≤ (m+1)*d) :
    ∃ j ≤ m, ∃ r ≤ d, w = j*d+r := by
  induction m generalizing w with
  | zero => exact ⟨0, le_rfl, w, by simpa using hw, by simp⟩
  | succ m ih =>
    by_cases h : w ≤ d
    · exact ⟨0, Nat.zero_le _, w, h, by simp⟩
    · have hw' : w-d ≤ (m+1)*d := by rw [Nat.succ_mul] at hw; omega
      obtain ⟨j, hj, r, hr, he⟩ := ih (w-d) hw'
      exact ⟨j+1, by omega, r, hr, by rw [Nat.succ_mul]; omega⟩

lemma block_inj {d j j' r r' : ℕ} (hr : r<d) (hr' : r'<d)
    (he : j*d+r = j'*d+r') : j=j' ∧ r=r' := by
  rcases lt_trichotomy j j' with h | rfl | h
  · have hh := Nat.mul_le_mul_right d (show j+1 ≤ j' by omega)
    rw [Nat.succ_mul] at hh
    omega
  · exact ⟨rfl, by omega⟩
  · have hh := Nat.mul_le_mul_right d (show j'+1 ≤ j by omega)
    rw [Nat.succ_mul] at hh
    omega

omit [IsCancelMul S] in
/-- In disjoint shift strips, every non-mandatory input position is an independent choice. -/
lemma thick_fiber_lower (a : S) (X : NESet S) (m d : ℕ) (hd : 0<d)
    (hsep : Function.Injective (fun p : ℕ × X.1 => shift a p.1 p.2.1)) :
    2 ^ ((m : Cardinal) * (d-1 : ℕ) * Cardinal.mk ↥X.1) ≤
      Cardinal.mk (Fiber (pp (probe a) (d-1)) (pp (probe a) ((m+1)*d-1) * X)) := by
  let E := Fin m × Fin (d-1) × X.1
  let L := m*d
  let A := pp (probe a) (d-1)
  let B := pp (probe a) ((m+1)*d-1) * X
  have hAd : d-1+1=d := by omega
  have hBd : (m+1)*d-1+1=(m+1)*d := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos m) hd)
  have hL : (m+1)*d=L+d := Nat.succ_mul ..
  let base : Set (ℕ × X.1) := {p | ∃ j ≤ m, p.1 = L+j*d}
  let opt (e : E) : ℕ × X.1 := (L+(e.1.val*d+(e.2.1.val+1)), e.2.2)
  let car (p : ℕ × X.1) := shift a p.1 p.2.1
  have hopt : Function.Injective opt := by
    intro e f he
    have h1 : e.1.val*d+(e.2.1.val+1) = f.1.val*d+(f.2.1.val+1) :=
      Nat.add_left_cancel (congrArg Prod.fst he)
    have h2 := block_inj (show e.2.1.val+1<d by have := e.2.1.isLt; omega)
      (show f.2.1.val+1<d by have := f.2.1.isLt; omega) h1
    have he' : e.2.2 = f.2.2 := congrArg (fun p : ℕ × X.1 => p.2) he
    exact Prod.ext (Fin.ext h2.1) (Prod.ext (Fin.ext (by omega)) he')
  have hno (e : E) : opt e ∉ base := by
    rintro ⟨j, hj, he⟩
    change L+(e.1.val*d+(e.2.1.val+1)) = L+j*d at he
    have hx : e.1.val*d+(e.2.1.val+1) = j*d+0 := by omega
    have hh := block_inj (show e.2.1.val+1<d by have := e.2.1.isLt; omega) hd hx
    omega
  let supp (W : Set E) := car '' (base ∪ opt '' W)
  have hbounds (W : Set E) (p : ℕ × X.1) (hp : p ∈ base ∪ opt '' W) : L ≤ p.1 ∧ p.1 ≤ 2*L := by
    rcases hp with ⟨j, hj, he⟩ | ⟨e, _, rfl⟩
    · have hh : j*d ≤ L := Nat.mul_le_mul_right d hj
      omega
    · have hj := Nat.mul_le_mul_right d (Nat.succ_le_of_lt e.1.isLt)
      rw [Nat.succ_mul] at hj
      change e.1.val*d+d ≤ L at hj
      have hr := e.2.1.isLt
      change L ≤ L+(e.1.val*d+(e.2.1.val+1)) ∧ L+(e.1.val*d+(e.2.1.val+1)) ≤ 2*L
      omega
  let inp (W : Set E) : NESet S := ⟨supp W, by
    obtain ⟨x, hx⟩ := X.2
    exact ⟨car (L,⟨x,hx⟩), ⟨(L,⟨x,hx⟩), Or.inl ⟨0, Nat.zero_le _, by simp⟩, rfl⟩⟩⟩
  have hm (W : Set E) : A * inp W = B := by
    apply Subtype.ext
    ext z
    change z ∈ (pp (probe a) (d-1) * inp W).1 ↔ z ∈ (pp (probe a) ((m+1)*d-1) * X).1
    rw [mem_pp_probe_mul, mem_pp_probe_mul, hAd, hBd, hL]
    constructor
    · rintro ⟨i, hi, hi', _, ⟨p, hp, rfl⟩, rfl⟩
      have hh := hbounds W p hp
      exact ⟨i+p.1, by omega, by omega, p.2.1, p.2.2, shift_add ..⟩
    · rintro ⟨i, hi, hi', x, hx, rfl⟩
      obtain ⟨j, hj, r, hr, he⟩ := blocks_cover m d (i-(L+d)) (by rw [hL]; omega)
      have hsum : d+r+(L+j*d)=i := by omega
      refine ⟨d+r, by omega, by omega, car (L+j*d, ⟨x,hx⟩),
        ⟨_, Or.inl ⟨j, hj, rfl⟩, rfl⟩, ?_⟩
      change shift a (d+r) (shift a (L+j*d) x) = shift a i x
      rw [← shift_add, hsum]
  have hmk : Cardinal.mk (Set E) = 2 ^ ((m : Cardinal) * (d-1 : ℕ) * Cardinal.mk ↥X.1) := by
    rw [Cardinal.mk_set]
    congr 1
    change Cardinal.mk (Fin m × Fin (d-1) × ↥X.1) = _
    simp [Cardinal.mk_prod, mul_assoc]
  rw [← hmk]
  apply Cardinal.mk_le_of_injective (f := fun W : Set E => (⟨inp W, hm W⟩ : Fiber A B))
  intro W V h
  have he : supp W = supp V := congrArg (fun t : Fiber A B => t.1.1) h
  have aux (W V : Set E) (he : supp W = supp V) : W ⊆ V := by
    intro e heW
    have hh : car (opt e) ∈ supp W := ⟨opt e, Or.inr ⟨e, heW, rfl⟩, rfl⟩
    rw [he] at hh
    rcases hh with ⟨p, hp, hpeq⟩
    have hpeq' : p = opt e := hsep hpeq
    subst p
    rcases hp with hp | ⟨e', he', heq⟩
    · exact (hno e hp).elim
    · exact hopt heq ▸ he'
  exact (aux W V he).antisymm (aux V W he.symm)

lemma nat_pow_mono_exponent {p q : ℕ} (h : (2 : Cardinal) ^ (p : Cardinal) ≤ 2 ^ (q : Cardinal)) :
    p ≤ q := by
  -- Cardinal exponentiation here is by finite cardinals.
  rw [Cardinal.power_natCast, Cardinal.power_natCast] at h
  change (↑(2 : ℕ) : Cardinal) ^ p ≤ (↑(2 : ℕ) : Cardinal) ^ q at h
  rw [← Nat.cast_pow, ← Nat.cast_pow] at h
  apply Nat.le_of_not_gt
  intro hq
  have hn : (2 : ℕ)^q < 2^p := Nat.pow_lt_pow_right (by decide) hq
  exact hn.not_ge (by exact_mod_cast h)

lemma finite_size_le (f : NESet S ≃ NESet S)
    (hf : ∀ X Y : NESet S, f (X*Y) = f X * f Y)
    {a : S} (ha : ¬ Function.Surjective (a * ·)) (X : NESet S) (hX : X.1.Finite) :
    X.1.ncard ≤ (f X).1.ncard := by
  have hY := finiteness_forward f hf ha X hX
  obtain ⟨b, hb, hsep⟩ := exists_separated a ha X hX
  let A := probe b
  let Y := f X
  let k := Y.1.ncard
  let d := 2*k+3
  let t := (d+1)*d-1
  have hd : 0<d := by dsimp [d]; omega
  have htd : t+2=(d+1)*d+1 :=
    congrArg (·+1) (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos d) hd))
  have hlow := thick_fiber_lower b X d d hd hsep
  change _ ≤ Cardinal.mk (Fiber (pp A (d-1)) (pp A t * X)) at hlow
  have hhigh := mk_fiber_le_power (pp (f A) (d-1)) (pp (f A) t * Y)
  have he : Cardinal.mk (Fiber (pp A (d-1)) (pp A t * X)) =
      Cardinal.mk (Fiber (pp (f A) (d-1)) (pp (f A) t * Y)) := by
    rw [Cardinal.mk_congr (fiberEquiv f hf (pp A (d-1)) (pp A t * X)), hf, f_pp f hf, f_pp f hf]
  have hAn := f_probe_ncard f hf b hb
  have hAfin : (f A).1.Finite := Set.finite_of_ncard_ne_zero (by change (f (probe b)).1.ncard ≠ 0; omega)
  have hpf := pp_finite (f A) hAfin t
  have hpp : (pp (f A) t).1.ncard ≤ (d+1)*d+1 :=
    (pp_ncard_bound (f A) hAn (f_probe_square_ncard_le f hf b hb) t).trans_eq htd
  have hbounded : Cardinal.mk ↥(pp (f A) t * Y).1 ≤ (((d+1)*d+1)*k : ℕ) := by
    rw [nmul_val, Nat.cast_mul]
    refine Cardinal.mk_mul_le.trans (mul_le_mul' ?_ ?_)
    · rw [mk_eq_ncard hpf]
      exact_mod_cast hpp
    · exact le_of_eq (mk_eq_ncard hY)
  rw [he, mk_eq_ncard hX, ← Nat.cast_mul, ← Nat.cast_mul] at hlow
  have hfinal := nat_pow_mono_exponent (hlow.trans (hhigh.trans (Cardinal.power_le_power_left (by norm_num) hbounded)))
  by_contra! h
  change k<X.1.ncard at h
  have hmul := Nat.mul_le_mul_left (d*(d-1)) (show k+1 ≤ X.1.ncard by omega)
  have ht := hmul.trans hfinal
  have hd' : d-1=2*k+2 := rfl
  rw [hd'] at ht
  dsimp [d] at ht
  nlinarith

lemma finite_size_eq (f : NESet S ≃ NESet S)
    (hf : ∀ X Y : NESet S, f (X*Y) = f X * f Y)
    {a : S} (ha : ¬ Function.Surjective (a * ·)) (X : NESet S) (hX : X.1.Finite) :
    (f X).1.ncard = X.1.ncard := by
  apply le_antisymm
  · simpa using finite_size_le f.symm (symm_nmul f hf) ha (f X) (finiteness_forward f hf ha X hX)
  · exact finite_size_le f hf ha X hX

lemma left_surj_of_fixed (u x : S) (h : u*x=x) : Function.Surjective (u*·) := by
  have hu : u*u=u := mul_right_cancel (show (u*u)*x=u*x by rw [mul_assoc, h]; exact h)
  intro y
  exact ⟨y, (identity_of_idempotent hu y).1⟩

omit [IsCancelMul S] in
lemma mul_insert_of_covered (A U : Set S) (p : S)
    (h : ∀ a ∈ A, a*p ∈ A*U) : A * insert p U = A*U := by
  apply Set.Subset.antisymm _ (Set.mul_subset_mul_left (Set.subset_insert _ _))
  rintro z hz
  obtain ⟨a, ha, w, hw, rfl⟩ := Set.mem_mul.mp hz
  rcases (Set.mem_insert_iff.mp hw) with rfl | hw
  · exact h a ha
  · exact Set.mul_mem_mul ha hw

omit [IsCancelMul S] in
lemma erase_left_of_covered (A D : Set S) (p : S)
    (h : ∀ a ∈ A, a*p ∈ A*(D\{p})) : A*(D\{p}) = A*D := by
  apply Set.Subset.antisymm (Set.mul_subset_mul_left Set.sdiff_subset)
  rintro z hz
  obtain ⟨a, ha, w, hw, rfl⟩ := Set.mem_mul.mp hz
  by_cases he : w=p
  · exact he ▸ h a ha
  · exact Set.mul_mem_mul ha ⟨hw, he⟩

omit [IsCancelMul S] in
lemma erase_right_of_covered (D A : Set S) (p : S)
    (h : ∀ a ∈ A, p*a ∈ (D\{p})*A) : (D\{p})*A = D*A := by
  apply Set.Subset.antisymm (Set.mul_subset_mul_right Set.sdiff_subset)
  rintro z hz
  obtain ⟨w, hw, a, ha, rfl⟩ := Set.mem_mul.mp hz
  by_cases he : w=p
  · exact he ▸ h a ha
  · exact Set.mul_mem_mul ⟨hw, he⟩ ha

def trip (p q r : S) : NESet S := ⟨{p,q,r}, ⟨p, Set.mem_insert _ _⟩⟩

structure SmallCollision (A U V : NESet S) : Prop where
  finiteU : U.1.Finite
  finiteV : V.1.Finite
  small : U.1.ncard ≤ 2
  larger : U.1.ncard < V.1.ncard
  collide : A*U = A*V

omit [Semigroup S] [IsCancelMul S] in
lemma pair_ncard_le (q r : S) : (pair q r).1.ncard ≤ 2 :=
  (Set.ncard_insert_le q ({r} : Set S)).trans (by simp)

omit [IsCancelMul S] in
lemma small_of_neighbor (u v p q r : S) (hpq : p ≠ q) (hpr : p ≠ r)
    (hq : v*q=u*p) (hr : u*r=v*p) : SmallCollision (pair u v) (pair q r) (trip p q r) := by
  have hU : (pair q r).1.Finite := (Set.finite_singleton _).insert _
  refine ⟨hU, hU.insert _, pair_ncard_le _ _, ?_, Subtype.ext ?_⟩
  · change (pair q r).1.ncard < (insert p (pair q r).1).ncard
    have h : p ∉ (pair q r).1 := by intro h; exact h.elim hpq hpr
    rw [Set.ncard_insert_of_notMem h hU]
    omega
  · change (pair u v).1 * (pair q r).1 = (pair u v).1 * insert p (pair q r).1
    symm
    apply mul_insert_of_covered
    intro w hw
    change w=u ∨ w=v at hw
    rcases hw with rfl | rfl
    · exact Set.mem_mul.mpr ⟨v, Or.inr rfl, q, Or.inl rfl, hq⟩
    · exact Set.mem_mul.mpr ⟨u, Or.inl rfl, r, Or.inr rfl, hr⟩

lemma neighbor_of_probe_collapse {a p : S} {U V : NESet S} (hp : p ∈ V.1) (hn : p ∉ U.1)
    (h : probe a * U = probe a * V) : ∃ q ∈ U.1, ∃ r ∈ U.1, a*q=p ∧ a*p=r := by
  have hprod : (probe a).1 * U.1 = (probe a).1 * V.1 := congrArg Subtype.val h
  have h1 : a*p ∈ (probe a).1 * U.1 := by
    rw [hprod]; exact (mem_probe_mul a _ _).mpr ⟨p,hp,Or.inl rfl⟩
  have h2 : a*a*p ∈ (probe a).1 * U.1 := by
    rw [hprod]; exact (mem_probe_mul a _ _).mpr ⟨p,hp,Or.inr rfl⟩
  obtain ⟨q, hq, he | he⟩ := (mem_probe_mul a _ _).mp h1
  · exact (hn (mul_left_cancel he ▸ hq)).elim
  rw [mul_assoc] at he
  have hq' := mul_left_cancel he
  obtain ⟨r, hr, he' | he'⟩ := (mem_probe_mul a _ _).mp h2
  · rw [mul_assoc] at he'
    exact ⟨q,hq,r,hr,hq',(mul_left_cancel he').symm⟩
  · exact (hn (mul_left_cancel he' ▸ hr)).elim

lemma probes_no_common {a b : S} (ha : ¬ Function.Surjective (a*·))
    (hb : ¬ Function.Surjective (b*·)) (U V : NESet S)
    (h₁ : SmallCollision (probe a) U V) (h₂ : SmallCollision (probe b) U V) : a=b := by
  have hns : ¬ V.1 ⊆ U.1 := fun h => h₁.larger.not_ge (Set.ncard_le_ncard h h₁.finiteU)
  obtain ⟨p,hp,hn⟩ := Set.not_subset.mp hns
  obtain ⟨q,hq,r,hr,hqp,hpr⟩ := neighbor_of_probe_collapse hp hn h₁.collide
  obtain ⟨s,hs,t,ht,hsp,hpt⟩ := neighbor_of_probe_collapse hp hn h₂.collide
  have hqr : q ≠ r := by
    intro he
    apply shift_ne_self ha q (n := 2) (by decide)
    simpa only [shift_succ, shift_zero, hqp, hpr] using he.symm
  have hst : s ≠ t := by
    intro he
    apply shift_ne_self hb s (n := 2) (by decide)
    simpa only [shift_succ, shift_zero, hsp, hpt] using he.symm
  have hpair : U.1 = (pair q r).1 := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ h₁.finiteU
    · intro x hx
      change x=q ∨ x=r at hx
      rcases hx with rfl | rfl <;> assumption
    · change U.1.ncard ≤ ({q,r} : Set S).ncard
      rw [Set.ncard_pair hqr]
      exact h₁.small
  rw [hpair] at hs ht
  change s=q ∨ s=r at hs
  change t=q ∨ t=r at ht
  rcases hs with rfl | rfl
  · exact mul_right_cancel (hqp.trans hsp.symm)
  · rcases ht with rfl | rfl
    · have hab : (a*b)*p=p := by rw [mul_assoc, hpt, hqp]
      have hs := left_surj_of_fixed (a*b) p hab
      exact (ha (fun x => let ⟨y,hy⟩ := hs x; ⟨b*y, (mul_assoc a b y).symm.trans hy⟩)).elim
    · exact (hst rfl).elim

def Available (R B A : NESet S) : Prop :=
  ∃ U V : NESet S, U*R=B ∧ V*R=B ∧ U ≠ V ∧ A*U=A*V

lemma available_witness {R B A : NESet S} (hA : A.1.ncard=2) (h : Available R B A)
    (D : Set S) (hD : ∀ Z : NESet S, Z*R=B → Z.1 ⊆ D) :
    ∃ q r p : D, SmallCollision A (pair q.1 r.1) (trip p.1 q.1 r.1) := by
  obtain ⟨u,v,huv,he⟩ := Set.ncard_eq_two.mp hA
  have ha : A = pair u v := Subtype.ext he
  have aux (U V : NESet S) (hU : U*R=B) (hV : V*R=B) (hp : ¬ V.1 ⊆ U.1)
      (h : A*U=A*V) : ∃ q r p : D, SmallCollision A (pair q.1 r.1) (trip p.1 q.1 r.1) := by
    obtain ⟨p,hp,hn⟩ := Set.not_subset.mp hp
    have hpU : u*p ∈ A.1 * U.1 := by
      rw [show A.1*U.1=A.1*V.1 from congrArg Subtype.val h]
      exact Set.mul_mem_mul (he.symm ▸ Or.inl rfl) hp
    have hpV : v*p ∈ A.1 * U.1 := by
      rw [show A.1*U.1=A.1*V.1 from congrArg Subtype.val h]
      exact Set.mul_mem_mul (he.symm ▸ Or.inr rfl) hp
    obtain ⟨o, ho, q, hq, hqe⟩ := Set.mem_mul.mp hpU
    obtain ⟨o', ho', r, hr, hre⟩ := Set.mem_mul.mp hpV
    rw [he, Set.mem_insert_iff, Set.mem_singleton_iff] at ho ho'
    have hq' : v*q=u*p := by
      rcases ho with rfl | rfl
      · exact (hn (mul_left_cancel hqe ▸ hq)).elim
      · exact hqe
    have hr' : u*r=v*p := by
      rcases ho' with rfl | rfl
      · exact hre
      · exact (hn (mul_left_cancel hre ▸ hr)).elim
    refine ⟨⟨q,hD U hU hq⟩,⟨r,hD U hU hr⟩,⟨p,hD V hV hp⟩, ?_⟩
    rw [ha]
    exact small_of_neighbor u v p q r (fun he => hn (he.symm ▸ hq)) (fun he => hn (he.symm ▸ hr)) hq' hr'
  obtain ⟨U,V,hU,hV,hne,heq⟩ := h
  by_cases hVU : V.1 ⊆ U.1
  · exact aux V U hV hU (fun hUV => hne (Subtype.ext (hUV.antisymm hVU))) heq.symm
  · exact aux U V hU hV hVU heq

lemma family_card_le {I : Type} (R B : NESet S) (F : I → NESet S)
    (hcard : ∀ i, (F i).1.ncard=2) (hav : ∀ i, Available R B (F i))
    (hdis : ∀ i j U V, SmallCollision (F i) U V → SmallCollision (F j) U V → i=j) :
    Cardinal.mk I ≤ Cardinal.mk ↥B.1 * (Cardinal.mk ↥B.1 * Cardinal.mk ↥B.1) := by
  classical
  obtain ⟨c,hc⟩ := R.2
  let D : Set S := {z | z*c∈B.1}
  have hD (Z : NESet S) (hZ : Z*R=B) : Z.1 ⊆ D := by
    intro z hz
    change z*c ∈ B.1
    rw [← hZ, nmul_val]
    exact Set.mul_mem_mul hz hc
  choose q r p hw using fun i => available_witness (hcard i) (hav i) D hD
  let m (s : D) : B.1 := ⟨s.1*c,s.2⟩
  have hm : Function.Injective m := fun _ _ he => Subtype.ext (mul_right_cancel (congrArg Subtype.val he))
  have hmk : Cardinal.mk ↥D ≤ Cardinal.mk ↥B.1 := Cardinal.mk_le_of_injective hm
  have hle : Cardinal.mk I ≤ Cardinal.mk (D × (D × D)) := by
    apply Cardinal.mk_le_of_injective (f := fun i => (q i,r i,p i))
    intro i j he
    have hq := congrArg Prod.fst he
    have hr := congrArg (Prod.fst ∘ Prod.snd) he
    have hp := congrArg (Prod.snd ∘ Prod.snd) he
    change q i = q j at hq
    change r i = r j at hr
    change p i = p j at hp
    apply hdis i j _ _ (hw i)
    rw [hq, hr, hp]
    exact hw j
  simpa only [Cardinal.mk_prod, Cardinal.lift_id] using hle.trans (mul_le_mul' hmk (mul_le_mul' hmk hmk))

lemma available_probe (X : NESet S) {a b : S} (ha : ¬ Function.Surjective (a*·))
    (hb : ¬ Function.Surjective (b*·)) (hax : a∈X.1) (hbx : b∈X.1) :
    Available (probe b) ((pp X 2 * trip b (pp b 1) (pp b 2)) * probe b) (probe a) := by
  let D := pp X 2 * trip b (pp b 1) (pp b 2)
  let q := pp b 3
  let p := a*q
  let r := a*p
  let m := a*(b*b)
  let low := m*b
  let high := m*pp b 2
  have hin (x y z t : S) (hx : x∈X.1) (hy : y∈X.1) (hz : z∈X.1)
      (ht : t∈(trip b (pp b 1) (pp b 2)).1) : (x*(y*z))*t∈D.1 :=
    Set.mul_mem_mul (Set.mul_mem_mul hx (Set.mul_mem_mul hy hz)) ht
  have hq : q∈D.1 := by
    have hh := hin b b b b hbx hbx hbx (Or.inl rfl)
    change pp b 2 * pp b 0 ∈ D.1 at hh
    rw [pp_mul] at hh
    exact hh
  have he : p = m * pp b 1 := by
    change a * pp b 3 = (a * (b*b)) * pp b 1
    rw [mul_assoc]
    change a * pp b 3 = a * (pp b 1 * pp b 1)
    rw [pp_mul]
  have hp : p∈D.1 := he ▸ hin a b b (pp b 1) hax hbx hbx (Or.inr (Or.inl rfl))
  have hr : r∈D.1 := by
    have hh := hin a a b (pp b 2) hax hax hbx (Or.inr (Or.inr rfl))
    rw [mul_assoc, mul_assoc] at hh
    change a*(a*(pp b 0 * pp b 2))∈D.1 at hh
    rw [pp_mul] at hh
    exact hh
  have hl : low∈D.1 := hin a b b b hax hbx hbx (Or.inl rfl)
  have hh : high∈D.1 := hin a b b (pp b 2) hax hbx hbx (Or.inr (Or.inr rfl))
  have hqne : q ≠ p := fun h => shift_ne_self ha q (n:=1) (by decide) (by simpa [shift_succ,p] using h.symm)
  have hrne : r ≠ p := fun h => shift_ne_self ha p (n:=1) (by decide) (by simpa [shift_succ,r] using h)
  have hlne : low ≠ p := by
    intro h
    have he' : pp b 0 = pp b 1 := mul_left_cancel (h.trans he)
    exact (by decide : (0 : ℕ) ≠ 1) (orbit_injective hb b he')
  have hhne : high ≠ p := by
    intro h
    have he' : pp b 2 = pp b 1 := mul_left_cancel (h.trans he)
    exact (by decide : (2 : ℕ) ≠ 1) (orbit_injective hb b he')
  let U : NESet S := ⟨D.1\{p}, ⟨q,hq,hqne⟩⟩
  refine ⟨U,D,Subtype.ext ?_,rfl,?_,Subtype.ext ?_⟩
  · change (D.1\{p}) * (probe b).1 = D.1 * (probe b).1
    apply erase_right_of_covered
    intro x hx
    change x=b ∨ x=b*b at hx
    rcases hx with hx | hx
    · subst x
      refine Set.mem_mul.mpr ⟨low, ⟨hl,hlne⟩, pp b 1, Or.inr rfl, ?_⟩
      rw [he]
      change (m * pp b 0) * pp b 1 = (m * pp b 1) * pp b 0
      simp only [mul_assoc m, pp_mul]
    · subst x
      refine Set.mem_mul.mpr ⟨high, ⟨hh,hhne⟩, b, Or.inl rfl, ?_⟩
      rw [he]
      change (m * pp b 2) * pp b 0 = (m * pp b 1) * pp b 1
      simp only [mul_assoc m, pp_mul]
  · intro e
    have : p∈U.1 := e.symm ▸ hp
    exact this.2 rfl
  · change (probe a).1 * (D.1\{p}) = (probe a).1 * D.1
    apply erase_left_of_covered
    intro x hx
    change x=a ∨ x=a*a at hx
    rcases hx with hx | hx
    · subst x
      exact Set.mem_mul.mpr ⟨a*a, Or.inr rfl, q, ⟨hq,hqne⟩, mul_assoc ..⟩
    · subst x
      exact Set.mem_mul.mpr ⟨a, Or.inl rfl, r, ⟨hr,hrne⟩, (mul_assoc ..).symm⟩

lemma infinite_size_le_aux (f : NESet S ≃ NESet S)
    (hf : ∀ X Y : NESet S, f (X*Y) = f X * f Y)
    (X : NESet S) (hX : ∀ x∈X.1, ¬ Function.Surjective (x*·))
    (hY : Cardinal.aleph0 ≤ Cardinal.mk ↥(f X).1) : Cardinal.mk ↥X.1 ≤ Cardinal.mk ↥(f X).1 := by
  obtain ⟨b,hb⟩ := X.2
  let R := probe b
  let K := trip b (pp b 1) (pp b 2)
  let B := (pp X 2 * K)*R
  let H := Cardinal.mk ↥(f X).1
  let F (x : X.1) := f (probe x.1)
  have hb' := hX b hb
  have hcard (x : X.1) : (F x).1.ncard=2 := f_probe_ncard f hf x.1 (hX _ x.2)
  have hav (x : X.1) : Available (f R) (f B) (F x) := by
    obtain ⟨U,V,hu,hv,hne,he⟩ := available_probe X (hX _ x.2) hb' x.2 hb
    exact ⟨f U,f V, (hf ..).symm.trans (congrArg f hu), (hf ..).symm.trans (congrArg f hv),
      fun hh => hne (f.injective hh), (hf ..).symm.trans ((congrArg f he).trans (hf ..))⟩
  have hdis (x y : X.1) (U V : NESet S) (hx : SmallCollision (F x) U V)
      (hy : SmallCollision (F y) U V) : x=y := by
    let g := f.symm
    have hg (U V : NESet S) : g (U*V) = g U*g V := symm_nmul f hf U V
    have hU := finiteness_forward g hg hb' U hx.finiteU
    have hV := finiteness_forward g hg hb' V hx.finiteV
    have hcU := finite_size_eq g hg hb' U hx.finiteU
    have hcV := finite_size_eq g hg hb' V hx.finiteV
    have aux (z : X.1) (hz : SmallCollision (F z) U V) : SmallCollision (probe z.1) (g U) (g V) := by
      refine ⟨hU,hV,hcU ▸ hz.small,?_,?_⟩
      · rw [hcU,hcV]; exact hz.larger
      · have he := congrArg g hz.collide
        rw [hg,hg] at he
        simpa [F,g] using he
    exact Subtype.ext (probes_no_common (hX _ x.2) (hX _ y.2) _ _ (aux x hx) (aux y hy))
  have hF := family_card_le (f R) (f B) F hcard hav hdis
  have hmul (A C : NESet S) (hA : Cardinal.mk ↥(f A).1 ≤ H) (hC : Cardinal.mk ↥(f C).1 ≤ H) :
      Cardinal.mk ↥(f (A*C)).1 ≤ H := by
    rw [hf,nmul_val]
    exact Cardinal.mk_mul_le.trans ((mul_le_mul' hA hC).trans_eq (Cardinal.mul_eq_self hY))
  have hFin (A : NESet S) (hA : A.1.Finite) : Cardinal.mk ↥(f A).1 ≤ H :=
    (finiteness_forward f hf hb' A hA).lt_aleph0.le.trans hY
  have hB : Cardinal.mk ↥(f B).1 ≤ H :=
    hmul (pp X 2 * K) R
      (hmul (pp X 2) K (hmul X (X*X) le_rfl (hmul X X le_rfl le_rfl))
        (hFin K (((Set.finite_singleton _).insert _).insert _)))
      (hFin R ((Set.finite_singleton _).insert _))
  exact hF.trans ((mul_le_mul' hB (mul_le_mul' hB hB)).trans_eq (by
    change H * (H*H) = H
    rw [Cardinal.mul_eq_self hY, Cardinal.mul_eq_self hY]))

lemma mk_single_mul (a : S) (X : NESet S) : Cardinal.mk ↥(sing a * X).1 = Cardinal.mk ↥X.1 := by
  rw [nmul_val]
  change Cardinal.mk ↥(({a} : Set S) * X.1) = _
  rw [Set.singleton_mul, Cardinal.mk_image_eq (mul_right_injective a)]

lemma nongroup_size_le (f : NESet S ≃ NESet S)
    (hf : ∀ X Y : NESet S, f (X*Y) = f X * f Y)
    {a : S} (ha : ¬ Function.Surjective (a*·)) (X : NESet S) :
    Cardinal.mk ↥X.1 ≤ Cardinal.mk ↥(f X).1 := by
  by_cases hX : X.1.Finite
  · rw [mk_eq_ncard hX, mk_eq_ncard (finiteness_forward f hf ha X hX), finite_size_eq f hf ha X hX]
  · have hfX : ¬ (f X).1.Finite := fun h => hX (by
      simpa using finiteness_forward f.symm (symm_nmul f hf) ha (f X) h)
    have hY : Cardinal.aleph0 ≤ Cardinal.mk ↥(f X).1 := le_of_not_gt fun h =>
      hfX (Cardinal.lt_aleph0_iff_set_finite.mp h)
    obtain ⟨b,hb⟩ := f_singletons f hf ha a
    let Y := sing a * X
    have hy : f Y = sing b * f X := by change f (sing a * X) = _; rw [hf,hb]
    have hYn (x : S) (hx : x∈Y.1) : ¬ Function.Surjective (x*·) := by
      change x ∈ ({a} : Set S) * X.1 at hx
      rw [Set.singleton_mul] at hx
      obtain ⟨y,_,rfl⟩ := hx
      intro he
      apply ha
      intro z
      obtain ⟨w,hw⟩ := he z
      exact ⟨y*w, (mul_assoc a y w).symm.trans hw⟩
    have heY : Cardinal.mk ↥(f Y).1 = Cardinal.mk ↥(f X).1 := by rw [hy,mk_single_mul]
    have heX : Cardinal.mk ↥Y.1 = Cardinal.mk ↥X.1 := mk_single_mul a X
    have h := infinite_size_le_aux f hf Y hYn (heY.symm ▸ hY)
    rwa [heX,heY] at h

noncomputable abbrev groupOfSurj (a : S) (h : ∀ u : S, Function.Surjective (u*·)) : Group S := by
  let e : S := Classical.choose (h a a)
  have he : a*e=a := Classical.choose_spec (h a a)
  have hE : e*e=e := mul_left_cancel (a := a) (by rw [← mul_assoc, he, he])
  letI : One S := ⟨e⟩
  letI : Inv S := ⟨fun u => Classical.choose (h u e)⟩
  exact Group.ofRightAxioms mul_assoc (fun x => (identity_of_idempotent hE x).2)
    (fun x => Classical.choose_spec (h x e))

section Group

variable {G : Type} [Group G]

def full : NESet G := ⟨Set.univ, ⟨1,Set.mem_univ _⟩⟩

lemma mul_full (X : NESet G) : X * full = full := Subtype.ext (Set.mul_univ X.2)

lemma full_mul (X : NESet G) : full * X = full := Subtype.ext (Set.univ_mul X.2)

lemma f_full (f : NESet G ≃ NESet G)
    (hf : ∀ X Y : NESet G, f (X*Y) = f X * f Y) : f full = full := by
  calc
    f full = f (full * f.symm full) := congrArg f (full_mul _).symm
    _ = f full * full := by simp [hf]
    _ = full := mul_full _

/-- Inclusion in a left translate, specified solely through full-set products. -/
def Gpre (X Y : NESet G) := ∀ Z : NESet G, Y*Z ≠ full → X*Z ≠ full

lemma gpre_iff (X Y : NESet G) : Gpre X Y ↔ ∃ g : G, X.1 ⊆ (g*·) '' Y.1 := by
  constructor
  · intro h
    by_cases hy : Y.1=Set.univ
    · refine ⟨1, ?_⟩
      intro x hx
      exact ⟨x,hy.symm ▸ Set.mem_univ x,one_mul x⟩
    · obtain ⟨z,hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp hy
      let D : NESet G := ⟨{z | z⁻¹ ∉ Y.1}, ⟨z⁻¹, by simpa using hz⟩⟩
      have hn : Y*D ≠ full := by
        intro he
        have hm : (1:G) ∈ (Y*D).1 := he.symm ▸ Set.mem_univ _
        obtain ⟨y,hy,z,hz,h⟩ := Set.mem_mul.mp hm
        have h' : y=z⁻¹ := by
          calc y = (y*z)*z⁻¹ := by simp [mul_assoc]
            _ = z⁻¹ := by rw [h,one_mul]
        exact hz (h' ▸ hy)
      have hne : (X*D).1 ≠ Set.univ := fun he => h D hn (Subtype.ext he)
      obtain ⟨g,hg⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
      refine ⟨g, ?_⟩
      intro x hx
      refine ⟨g⁻¹*x, ?_, by simp [← mul_assoc]⟩
      by_contra hn'
      have hD : x⁻¹*g ∈ D.1 := by change (x⁻¹*g)⁻¹ ∉ Y.1; simpa using hn'
      exact hg (Set.mem_mul.mpr ⟨x,hx,x⁻¹*g,hD,by simp [← mul_assoc]⟩)
  · rintro ⟨g,hg⟩ Z hz he
    apply hz
    apply Subtype.ext
    apply Set.eq_univ_of_forall
    intro x
    have hh : g*x ∈ (X*Z).1 := he.symm ▸ Set.mem_univ _
    obtain ⟨p,hp,q,hq,heq⟩ := Set.mem_mul.mp hh
    obtain ⟨y,hy,rfl⟩ := hg hp
    have hv : y*q=x := mul_left_cancel (by rwa [mul_assoc] at heq)
    exact Set.mem_mul.mpr ⟨y,hy,q,hq,hv⟩

lemma gpre_map (f : NESet G ≃ NESet G)
    (hf : ∀ X Y : NESet G, f (X*Y) = f X * f Y) (X Y : NESet G) :
    Gpre (f X) (f Y) ↔ Gpre X Y := by
  have hep (X Z : NESet G) : f X * f Z = full ↔ X*Z=full := by
    calc
      f X * f Z = full ↔ f (X*Z) = f full := by simp only [hf, f_full f hf]
      _ ↔ X*Z=full := f.injective.eq_iff
  constructor
  · intro h Z hz
    exact fun he => h (f Z) (fun he' => hz ((hep Y Z).mp he')) ((hep X Z).mpr he)
  · intro h Z hz
    obtain ⟨W,rfl⟩ := f.surjective Z
    exact fun he => h W (fun he' => hz ((hep Y W).mpr he')) ((hep X W).mp he)

lemma gpre_card {X Y : NESet G} (h : Gpre X Y) : Cardinal.mk ↥X.1 ≤ Cardinal.mk ↥Y.1 := by
  obtain ⟨g,hg⟩ := (gpre_iff X Y).mp h
  exact (Cardinal.mk_le_mk_of_subset hg).trans_eq (Cardinal.mk_image_eq (mul_right_injective g))

lemma gpre_strict_card {X Y : NESet G} (h : Gpre X Y) (h' : ¬ Gpre Y X) (hY : Y.1.Finite) :
    Cardinal.mk ↥X.1 < Cardinal.mk ↥Y.1 := by
  obtain ⟨g,hg⟩ := (gpre_iff X Y).mp h
  have hfin : ((g*·) '' Y.1).Finite := hY.image _
  have hX := hfin.subset hg
  have hne : X.1 ≠ (g*·) '' Y.1 := by
    intro he
    apply h'
    refine (gpre_iff Y X).mpr ⟨g⁻¹, ?_⟩
    intro z hz
    exact ⟨g*z, he.symm ▸ Set.mem_image_of_mem _ hz, by simp [← mul_assoc]⟩
  have hh := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hg,hne⟩) hfin
  rw [Set.ncard_image_of_injective _ (mul_right_injective g)] at hh
  rw [mk_eq_ncard hX,mk_eq_ncard hY]
  exact_mod_cast hh

def Depth : ℕ → NESet G → Prop
  | 0, _ => True
  | n+1, X => ∃ Y, Gpre Y X ∧ ¬ Gpre X Y ∧ Depth n Y

lemma depth_map (f : NESet G ≃ NESet G)
    (hf : ∀ X Y : NESet G, f (X*Y) = f X * f Y) (n : ℕ) (X : NESet G) :
    Depth n (f X) ↔ Depth n X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    constructor
    · rintro ⟨Y,h₁,h₂,h₃⟩
      obtain ⟨Z,rfl⟩ := f.surjective Y
      exact ⟨Z,(gpre_map f hf _ _).mp h₁, fun h => h₂ ((gpre_map f hf _ _).mpr h), (ih Z).mp h₃⟩
    · rintro ⟨Y,h₁,h₂,h₃⟩
      exact ⟨f Y,(gpre_map f hf _ _).mpr h₁, fun h => h₂ ((gpre_map f hf _ _).mp h), (ih Y).mpr h₃⟩

lemma depth_iff (n : ℕ) (X : NESet G) : Depth n X ↔ (n : Cardinal)+1 ≤ Cardinal.mk ↥X.1 := by
  induction n generalizing X with
  | zero =>
    simpa [Depth] using Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_set_ne_zero_iff.mpr X.2)
  | succ n ih =>
    constructor
    · rintro ⟨Y,h₁,h₂,h₃⟩
      by_cases hX : X.1.Finite
      · have hm : (n : Cardinal)+1 < Cardinal.mk ↥X.1 :=
          lt_of_le_of_lt ((ih Y).mp h₃) (gpre_strict_card h₁ h₂ hX)
        exact (Cardinal.natCast_add_one_le_iff (n := n+1)).mpr (by simpa only [Nat.cast_succ] using hm)
      · have hi : Cardinal.aleph0 ≤ Cardinal.mk ↥X.1 := le_of_not_gt fun h =>
          hX (Cardinal.lt_aleph0_iff_set_finite.mp h)
        have hm : ((n+1+1 : ℕ) : Cardinal) ≤ Cardinal.mk ↥X.1 := Cardinal.natCast_lt_aleph0.le.trans hi
        simpa only [Nat.cast_add, Nat.cast_one] using hm
    · intro h
      have hl : ((n : Cardinal)+1) < Cardinal.mk ↥X.1 := by
        simpa only [Nat.cast_succ] using Cardinal.natCast_add_one_le_iff.mp h
      obtain ⟨s,hs,he⟩ := Cardinal.le_mk_iff_exists_subset.mp hl.le
      have hn : s.Nonempty := Cardinal.mk_set_ne_zero_iff.mp (by rw [he]; positivity)
      let Y : NESet G := ⟨s,hn⟩
      refine ⟨Y,(gpre_iff _ _).mpr ⟨1,?_⟩,?_,(ih Y).mpr he.symm.le⟩
      · intro x hx
        exact ⟨x,hs hx,one_mul x⟩
      · intro hp
        exact hl.not_ge ((gpre_card hp).trans_eq he)

lemma sing_inj {T : Type} [Semigroup T] : Function.Injective (sing : T → NESet T) := by
  intro x y h
  have he : ({x} : Set T) = {y} := congrArg Subtype.val h
  exact Set.mem_singleton_iff.mp (he ▸ Set.mem_singleton x)

lemma sing_mul_sing (x y : G) : sing x * sing y = sing (x*y) :=
  Subtype.ext Set.singleton_mul_singleton

lemma sing_one_mul (X : NESet G) : sing 1 * X = X := Subtype.ext (by
  change ({1} : Set G) * X.1 = X.1
  exact one_mul X.1)

lemma mul_sing_one (X : NESet G) : X * sing 1 = X := Subtype.ext (by
  change X.1 * ({1} : Set G) = X.1
  exact mul_one X.1)

lemma group_f_sing (f : NESet G ≃ NESet G)
    (hf : ∀ X Y : NESet G, f (X*Y) = f X * f Y) (x : G) : ∃ y, f (sing x) = sing y := by
  have ho : f (sing 1) = sing 1 := by
    calc
      f (sing 1) = f (sing 1) * sing 1 := (mul_sing_one _).symm
      _ = f (sing 1 * f.symm (sing 1)) := by simp [hf]
      _ = sing 1 := by rw [sing_one_mul,Equiv.apply_symm_apply]
  have hh : f (sing x) * f (sing x⁻¹) = sing 1 := by
    rw [← hf,sing_mul_sing,mul_inv_cancel,ho]
  obtain ⟨y,hy⟩ := (f (sing x⁻¹)).2
  have hp (z : G) (hz : z∈(f (sing x)).1) : z=y⁻¹ := by
    have hm : z*y ∈ (sing (1:G)).1 := hh ▸ Set.mul_mem_mul hz hy
    have he : z*y=1 := hm
    calc z = (z*y)*y⁻¹ := by simp [mul_assoc]
      _ = y⁻¹ := by rw [he,one_mul]
  refine ⟨y⁻¹, Subtype.ext ?_⟩
  obtain ⟨z,hz⟩ := (f (sing x)).2
  exact Set.Subset.antisymm (fun z hz => hp z hz)
    (fun w hw => (Set.mem_singleton_iff.mp hw).symm ▸ (hp z hz ▸ hz))

noncomputable def groupPoint (f : NESet G ≃ NESet G)
    (hf : ∀ X Y : NESet G, f (X*Y) = f X * f Y) (x : G) : G :=
  Classical.choose (group_f_sing f hf x)

lemma groupPoint_spec (f : NESet G ≃ NESet G)
    (hf : ∀ X Y : NESet G, f (X*Y) = f X * f Y) (x : G) : f (sing x) = sing (groupPoint f hf x) :=
  Classical.choose_spec (group_f_sing f hf x)

noncomputable def groupMap (f : NESet G ≃ NESet G)
    (hf : ∀ X Y : NESet G, f (X*Y) = f X * f Y) : G ≃* G := by
  let g := groupPoint f hf
  have hg (x : G) : f (sing x) = sing (g x) := groupPoint_spec f hf x
  refine { Equiv.ofBijective g ⟨?_,?_⟩ with map_mul' := ?_ }
  · exact fun x y he => sing_inj (f.injective ((hg x).trans ((congrArg sing he).trans (hg y).symm)))
  · intro y
    obtain ⟨x,hx⟩ := group_f_sing f.symm (symm_nmul f hf) y
    have he : f (sing x) = sing y := by simpa using congrArg f hx.symm
    exact ⟨x,sing_inj ((hg x).symm.trans he)⟩
  · intro x y
    change g (x*y) = g x*g y
    apply sing_inj
    rw [← hg, ← sing_mul_sing, hf, hg, hg, sing_mul_sing]

def sgSet (H : Subgroup G) : NESet G := ⟨↑H, ⟨1,H.one_mem⟩⟩

lemma mul_sgSet_iff (X : NESet G) (H : Subgroup G) : X * sgSet H = sgSet H ↔ X.1 ⊆ ↑H := by
  constructor
  · intro he x hx
    have hh : x*1 ∈ (X * sgSet H).1 := Set.mul_mem_mul hx H.one_mem
    rwa [he,mul_one] at hh
  · intro h
    apply Subtype.ext
    apply Set.Subset.antisymm
    · rintro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hz
      exact H.mul_mem (h hx) hy
    · intro z hz
      obtain ⟨x,hx⟩ := X.2
      exact Set.mem_mul.mpr ⟨x,hx,x⁻¹*z,H.mul_mem (H.inv_mem (h hx)) hz,by simp [← mul_assoc]⟩

lemma sg_left_identity (H : Subgroup G) (X : NESet G)
    (h : ∀ x ∈ H, sing x * X = X) : sgSet H * X = X := by
  apply Subtype.ext
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hz
    have hh : x*y ∈ (sing x * X).1 := Set.mul_mem_mul rfl hy
    rwa [h x hx] at hh
  · intro y hy
    exact Set.mem_mul.mpr ⟨1,H.one_mem,y,hy,one_mul _⟩

lemma f_sgSet (f : NESet G ≃ NESet G) (hf : ∀ X Y : NESet G, f (X*Y) = f X * f Y)
    (H : Subgroup G) : f (sgSet H) = sgSet (H.map (groupMap f hf).toMonoidHom) := by
  let g := groupMap f hf
  let K := H.map g.toMonoidHom
  have hg (x : G) : f (sing x) = sing (g x) := groupPoint_spec f hf x
  have stab (J : Subgroup G) (x : G) (hx : x∈J) : sing x * sgSet J = sgSet J :=
    (mul_sgSet_iff _ _).mpr (fun y hy => (Set.mem_singleton_iff.mp hy).symm ▸ hx)
  have hF (k : G) (hk : k∈K) : sing k * f (sgSet H) = f (sgSet H) := by
    obtain ⟨h,hh,rfl⟩ := Subgroup.mem_map.mp hk
    change sing (g h) * f (sgSet H) = _
    rw [← hg, ← hf, stab H h hh]
  have hst : ∀ h∈H, sing h * f.symm (sgSet K) = f.symm (sgSet K) := by
    intro h hh
    apply f.injective
    rw [hf, hg, Equiv.apply_symm_apply]
    exact stab K (g h) (Subgroup.mem_map_of_mem _ hh)
  have hh := congrArg f (sg_left_identity H (f.symm (sgSet K)) hst)
  rw [hf, Equiv.apply_symm_apply] at hh
  have hsub := (mul_sgSet_iff (f (sgSet H)) K).mp hh
  apply Subtype.ext
  apply hsub.antisymm
  intro k hk
  obtain ⟨z,hz⟩ := (f (sgSet H)).2
  have hkz := K.mul_mem hk (K.inv_mem (hsub hz))
  have hm : (k*z⁻¹)*z ∈ (sing (k*z⁻¹) * f (sgSet H)).1 := Set.mul_mem_mul rfl hz
  simpa only [hF _ hkz,mul_assoc,inv_mul_cancel,mul_one] using hm

lemma group_infinite_le (f : NESet G ≃ NESet G)
    (hf : ∀ X Y : NESet G, f (X*Y) = f X * f Y) (X : NESet G)
    (hX : Cardinal.aleph0 ≤ Cardinal.mk ↥X.1) : Cardinal.mk ↥(f X).1 ≤ Cardinal.mk ↥X.1 := by
  let H := Subgroup.closure X.1
  let g := groupMap f hf
  let K := H.map g.toMonoidHom
  have h := congrArg f ((mul_sgSet_iff X H).mpr Subgroup.subset_closure)
  rw [hf, f_sgSet f hf] at h
  have hsub : (f X).1 ⊆ ↑K := (mul_sgSet_iff _ _).mp h
  have hK : Cardinal.mk K = Cardinal.mk H := Cardinal.mk_congr (H.equivMapOfInjective _ g.injective).toEquiv.symm
  have hH : Cardinal.mk H ≤ Cardinal.mk (FreeGroup X.1) := by
    change Cardinal.mk (Subgroup.closure X.1) ≤ _
    rw [FreeGroup.closure_eq_range]
    exact Cardinal.mk_le_of_surjective (MonoidHom.rangeRestrict_surjective _)
  have : Nonempty X.1 := X.2.to_subtype
  rw [Cardinal.mk_freeGroup, max_eq_left hX] at hH
  exact (Cardinal.mk_le_mk_of_subset hsub).trans (hK.le.trans hH)

lemma group_size_le (f : NESet G ≃ NESet G)
    (hf : ∀ X Y : NESet G, f (X*Y) = f X * f Y) (X : NESet G) :
    Cardinal.mk ↥X.1 ≤ Cardinal.mk ↥(f X).1 := by
  by_cases hy : (f X).1.Finite
  · rw [mk_eq_ncard hy]
    by_contra! hbad
    have h := (depth_iff _ X).mpr (Cardinal.natCast_add_one_le_iff.mpr hbad)
    have hh := (depth_iff _ (f X)).mp ((depth_map f hf _ X).mpr h)
    rw [mk_eq_ncard hy] at hh
    exact (lt_irrefl _) (Cardinal.natCast_add_one_le_iff.mp hh)
  · have hY : Cardinal.aleph0 ≤ Cardinal.mk ↥(f X).1 := le_of_not_gt fun hh =>
      hy (Cardinal.lt_aleph0_iff_set_finite.mp hh)
    simpa using group_infinite_le f.symm (symm_nmul f hf) (f X) hY

end Group

lemma size_le (f : NESet S ≃ NESet S)
    (hf : ∀ X Y : NESet S, f (X*Y) = f X * f Y) (X : NESet S) :
    Cardinal.mk ↥X.1 ≤ Cardinal.mk ↥(f X).1 := by
  by_cases h : ∀ a : S, Function.Surjective (a*·)
  · obtain ⟨x,_⟩ := X.2
    let : Group S := groupOfSurj x h
    exact group_size_le f hf X
  · push Not at h
    obtain ⟨a,ha⟩ := h
    exact nongroup_size_le f hf ha X

end OMA.PowerCardinal

theorem OMA.solution : type_of% @OMA.S_mo_461304.main := by
  intro S _ _ f hf X
  apply le_antisymm
  · simpa using OMA.PowerCardinal.size_le f.symm (OMA.PowerCardinal.symm_nmul f hf) (f X)
  · exact OMA.PowerCardinal.size_le f hf X
