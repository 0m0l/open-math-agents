import OMAStatements.S_mo_500587
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Ring

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TensorProduct OMA.S_mo_500587

namespace MO500587Proof

universe u v

/-! ### Section 1: Surjective inverse systems, telescoping adic completeness, and Jacobson -/

private structure InvLim (C : ℕ → Type u) [∀ n, CommRing (C n)]
    (tr : ∀ n, C (n + 1) →+* C n) : Type u where
  val : ∀ n, C n
  prop : ∀ n, tr n (val (n + 1)) = val n

namespace InvLim

variable {C : ℕ → Type u} [∀ n, CommRing (C n)] {tr : ∀ n, C (n + 1) →+* C n}

private lemma ext' {x y : InvLim C tr} (h : ∀ n, x.1 n = y.1 n) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact funext h

private instance instCommRing : CommRing (InvLim C tr) where
  zero := ⟨fun _ => 0, fun _ => map_zero _⟩
  one := ⟨fun _ => 1, fun _ => map_one _⟩
  add x y := ⟨fun n => x.1 n + y.1 n, fun n => by rw [map_add, x.2, y.2]⟩
  neg x := ⟨fun n => -x.1 n, fun n => by rw [map_neg, x.2]⟩
  sub x y := ⟨fun n => x.1 n - y.1 n, fun n => by rw [map_sub, x.2, y.2]⟩
  mul x y := ⟨fun n => x.1 n * y.1 n, fun n => by rw [map_mul, x.2, y.2]⟩
  nsmul k x := ⟨fun n => k • x.1 n, fun n => by rw [map_nsmul, x.2]⟩
  zsmul k x := ⟨fun n => k • x.1 n, fun n => by rw [map_zsmul, x.2]⟩
  npow k x := ⟨fun n => x.1 n ^ k, fun n => by rw [map_pow, x.2]⟩
  natCast k := ⟨fun _ => k, fun _ => map_natCast _ _⟩
  intCast k := ⟨fun _ => k, fun _ => map_intCast _ _⟩
  add_assoc _ _ _ := ext' fun _ => add_assoc _ _ _
  zero_add _ := ext' fun _ => zero_add _
  add_zero _ := ext' fun _ => add_zero _
  add_comm _ _ := ext' fun _ => add_comm _ _
  neg_add_cancel _ := ext' fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := ext' fun _ => sub_eq_add_neg _ _
  nsmul_zero _ := ext' fun _ => zero_smul _ _
  nsmul_succ _ _ := ext' fun _ => succ_nsmul _ _
  zsmul_zero' _ := ext' fun _ => zero_smul _ _
  zsmul_succ' _ _ := ext' fun _ => SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := ext' fun _ => SubNegMonoid.zsmul_neg' _ _
  mul_assoc _ _ _ := ext' fun _ => mul_assoc _ _ _
  one_mul _ := ext' fun _ => one_mul _
  mul_one _ := ext' fun _ => mul_one _
  mul_comm _ _ := ext' fun _ => mul_comm _ _
  left_distrib _ _ _ := ext' fun _ => left_distrib _ _ _
  right_distrib _ _ _ := ext' fun _ => right_distrib _ _ _
  zero_mul _ := ext' fun _ => zero_mul _
  mul_zero _ := ext' fun _ => mul_zero _
  npow_zero _ := ext' fun _ => pow_zero _
  npow_succ _ _ := ext' fun _ => pow_succ _ _
  natCast_zero := ext' fun _ => Nat.cast_zero
  natCast_succ _ := ext' fun _ => Nat.cast_succ _
  intCast_ofNat _ := ext' fun _ => Int.cast_natCast _
  intCast_negSucc _ := ext' fun _ => Int.cast_negSucc _

private def proj (n : ℕ) : InvLim C tr →+* C n where
  toFun x := x.1 n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma tr_proj (n : ℕ) (x : InvLim C tr) : tr n (proj (n + 1) x) = proj n x := x.2 n

private def trLE (tr : ∀ n, C (n + 1) →+* C n) : ∀ {m n : ℕ}, m ≤ n → (C n →+* C m)
  | _, 0, h => by
      cases Nat.eq_zero_of_le_zero h
      exact RingHom.id _
  | m, n + 1, h =>
      if hmn : m = n + 1 then hmn ▸ RingHom.id _
      else (trLE tr (Nat.lt_succ_iff.mp (lt_of_le_of_ne h hmn))).comp (tr n)

private lemma trLE_self (tr : ∀ n, C (n + 1) →+* C n) (n : ℕ) :
    trLE tr (le_refl n) = RingHom.id (C n) := by
  cases n <;> simp [trLE]

private lemma trLE_step (tr : ∀ n, C (n + 1) →+* C n) {m n : ℕ} (h : m ≤ n) :
    trLE tr (Nat.le_succ_of_le h) = (trLE tr h).comp (tr n) := by
  have hne : m ≠ n + 1 := by omega
  simp [trLE, hne]

private lemma trLE_proj {m n : ℕ} (h : m ≤ n) (x : InvLim C tr) :
    trLE tr h (proj n x) = proj m x := by
  induction n with
  | zero =>
    cases Nat.eq_zero_of_le_zero h
    simp [trLE_self]
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp [trLE_self]
    · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
      rw [trLE_step tr hle, RingHom.comp_apply, tr_proj, ih hle]

private lemma trLE_comp_tr (tr : ∀ n, C (n + 1) →+* C n) {m k : ℕ} (h : m + 1 ≤ k) :
    (tr m).comp (trLE tr h) = trLE tr (Nat.le_of_succ_le h) := by
  induction h with
  | refl => rw [trLE_step tr (le_refl m), trLE_self, trLE_self]; rfl
  | @step j hmj ih =>
    rw [trLE_step tr hmj, trLE_step tr (Nat.le_of_succ_le hmj), ← RingHom.comp_assoc, ih]

private lemma proj_surjective (hsurj : ∀ n, Function.Surjective (tr n)) (m : ℕ) :
    Function.Surjective (proj (C := C) (tr := tr) m) := by
  intro y
  have hup : ∀ (d : ℕ) (x : C d), ∃ x' : C (d + 1), tr d x' = x := fun d x => hsurj d x
  let up : ∀ n : ℕ, C (m + n) :=
    Nat.rec (motive := fun k => C (m + k)) y (fun k prev => Classical.choose (hup (m + k) prev))
  have hup_spec : ∀ k, tr (m + k) (up (k + 1)) = up k := fun k =>
    Classical.choose_spec (hup (m + k) (up k))
  let castC : ∀ {a b : ℕ}, a = b → C a → C b := fun h x => h ▸ x
  let full : ∀ n : ℕ, C n := fun n =>
    if h : m ≤ n then castC (Nat.add_sub_of_le h) (up (n - m))
    else trLE tr (le_of_lt (not_le.mp h)) y
  have hfull_eq : ∀ (n k : ℕ) (hnk : m + k = n), full n = castC hnk (up k) := by
    intro n k hnk
    subst hnk
    dsimp only [full]
    rw [dif_pos (Nat.le_add_right m k)]
    have hsub : m + k - m = k := Nat.add_sub_cancel_left m k
    have : ∀ (t : ℕ) (ht : m + t = m + k) (hte : t = k),
        castC ht (up t) = up k := by rintro t _ rfl; rfl
    exact this (m + k - m) _ hsub
  refine ⟨⟨full, fun n => ?_⟩, ?_⟩
  · by_cases h : m ≤ n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hfull_eq (m + k + 1) (k + 1) rfl, hfull_eq (m + k) k rfl]
      exact hup_spec k
    · by_cases h1 : m ≤ n + 1
      · have hmn : m = n + 1 := by omega
        subst hmn
        rw [hfull_eq (n + 1) 0 (Nat.add_zero (n + 1))]
        change tr n y = full n
        dsimp only [full, up]
        rw [dif_neg (by omega), trLE_step tr (le_refl n), trLE_self, RingHom.id_comp]
      · dsimp only [full]
        rw [dif_neg h1, dif_neg h]
        exact RingHom.congr_fun (trLE_comp_tr tr (by omega : n + 1 ≤ m)) y
  · change full m = y
    exact hfull_eq m 0 (Nat.add_zero m)

private def lift {S : Type*} [CommRing S] (f : ∀ n, S →+* C n)
    (hf : ∀ n s, tr n (f (n + 1) s) = f n s) : S →+* InvLim C tr where
  toFun s := ⟨fun n => f n s, fun n => hf n s⟩
  map_one' := ext' fun n => map_one (f n)
  map_mul' a b := ext' fun n => map_mul (f n) a b
  map_zero' := ext' fun n => map_zero (f n)
  map_add' a b := ext' fun n => map_add (f n) a b

private lemma trLE_surjective {m k : ℕ} (hsurj : ∀ n, Function.Surjective (tr n))
    (h : m ≤ k) : Function.Surjective (trLE tr h) := by
  induction h with
  | refl => rw [trLE_self]; exact Function.surjective_id
  | @step j hmj ih => rw [trLE_step tr hmj]; exact ih.comp (hsurj j)

private lemma trLE_val_factor {A : Type u} [CommRing A] (L : ℕ → Ideal A)
    (hL : ∀ {n k : ℕ}, n ≤ k → L k ≤ L n)
    (val : ∀ n, C n → A ⧸ L n)
    (hval : ∀ n (x : C (n + 1)), val n (tr n x) = Ideal.Quotient.factor (hL (Nat.le_succ n)) (val (n + 1) x))
    {m k : ℕ} (h : m ≤ k) (x : C k) :
    val m (trLE tr h x) = Ideal.Quotient.factor (hL h) (val k x) := by
  induction h with
  | refl =>
    rw [trLE_self, RingHom.id_apply]
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (val m x)
    rw [← hc]; rfl
  | @step j hmj ih =>
    rw [trLE_step tr hmj, RingHom.comp_apply, ih, hval]
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (val (j + 1) x)
    rw [← hc]; rfl

private lemma cauchy_limit (s : ℕ → InvLim C tr)
    (hs : ∀ n, proj n (s (n + 1)) = proj n (s n)) :
    ∃ b : InvLim C tr, ∀ n, proj n b = proj n (s n) := by
  refine ⟨⟨fun n => proj n (s n), fun n => ?_⟩, fun _ => rfl⟩
  rw [tr_proj, hs n]

end InvLim

private structure IsFGAdic (A : Type u) [CommRing A] (J : Ideal A) : Prop where
  fg : J.FG
  complete : ∀ s : ℕ → A, (∀ n, s (n + 1) - s n ∈ J ^ n) → ∃ a : A, ∀ n, a - s n ∈ J ^ n
  hausdorff : ∀ a : A, (∀ n, a ∈ J ^ n) → a = 0

private lemma telescoping_invLim {C : ℕ → Type u} [∀ n, CommRing (C n)]
    (tr : ∀ n, C (n + 1) →+* C n)
    (hsurj : ∀ n, Function.Surjective (tr n))
    {r : ℕ} (g : Fin r → InvLim C tr)
    (hpow_vanish : ∀ n, (Ideal.span (Set.range g)) ^ n ≤ RingHom.ker (InvLim.proj n))
    (hker : ∀ (d : ℕ) (z : C (d + 1)), tr d z = 0 →
      ∃ c : (Fin d → Fin r) → C (d + 1),
        z = ∑ e : Fin d → Fin r, c e * ∏ j : Fin d, InvLim.proj (d + 1) (g (e j))) :
    (∀ n, RingHom.ker (InvLim.proj (C := C) (tr := tr) n) = (Ideal.span (Set.range g)) ^ n) ∧
      IsFGAdic (InvLim C tr) (Ideal.span (Set.range g)) := by
  classical
  let K : Ideal (InvLim C tr) := Ideal.span (Set.range g)
  have hmem_g : ∀ i, g i ∈ K := fun i => Ideal.subset_span ⟨i, rfl⟩
  have hprod_mem : ∀ {d : ℕ} (e : Fin d → Fin r), (∏ j : Fin d, g (e j)) ∈ K ^ d := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro e
      rw [Fin.prod_univ_succ, pow_succ']
      exact Ideal.mul_mem_mul (hmem_g (e 0)) (ih (fun j => e j.succ))
  have hstep : ∀ (n k : ℕ) (y : InvLim C tr), InvLim.proj (n + k) y = 0 →
      ∃ v : (Fin n → Fin r) → InvLim C tr,
        (∀ e, v e ∈ K ^ k) ∧
        InvLim.proj (n + k + 1) (y - ∑ e : Fin n → Fin r, v e * ∏ j : Fin n, g (e j)) = 0 := by
    intro n k y hy
    have htr : tr (n + k) (InvLim.proj (n + k + 1) y) = 0 := by rw [InvLim.tr_proj, hy]
    obtain ⟨c, hc⟩ := hker (n + k) (InvLim.proj (n + k + 1) y) htr
    let liftC : (Fin (n + k) → Fin r) → InvLim C tr := fun ef =>
      Classical.choose (InvLim.proj_surjective hsurj (n + k + 1) (c ef))
    have hliftC : ∀ ef, InvLim.proj (n + k + 1) (liftC ef) = c ef := fun ef =>
      Classical.choose_spec (InvLim.proj_surjective hsurj (n + k + 1) (c ef))
    let v : (Fin n → Fin r) → InvLim C tr := fun e =>
      ∑ f : Fin k → Fin r, liftC (Fin.addCases e f) * ∏ j : Fin k, g (f j)
    refine ⟨v, fun e => Submodule.sum_mem _ fun f _ =>
      Ideal.mul_mem_left _ _ (hprod_mem f), ?_⟩
    rw [map_sub, sub_eq_zero, hc]
    let eqv : (Fin n → Fin r) × (Fin k → Fin r) ≃ (Fin (n + k) → Fin r) :=
      { toFun := fun p => Fin.addCases p.1 p.2
        invFun := fun h => (fun i => h (Fin.castAdd k i), fun j => h (Fin.natAdd n j))
        left_inv := fun _ => by ext i <;> simp
        right_inv := fun h => by
          ext i
          refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp }
    rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
    simp only [map_sum, map_mul, map_prod, v, Finset.sum_mul, eqv, Equiv.coe_fn_mk, hliftC]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [Fin.prod_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    ring
  have hker_eq : ∀ n, RingHom.ker (InvLim.proj (C := C) (tr := tr) n) = K ^ n := by
    intro n
    refine le_antisymm ?_ (hpow_vanish n)
    intro x hx
    change InvLim.proj n x = 0 at hx
    let state (k : ℕ) :=
      { S : (Fin n → Fin r) → InvLim C tr //
        InvLim.proj (n + k) (x - ∑ e : Fin n → Fin r, S e * ∏ j : Fin n, g (e j)) = 0 }
    let next : ∀ k (st : state k), state (k + 1) := fun k st =>
      let v := Classical.choose (hstep n k _ st.2)
      ⟨fun e => st.1 e + v e, by
        have hrem := (Classical.choose_spec (hstep n k _ st.2)).2
        have heq : x - ∑ e : Fin n → Fin r, (st.1 e + v e) * ∏ j : Fin n, g (e j) =
            (x - ∑ e, st.1 e * ∏ j, g (e j)) - ∑ e, v e * ∏ j, g (e j) := by
          simp only [add_mul, Finset.sum_add_distrib]; ring
        rw [← Nat.add_assoc, heq]; exact hrem⟩
    have hnext_mem : ∀ k (st : state k) e, (next k st).1 e - st.1 e ∈ K ^ k := fun k st e => by
      simpa [next] using (Classical.choose_spec (hstep n k _ st.2)).1 e
    let chain : ∀ k : ℕ, state k := fun k =>
      Nat.rec ⟨0, by simpa using hx⟩ (fun j st => next j st) k
    have hdiff : ∀ k e, (chain (k + 1)).1 e - (chain k).1 e ∈ K ^ k := fun k e =>
      hnext_mem k (chain k) e
    have hcauchy : ∀ e k, InvLim.proj k ((chain (k + 1)).1 e) = InvLim.proj k ((chain k).1 e) := by
      intro e k
      rw [← sub_eq_zero, ← map_sub]
      exact hpow_vanish k (hdiff k e)
    let w : (Fin n → Fin r) → InvLim C tr := fun e =>
      Classical.choose (InvLim.cauchy_limit (fun k => (chain k).1 e) (hcauchy e))
    have hw : ∀ e k, InvLim.proj k (w e) = InvLim.proj k ((chain k).1 e) := fun e k =>
      Classical.choose_spec (InvLim.cauchy_limit (fun k => (chain k).1 e) (hcauchy e)) k
    have htail : ∀ e k m, k ≤ m → (chain m).1 e - (chain k).1 e ∈ K ^ k := by
      intro e k m hkm
      induction hkm with
      | refl => simp
      | @step j hkj ih =>
        have hsub : (chain (j + 1)).1 e - (chain k).1 e =
            ((chain (j + 1)).1 e - (chain j).1 e) + ((chain j).1 e - (chain k).1 e) := by ring
        rw [hsub]
        exact Ideal.add_mem _ (Ideal.pow_le_pow_right hkj (hdiff j e)) ih
    have hx_eq : x = ∑ e : Fin n → Fin r, w e * ∏ j : Fin n, g (e j) := by
      apply InvLim.ext'
      intro m
      change InvLim.proj m x = InvLim.proj m _
      rw [← sub_eq_zero, ← map_sub, ← InvLim.trLE_proj (Nat.le_add_left m n)]
      suffices hz : InvLim.proj (n + m) (x - ∑ e, w e * ∏ j, g (e j)) = 0 by
        rw [hz, map_zero]
      have hsplit : x - ∑ e, w e * ∏ j, g (e j) =
          (x - ∑ e, (chain m).1 e * ∏ j, g (e j)) -
          ∑ e, (w e - (chain m).1 e) * ∏ j, g (e j) := by
        simp only [sub_mul, Finset.sum_sub_distrib]; ring
      rw [hsplit, map_sub, (chain m).2, zero_sub, neg_eq_zero, map_sum]
      refine Finset.sum_eq_zero fun e _ => ?_
      have h1 : InvLim.proj (n + m) (w e - (chain (n + m)).1 e) = 0 := by
        rw [map_sub, hw e (n + m), sub_self]
      have h2 : ((chain (n + m)).1 e - (chain m).1 e) * (∏ j, g (e j)) ∈ K ^ (n + m) := by
        rw [show K ^ (n + m) = K ^ m * K ^ n by rw [add_comm, pow_add]]
        exact Ideal.mul_mem_mul (htail e m (n + m) (Nat.le_add_left m n)) (hprod_mem e)
      have h2' : InvLim.proj (n + m)
          (((chain (n + m)).1 e - (chain m).1 e) * ∏ j, g (e j)) = 0 := hpow_vanish (n + m) h2
      have h3 : (w e - (chain m).1 e) * ∏ j, g (e j) =
          (w e - (chain (n + m)).1 e) * (∏ j, g (e j)) +
          ((chain (n + m)).1 e - (chain m).1 e) * (∏ j, g (e j)) := by ring
      rw [h3, map_add, map_mul, h1, zero_mul, zero_add, h2']
    rw [hx_eq]
    exact Submodule.sum_mem _ fun e _ => Ideal.mul_mem_left _ _ (hprod_mem e)
  refine ⟨hker_eq, ⟨Finset.univ.image g, by simp⟩, ?_, ?_⟩
  · intro s hs
    have hc : ∀ n, InvLim.proj n (s (n + 1)) = InvLim.proj n (s n) := fun n => by
      rw [← sub_eq_zero, ← map_sub]
      change s (n + 1) - s n ∈ RingHom.ker (InvLim.proj n)
      rw [hker_eq]; exact hs n
    obtain ⟨b, hb⟩ := InvLim.cauchy_limit s hc
    refine ⟨b, fun n => ?_⟩
    rw [← hker_eq]
    change InvLim.proj n (b - s n) = 0
    rw [map_sub, hb n, sub_self]
  · intro a ha
    apply InvLim.ext'
    intro n
    have : a ∈ RingHom.ker (InvLim.proj n) := by rw [hker_eq]; exact ha n
    exact this

private lemma fg_pow_span_surj {A : Type u} [CommRing A] {r : ℕ} (g : Fin r → A) (d : ℕ)
    {x : A} (hx : x ∈ (Ideal.span (Set.range g)) ^ d) :
    ∃ c : (Fin d → Fin r) → A, x = ∑ e : Fin d → Fin r, c e * ∏ j : Fin d, g (e j) := by
  classical
  induction d generalizing x with
  | zero =>
    refine ⟨fun _ => x, ?_⟩
    simp
  | succ d ih =>
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      obtain ⟨cb, hcb⟩ := ih hb
      have hspan : ∀ y ∈ Ideal.span (Set.range g), ∃ ca : Fin r → A, y = ∑ i, ca i * g i := by
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨i, rfl⟩
          refine ⟨fun k => if k = i then 1 else 0, by simp⟩
        · exact ⟨0, by simp⟩
        · rintro u v _ _ ⟨cu, rfl⟩ ⟨cv, rfl⟩
          exact ⟨cu + cv, by simp [add_mul, Finset.sum_add_distrib]⟩
        · rintro s u _ ⟨cu, rfl⟩
          exact ⟨fun i => s * cu i, by simp [Finset.mul_sum, mul_assoc]⟩
      obtain ⟨ca, rfl⟩ := hspan a ha
      refine ⟨fun e => ca (e 0) * cb (fun j => e j.succ), ?_⟩
      let eqv : Fin r × (Fin d → Fin r) ≃ (Fin (d + 1) → Fin r) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun e => (e 0, fun j => e j.succ)
          left_inv := fun _ => by ext <;> simp
          right_inv := fun e => by ext j; refine Fin.cases ?_ (fun _ => ?_) j <;> simp }
      rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type, hcb, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [eqv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ]
      ring
    · rintro u v ⟨cu, rfl⟩ ⟨cv, rfl⟩
      exact ⟨cu + cv, by simp [add_mul, Finset.sum_add_distrib]⟩

private lemma nakayama_ideal_le {A : Type u} [CommRing A] {P I : Ideal A}
    (hPfg : P.FG) (hPjac : P ≤ Ideal.jacobson ⊥) (hle : P ≤ I ⊔ P ^ 2) : P ≤ I := by
  let Mmod : Submodule A (A ⧸ I) := Submodule.map (Ideal.Quotient.mkₐ A I).toLinearMap P
  have hMfg : Mmod.FG := Submodule.FG.map (Ideal.Quotient.mkₐ A I).toLinearMap hPfg
  have hMsmul : Mmod ≤ P • Mmod := by
    intro m hm
    rcases hm with ⟨x, hx, rfl⟩
    rcases Submodule.mem_sup.mp (hle hx) with ⟨u, hu, v, hv, rfl⟩
    change Ideal.Quotient.mk I (u + v) ∈ P • Mmod
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add]
    rw [sq] at hv
    refine Submodule.mul_induction_on hv (fun p hp q hq => ?_) (fun _ _ hp hq => ?_)
    · rw [map_mul]
      have hqm : Ideal.Quotient.mk I q ∈ Mmod := ⟨q, hq, rfl⟩
      exact Submodule.smul_mem_smul hp hqm
    · rw [map_add]; exact Submodule.add_mem _ hp hq
  have hMbot : Mmod = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot P Mmod hMfg hMsmul hPjac
  intro x hx
  have hmem : Ideal.Quotient.mk I x ∈ Mmod := ⟨x, hx, rfl⟩
  rw [hMbot, Submodule.mem_bot] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmem

private lemma extract_finite_span_le {B0 A : Type u} [CommRing B0] [CommRing A]
    (f : B0 →+* A) {I0 : Ideal B0} {P : Ideal A} (hPfg : P.FG) (hsub : P ≤ I0.map f) :
    ∃ (r : ℕ) (g0 : Fin r → B0), (∀ i, g0 i ∈ I0) ∧
      P ≤ Ideal.span (Set.range (fun i => f (g0 i))) := by
  classical
  rcases hPfg with ⟨S, hS⟩
  have hfin_all : ∀ z ∈ I0.map f, ∃ F : Finset B0, (F : Set B0) ⊆ I0 ∧
      z ∈ (Ideal.span (F : Set B0)).map f := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨{b}, by simpa using hb,
        Ideal.mem_map_of_mem _ (Ideal.subset_span (Finset.mem_singleton_self b))⟩
    · exact ⟨∅, by simp, by simp⟩
    · rintro _ _ _ _ ⟨Fu, hFu, hu⟩ ⟨Fv, hFv, hv⟩
      exact ⟨Fu ∪ Fv, by rw [Finset.coe_union]; exact Set.union_subset hFu hFv,
        Ideal.add_mem _
          (Ideal.map_mono (Ideal.span_mono (Finset.coe_subset.mpr Finset.subset_union_left)) hu)
          (Ideal.map_mono (Ideal.span_mono (Finset.coe_subset.mpr Finset.subset_union_right)) hv)⟩
    · rintro a _ _ ⟨Fu, hFu, hu⟩
      exact ⟨Fu, hFu, Ideal.mul_mem_left _ a hu⟩
  have hfin : ∀ y : S, ∃ F : Finset B0, (F : Set B0) ⊆ I0 ∧ y.1 ∈ (Ideal.span (F : Set B0)).map f := fun y => hfin_all y.1 (hsub (hS ▸ Ideal.subset_span y.2))
  choose Fy hFy_sub hFy_mem using hfin
  let F0 : Finset B0 := Finset.univ.biUnion Fy
  let r := Fintype.card F0
  let eF : Fin r ≃ F0 := (Fintype.equivFin F0).symm
  let g0 : Fin r → B0 := fun i => (eF i).1
  refine ⟨r, g0, fun i => ?_, ?_⟩
  · have hm : (eF i).1 ∈ F0 := (eF i).2
    simp only [F0, Finset.mem_biUnion, Finset.mem_univ, true_and] at hm
    rcases hm with ⟨y, hy⟩; exact hFy_sub y hy
  · have hmap : Ideal.span (Set.range (fun i => f (g0 i))) = (Ideal.span (F0 : Set B0)).map f := by
      rw [Ideal.map_span]; congr 1; ext x
      simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, g0]
      exact ⟨fun ⟨i, hi⟩ => ⟨(eF i).1, (eF i).2, hi⟩,
        fun ⟨b, hb, hbx⟩ => ⟨eF.symm ⟨b, hb⟩, by simpa using hbx⟩⟩
    rw [hmap, ← hS, Ideal.span_le]
    intro x hx
    refine Ideal.map_mono (Ideal.span_mono fun b hb => ?_) (hFy_mem ⟨x, hx⟩)
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, hb⟩)

private lemma le_jacobson_of_isFGAdic {A : Type u} [CommRing A] {J : Ideal A}
    (hJ : IsFGAdic A J) : J ≤ Ideal.jacobson ⊥ := by
  intro z hz
  rw [Ideal.mem_jacobson_bot]
  intro y
  let x : A := z * y
  have hx : x ∈ J := Ideal.mul_mem_right y J hz
  let s : ℕ → A := fun n => ∑ k ∈ Finset.range n, (-x) ^ k
  have hs : ∀ n, s (n + 1) - s n ∈ J ^ n := fun n => by
    simp only [s, Finset.sum_range_succ, add_sub_cancel_left]
    exact Ideal.pow_mem_pow (Submodule.neg_mem J hx) n
  obtain ⟨u, hu⟩ := hJ.complete s hs
  have hgeom : ∀ n, (x + 1) * s n - 1 = -((-x) ^ n) := by
    intro n
    induction n with
    | zero => simp [s]
    | succ n ih =>
      simp only [s, Finset.sum_range_succ, mul_add] at ih ⊢
      calc (x + 1) * ∑ k ∈ Finset.range n, (-x) ^ k + (x + 1) * (-x) ^ n - 1
          = ((x + 1) * ∑ k ∈ Finset.range n, (-x) ^ k - 1) + (x + 1) * (-x) ^ n := by ring
        _ = -((-x) ^ n) + (x + 1) * (-x) ^ n := by rw [ih]
        _ = -((-x) ^ (n + 1)) := by rw [pow_succ]; ring
  have hunit : (x + 1) * u = 1 := by
    rw [← sub_eq_zero]
    refine hJ.hausdorff _ fun n => ?_
    have heq : (x + 1) * u - 1 = (x + 1) * (u - s n) + ((x + 1) * s n - 1) := by ring
    rw [heq, hgeom n]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hu n))
      (Submodule.neg_mem _ (Ideal.pow_mem_pow (Submodule.neg_mem J hx) n))
  exact IsUnit.of_mul_eq_one u hunit

private lemma fg_ideal_of_isClosed_isCompact_compl {A : Type u} [CommRing A]
    {Z : Set (PrimeSpectrum A)} (hZ : IsClosed Z) (hZc : IsCompact Zᶜ) :
    ∃ J : Ideal A, J.FG ∧ Z = PrimeSpectrum.zeroLocus (J : Set A) := by
  classical
  obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus Z).mp hZ
  have hcov : (PrimeSpectrum.zeroLocus S)ᶜ ⊆
      ⋃ f ∈ S, (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) := by
    intro p hp
    simp only [Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, Set.not_subset] at hp
    rcases hp with ⟨f, hfS, hfp⟩
    exact Set.mem_biUnion hfS hfp
  obtain ⟨F, hFS, hFfin, hFcov⟩ := hZc.elim_finite_subcover_image
    (fun f _ => (PrimeSpectrum.basicOpen f).isOpen) hcov
  refine ⟨Ideal.span F, ⟨hFfin.toFinset, by simp⟩, ?_⟩
  rw [PrimeSpectrum.zeroLocus_span]
  refine Set.Subset.antisymm (PrimeSpectrum.zeroLocus_anti_mono hFS) ?_
  intro p hp
  by_contra hpS
  have hmem := hFcov hpS
  simp only [Set.mem_iUnion] at hmem
  rcases hmem with ⟨f, hfF, hfp⟩
  exact hfp (hp hfF)

private lemma nilpotent_pow_zero_of_fg {A T : Type u} [CommRing A] [CommRing T]
    {J : Ideal A} (hJ : J.FG) (phi : A →+* T) (hnil : ∀ a ∈ J, IsNilpotent (phi a)) :
    ∃ N : ℕ, 1 ≤ N ∧ J ^ N ≤ RingHom.ker phi := by
  classical
  rcases hJ with ⟨S, hS⟩
  have hspan_pow : ∀ (F : Finset A),
      (∀ a ∈ F, ∃ d : ℕ, phi a ^ (d + 1) = 0) →
      ∃ N : ℕ, 1 ≤ N ∧ (Ideal.span (F : Set A)) ^ N ≤ RingHom.ker phi := by
    intro F hF
    induction F using Finset.induction_on with
    | empty => exact ⟨1, le_refl 1, by simp⟩
    | @insert a G _ ih =>
      obtain ⟨d, hd⟩ := hF a (Finset.mem_insert_self a G)
      obtain ⟨N, hN, hGN⟩ := ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))
      refine ⟨d + (N - 1) + 1, by omega, ?_⟩
      have hsup_pow : ∀ (I1 I2 : Ideal A) (t p q : ℕ), p + q = t →
          (I1 ⊔ I2) ^ (t + 1) ≤ I1 ^ (p + 1) ⊔ I2 ^ (q + 1) := by
        intro I1 I2 t
        induction t with
        | zero =>
          intro p q hpq
          obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
          rw [pow_one, pow_one, pow_one]
        | succ s ihs =>
          intro p q hpq
          rw [pow_succ']
          refine Ideal.mul_le.mpr fun u hu v hv => ?_
          rcases Submodule.mem_sup.mp hu with ⟨u1, hu1, u2, hu2, rfl⟩
          rw [add_mul]
          refine Ideal.add_mem _ ?_ ?_
          · rcases p with _ | p
            · exact Submodule.mem_sup_left (by rw [pow_one]; exact Ideal.mul_mem_right v I1 hu1)
            · rcases Submodule.mem_sup.mp (ihs p q (by omega) hv) with ⟨v1, hv1, v2, hv2, rfl⟩
              rw [mul_add]
              exact Ideal.add_mem _
                (Submodule.mem_sup_left (by rw [pow_succ']; exact Ideal.mul_mem_mul hu1 hv1))
                (Submodule.mem_sup_right (Ideal.mul_mem_left _ u1 hv2))
          · rcases q with _ | q
            · exact Submodule.mem_sup_right (by rw [pow_one]; exact Ideal.mul_mem_right v I2 hu2)
            · rcases Submodule.mem_sup.mp (ihs p q (by omega) hv) with ⟨v1, hv1, v2, hv2, rfl⟩
              rw [mul_add]
              exact Ideal.add_mem _
                (Submodule.mem_sup_left (Ideal.mul_mem_left _ u2 hv1))
                (Submodule.mem_sup_right (by rw [pow_succ']; exact Ideal.mul_mem_mul hu2 hv2))
      rw [Finset.coe_insert, Set.insert_eq, Ideal.span_union]
      refine le_trans (hsup_pow _ _ (d + (N - 1)) d (N - 1) rfl) (sup_le ?_ ?_)
      · rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]
        change phi (a ^ (d + 1)) = 0; rw [map_pow, hd]
      · rw [Nat.sub_add_cancel hN]; exact hGN
  obtain ⟨N, hN, hSN⟩ := hspan_pow S (fun a ha => by
    obtain ⟨k, hk⟩ := hnil a (hS ▸ Ideal.subset_span ha)
    exact ⟨k, by rw [pow_succ, hk, zero_mul]⟩)
  exact ⟨N, hN, hS ▸ hSN⟩

/-! ### Section 2: Self-contained faithfully flat descent of algebras -/

private structure FlatAlgDescent (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    (D : Type u) [CommRing D] [Algebra R D] [Algebra R' D] [IsScalarTower R R' D] where
  theta : D →ₐ[R] D ⊗[R] R'
  theta_smul : ∀ (r' : R') (d : D), theta (r' • d) = (1 ⊗ₜ[R] r') * theta d
  counit : ∀ d : D,
    Algebra.TensorProduct.lift (AlgHom.id R D) (IsScalarTower.toAlgHom R R' D)
      (fun _ _ => Commute.all _ _) (theta d) = d
  cocycle : ∀ d : D,
    LinearMap.rTensor R' theta.toLinearMap (theta d) =
      LinearMap.rTensor R'
        (Algebra.TensorProduct.includeLeft : D →ₐ[R] D ⊗[R] R').toLinearMap (theta d)

private def FlatAlgDescent.invSubalg {R R' D : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    [CommRing D] [Algebra R D] [Algebra R' D] [IsScalarTower R R' D]
    (dd : FlatAlgDescent R R' D) : Subalgebra R D where
  carrier := { d : D | dd.theta d = d ⊗ₜ[R] 1 }
  mul_mem' {a b} ha hb := by
    change dd.theta (a * b) = (a * b) ⊗ₜ[R] 1
    rw [map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  one_mem' := map_one dd.theta
  add_mem' {a b} ha hb := by
    change dd.theta (a + b) = (a + b) ⊗ₜ[R] 1
    rw [map_add, ha, hb, TensorProduct.add_tmul]
  zero_mem' := by
    change dd.theta 0 = 0 ⊗ₜ[R] 1
    rw [map_zero, TensorProduct.zero_tmul]
  algebraMap_mem' r := dd.theta.commutes r

private def FlatAlgDescent.baseChangeMap {R R' D : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] [CommRing D] [Algebra R D] [Algebra R' D] [IsScalarTower R R' D]
    (dd : FlatAlgDescent R R' D) : dd.invSubalg ⊗[R] R' →ₐ[R] D :=
  Algebra.TensorProduct.lift dd.invSubalg.val (IsScalarTower.toAlgHom R R' D)
    (fun _ _ => Commute.all _ _)

private lemma FlatAlgDescent.baseChangeMap_bijective {R R' D : Type u}
    [CommRing R] [CommRing R'] [Algebra R R'] [Module.Flat R R']
    [CommRing D] [Algebra R D] [Algebra R' D] [IsScalarTower R R' D]
    (dd : FlatAlgDescent R R' D) :
    Function.Bijective dd.baseChangeMap := by
  let incL : D →ₗ[R] D ⊗[R] R' :=
    (Algebra.TensorProduct.includeLeft : D →ₐ[R] D ⊗[R] R').toLinearMap
  let delta : D →ₗ[R] D ⊗[R] R' := dd.theta.toLinearMap - incL
  let iota : dd.invSubalg →ₗ[R] D := dd.invSubalg.val.toLinearMap
  have hexact : Function.Exact iota delta := fun d => by
    simp only [delta, LinearMap.sub_apply, sub_eq_zero, incL]
    exact ⟨fun hd => ⟨⟨d, hd⟩, rfl⟩, fun ⟨⟨_, hb⟩, h⟩ => h ▸ hb⟩
  have hrExact : Function.Exact (LinearMap.rTensor R' iota) (LinearMap.rTensor R' delta) :=
    Module.Flat.rTensor_exact R' hexact
  have hrInj : Function.Injective (LinearMap.rTensor R' iota) :=
    Module.Flat.rTensor_preserves_injective_linearMap iota Subtype.val_injective
  let mulMap : D ⊗[R] R' →ₐ[R] D :=
    Algebra.TensorProduct.lift (AlgHom.id R D) (IsScalarTower.toAlgHom R R' D)
      (fun _ _ => Commute.all _ _)
  have hcomp : ∀ z : dd.invSubalg ⊗[R] R',
      mulMap (LinearMap.rTensor R' iota z) = dd.baseChangeMap z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b r' => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  have htheta_beta : ∀ z : dd.invSubalg ⊗[R] R',
      dd.theta (dd.baseChangeMap z) = LinearMap.rTensor R' iota z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b r' =>
      have hsm : dd.baseChangeMap (b ⊗ₜ[R] r') = r' • b.1 := by
        change b.1 * algebraMap R' D r' = r' • b.1
        rw [Algebra.smul_def, mul_comm]
      rw [hsm, dd.theta_smul]
      have hb : dd.theta b.1 = b.1 ⊗ₜ[R] 1 := b.2
      rw [hb, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  refine ⟨fun z1 z2 hz => hrInj (by rw [← htheta_beta z1, ← htheta_beta z2, hz]), fun d => ?_⟩
  have hker : dd.theta d ∈ LinearMap.ker (LinearMap.rTensor R' delta) := by
    rw [LinearMap.mem_ker]
    change (LinearMap.rTensor R' (dd.theta.toLinearMap - incL)) (dd.theta d) = 0
    rw [LinearMap.rTensor_sub, LinearMap.sub_apply, sub_eq_zero]
    exact dd.cocycle d
  obtain ⟨z, hz⟩ := (hrExact (dd.theta d)).mp hker
  exact ⟨z, by rw [← hcomp z, hz, dd.counit d]⟩

private lemma FlatAlgDescent.map_surjective {R R' D1 D2 : Type u}
    [CommRing R] [CommRing R'] [Algebra R R'] [Module.FaithfullyFlat R R']
    [CommRing D1] [Algebra R D1] [Algebra R' D1] [IsScalarTower R R' D1]
    [CommRing D2] [Algebra R D2] [Algebra R' D2] [IsScalarTower R R' D2]
    (dd1 : FlatAlgDescent R R' D1) (dd2 : FlatAlgDescent R R' D2)
    (q : D1 →ₐ[R] D2) (hq_surj : Function.Surjective q)
    (hq_theta : ∀ d : D1,
      dd2.theta (q d) = Algebra.TensorProduct.map q (AlgHom.id R R') (dd1.theta d)) :
    ∃ qinv : dd1.invSubalg →ₐ[R] dd2.invSubalg,
      (∀ b, (qinv b).1 = q b.1) ∧ Function.Surjective qinv := by
  have hmem : ∀ b : dd1.invSubalg, q b.1 ∈ dd2.invSubalg := fun b => by
    change dd2.theta (q b.1) = q b.1 ⊗ₜ[R] 1
    have hb : dd1.theta b.1 = b.1 ⊗ₜ[R] 1 := b.2
    rw [hq_theta, hb]; rfl
  let qinv : dd1.invSubalg →ₐ[R] dd2.invSubalg :=
    { toFun := fun b => ⟨q b.1, hmem b⟩
      map_one' := Subtype.ext (map_one q)
      map_mul' := fun a b => Subtype.ext (map_mul q a.1 b.1)
      map_zero' := Subtype.ext (map_zero q)
      map_add' := fun a b => Subtype.ext (map_add q a.1 b.1)
      commutes' := fun r => Subtype.ext (q.commutes r) }
  refine ⟨qinv, fun _ => rfl, ?_⟩
  change Function.Surjective qinv.toLinearMap
  rw [← Module.FaithfullyFlat.lTensor_surjective_iff_surjective R R' qinv.toLinearMap]
  intro w
  let e1 := LinearEquiv.ofBijective dd1.baseChangeMap.toLinearMap dd1.baseChangeMap_bijective
  let e2 := LinearEquiv.ofBijective dd2.baseChangeMap.toLinearMap dd2.baseChangeMap_bijective
  let sw1 := TensorProduct.comm R R' dd1.invSubalg
  let sw2 := TensorProduct.comm R R' dd2.invSubalg
  obtain ⟨d1, hd1⟩ := hq_surj (e2 (sw2 w))
  refine ⟨sw1.symm (e1.symm d1), ?_⟩
  apply sw2.injective; apply e2.injective
  have hcomm : ∀ z : R' ⊗[R] dd1.invSubalg,
      e2 (sw2 (LinearMap.lTensor R' qinv.toLinearMap z)) = q (e1 (sw1 z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r' b =>
      change q b.1 * algebraMap R' D2 r' = q (b.1 * algebraMap R' D1 r')
      rw [map_mul]
      congr 1
      have h1 : dd2.theta (q (algebraMap R' D1 r')) = 1 ⊗ₜ[R] r' := by
        rw [hq_theta]
        have hs : algebraMap R' D1 r' = r' • (1 : D1) := by rw [Algebra.smul_def, mul_one]
        rw [hs, dd1.theta_smul, map_one, mul_one, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
      have hc := dd2.counit (q (algebraMap R' D1 r'))
      rw [h1] at hc
      change (1 : D2) * algebraMap R' D2 r' = q (algebraMap R' D1 r') at hc
      rw [one_mul] at hc; exact hc
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv, map_add, map_add, map_add]
  rw [hcomm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hd1]

private lemma FlatAlgDescent.ker_factor_le {R R' D1 D2 : Type u}
    [CommRing R] [CommRing R'] [Algebra R R'] [Module.Flat R R']
    [CommRing D1] [Algebra R D1] [Algebra R' D1] [IsScalarTower R R' D1]
    [CommRing D2] [Algebra R D2] [Algebra R' D2] [IsScalarTower R R' D2]
    (dd1 : FlatAlgDescent R R' D1) (dd2 : FlatAlgDescent R R' D2)
    (fac : D1 →ₐ[R] D2) (tr : dd1.invSubalg →+* dd2.invSubalg)
    (htr_surj : Function.Surjective tr)
    (htr_fac : ∀ (b : dd1.invSubalg) (r' : R'),
      fac (dd1.baseChangeMap (b ⊗ₜ[R] r')) = dd2.baseChangeMap (tr b ⊗ₜ[R] r'))
    (htr_alg : ∀ (r : R) (b : dd1.invSubalg), tr (r • b) = r • tr b)
    (d : D1) (hd : fac d = 0) :
    d ∈ (RingHom.ker tr).map dd1.invSubalg.val.toRingHom := by
  let ImA : Ideal D1 := (RingHom.ker tr).map dd1.invSubalg.val.toRingHom
  let qIm : D1 →ₐ[R] D1 ⧸ ImA := Ideal.Quotient.mkₐ R ImA
  suffices h0 : qIm d = 0 from Ideal.Quotient.eq_zero_iff_mem.mp h0
  obtain ⟨z, rfl⟩ := dd1.baseChangeMap_bijective.2 d
  have hvan : ∀ b : dd1.invSubalg, tr b = 0 → qIm b.1 = 0 := fun b hb =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hb)
  let liftB : dd2.invSubalg →ₗ[R] (D1 ⧸ ImA) :=
    { toFun := fun b2 => qIm (Classical.choose (htr_surj b2)).1
      map_add' := fun x y => by
        have h : tr (Classical.choose (htr_surj (x + y)) -
            (Classical.choose (htr_surj x) + Classical.choose (htr_surj y))) = 0 := by
          simp only [map_sub, map_add, Classical.choose_spec (htr_surj _), sub_self]
        have h0 := hvan _ h
        change qIm (_ - (_ + _)) = 0 at h0
        rwa [map_sub, map_add, sub_eq_zero] at h0
      map_smul' := fun r x => by
        have h : tr (Classical.choose (htr_surj (r • x)) -
            r • Classical.choose (htr_surj x)) = 0 := by
          rw [map_sub, htr_alg, Classical.choose_spec (htr_surj _),
            Classical.choose_spec (htr_surj _), sub_self]
        have h0 := hvan _ h
        change qIm (_ - r • _) = 0 at h0
        rwa [map_sub, map_smul, sub_eq_zero] at h0 }
  have hliftB : ∀ b : dd1.invSubalg, liftB (tr b) = qIm b.1 := fun b => by
    have h : tr (Classical.choose (htr_surj (tr b)) - b) = 0 := by
      rw [map_sub, Classical.choose_spec (htr_surj _), sub_self]
    have h0 := hvan _ h
    change qIm (_ - _) = 0 at h0
    rwa [map_sub, sub_eq_zero] at h0
  let liftT : (dd2.invSubalg ⊗[R] R') →ₗ[R] (D1 ⧸ ImA) :=
    TensorProduct.lift
      { toFun := fun b2 =>
          { toFun := fun r' => liftB b2 * qIm (algebraMap R' D1 r')
            map_add' := fun u v => by rw [map_add, map_add, mul_add]
            map_smul' := fun r u => by
              simp only [RingHom.id_apply, Algebra.smul_def, map_mul,
                ← IsScalarTower.algebraMap_apply, qIm.commutes]
              ring }
        map_add' := fun u v => by ext r'; simp [add_mul]
        map_smul' := fun r u => by ext r'; simp }
  let e2 := LinearEquiv.ofBijective dd2.baseChangeMap.toLinearMap dd2.baseChangeMap_bijective
  have hcomp : ∀ w : dd1.invSubalg ⊗[R] R',
      liftT (e2.symm (fac (dd1.baseChangeMap w))) = qIm (dd1.baseChangeMap w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b r' =>
      rw [htr_fac b r']
      have he : e2.symm (dd2.baseChangeMap (tr b ⊗ₜ[R] r')) = tr b ⊗ₜ[R] r' :=
        e2.symm_apply_apply _
      rw [he]
      change liftB (tr b) * qIm (algebraMap R' D1 r') = qIm (b.1 * algebraMap R' D1 r')
      rw [hliftB, map_mul]
    | add u v hu hv => simp only [map_add, hu, hv]
  rw [← hcomp z, hd, map_zero, map_zero]

/-! ### Section 3: Faithfully flat descent of finitely generated adic algebras -/

private def SpfHom {S A : Type u} [CommRing S] [CommRing A] [Algebra S A] (J : Ideal A)
    (T : Type u) [CommRing T] (f : S →+* T) : Type u :=
  { phi : A →+* T // phi.comp (algebraMap S A) = f ∧ ∀ a ∈ J, IsNilpotent (phi a) }

private def SpfHom.map {S A : Type u} [CommRing S] [CommRing A] [Algebra S A] (J : Ideal A)
    {T1 T2 : Type u} [CommRing T1] [CommRing T2] {f1 : S →+* T1} {f2 : S →+* T2}
    (h : T1 →+* T2) (hf : h.comp f1 = f2) (x : SpfHom J T1 f1) : SpfHom J T2 f2 :=
  ⟨h.comp x.1, by rw [RingHom.comp_assoc, x.2.1, hf], fun a ha => (x.2.2 a ha).map h⟩

private structure SpfDescentDatum (R R' A : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A] (J : Ideal A) where
  exch : ∀ {T : Type u} [CommRing T] (f1 f2 : R' →+* T),
    f1.comp (algebraMap R R') = f2.comp (algebraMap R R') →
    SpfHom J T f1 → SpfHom J T f2
  exch_refl : ∀ {T : Type u} [CommRing T] (f : R' →+* T) (x : SpfHom J T f),
    exch f f rfl x = x
  exch_trans : ∀ {T : Type u} [CommRing T] (f1 f2 f3 : R' →+* T)
    (h12 : f1.comp (algebraMap R R') = f2.comp (algebraMap R R'))
    (h23 : f2.comp (algebraMap R R') = f3.comp (algebraMap R R'))
    (x : SpfHom J T f1),
    exch f2 f3 h23 (exch f1 f2 h12 x) = exch f1 f3 (h12.trans h23) x
  exch_nat : ∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2]
    (f1 f2 : R' →+* T1) (h12 : f1.comp (algebraMap R R') = f2.comp (algebraMap R R'))
    (g : T1 →+* T2) (x : SpfHom J T1 f1),
    exch (g.comp f1) (g.comp f2) (by rw [RingHom.comp_assoc, h12, ← RingHom.comp_assoc])
      (SpfHom.map J g rfl x) = SpfHom.map J g rfl (exch f1 f2 h12 x)

private lemma SpfDescentDatum.exch_nat' {R R' A : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A] {J : Ideal A}
    (dd : SpfDescentDatum R R' A J) {T1 T2 : Type u} [CommRing T1] [CommRing T2]
    {f1 f2 : R' →+* T1} (h12 : f1.comp (algebraMap R R') = f2.comp (algebraMap R R'))
    {f1' f2' : R' →+* T2} (g : T1 →+* T2) (hg1 : g.comp f1 = f1') (hg2 : g.comp f2 = f2')
    (x : SpfHom J T1 f1) :
    (dd.exch f1' f2' (by rw [← hg1, ← hg2, RingHom.comp_assoc, h12, ← RingHom.comp_assoc])
      (SpfHom.map J g hg1 x)).1 = g.comp (dd.exch f1 f2 h12 x).1 := by
  subst hg1; subst hg2
  exact congr_arg Subtype.val (dd.exch_nat f1 f2 h12 g x)

private lemma SpfDescentDatum.exch_eq_val {R R' A : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A] {J : Ideal A}
    (dd : SpfDescentDatum R R' A J) {T : Type u} [CommRing T]
    {f1 f2 : R' →+* T} (heq : f1 = f2) (x : SpfHom J T f1) :
    (dd.exch f1 f2 (by rw [heq]) x).1 = x.1 := by
  subst heq
  exact congr_arg Subtype.val (dd.exch_refl f1 x)

private lemma SpfDescentDatum.exch_val_congr {R R' A : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A] {J : Ideal A}
    (dd : SpfDescentDatum R R' A J) {T : Type u} [CommRing T]
    {f1 f2 : R' →+* T} (h12 : f1.comp (algebraMap R R') = f2.comp (algebraMap R R'))
    {x y : SpfHom J T f1} (hxy : x.1 = y.1) :
    (dd.exch f1 f2 h12 x).1 = (dd.exch f1 f2 h12 y).1 := by
  rw [show x = y from Subtype.ext hxy]

private lemma invLim_lift_to_adic {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {J : Ideal A} (hJ : IsFGAdic A J) {N : ℕ} (hN1 : 1 ≤ N)
    (L : ℕ → Ideal A) (hL_anti : ∀ n, L (n + 1) ≤ L n)
    (hL_le_J : ∀ n, L n ≤ J ^ n) (hJN_le_L : ∀ n, J ^ (N * n) ≤ L n)
    (S : ℕ → Type u) [∀ n, CommRing (S n)] [∀ n, Algebra R (S n)]
    (val : ∀ n, S n →ₐ[R] A ⧸ L n)
    (tr : ∀ n, S (n + 1) →+* S n)
    (htr_val : ∀ n (x : S (n + 1)),
      val n (tr n x) = Ideal.Quotient.factor (hL_anti n) (val (n + 1) x))
    [Algebra R (InvLim S tr)]
    (halg_proj : ∀ n r, InvLim.proj n (algebraMap R (InvLim S tr) r) = algebraMap R (S n) r) :
    ∃ beta : InvLim S tr →ₐ[R] A,
      (∀ b n, Ideal.Quotient.mk (L n) (beta b) = val n (InvLim.proj n b)) ∧
      (∀ b a, (∀ n, Ideal.Quotient.mk (L n) a = val n (InvLim.proj n b)) → beta b = a) := by
  have hex : ∀ b : InvLim S tr,
      ∃! a : A, ∀ n, Ideal.Quotient.mk (L n) a = val n (InvLim.proj n b) := by
    intro b
    let s : ℕ → A := fun n =>
      Classical.choose (Ideal.Quotient.mk_surjective (val n (InvLim.proj n b)))
    have hs : ∀ n, Ideal.Quotient.mk (L n) (s n) = val n (InvLim.proj n b) := fun n =>
      Classical.choose_spec (Ideal.Quotient.mk_surjective (val n (InvLim.proj n b)))
    have hstep : ∀ n, s (n + 1) - s n ∈ L n := fun n => by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hs n]
      have : Ideal.Quotient.mk (L n) (s (n + 1)) =
          Ideal.Quotient.factor (hL_anti n) (Ideal.Quotient.mk (L (n + 1)) (s (n + 1))) := rfl
      rw [this, hs (n + 1), ← htr_val, InvLim.tr_proj, sub_self]
    obtain ⟨a, ha⟩ := hJ.complete s (fun n => hL_le_J n (hstep n))
    have hL_le : ∀ {m k : ℕ}, m ≤ k → L k ≤ L m := by
      intro m k hmk; induction hmk with
      | refl => exact le_refl _
      | @step j _ ih => exact le_trans (hL_anti j) ih
    have haL : ∀ n, Ideal.Quotient.mk (L n) a = val n (InvLim.proj n b) := fun n => by
      have hle : n ≤ N * n := le_mul_of_one_le_left (Nat.zero_le n) hN1
      have h1 : a - s (N * n) ∈ L n := hJN_le_L n (ha (N * n))
      have h2 : ∀ k, n ≤ k → Ideal.Quotient.mk (L n) (s k) = val n (InvLim.proj n b) := by
        intro k hnk; induction hnk with
        | refl => exact hs n
        | @step j hnj ih =>
          rw [← ih, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
          exact hL_le hnj (hstep j)
      rw [← h2 (N * n) hle, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact h1
    refine ⟨a, haL, fun a' ha' => ?_⟩
    rw [← sub_eq_zero]
    refine hJ.hausdorff _ fun n => hL_le_J n ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ha' n, haL n, sub_self]
  let fn : InvLim S tr → A := fun b => Classical.choose (hex b)
  have hmk : ∀ b n, Ideal.Quotient.mk (L n) (fn b) = val n (InvLim.proj n b) :=
    fun b => (Classical.choose_spec (hex b)).1
  have huniq : ∀ b a, (∀ n, Ideal.Quotient.mk (L n) a = val n (InvLim.proj n b)) → fn b = a :=
    fun b a h => ((Classical.choose_spec (hex b)).2 a h).symm
  refine ⟨{ toFun := fn
            map_one' := huniq 1 1 fun n => by simp [map_one]
            map_mul' := fun x y => huniq (x * y) (fn x * fn y) fun n => by
              rw [map_mul, hmk, hmk, map_mul, map_mul]
            map_zero' := huniq 0 0 fun n => by simp [map_zero]
            map_add' := fun x y => huniq (x + y) (fn x + fn y) fun n => by
              rw [map_add, hmk, hmk, map_add, map_add]
            commutes' := fun r => huniq (algebraMap R _ r) (algebraMap R A r) fun n => by
              rw [halg_proj n r, AlgHom.commutes]; rfl },
    hmk, huniq⟩

private lemma tensor_ringHom_lift {R S1 S2 T : Type u} [CommRing R] [CommRing S1] [CommRing S2]
    [CommRing T] [Algebra R S1] [Algebra R S2] (f1 : S1 →+* T) (f2 : S2 →+* T)
    (h12 : ∀ r : R, f1 (algebraMap R S1 r) = f2 (algebraMap R S2 r)) :
    ∃ g : (S1 ⊗[R] S2) →+* T, ∀ (x : S1) (y : S2), g (x ⊗ₜ[R] y) = f1 x * f2 y := by
  let algT : Algebra R T := RingHom.toAlgebra (f1.comp (algebraMap R S1))
  let _ : Module R T := algT.toModule
  have hsmulT : ∀ (r : R) (t : T), r • t = f1 (algebraMap R S1 r) * t := fun _ _ => rfl
  let bil : S1 →ₗ[R] S2 →ₗ[R] T :=
    { toFun := fun x =>
        { toFun := fun y => f1 x * f2 y
          map_add' := fun y1 y2 => by rw [map_add, mul_add]
          map_smul' := fun r y => by
            dsimp only [RingHom.id_apply]
            rw [hsmulT, Algebra.smul_def, map_mul, h12 r]; ring }
      map_add' := fun x1 x2 => LinearMap.ext fun y => by
        change f1 (x1 + x2) * f2 y = f1 x1 * f2 y + f1 x2 * f2 y
        rw [map_add, add_mul]
      map_smul' := fun r x => LinearMap.ext fun y => by
        change f1 (r • x) * f2 y = r • (f1 x * f2 y)
        rw [hsmulT, Algebra.smul_def, map_mul, mul_assoc] }
  let lin : (S1 ⊗[R] S2) →ₗ[R] T := TensorProduct.lift bil
  refine ⟨{ toFun := fun z => lin z
            map_one' := by change f1 1 * f2 1 = 1; rw [map_one, map_one, mul_one]
            map_zero' := map_zero lin
            map_add' := fun z1 z2 => map_add lin z1 z2
            map_mul' := fun z1 z2 => by
              induction z1 using TensorProduct.induction_on with
              | zero => rw [zero_mul, map_zero, zero_mul]
              | add u1 u2 ih1 ih2 => rw [add_mul, map_add, map_add, ih1, ih2, add_mul]
              | tmul x1 y1 =>
                induction z2 using TensorProduct.induction_on with
                | zero => rw [mul_zero, map_zero, mul_zero]
                | add v1 v2 jh1 jh2 => rw [mul_add, map_add, map_add, jh1, jh2, mul_add]
                | tmul x2 y2 =>
                  rw [Algebra.TensorProduct.tmul_mul_tmul]
                  change f1 (x1 * x2) * f2 (y1 * y2) = (f1 x1 * f2 y1) * (f1 x2 * f2 y2)
                  rw [map_mul, map_mul]; ring },
    fun _ _ => rfl⟩

private lemma spfDescent_find_gens {R R' A : Type u}
    [CommRing R] [CommRing R'] [Algebra R R'] [Module.FaithfullyFlat R R']
    [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]
    {J : Ideal A} (hJ : IsFGAdic A J)
    (theta : ∀ n : ℕ, A →+* ((A ⧸ J ^ n) ⊗[R] R'))
    (htheta_pi : ∀ {n m : ℕ} (h : n ≤ m) (a : A),
      Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h))
        (AlgHom.id R R') (theta m a) = theta n a)
    (Q : ℕ → Ideal A) (hQ_def : ∀ n a, a ∈ Q n ↔ theta n a = 0) (hQ_le_J : ∀ n, Q n ≤ J ^ n)
    (N : ℕ) (hNpos : 1 ≤ N) (hJN1 : J ^ N ≤ Q 1) (hJN_le_Q : ∀ n, J ^ (N * n) ≤ Q n)
    (hmkQ : ∀ n : ℕ, ∃ d : FlatAlgDescent R R' (A ⧸ Q n), ∀ a : A,
      d.theta (Ideal.Quotient.mk (Q n) a) =
        Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R (hJN_le_Q n)) (AlgHom.id R R')
          (theta (N * n) a)) :
    ∃ (r : ℕ) (a0 : Fin r → A),
      (∀ i n, theta n (a0 i) = Ideal.Quotient.mk (J ^ n) (a0 i) ⊗ₜ[R] 1) ∧
      J ^ N ≤ Ideal.span (Set.range a0) ∧
      Ideal.span (Set.range a0) ≤ Q 1 := by
  let projId : ∀ {I1 I2 : Ideal A}, I1 ≤ I2 → ((A ⧸ I1) ⊗[R] R') →ₐ[R] ((A ⧸ I2) ⊗[R] R') :=
    fun h => Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R h) (AlgHom.id R R')
  have hQ_anti : ∀ {m n : ℕ}, n ≤ m → Q m ≤ Q n := fun {m n} hnm a ha => by
    rw [hQ_def, ← htheta_pi hnm a, (hQ_def m a).mp ha, map_zero]
  let ddQ (n : ℕ) : FlatAlgDescent R R' (A ⧸ Q n) :=
    Classical.choose (hmkQ n)
  have hddQ : ∀ n a, (ddQ n).theta (Ideal.Quotient.mk (Q n) a) =
      projId (hJN_le_Q n) (theta (N * n) a) := fun n =>
    Classical.choose_spec (hmkQ n)
  have htrQ_compat : ∀ n (d : A ⧸ Q (n + 1)),
      (ddQ n).theta (Ideal.Quotient.factorₐ R (hQ_anti (Nat.le_succ n)) d) =
        Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R (hQ_anti (Nat.le_succ n)))
          (AlgHom.id R R') ((ddQ (n + 1)).theta d) := by
    intro n d
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    change (ddQ n).theta (Ideal.Quotient.mk (Q n) a) = _
    rw [hddQ n a, hddQ (n + 1) a]
    have hle : N * n ≤ N * (n + 1) := Nat.mul_le_mul_left N (Nat.le_succ n)
    rw [← htheta_pi hle a]
    generalize theta (N * (n + 1)) a = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul y r' => obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y; rfl
    | add u v hu hv => simp only [map_add, hu, hv]
  let trB_data (n : ℕ) := FlatAlgDescent.map_surjective (ddQ (n + 1)) (ddQ n)
    (Ideal.Quotient.factorₐ R (hQ_anti (Nat.le_succ n)))
    (fun y => by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨Ideal.Quotient.mk _ a, rfl⟩)
    (htrQ_compat n)
  let Bsys (n : ℕ) : Type u := (ddQ n).invSubalg
  let trB (n : ℕ) : Bsys (n + 1) →+* Bsys n := (Classical.choose (trB_data n)).toRingHom
  have htrB_val : ∀ n (b : Bsys (n + 1)),
      (trB n b).1 = Ideal.Quotient.factor (hQ_anti (Nat.le_succ n)) b.1 :=
    fun n b => (Classical.choose_spec (trB_data n)).1 b
  have htrB_surj : ∀ n, Function.Surjective (trB n) :=
    fun n => (Classical.choose_spec (trB_data n)).2
  let B0 : Type u := InvLim Bsys trB
  let algB0 : Algebra R B0 :=
    RingHom.toAlgebra (InvLim.lift (fun n => algebraMap R (Bsys n))
      (fun n r => (Classical.choose (trB_data n)).commutes r))
  obtain ⟨beta0, hbeta0_mk, _⟩ := @invLim_lift_to_adic R A _ _ _ J hJ N hNpos Q
    (fun n => hQ_anti (Nat.le_succ n)) hQ_le_J hJN_le_Q Bsys _ _ (fun n => (ddQ n).invSubalg.val)
    trB htrB_val algB0 (fun _ _ => rfl)
  have htheta_beta0 : ∀ (b : B0) (n : ℕ),
      theta n (beta0 b) = Ideal.Quotient.mk (J ^ n) (beta0 b) ⊗ₜ[R] 1 := by
    intro b n
    have hinv : (ddQ (N * n)).theta (Ideal.Quotient.mk (Q (N * n)) (beta0 b)) =
        Ideal.Quotient.mk (Q (N * n)) (beta0 b) ⊗ₜ[R] 1 := by
      have hbm : Ideal.Quotient.mk (Q (N * n)) (beta0 b) = (InvLim.proj (N * n) b).1 := hbeta0_mk b (N * n)
      rw [hbm]; exact (InvLim.proj (N * n) b).2
    rw [hddQ (N * n) (beta0 b)] at hinv
    let fac : ((A ⧸ Q (N * n)) ⊗[R] R') →ₐ[R] ((A ⧸ J ^ n) ⊗[R] R') :=
      Algebra.TensorProduct.map
        (Ideal.Quotient.factorₐ R (le_trans (hQ_le_J (N * n))
          (Ideal.pow_le_pow_right (le_mul_of_one_le_left (Nat.zero_le n) hNpos))))
        (AlgHom.id R R')
    have h1 := congr_arg fac hinv
    have hle2 : n ≤ N * (N * n) := le_trans (le_mul_of_one_le_left (Nat.zero_le n) hNpos)
      (le_mul_of_one_le_left (Nat.zero_le _) hNpos)
    have h2 : ∀ w, fac (projId (hJN_le_Q (N * n)) w) = Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hle2)) (AlgHom.id R R') w := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul y r' => obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y; rfl
      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    rw [h2 _, htheta_pi hle2] at h1
    exact h1
  let I0 : Ideal B0 := RingHom.ker (InvLim.proj (C := Bsys) (tr := trB) 1)
  let IA : Ideal A := I0.map beta0.toRingHom
  have hIA_le_Q1 : IA ≤ Q 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    change beta0 b ∈ Q 1
    rw [← Ideal.Quotient.eq_zero_iff_mem, hbeta0_mk b 1]
    have : InvLim.proj 1 b = 0 := hb
    rw [this]; rfl
  have hQ1_closure : ∀ m : ℕ, 1 ≤ m → Q 1 ≤ IA ⊔ J ^ m := by
    intro m hm a ha
    have hsurj_m1 : Function.Surjective (InvLim.trLE trB hm) :=
      InvLim.trLE_surjective htrB_surj hm
    have hval_m1 : ∀ b : Bsys m, (InvLim.trLE trB hm b).1 = Ideal.Quotient.factor (hQ_anti hm) b.1 :=
      InvLim.trLE_val_factor Q hQ_anti (fun n (b : Bsys n) => b.1) htrB_val hm
    have hmem1 := FlatAlgDescent.ker_factor_le (ddQ m) (ddQ 1)
      (Ideal.Quotient.factorₐ R (hQ_anti hm)) (InvLim.trLE trB hm) hsurj_m1
      (fun b r' => by
        change Ideal.Quotient.factor (hQ_anti hm) (b.1 * algebraMap R' (A ⧸ Q m) r') =
          (InvLim.trLE trB hm b).1 * algebraMap R' (A ⧸ Q 1) r'
        rw [map_mul, hval_m1]; rfl)
      (fun r b => by
        apply Subtype.ext
        rw [Algebra.smul_def, map_mul]
        change (InvLim.trLE trB hm (algebraMap R _ r)).1 * (InvLim.trLE trB hm b).1 =
          r • (InvLim.trLE trB hm b).1
        rw [hval_m1, Algebra.smul_def]; rfl)
      (Ideal.Quotient.mk (Q m) a) (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
    have hImA_le : (RingHom.ker (InvLim.trLE trB hm)).map (ddQ m).invSubalg.val.toRingHom ≤
        IA.map (Ideal.Quotient.mk (Q m)) := by
      rw [Ideal.map_le_iff_le_comap]
      intro bm hbm
      obtain ⟨b, rfl⟩ := InvLim.proj_surjective htrB_surj m bm
      have hbI0 : b ∈ I0 := by
        change InvLim.proj 1 b = 0
        rw [← InvLim.trLE_proj hm b]; exact hbm
      have hbm : Ideal.Quotient.mk (Q m) (beta0 b) = (InvLim.proj m b).1 := hbeta0_mk b m
      change (InvLim.proj m b).1 ∈ IA.map (Ideal.Quotient.mk (Q m))
      rw [← hbm]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hbI0)
    obtain ⟨x, hxIA, hxa⟩ := (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk (Q m))
      Ideal.Quotient.mk_surjective).mp (hImA_le hmem1)
    have hdiff : a - x ∈ J ^ m := by
      apply hQ_le_J m
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hxa, sub_self]
    rw [show a = x + (a - x) by ring]
    exact Submodule.add_mem_sup hxIA hdiff
  have hJt_fg : (J ^ N).FG := Submodule.FG.pow hJ.fg N
  have hJt_le : J ^ N ≤ IA ⊔ (J ^ N) ^ 2 := by
    have hpow : (J ^ N) ^ 2 = J ^ (2 * N) := by rw [← pow_mul, Nat.mul_comm]
    rw [hpow]
    exact le_trans hJN1 (hQ1_closure (2 * N) (by omega))
  have _ := hNpos
  have hJt_jac : J ^ N ≤ Ideal.jacobson ⊥ :=
    le_trans (Ideal.pow_le_self (by omega)) (le_jacobson_of_isFGAdic hJ)
  have hJt_sub : J ^ N ≤ IA := nakayama_ideal_le hJt_fg hJt_jac hJt_le
  obtain ⟨r, g0, hg0_I0, hJN_le_KA⟩ := extract_finite_span_le beta0.toRingHom hJt_fg hJt_sub
  have hKA_le_Q1 : Ideal.span (Set.range (fun i => beta0 (g0 i))) ≤ Q 1 := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    exact hIA_le_Q1 (Ideal.mem_map_of_mem _ (hg0_I0 i))
  exact ⟨r, fun i => beta0 (g0 i), fun i n => htheta_beta0 (g0 i) n, hJN_le_KA, hKA_le_Q1⟩

private lemma spfDescent_bij {R R' A B : Type u}
    [CommRing R] [CommRing R'] [Algebra R R']
    [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]
    [CommRing B] [Algebra R B]
    {J KA : Ideal A} (hJ : IsFGAdic A J) {N : ℕ}
    (hJNn_le_KAn : ∀ n, J ^ (N * n) ≤ KA ^ n) (hKAn_le_Jn : ∀ n, KA ^ n ≤ J ^ n)
    {K : Ideal B} (hKfg : K.FG) (beta : B →ₐ[R] A)
    (hmapK : K.map beta.toRingHom ≤ KA) (hKJ : ∀ b ∈ K, beta b ∈ J)
    (huniv_level : ∀ (n : ℕ) (T : Type u) [CommRing T] (f : R' →+* T) (psi : B →+* T),
      psi.comp (algebraMap R B) = f.comp (algebraMap R R') →
      K ^ n ≤ RingHom.ker psi →
      ∃! phi : A →+* T,
        KA ^ n ≤ RingHom.ker phi ∧ phi.comp (algebraMap R' A) = f ∧ phi.comp beta.toRingHom = psi)
    (T : Type u) [CommRing T] (f : R' →+* T) :
    Function.Bijective (fun x : SpfHom J T f =>
      (⟨x.1.comp beta.toRingHom, by
          ext r0
          change x.1 (beta (algebraMap R B r0)) = f (algebraMap R R' r0)
          rw [beta.commutes r0, IsScalarTower.algebraMap_apply R R' A]
          exact RingHom.congr_fun x.2.1 (algebraMap R R' r0),
        fun b hb => x.2.2 (beta b) (hKJ b hb)⟩ :
        SpfHom K T (f.comp (algebraMap R R')))) := by
  constructor
  · intro x1 x2 hx
    have hcomp : x1.1.comp beta.toRingHom = x2.1.comp beta.toRingHom := congr_arg Subtype.val hx
    obtain ⟨n1, _, hn1⟩ := nilpotent_pow_zero_of_fg hJ.fg x1.1 x1.2.2
    obtain ⟨n2, _, hn2⟩ := nilpotent_pow_zero_of_fg hJ.fg x2.1 x2.2.2
    let m := max n1 n2
    have hx1K : KA ^ m ≤ RingHom.ker x1.1 :=
      le_trans (hKAn_le_Jn m) (le_trans (Ideal.pow_le_pow_right (le_max_left n1 n2)) hn1)
    have hx2K : KA ^ m ≤ RingHom.ker x2.1 :=
      le_trans (hKAn_le_Jn m) (le_trans (Ideal.pow_le_pow_right (le_max_right n1 n2)) hn2)
    let psi := x1.1.comp beta.toRingHom
    have hpsi_alg : psi.comp (algebraMap R B) = f.comp (algebraMap R R') := by
      ext r
      change x1.1 (beta (algebraMap R B r)) = f (algebraMap R R' r)
      rw [beta.commutes r, IsScalarTower.algebraMap_apply R R' A]
      exact RingHom.congr_fun x1.2.1 (algebraMap R R' r)
    have hpsiK : K ^ m ≤ RingHom.ker psi := by
      rw [show RingHom.ker psi = (RingHom.ker x1.1).comap beta.toRingHom from rfl,
        ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      exact le_trans (Ideal.pow_right_mono hmapK m) hx1K
    obtain ⟨_, _, huniq⟩ := huniv_level m T f psi hpsi_alg hpsiK
    exact Subtype.ext
      ((huniq x1.1 ⟨hx1K, x1.2.1, rfl⟩).trans (huniq x2.1 ⟨hx2K, x2.2.1, hcomp.symm⟩).symm)
  · intro y
    obtain ⟨n, _, hn⟩ := nilpotent_pow_zero_of_fg hKfg y.1 y.2.2
    obtain ⟨phi, ⟨hKphi, hfphi, hbphi⟩, _⟩ := huniv_level n T f y.1 y.2.1 hn
    have hJnil : ∀ a ∈ J, IsNilpotent (phi a) := fun a ha =>
      ⟨N * n, by
        rw [← map_pow]
        exact hKphi (hJNn_le_KAn n (Ideal.pow_mem_pow ha (N * n)))⟩
    exact ⟨⟨phi, hfphi, hJnil⟩, Subtype.ext hbphi⟩

private lemma flatDescent_level_univ {R R' A B : Type u}
    [CommRing R] [CommRing R'] [Algebra R R'] [Module.FaithfullyFlat R R']
    [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]
    [CommRing B] [Algebra R B]
    {I : Ideal A} (d : FlatAlgDescent R R' (A ⧸ I))
    {K : Ideal B} (proj : B →ₐ[R] ↥d.invSubalg) (hsurj : Function.Surjective proj)
    (hker : RingHom.ker proj.toRingHom = K)
    (beta : B →ₐ[R] A) (hbeta : ∀ b, Ideal.Quotient.mk I (beta b) = (proj b).1)
    (T : Type u) [CommRing T] (f : R' →+* T) (psi : B →+* T)
    (hpsi_alg : psi.comp (algebraMap R B) = f.comp (algebraMap R R'))
    (hpsiK : K ≤ RingHom.ker psi) :
    ∃! phi : A →+* T,
      I ≤ RingHom.ker phi ∧ phi.comp (algebraMap R' A) = f ∧ phi.comp beta.toRingHom = psi := by
  have hbij := d.baseChangeMap_bijective
  let eBC : (↥d.invSubalg ⊗[R] R') ≃ₐ[R] (A ⧸ I) :=
    AlgEquiv.ofBijective d.baseChangeMap hbij
  have hpsi_ker : RingHom.ker proj.toRingHom ≤ RingHom.ker psi := by rwa [hker]
  have hbar_ex : ∃ psibar : ↥d.invSubalg →+* T, psibar.comp proj.toRingHom = psi := by
    let eqv := RingHom.quotientKerEquivOfSurjective (show Function.Surjective proj.toRingHom from hsurj)
    let lft := Ideal.Quotient.lift (RingHom.ker proj.toRingHom) psi hpsi_ker
    refine ⟨lft.comp eqv.symm.toRingHom, RingHom.ext fun b => ?_⟩
    change lft (eqv.symm (proj b)) = psi b
    have heq : eqv (Ideal.Quotient.mk _ b) = proj b := rfl
    rw [← heq, eqv.symm_apply_apply]; rfl
  obtain ⟨psibar, hpsibar⟩ := hbar_ex
  have hbar_r : ∀ r : R, psibar (algebraMap R ↥d.invSubalg r) = f (algebraMap R R' r) := fun r => by
    have hcomm : proj (algebraMap R B r) = algebraMap R ↥d.invSubalg r := proj.commutes r
    rw [← hcomm]; exact (RingHom.congr_fun hpsibar _).trans (RingHom.congr_fun hpsi_alg r)
  obtain ⟨g, hg⟩ := tensor_ringHom_lift (R := R) psibar f hbar_r
  let phibar : (A ⧸ I) →+* T := g.comp eBC.symm.toRingHom
  let phi : A →+* T := phibar.comp (Ideal.Quotient.mk I)
  have hphiI : I ≤ RingHom.ker phi := fun a ha => by
    change phibar (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hphi_f : phi.comp (algebraMap R' A) = f := by
    ext r'
    change g (eBC.symm (algebraMap R' (A ⧸ I) r')) = f r'
    have he : eBC (1 ⊗ₜ[R] r') = algebraMap R' (A ⧸ I) r' := by
      change (1 : A ⧸ I) * algebraMap R' (A ⧸ I) r' = _
      exact one_mul _
    rw [← he, eBC.symm_apply_apply, hg, map_one, one_mul]
  have hphi_b : phi.comp beta.toRingHom = psi := by
    ext b
    change g (eBC.symm (Ideal.Quotient.mk I (beta b))) = psi b
    have he : eBC (proj b ⊗ₜ[R] 1) = Ideal.Quotient.mk I (beta b) := by
      change (proj b).1 * algebraMap R' (A ⧸ I) 1 = Ideal.Quotient.mk I (beta b)
      rw [map_one, mul_one, hbeta b]
    rw [← he, eBC.symm_apply_apply, hg, map_one, mul_one]
    exact RingHom.congr_fun hpsibar b
  refine ⟨phi, ⟨hphiI, hphi_f, hphi_b⟩, fun phi' ⟨hI', hf', hb'⟩ => ?_⟩
  let phi'bar : (A ⧸ I) →+* T := Ideal.Quotient.lift I phi' hI'
  suffices hbar_eq : phi'bar = phibar by
    ext a; exact RingHom.congr_fun hbar_eq (Ideal.Quotient.mk I a)
  apply RingHom.ext; intro y
  obtain ⟨z, rfl⟩ := eBC.surjective y
  change phi'bar (eBC z) = g (eBC.symm (eBC z))
  rw [eBC.symm_apply_apply]
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | tmul c r' =>
    obtain ⟨b, rfl⟩ := hsurj c
    rw [hg]
    have he : eBC (proj b ⊗ₜ[R] r') =
        Ideal.Quotient.mk I (beta b) * Ideal.Quotient.mk I (algebraMap R' A r') := by
      rw [hbeta b]; rfl
    rw [he, map_mul]
    have h1 : phi'bar (Ideal.Quotient.mk I (beta b)) = psibar (proj b) :=
      (RingHom.congr_fun hb' b).trans (RingHom.congr_fun hpsibar b).symm
    have h2 : phi'bar (Ideal.Quotient.mk I (algebraMap R' A r')) = f r' :=
      RingHom.congr_fun hf' r'
    rw [h1, h2]

private lemma flat_ker_span_surj {R R' C1 C0 D1 D0 : Type u}
    [CommRing R] [CommRing R'] [Algebra R R'] [Module.FaithfullyFlat R R']
    [CommRing C1] [Algebra R C1] [CommRing C0] [Algebra R C0]
    [CommRing D1] [Algebra R D1] [CommRing D0] [Algebra R D0]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (trAlg : C1 →ₐ[R] C0) (facD : D1 →+* D0)
    (e1 : (C1 ⊗[R] R') ≃ₗ[R] D1) (e0 : (C0 ⊗[R] R') ≃ₗ[R] D0)
    (hcomm : ∀ (r' : R') (b : C1),
      facD (e1 (b ⊗ₜ[R] r')) = e0 ((trAlg b) ⊗ₜ[R] r'))
    (pC : ι → C1) (hpC : ∀ e, trAlg (pC e) = 0)
    (pD : ι → D1)
    (hmul1 : ∀ (e : ι) (r' : R') (b : C1), e1 ((b * pC e) ⊗ₜ[R] r') = e1 (b ⊗ₜ[R] r') * pD e)
    (hdker : ∀ d1 : D1, facD d1 = 0 → ∃ c : ι → D1, d1 = ∑ e, c e * pD e)
    (z : C1) (hz : trAlg z = 0) :
    ∃ c : ι → C1, z = ∑ e, c e * pC e := by
  let trLin : C1 →ₗ[R] C0 := trAlg.toLinearMap
  let kerMod := LinearMap.ker trLin
  let mu : (ι → C1) →ₗ[R] kerMod :=
    { toFun := fun c => ⟨∑ e, c e * pC e, by
        change trAlg (∑ e, c e * pC e) = 0
        rw [map_sum]; refine Finset.sum_eq_zero fun e _ => ?_
        rw [map_mul, hpC e, mul_zero]⟩
      map_add' := fun u v => Subtype.ext (by
        change (∑ e, (u e + v e) * pC e) = (∑ e, u e * pC e) + ∑ e, v e * pC e
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => add_mul (u e) (v e) (pC e))
      map_smul' := fun r0 u => Subtype.ext (by
        change (∑ e, (r0 • u e) * pC e) = r0 • ∑ e, u e * pC e
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun e _ => smul_mul_assoc r0 (u e) (pC e)) }
  suffices hmu : Function.Surjective mu by
    obtain ⟨c, hc⟩ := hmu ⟨z, hz⟩; exact ⟨c, (congr_arg Subtype.val hc).symm⟩
  rw [← Module.FaithfullyFlat.lTensor_surjective_iff_surjective R R' mu]
  intro w
  have hlinj : Function.Injective (LinearMap.lTensor R' kerMod.subtype) :=
    Module.Flat.lTensor_preserves_injective_linearMap kerMod.subtype Subtype.val_injective
  let y : R' ⊗[R] C1 := LinearMap.lTensor R' kerMod.subtype w
  let sw1 := TensorProduct.comm R R' C1
  let sw0 := TensorProduct.comm R R' C0
  have hfac_y : facD (e1 (sw1 y)) = 0 := by
    have htr0 : LinearMap.lTensor R' trLin y = 0 := by
      dsimp only [y]; rw [← LinearMap.lTensor_comp_apply,
        show trLin.comp kerMod.subtype = 0 from LinearMap.ext fun x => x.2,
        LinearMap.lTensor_zero, LinearMap.zero_apply]
    have hc : ∀ v : R' ⊗[R] C1, facD (e1 (sw1 v)) = e0 (sw0 (LinearMap.lTensor R' trLin v)) := by
      intro v; induction v using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul r' b => exact hcomm r' b
      | add u1 u2 hu1 hu2 => rw [map_add, map_add, map_add, map_add, map_add, map_add, hu1, hu2]
    rw [hc, htr0, map_zero, map_zero]
  obtain ⟨cd, hcd⟩ := hdker (e1 (sw1 y)) hfac_y
  let liftPi (e : ι) : R' ⊗[R] (ι → C1) :=
    LinearMap.lTensor R' (LinearMap.single R (fun _ : ι => C1) e) (sw1.symm (e1.symm (cd e)))
  refine ⟨∑ e, liftPi e, hlinj ?_⟩
  rw [← LinearMap.lTensor_comp_apply]
  apply sw1.injective; apply e1.injective
  rw [hcd, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hs : ∀ v : R' ⊗[R] C1,
      e1 (sw1 (LinearMap.lTensor R'
        ((kerMod.subtype.comp mu).comp (LinearMap.single R (fun _ : ι => C1) e)) v)) =
        e1 (sw1 v) * pD e := fun v => by
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_mul]
    | tmul r' b =>
      have hmu1 : (mu (Pi.single e b)).1 = b * pC e := by
        let sb : ι → C1 := Pi.single e b
        change (∑ e', sb e' * pC e') = b * pC e
        rw [Finset.sum_eq_single e]
        · dsimp only [sb]; rw [Pi.single_eq_same]
        · intro e' _ he'; dsimp only [sb]; rw [Pi.single_eq_of_ne he', zero_mul]
        · intro h; exact absurd (Finset.mem_univ e) h
      change e1 ((mu (Pi.single e b)).1 ⊗ₜ[R] r') = e1 (b ⊗ₜ[R] r') * pD e
      rw [hmu1]; exact hmul1 e r' b
    | add u1 u2 hu1 hu2 => rw [map_add, map_add, map_add, hu1, hu2, map_add, map_add, add_mul]
  dsimp only [liftPi]
  rw [← LinearMap.lTensor_comp_apply, hs, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private lemma spfDescent_invLim_ker {R R' A : Type u}
    [CommRing R] [CommRing R'] [Algebra R R'] [Module.FaithfullyFlat R R']
    [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]
    {r : ℕ} (a0 : Fin r → A)
    (ddK : ∀ n : ℕ, FlatAlgDescent R R' (A ⧸ (Ideal.span (Set.range a0)) ^ n))
    (trAlg : ∀ n : ℕ, ↥(ddK (n + 1)).invSubalg →ₐ[R] ↥(ddK n).invSubalg)
    (htrC_val : ∀ n (c : ↥(ddK (n + 1)).invSubalg),
      (trAlg n c).1 =
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n)) c.1)
    (gB : Fin r → InvLim (fun n => ↥(ddK n).invSubalg) (fun n => (trAlg n).toRingHom))
    (hgB_val : ∀ i n, (InvLim.proj n (gB i)).1 =
      Ideal.Quotient.mk ((Ideal.span (Set.range a0)) ^ n) (a0 i))
    (hK_van : ∀ n, (Ideal.span (Set.range gB)) ^ n ≤
      RingHom.ker (InvLim.proj (C := fun n => ↥(ddK n).invSubalg)
        (tr := fun n => (trAlg n).toRingHom) n))
    (d : ℕ) (z : ↥(ddK (d + 1)).invSubalg) (hz : (trAlg d).toRingHom z = 0) :
    ∃ c : (Fin d → Fin r) → ↥(ddK (d + 1)).invSubalg,
      z = ∑ e : Fin d → Fin r, c e * ∏ j : Fin d, InvLim.proj (d + 1) (gB (e j)) := by
  let KA : Ideal A := Ideal.span (Set.range a0)
  let e1 := LinearEquiv.ofBijective (ddK (d + 1)).baseChangeMap.toLinearMap
    (ddK (d + 1)).baseChangeMap_bijective
  let e0 := LinearEquiv.ofBijective (ddK d).baseChangeMap.toLinearMap
    (ddK d).baseChangeMap_bijective
  let pC (e : Fin d → Fin r) : ↥(ddK (d + 1)).invSubalg :=
    ∏ j : Fin d, InvLim.proj (d + 1) (gB (e j))
  let pD (e : Fin d → Fin r) : A ⧸ KA ^ (d + 1) :=
    ∏ j : Fin d, Ideal.Quotient.mk (KA ^ (d + 1)) (a0 (e j))
  have hpv : ∀ e, (pC e).1 = pD e := fun e => by
    change (ddK (d + 1)).invSubalg.val (∏ j, InvLim.proj (d + 1) (gB (e j))) = _
    rw [map_prod]; exact Finset.prod_congr rfl fun j _ => hgB_val (e j) (d + 1)
  have hpC : ∀ e, (trAlg d).toLinearMap (pC e) = 0 := fun e => by
    change (trAlg d).toRingHom (∏ j, InvLim.proj (d + 1) (gB (e j))) = 0
    rw [map_prod]
    have h1 : (∏ j, (trAlg d).toRingHom (InvLim.proj (d + 1) (gB (e j)))) =
        InvLim.proj d (∏ j, gB (e j)) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun j _ => InvLim.tr_proj d (gB (e j))
    rw [h1]; refine hK_van d ?_
    have : ∀ {m : ℕ} (f : Fin m → Fin r),
        (∏ j : Fin m, gB (f j)) ∈ (Ideal.span (Set.range gB)) ^ m := by
      intro m; induction m with
      | zero => intro _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | succ m ih =>
        intro f; rw [Fin.prod_univ_succ, pow_succ']
        exact Ideal.mul_mem_mul (Ideal.subset_span ⟨f 0, rfl⟩) (ih fun j => f j.succ)
    exact this e
  refine flat_ker_span_surj (R' := R') (trAlg d)
    (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ d))) e1 e0
    (fun r' b => by
      change Ideal.Quotient.factor _ (b.1 * algebraMap R' _ r') = (trAlg d b).1 * algebraMap R' _ r'
      rw [map_mul, htrC_val d b]; rfl)
    pC hpC pD
    (fun e r' b => by
      change (b * pC e).1 * algebraMap R' _ r' = (b.1 * algebraMap R' _ r') * pD e
      rw [MulMemClass.coe_mul, hpv e, mul_right_comm])
    (fun d1 hd1 => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d1
      obtain ⟨ca, rfl⟩ := fg_pow_span_surj a0 d (Ideal.Quotient.eq_zero_iff_mem.mp hd1)
      refine ⟨fun e => Ideal.Quotient.mk (KA ^ (d + 1)) (ca e), ?_⟩
      simp only [KA, pD, map_sum, map_mul, map_prod])
    z hz

private lemma fg_pow_theta_stab {R R' A : Type u}
    [CommRing R] [CommRing R'] [Algebra R R'] [CommRing A] [Algebra R A]
    {J : Ideal A} (theta : ∀ n : ℕ, A →+* ((A ⧸ J ^ n) ⊗[R] R'))
    {r : ℕ} (a0 : Fin r → A)
    (htheta_a0 : ∀ i n, theta n (a0 i) = Ideal.Quotient.mk (J ^ n) (a0 i) ⊗ₜ[R] 1)
    {N : ℕ} (hJNn : ∀ n, J ^ (N * n) ≤ (Ideal.span (Set.range a0)) ^ n)
    (n : ℕ) (a : A) (ha : a ∈ (Ideal.span (Set.range a0)) ^ n) :
    Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R (hJNn n)) (AlgHom.id R R')
      (theta (N * n) a) = 0 := by
  let KA : Ideal A := Ideal.span (Set.range a0)
  have hgen : ∀ i : Fin r,
      Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R (hJNn n)) (AlgHom.id R R')
        (theta (N * n) (a0 i)) = Ideal.Quotient.mk (KA ^ n) (a0 i) ⊗ₜ[R] 1 := fun i => by
    rw [htheta_a0 i (N * n)]; rfl
  obtain ⟨c, rfl⟩ := fg_pow_span_surj a0 n ha
  simp only [map_sum, map_mul, map_prod, hgen]
  refine Finset.sum_eq_zero fun e _ => ?_
  have hpmem : ∀ {d : ℕ} (f : Fin d → Fin r), (∏ j : Fin d, a0 (f j)) ∈ KA ^ d := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro f; rw [Fin.prod_univ_succ, pow_succ']
      exact Ideal.mul_mem_mul (Ideal.subset_span ⟨f 0, rfl⟩) (ih fun j => f j.succ)
  have hprod : ∀ {d : ℕ} (f : Fin d → Fin r),
      (∏ j : Fin d, (Ideal.Quotient.mk (KA ^ n) (a0 (f j)) ⊗ₜ[R] (1 : R'))) =
        Ideal.Quotient.mk (KA ^ n) (∏ j : Fin d, a0 (f j)) ⊗ₜ[R] 1 := by
    intro d; induction d with
    | zero => intro _; simp; rfl
    | succ d ih =>
      intro f; rw [Fin.prod_univ_succ, ih, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, ← map_mul, Fin.prod_univ_succ]
  rw [hprod e, Ideal.Quotient.eq_zero_iff_mem.mpr (hpmem e), TensorProduct.zero_tmul, mul_zero]

private lemma fg_pow_invLim_van {A : Type u} [CommRing A] {r : ℕ} (a0 : Fin r → A)
    {Csys : ℕ → Type u} [∀ n, CommRing (Csys n)]
    (trC : ∀ n, Csys (n + 1) →+* Csys n)
    (valC : ∀ n, Csys n →+* A ⧸ (Ideal.span (Set.range a0)) ^ n)
    (hval_inj : ∀ n, Function.Injective (valC n))
    (gB : Fin r → InvLim Csys trC)
    (hgB : ∀ i n, valC n (InvLim.proj n (gB i)) =
      Ideal.Quotient.mk ((Ideal.span (Set.range a0)) ^ n) (a0 i))
    (n : ℕ) :
    (Ideal.span (Set.range gB)) ^ n ≤ RingHom.ker (InvLim.proj (C := Csys) (tr := trC) n) := by
  intro x hx
  obtain ⟨c, rfl⟩ := fg_pow_span_surj gB n hx
  change InvLim.proj n _ = 0
  simp only [map_sum, map_mul, map_prod]
  refine Finset.sum_eq_zero fun e _ => ?_
  suffices hp : (∏ j : Fin n, InvLim.proj n (gB (e j))) = 0 by rw [hp, mul_zero]
  apply hval_inj n
  rw [map_zero, map_prod]
  simp only [hgB, ← map_prod]
  refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
  have hpmem : ∀ {d : ℕ} (f : Fin d → Fin r),
      (∏ j : Fin d, a0 (f j)) ∈ (Ideal.span (Set.range a0)) ^ d := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro f; rw [Fin.prod_univ_succ, pow_succ']
      exact Ideal.mul_mem_mul (Ideal.subset_span ⟨f 0, rfl⟩) (ih fun j => f j.succ)
  exact hpmem e

private lemma spfDescent_exch_inv {R R' A B : Type u}
    [CommRing R] [CommRing R'] [Algebra R R']
    [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]
    [CommRing B] [Algebra R B]
    {J : Ideal A} (hJfg : J.FG) (dd : SpfDescentDatum R R' A J)
    (theta : ∀ n : ℕ, A →+* ((A ⧸ J ^ n) ⊗[R] R'))
    (hexch_fac : ∀ {T : Type u} [CommRing T] (f1 f2 : R' →+* T)
      (h12 : f1.comp (algebraMap R R') = f2.comp (algebraMap R R'))
      (x : SpfHom J T f1) (n : ℕ) (g : ((A ⧸ J ^ n) ⊗[R] R') →+* T),
      (∀ a : A, g (Ideal.Quotient.mk (J ^ n) a ⊗ₜ[R] 1) = x.1 a) →
      (∀ r' : R', g (1 ⊗ₜ[R] r') = f2 r') →
      ∀ a : A, (dd.exch f1 f2 h12 x).1 a = g (theta n a))
    (beta : B →ₐ[R] A)
    (htheta_beta : ∀ (b : B) (n : ℕ),
      theta n (beta b) = Ideal.Quotient.mk (J ^ n) (beta b) ⊗ₜ[R] 1)
    (T : Type u) [CommRing T] (f1 f2 : R' →+* T)
    (h12 : f1.comp (algebraMap R R') = f2.comp (algebraMap R R'))
    (x : SpfHom J T f1) :
    (dd.exch f1 f2 h12 x).1.comp beta.toRingHom = x.1.comp beta.toRingHom := by
  obtain ⟨n, _, hxn⟩ := nilpotent_pow_zero_of_fg hJfg x.1 x.2.2
  let xbar : (A ⧸ J ^ n) →+* T := Ideal.Quotient.lift (J ^ n) x.1 hxn
  obtain ⟨g, hg⟩ := tensor_ringHom_lift (R := R) xbar f2 (fun r => by
    change x.1 (algebraMap R A r) = f2 (algebraMap R R' r)
    rw [IsScalarTower.algebraMap_apply R R' A,
      show x.1 (algebraMap R' A (algebraMap R R' r)) = f1 (algebraMap R R' r) from
        RingHom.congr_fun x.2.1 (algebraMap R R' r)]
    exact RingHom.congr_fun h12 r)
  have hfac := hexch_fac f1 f2 h12 x n g
    (fun a => by rw [hg, map_one, mul_one]; rfl)
    (fun r' => by rw [hg, map_one, one_mul])
  ext b
  change (dd.exch f1 f2 h12 x).1 (beta b) = x.1 (beta b)
  rw [hfac (beta b), htheta_beta b n, hg, map_one, mul_one]; rfl

private lemma spfDescent_theta_beta {R R' A : Type u}
    [CommRing R] [CommRing R'] [Algebra R R'] [CommRing A] [Algebra R A]
    {J KA : Ideal A} {N : ℕ} (hN1 : 1 ≤ N)
    (hJNn : ∀ n, J ^ (N * n) ≤ KA ^ n) (hKAn : ∀ n, KA ^ n ≤ J ^ n)
    (theta : ∀ n : ℕ, A →+* ((A ⧸ J ^ n) ⊗[R] R'))
    (htheta_pi : ∀ {n m : ℕ} (h : n ≤ m) (a : A),
      Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h))
        (AlgHom.id R R') (theta m a) = theta n a)
    (n : ℕ) (a : A)
    (hinv : Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R (hJNn n)) (AlgHom.id R R')
      (theta (N * n) a) = Ideal.Quotient.mk (KA ^ n) a ⊗ₜ[R] 1) :
    theta n a = Ideal.Quotient.mk (J ^ n) a ⊗ₜ[R] 1 := by
  let fac : ((A ⧸ KA ^ n) ⊗[R] R') →ₐ[R] ((A ⧸ J ^ n) ⊗[R] R') :=
    Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R (hKAn n)) (AlgHom.id R R')
  have h1 := congr_arg fac hinv
  have hle : n ≤ N * n := le_mul_of_one_le_left (Nat.zero_le n) hN1
  have h2 : ∀ w, fac (Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R (hJNn n))
      (AlgHom.id R R') w) =
      Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hle))
        (AlgHom.id R R') w := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul y _ => obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective y; rfl
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  rw [h2 _, htheta_pi hle a] at h1
  exact h1

private lemma spfDescent_tr_compat {R R' A : Type u}
    [CommRing R] [CommRing R'] [Algebra R R']
    [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]
    {J KA : Ideal A} {N : ℕ}
    (theta : ∀ n : ℕ, A →+* ((A ⧸ J ^ n) ⊗[R] R'))
    (htheta_pi : ∀ {n m : ℕ} (h : n ≤ m) (a : A),
      Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h))
        (AlgHom.id R R') (theta m a) = theta n a)
    (hJNn : ∀ n, J ^ (N * n) ≤ KA ^ n)
    (ddK : ∀ n : ℕ, FlatAlgDescent R R' (A ⧸ KA ^ n))
    (hddK : ∀ n a, (ddK n).theta (Ideal.Quotient.mk (KA ^ n) a) =
      Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R (hJNn n)) (AlgHom.id R R')
        (theta (N * n) a))
    (n : ℕ) (d : A ⧸ KA ^ (n + 1)) :
    (ddK n).theta (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (Nat.le_succ n)) d) =
      Algebra.TensorProduct.map
        (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (Nat.le_succ n)))
        (AlgHom.id R R') ((ddK (n + 1)).theta d) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
  change (ddK n).theta (Ideal.Quotient.mk (KA ^ n) a) = _
  rw [hddK n a, hddK (n + 1) a, ← htheta_pi (Nat.mul_le_mul_left N (Nat.le_succ n)) a]
  generalize theta (N * (n + 1)) a = w
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul y _ => obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective y; rfl
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

private lemma spfDescent_build_sys {R R' A : Type u}
    [CommRing R] [CommRing R'] [Algebra R R'] [Module.FaithfullyFlat R R']
    [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]
    {J : Ideal A}
    (theta : ∀ n : ℕ, A →+* ((A ⧸ J ^ n) ⊗[R] R'))
    (htheta_pi : ∀ {n m : ℕ} (h : n ≤ m) (a : A),
      Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h))
        (AlgHom.id R R') (theta m a) = theta n a)
    {N : ℕ}
    (hmkL : ∀ (L : Ideal A) (M : ℕ) (hML : J ^ M ≤ L),
      (∀ a ∈ L, Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R hML) (AlgHom.id R R')
        (theta M a) = 0) →
      ∃ d : FlatAlgDescent R R' (A ⧸ L), ∀ a : A,
        d.theta (Ideal.Quotient.mk L a) =
          Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R hML) (AlgHom.id R R') (theta M a))
    {r : ℕ} (a0 : Fin r → A)
    (htheta_a0 : ∀ i n, theta n (a0 i) = Ideal.Quotient.mk (J ^ n) (a0 i) ⊗ₜ[R] 1)
    (hJNn : ∀ n, J ^ (N * n) ≤ (Ideal.span (Set.range a0)) ^ n) :
    ∃ (ddK : ∀ n : ℕ, FlatAlgDescent R R' (A ⧸ (Ideal.span (Set.range a0)) ^ n))
      (trAlg : ∀ n : ℕ, ↥(ddK (n + 1)).invSubalg →ₐ[R] ↥(ddK n).invSubalg),
      (∀ n a, (ddK n).theta (Ideal.Quotient.mk ((Ideal.span (Set.range a0)) ^ n) a) =
        Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R (hJNn n)) (AlgHom.id R R')
          (theta (N * n) a)) ∧
      (∀ n (c : ↥(ddK (n + 1)).invSubalg),
        (trAlg n c).1 = Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n)) c.1) ∧
      (∀ n, Function.Surjective (trAlg n).toRingHom) ∧
      ∃ gB : Fin r → InvLim (fun n => ↥(ddK n).invSubalg) (fun n => (trAlg n).toRingHom),
        (∀ i n, (InvLim.proj n (gB i)).1 =
          Ideal.Quotient.mk ((Ideal.span (Set.range a0)) ^ n) (a0 i)) ∧
        (∀ n, RingHom.ker (InvLim.proj (C := fun n => ↥(ddK n).invSubalg)
          (tr := fun n => (trAlg n).toRingHom) n) = (Ideal.span (Set.range gB)) ^ n) ∧
        IsFGAdic (InvLim (fun n => ↥(ddK n).invSubalg) (fun n => (trAlg n).toRingHom))
          (Ideal.span (Set.range gB)) := by
  let KA : Ideal A := Ideal.span (Set.range a0)
  have hstab := fg_pow_theta_stab theta a0 htheta_a0 hJNn
  obtain ⟨ddK, hddK⟩ := Classical.axiomOfChoice fun n => hmkL (KA ^ n) (N * n) (hJNn n) (hstab n)
  have htrK := spfDescent_tr_compat theta htheta_pi hJNn ddK hddK
  obtain ⟨trAlg, htrAlg⟩ := Classical.axiomOfChoice fun n =>
    FlatAlgDescent.map_surjective (ddK (n + 1)) (ddK n)
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (Nat.le_succ n)))
      (fun y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨Ideal.Quotient.mk _ a, rfl⟩)
      (htrK n)
  have hgB_mem : ∀ i n, Ideal.Quotient.mk (KA ^ n) (a0 i) ∈ (ddK n).invSubalg := fun i n => by
    change (ddK n).theta _ = _; rw [hddK, htheta_a0]; rfl
  obtain ⟨gB, hgB⟩ := Classical.axiomOfChoice fun i : Fin r =>
    (⟨⟨fun n => ⟨Ideal.Quotient.mk (KA ^ n) (a0 i), hgB_mem i n⟩,
        fun n => Subtype.ext (by
          exact ((htrAlg n).1 ⟨Ideal.Quotient.mk (KA ^ (n + 1)) (a0 i),
            hgB_mem i (n + 1)⟩).trans rfl)⟩,
      fun _ => rfl⟩ :
      ∃ g : InvLim (fun n => ↥(ddK n).invSubalg) (fun n => (trAlg n).toRingHom),
        ∀ n, (InvLim.proj n g).1 = Ideal.Quotient.mk (KA ^ n) (a0 i))
  have hvan := fg_pow_invLim_van (Csys := fun n => ↥(ddK n).invSubalg) a0
    (fun n => (trAlg n).toRingHom) (fun n => (ddK n).invSubalg.val)
    (fun _ => Subtype.val_injective) gB hgB
  have hker := spfDescent_invLim_ker (R' := R') a0 ddK trAlg (fun n => (htrAlg n).1) gB hgB hvan
  have htel := @telescoping_invLim (fun n => ↥(ddK n).invSubalg) _
    (fun n => (trAlg n).toRingHom) (fun n => (htrAlg n).2) r gB hvan hker
  exact ⟨ddK, trAlg, hddK, fun n => (htrAlg n).1, fun n => (htrAlg n).2,
    gB, hgB, htel.1, htel.2⟩

private lemma spfDescent_from_gens {R R' A : Type u}
    [CommRing R] [CommRing R'] [Algebra R R'] [Module.FaithfullyFlat R R']
    [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]
    {J : Ideal A} (hJ : IsFGAdic A J) (dd : SpfDescentDatum R R' A J)
    (theta : ∀ n : ℕ, A →+* ((A ⧸ J ^ n) ⊗[R] R'))
    (htheta_pi : ∀ {n m : ℕ} (h : n ≤ m) (a : A),
      Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h))
        (AlgHom.id R R') (theta m a) = theta n a)
    (hexch_fac : ∀ {T : Type u} [CommRing T] (f1 f2 : R' →+* T)
      (h12 : f1.comp (algebraMap R R') = f2.comp (algebraMap R R'))
      (x : SpfHom J T f1) (n : ℕ) (g : ((A ⧸ J ^ n) ⊗[R] R') →+* T),
      (∀ a : A, g (Ideal.Quotient.mk (J ^ n) a ⊗ₜ[R] 1) = x.1 a) →
      (∀ r' : R', g (1 ⊗ₜ[R] r') = f2 r') →
      ∀ a : A, (dd.exch f1 f2 h12 x).1 a = g (theta n a))
    (Q1 : Ideal A) (hQ1_le_J : Q1 ≤ J)
    (N : ℕ) (hN1 : 1 ≤ N)
    (hmkL : ∀ (L : Ideal A) (M : ℕ) (hML : J ^ M ≤ L),
      (∀ a ∈ L, Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R hML) (AlgHom.id R R')
        (theta M a) = 0) →
      ∃ d : FlatAlgDescent R R' (A ⧸ L), ∀ a : A,
        d.theta (Ideal.Quotient.mk L a) =
          Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R hML) (AlgHom.id R R') (theta M a))
    (r : ℕ) (a0 : Fin r → A)
    (htheta_a0 : ∀ i n, theta n (a0 i) = Ideal.Quotient.mk (J ^ n) (a0 i) ⊗ₜ[R] 1)
    (hJN_le_KA : J ^ N ≤ Ideal.span (Set.range a0))
    (hKA_le_Q1 : Ideal.span (Set.range a0) ≤ Q1) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (K : Ideal B)
      (beta : B →ₐ[R] A),
      K.FG ∧
      (∃ hKJ : ∀ b ∈ K, beta b ∈ J,
        ∀ (T : Type u) [CommRing T] (f : R' →+* T),
          Function.Bijective (fun x : SpfHom J T f =>
            (⟨x.1.comp beta.toRingHom, by
                ext r0
                change x.1 (beta (algebraMap R B r0)) = f (algebraMap R R' r0)
                rw [beta.commutes r0, IsScalarTower.algebraMap_apply R R' A]
                exact RingHom.congr_fun x.2.1 (algebraMap R R' r0),
              fun b hb => x.2.2 (beta b) (hKJ b hb)⟩ :
              SpfHom K T (f.comp (algebraMap R R'))))) ∧
      (∀ (T : Type u) [CommRing T] (f1 f2 : R' →+* T)
        (h12 : f1.comp (algebraMap R R') = f2.comp (algebraMap R R'))
        (x : SpfHom J T f1),
        (dd.exch f1 f2 h12 x).1.comp beta.toRingHom = x.1.comp beta.toRingHom) := by
  let KA : Ideal A := Ideal.span (Set.range a0)
  have hKA_le_J : KA ≤ J := le_trans hKA_le_Q1 hQ1_le_J
  have hJNn_le_KAn : ∀ n, J ^ (N * n) ≤ KA ^ n := fun n => by
    rw [pow_mul]; exact Ideal.pow_right_mono hJN_le_KA n
  have hKAn_le_Jn : ∀ n, KA ^ n ≤ J ^ n := Ideal.pow_right_mono hKA_le_J
  obtain ⟨ddK, trAlg, hddK, htrC_val, htrC_surj, gB, hgB_val, hK_proj_ker, hK_adic⟩ :=
    spfDescent_build_sys theta htheta_pi hmkL a0 htheta_a0 hJNn_le_KAn
  let Csys (n : ℕ) : Type u := ↥(ddK n).invSubalg
  let trC (n : ℕ) : Csys (n + 1) →+* Csys n := (trAlg n).toRingHom
  let B : Type u := InvLim Csys trC
  let algB : Algebra R B := RingHom.toAlgebra (InvLim.lift (fun n => algebraMap R (Csys n))
    (fun n r => (trAlg n).commutes r))
  let K : Ideal B := Ideal.span (Set.range gB)
  obtain ⟨beta, hbeta_mk, hbeta_uniq⟩ := @invLim_lift_to_adic R A _ _ _ J hJ N hN1 (fun n => KA ^ n)
    (fun n => Ideal.pow_le_pow_right (Nat.le_succ n)) hKAn_le_Jn hJNn_le_KAn
    Csys _ _ (fun n => (ddK n).invSubalg.val) trC htrC_val algB (fun _ _ => rfl)
  have hbeta_gB : ∀ i, beta (gB i) = a0 i := fun i =>
    hbeta_uniq (gB i) (a0 i) fun n => (hgB_val i n).symm
  let _ : Algebra R B := algB
  have hmapK : K.map beta.toRingHom ≤ KA := by
    dsimp only [K]; rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    change beta (gB i) ∈ KA; rw [hbeta_gB]; exact Ideal.subset_span ⟨i, rfl⟩
  have hbeta_K_le_J : ∀ b ∈ K, beta b ∈ J :=
    fun b hb => hKA_le_J (hmapK (Ideal.mem_map_of_mem _ hb))
  have htheta_beta : ∀ (b : B) (n : ℕ),
      theta n (beta b) = Ideal.Quotient.mk (J ^ n) (beta b) ⊗ₜ[R] 1 := fun b n =>
    spfDescent_theta_beta hN1 hJNn_le_KAn hKAn_le_Jn theta htheta_pi n (beta b) (by
      rw [← hddK n (beta b), hbeta_mk b n]; exact (InvLim.proj n b).2)

  have huniv_level : ∀ (n : ℕ) (T : Type u) [CommRing T] (f : R' →+* T) (psi : B →+* T),
      psi.comp (algebraMap R B) = f.comp (algebraMap R R') →
      K ^ n ≤ RingHom.ker psi →
      ∃! phi : A →+* T,
        KA ^ n ≤ RingHom.ker phi ∧ phi.comp (algebraMap R' A) = f ∧
          phi.comp beta.toRingHom = psi := fun n T _ f psi h1 h2 =>
    flatDescent_level_univ (ddK n)
      { toRingHom := InvLim.proj (C := Csys) (tr := trC) n, commutes' := fun _ => rfl }
      (InvLim.proj_surjective htrC_surj n) (hK_proj_ker n) beta (fun b => hbeta_mk b n)
      T f psi h1 h2
  refine ⟨B, inferInstance, algB, K, beta, hK_adic.fg,
    ⟨hbeta_K_le_J, fun T _ f =>
      spfDescent_bij hJ hJNn_le_KAn hKAn_le_Jn hK_adic.fg beta hmapK hbeta_K_le_J
        huniv_level T f⟩, ?_⟩
  exact spfDescent_exch_inv hJ.fg dd theta hexch_fac beta htheta_beta

private lemma spfDescent_mkDescent {R R' A : Type u}
    [CommRing R] [CommRing R'] [Algebra R R']
    [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]
    {J : Ideal A} (dd : SpfDescentDatum R R' A J)
    (theta : ∀ n : ℕ, A →+* ((A ⧸ J ^ n) ⊗[R] R'))
    (htheta_alg : ∀ (n : ℕ) (r : R), theta n (algebraMap R A r) = algebraMap R _ r)
    (htheta_r' : ∀ (n : ℕ) (r' : R'), theta n (algebraMap R' A r') = 1 ⊗ₜ[R] r')
    (htheta_counit : ∀ (n : ℕ) (a : A),
      Algebra.TensorProduct.lift (AlgHom.id R (A ⧸ J ^ n))
        ((Algebra.ofId R' (A ⧸ J ^ n)).restrictScalars R) (fun _ _ => Commute.all _ _)
        (theta n a) = Ideal.Quotient.mk (J ^ n) a)
    (hexch_fac : ∀ {T : Type u} [CommRing T] (f1 f2 : R' →+* T)
      (h12 : f1.comp (algebraMap R R') = f2.comp (algebraMap R R'))
      (x : SpfHom J T f1) (n : ℕ) (g : ((A ⧸ J ^ n) ⊗[R] R') →+* T),
      (∀ a : A, g (Ideal.Quotient.mk (J ^ n) a ⊗ₜ[R] 1) = x.1 a) →
      (∀ r' : R', g (1 ⊗ₜ[R] r') = f2 r') →
      ∀ a : A, (dd.exch f1 f2 h12 x).1 a = g (theta n a))
    (canPt : ∀ n : ℕ, SpfHom J ((A ⧸ J ^ n) ⊗[R] R')
      (((Algebra.TensorProduct.includeLeft : (A ⧸ J ^ n) →ₐ[R] (A ⧸ J ^ n) ⊗[R] R').toRingHom.comp
        (Ideal.Quotient.mk (J ^ n))).comp (algebraMap R' A)))
    (hcan : ∀ n b, (canPt n).1 b = Ideal.Quotient.mk (J ^ n) b ⊗ₜ[R] 1)
    (L : Ideal A) (M : ℕ) (hML : J ^ M ≤ L)
    (hstab : ∀ a ∈ L, Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R hML) (AlgHom.id R R')
      (theta M a) = 0) :
    ∃ (d : FlatAlgDescent R R' (A ⧸ L)),
      ∀ a : A, d.theta (Ideal.Quotient.mk L a) =
        Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R hML) (AlgHom.id R R') (theta M a) := by
  let incL (I : Ideal A) : (A ⧸ I) →ₐ[R] ((A ⧸ I) ⊗[R] R') := Algebra.TensorProduct.includeLeft
  let incR (I : Ideal A) : R' →ₐ[R] ((A ⧸ I) ⊗[R] R') := Algebra.TensorProduct.includeRight
  let projId : ∀ {I1 I2 : Ideal A}, I1 ≤ I2 → ((A ⧸ I1) ⊗[R] R') →ₐ[R] ((A ⧸ I2) ⊗[R] R') :=
    fun h => Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R h) (AlgHom.id R R')
  let mulL (I : Ideal A) : ((A ⧸ I) ⊗[R] R') →ₐ[R] (A ⧸ I) :=
    Algebra.TensorProduct.lift (AlgHom.id R (A ⧸ I))
      ((Algebra.ofId R' (A ⧸ I)).restrictScalars R) (fun _ _ => Commute.all _ _)
  have hf12J : ∀ n : ℕ,
      (((incL (J ^ n)).toRingHom.comp (Ideal.Quotient.mk (J ^ n))).comp (algebraMap R' A)).comp
        (algebraMap R R') = (incR (J ^ n)).toRingHom.comp (algebraMap R R') := by
    intro n; ext r
    change Ideal.Quotient.mk (J ^ n) (algebraMap R' A (algebraMap R R' r)) ⊗ₜ[R] (1 : R') =
      1 ⊗ₜ[R] algebraMap R R' r
    rw [← IsScalarTower.algebraMap_apply R R' A]
    exact ((incL (J ^ n)).commutes r).trans ((incR (J ^ n)).commutes r).symm
  let thetaL : (A ⧸ L) →ₐ[R] ((A ⧸ L) ⊗[R] R') :=
    Ideal.Quotient.liftₐ L
      { toRingHom := (projId hML).toRingHom.comp (theta M)
        commutes' := fun r => by
          change projId hML (theta M (algebraMap R A r)) = algebraMap R _ r
          rw [htheta_alg M r, AlgHom.commutes] }
      hstab
  have hmk : ∀ a, thetaL (Ideal.Quotient.mk L a) = projId hML (theta M a) := fun _ => rfl
  have hsmul : ∀ (r' : R') (d : A ⧸ L), thetaL (r' • d) = (1 ⊗ₜ[R] r') * thetaL d := by
    intro r' d
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    have hs : r' • Ideal.Quotient.mk L a = Ideal.Quotient.mk L (algebraMap R' A r' * a) := by
      rw [Algebra.smul_def, map_mul]; rfl
    rw [hs, hmk, hmk, map_mul, map_mul, htheta_r' M r']
    rfl
  have hcounit : ∀ d : A ⧸ L, mulL L (thetaL d) = d := by
    intro d
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [hmk]
    have hfac : ∀ w, mulL L (projId hML w) = Ideal.Quotient.factor hML (mulL (J ^ M) w) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul y r' =>
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk L b * algebraMap R' (A ⧸ L) r' =
          Ideal.Quotient.factor hML (Ideal.Quotient.mk (J ^ M) b * algebraMap R' (A ⧸ J ^ M) r')
        rw [map_mul]; rfl
      | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    rw [hfac, htheta_counit M a]; rfl
  have hcocycle : ∀ d : A ⧸ L,
      LinearMap.rTensor R' thetaL.toLinearMap (thetaL d) =
        LinearMap.rTensor R' (incL L).toLinearMap (thetaL d) := by
    intro d
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [hmk]
    let jL : ((A ⧸ L) ⊗[R] R') →ₐ[R] ((A ⧸ L) ⊗[R] R') ⊗[R] R' := Algebra.TensorProduct.includeLeft
    let jR : R' →ₐ[R] ((A ⧸ L) ⊗[R] R') ⊗[R] R' := Algebra.TensorProduct.includeRight
    let i1 := jL.toRingHom.comp ((incL L).toRingHom.comp (algebraMap R' (A ⧸ L)))
    let i2 := jL.toRingHom.comp (incR L).toRingHom
    let i3 := jR.toRingHom
    have h12 : i1.comp (algebraMap R R') = i2.comp (algebraMap R R') := by
      ext r
      have hs : algebraMap R' (A ⧸ L) (algebraMap R R' r) = algebraMap R (A ⧸ L) r :=
        (IsScalarTower.algebraMap_apply R R' (A ⧸ L) r).symm
      change jL (algebraMap R' (A ⧸ L) (algebraMap R R' r) ⊗ₜ[R] 1) =
        jL (1 ⊗ₜ[R] algebraMap R R' r)
      rw [hs]
      exact congr_arg jL (((incL L).commutes r).trans ((incR L).commutes r).symm)
    have h23 : i2.comp (algebraMap R R') = i3.comp (algebraMap R R') := by
      ext r; change jL (incR _ (algebraMap R R' r)) = jR (algebraMap R R' r); rw [AlgHom.commutes, jL.commutes]; exact (jR.commutes r).symm
    let g12 : ((A ⧸ J ^ M) ⊗[R] R') →ₐ[R] ((A ⧸ L) ⊗[R] R') ⊗[R] R' := jL.comp (projId hML)
    let g13 : ((A ⧸ J ^ M) ⊗[R] R') →ₐ[R] ((A ⧸ L) ⊗[R] R') ⊗[R] R' :=
      (Algebra.TensorProduct.map (incL L) (AlgHom.id R R')).comp (projId hML)
    let g23 : ((A ⧸ J ^ M) ⊗[R] R') →ₐ[R] ((A ⧸ L) ⊗[R] R') ⊗[R] R' :=
      (Algebra.TensorProduct.map thetaL (AlgHom.id R R')).comp (projId hML)
    let g12r : ((A ⧸ J ^ M) ⊗[R] R') →+* ((A ⧸ L) ⊗[R] R') ⊗[R] R' :=
      { toFun := g12.toFun, map_one' := g12.map_one', map_mul' := g12.map_mul',
        map_zero' := g12.map_zero', map_add' := g12.map_add' }
    let g13r : ((A ⧸ J ^ M) ⊗[R] R') →+* ((A ⧸ L) ⊗[R] R') ⊗[R] R' :=
      { toFun := g13.toFun, map_one' := g13.map_one', map_mul' := g13.map_mul',
        map_zero' := g13.map_zero', map_add' := g13.map_add' }
    let g23r : ((A ⧸ J ^ M) ⊗[R] R') →+* ((A ⧸ L) ⊗[R] R') ⊗[R] R' :=
      { toFun := g23.toFun, map_one' := g23.map_one', map_mul' := g23.map_mul',
        map_zero' := g23.map_zero', map_add' := g23.map_add' }
    let i1r : R' →+* ((A ⧸ L) ⊗[R] R') ⊗[R] R' :=
      { toFun := i1.toFun, map_one' := i1.map_one', map_mul' := i1.map_mul',
        map_zero' := i1.map_zero', map_add' := i1.map_add' }
    let i2r : R' →+* ((A ⧸ L) ⊗[R] R') ⊗[R] R' :=
      { toFun := i2.toFun, map_one' := i2.map_one', map_mul' := i2.map_mul',
        map_zero' := i2.map_zero', map_add' := i2.map_add' }
    let i3r : R' →+* ((A ⧸ L) ⊗[R] R') ⊗[R] R' :=
      { toFun := i3.toFun, map_one' := i3.map_one', map_mul' := i3.map_mul',
        map_zero' := i3.map_zero', map_add' := i3.map_add' }
    have h12r : i1r.comp (algebraMap R R') = i2r.comp (algebraMap R R') := by
      ext r; exact RingHom.congr_fun h12 r
    have h23r : i2r.comp (algebraMap R R') = i3r.comp (algebraMap R R') := by
      ext r; exact RingHom.congr_fun h23 r
    let pt1 : SpfHom J (((A ⧸ L) ⊗[R] R') ⊗[R] R') i1r :=
      ⟨g12r.comp (canPt M).1, by
          ext r'
          change g12 ((canPt M).1 (algebraMap R' A r')) = i1 r'
          rw [hcan M]; rfl,
        fun b hb => ((canPt M).2.2 b hb).map g12r⟩
    have hex12 : ∀ b, (dd.exch i1r i2r h12r pt1).1 b = g12r (theta M b) := fun b =>
      @hexch_fac (((A ⧸ L) ⊗[R] R') ⊗[R] R') Algebra.TensorProduct.instCommRing
        i1r i2r h12r pt1 M g12r (fun c => (congr_arg g12r (hcan M c)).symm) (fun _ => rfl) b
    have hex13 : ∀ b, (dd.exch i1r i3r (h12r.trans h23r) pt1).1 b = g13r (theta M b) := fun b =>
      @hexch_fac (((A ⧸ L) ⊗[R] R') ⊗[R] R') Algebra.TensorProduct.instCommRing
        i1r i3r (h12r.trans h23r) pt1 M g13r
        (fun c => by change g13 _ = g12 ((canPt M).1 c); rw [hcan M c]; rfl) (fun _ => rfl) b
    let pt2 : SpfHom J (((A ⧸ L) ⊗[R] R') ⊗[R] R') i2r :=
      @SpfDescentDatum.exch R R' A _ _ _ _ _ _ _ J dd
        (((A ⧸ L) ⊗[R] R') ⊗[R] R') Algebra.TensorProduct.instCommRing i1r i2r h12r pt1
    have hex23 : ∀ b, (@SpfDescentDatum.exch R R' A _ _ _ _ _ _ _ J dd
        (((A ⧸ L) ⊗[R] R') ⊗[R] R') Algebra.TensorProduct.instCommRing i2r i3r h23r pt2).1 b =
        g23r (theta M b) :=
      fun b => @hexch_fac (((A ⧸ L) ⊗[R] R') ⊗[R] R') Algebra.TensorProduct.instCommRing
        i2r i3r h23r pt2 M g23r
        (fun c => (by
          change thetaL (Ideal.Quotient.mk L c) ⊗ₜ[R] 1 = jL (projId hML (theta M c)); rfl :
          g23r (Ideal.Quotient.mk (J ^ M) c ⊗ₜ[R] 1) = g12r (theta M c)).trans (hex12 c).symm)
        (fun r' => by change thetaL 1 ⊗ₜ[R] r' = 1 ⊗ₜ[R] r'; rw [map_one]) b
    have htr := RingHom.congr_fun (congr_arg Subtype.val
      (@SpfDescentDatum.exch_trans R R' A _ _ _ _ _ _ _ J dd
        (((A ⧸ L) ⊗[R] R') ⊗[R] R') Algebra.TensorProduct.instCommRing
        i1r i2r i3r h12r h23r pt1)) a
    exact (hex23 a).symm.trans (htr.trans (hex13 a))
  exact ⟨⟨thetaL, hsmul, hcounit, hcocycle⟩, hmk⟩

private lemma spfDescent_q_stab {R R' A : Type u}
    [CommRing R] [CommRing R'] [Algebra R R'] [Module.FaithfullyFlat R R']
    [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]
    {J : Ideal A} (dd : SpfDescentDatum R R' A J)
    (theta : ∀ n : ℕ, A →+* ((A ⧸ J ^ n) ⊗[R] R'))
    (htheta_alg : ∀ (n : ℕ) (r : R), theta n (algebraMap R A r) = algebraMap R _ r)
    (hexch_fac : ∀ {T : Type u} [CommRing T] (f1 f2 : R' →+* T)
      (h12 : f1.comp (algebraMap R R') = f2.comp (algebraMap R R'))
      (x : SpfHom J T f1) (n : ℕ) (g : ((A ⧸ J ^ n) ⊗[R] R') →+* T),
      (∀ a : A, g (Ideal.Quotient.mk (J ^ n) a ⊗ₜ[R] 1) = x.1 a) →
      (∀ r' : R', g (1 ⊗ₜ[R] r') = f2 r') →
      ∀ a : A, (dd.exch f1 f2 h12 x).1 a = g (theta n a))
    (canPt : ∀ n : ℕ, SpfHom J ((A ⧸ J ^ n) ⊗[R] R')
      (((Algebra.TensorProduct.includeLeft : (A ⧸ J ^ n) →ₐ[R] (A ⧸ J ^ n) ⊗[R] R').toRingHom.comp
        (Ideal.Quotient.mk (J ^ n))).comp (algebraMap R' A)))
    (hcan : ∀ n b, (canPt n).1 b = Ideal.Quotient.mk (J ^ n) b ⊗ₜ[R] 1)
    (n M : ℕ) (hML : J ^ M ≤ RingHom.ker (theta n))
    (a : A) (ha : a ∈ RingHom.ker (theta n)) :
    Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R hML) (AlgHom.id R R') (theta M a) = 0 := by
  let Qn : Ideal A := RingHom.ker (theta n)
  let incL : (A ⧸ J ^ n) →ₐ[R] ((A ⧸ J ^ n) ⊗[R] R') := Algebra.TensorProduct.includeLeft
  let incR : R' →ₐ[R] ((A ⧸ J ^ n) ⊗[R] R') := Algebra.TensorProduct.includeRight
  let thetaAlg : A →ₐ[R] ((A ⧸ J ^ n) ⊗[R] R') :=
    { toRingHom := theta n, commutes' := htheta_alg n }
  let thetaBar : (A ⧸ Qn) →ₗ[R] ((A ⧸ J ^ n) ⊗[R] R') :=
    (Ideal.Quotient.liftₐ Qn thetaAlg (fun _ hx => hx)).toLinearMap
  have htb_inj : Function.Injective thetaBar := fun x y hxy => by
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    change theta n (u - v) = 0
    rw [map_sub, sub_eq_zero]; exact hxy
  apply Module.Flat.rTensor_preserves_injective_linearMap thetaBar htb_inj
  rw [map_zero]
  let T3 := ((A ⧸ J ^ n) ⊗[R] R') ⊗[R] R'
  let jL : ((A ⧸ J ^ n) ⊗[R] R') →ₐ[R] T3 := Algebra.TensorProduct.includeLeft
  let jR : R' →ₐ[R] T3 := Algebra.TensorProduct.includeRight
  let jLr : ((A ⧸ J ^ n) ⊗[R] R') →+* T3 :=
    { toFun := jL.toFun, map_one' := jL.map_one', map_mul' := jL.map_mul',
      map_zero' := jL.map_zero', map_add' := jL.map_add' }
  let i1r : R' →+* T3 := (jLr.comp (canPt n).1).comp (algebraMap R' A)
  let i2r : R' →+* T3 := jLr.comp incR.toRingHom
  let i3r : R' →+* T3 :=
    { toFun := jR.toFun, map_one' := jR.map_one', map_mul' := jR.map_mul',
      map_zero' := jR.map_zero', map_add' := jR.map_add' }
  have h12r : i1r.comp (algebraMap R R') = i2r.comp (algebraMap R R') := by
    ext r
    change jL ((canPt n).1 (algebraMap R' A (algebraMap R R' r))) = jL (incR (algebraMap R R' r))
    rw [hcan n, ← IsScalarTower.algebraMap_apply R R' A]
    exact congr_arg jL ((incL.commutes r).trans (incR.commutes r).symm)
  have h23r : i2r.comp (algebraMap R R') = i3r.comp (algebraMap R R') := by
    ext r
    change jL (incR (algebraMap R R' r)) = jR (algebraMap R R' r)
    rw [incR.commutes, jL.commutes]; exact (jR.commutes r).symm
  let pt1 : SpfHom J T3 i1r :=
    ⟨jLr.comp (canPt n).1, rfl, fun b hb => ((canPt n).2.2 b hb).map jLr⟩
  have hex12 : ∀ b, (@SpfDescentDatum.exch R R' A _ _ _ _ _ _ _ J dd
      T3 Algebra.TensorProduct.instCommRing i1r i2r h12r pt1).1 b = jLr (theta n b) :=
    fun b => @hexch_fac T3 Algebra.TensorProduct.instCommRing i1r i2r h12r pt1 n jLr
      (fun c => (congr_arg jLr (hcan n c)).symm) (fun _ => rfl) b
  let g13 : ((A ⧸ J ^ n) ⊗[R] R') →ₐ[R] T3 := Algebra.TensorProduct.map incL (AlgHom.id R R')
  let g13r : ((A ⧸ J ^ n) ⊗[R] R') →+* T3 :=
    { toFun := g13.toFun, map_one' := g13.map_one', map_mul' := g13.map_mul',
      map_zero' := g13.map_zero', map_add' := g13.map_add' }
  have hex13 : ∀ b, (@SpfDescentDatum.exch R R' A _ _ _ _ _ _ _ J dd
      T3 Algebra.TensorProduct.instCommRing i1r i3r (h12r.trans h23r) pt1).1 b = g13r (theta n b) :=
    fun b => @hexch_fac T3 Algebra.TensorProduct.instCommRing i1r i3r (h12r.trans h23r) pt1 n g13r
      (fun c => by change g13 _ = jL ((canPt n).1 c); rw [hcan n c]; rfl) (fun _ => rfl) b
  let thetaMAlg : (A ⧸ J ^ M) →ₐ[R] ((A ⧸ J ^ n) ⊗[R] R') :=
    Ideal.Quotient.liftₐ (J ^ M) thetaAlg hML
  let g23 : ((A ⧸ J ^ M) ⊗[R] R') →ₐ[R] T3 := Algebra.TensorProduct.map thetaMAlg (AlgHom.id R R')
  let g23r : ((A ⧸ J ^ M) ⊗[R] R') →+* T3 :=
    { toFun := g23.toFun, map_one' := g23.map_one', map_mul' := g23.map_mul',
      map_zero' := g23.map_zero', map_add' := g23.map_add' }
  let pt2 : SpfHom J T3 i2r := @SpfDescentDatum.exch R R' A _ _ _ _ _ _ _ J dd
    T3 Algebra.TensorProduct.instCommRing i1r i2r h12r pt1
  have hex23 : ∀ b, (@SpfDescentDatum.exch R R' A _ _ _ _ _ _ _ J dd
      T3 Algebra.TensorProduct.instCommRing i2r i3r h23r pt2).1 b = g23r (theta M b) :=
    fun b => @hexch_fac T3 Algebra.TensorProduct.instCommRing i2r i3r h23r pt2 M g23r
      (fun c => (hex12 c).symm)
      (fun r' => by change thetaMAlg 1 ⊗ₜ[R] r' = 1 ⊗ₜ[R] r'; rw [map_one]) b
  have htr := RingHom.congr_fun (congr_arg Subtype.val
    (@SpfDescentDatum.exch_trans R R' A _ _ _ _ _ _ _ J dd
      T3 Algebra.TensorProduct.instCommRing i1r i2r i3r h12r h23r pt1)) a
  have h23_13 : g23 (theta M a) = g13 (theta n a) :=
    (hex23 a).symm.trans (htr.trans (hex13 a))
  have hfact : ∀ w : (A ⧸ J ^ M) ⊗[R] R',
      LinearMap.rTensor R' thetaBar
        (Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R hML) (AlgHom.id R R') w) = g23 w :=
    fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul y r' => obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y; rfl
      | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]
  rw [hfact, h23_13, show theta n a = 0 from ha, map_zero]

private lemma spfDescent_effective {R R' A : Type u}
    [CommRing R] [CommRing R'] [Algebra R R'] [Module.FaithfullyFlat R R']
    [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]
    {J : Ideal A} (hJ : IsFGAdic A J) (dd : SpfDescentDatum R R' A J) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (K : Ideal B)
      (beta : B →ₐ[R] A),
      K.FG ∧
      (∃ hKJ : ∀ b ∈ K, beta b ∈ J,
        ∀ (T : Type u) [CommRing T] (f : R' →+* T),
          Function.Bijective (fun x : SpfHom J T f =>
            (⟨x.1.comp beta.toRingHom, by
                ext r
                change x.1 (beta (algebraMap R B r)) = f (algebraMap R R' r)
                rw [beta.commutes r, IsScalarTower.algebraMap_apply R R' A]
                exact RingHom.congr_fun x.2.1 (algebraMap R R' r),
              fun b hb => x.2.2 (beta b) (hKJ b hb)⟩ :
              SpfHom K T (f.comp (algebraMap R R'))))) ∧
      (∀ (T : Type u) [CommRing T] (f1 f2 : R' →+* T)
        (h12 : f1.comp (algebraMap R R') = f2.comp (algebraMap R R'))
        (x : SpfHom J T f1),
        (dd.exch f1 f2 h12 x).1.comp beta.toRingHom = x.1.comp beta.toRingHom) := by
  classical
  let qJ (n : ℕ) : A →ₐ[R] A ⧸ J ^ n := Ideal.Quotient.mkₐ R (J ^ n)
  let incL (L : Ideal A) : (A ⧸ L) →ₐ[R] (A ⧸ L) ⊗[R] R' :=
    Algebra.TensorProduct.includeLeft
  let incR (L : Ideal A) : R' →ₐ[R] (A ⧸ L) ⊗[R] R' :=
    Algebra.TensorProduct.includeRight
  let f1J (n : ℕ) : R' →+* (A ⧸ J ^ n) ⊗[R] R' :=
    (incL (J ^ n)).toRingHom.comp (algebraMap R' (A ⧸ J ^ n))
  let f2J (n : ℕ) : R' →+* (A ⧸ J ^ n) ⊗[R] R' := (incR (J ^ n)).toRingHom
  have hf12J : ∀ n, (f1J n).comp (algebraMap R R') = (f2J n).comp (algebraMap R R') := fun n => by
    ext r
    change Ideal.Quotient.mk (J ^ n) (algebraMap R' A (algebraMap R R' r)) ⊗ₜ[R] (1 : R') =
      (1 : A ⧸ J ^ n) ⊗ₜ[R] algebraMap R R' r
    rw [← IsScalarTower.algebraMap_apply R R' A]
    exact ((incL (J ^ n)).commutes r).trans ((incR (J ^ n)).commutes r).symm
  let canPt (n : ℕ) : SpfHom J ((A ⧸ J ^ n) ⊗[R] R') (f1J n) :=
    ⟨((incL (J ^ n)).comp (qJ n)).toRingHom,
      by ext r'; rfl,
      fun a ha => ⟨n, by
        change (Ideal.Quotient.mk (J ^ n) a ⊗ₜ[R] (1 : R')) ^ n = 0
        rw [Algebra.TensorProduct.tmul_pow, one_pow, ← map_pow,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n),
          TensorProduct.zero_tmul]⟩⟩
  let thetaPt (n : ℕ) : SpfHom J ((A ⧸ J ^ n) ⊗[R] R') (f2J n) :=
    dd.exch (f1J n) (f2J n) (hf12J n) (canPt n)
  let theta (n : ℕ) : A →+* (A ⧸ J ^ n) ⊗[R] R' := (thetaPt n).1
  have htheta_f2 : ∀ n r', theta n (algebraMap R' A r') = 1 ⊗ₜ[R] r' := fun n r' =>
    RingHom.congr_fun (thetaPt n).2.1 r'
  have htheta_alg : ∀ n r, theta n (algebraMap R A r) = algebraMap R _ r := fun n r => by
    rw [IsScalarTower.algebraMap_apply R R' A, htheta_f2]
    exact (incR (J ^ n)).commutes r
  have hexch_fac : ∀ {T : Type u} [CommRing T] (f1 f2 : R' →+* T)
      (h12 : f1.comp (algebraMap R R') = f2.comp (algebraMap R R'))
      (x : SpfHom J T f1) (n : ℕ) (g : ((A ⧸ J ^ n) ⊗[R] R') →+* T),
      (∀ a, g (Ideal.Quotient.mk (J ^ n) a ⊗ₜ[R] 1) = x.1 a) →
      (∀ r', g (1 ⊗ₜ[R] r') = f2 r') →
      ∀ a, (dd.exch f1 f2 h12 x).1 a = g (theta n a) := by
    intro T _ f1 f2 h12 x n g hg1 hg2
    have hgf1 : g.comp (f1J n) = f1 := by
      ext r'
      change g (Ideal.Quotient.mk (J ^ n) (algebraMap R' A r') ⊗ₜ[R] 1) = f1 r'
      rw [hg1]; exact RingHom.congr_fun x.2.1 r'
    have hgf2 : g.comp (f2J n) = f2 := by ext r'; exact hg2 r'
    have hnat := dd.exch_nat' (hf12J n) g hgf1 hgf2 (canPt n)
    have hval : (SpfHom.map J g hgf1 (canPt n)).1 = x.1 := by ext a; exact hg1 a
    exact fun a => RingHom.congr_fun ((dd.exch_val_congr h12 hval).symm.trans hnat) a
  let piJ {n m : ℕ} (h : n ≤ m) : ((A ⧸ J ^ m) ⊗[R] R') →ₐ[R] ((A ⧸ J ^ n) ⊗[R] R') :=
    Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h)) (AlgHom.id R R')
  have htheta_pi : ∀ {n m : ℕ} (h : n ≤ m) (a : A), piJ h (theta m a) = theta n a := by
    intro n m h a
    have heq := hexch_fac (f1J n) (f2J n) (hf12J n) (canPt n) m (piJ h).toRingHom (fun _ => rfl) (fun _ => rfl)
    exact (heq a).symm
  let mulL (L : Ideal A) : ((A ⧸ L) ⊗[R] R') →ₐ[R] (A ⧸ L) :=
    Algebra.TensorProduct.lift (AlgHom.id R _) (IsScalarTower.toAlgHom R R' (A ⧸ L))
      (fun _ _ => Commute.all _ _)
  have htheta_counit : ∀ n a, mulL (J ^ n) (theta n a) = qJ n a := by
    intro n a
    let g := (mulL (J ^ n)).toRingHom
    let f0 : R' →+* A ⧸ J ^ n := algebraMap R' (A ⧸ J ^ n)
    have h1 : g.comp (f1J n) = f0 := by
      ext r'; change (f0 r') * (algebraMap R' (A ⧸ J ^ n) 1) = f0 r'; rw [map_one, mul_one]
    have h2 : g.comp (f2J n) = f0 := by
      ext r'; change (1 : A ⧸ J ^ n) * f0 r' = f0 r'; rw [one_mul]
    have hnat := dd.exch_nat' (hf12J n) g h1 h2 (canPt n)
    have hrefl := dd.exch_eq_val (rfl : f0 = f0) (SpfHom.map J g h1 (canPt n))
    have hres := RingHom.congr_fun (hnat.symm.trans hrefl) a
    change mulL (J ^ n) (theta n a) = qJ n a * algebraMap R' (A ⧸ J ^ n) 1 at hres
    rwa [map_one, mul_one] at hres
  obtain ⟨N, hN1, hJN1⟩ := nilpotent_pow_zero_of_fg hJ.fg (theta 1) (thetaPt 1).2.2
  let Q (n : ℕ) : Ideal A := RingHom.ker (theta n)
  have hQ0 : Q 0 = ⊤ := by
    rw [eq_top_iff]
    intro a _
    change theta 0 a = 0
    have _ : Subsingleton (A ⧸ J ^ 0) := by
      exact Ideal.Quotient.subsingleton_iff.mpr (by rw [pow_zero, Ideal.one_eq_top])
    exact (inferInstance : Subsingleton ((A ⧸ J ^ 0) ⊗[R] R')).elim _ _
  have hQ_le_J : ∀ n, Q n ≤ J ^ n := fun n a ha => by
    have hc := htheta_counit n a
    rw [show theta n a = 0 from ha, map_zero] at hc
    exact Ideal.Quotient.eq_zero_iff_mem.mp hc.symm
  have hQ_anti : ∀ {n m : ℕ}, n ≤ m → Q m ≤ Q n := fun h a ha => by
    change theta _ a = 0
    rw [← htheta_pi h a, show theta _ a = 0 from ha, map_zero]
  have hQ1_pow : ∀ n, Q 1 ^ n ≤ Q n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, hQ0, Ideal.one_eq_top]
    · let Itens : Ideal ((A ⧸ J ^ n) ⊗[R] R') :=
        (J.map (Ideal.Quotient.mk (J ^ n))).map (incL (J ^ n)).toRingHom
      have hsub : Ideal.map (theta n) (Q 1) ≤ Itens := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        change theta n a ∈ Itens
        have hpi : piJ hn (theta n a) = 0 := by rw [htheta_pi hn a]; exact ha
        let qIt : ((A ⧸ J ^ n) ⊗[R] R') →ₐ[R] ((A ⧸ J ^ n) ⊗[R] R') ⧸ Itens :=
          Ideal.Quotient.mkₐ R Itens
        suffices hq : qIt (theta n a) = 0 from Ideal.Quotient.eq_zero_iff_mem.mp hq
        let lift1 : (A ⧸ J ^ 1) →ₐ[R] ((A ⧸ J ^ n) ⊗[R] R') ⧸ Itens :=
          Ideal.Quotient.liftₐ (J ^ 1) (qIt.comp ((incL (J ^ n)).comp (qJ n))) (fun b hb => by
            rw [pow_one] at hb
            exact Ideal.Quotient.eq_zero_iff_mem.mpr
              (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hb)))
        let psi : ((A ⧸ J ^ 1) ⊗[R] R') →ₐ[R] ((A ⧸ J ^ n) ⊗[R] R') ⧸ Itens :=
          Algebra.TensorProduct.lift lift1 (qIt.comp (incR (J ^ n))) (fun x y => Commute.all (lift1 x) (qIt (incR (J ^ n) y)))
        have hcomp : ∀ w, psi (piJ hn w) = qIt w := fun w => by
          induction w using TensorProduct.induction_on with
          | zero => simp
          | tmul y r' =>
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
            change qIt (Ideal.Quotient.mk (J ^ n) b ⊗ₜ[R] 1) * qIt (1 ⊗ₜ[R] r') =
              qIt (Ideal.Quotient.mk (J ^ n) b ⊗ₜ[R] r')
            rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]
        rw [← hcomp (theta n a), hpi, map_zero]
      change Q 1 ^ n ≤ Ideal.comap (theta n) ⊥
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      refine le_trans (Ideal.pow_right_mono hsub n) ?_
      have hpow0 : Itens ^ n = ⊥ := by
        dsimp only [Itens]
        rw [← Ideal.map_pow, ← Ideal.map_pow, Ideal.map_quotient_self, Ideal.map_bot]
      rw [hpow0]
  have hJN_le_Q : ∀ n, J ^ (N * n) ≤ Q n := fun n => by
    rw [pow_mul]
    exact le_trans (Ideal.pow_right_mono hJN1 n) (hQ1_pow n)
  let projId {L : Ideal A} {M : ℕ} (hML : J ^ M ≤ L) :
      ((A ⧸ J ^ M) ⊗[R] R') →ₐ[R] ((A ⧸ L) ⊗[R] R') :=
    Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R hML) (AlgHom.id R R')
  have mkDescent : ∀ (L : Ideal A) (M : ℕ) (hML : J ^ M ≤ L),
      (∀ a ∈ L, projId hML (theta M a) = 0) →
      ∃ (d : FlatAlgDescent R R' (A ⧸ L)),
        ∀ a : A, d.theta (Ideal.Quotient.mk L a) = projId hML (theta M a) :=
    fun L M hML hstab => spfDescent_mkDescent dd theta htheta_alg htheta_f2 htheta_counit
      (fun f1 f2 h12 x n g h1 h2 a => hexch_fac f1 f2 h12 x n g h1 h2 a) canPt (fun _ _ => rfl)
      L M hML hstab
  have hQ_stab : ∀ (n : ℕ) (a : A), a ∈ Q n → projId (hJN_le_Q n) (theta (N * n) a) = 0 :=
    fun n a ha => spfDescent_q_stab dd theta htheta_alg
      (fun f1 f2 h12 x m g h1 h2 b => hexch_fac f1 f2 h12 x m g h1 h2 b)
      canPt (fun _ _ => rfl) n (N * n) (hJN_le_Q n) a ha
  have hex_a0 := spfDescent_find_gens (R := R) (R' := R') hJ theta
    (fun h a => htheta_pi h a) Q (fun _ _ => Iff.rfl) hQ_le_J
    N (by omega) hJN1 hJN_le_Q (fun n => mkDescent (Q n) (N * n) (hJN_le_Q n) (hQ_stab n))
  rcases hex_a0 with ⟨r, a0, htheta_a0, hJN_le_KA, hKA_le_Q1⟩
  exact spfDescent_from_gens hJ dd theta (fun h a => htheta_pi h a)
    (fun f1 f2 h12 x n g h1 h2 a => hexch_fac f1 f2 h12 x n g h1 h2 a)
    (Q 1) (by have h1 := hQ_le_J 1; rwa [pow_one] at h1) N (by omega) mkDescent
    r a0 htheta_a0 hJN_le_KA hKA_le_Q1

/-! ### Section 4A: Spec morphisms, nilpotence characterization, and Zariski sheaf extension -/

private def specHom {A B : Type u} [CommRing A] [CommRing B] (phi : A →+* B) :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom phi)

private def ringHomOfSpec {A B : Type u} [CommRing A] [CommRing B]
    (g : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A)) : A →+* B :=
  (Scheme.Spec.preimage g).unop.hom

private lemma specHom_ringHom {A B : Type u} [CommRing A] [CommRing B]
    (g : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A)) :
    specHom (ringHomOfSpec g) = g :=
  Scheme.Spec.map_preimage g

private lemma ringHom_specHom {A B : Type u} [CommRing A] [CommRing B] (phi : A →+* B) :
    ringHomOfSpec (specHom phi) = phi := by
  have h := Scheme.Spec.preimage_map (CommRingCat.ofHom phi).op
  exact congr_arg (fun f => f.unop.hom) h

private lemma specHom_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (phi : A →+* B) (psi : B →+* C) :
    specHom (psi.comp phi) = specHom psi ≫ specHom phi :=
  Spec.map_comp (CommRingCat.ofHom phi) (CommRingCat.ofHom psi)

private lemma specHom_id (A : Type u) [CommRing A] :
    specHom (RingHom.id A) = 𝟙 (Spec (CommRingCat.of A)) :=
  Spec.map_id (CommRingCat.of A)

private def specZeroLocus {A : Type u} [CommRing A] (J : Ideal A) :
    Set (Spec (CommRingCat.of A)) :=
  PrimeSpectrum.zeroLocus (J : Set A)

private lemma isClosed_specZeroLocus {A : Type u} [CommRing A] (J : Ideal A) :
    IsClosed (specZeroLocus J) :=
  PrimeSpectrum.isClosed_zeroLocus (J : Set A)

private lemma isCompact_compl_specZeroLocus {A : Type u} [CommRing A] {J : Ideal A}
    (hJ : J.FG) : IsCompact (specZeroLocus J)ᶜ := by
  classical
  rcases hJ with ⟨S, hS⟩
  have heq : (specZeroLocus J)ᶜ =
      ⋃ f ∈ S, (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) := by
    change (PrimeSpectrum.zeroLocus (J : Set A))ᶜ = _
    rw [← hS, PrimeSpectrum.zeroLocus_span]
    ext p
    simp only [Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, Set.not_subset,
      Set.mem_iUnion, Finset.mem_coe]
    exact ⟨fun ⟨a, ha, hpa⟩ => ⟨a, ha, hpa⟩, fun ⟨a, ha, hpa⟩ => ⟨a, ha, hpa⟩⟩
  change IsCompact (PrimeSpectrum.zeroLocus (J : Set A))ᶜ
  rw [show (PrimeSpectrum.zeroLocus (J : Set A))ᶜ = _ from heq]
  exact S.finite_toSet.isCompact_biUnion fun f _ => PrimeSpectrum.isCompact_basicOpen f

private lemma range_specHom_subset_iff {A T : Type u} [CommRing A] [CommRing T]
    (J : Ideal A) (phi : A →+* T) :
    Set.range (specHom phi).base ⊆ specZeroLocus J ↔ ∀ a ∈ J, IsNilpotent (phi a) := by
  change Set.range (PrimeSpectrum.comap phi) ⊆ PrimeSpectrum.zeroLocus (J : Set A) ↔ _
  constructor
  · intro h a ha
    rw [← mem_nilradical, nilradical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro I hI
    have hmem : PrimeSpectrum.comap phi ⟨I, hI.2⟩ ∈ PrimeSpectrum.zeroLocus (J : Set A) :=
      h ⟨⟨I, hI.2⟩, rfl⟩
    exact hmem ha
  · rintro h _ ⟨p, rfl⟩ a ha
    obtain ⟨n, hn⟩ := h a ha
    exact p.isPrime.mem_of_pow_mem n (by rw [hn]; exact p.asIdeal.zero_mem)

private lemma formalCompletion_isZariskiSheaf (X : Scheme.{u}) (Z : Set X) :
    Presheaf.IsSheaf Scheme.zariskiTopology (formalCompletion X Z) := by
  have hY : Presieve.IsSheaf Scheme.zariskiTopology (yoneda.obj X) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj X)
  rw [isSheaf_iff_isSheaf_of_type]
  intro T S hS x hx
  let xY : Presieve.FamilyOfElements (yoneda.obj X) S.arrows := fun Y f hf => (x f hf).1
  have hxY : xY.Compatible := fun Y1 Y2 W g1 g2 f1 f2 hf1 hf2 hcomm =>
    congr_arg Subtype.val (hx g1 g2 hf1 hf2 hcomm)
  obtain ⟨g, hg, huniq⟩ := hY S hS xY hxY
  have hgZ : Set.range g.base ⊆ Z := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.zariskiTopology_eq] at hS
    rcases hS with ⟨R0, hR0, hRS⟩
    obtain ⟨_, _, hmf, y, hy⟩ := hR0.1 t
    cases hmf with
    | @of Y f0 hf =>
      have hmem : S.arrows f0 := @hRS Y f0 hf
      have hcomp : f0 ≫ g = (x f0 hmem).1 := hg f0 hmem
      have happ : g.base t = (x f0 hmem).1.base y := by
        have hy' : f0.base y = t := hy
        rw [← hy', ← Scheme.Hom.comp_apply, hcomp]
      rw [happ]
      exact (x f0 hmem).2 ⟨y, rfl⟩
  refine ⟨⟨g, hgZ⟩, fun Y f hf => Subtype.ext (hg f hf), fun g' hg' => Subtype.ext ?_⟩
  exact huniq g'.1 fun Y f hf => congr_arg Subtype.val (hg' f hf)

private def specPreimage {R1 R2 : CommRingCat.{u}} (g : Spec R1 ⟶ Spec R2) : R2 ⟶ R1 :=
  (Scheme.Spec.preimage g).unop

private lemma specMap_specPreimage {R1 R2 : CommRingCat.{u}} (g : Spec R1 ⟶ Spec R2) :
    Spec.map (specPreimage g) = g :=
  Scheme.Spec.map_preimage g

private lemma natIso_of_spec_equiv {F G : Scheme.{u}ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf Scheme.zariskiTopology F)
    (hG : Presheaf.IsSheaf Scheme.zariskiTopology G)
    (e : ∀ R : CommRingCat.{u}, F.obj (op (Spec R)) ≃ G.obj (op (Spec R)))
    (he : ∀ {R S : CommRingCat.{u}} (f : R ⟶ S) (x : F.obj (op (Spec R))),
      e S (F.map (Spec.map f).op x) = G.map (Spec.map f).op (e R x)) :
    Nonempty (F ≅ G) := by
  rw [isSheaf_iff_isSheaf_of_type] at hF hG
  have hinj : ∀ (H : Scheme.{u}ᵒᵖ ⥤ Type u),
      Presieve.IsSheaf Scheme.zariskiTopology H →
      ∀ (W : Scheme.{u}) (u v : H.obj (op W)),
        (∀ (R : CommRingCat.{u}) (g : Spec R ⟶ W), H.map g.op u = H.map g.op v) → u = v := by
    intro H hH W u v huv
    let 𝒰 := W.affineCover
    have hmem : Sieve.generate (Presieve.ofArrows 𝒰.X 𝒰.f) ∈ Scheme.zariskiTopology W :=
      Precoverage.generate_mem_toGrothendieck 𝒰.mem₀
    have hsh := (hH _ hmem).isSeparatedFor
    refine hsh.ext fun Y f hf => ?_
    rcases hf with ⟨_, h, _, ⟨i⟩, rfl⟩
    have hi : H.map (𝒰.f i).op u = H.map (𝒰.f i).op v := by
      let eXi := (𝒰.X i).isoSpec
      have h0 := huv (CommRingCat.of Γ(𝒰.X i, ⊤)) (eXi.inv ≫ 𝒰.f i)
      have h1 := congr_arg (H.map eXi.hom.op) h0
      simp only [op_comp, Functor.map_comp, types_comp_apply] at h1
      simpa only [← types_comp_apply (H.map eXi.inv.op), ← Functor.map_comp, ← op_comp,
        eXi.hom_inv_id, op_id, H.map_id, types_id_apply] using h1
    rw [op_comp, Functor.map_comp, types_comp_apply, types_comp_apply, hi]
  have hex : ∀ (W : Scheme.{u}) (x : F.obj (op W)),
      ∃! y : G.obj (op W), ∀ (R : CommRingCat.{u}) (g : Spec R ⟶ W),
        G.map g.op y = e R (F.map g.op x) := by
    intro W x
    let S : Sieve W := ⊤
    let P : Presieve W := fun Y _ => ∃ (R : CommRingCat.{u}) (eY : Y ≅ Spec R), True
    have hS : Sieve.generate P ∈ Scheme.zariskiTopology W := by
      refine GrothendieckTopology.superset_covering Scheme.zariskiTopology
        (S := Sieve.generate (Presieve.ofArrows W.affineCover.X W.affineCover.f)) ?_
        (Precoverage.generate_mem_toGrothendieck W.affineCover.mem₀)
      intro Y f hf
      rcases hf with ⟨_, h, _, ⟨i⟩, rfl⟩
      exact ⟨W.affineCover.X i, h, W.affineCover.f i,
        ⟨CommRingCat.of Γ(W.affineCover.X i, ⊤), (W.affineCover.X i).isoSpec, trivial⟩, rfl⟩
    let fam : Presieve.FamilyOfElements G P := fun Y f hf =>
      let R := Classical.choose hf
      let eY := Classical.choose (Classical.choose_spec hf)
      G.map eY.hom.op (e R (F.map (eY.inv ≫ f).op x))
    have hcomp : fam.Compatible := by
      intro Y1 Y2 Z g1 g2 f1 f2 hf1 hf2 hcomm
      refine hinj G hG Z _ _ fun R0 h0 => ?_
      let R1 := Classical.choose hf1
      let e1 := Classical.choose (Classical.choose_spec hf1)
      let R2 := Classical.choose hf2
      let e2 := Classical.choose (Classical.choose_spec hf2)
      let phi1 := specPreimage (h0 ≫ g1 ≫ e1.hom)
      have hphi1 : Spec.map phi1 = h0 ≫ g1 ≫ e1.hom := specMap_specPreimage _
      let phi2 := specPreimage (h0 ≫ g2 ≫ e2.hom)
      have hphi2 : Spec.map phi2 = h0 ≫ g2 ≫ e2.hom := specMap_specPreimage _
      have h1 : G.map h0.op (G.map g1.op (fam f1 hf1)) = e R0 (F.map (h0 ≫ g1 ≫ f1).op x) := by
        dsimp only [fam]
        rw [← types_comp_apply (G.map g1.op), ← types_comp_apply (G.map e1.hom.op),
          ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, Category.assoc,
          ← hphi1, ← he phi1, ← types_comp_apply (F.map _), ← Functor.map_comp, ← op_comp,
          hphi1]
        simp [Category.assoc]
      have h2 : G.map h0.op (G.map g2.op (fam f2 hf2)) = e R0 (F.map (h0 ≫ g2 ≫ f2).op x) := by
        dsimp only [fam]
        rw [← types_comp_apply (G.map g2.op), ← types_comp_apply (G.map e2.hom.op),
          ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, Category.assoc,
          ← hphi2, ← he phi2, ← types_comp_apply (F.map _), ← Functor.map_comp, ← op_comp,
          hphi2]
        simp [Category.assoc]
      rw [h1, h2, hcomm]
    have hshP : Presieve.IsSheafFor G P :=
      (Presieve.isSheafFor_iff_generate P).mpr (hG _ hS)
    let y : G.obj (op W) := hshP.amalgamate fam hcomp
    have hySpec : ∀ (R : CommRingCat.{u}) (g : Spec R ⟶ W),
        G.map g.op y = e R (F.map g.op x) := by
      intro R g
      have hP : P g := ⟨R, Iso.refl _, trivial⟩
      rw [hshP.valid_glue hcomp g hP]
      dsimp only [fam]
      let R1 := Classical.choose hP
      let e1 := Classical.choose (Classical.choose_spec hP)
      let phi := specPreimage e1.hom
      have hphi : Spec.map phi = e1.hom := specMap_specPreimage _
      rw [← hphi, ← he phi, ← types_comp_apply (F.map _), ← Functor.map_comp, ← op_comp, hphi,
        Iso.hom_inv_id_assoc]
    exact ⟨y, hySpec, fun y' hy' => hinj G hG W y' y fun R g => (hy' R g).trans (hySpec R g).symm⟩
  let appF : ∀ W : Scheme.{u}, F.obj (op W) → G.obj (op W) :=
    fun W x => Classical.choose (hex W x)
  have happF : ∀ (W : Scheme.{u}) (x : F.obj (op W)) (R : CommRingCat.{u}) (g : Spec R ⟶ W),
      G.map g.op (appF W x) = e R (F.map g.op x) :=
    fun W x => (Classical.choose_spec (hex W x)).1
  have hbij : ∀ W : Scheme.{u}, Function.Bijective (appF W) := by
    intro W
    constructor
    · intro x1 x2 hx
      refine hinj F hF W x1 x2 fun R g => (e R).injective ?_
      rw [← happF W x1 R g, ← happF W x2 R g, hx]
    · -- Symmetric construction using e.symm
      intro y
      have he' : ∀ {R S : CommRingCat.{u}} (f : R ⟶ S) (z : G.obj (op (Spec R))),
          (e S).symm (G.map (Spec.map f).op z) = F.map (Spec.map f).op ((e R).symm z) := by
        intro R S f z
        apply (e S).injective
        rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply]
      let P : Presieve W := fun Y _ => ∃ (R : CommRingCat.{u}) (_ : Y ≅ Spec R), True
      have hS : Sieve.generate P ∈ Scheme.zariskiTopology W := by
        refine GrothendieckTopology.superset_covering Scheme.zariskiTopology
          (S := Sieve.generate (Presieve.ofArrows W.affineCover.X W.affineCover.f)) ?_
          (Precoverage.generate_mem_toGrothendieck W.affineCover.mem₀)
        intro Y f hf
        rcases hf with ⟨_, h, _, ⟨i⟩, rfl⟩
        exact ⟨_, h, W.affineCover.f i, ⟨_, Iso.refl _, trivial⟩, rfl⟩
      let fam : Presieve.FamilyOfElements F P := fun Y f hf =>
        let R := Classical.choose hf
        let eY := Classical.choose (Classical.choose_spec hf)
        F.map eY.hom.op ((e R).symm (G.map (eY.inv ≫ f).op y))
      have hcomp : fam.Compatible := by
        intro Y1 Y2 Z g1 g2 f1 f2 hf1 hf2 hcomm
        refine hinj F hF Z _ _ fun R0 h0 => ?_
        let R1 := Classical.choose hf1
        let e1 := Classical.choose (Classical.choose_spec hf1)
        let R2 := Classical.choose hf2
        let e2 := Classical.choose (Classical.choose_spec hf2)
        let phi1 := specPreimage (h0 ≫ g1 ≫ e1.hom)
        have hphi1 : Spec.map phi1 = h0 ≫ g1 ≫ e1.hom := specMap_specPreimage _
        let phi2 := specPreimage (h0 ≫ g2 ≫ e2.hom)
        have hphi2 : Spec.map phi2 = h0 ≫ g2 ≫ e2.hom := specMap_specPreimage _
        have h1 : F.map h0.op (F.map g1.op (fam f1 hf1)) = (e R0).symm (G.map (h0 ≫ g1 ≫ f1).op y) := by
          dsimp only [fam]
          rw [← types_comp_apply (F.map g1.op), ← types_comp_apply (F.map e1.hom.op),
            ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, Category.assoc,
            ← hphi1, ← he' phi1, ← types_comp_apply (G.map _), ← Functor.map_comp, ← op_comp,
            hphi1]
          simp [Category.assoc]
        have h2 : F.map h0.op (F.map g2.op (fam f2 hf2)) = (e R0).symm (G.map (h0 ≫ g2 ≫ f2).op y) := by
          dsimp only [fam]
          rw [← types_comp_apply (F.map g2.op), ← types_comp_apply (F.map e2.hom.op),
            ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, Category.assoc,
            ← hphi2, ← he' phi2, ← types_comp_apply (G.map _), ← Functor.map_comp, ← op_comp,
            hphi2]
          simp [Category.assoc]
        rw [h1, h2, hcomm]
      have hshP : Presieve.IsSheafFor F P :=
        (Presieve.isSheafFor_iff_generate P).mpr (hF _ hS)
      let x := hshP.amalgamate fam hcomp
      refine ⟨x, hinj G hG W (appF W x) y fun R g => ?_⟩
      rw [happF W x R g]
      have hP : P g := ⟨R, Iso.refl _, trivial⟩
      rw [hshP.valid_glue hcomp g hP]
      dsimp only [fam]
      let R1 := Classical.choose hP
      let e1 := Classical.choose (Classical.choose_spec hP)
      let phi := specPreimage e1.hom
      have hphi : Spec.map phi = e1.hom := specMap_specPreimage _
      rw [← hphi, ← he' phi, ← types_comp_apply (G.map _), ← Functor.map_comp, ← op_comp, hphi,
        Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  refine ⟨NatIso.ofComponents
    (fun W => Equiv.toIso (Equiv.ofBijective (appF W.unop) (hbij W.unop)))
    (fun {W1 W2} f => ConcreteCategory.hom_ext _ _ fun x => ?_)⟩
  change appF W2.unop (F.map f x) = G.map f (appF W1.unop x)
  refine hinj G hG W2.unop _ _ fun R g => ?_
  have hop : f ≫ g.op = (g ≫ f.unop).op := rfl
  rw [happF W2.unop (F.map f x) R g, ← types_comp_apply (G.map f), ← Functor.map_comp,
    hop, happF W1.unop x R (g ≫ f.unop), ← hop, Functor.map_comp, types_comp_apply]

/-! ### Section 4B: Affine pullback of formal affine schemes, finite product, and fpqc descent -/

private def FiberPt (F : Scheme.{u}ᵒᵖ ⥤ Type u) {S U : Scheme.{u}}
    (p : F ⟶ yoneda.obj S) (f : U ⟶ S) (T : Type u) [CommRing T]
    (u : Spec (CommRingCat.of T) ⟶ U) : Type u :=
  { x : F.obj (op (Spec (CommRingCat.of T))) // p.app (op (Spec (CommRingCat.of T))) x = u ≫ f }

private def FiberPt.map {F : Scheme.{u}ᵒᵖ ⥤ Type u} {S U : Scheme.{u}}
    (p : F ⟶ yoneda.obj S) (f : U ⟶ S) {T1 T2 : Type u} [CommRing T1] [CommRing T2]
    {u1 : Spec (CommRingCat.of T1) ⟶ U} {u2 : Spec (CommRingCat.of T2) ⟶ U}
    (h : T1 →+* T2) (hu : specHom h ≫ u1 = u2) (x : FiberPt F p f T1 u1) :
    FiberPt F p f T2 u2 :=
  ⟨F.map (specHom h).op x.1, by
    have hnat : p.app (op (Spec (CommRingCat.of T2))) (F.map (specHom h).op x.1) =
        specHom h ≫ p.app (op (Spec (CommRingCat.of T1))) x.1 :=
      ConcreteCategory.congr_hom (p.naturality (specHom h).op) x.1
    rw [hnat, x.2, ← Category.assoc, hu]⟩

private lemma pullback_pt_equiv (F : Scheme.{u}ᵒᵖ ⥤ Type u) {S U : Scheme.{u}}
    (p : F ⟶ yoneda.obj S) (f : U ⟶ S) (W : Scheme.{u}) :
    ∃ e : (restrictAlong p f).obj (op W) ≃
        { pair : F.obj (op W) × (W ⟶ U) // p.app (op W) pair.1 = pair.2 ≫ f },
      ∀ (x : (restrictAlong p f).obj (op W)),
        (e x).1 = ((pullback.fst p (yoneda.map f)).app (op W) x,
          (pullback.snd p (yoneda.map f)).app (op W) x) := by
  let fstW := (pullback.fst p (yoneda.map f)).app (op W)
  let sndW := (pullback.snd p (yoneda.map f)).app (op W)
  have hcond : ∀ x, p.app (op W) (fstW x) = sndW x ≫ f := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := p) (g := yoneda.map f))
      (op W)) x
  have hc : IsLimit (PullbackCone.mk fstW sndW
      (NatTrans.congr_app (pullback.condition (f := p) (g := yoneda.map f)) (op W))) :=
    isLimitPullbackConeMapOfIsLimit (evaluation Scheme.{u}ᵒᵖ (Type u) |>.obj (op W))
      (pullback.condition (f := p) (g := yoneda.map f)) (pullbackIsPullback p (yoneda.map f))
  have hbij : Function.Bijective (fun x : (restrictAlong p f).obj (op W) =>
      (⟨(fstW x, sndW x), hcond x⟩ :
        { pair : F.obj (op W) × (W ⟶ U) // p.app (op W) pair.1 = pair.2 ≫ f })) := by
    constructor
    · intro x1 x2 hx
      have h1 : fstW x1 = fstW x2 := congr_arg (fun z => z.1.1) hx
      have h2 : sndW x1 = sndW x2 := congr_arg (fun z => z.1.2) hx
      let m1 : PUnit.{u + 1} ⟶ (restrictAlong p f).obj (op W) := TypeCat.ofHom fun _ => x1
      let m2 : PUnit.{u + 1} ⟶ (restrictAlong p f).obj (op W) := TypeCat.ofHom fun _ => x2
      have hm : m1 = m2 := PullbackCone.IsLimit.hom_ext hc
        (ConcreteCategory.hom_ext _ _ fun _ => h1)
        (ConcreteCategory.hom_ext _ _ fun _ => h2)
      exact ConcreteCategory.congr_hom hm PUnit.unit
    · intro y
      obtain ⟨m, hm1, hm2⟩ := PullbackCone.IsLimit.lift' hc
        (TypeCat.ofHom fun _ : PUnit.{u + 1} => y.1.1)
        (TypeCat.ofHom fun _ : PUnit.{u + 1} => y.1.2)
        (ConcreteCategory.hom_ext _ _ fun _ => y.2)
      exact ⟨m PUnit.unit, Subtype.ext (Prod.ext
        (ConcreteCategory.congr_hom hm1 PUnit.unit)
        (ConcreteCategory.congr_hom hm2 PUnit.unit))⟩
  exact ⟨Equiv.ofBijective _ hbij, fun _ => rfl⟩

private lemma formalAffine_spec_rep {G : Scheme.{u}ᵒᵖ ⥤ Type u} (hG : IsFormalAffine G) :
    ∃ (A : Type u) (_ : CommRing A) (J : Ideal A),
      J.FG ∧
      ∃ rep : ∀ (T : Type u) [CommRing T],
          G.obj (op (Spec (CommRingCat.of T))) ≃ { phi : A →+* T // ∀ a ∈ J, IsNilpotent (phi a) },
        ∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2] (h : T1 →+* T2)
          (x : G.obj (op (Spec (CommRingCat.of T1)))),
          (rep T2 (G.map (specHom h).op x)).1 = h.comp (rep T1 x).1 := by
  rcases hG with ⟨X, hXaff, Z, hZcl, hZcp, ⟨isoG⟩⟩
  let A : Type u := Γ(X, ⊤)
  let eX : X ≅ Spec (CommRingCat.of A) := X.isoSpec
  let Z' : Set (PrimeSpectrum A) := eX.inv.base ⁻¹' Z
  have hZ'cl : IsClosed Z' := hZcl.preimage eX.inv.continuous
  have hZ'cp : IsCompact Z'ᶜ := by
    have : Z'ᶜ = eX.inv.base ⁻¹' Zᶜ := rfl
    rw [this]
    have hpre : eX.inv.base ⁻¹' Zᶜ = eX.hom.base '' Zᶜ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image]
      refine ⟨fun hy => ⟨eX.inv.base y, hy, ?_⟩, fun ⟨x, hx, hxy⟩ => ?_⟩
      · rw [← Scheme.Hom.comp_apply, eX.inv_hom_id]; rfl
      · rwa [← hxy, ← Scheme.Hom.comp_apply, eX.hom_inv_id]
    rw [hpre]
    exact hZcp.image eX.hom.continuous
  obtain ⟨J, hJfg, hJeq⟩ := fg_ideal_of_isClosed_isCompact_compl hZ'cl hZ'cp
  have hrange : ∀ {T : Type u} [CommRing T] (phi : A →+* T),
      Set.range (specHom phi ≫ eX.inv).base ⊆ Z ↔ ∀ a ∈ J, IsNilpotent (phi a) := by
    intro T _ phi
    rw [← range_specHom_subset_iff J phi]
    change Set.range (specHom phi ≫ eX.inv).base ⊆ Z ↔ Set.range (specHom phi).base ⊆ PrimeSpectrum.zeroLocus (J : Set A)
    rw [← hJeq]
    constructor
    · rintro h _ ⟨t, rfl⟩; exact h ⟨t, Scheme.Hom.comp_apply (specHom phi) eX.inv t⟩
    · rintro h _ ⟨t, rfl⟩; rw [Scheme.Hom.comp_apply]; exact h ⟨t, rfl⟩
  let rep : ∀ (T : Type u) [CommRing T],
      G.obj (op (Spec (CommRingCat.of T))) ≃ { phi : A →+* T // ∀ a ∈ J, IsNilpotent (phi a) } :=
    fun T _ =>
      (isoG.app (op (Spec (CommRingCat.of T)))).toEquiv.trans
        { toFun := fun g => ⟨ringHomOfSpec (g.1 ≫ eX.hom),
            (hrange _).mp (by rw [specHom_ringHom, Category.assoc, eX.hom_inv_id, Category.comp_id]; exact g.2)⟩
          invFun := fun p => ⟨specHom p.1 ≫ eX.inv, (hrange p.1).mpr p.2⟩
          left_inv := fun g => Subtype.ext (by
            dsimp only
            rw [specHom_ringHom, Category.assoc, eX.hom_inv_id, Category.comp_id])
          right_inv := fun p => Subtype.ext (by
            dsimp only
            rw [Category.assoc, eX.inv_hom_id, Category.comp_id, ringHom_specHom]) }
  refine ⟨A, inferInstance, J, hJfg, rep, fun {T1 T2} _ _ h x => ?_⟩
  have hnat := ConcreteCategory.congr_hom (isoG.hom.naturality (specHom h).op) x
  change ringHomOfSpec (((isoG.hom.app _ (G.map (specHom h).op x)).1) ≫ eX.hom) =
    h.comp (ringHomOfSpec (((isoG.hom.app _ x).1) ≫ eX.hom))
  have h1 : (isoG.hom.app _ (G.map (specHom h).op x)).1 =
      specHom h ≫ (isoG.hom.app _ x).1 := congr_arg Subtype.val hnat
  rw [h1, Category.assoc]
  apply_fun specHom using (fun u v huv => by simpa [ringHom_specHom] using congr_arg ringHomOfSpec huv)
  rw [specHom_ringHom, specHom_comp, specHom_ringHom]

/-- Base change of a formal affine pullback `restrictAlong p f` along any morphism
`j : Spec R0 ⟶ U` over an affine base `Spec R` is represented on `R0`-algebras by an
`IsFGAdic` `R0`-algebra `(C, L)`. -/
private lemma formalAffine_pullback_rep {F : Scheme.{u}ᵒᵖ ⥤ Type u} {S U : Scheme.{u}}
    (p : F ⟶ yoneda.obj S) (f : U ⟶ S) (haff : IsFormalAffine (restrictAlong p f)) :
    ∃ (A : Type u) (_ : CommRing A) (J : Ideal A), J.FG ∧
      ∃ pbEquiv : ∀ (T : Type u) [CommRing T],
          { pr : F.obj (op (Spec (CommRingCat.of T))) × (Spec (CommRingCat.of T) ⟶ U) //
            p.app (op (Spec (CommRingCat.of T))) pr.1 = pr.2 ≫ f } ≃
          { phi : A →+* T // ∀ a ∈ J, IsNilpotent (phi a) },
        (∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2] (h : T1 →+* T2)
          (pair : { pr : F.obj (op (Spec (CommRingCat.of T1))) × (Spec (CommRingCat.of T1) ⟶ U) //
            p.app (op (Spec (CommRingCat.of T1))) pr.1 = pr.2 ≫ f }),
          (pbEquiv T2 ⟨(F.map (specHom h).op pair.1.1, specHom h ≫ pair.1.2), by
            have hnat : p.app (op (Spec (CommRingCat.of T2))) (F.map (specHom h).op pair.1.1) =
                specHom h ≫ p.app (op (Spec (CommRingCat.of T1))) pair.1.1 :=
              ConcreteCategory.congr_hom (p.naturality (specHom h).op) pair.1.1
            rw [hnat, pair.2, ← Category.assoc]⟩).1 = h.comp (pbEquiv T1 pair).1) ∧
        (∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2] (h : T1 →+* T2)
          (q : { phi : A →+* T1 // ∀ a ∈ J, IsNilpotent (phi a) }),
          ((pbEquiv T2).symm ⟨h.comp q.1, fun a ha => (q.2 a ha).map h⟩).1 =
            (F.map (specHom h).op ((pbEquiv T1).symm q).1.1,
             specHom h ≫ ((pbEquiv T1).symm q).1.2)) := by
  classical
  obtain ⟨A, _, J, hJfg, repG, hrepG_nat⟩ := formalAffine_spec_rep haff
  have hpb : ∀ (T : Type u) [CommRing T],
      { pair : F.obj (op (Spec (CommRingCat.of T))) × (Spec (CommRingCat.of T) ⟶ U) //
          p.app _ pair.1 = pair.2 ≫ f } ≃
        { phi : A →+* T // ∀ a ∈ J, IsNilpotent (phi a) } := fun T _ =>
    (Classical.choose (pullback_pt_equiv F p f (Spec (CommRingCat.of T)))).symm.trans (repG T)
  let pbEquiv (T : Type u) [CommRing T] :=
    (Classical.choose (pullback_pt_equiv F p f (Spec (CommRingCat.of T)))).symm.trans (repG T)
  have hpb_nat : ∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2] (h : T1 →+* T2)
      (pair : { pr : F.obj (op (Spec (CommRingCat.of T1))) × (Spec (CommRingCat.of T1) ⟶ U) //
        p.app _ pr.1 = pr.2 ≫ f }),
      (pbEquiv T2 ⟨(F.map (specHom h).op pair.1.1, specHom h ≫ pair.1.2), by
        have hnat : p.app (op (Spec (CommRingCat.of T2))) (F.map (specHom h).op pair.1.1) =
            specHom h ≫ p.app (op (Spec (CommRingCat.of T1))) pair.1.1 :=
          ConcreteCategory.congr_hom (p.naturality (specHom h).op) pair.1.1
        rw [hnat, pair.2, ← Category.assoc]⟩).1 = h.comp (pbEquiv T1 pair).1 := by
    intro T1 T2 _ _ h pair
    let e1 := Classical.choose (pullback_pt_equiv F p f (Spec (CommRingCat.of T1)))
    have he1 := Classical.choose_spec (pullback_pt_equiv F p f (Spec (CommRingCat.of T1)))
    let e2 := Classical.choose (pullback_pt_equiv F p f (Spec (CommRingCat.of T2)))
    have he2 := Classical.choose_spec (pullback_pt_equiv F p f (Spec (CommRingCat.of T2)))
    let z1 := e1.symm pair
    have hz1 : e1 z1 = pair := e1.apply_symm_apply pair
    have hmap : e2.symm ⟨(F.map (specHom h).op pair.1.1, specHom h ≫ pair.1.2), by
        have hnat : p.app (op (Spec (CommRingCat.of T2))) (F.map (specHom h).op pair.1.1) =
            specHom h ≫ p.app (op (Spec (CommRingCat.of T1))) pair.1.1 :=
          ConcreteCategory.congr_hom (p.naturality (specHom h).op) pair.1.1
        rw [hnat, pair.2, ← Category.assoc]⟩ =
        (restrictAlong p f).map (specHom h).op z1 := by
      apply e2.injective
      rw [e2.apply_symm_apply]
      apply Subtype.ext
      rw [he2]
      have h1 := ConcreteCategory.congr_hom
        ((pullback.fst p (yoneda.map f)).naturality (specHom h).op) z1
      have h2 := ConcreteCategory.congr_hom
        ((pullback.snd p (yoneda.map f)).naturality (specHom h).op) z1
      have hp1 : (pullback.fst p (yoneda.map f)).app _ z1 = pair.1.1 :=
        congr_arg Prod.fst ((he1 z1).symm.trans (congr_arg Subtype.val hz1))
      have hp2 : (pullback.snd p (yoneda.map f)).app _ z1 = pair.1.2 :=
        congr_arg Prod.snd ((he1 z1).symm.trans (congr_arg Subtype.val hz1))
      apply Prod.ext
      · change F.map (specHom h).op pair.1.1 =
          (pullback.fst p (yoneda.map f)).app _ ((restrictAlong p f).map (specHom h).op z1)
        rw [← hp1]; exact h1.symm
      · change specHom h ≫ pair.1.2 =
          (pullback.snd p (yoneda.map f)).app _ ((restrictAlong p f).map (specHom h).op z1)
        rw [← hp2]; exact h2.symm
    change (repG T2 (e2.symm _)).1 = h.comp (repG T1 z1).1
    rw [hmap, hrepG_nat]
  have hpb_symm_nat : ∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2] (h : T1 →+* T2)
      (q : { phi : A →+* T1 // ∀ a ∈ J, IsNilpotent (phi a) }),
      ((pbEquiv T2).symm ⟨h.comp q.1, fun a ha => (q.2 a ha).map h⟩).1 =
        (F.map (specHom h).op ((pbEquiv T1).symm q).1.1,
          specHom h ≫ ((pbEquiv T1).symm q).1.2) := by
    intro T1 T2 _ _ h q
    let pair1 := (pbEquiv T1).symm q
    have hq1 : pbEquiv T1 pair1 = q := (pbEquiv T1).apply_symm_apply q
    suffices heq : (pbEquiv T2).symm ⟨h.comp q.1, fun a ha => (q.2 a ha).map h⟩ =
        ⟨(F.map (specHom h).op pair1.1.1, specHom h ≫ pair1.1.2), by
          have hnat : p.app (op (Spec (CommRingCat.of T2))) (F.map (specHom h).op pair1.1.1) =
              specHom h ≫ p.app (op (Spec (CommRingCat.of T1))) pair1.1.1 :=
            ConcreteCategory.congr_hom (p.naturality (specHom h).op) pair1.1.1
          rw [hnat, pair1.2, ← Category.assoc]⟩ from congr_arg Subtype.val heq
    apply (pbEquiv T2).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [hpb_nat, hq1]
  exact ⟨A, inferInstance, J, hJfg, pbEquiv, hpb_nat, hpb_symm_nat⟩

private lemma invLim_quot_lift {Csys : ℕ → Type u} [∀ n, CommRing (Csys n)]
    (trC : ∀ n, Csys (n + 1) →+* Csys n) (hsurjC : ∀ n, Function.Surjective (trC n))
    {T : Type u} [CommRing T] (y : InvLim Csys trC →+* T) (m : ℕ)
    (hker_m : RingHom.ker (InvLim.proj (C := Csys) (tr := trC) m) ≤ RingHom.ker y) :
    ∃ psiM : Csys m →+* T, psiM.comp (InvLim.proj m) = y := by
  let ch := fun c => Classical.choose (InvLim.proj_surjective hsurjC m c)
  have hch : ∀ c, InvLim.proj m (ch c) = c := fun c =>
    Classical.choose_spec (InvLim.proj_surjective hsurjC m c)
  refine ⟨{
    toFun := fun c => y (ch c)
    map_one' := sub_eq_zero.mp (by
      rw [← map_one y, ← map_sub]
      exact hker_m (by change InvLim.proj m _ = 0; rw [map_sub, hch, map_one, sub_self]))
    map_mul' := fun u v => sub_eq_zero.mp (by
      rw [← map_mul, ← map_sub]
      exact hker_m (by change InvLim.proj m _ = 0; rw [map_sub, map_mul, hch, hch, hch, sub_self]))
    map_zero' := hker_m (hch 0)
    map_add' := fun u v => sub_eq_zero.mp (by
      rw [← map_add, ← map_sub]
      exact hker_m (by change InvLim.proj m _ = 0; rw [map_sub, map_add, hch, hch, hch, sub_self]))
  }, RingHom.ext fun c => by
    change y (ch (InvLim.proj m c)) = y c
    refine sub_eq_zero.mp ?_
    rw [← map_sub]; exact hker_m (by change InvLim.proj m _ = 0; rw [map_sub, hch, sub_self])⟩

private lemma invLim_gen_ext {A R0 : Type u} [CommRing A] [CommRing R0]
    {Csys : ℕ → Type u} [∀ n, CommRing (Csys n)]
    (trC : ∀ n, Csys (n + 1) →+* Csys n) (hsurjC : ∀ n, Function.Surjective (trC n))
    (sigma : A →+* InvLim Csys trC) (gamma : R0 →+* InvLim Csys trC)
    (hspan : ∀ (M : ℕ) (z : Csys M),
      z ∈ Subring.closure (Set.range (fun a => InvLim.proj M (sigma a)) ∪
        Set.range (fun s => InvLim.proj M (gamma s))))
    {T : Type u} [CommRing T] (M : ℕ) (u1 u2 : InvLim Csys trC →+* T)
    (hv1 : RingHom.ker (InvLim.proj (C := Csys) (tr := trC) M) ≤ RingHom.ker u1)
    (hv2 : RingHom.ker (InvLim.proj (C := Csys) (tr := trC) M) ≤ RingHom.ker u2)
    (hs12 : u1.comp sigma = u2.comp sigma)
    (hr12 : u1.comp gamma = u2.comp gamma) :
    u1 = u2 := by
  obtain ⟨p1, hp1⟩ := invLim_quot_lift trC hsurjC u1 M hv1
  obtain ⟨p2, hp2⟩ := invLim_quot_lift trC hsurjC u2 M hv2
  suffices hp : p1 = p2 by
    ext c
    exact (RingHom.congr_fun hp1 c).symm.trans
      ((RingHom.congr_fun hp (InvLim.proj M c)).trans (RingHom.congr_fun hp2 c))
  apply RingHom.ext; intro z
  have hmem : z ∈ RingHom.eqLocus p1 p2 := by
    refine Subring.closure_le.mpr ?_ (hspan M z)
    rintro _ (⟨a, rfl⟩ | ⟨s, rfl⟩)
    · exact (RingHom.congr_fun hp1 (sigma a)).trans
        ((RingHom.congr_fun hs12 a).trans (RingHom.congr_fun hp2 (sigma a)).symm)
    · exact (RingHom.congr_fun hp1 (gamma s)).trans
        ((RingHom.congr_fun hr12 s).trans (RingHom.congr_fun hp2 (gamma s)).symm)
  exact hmem

private lemma restrict_to_affine_rep {R R0 A : Type u}
    [CommRing R] [CommRing R0] [Algebra R R0] [CommRing A]
    {J : Ideal A} (hJfg : J.FG)
    {F : Scheme.{u}ᵒᵖ ⥤ Type u} {U : Scheme.{u}}
    (p : F ⟶ yoneda.obj (Spec (CommRingCat.of R))) (f : U ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of R0) ⟶ U) (hjf : j ≫ f = specHom (algebraMap R R0))
    (pbEquiv : ∀ (T : Type u) [CommRing T],
      { pr : F.obj (op (Spec (CommRingCat.of T))) × (Spec (CommRingCat.of T) ⟶ U) //
          p.app (op (Spec (CommRingCat.of T))) pr.1 = pr.2 ≫ f } ≃
        { phi : A →+* T // ∀ a ∈ J, IsNilpotent (phi a) })
    (hpb_nat : ∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2] (h : T1 →+* T2)
      (pr : { pr : F.obj (op (Spec (CommRingCat.of T1))) × (Spec (CommRingCat.of T1) ⟶ U) //
          p.app (op (Spec (CommRingCat.of T1))) pr.1 = pr.2 ≫ f })
      (hpf : p.app (op (Spec (CommRingCat.of T2))) (F.map (specHom h).op pr.1.1) =
          (specHom h ≫ pr.1.2) ≫ f),
      (pbEquiv T2 ⟨(F.map (specHom h).op pr.1.1, specHom h ≫ pr.1.2), hpf⟩).1 =
        h.comp (pbEquiv T1 pr).1)
    (hpb_symm_nat : ∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2] (h : T1 →+* T2)
      (q : { phi : A →+* T1 // ∀ a ∈ J, IsNilpotent (phi a) }),
      ((pbEquiv T2).symm ⟨h.comp q.1, fun a ha => (q.2 a ha).map h⟩).1 =
        (F.map (specHom h).op ((pbEquiv T1).symm q).1.1,
         specHom h ≫ ((pbEquiv T1).symm q).1.2))
    (Csys : ℕ → Type u) [∀ n, CommRing (Csys n)]
    (trC : ∀ n, Csys (n + 1) →+* Csys n) (hsurjC : ∀ n, Function.Surjective (trC n))
    (alphaC : ∀ n, A ⧸ J ^ n →+* Csys n) (gammaC : ∀ n, R0 →+* Csys n)
    (hCsys_univ : ∀ (n : ℕ) {T : Type u} [CommRing T] (alpha : A ⧸ J ^ n →+* T) (g : R0 →+* T),
      let qn : { phi : A →+* A ⧸ J ^ n // ∀ a ∈ J, IsNilpotent (phi a) } :=
        ⟨Ideal.Quotient.mk (J ^ n), fun a ha =>
          ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n)]⟩⟩
      alpha.comp (ringHomOfSpec (((pbEquiv (A ⧸ J ^ n)).symm qn).1.2 ≫ f)) =
        g.comp (algebraMap R R0) →
      specHom alpha ≫ ((pbEquiv (A ⧸ J ^ n)).symm qn).1.2 = specHom g ≫ j →
      ∃! psi : Csys n →+* T, psi.comp (alphaC n) = alpha ∧ psi.comp (gammaC n) = g)
    (hC_geom : ∀ n,
      let qn : { phi : A →+* A ⧸ J ^ n // ∀ a ∈ J, IsNilpotent (phi a) } :=
        ⟨Ideal.Quotient.mk (J ^ n), fun a ha =>
          ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n)]⟩⟩
      specHom (alphaC n) ≫ ((pbEquiv (A ⧸ J ^ n)).symm qn).1.2 = specHom (gammaC n) ≫ j)
    (sigma : A →+* InvLim Csys trC)
    (hsig_proj : ∀ n, (InvLim.proj n).comp sigma = (alphaC n).comp (Ideal.Quotient.mk (J ^ n)))
    [Algebra R0 (InvLim Csys trC)]
    (hgam_proj : ∀ n, (InvLim.proj n).comp (algebraMap R0 (InvLim Csys trC)) = gammaC n)
    (hspan : ∀ (M : ℕ) (z : Csys M),
      z ∈ Subring.closure (Set.range (fun a => InvLim.proj M (sigma a)) ∪
        Set.range (fun s => InvLim.proj M (algebraMap R0 (InvLim Csys trC) s))))
    (L : Ideal (InvLim Csys trC)) (hL_adic : IsFGAdic (InvLim Csys trC) L)
    (hkerC_eq : ∀ n, RingHom.ker (InvLim.proj (C := Csys) (tr := trC) n) = L ^ n) :
    ∃ rep : ∀ (T : Type u) [CommRing T] (g : R0 →+* T),
        FiberPt F p (specHom (algebraMap R R0)) T (specHom g) ≃ SpfHom L T g,
      ∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2] (g : R0 →+* T1) (h : T1 →+* T2)
        (x : FiberPt F p (specHom (algebraMap R R0)) T1 (specHom g)),
        (rep T2 (h.comp g) (FiberPt.map p (specHom (algebraMap R R0)) h
          (specHom_comp g h).symm x)).1 = h.comp (rep T1 g x).1 := by
  let qn (n : ℕ) : { phi : A →+* A ⧸ J ^ n // ∀ a ∈ J, IsNilpotent (phi a) } :=
    ⟨Ideal.Quotient.mk (J ^ n), fun a ha =>
      ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n)]⟩⟩
  let pt (n : ℕ) := (pbEquiv (A ⧸ J ^ n)).symm (qn n)
  let xn (n : ℕ) := (pt n).1.1
  let un (n : ℕ) : Spec (CommRingCat.of (A ⧸ J ^ n)) ⟶ U := (pt n).1.2
  let rn (n : ℕ) : R →+* A ⧸ J ^ n := ringHomOfSpec (un n ≫ f)
  let htoSpf : ∀ (T : Type u) [CommRing T] (g : R0 →+* T),
      FiberPt F p (specHom (algebraMap R R0)) T (specHom g) → SpfHom L T g := fun T _ g x =>
    let pair : { pr : F.obj _ × (Spec (CommRingCat.of T) ⟶ U) // p.app _ pr.1 = pr.2 ≫ f } :=
      ⟨(x.1, specHom g ≫ j), x.2.trans (by rw [Category.assoc, hjf])⟩
    let phi := pbEquiv T pair
    let n := Classical.choose (nilpotent_pow_zero_of_fg hJfg phi.1 phi.2)
    have hn : J ^ n ≤ RingHom.ker phi.1 :=
      (Classical.choose_spec (nilpotent_pow_zero_of_fg hJfg phi.1 phi.2)).2
    let alpha : A ⧸ J ^ n →+* T := Ideal.Quotient.lift (J ^ n) phi.1 hn
    have hpair_eq : (F.map (specHom alpha).op (xn n), specHom alpha ≫ un n) = pair.1 := by
      have h1 := hpb_symm_nat alpha (qn n)
      have h2 : ((pbEquiv T).symm ⟨alpha.comp (qn n).1,
          fun a ha => ((qn n).2 a ha).map alpha⟩).1 = pair.1 :=
        congr_arg Subtype.val ((congr_arg (pbEquiv T).symm
          (show (⟨alpha.comp (qn n).1, _⟩ : { q : A →+* T // _ }) = phi from Subtype.ext rfl)).trans
          ((pbEquiv T).symm_apply_apply pair))
      exact h1.symm.trans h2
    have hgeom : specHom alpha ≫ un n = specHom g ≫ j := congr_arg Prod.snd hpair_eq
    have halg : alpha.comp (rn n) = g.comp (algebraMap R R0) := by
      apply_fun specHom using
        (fun u v huv => by simpa [ringHom_specHom] using congr_arg ringHomOfSpec huv)
      rw [specHom_comp, specHom_comp, specHom_ringHom, ← Category.assoc, hgeom,
        Category.assoc, hjf]
    let psiN : Csys n →+* T := Classical.choose (hCsys_univ n alpha g halg hgeom)
    ⟨psiN.comp (InvLim.proj n),
      by
        rw [RingHom.comp_assoc, hgam_proj n]
        exact (Classical.choose_spec (hCsys_univ n alpha g halg hgeom)).1.2,
      fun c hc => ⟨n, by
        rw [← map_pow]
        have h0 : c ^ n ∈ RingHom.ker (InvLim.proj (C := Csys) (tr := trC) n) := by
          rw [hkerC_eq n]; exact Ideal.pow_mem_pow hc n
        change psiN (InvLim.proj n (c ^ n)) = 0
        rw [h0, map_zero]⟩⟩
  have hpsi_sigma : ∀ {T : Type u} [CommRing T] (g : R0 →+* T)
      (x : FiberPt F p (specHom (algebraMap R R0)) T (specHom g)),
      (htoSpf T g x).1.comp sigma =
        (pbEquiv T ⟨(x.1, specHom g ≫ j), x.2.trans (by rw [Category.assoc, hjf])⟩).1 := by
    intro T _ g x
    let pair : { pr : F.obj _ × (Spec (CommRingCat.of T) ⟶ U) // p.app _ pr.1 = pr.2 ≫ f } :=
      ⟨(x.1, specHom g ≫ j), x.2.trans (by rw [Category.assoc, hjf])⟩
    let phi := pbEquiv T pair
    apply RingHom.ext; intro a
    let hn_ex := nilpotent_pow_zero_of_fg hJfg phi.1 phi.2
    let n := Classical.choose hn_ex
    let alpha : A ⧸ J ^ n →+* T := Ideal.Quotient.lift (J ^ n) phi.1 (Classical.choose_spec hn_ex).2
    have hpair_eq : (F.map (specHom alpha).op (xn n), specHom alpha ≫ un n) = pair.1 := by
      have h1 := hpb_symm_nat alpha (qn n)
      have h2 : ((pbEquiv T).symm ⟨alpha.comp (qn n).1,
          fun b hb => ((qn n).2 b hb).map alpha⟩).1 = pair.1 :=
        congr_arg Subtype.val ((congr_arg (pbEquiv T).symm
          (show (⟨alpha.comp (qn n).1, _⟩ : { q : A →+* T // _ }) = phi from Subtype.ext rfl)).trans
          ((pbEquiv T).symm_apply_apply pair))
      exact h1.symm.trans h2
    have hgeom : specHom alpha ≫ un n = specHom g ≫ j := congr_arg Prod.snd hpair_eq
    have halg : alpha.comp (rn n) = g.comp (algebraMap R R0) := by
      apply_fun specHom using
        (fun u v huv => by simpa [ringHom_specHom] using congr_arg ringHomOfSpec huv)
      rw [specHom_comp, specHom_comp, specHom_ringHom, ← Category.assoc, hgeom,
        Category.assoc, hjf]
    have hex := hCsys_univ n alpha g halg hgeom
    let psiN : Csys n →+* T := Classical.choose hex
    have h1 : psiN.comp (alphaC n) = alpha := (Classical.choose_spec hex).1.1
    have hsp : InvLim.proj n (sigma a) = alphaC n (Ideal.Quotient.mk (J ^ n) a) :=
      RingHom.congr_fun (hsig_proj n) a
    change psiN (InvLim.proj n (sigma a)) = phi.1 a
    exact (congr_arg psiN hsp).trans (RingHom.congr_fun h1 (Ideal.Quotient.mk (J ^ n) a))
  have hbijSpf : ∀ (T : Type u) [CommRing T] (g : R0 →+* T),
      Function.Bijective (htoSpf T g) := by
    intro T _ g
    constructor
    · intro x1 x2 hx
      have h12 : (pbEquiv T ⟨(x1.1, specHom g ≫ j), x1.2.trans (by rw [Category.assoc, hjf])⟩).1 =
          (pbEquiv T ⟨(x2.1, specHom g ≫ j), x2.2.trans (by rw [Category.assoc, hjf])⟩).1 := by
        rw [← hpsi_sigma g x1, ← hpsi_sigma g x2, congr_arg Subtype.val hx]
      exact Subtype.ext (congr_arg (fun z => z.1.1) ((pbEquiv T).injective (Subtype.ext h12)))
    · intro y
      obtain ⟨m, _, hm⟩ := nilpotent_pow_zero_of_fg hL_adic.fg y.1 y.2.2
      have hker_m : RingHom.ker (InvLim.proj (C := Csys) (tr := trC) m) ≤ RingHom.ker y.1 := by
        rw [hkerC_eq m]; exact hm
      obtain ⟨psiM, hpsiM_proj⟩ := invLim_quot_lift trC hsurjC y.1 m hker_m
      have hpsiM_gamma : psiM.comp (gammaC m) = g := by
        rw [← hgam_proj m, ← RingHom.comp_assoc, hpsiM_proj, y.2.1]
      let alpha : A ⧸ J ^ m →+* T := psiM.comp (alphaC m)
      have hgeom : specHom alpha ≫ un m = specHom g ≫ j := by
        rw [specHom_comp, Category.assoc, hC_geom m, ← Category.assoc, ← specHom_comp, hpsiM_gamma]
      let x0 : FiberPt F p (specHom (algebraMap R R0)) T (specHom g) :=
        ⟨F.map (specHom alpha).op (xn m), by
          have hn : p.app (op (Spec (CommRingCat.of T))) (F.map (specHom alpha).op (xn m)) =
              specHom alpha ≫ p.app (op (Spec (CommRingCat.of (A ⧸ J ^ m)))) (xn m) :=
            ConcreteCategory.congr_hom (p.naturality (specHom alpha).op) (xn m)
          exact hn.trans (by rw [(pt m).2, ← Category.assoc, hgeom, Category.assoc, hjf])⟩
      refine ⟨x0, Subtype.ext ?_⟩
      have hsig : (htoSpf T g x0).1.comp sigma = y.1.comp sigma := by
        rw [hpsi_sigma g x0]
        have h1 : (pbEquiv T ⟨(x0.1, specHom g ≫ j),
            x0.2.trans (by rw [Category.assoc, hjf])⟩).1 =
            (pbEquiv T ⟨(F.map (specHom alpha).op (xn m), specHom alpha ≫ un m), by
              have hn : p.app (op (Spec (CommRingCat.of T))) (F.map (specHom alpha).op (xn m)) =
                  specHom alpha ≫ p.app (op (Spec (CommRingCat.of (A ⧸ J ^ m)))) (xn m) :=
                ConcreteCategory.congr_hom (p.naturality (specHom alpha).op) (xn m)
              exact hn.trans (by rw [(pt m).2, Category.assoc])⟩).1 :=
          congr_arg Subtype.val (congr_arg (pbEquiv T) (Subtype.ext (Prod.ext rfl hgeom.symm)))
        rw [h1, hpb_nat alpha (pt m) _, (pbEquiv (A ⧸ J ^ m)).apply_symm_apply]
        change psiM.comp ((alphaC m).comp (Ideal.Quotient.mk (J ^ m))) = _
        rw [← hsig_proj m, ← RingHom.comp_assoc, hpsiM_proj]
      obtain ⟨k1, _, hk1⟩ :=
        nilpotent_pow_zero_of_fg hL_adic.fg (htoSpf T g x0).1 (htoSpf T g x0).2.2
      exact invLim_gen_ext trC hsurjC sigma (algebraMap R0 _) hspan (max k1 m)
        (htoSpf T g x0).1 y.1
        (by rw [hkerC_eq]; exact le_trans (Ideal.pow_le_pow_right (le_max_left k1 m)) hk1)
        (by rw [hkerC_eq]; exact le_trans (Ideal.pow_le_pow_right (le_max_right k1 m)) hm)
        hsig ((htoSpf T g x0).2.1.trans y.2.1.symm)
  refine ⟨fun T _ g => Equiv.ofBijective (htoSpf T g) (hbijSpf T g), fun {T1 T2} _ _ g h x => ?_⟩
  let y1 := htoSpf T1 g x
  let y2 := htoSpf T2 (h.comp g)
    (FiberPt.map p (specHom (algebraMap R R0)) h (specHom_comp g h).symm x)
  have hsig12 : y2.1.comp sigma = (h.comp y1.1).comp sigma := by
    have hpf2 : p.app (op (Spec (CommRingCat.of T2))) (F.map (specHom h).op x.1) =
        (specHom h ≫ specHom g ≫ j) ≫ f := by
      have hn : p.app (op (Spec (CommRingCat.of T2))) (F.map (specHom h).op x.1) =
          specHom h ≫ p.app (op (Spec (CommRingCat.of T1))) x.1 :=
        ConcreteCategory.congr_hom (p.naturality (specHom h).op) x.1
      exact hn.trans (by rw [x.2, Category.assoc, Category.assoc, hjf])
    rw [hpsi_sigma, RingHom.comp_assoc, hpsi_sigma,
      ← hpb_nat h ⟨(x.1, specHom g ≫ j), x.2.trans (by rw [Category.assoc, hjf])⟩ hpf2]
    refine congr_arg Subtype.val (congr_arg (pbEquiv T2) (Subtype.ext (Prod.ext rfl ?_)))
    change specHom (h.comp g) ≫ j = specHom h ≫ specHom g ≫ j
    rw [specHom_comp, Category.assoc]
  obtain ⟨m1, _, hm1⟩ := nilpotent_pow_zero_of_fg hL_adic.fg y2.1 y2.2.2
  obtain ⟨m2, _, hm2⟩ := nilpotent_pow_zero_of_fg hL_adic.fg (h.comp y1.1)
    (fun c hc => (y1.2.2 c hc).map h)
  exact invLim_gen_ext trC hsurjC sigma (algebraMap R0 _) hspan (max m1 m2) y2.1 (h.comp y1.1)
    (by rw [hkerC_eq]; exact le_trans (Ideal.pow_le_pow_right (le_max_left m1 m2)) hm1)
    (by rw [hkerC_eq]; exact le_trans (Ideal.pow_le_pow_right (le_max_right m1 m2)) hm2)
    hsig12 (by rw [y2.2.1, RingHom.comp_assoc, y1.2.1])

private lemma eqSys_tr_surj_ker {R R0 A : Type u} [CommRing R] [CommRing R0] [Algebra R R0]
    [CommRing A] {J : Ideal A} {U : Scheme.{u}}
    (un : ∀ n, Spec (CommRingCat.of (A ⧸ J ^ n)) ⟶ U)
    (rn : ∀ n, R →+* A ⧸ J ^ n)
    (hfac_un : ∀ {n m : ℕ} (h : n ≤ m),
      specHom (Ideal.Quotient.factor (Ideal.pow_le_pow_right h)) ≫ un m = un n)
    (hfac_rn : ∀ {n m : ℕ} (h : n ≤ m),
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right h)).comp (rn m) = rn n)
    (j : Spec (CommRingCat.of R0) ⟶ U)
    (Csys : ℕ → Type u) [∀ n, CommRing (Csys n)]
    (alphaC : ∀ n, A ⧸ J ^ n →+* Csys n) (gammaC : ∀ n, R0 →+* Csys n)
    (hag : ∀ n, (alphaC n).comp (rn n) = (gammaC n).comp (algebraMap R R0))
    (hC_geom : ∀ n, specHom (alphaC n) ≫ un n = specHom (gammaC n) ≫ j)
    (hCsys_univ : ∀ (n : ℕ) {T : Type u} [CommRing T] (alpha : A ⧸ J ^ n →+* T) (g : R0 →+* T),
      alpha.comp (rn n) = g.comp (algebraMap R R0) →
      specHom alpha ≫ un n = specHom g ≫ j →
      ∃! psi : Csys n →+* T, psi.comp (alphaC n) = alpha ∧ psi.comp (gammaC n) = g)
    (trC : ∀ n, Csys (n + 1) →+* Csys n)
    (htrC_alpha : ∀ n, (trC n).comp (alphaC (n + 1)) =
      (alphaC n).comp (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))))
    (htrC_gamma : ∀ n, (trC n).comp (gammaC (n + 1)) = gammaC n)
    (d : ℕ) :
    Function.Surjective (trC d) ∧
      RingHom.ker (trC d) = (J ^ d).map ((alphaC (d + 1)).comp (Ideal.Quotient.mk (J ^ (d + 1)))) := by
  let sigma1 : A →+* Csys (d + 1) := (alphaC (d + 1)).comp (Ideal.Quotient.mk (J ^ (d + 1)))
  let Kd : Ideal (Csys (d + 1)) := (J ^ d).map sigma1
  have hKd_le : Kd ≤ RingHom.ker (trC d) := by
    rw [Ideal.map_le_iff_le_comap]; intro a ha
    exact (RingHom.congr_fun (htrC_alpha d) (Ideal.Quotient.mk (J ^ (d + 1)) a)).trans
      (by change alphaC d (Ideal.Quotient.mk (J ^ d) a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero])
  let qKd := Ideal.Quotient.mk Kd
  let alphaBar : A ⧸ J ^ d →+* Csys (d + 1) ⧸ Kd :=
    Ideal.Quotient.lift (J ^ d) (qKd.comp sigma1) fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  have halpha_fac :
      alphaBar.comp (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ d))) =
        qKd.comp (alphaC (d + 1)) := by
    apply RingHom.ext; intro y; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y; rfl
  obtain ⟨invD, ⟨hinv1, hinv2⟩, _⟩ := hCsys_univ d alphaBar (qKd.comp (gammaC (d + 1)))
    (by rw [← hfac_rn (Nat.le_succ d), ← RingHom.comp_assoc, halpha_fac,
            RingHom.comp_assoc, hag (d + 1), ← RingHom.comp_assoc])
    (by rw [← hfac_un (Nat.le_succ d), ← Category.assoc, ← specHom_comp, halpha_fac,
            specHom_comp, Category.assoc, hC_geom (d + 1), ← Category.assoc, ← specHom_comp])
  have hleft : invD.comp (trC d) = qKd := by
    have huniq := (Classical.choose_spec (hCsys_univ (d + 1) (qKd.comp (alphaC (d + 1)))
      (qKd.comp (gammaC (d + 1)))
      (by rw [RingHom.comp_assoc, hag (d + 1), ← RingHom.comp_assoc])
      (by rw [specHom_comp, specHom_comp, Category.assoc, Category.assoc, hC_geom (d + 1)]))).2
    refine (huniq (invD.comp (trC d)) ⟨?_, ?_⟩).trans (huniq qKd ⟨rfl, rfl⟩).symm
    · rw [RingHom.comp_assoc, htrC_alpha d, ← RingHom.comp_assoc, hinv1, halpha_fac]
    · rw [RingHom.comp_assoc, htrC_gamma d, hinv2]
  have hright : (Ideal.Quotient.lift Kd (trC d) hKd_le).comp invD = RingHom.id (Csys d) := by
    have huniq := (Classical.choose_spec (hCsys_univ d (alphaC d) (gammaC d)
      (hag d) (hC_geom d))).2
    refine (huniq _ ⟨?_, ?_⟩).trans (huniq (RingHom.id _) ⟨rfl, rfl⟩).symm
    · rw [RingHom.comp_assoc, hinv1]; apply RingHom.ext; intro y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact RingHom.congr_fun (htrC_alpha d) (Ideal.Quotient.mk (J ^ (d + 1)) a)
    · rw [RingHom.comp_assoc, hinv2]; ext s; exact RingHom.congr_fun (htrC_gamma d) s
  refine ⟨fun y => ?_, le_antisymm ?_ hKd_le⟩
  · obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (invD y)
    exact ⟨z, by have h0 := RingHom.congr_fun hright y; rw [RingHom.comp_apply, ← hz] at h0; exact h0⟩
  · intro z hz
    refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
    rw [← RingHom.congr_fun hleft z, RingHom.comp_apply, show trC d z = 0 from hz, map_zero]

private lemma eqQuot_univ {R A R0 : Type u} [CommRing R] [CommRing A] [CommRing R0]
    [Algebra R R0] {J I : Ideal A} [Algebra R (A ⧸ I)]
    {F : Scheme.{u}ᵒᵖ ⥤ Type u} {U : Scheme.{u}}
    (p : F ⟶ yoneda.obj (Spec (CommRingCat.of R))) (f : U ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of R0) ⟶ U)
    (pbEquiv : ∀ (T : Type u) [CommRing T],
      { pr : F.obj (op (Spec (CommRingCat.of T))) × (Spec (CommRingCat.of T) ⟶ U) //
          p.app (op (Spec (CommRingCat.of T))) pr.1 = pr.2 ≫ f } ≃
        { phi : A →+* T // ∀ a ∈ J, IsNilpotent (phi a) })
    (hpb_nat : ∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2] (h : T1 →+* T2)
      (pr : { pr : F.obj (op (Spec (CommRingCat.of T1))) × (Spec (CommRingCat.of T1) ⟶ U) //
          p.app (op (Spec (CommRingCat.of T1))) pr.1 = pr.2 ≫ f })
      (hpf : p.app (op (Spec (CommRingCat.of T2))) (F.map (specHom h).op pr.1.1) =
          (specHom h ≫ pr.1.2) ≫ f),
      (pbEquiv T2 ⟨(F.map (specHom h).op pr.1.1, specHom h ≫ pr.1.2), hpf⟩).1 =
        h.comp (pbEquiv T1 pr).1)
    (pt : { pr : F.obj (op (Spec (CommRingCat.of (A ⧸ I)))) ×
        (Spec (CommRingCat.of (A ⧸ I)) ⟶ U) //
        p.app (op (Spec (CommRingCat.of (A ⧸ I)))) pr.1 = pr.2 ≫ f })
    (hpt : (pbEquiv (A ⧸ I) pt).1 = Ideal.Quotient.mk I)
    (hcond2 : p.app (op (Spec (CommRingCat.of ((A ⧸ I) ⊗[R] R0))))
        (F.map (specHom (Algebra.TensorProduct.includeLeft :
          (A ⧸ I) →ₐ[R] (A ⧸ I) ⊗[R] R0).toRingHom).op pt.1.1) =
      (specHom (Algebra.TensorProduct.includeRight :
        R0 →ₐ[R] (A ⧸ I) ⊗[R] R0).toRingHom ≫ j) ≫ f)
    {T : Type u} [CommRing T] (alpha : A ⧸ I →+* T) (g : R0 →+* T)
    (hcomp : alpha.comp (algebraMap R (A ⧸ I)) = g.comp (algebraMap R R0))
    (hgeom : specHom alpha ≫ pt.1.2 = specHom g ≫ j) :
    let inl : (A ⧸ I) →+* (A ⧸ I) ⊗[R] R0 := Algebra.TensorProduct.includeLeft.toRingHom
    let inr : R0 →+* (A ⧸ I) ⊗[R] R0 := Algebra.TensorProduct.includeRight.toRingHom
    let phi1 : A →+* (A ⧸ I) ⊗[R] R0 := inl.comp (Ideal.Quotient.mk I)
    let phi2 : A →+* (A ⧸ I) ⊗[R] R0 :=
      (pbEquiv ((A ⧸ I) ⊗[R] R0) ⟨(F.map (specHom inl).op pt.1.1, specHom inr ≫ j), hcond2⟩).1
    let eqId : Ideal ((A ⧸ I) ⊗[R] R0) := Ideal.span (Set.range fun a : A => phi1 a - phi2 a)
    ∃! psi : ((A ⧸ I) ⊗[R] R0) ⧸ eqId →+* T,
      psi.comp ((Ideal.Quotient.mk eqId).comp inl) = alpha ∧
      psi.comp ((Ideal.Quotient.mk eqId).comp inr) = g := by
  intro inl inr phi1 phi2 eqId
  obtain ⟨liftD, hliftD⟩ := tensor_ringHom_lift (R := R) alpha g
    (fun r0 => RingHom.congr_fun hcomp r0)
  have hl1 : liftD.comp inl = alpha := by
    apply RingHom.ext; intro y; change liftD (y ⊗ₜ 1) = _; rw [hliftD, map_one, mul_one]
  have hl2 : liftD.comp inr = g := by
    ext y; change liftD (1 ⊗ₜ y) = _; rw [hliftD, map_one, one_mul]
  have hvan : eqId ≤ RingHom.ker liftD := by
    rw [Ideal.span_le]; rintro _ ⟨a, rfl⟩
    change liftD (phi1 a - phi2 a) = 0; rw [map_sub, sub_eq_zero]
    have hpf1 : p.app (op (Spec (CommRingCat.of T)))
        (F.map (specHom liftD).op (F.map (specHom inl).op pt.1.1)) =
        (specHom liftD ≫ specHom inr ≫ j) ≫ f := by
      have hn : p.app (op (Spec (CommRingCat.of T)))
          (F.map (specHom liftD).op (F.map (specHom inl).op pt.1.1)) =
          specHom liftD ≫ p.app (op (Spec (CommRingCat.of ((A ⧸ I) ⊗[R] R0))))
            (F.map (specHom inl).op pt.1.1) :=
        ConcreteCategory.congr_hom (p.naturality (specHom liftD).op)
          (F.map (specHom inl).op pt.1.1)
      exact hn.trans (by rw [hcond2, ← Category.assoc, ← Category.assoc, Category.assoc])
    have hnat := (hpb_nat liftD ⟨(F.map (specHom inl).op pt.1.1, specHom inr ≫ j), hcond2⟩ hpf1).symm
    have hfst : F.map (specHom liftD).op (F.map (specHom inl).op pt.1.1) =
        F.map (specHom alpha).op pt.1.1 := by
      rw [← types_comp_apply (F.map (specHom inl).op), ← Functor.map_comp, ← op_comp,
        ← specHom_comp, hl1]
    have hsnd : specHom liftD ≫ specHom inr ≫ j = specHom alpha ≫ pt.1.2 := by
      rw [← Category.assoc, ← specHom_comp, hl2, hgeom]
    have hpf2 : p.app (op (Spec (CommRingCat.of T))) (F.map (specHom alpha).op pt.1.1) =
        (specHom alpha ≫ pt.1.2) ≫ f := by
      have hn : p.app (op (Spec (CommRingCat.of T))) (F.map (specHom alpha).op pt.1.1) =
          specHom alpha ≫ p.app (op (Spec (CommRingCat.of (A ⧸ I)))) pt.1.1 :=
        ConcreteCategory.congr_hom (p.naturality (specHom alpha).op) pt.1.1
      exact hn.trans (by rw [pt.2, Category.assoc])
    have h2eq : liftD.comp phi2 = alpha.comp (Ideal.Quotient.mk I) := by
      have hsub : (⟨(F.map (specHom liftD).op (F.map (specHom inl).op pt.1.1),
          specHom liftD ≫ specHom inr ≫ j), hpf1⟩ :
          { pr : F.obj (op (Spec (CommRingCat.of T))) × (Spec (CommRingCat.of T) ⟶ U) //
              p.app (op (Spec (CommRingCat.of T))) pr.1 = pr.2 ≫ f }) =
          ⟨(F.map (specHom alpha).op pt.1.1, specHom alpha ≫ pt.1.2), hpf2⟩ :=
        Subtype.ext (Prod.ext hfst hsnd)
      rw [hnat, hsub, hpb_nat alpha pt hpf2, hpt]
    exact (RingHom.congr_fun (show liftD.comp phi1 = alpha.comp (Ideal.Quotient.mk I) by
      rw [← RingHom.comp_assoc, hl1]) a).trans (RingHom.congr_fun h2eq a).symm
  refine ⟨Ideal.Quotient.lift eqId liftD hvan, ⟨hl1, hl2⟩, fun psi' ⟨hp1, hp2⟩ => ?_⟩
  apply RingHom.ext; intro z; obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  change psi' (Ideal.Quotient.mk eqId w) = liftD w
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul y s =>
    rw [show (y ⊗ₜ[R] s : (A ⧸ I) ⊗[R] R0) = inl y * inr s by
          change y ⊗ₜ[R] s = (y ⊗ₜ[R] 1) * (1 ⊗ₜ[R] s)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul],
      map_mul, map_mul, map_mul]
    exact congr_arg₂ (· * ·)
      ((RingHom.congr_fun hp1 y).trans (RingHom.congr_fun hl1 y).symm)
      ((RingHom.congr_fun hp2 s).trans (RingHom.congr_fun hl2 s).symm)
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

private lemma eqQuot_geom {R A R0 : Type u} [CommRing R] [CommRing A] [CommRing R0]
    [Algebra R R0] {J I : Ideal A} [Algebra R (A ⧸ I)]
    {F : Scheme.{u}ᵒᵖ ⥤ Type u} {U : Scheme.{u}}
    (p : F ⟶ yoneda.obj (Spec (CommRingCat.of R))) (f : U ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of R0) ⟶ U) (hjf : j ≫ f = specHom (algebraMap R R0))
    (pbEquiv : ∀ (T : Type u) [CommRing T],
      { pr : F.obj (op (Spec (CommRingCat.of T))) × (Spec (CommRingCat.of T) ⟶ U) //
          p.app (op (Spec (CommRingCat.of T))) pr.1 = pr.2 ≫ f } ≃
        { phi : A →+* T // ∀ a ∈ J, IsNilpotent (phi a) })
    (hpb_nat : ∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2] (h : T1 →+* T2)
      (pr : { pr : F.obj (op (Spec (CommRingCat.of T1))) × (Spec (CommRingCat.of T1) ⟶ U) //
          p.app (op (Spec (CommRingCat.of T1))) pr.1 = pr.2 ≫ f })
      (hpf : p.app (op (Spec (CommRingCat.of T2))) (F.map (specHom h).op pr.1.1) =
          (specHom h ≫ pr.1.2) ≫ f),
      (pbEquiv T2 ⟨(F.map (specHom h).op pr.1.1, specHom h ≫ pr.1.2), hpf⟩).1 =
        h.comp (pbEquiv T1 pr).1)
    (pt : { pr : F.obj (op (Spec (CommRingCat.of (A ⧸ I)))) ×
        (Spec (CommRingCat.of (A ⧸ I)) ⟶ U) //
        p.app (op (Spec (CommRingCat.of (A ⧸ I)))) pr.1 = pr.2 ≫ f })
    (hrn : pt.1.2 ≫ f = specHom (algebraMap R (A ⧸ I)))
    (hpt : (pbEquiv (A ⧸ I) pt).1 = Ideal.Quotient.mk I)
    (hcond2 : p.app (op (Spec (CommRingCat.of ((A ⧸ I) ⊗[R] R0))))
        (F.map (specHom (Algebra.TensorProduct.includeLeft :
          (A ⧸ I) →ₐ[R] (A ⧸ I) ⊗[R] R0).toRingHom).op pt.1.1) =
      (specHom (Algebra.TensorProduct.includeRight :
        R0 →ₐ[R] (A ⧸ I) ⊗[R] R0).toRingHom ≫ j) ≫ f)
    : ∃ (C0 : Type u) (c0 : CommRing C0)
        (aC : @RingHom (A ⧸ I) C0 _ c0.toCommSemiring.toSemiring.toNonAssocSemiring)
        (gC : @RingHom R0 C0 _ c0.toCommSemiring.toSemiring.toNonAssocSemiring),
        let _ : CommRing C0 := c0
        aC.comp (algebraMap R (A ⧸ I)) = gC.comp (algebraMap R R0) ∧
        specHom aC ≫ pt.1.2 = specHom gC ≫ j ∧
        (∀ {T : Type u} [CommRing T] (alpha : A ⧸ I →+* T) (g : R0 →+* T),
          alpha.comp (algebraMap R (A ⧸ I)) = g.comp (algebraMap R R0) →
          specHom alpha ≫ pt.1.2 = specHom g ≫ j →
          ∃! psi : C0 →+* T, psi.comp aC = alpha ∧ psi.comp gC = g) ∧
        (∀ z : C0, z ∈ Subring.closure
          (Set.range (fun a : A => aC (Ideal.Quotient.mk I a)) ∪ Set.range gC)) := by
  let inl : (A ⧸ I) →+* (A ⧸ I) ⊗[R] R0 :=
    (Algebra.TensorProduct.includeLeft : (A ⧸ I) →ₐ[R] (A ⧸ I) ⊗[R] R0).toRingHom
  let inr : R0 →+* (A ⧸ I) ⊗[R] R0 :=
    (Algebra.TensorProduct.includeRight : R0 →ₐ[R] (A ⧸ I) ⊗[R] R0).toRingHom
  let eqId : Ideal ((A ⧸ I) ⊗[R] R0) := Ideal.span (Set.range fun a : A =>
    inl (Ideal.Quotient.mk I a) -
      (pbEquiv ((A ⧸ I) ⊗[R] R0) ⟨(F.map (specHom inl).op pt.1.1, specHom inr ≫ j), hcond2⟩).1 a)
  let qEq : ((A ⧸ I) ⊗[R] R0) →+* (((A ⧸ I) ⊗[R] R0) ⧸ eqId) := Ideal.Quotient.mk eqId
  let aC : (A ⧸ I) →+* (((A ⧸ I) ⊗[R] R0) ⧸ eqId) := qEq.comp inl
  let gC : R0 →+* (((A ⧸ I) ⊗[R] R0) ⧸ eqId) := qEq.comp inr
  let prD : { pr : F.obj _ × _ // p.app _ pr.1 = pr.2 ≫ f } :=
    ⟨(F.map (specHom inl).op pt.1.1, specHom inr ≫ j), hcond2⟩
  let Q : Type u := ((A ⧸ I) ⊗[R] R0) ⧸ eqId
  let qCr : CommRing Q := Ideal.Quotient.commRing eqId
  let aCr : (A ⧸ I) →+* Q :=
    { toFun := aC.toFun, map_one' := aC.map_one', map_mul' := aC.map_mul',
      map_zero' := aC.map_zero', map_add' := aC.map_add' }
  let gCr : R0 →+* Q :=
    { toFun := gC.toFun, map_one' := gC.map_one', map_mul' := gC.map_mul',
      map_zero' := gC.map_zero', map_add' := gC.map_add' }
  let qEqr : ((A ⧸ I) ⊗[R] R0) →+* Q :=
    { toFun := qEq.toFun, map_one' := qEq.map_one', map_mul' := qEq.map_mul',
      map_zero' := qEq.map_zero', map_add' := qEq.map_add' }
  have hq12 : qEqr.comp (inl.comp (Ideal.Quotient.mk I)) = qEqr.comp (pbEquiv _ prD).1 := by
    apply RingHom.ext; intro a
    change qEq (inl (Ideal.Quotient.mk I a)) = qEq ((pbEquiv _ prD).1 a)
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨a, rfl⟩
  have hpfL : p.app (op (Spec (CommRingCat.of Q)))
      (F.map (@specHom _ Q _ qCr aCr).op pt.1.1) = (@specHom _ Q _ qCr aCr ≫ pt.1.2) ≫ f := by
    have hn : p.app (op (Spec (CommRingCat.of Q))) (F.map (@specHom _ Q _ qCr aCr).op pt.1.1) =
        @specHom _ Q _ qCr aCr ≫ p.app (op (Spec (CommRingCat.of (A ⧸ I)))) pt.1.1 :=
      ConcreteCategory.congr_hom (p.naturality (@specHom _ Q _ qCr aCr).op) pt.1.1
    exact hn.trans (by rw [pt.2, Category.assoc])
  have hleft : (@pbEquiv Q qCr
      ⟨(F.map (@specHom _ Q _ qCr aCr).op pt.1.1, @specHom _ Q _ qCr aCr ≫ pt.1.2), hpfL⟩).1 =
      qEqr.comp (inl.comp (Ideal.Quotient.mk I)) := by
    rw [@hpb_nat _ Q _ qCr aCr pt hpfL, hpt]; rfl
  have hag : aC.comp (algebraMap R (A ⧸ I)) = gC.comp (algebraMap R R0) := by
    apply RingHom.ext; intro r0
    exact congr_arg qEq
      (((Algebra.TensorProduct.includeLeft : (A ⧸ I) →ₐ[R] _).commutes r0).trans
        ((Algebra.TensorProduct.includeRight : R0 →ₐ[R] _).commutes r0).symm)
  have hagr : aCr.comp (algebraMap R (A ⧸ I)) = gCr.comp (algebraMap R R0) :=
    RingHom.ext fun r0 => RingHom.congr_fun hag r0
  have hpfR : p.app (op (Spec (CommRingCat.of Q)))
      (F.map (@specHom _ Q _ qCr aCr).op pt.1.1) = (@specHom _ Q _ qCr gCr ≫ j) ≫ f := by
    rw [hpfL, Category.assoc, hrn, ← @specHom_comp _ _ Q _ _ qCr, hagr,
        @specHom_comp _ _ Q _ _ qCr, Category.assoc, hjf]
  have hpfD : p.app (op (Spec (CommRingCat.of Q)))
      (F.map (@specHom _ Q _ qCr qEqr).op prD.1.1) = (@specHom _ Q _ qCr qEqr ≫ prD.1.2) ≫ f := by
    have hn : p.app (op (Spec (CommRingCat.of Q))) (F.map (@specHom _ Q _ qCr qEqr).op prD.1.1) =
        @specHom _ Q _ qCr qEqr ≫ p.app (op (Spec (CommRingCat.of ((A ⧸ I) ⊗[R] R0)))) prD.1.1 :=
      ConcreteCategory.congr_hom (p.naturality (@specHom _ Q _ qCr qEqr).op) prD.1.1
    exact hn.trans
      ((congr_arg (@specHom _ Q _ qCr qEqr ≫ ·) hcond2).trans (Category.assoc _ _ _).symm)
  have hfst : F.map (@specHom _ Q _ qCr qEqr).op prD.1.1 =
      F.map (@specHom _ Q _ qCr aCr).op pt.1.1 := by
    have hsp : @specHom _ Q _ qCr qEqr ≫ specHom inl = @specHom _ Q _ qCr aCr :=
      (@specHom_comp _ _ Q _ _ qCr inl qEqr).symm
    rw [← types_comp_apply (F.map (specHom inl).op), ← Functor.map_comp, ← op_comp, hsp]
  have hsnd : @specHom _ Q _ qCr qEqr ≫ prD.1.2 = @specHom _ Q _ qCr gCr ≫ j := by
    have hsp : @specHom _ Q _ qCr qEqr ≫ specHom inr = @specHom _ Q _ qCr gCr :=
      (@specHom_comp _ _ Q _ _ qCr inr qEqr).symm
    change @specHom _ Q _ qCr qEqr ≫ specHom inr ≫ j = _
    rw [← Category.assoc, hsp]
  have hright : (@pbEquiv Q qCr
      ⟨(F.map (@specHom _ Q _ qCr aCr).op pt.1.1, @specHom _ Q _ qCr gCr ≫ j), hpfR⟩).1 =
      qEqr.comp (pbEquiv _ prD).1 := by
    rw [← @hpb_nat _ Q _ qCr qEqr prD hpfD]
    exact congr_arg Subtype.val (congr_arg (@pbEquiv Q qCr)
      (Subtype.ext (Prod.ext hfst.symm hsnd.symm)))
  have hgeom0 : @specHom _ Q _ qCr aCr ≫ pt.1.2 = @specHom _ Q _ qCr gCr ≫ j :=
    congr_arg (fun z => z.1.2)
      ((@pbEquiv Q qCr).injective (Subtype.ext (hleft.trans (hq12.trans hright.symm))))
  refine ⟨Q, qCr, aCr, gCr, hagr, hgeom0,
    fun alpha g hc hg => eqQuot_univ p f j pbEquiv hpb_nat pt hpt hcond2 alpha g hc hg,
    fun z => ?_⟩
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Subring.zero_mem _
  | tmul y0 s0 =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y0
    have hm : qEq (Ideal.Quotient.mk I a ⊗ₜ[R] s0) = aC (Ideal.Quotient.mk I a) * gC s0 := by
      change qEq (Ideal.Quotient.mk I a ⊗ₜ[R] s0) =
        qEq (Ideal.Quotient.mk I a ⊗ₜ[R] 1) * qEq (1 ⊗ₜ[R] s0)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hm]
    exact Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨a, rfl⟩))
      (Subring.subset_closure (Or.inr ⟨s0, rfl⟩))
  | add u v hu hv => rw [map_add]; exact Subring.add_mem _ hu hv

private lemma restrict_to_affine_invLim {R R0 A : Type u}
    [CommRing R] [CommRing R0] [Algebra R R0] [CommRing A]
    {J : Ideal A} {r : ℕ} (gA : Fin r → A) (hgA : Ideal.span (Set.range gA) = J)
    {U : Scheme.{u}}
    (un : ∀ n, Spec (CommRingCat.of (A ⧸ J ^ n)) ⟶ U)
    (rn : ∀ n, R →+* A ⧸ J ^ n)
    (hfac_un : ∀ {n m : ℕ} (h : n ≤ m),
      specHom (Ideal.Quotient.factor (Ideal.pow_le_pow_right h)) ≫ un m = un n)
    (hfac_rn : ∀ {n m : ℕ} (h : n ≤ m),
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right h)).comp (rn m) = rn n)
    (j : Spec (CommRingCat.of R0) ⟶ U)
    (Csys : ℕ → Type u) [∀ n, CommRing (Csys n)]
    (alphaC : ∀ n, A ⧸ J ^ n →+* Csys n) (gammaC : ∀ n, R0 →+* Csys n)
    (hagC : ∀ n, (alphaC n).comp (rn n) = (gammaC n).comp (algebraMap R R0))
    (hC_geom : ∀ n, specHom (alphaC n) ≫ un n = specHom (gammaC n) ≫ j)
    (hCsys_univ : ∀ (n : ℕ) {T : Type u} [CommRing T] (alpha : A ⧸ J ^ n →+* T) (g : R0 →+* T),
      alpha.comp (rn n) = g.comp (algebraMap R R0) →
      specHom alpha ≫ un n = specHom g ≫ j →
      ∃! psi : Csys n →+* T, psi.comp (alphaC n) = alpha ∧ psi.comp (gammaC n) = g) :
    ∃ (trC : ∀ n, Csys (n + 1) →+* Csys n),
      (∀ n, Function.Surjective (trC n)) ∧
      ∃ (sigma : A →+* InvLim Csys trC) (algC : Algebra R0 (InvLim Csys trC))
        (L : Ideal (InvLim Csys trC)),
        (∀ n, (InvLim.proj n).comp sigma = (alphaC n).comp (Ideal.Quotient.mk (J ^ n))) ∧
        (∀ n, (InvLim.proj n).comp (@algebraMap R0 (InvLim Csys trC) _ _ algC) = gammaC n) ∧
        IsFGAdic (InvLim Csys trC) L ∧
        (∀ n, RingHom.ker (InvLim.proj (C := Csys) (tr := trC) n) = L ^ n) := by
  obtain ⟨trC, htrC⟩ := Classical.axiomOfChoice fun n =>
    (hCsys_univ (n + 1)
      ((alphaC n).comp (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))))
      (gammaC n)
      (by rw [RingHom.comp_assoc, hfac_rn (Nat.le_succ n)]; exact hagC n)
      (by rw [specHom_comp, Category.assoc, hfac_un (Nat.le_succ n), hC_geom n])).exists
  let sigmaA (n : ℕ) : A →+* Csys n := (alphaC n).comp (Ideal.Quotient.mk (J ^ n))
  have hsk := eqSys_tr_surj_ker un rn hfac_un hfac_rn j Csys alphaC gammaC hagC
    hC_geom hCsys_univ trC (fun n => (htrC n).1) (fun n => (htrC n).2)
  let sigma : A →+* InvLim Csys trC := InvLim.lift sigmaA
    (fun n a => RingHom.congr_fun (htrC n).1 (Ideal.Quotient.mk (J ^ (n + 1)) a))
  let algC : Algebra R0 (InvLim Csys trC) := RingHom.toAlgebra (InvLim.lift gammaC
    (fun n s => RingHom.congr_fun (htrC n).2 s))
  let gC : Fin r → InvLim Csys trC := fun i => sigma (gA i)
  have hLmap : Ideal.span (Set.range gC) = J.map sigma := by
    rw [← hgA, Ideal.map_span]; congr 1; ext y; simp [gC]
  have hvanC : ∀ n, (Ideal.span (Set.range gC)) ^ n ≤
      RingHom.ker (InvLim.proj (C := Csys) (tr := trC) n) := fun n => by
    rw [hLmap, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]; intro a ha
    change alphaC n (Ideal.Quotient.mk (J ^ n) a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hkerC : ∀ (d : ℕ) (z : Csys (d + 1)), trC d z = 0 →
      ∃ c : (Fin d → Fin r) → Csys (d + 1),
        z = ∑ e, c e * ∏ k, InvLim.proj (d + 1) (gC (e k)) := fun d z hz => by
    have hmem : z ∈ (Ideal.span (Set.range fun i => sigmaA (d + 1) (gA i))) ^ d := by
      have h0 : z ∈ (J ^ d).map (sigmaA (d + 1)) := (hsk d).2 ▸ hz
      have hgen : (J ^ d).map (sigmaA (d + 1)) =
          (Ideal.span (Set.range fun i => sigmaA (d + 1) (gA i))) ^ d := by
        rw [Ideal.map_pow, ← hgA, Ideal.map_span]; congr 2; ext y; simp
      exact hgen ▸ h0
    exact fg_pow_span_surj (fun i => sigmaA (d + 1) (gA i)) d hmem
  have htel := telescoping_invLim trC (fun n => (hsk n).1) gC hvanC hkerC
  exact ⟨trC, fun n => (hsk n).1, sigma, algC, Ideal.span (Set.range gC),
    fun _ => rfl, fun _ => rfl, htel.2, htel.1⟩

private lemma eqQuot_hcond2 {R R0 A : Type u} [CommRing R] [CommRing R0] [Algebra R R0]
    [CommRing A] {I : Ideal A}
    {F : Scheme.{u}ᵒᵖ ⥤ Type u} {U : Scheme.{u}}
    (p : F ⟶ yoneda.obj (Spec (CommRingCat.of R))) (f : U ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of R0) ⟶ U) (hjf : j ≫ f = specHom (algebraMap R R0))
    (x : F.obj (op (Spec (CommRingCat.of (A ⧸ I)))))
    (u : Spec (CommRingCat.of (A ⧸ I)) ⟶ U) (hpx : p.app _ x = u ≫ f) :
    let _ : Algebra R (A ⧸ I) := RingHom.toAlgebra (ringHomOfSpec (u ≫ f))
    p.app (op (Spec (CommRingCat.of ((A ⧸ I) ⊗[R] R0))))
      (F.map (specHom (Algebra.TensorProduct.includeLeft :
        (A ⧸ I) →ₐ[R] (A ⧸ I) ⊗[R] R0).toRingHom).op x) =
      (specHom (Algebra.TensorProduct.includeRight :
        R0 →ₐ[R] (A ⧸ I) ⊗[R] R0).toRingHom ≫ j) ≫ f := by
  let rI : R →+* A ⧸ I := ringHomOfSpec (u ≫ f)
  let _ : Algebra R (A ⧸ I) := RingHom.toAlgebra rI
  let inl := (Algebra.TensorProduct.includeLeft : (A ⧸ I) →ₐ[R] (A ⧸ I) ⊗[R] R0).toRingHom
  let inr := (Algebra.TensorProduct.includeRight : R0 →ₐ[R] (A ⧸ I) ⊗[R] R0).toRingHom
  have hn : p.app (op (Spec (CommRingCat.of ((A ⧸ I) ⊗[R] R0)))) (F.map (specHom inl).op x) =
      specHom inl ≫ p.app (op (Spec (CommRingCat.of (A ⧸ I)))) x :=
    ConcreteCategory.congr_hom (p.naturality (specHom inl).op) x
  have hinlr : inl.comp rI = inr.comp (algebraMap R R0) := RingHom.ext fun r0 =>
    ((Algebra.TensorProduct.includeLeft : (A ⧸ I) →ₐ[R] _).commutes r0).trans
      ((Algebra.TensorProduct.includeRight : R0 →ₐ[R] _).commutes r0).symm
  refine hn.trans ((congr_arg (specHom inl ≫ ·) (hpx.trans (specHom_ringHom _).symm)).trans ?_)
  change specHom inl ≫ specHom rI = (specHom inr ≫ j) ≫ f
  rw [← specHom_comp, hinlr, specHom_comp, Category.assoc, hjf]

private lemma fg_fin_span {A : Type u} [CommRing A] {J : Ideal A} (hJfg : J.FG) :
    ∃ (r : ℕ) (gA : Fin r → A), Ideal.span (Set.range gA) = J := by
  classical
  obtain ⟨SJ, hSJ⟩ := hJfg
  refine ⟨Fintype.card SJ, fun i => ((Fintype.equivFin SJ).symm i).1, ?_⟩
  rw [← hSJ]; congr 1; ext a; simp only [Set.mem_range, Finset.mem_coe]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ ((Fintype.equivFin SJ).symm i).2,
    fun ha => ⟨(Fintype.equivFin SJ) ⟨a, ha⟩,
      congr_arg Subtype.val ((Fintype.equivFin SJ).symm_apply_apply ⟨a, ha⟩)⟩⟩

private lemma restrict_to_affine_of_pb {R R0 A : Type u}
    [CommRing R] [CommRing R0] [Algebra R R0] [CommRing A]
    {J : Ideal A} (hJfg : J.FG)
    {F : Scheme.{u}ᵒᵖ ⥤ Type u} {U : Scheme.{u}}
    (p : F ⟶ yoneda.obj (Spec (CommRingCat.of R))) (f : U ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of R0) ⟶ U) (hjf : j ≫ f = specHom (algebraMap R R0))
    (pbEquiv : ∀ (T : Type u) [CommRing T],
      { pr : F.obj (op (Spec (CommRingCat.of T))) × (Spec (CommRingCat.of T) ⟶ U) //
          p.app (op (Spec (CommRingCat.of T))) pr.1 = pr.2 ≫ f } ≃
        { phi : A →+* T // ∀ a ∈ J, IsNilpotent (phi a) })
    (hpb_nat : ∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2] (h : T1 →+* T2)
      (pr : { pr : F.obj (op (Spec (CommRingCat.of T1))) × (Spec (CommRingCat.of T1) ⟶ U) //
          p.app (op (Spec (CommRingCat.of T1))) pr.1 = pr.2 ≫ f })
      (hpf : p.app (op (Spec (CommRingCat.of T2))) (F.map (specHom h).op pr.1.1) =
          (specHom h ≫ pr.1.2) ≫ f),
      (pbEquiv T2 ⟨(F.map (specHom h).op pr.1.1, specHom h ≫ pr.1.2), hpf⟩).1 =
        h.comp (pbEquiv T1 pr).1)
    (hpb_symm_nat : ∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2] (h : T1 →+* T2)
      (q : { phi : A →+* T1 // ∀ a ∈ J, IsNilpotent (phi a) }),
      ((pbEquiv T2).symm ⟨h.comp q.1, fun a ha => (q.2 a ha).map h⟩).1 =
        (F.map (specHom h).op ((pbEquiv T1).symm q).1.1,
         specHom h ≫ ((pbEquiv T1).symm q).1.2))
    (Csys : ℕ → Type u) [∀ n, CommRing (Csys n)]
    (alphaC : ∀ n, A ⧸ J ^ n →+* Csys n) (gammaC : ∀ n, R0 →+* Csys n)
    (hagC : ∀ n,
      let qn : { phi : A →+* A ⧸ J ^ n // ∀ a ∈ J, IsNilpotent (phi a) } :=
        ⟨Ideal.Quotient.mk (J ^ n), fun a ha =>
          ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n)]⟩⟩
      (alphaC n).comp (ringHomOfSpec (((pbEquiv (A ⧸ J ^ n)).symm qn).1.2 ≫ f)) =
        (gammaC n).comp (algebraMap R R0))
    (hC_geom : ∀ n,
      let qn : { phi : A →+* A ⧸ J ^ n // ∀ a ∈ J, IsNilpotent (phi a) } :=
        ⟨Ideal.Quotient.mk (J ^ n), fun a ha =>
          ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n)]⟩⟩
      specHom (alphaC n) ≫ ((pbEquiv (A ⧸ J ^ n)).symm qn).1.2 = specHom (gammaC n) ≫ j)
    (hCsys_univ : ∀ (n : ℕ) {T : Type u} [CommRing T] (alpha : A ⧸ J ^ n →+* T) (g : R0 →+* T),
      let qn : { phi : A →+* A ⧸ J ^ n // ∀ a ∈ J, IsNilpotent (phi a) } :=
        ⟨Ideal.Quotient.mk (J ^ n), fun a ha =>
          ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n)]⟩⟩
      alpha.comp (ringHomOfSpec (((pbEquiv (A ⧸ J ^ n)).symm qn).1.2 ≫ f)) =
        g.comp (algebraMap R R0) →
      specHom alpha ≫ ((pbEquiv (A ⧸ J ^ n)).symm qn).1.2 = specHom g ≫ j →
      ∃! psi : Csys n →+* T, psi.comp (alphaC n) = alpha ∧ psi.comp (gammaC n) = g)
    (hCsys_span : ∀ n (z : Csys n), z ∈ Subring.closure
      (Set.range (fun a : A => alphaC n (Ideal.Quotient.mk (J ^ n) a)) ∪ Set.range (gammaC n))) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R0 C) (L : Ideal C),
      IsFGAdic C L ∧
      ∃ rep : ∀ (T : Type u) [CommRing T] (g : R0 →+* T),
          FiberPt F p (specHom (algebraMap R R0)) T (specHom g) ≃ SpfHom L T g,
        ∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2] (g : R0 →+* T1) (h : T1 →+* T2)
          (x : FiberPt F p (specHom (algebraMap R R0)) T1 (specHom g)),
          (rep T2 (h.comp g) (FiberPt.map p (specHom (algebraMap R R0)) h
            (specHom_comp g h).symm x)).1 = h.comp (rep T1 g x).1 := by
  obtain ⟨r, gA, hgA⟩ := fg_fin_span hJfg
  let qn (n : ℕ) : { phi : A →+* A ⧸ J ^ n // ∀ a ∈ J, IsNilpotent (phi a) } :=
    ⟨Ideal.Quotient.mk (J ^ n), fun a ha =>
      ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n)]⟩⟩
  let un (n : ℕ) : Spec (CommRingCat.of (A ⧸ J ^ n)) ⟶ U := ((pbEquiv (A ⧸ J ^ n)).symm (qn n)).1.2
  let rn (n : ℕ) : R →+* A ⧸ J ^ n := ringHomOfSpec (un n ≫ f)
  have hfac_un : ∀ {n m : ℕ} (h : n ≤ m),
      specHom (Ideal.Quotient.factor (Ideal.pow_le_pow_right h)) ≫ un m = un n := fun {n m} h => by
    let fac : A ⧸ J ^ m →+* A ⧸ J ^ n := Ideal.Quotient.factor (Ideal.pow_le_pow_right h)
    have h1 := congr_arg Prod.snd (hpb_symm_nat fac (qn m))
    have h2 : (⟨fac.comp (qn m).1, fun a ha => ((qn m).2 a ha).map fac⟩ :
        { phi : A →+* A ⧸ J ^ n // ∀ a ∈ J, IsNilpotent (phi a) }) = qn n :=
      Subtype.ext (RingHom.ext fun _ => rfl)
    exact h1.symm.trans (congr_arg (fun q => ((pbEquiv (A ⧸ J ^ n)).symm q).1.2) h2)
  have hfac_rn : ∀ {n m : ℕ} (h : n ≤ m),
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right h)).comp (rn m) = rn n := fun {n m} h => by
    have hs : specHom ((Ideal.Quotient.factor (Ideal.pow_le_pow_right h)).comp (rn m)) =
        un n ≫ f := by
      rw [specHom_comp, specHom_ringHom (un m ≫ f), ← Category.assoc, hfac_un h]
    exact (@ringHom_specHom R (A ⧸ J ^ n) _ _ ((Ideal.Quotient.factor (Ideal.pow_le_pow_right h)).comp (rn m))).symm.trans (congr_arg ringHomOfSpec hs)
  obtain ⟨trC, hsurjC, sigma, algC, L, hsigP, hgamP, hL_adic, hkerC_eq⟩ :=
    restrict_to_affine_invLim gA hgA un rn hfac_un hfac_rn j Csys alphaC gammaC hagC
      hC_geom hCsys_univ
  let _ : Algebra R0 (InvLim Csys trC) := algC
  have hspan : ∀ (M : ℕ) (z : Csys M),
      z ∈ Subring.closure (Set.range (fun a => InvLim.proj M (sigma a)) ∪
        Set.range (fun s => InvLim.proj M (algebraMap R0 (InvLim Csys trC) s))) :=
    fun M z => Subring.closure_mono
      (by rintro _ (⟨a, rfl⟩ | ⟨s, rfl⟩)
          · exact Or.inl ⟨a, RingHom.congr_fun (hsigP M) a⟩
          · exact Or.inr ⟨s, RingHom.congr_fun (hgamP M) s⟩)
      (hCsys_span M z)
  obtain ⟨rep, hrep_nat⟩ :=
    restrict_to_affine_rep hJfg p f j hjf pbEquiv hpb_nat hpb_symm_nat Csys trC hsurjC
      alphaC gammaC hCsys_univ hC_geom sigma hsigP hgamP hspan L hL_adic hkerC_eq
  exact ⟨InvLim Csys trC, inferInstance, algC, L, hL_adic, rep, hrep_nat⟩

private lemma restrict_to_affine_adic {R R0 : Type u} [CommRing R] [CommRing R0] [Algebra R R0]
    {F : Scheme.{u}ᵒᵖ ⥤ Type u} {U : Scheme.{u}}
    (p : F ⟶ yoneda.obj (Spec (CommRingCat.of R))) (f : U ⟶ Spec (CommRingCat.of R))
    (j : Spec (CommRingCat.of R0) ⟶ U)
    (hjf : j ≫ f = specHom (algebraMap R R0))
    (haff : IsFormalAffine (restrictAlong p f)) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R0 C) (L : Ideal C),
      IsFGAdic C L ∧
      ∃ rep : ∀ (T : Type u) [CommRing T] (g : R0 →+* T),
          FiberPt F p (specHom (algebraMap R R0)) T (specHom g) ≃ SpfHom L T g,
        ∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2] (g : R0 →+* T1) (h : T1 →+* T2)
          (x : FiberPt F p (specHom (algebraMap R R0)) T1 (specHom g)),
          (rep T2 (h.comp g) (FiberPt.map p (specHom (algebraMap R R0)) h
            (specHom_comp g h).symm x)).1 = h.comp (rep T1 g x).1 := by
  obtain ⟨A, hAcr, J, hJfg, pbEquiv, hpb_nat, hpb_symm_nat⟩ :=
    formalAffine_pullback_rep p f haff
  let _ : CommRing A := hAcr
  have hstep := fun n : ℕ =>
    let qn : { phi : A →+* A ⧸ J ^ n // ∀ a ∈ J, IsNilpotent (phi a) } :=
      ⟨Ideal.Quotient.mk (J ^ n), fun a ha =>
        ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n)]⟩⟩
    let pt := (pbEquiv (A ⧸ J ^ n)).symm qn
    @eqQuot_geom R A R0 _ _ _ _ J (J ^ n) (RingHom.toAlgebra (ringHomOfSpec (pt.1.2 ≫ f)))
      F U p f j hjf pbEquiv (fun h pr _ => hpb_nat h pr) pt (specHom_ringHom _).symm
      (congr_arg Subtype.val ((pbEquiv (A ⧸ J ^ n)).apply_symm_apply qn))
      (eqQuot_hcond2 p f j hjf pt.1.1 pt.1.2 pt.2)
  obtain ⟨Csys, h1⟩ := Classical.axiomOfChoice hstep
  obtain ⟨cComm, h2⟩ := Classical.axiomOfChoice h1
  obtain ⟨alphaC, h3⟩ := Classical.axiomOfChoice h2
  obtain ⟨gammaC, h4⟩ := Classical.axiomOfChoice h3
  let _ : ∀ n, CommRing (Csys n) := cComm
  exact restrict_to_affine_of_pb hJfg p f j hjf pbEquiv (fun h pr _ => hpb_nat h pr)
    hpb_symm_nat Csys alphaC gammaC (fun n => (h4 n).1) (fun n => (h4 n).2.1)
    (fun n {T} [CommRing T] => (h4 n).2.2.1 (T := T)) (fun n => (h4 n).2.2.2)

/-! ### Section 4C: Finite products of adic representations, fpqc cover extraction, and main proof -/

private lemma zariski_pi_glue {F : Scheme.{u}ᵒᵖ ⥤ Type u}
    (hZar : Presheaf.IsSheaf Scheme.zariskiTopology F)
    {T : Type u} [CommRing T] {m : ℕ} (e : Fin m → T)
    (_ : ∀ k, e k * e k = e k)
    (horth : ∀ {k l}, k ≠ l → e k * e l = 0)
    (hsum : (∑ k : Fin m, e k) = 1) :
    Function.Bijective (fun x : F.obj (op (Spec (CommRingCat.of T))) =>
      fun k : Fin m =>
        F.map (specHom (algebraMap T (Localization.Away (e k)))).op x) := by
  rw [isSheaf_iff_isSheaf_of_type] at hZar
  let locMap (k : Fin m) : Spec (CommRingCat.of (Localization.Away (e k))) ⟶
      Spec (CommRingCat.of T) :=
    specHom (algebraMap T (Localization.Away (e k)))
  have hopen : ∀ k, IsOpenImmersion (locMap k) := fun k =>
    AlgebraicGeometry.IsOpenImmersion.of_isLocalization (e k)
  have hcov_pts : ∀ p : Spec (CommRingCat.of T), ∃ k, p ∈ Set.range (locMap k).base := by
    intro p
    change ∃ k, p ∈ Set.range (PrimeSpectrum.comap (algebraMap T (Localization.Away (e k))))
    have hnotall : ¬ ∀ k : Fin m, e k ∈ p.asIdeal := fun hall =>
      p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hsum ▸ Submodule.sum_mem _ fun k _ => hall k))
    push Not at hnotall
    rcases hnotall with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (e k)) (e k)]
    exact hk
  let P : Presieve (Spec (CommRingCat.of T)) :=
    Presieve.ofArrows (fun k : ULift.{u} (Fin m) => Spec (CommRingCat.of (Localization.Away (e k.down))))
      (fun k => locMap k.down)
  have hPmem : P ∈ Scheme.zariskiPrecoverage (Spec (CommRingCat.of T)) := by
    refine ⟨fun p => ?_, fun {_ _} hf => ?_⟩
    · obtain ⟨k, q, hq⟩ := hcov_pts p
      have hfk : P (locMap k) := Presieve.ofArrows.mk (ULift.up k)
      exact ⟨_, _, Presieve.map.of (F := Scheme.forget) hfk, q, hq⟩
    · rcases hf with ⟨k⟩; exact hopen k.down
  have hsh : Presieve.IsSheafFor F P :=
    (Presieve.isSheafFor_iff_generate P).mpr
      (hZar _ (Precoverage.generate_mem_toGrothendieck hPmem))
  have hoverlap_eq : ∀ (k : Fin m) {Z : Scheme.{u}}
      (g1 g2 : Z ⟶ Spec (CommRingCat.of (Localization.Away (e k)))),
      g1 ≫ locMap k = g2 ≫ locMap k → g1 = g2 :=
    fun k _ _ _ hcomm => (cancel_mono (locMap k)).mp hcomm
  have hoverlap : ∀ (k1 k2 : Fin m) {Z : Scheme.{u}}
      (g1 : Z ⟶ Spec (CommRingCat.of (Localization.Away (e k1))))
      (g2 : Z ⟶ Spec (CommRingCat.of (Localization.Away (e k2)))),
      g1 ≫ locMap k1 = g2 ≫ locMap k2 → k1 ≠ k2 → IsEmpty Z := by
    intro k1 k2 Z g1 g2 hcomm hne
    refine ⟨fun z => ?_⟩
    · have h1 : e k1 ∉ ((g1 ≫ locMap k1).base z).asIdeal := by
        have hmem : (g1 ≫ locMap k1).base z ∈
            Set.range (PrimeSpectrum.comap (algebraMap T (Localization.Away (e k1)))) :=
          ⟨g1.base z, Scheme.Hom.comp_apply g1 (locMap k1) z⟩
        rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (e k1)) (e k1)] at hmem
        exact hmem
      have h2 : e k2 ∉ ((g1 ≫ locMap k1).base z).asIdeal := by
        rw [hcomm]
        have hmem : (g2 ≫ locMap k2).base z ∈
            Set.range (PrimeSpectrum.comap (algebraMap T (Localization.Away (e k2)))) :=
          ⟨g2.base z, Scheme.Hom.comp_apply g2 (locMap k2) z⟩
        rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (e k2)) (e k2)] at hmem
        exact hmem
      have hprod : e k1 * e k2 ∈ ((g1 ≫ locMap k1).base z).asIdeal := by
        rw [horth hne]; exact Ideal.zero_mem _
      exact (((g1 ≫ locMap k1).base z).isPrime.mem_or_mem hprod).elim h1 h2
  have hempty_sub : ∀ (Z : Scheme.{u}), IsEmpty Z → Subsingleton (F.obj (op Z)) := by
    intro Z hZ
    have hbot : (⊥ : Presieve Z) ∈ Scheme.zariskiPrecoverage Z :=
      ⟨fun z => (hZ.false z).elim, fun _ _ h => False.elim h⟩
    have hshZ : Presieve.IsSheafFor F (⊥ : Presieve Z) :=
      (Presieve.isSheafFor_iff_generate _).mpr
        (hZar _ (Precoverage.generate_mem_toGrothendieck hbot))
    exact ⟨fun _ _ => hshZ.isSeparatedFor.ext fun _ _ h => False.elim h⟩
  constructor
  · intro x1 x2 hx
    refine hsh.isSeparatedFor.ext fun Y f hf => ?_
    rcases hf with ⟨k⟩
    exact congr_fun hx k.down
  · intro s
    let fam : Presieve.FamilyOfElements F P := by
      intro Y f hf
      exact F.map (eqToHom (by
        have hex : ∃ k : ULift.{u} (Fin m), Y = Spec (CommRingCat.of (Localization.Away (e k.down))) ∧
            HEq f (locMap k.down) := by rcases hf with ⟨k⟩; exact ⟨k, rfl, HEq.rfl⟩
        exact (Classical.choose_spec hex).1)).op (s (Classical.choose (show ∃ k : ULift.{u} (Fin m),
          Y = Spec (CommRingCat.of (Localization.Away (e k.down))) ∧ HEq f (locMap k.down) by
            rcases hf with ⟨k⟩; exact ⟨k, rfl, HEq.rfl⟩)).down)
    have hfam_eq : ∀ k : Fin m, fam (locMap k) (Presieve.ofArrows.mk (ULift.up k)) = s k := by
      intro k
      have hex : ∃ k' : ULift.{u} (Fin m),
          Spec (CommRingCat.of (Localization.Away (e k))) =
            Spec (CommRingCat.of (Localization.Away (e k'.down))) ∧
          HEq (locMap k) (locMap k'.down) := ⟨ULift.up k, rfl, HEq.rfl⟩
      let k' := Classical.choose hex
      have hk' := Classical.choose_spec hex
      by_cases hkk : k' = ULift.up k
      · change F.map (eqToHom hk'.1).op (s k'.down) = s k
        have hEq : ∀ (k0 : ULift.{u} (Fin m)), k0 = ULift.up k →
            ∀ (h1 : Spec (CommRingCat.of (Localization.Away (e k))) =
              Spec (CommRingCat.of (Localization.Away (e k0.down)))),
            F.map (eqToHom h1).op (s k0.down) = s k := by
          rintro _ rfl h1
          have : h1 = rfl := Subsingleton.elim _ _
          subst this; simp
        exact hEq k' hkk hk'.1
      · have hne : k ≠ k'.down := fun h => hkk (ULift.ext _ _ h.symm)
        have hcomm : 𝟙 _ ≫ locMap k = eqToHom hk'.1 ≫ locMap k'.down := by
          rw [Category.id_comp]
          have : ∀ {X1 X2 Y0 : Scheme.{u}} (hX : X1 = X2) (f1 : X1 ⟶ Y0) (f2 : X2 ⟶ Y0),
              HEq f1 f2 → f1 = eqToHom hX ≫ f2 := by rintro X1 _ Y0 rfl f1 _ rfl; simp
          exact this hk'.1 _ _ hk'.2
        have hEmp := hoverlap k k'.down (𝟙 _) (eqToHom hk'.1) hcomm hne
        exact (hempty_sub _ hEmp).elim _ _
    have hcomp : fam.Compatible := by
      rintro Y1 Y2 Z g1 g2 f1 f2 ⟨k1⟩ ⟨k2⟩ hcomm
      rw [hfam_eq k1.down, hfam_eq k2.down]
      rcases k1 with ⟨k1⟩; rcases k2 with ⟨k2⟩
      by_cases hk : k1 = k2
      · subst hk
        rw [hoverlap_eq k1 g1 g2 hcomm]
      · exact (hempty_sub Z (hoverlap k1 k2 g1 g2 hcomm hk)).elim _ _
    refine ⟨hsh.amalgamate fam hcomp, funext fun k => ?_⟩
    exact (hsh.valid_glue hcomp (locMap k) (Presieve.ofArrows.mk (ULift.up k))).trans (hfam_eq k)

private lemma ring_pi_orth_idem {T : Type u} [CommRing T] {m : ℕ} (e : Fin m → T)
    (hidem : ∀ k, e k * e k = e k)
    (horth : ∀ {k l}, k ≠ l → e k * e l = 0)
    (hsum : (∑ k : Fin m, e k) = 1) :
    Function.Bijective (fun t : T => fun k : Fin m =>
      algebraMap T (Localization.Away (e k)) t) := by
  have he_pow : ∀ k (n : ℕ), 1 ≤ n → e k ^ n = e k := by
    intro k n hn
    induction hn with
    | refl => exact pow_one _
    | @step j h1j ih => rw [pow_succ, ih, hidem]
  have hloc_zero : ∀ {k : Fin m} {t : T},
      algebraMap T (Localization.Away (e k)) t = 0 ↔ e k * t = 0 := by
    intro k t
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (e k))]
    constructor
    · rintro ⟨⟨_, ⟨n, rfl⟩⟩, hnt⟩
      change e k ^ n * t = 0 at hnt
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [pow_zero, one_mul] at hnt; rw [hnt, mul_zero]
      · rwa [he_pow k n hn] at hnt
    · intro h; exact ⟨⟨e k, 1, pow_one _⟩, h⟩
  have hloc_orth : ∀ {k l : Fin m}, k ≠ l →
      algebraMap T (Localization.Away (e k)) (e l) = 0 := fun hne =>
    hloc_zero.mpr (horth hne)
  have hloc_self : ∀ k : Fin m,
      algebraMap T (Localization.Away (e k)) (e k) = 1 := fun k => by
    rw [← sub_eq_zero, ← map_one (algebraMap T _), ← map_sub, hloc_zero, mul_sub, hidem,
      mul_one, sub_self]
  constructor
  · intro t1 t2 ht
    rw [← sub_eq_zero]
    calc t1 - t2 = (∑ k, e k) * (t1 - t2) := by rw [hsum, one_mul]
      _ = ∑ k, e k * (t1 - t2) := Finset.sum_mul _ _ _
      _ = 0 := Finset.sum_eq_zero fun k _ => hloc_zero.mp (by
          rw [map_sub, sub_eq_zero]; exact congr_fun ht k)
  · intro s
    have hrep : ∀ k, ∃ t : T, s k = algebraMap T (Localization.Away (e k)) t := by
      intro k
      obtain ⟨⟨a, ⟨_, ⟨n, rfl⟩⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (e k)) (s k)
      refine ⟨a, ?_⟩
      have h1 : algebraMap T (Localization.Away (e k)) (e k ^ n) = 1 := by
        rw [map_pow, hloc_self, one_pow]
      have : s k * 1 = algebraMap T (Localization.Away (e k)) a := by rw [← h1]; exact ha
      rwa [mul_one] at this
    choose tk htk using hrep
    refine ⟨∑ l, e l * tk l, funext fun k => ?_⟩
    dsimp only
    rw [map_sum, Finset.sum_eq_single k]
    · rw [map_mul, hloc_self, one_mul, ← htk]
    · intro l _ hlk; rw [map_mul, hloc_orth hlk.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k) h

private lemma pi_isFGAdic {m : ℕ} (Ck : Fin m → Type u) [∀ k, CommRing (Ck k)]
    (Lk : ∀ k, Ideal (Ck k)) (hLk : ∀ k, IsFGAdic (Ck k) (Lk k)) :
    let J : Ideal (∀ k, Ck k) :=
      { carrier := { a | ∀ k, a k ∈ Lk k }
        add_mem' := fun ha hb k => Ideal.add_mem _ (ha k) (hb k)
        zero_mem' := fun _ => Ideal.zero_mem _
        smul_mem' := fun c _ ha k => Ideal.mul_mem_left _ (c k) (ha k) }
    IsFGAdic (∀ k, Ck k) J := by
  classical
  intro J
  let A := ∀ k, Ck k
  have hJpow : ∀ (n : ℕ) (a : A), a ∈ J ^ n ↔ ∀ k, a k ∈ (Lk k) ^ n := by
    intro n; induction n with
    | zero => simp [Ideal.one_eq_top]
    | succ n ih =>
      intro a; rw [pow_succ]; constructor
      · intro ha k
        refine Submodule.mul_induction_on ha (fun u hu v hv => ?_) (fun _ _ hu hv => ?_)
        · rw [Pi.mul_apply, pow_succ]; exact Ideal.mul_mem_mul ((ih u).mp hu k) (hv k)
        · rw [Pi.add_apply]; exact Ideal.add_mem _ hu hv
      · intro ha
        rw [show a = ∑ k : Fin m, Pi.single k (a k) by ext l; simp]
        refine Submodule.sum_mem _ fun k _ => ?_
        have hsing : ∀ z ∈ (Lk k) ^ (n + 1), (Pi.single k z : A) ∈ J ^ n * J := by
          intro z hz; rw [pow_succ] at hz
          refine Submodule.mul_induction_on hz (fun u hu v hv => ?_) (fun _ _ hu hv => ?_)
          · rw [show (Pi.single k (u * v) : A) = Pi.single k u * Pi.single k v by
              ext l; rw [Pi.mul_apply]; by_cases hlk : l = k
              · subst hlk; simp
              · simp [hlk]]
            refine Ideal.mul_mem_mul ((ih _).mpr fun l => ?_) (fun l => ?_)
            · by_cases hlk : l = k
              · subst hlk; simpa using hu
              · simp [hlk]
            · by_cases hlk : l = k
              · subst hlk; simpa using hv
              · simp [hlk]
          · rw [Pi.single_add]; exact Ideal.add_mem _ hu hv
        exact hsing (a k) (ha k)
  have hJfg : J.FG := by
    choose Sk hSk using fun k => (hLk k).fg
    let S : Finset A := Finset.univ.biUnion fun k => (Sk k).image (Pi.single k)
    refine ⟨S, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]; intro a ha
      simp only [S, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image] at ha
      rcases ha with ⟨k, c, hc, rfl⟩; intro l
      by_cases hlk : l = k
      · subst hlk; simp only [Pi.single_eq_same]; exact hSk l ▸ Ideal.subset_span hc
      · simp [hlk]
    · intro a ha
      rw [show a = ∑ k : Fin m, Pi.single k (a k) by ext l; simp]
      refine Submodule.sum_mem _ fun k _ => ?_
      have hak : a k ∈ Ideal.span (Sk k : Set (Ck k)) := (hSk k).symm ▸ ha k
      refine Submodule.span_induction (p := fun z _ => (Pi.single k z : A) ∈ Ideal.span (S : Set A))
        (fun c hc => Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_univ k, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩)))
        (by rw [Pi.single_zero]; exact Ideal.zero_mem _)
        (fun _ _ _ _ hu hv => by rw [Pi.single_add]; exact Ideal.add_mem _ hu hv)
        (fun c u _ hu => by
          have hcu : (Pi.single k (c * u) : A) = Pi.single k c * Pi.single k u := by
            ext l; rw [Pi.mul_apply]; by_cases hlk : l = k
            · subst hlk; simp
            · simp [hlk]
          exact hcu ▸ Ideal.mul_mem_left _ _ hu) hak
  refine ⟨hJfg, fun f hcoh => ?_,
    fun a ha => funext fun k => (hLk k).hausdorff (a k) fun n => (hJpow n a).mp (ha n) k⟩
  have hk : ∀ k, ∃ ck : Ck k, ∀ n, ck - f n k ∈ (Lk k) ^ n := fun k =>
    (hLk k).complete (fun n => f n k) fun n => (hJpow n _).mp (hcoh n) k
  choose ck hck using hk
  exact ⟨ck, fun n => (hJpow n _).mpr fun k => hck k n⟩

private lemma pi_adic_rep {R : Type u} [CommRing R] {F : Scheme.{u}ᵒᵖ ⥤ Type u}
    (hZar : Presheaf.IsSheaf Scheme.zariskiTopology F)
    (p : F ⟶ yoneda.obj (Spec (CommRingCat.of R)))
    {m : ℕ} (Rk : Fin m → Type u) [∀ k, CommRing (Rk k)] [∀ k, Algebra R (Rk k)]
    (Ck : Fin m → Type u) [∀ k, CommRing (Ck k)] [∀ k, Algebra (Rk k) (Ck k)]
    (Lk : ∀ k, Ideal (Ck k)) (hLk : ∀ k, IsFGAdic (Ck k) (Lk k))
    (repk : ∀ (k : Fin m) (T : Type u) [CommRing T] (g : Rk k →+* T),
      FiberPt F p (specHom (algebraMap R (Rk k))) T (specHom g) ≃ SpfHom (Lk k) T g)
    (hnatk : ∀ (k : Fin m) {T1 T2 : Type u} [CommRing T1] [CommRing T2]
      (g : Rk k →+* T1) (h : T1 →+* T2)
      (x : FiberPt F p (specHom (algebraMap R (Rk k))) T1 (specHom g)),
      (repk k T2 (h.comp g) (FiberPt.map p (specHom (algebraMap R (Rk k))) h
        (specHom_comp g h).symm x)).1 = h.comp (repk k T1 g x).1) :
    let _ : ∀ k, Algebra R (Ck k) := fun k =>
      RingHom.toAlgebra ((algebraMap (Rk k) (Ck k)).comp (algebraMap R (Rk k)))
    let R' : Type u := ∀ k : Fin m, Rk k
    let A : Type u := ∀ k : Fin m, Ck k
    ∃ J : Ideal A, IsFGAdic A J ∧
      ∃ rep : ∀ (T : Type u) [CommRing T] (f : R' →+* T),
          FiberPt F p (specHom (algebraMap R R')) T (specHom f) ≃ SpfHom J T f,
        ∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2] (f : R' →+* T1) (h : T1 →+* T2)
          (x : FiberPt F p (specHom (algebraMap R R')) T1 (specHom f)),
          (rep T2 (h.comp f) (FiberPt.map p (specHom (algebraMap R R')) h
            (specHom_comp f h).symm x)).1 = h.comp (rep T1 f x).1 := by
  classical
  intro _ R' A
  let J : Ideal A :=
    { carrier := { a : A | ∀ k, a k ∈ Lk k }
      add_mem' := fun ha hb k => Ideal.add_mem _ (ha k) (hb k)
      zero_mem' := fun k => Ideal.zero_mem _
      smul_mem' := fun c _ ha k => Ideal.mul_mem_left _ (c k) (ha k) }
  have hJadic : IsFGAdic A J := pi_isFGAdic Ck Lk hLk
  let idemR' (k : Fin m) : R' := Pi.single k 1
  have hidem (T : Type u) [CommRing T] (f : R' →+* T) (k : Fin m) :
      f (idemR' k) * f (idemR' k) = f (idemR' k) := by
    rw [← map_mul]; congr 1; ext l; rw [Pi.mul_apply]
    by_cases h : l = k
    · subst h; simp [idemR']
    · simp [idemR', h]
  have horth (T : Type u) [CommRing T] (f : R' →+* T) {k l : Fin m} (hkl : k ≠ l) :
      f (idemR' k) * f (idemR' l) = 0 := by
    rw [← map_mul, show idemR' k * idemR' l = 0 by
      ext i; rw [Pi.mul_apply]
      dsimp only [idemR', Pi.zero_apply]
      by_cases h : i = k
      · subst h; rw [Pi.single_eq_same, Pi.single_eq_of_ne hkl, mul_zero]; rfl
      · rw [Pi.single_eq_of_ne h, zero_mul]; rfl, map_zero]
  have hsum (T : Type u) [CommRing T] (f : R' →+* T) : (∑ k, f (idemR' k)) = 1 := by
    rw [← map_sum, show (∑ k, idemR' k) = 1 by
      ext l; rw [Finset.sum_apply, Pi.one_apply, Finset.sum_eq_single l]
      · simp [idemR']
      · intro j _ hjl; exact Pi.single_eq_of_ne' hjl 1
      · intro h; exact absurd (Finset.mem_univ l) h, map_one]
  let gk (T : Type u) [CommRing T] (f : R' →+* T) (k : Fin m) :
      Rk k →+* Localization.Away (f (idemR' k)) :=
    { toFun := fun s => algebraMap T (Localization.Away (f (idemR' k))) (f (Pi.single k s))
      map_one' := by
        rw [← sub_eq_zero, ← map_one (algebraMap T (Localization.Away (f (idemR' k)))), ← map_sub,
          IsLocalization.map_eq_zero_iff (Submonoid.powers (f (idemR' k)))]
        refine ⟨⟨f (idemR' k), 1, pow_one _⟩, ?_⟩
        change f (idemR' k) * (f (idemR' k) - 1) = 0
        rw [mul_sub, hidem, mul_one, sub_self]
      map_mul' := fun u v => by
        rw [← map_mul, ← map_mul]; congr 2
        ext l; rw [Pi.mul_apply]
        by_cases h : l = k
        · subst h; simp
        · simp [h]
      map_zero' := by rw [Pi.single_zero, map_zero, map_zero]
      map_add' := fun u v => by rw [Pi.single_add, map_add, map_add] }
  have hgk_comp (T : Type u) [CommRing T] (f : R' →+* T) (k : Fin m) :
      (gk T f k).comp (Pi.evalRingHom Rk k) =
        (algebraMap T (Localization.Away (f (idemR' k)))).comp f := by
    apply RingHom.ext; intro r'
    change algebraMap T (Localization.Away (f (idemR' k))) (f (Pi.single k (r' k))) =
      algebraMap T (Localization.Away (f (idemR' k))) (f r')
    rw [← sub_eq_zero, ← map_sub, ← map_sub,
      IsLocalization.map_eq_zero_iff (Submonoid.powers (f (idemR' k)))]
    refine ⟨⟨f (idemR' k), 1, pow_one _⟩, ?_⟩
    rw [← map_mul, show idemR' k * (Pi.single k (r' k) - r') = 0 by
      ext l; rw [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply]
      by_cases h : l = k
      · subst h; simp [idemR']
      · simp [idemR', h], map_zero]
  have hspf_pi (T : Type u) [CommRing T] (f : R' →+* T) :
      ∃ eS : (∀ k, SpfHom (Lk k) (Localization.Away (f (idemR' k))) (gk T f k)) ≃
          SpfHom J T f,
        ∀ (phi : SpfHom J T f) (k : Fin m) (ck : Ck k),
          ((eS.symm phi) k).1 ck =
            algebraMap T (Localization.Away (f (idemR' k))) (phi.1 (Pi.single k ck)) := by
    let tEquiv := Equiv.ofBijective _ (ring_pi_orth_idem (fun k => f (idemR' k))
      (hidem T f) (horth T f) (hsum T f))
    let toK : SpfHom J T f → ∀ k, SpfHom (Lk k) (Localization.Away (f (idemR' k))) (gk T f k) :=
      fun phi k =>
        ⟨{ toFun := fun ck => algebraMap T _ (phi.1 (Pi.single k ck))
           map_one' := by
             have : phi.1 (Pi.single k 1) = f (idemR' k) := by
               have h1 : (Pi.single k 1 : A) = algebraMap R' A (idemR' k) := by
                 ext l; change (Pi.single k (1 : Ck k) : A) l = algebraMap (Rk l) (Ck l) (idemR' k l)
                 by_cases h : l = k
                 · subst h; simp [idemR']
                 · simp [idemR', h]
               rw [h1]; exact RingHom.congr_fun phi.2.1 (idemR' k)
             rw [this]; exact map_one (gk T f k)
           map_mul' := fun u v => by
             rw [← map_mul, ← map_mul]; congr 2
             ext l; rw [Pi.mul_apply]
             by_cases h : l = k
             · subst h; simp
             · simp [h]
           map_zero' := by rw [Pi.single_zero, map_zero, map_zero]
           map_add' := fun u v => by rw [Pi.single_add, map_add, map_add] },
         by
           ext s
           change algebraMap T _ (phi.1 (Pi.single k (algebraMap (Rk k) (Ck k) s))) =
             algebraMap T _ (f (Pi.single k s))
           have : (Pi.single k (algebraMap (Rk k) (Ck k) s) : A) =
               algebraMap R' A (Pi.single k s) := by
             ext l
             change (Pi.single k (algebraMap (Rk k) (Ck k) s) : A) l =
               algebraMap (Rk l) (Ck l) ((Pi.single k s : R') l)
             by_cases h : l = k
             · subst h; simp
             · simp [h]
           rw [this]; exact congr_arg _ (RingHom.congr_fun phi.2.1 (Pi.single k s)),
         fun ck hck => by
           have hmem : (Pi.single k ck : A) ∈ J := fun l => by
             by_cases h : l = k
             · subst h; simpa using hck
             · simp [h]
           exact (phi.2.2 _ hmem).map (algebraMap T _)⟩
    have hbij : Function.Bijective toK := by
      constructor
      · intro p1 p2 hp
        apply Subtype.ext; apply RingHom.ext; intro a
        apply tEquiv.injective; apply funext; intro k
        have hsumA : a = ∑ l, Pi.single l (a l) := by ext i; simp
        have heval : ∀ q : SpfHom J T f,
            algebraMap T (Localization.Away (f (idemR' k))) (q.1 a) = (toK q k).1 (a k) := by
          intro q
          conv_lhs => rw [hsumA]
          rw [map_sum, map_sum, Finset.sum_eq_single k]
          · rfl
          · intro l _ hlk
            have hmul : (Pi.single l (a l) : A) = algebraMap R' A (idemR' l) * Pi.single l (a l) := by
              ext i; rw [Pi.mul_apply]
              change (Pi.single l (a l) : A) i = algebraMap (Rk i) (Ck i) (idemR' l i) * (Pi.single l (a l) : A) i
              by_cases h : i = l
              · subst h; simp [idemR']
              · simp [idemR', h]
            rw [hmul, map_mul, map_mul,
              show q.1 (algebraMap R' A (idemR' l)) = f (idemR' l) from
                RingHom.congr_fun q.2.1 (idemR' l)]
            have hz : algebraMap T (Localization.Away (f (idemR' k))) (f (idemR' l)) = 0 := by
              rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (f (idemR' k)))]
              exact ⟨⟨f (idemR' k), 1, pow_one _⟩, horth T f hlk.symm⟩
            rw [hz, zero_mul]
          · intro h; exact absurd (Finset.mem_univ k) h
        change algebraMap T (Localization.Away (f (idemR' k))) (p1.1 a) =
          algebraMap T (Localization.Away (f (idemR' k))) (p2.1 a)
        rw [heval p1, heval p2, hp]
      · intro ps
        let phi : A →+* T :=
          { toFun := fun a => tEquiv.symm (fun k => (ps k).1 (a k))
            map_one' := tEquiv.injective (funext fun k => by
              have h1 := congr_fun (tEquiv.apply_symm_apply (fun l => (ps l).1 (1 : Ck l))) k
              dsimp only [tEquiv] at h1 ⊢
              exact h1.trans ((map_one (ps k).1).trans
                (map_one (algebraMap T (Localization.Away (f (idemR' k))))).symm))
            map_mul' := fun u v => tEquiv.injective (funext fun k => by
              have h1 : algebraMap T (Localization.Away (f (idemR' k)))
                  (tEquiv.symm (fun l => (ps l).1 (u l * v l))) = (ps k).1 (u k * v k) :=
                congr_fun (tEquiv.apply_symm_apply (fun l => (ps l).1 (u l * v l))) k
              have hu : algebraMap T (Localization.Away (f (idemR' k)))
                  (tEquiv.symm (fun l => (ps l).1 (u l))) = (ps k).1 (u k) :=
                congr_fun (tEquiv.apply_symm_apply (fun l => (ps l).1 (u l))) k
              have hv : algebraMap T (Localization.Away (f (idemR' k)))
                  (tEquiv.symm (fun l => (ps l).1 (v l))) = (ps k).1 (v k) :=
                congr_fun (tEquiv.apply_symm_apply (fun l => (ps l).1 (v l))) k
              change algebraMap T (Localization.Away (f (idemR' k))) _ =
                algebraMap T (Localization.Away (f (idemR' k))) (_ * _)
              exact h1.trans ((map_mul (ps k).1 (u k) (v k)).trans
                (by rw [← hu, ← hv, map_mul])))
            map_zero' := tEquiv.injective (funext fun k => by
              have h1 := congr_fun (tEquiv.apply_symm_apply (fun l => (ps l).1 (0 : Ck l))) k
              dsimp only [tEquiv] at h1 ⊢
              exact h1.trans ((map_zero (ps k).1).trans
                (map_zero (algebraMap T (Localization.Away (f (idemR' k))))).symm))
            map_add' := fun u v => tEquiv.injective (funext fun k => by
              have h1 : algebraMap T (Localization.Away (f (idemR' k)))
                  (tEquiv.symm (fun l => (ps l).1 (u l + v l))) = (ps k).1 (u k + v k) :=
                congr_fun (tEquiv.apply_symm_apply (fun l => (ps l).1 (u l + v l))) k
              have hu : algebraMap T (Localization.Away (f (idemR' k)))
                  (tEquiv.symm (fun l => (ps l).1 (u l))) = (ps k).1 (u k) :=
                congr_fun (tEquiv.apply_symm_apply (fun l => (ps l).1 (u l))) k
              have hv : algebraMap T (Localization.Away (f (idemR' k)))
                  (tEquiv.symm (fun l => (ps l).1 (v l))) = (ps k).1 (v k) :=
                congr_fun (tEquiv.apply_symm_apply (fun l => (ps l).1 (v l))) k
              change algebraMap T (Localization.Away (f (idemR' k))) _ =
                algebraMap T (Localization.Away (f (idemR' k))) (_ + _)
              exact h1.trans ((map_add (ps k).1 (u k) (v k)).trans
                (by rw [← hu, ← hv, map_add]))) }
        have hphi_loc : ∀ k a,
            algebraMap T (Localization.Away (f (idemR' k))) (phi a) = (ps k).1 (a k) :=
          fun k a => congr_fun (tEquiv.apply_symm_apply (fun l => (ps l).1 (a l))) k
        have hphi_f : phi.comp (algebraMap R' A) = f := by
          apply RingHom.ext; intro r'; apply tEquiv.injective; apply funext; intro k
          change algebraMap T (Localization.Away (f (idemR' k))) (phi (algebraMap R' A r')) =
            algebraMap T (Localization.Away (f (idemR' k))) (f r')
          rw [hphi_loc k, show (algebraMap R' A r') k = algebraMap (Rk k) (Ck k) (r' k) from rfl,
            show (ps k).1 (algebraMap (Rk k) (Ck k) (r' k)) = gk T f k (r' k) from
              RingHom.congr_fun (ps k).2.1 (r' k)]
          exact RingHom.congr_fun (hgk_comp T f k) r'
        have hphi_nil : ∀ a ∈ J, IsNilpotent (phi a) := fun a ha => by
          have hk : ∀ k, ∃ n : ℕ, (ps k).1 (a k) ^ (n + 1) = 0 := fun k => by
            obtain ⟨n, hn⟩ := (ps k).2.2 (a k) (ha k)
            exact ⟨n, by rw [pow_succ, hn, zero_mul]⟩
          choose nk hnk using hk
          let N : ℕ := (Finset.univ.sup nk) + 1
          refine ⟨N, tEquiv.injective (funext fun k => ?_)⟩
          change algebraMap T (Localization.Away (f (idemR' k))) (phi a ^ N) =
            algebraMap T (Localization.Away (f (idemR' k))) 0
          rw [map_zero, map_pow, hphi_loc,
            show N = (nk k + 1) + (N - (nk k + 1)) by
              have : nk k ≤ Finset.univ.sup nk := Finset.le_sup (Finset.mem_univ k); omega,
            pow_add, hnk k, zero_mul]
        refine ⟨⟨phi, hphi_f, hphi_nil⟩, funext fun k => Subtype.ext (RingHom.ext fun ck => ?_)⟩
        change algebraMap T _ (phi (Pi.single k ck)) = (ps k).1 ck
        rw [hphi_loc, Pi.single_eq_same]
    exact ⟨(Equiv.ofBijective toK hbij).symm, fun _ _ _ => rfl⟩
  let rep (T : Type u) [CommRing T] (f : R' →+* T) :
      FiberPt F p (specHom (algebraMap R R')) T (specHom f) ≃ SpfHom J T f :=
    let fEquiv := Equiv.ofBijective _ (zariski_pi_glue hZar (fun k => f (idemR' k))
      (hidem T f) (horth T f) (hsum T f))
    let fibPi : FiberPt F p (specHom (algebraMap R R')) T (specHom f) ≃
        ∀ k, FiberPt F p (specHom (algebraMap R (Rk k)))
          (Localization.Away (f (idemR' k))) (specHom (gk T f k)) :=
      { toFun := fun x k =>
          ⟨fEquiv x.1 k, by
            let locK := algebraMap T (Localization.Away (f (idemR' k)))
            have hn : p.app (op (Spec (CommRingCat.of (Localization.Away (f (idemR' k))))))
                (fEquiv x.1 k) = specHom locK ≫ p.app (op (Spec (CommRingCat.of T))) x.1 :=
              ConcreteCategory.congr_hom (p.naturality (specHom locK).op) x.1
            rw [hn, x.2, ← Category.assoc, ← specHom_comp, ← specHom_comp, ← specHom_comp]
            congr 1
            rw [← hgk_comp T f k, RingHom.comp_assoc]; rfl⟩
        invFun := fun xs =>
          ⟨fEquiv.symm (fun k => (xs k).1), by
            let tEq := zariski_pi_glue
              ((isSheaf_iff_isSheaf_of_type _ _).mpr
                (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
                  (yoneda.obj (Spec (CommRingCat.of R)))))
              (fun k => f (idemR' k)) (hidem T f) (horth T f) (hsum T f)
            refine tEq.1 (funext fun k => ?_)
            let locK := algebraMap T (Localization.Away (f (idemR' k)))
            have hn : p.app (op (Spec (CommRingCat.of (Localization.Away (f (idemR' k))))))
                (F.map (specHom locK).op (fEquiv.symm (fun l => (xs l).1))) =
                specHom locK ≫ p.app (op (Spec (CommRingCat.of T)))
                  (fEquiv.symm (fun l => (xs l).1)) :=
              ConcreteCategory.congr_hom (p.naturality (specHom locK).op)
                (fEquiv.symm (fun l => (xs l).1))
            have happ : F.map (specHom locK).op (fEquiv.symm (fun l => (xs l).1)) = (xs k).1 :=
              congr_fun (fEquiv.apply_symm_apply (fun l => (xs l).1)) k
            change specHom locK ≫ _ = specHom locK ≫ (specHom f ≫ specHom (algebraMap R R'))
            rw [← hn, happ, (xs k).2,
              ← Category.assoc, ← specHom_comp, ← specHom_comp, ← specHom_comp,
              ← hgk_comp T f k, RingHom.comp_assoc]
            rfl⟩
        left_inv := fun x => Subtype.ext (fEquiv.symm_apply_apply x.1)
        right_inv := fun xs => funext fun k =>
          Subtype.ext (congr_fun (fEquiv.apply_symm_apply (fun l => (xs l).1)) k) }
    fibPi.trans ((Equiv.piCongrRight fun k => repk k _ (gk T f k)).trans
      (Classical.choose (hspf_pi T f)))
  refine ⟨J, hJadic, rep, fun {T1 T2} _ _ f h x => ?_⟩
  let tEq2 := ring_pi_orth_idem (fun k => (h.comp f) (idemR' k))
    (hidem T2 (h.comp f)) (horth T2 (h.comp f)) (hsum T2 (h.comp f))
  apply RingHom.ext; intro a; apply tEq2.1; apply funext; intro k
  let e1 : T1 := f (idemR' k)
  let e2 : T2 := (h.comp f) (idemR' k)
  have he2_unit : IsUnit (algebraMap T2 (Localization.Away e2) (h e1)) :=
    IsLocalization.Away.algebraMap_isUnit e2
  let hLoc : Localization.Away e1 →+* Localization.Away e2 :=
    IsLocalization.Away.lift (S := Localization.Away e1) e1 (g := (algebraMap T2 _).comp h) he2_unit
  have hhLoc : hLoc.comp (algebraMap T1 (Localization.Away e1)) =
      (algebraMap T2 (Localization.Away e2)).comp h :=
    RingHom.ext fun t =>
      IsLocalization.Away.lift_eq (S := Localization.Away e1) e1 he2_unit t
  have hhgk : hLoc.comp (gk T1 f k) = gk T2 (h.comp f) k := by
    ext s
    change hLoc (algebraMap T1 _ (f (Pi.single k s))) = algebraMap T2 _ (h (f (Pi.single k s)))
    exact RingHom.congr_fun hhLoc (f (Pi.single k s))
  let locFib : ∀ {T : Type u} [CommRing T] (f' : R' →+* T) (l : Fin m),
      FiberPt F p (specHom (algebraMap R R')) T (specHom f') →
        FiberPt F p (specHom (algebraMap R (Rk l)))
          (Localization.Away (f' (idemR' l))) (specHom (gk T f' l)) := fun {T} _ f' l y =>
    ⟨F.map (specHom (algebraMap T (Localization.Away (f' (idemR' l))))).op y.1, by
      let locM := algebraMap T (Localization.Away (f' (idemR' l)))
      have hn : p.app (op (Spec (CommRingCat.of (Localization.Away (f' (idemR' l))))))
          (F.map (specHom locM).op y.1) =
          specHom locM ≫ p.app (op (Spec (CommRingCat.of T))) y.1 :=
        ConcreteCategory.congr_hom (p.naturality (specHom locM).op) y.1
      exact hn.trans (by
        rw [y.2, ← Category.assoc, ← specHom_comp, ← specHom_comp, ← specHom_comp,
          ← hgk_comp T f' l, RingHom.comp_assoc]; rfl)⟩
  have heval_rep : ∀ {T : Type u} [CommRing T] (f' : R' →+* T)
      (y : FiberPt F p (specHom (algebraMap R R')) T (specHom f')),
      algebraMap T (Localization.Away (f' (idemR' k))) ((rep T f' y).1 a) =
        (repk k (Localization.Away (f' (idemR' k))) (gk T f' k) (locFib f' k y)).1 (a k) := by
    intro T _ f' y
    let eS := Classical.choose (hspf_pi T f')
    have heS := Classical.choose_spec (hspf_pi T f')
    let ps : ∀ l, SpfHom (Lk l) (Localization.Away (f' (idemR' l))) (gk T f' l) := fun l =>
      repk l (Localization.Away (f' (idemR' l))) (gk T f' l) (locFib f' l y)
    have hrep_eq : rep T f' y = eS ps := rfl
    have hsymm : eS.symm (rep T f' y) = ps := by rw [hrep_eq, eS.symm_apply_apply]
    have h1 := heS (rep T f' y) k (a k)
    rw [hsymm] at h1
    change algebraMap T (Localization.Away (f' (idemR' k))) ((rep T f' y).1 a) = (ps k).1 (a k)
    rw [h1]
    have hsumA : a = ∑ l, Pi.single l (a l) := by ext i; simp
    conv_lhs => rw [hsumA]
    rw [map_sum, map_sum, Finset.sum_eq_single k]
    · intro l _ hlk
      have hmul : (Pi.single l (a l) : A) = algebraMap R' A (idemR' l) * Pi.single l (a l) := by
        ext i; rw [Pi.mul_apply]
        change (Pi.single l (a l) : A) i =
          algebraMap (Rk i) (Ck i) (idemR' l i) * (Pi.single l (a l) : A) i
        by_cases hi : i = l
        · subst hi; simp [idemR']
        · simp [idemR', hi]
      rw [hmul, map_mul, map_mul,
        show (rep T f' y).1 (algebraMap R' A (idemR' l)) = f' (idemR' l) from
          RingHom.congr_fun (rep T f' y).2.1 (idemR' l)]
      have hz : algebraMap T (Localization.Away (f' (idemR' k))) (f' (idemR' l)) = 0 := by
        rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (f' (idemR' k)))]
        exact ⟨⟨f' (idemR' k), 1, pow_one _⟩, horth T f' hlk.symm⟩
      rw [hz, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ k) hm
  let x2 := FiberPt.map p (specHom (algebraMap R R')) h (specHom_comp f h).symm x
  have hlhs := heval_rep (h.comp f) x2
  have hrhs : algebraMap T2 (Localization.Away e2) (h ((rep T1 f x).1 a)) =
      hLoc ((repk k (Localization.Away e1) (gk T1 f k) (locFib f k x)).1 (a k)) := by
    rw [← heval_rep f x]; exact (RingHom.congr_fun hhLoc ((rep T1 f x).1 a)).symm
  change algebraMap T2 (Localization.Away e2) ((rep T2 (h.comp f) x2).1 a) =
    algebraMap T2 (Localization.Away e2) (h ((rep T1 f x).1 a))
  rw [hlhs, hrhs]
  have hnat := hnatk k (gk T1 f k) hLoc (locFib f k x)
  rw [← RingHom.comp_apply hLoc, ← hnat]
  have hsp_loc : specHom hLoc ≫ specHom (algebraMap T1 (Localization.Away e1)) =
      specHom (algebraMap T2 (Localization.Away e2)) ≫ specHom h := by
    rw [← specHom_comp, ← specHom_comp, hhLoc]
  have hsub : F.map (specHom hLoc).op
        (F.map (specHom (algebraMap T1 (Localization.Away e1))).op x.1) =
      F.map (specHom (algebraMap T2 (Localization.Away e2))).op (F.map (specHom h).op x.1) := by
    rw [← types_comp_apply (F.map _), ← types_comp_apply (F.map (specHom h).op),
      ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hsp_loc]
  have hfeq : ∀ (g2' : Rk k →+* Localization.Away e2)
      (z1 : FiberPt F p (specHom (algebraMap R (Rk k))) (Localization.Away e2) (specHom g2'))
      (z2 : FiberPt F p (specHom (algebraMap R (Rk k))) (Localization.Away e2)
        (specHom (gk T2 (h.comp f) k))),
      g2' = gk T2 (h.comp f) k → z1.1 = z2.1 →
      (repk k (Localization.Away e2) (gk T2 (h.comp f) k) z2).1 (a k) =
        (repk k (Localization.Away e2) g2' z1).1 (a k) := by
    rintro _ z1 z2 rfl hz; rw [show z2 = z1 from Subtype.ext hz.symm]
  exact hfeq (hLoc.comp (gk T1 f k)) _ (locFib (h.comp f) k x2) hhgk hsub

private lemma flat_fin_pi {R : Type u} [CommRing R] :
    ∀ (m : ℕ) (M : Fin m → Type u) [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)],
      (∀ k, Module.Flat R (M k)) → Module.Flat R (∀ k : Fin m, M k)
  | 0, M, _, _, _ => by
    let e0 : PUnit.{u + 1} ≃ₗ[R] (∀ k : Fin 0, M k) :=
      { toFun := fun _ k => Fin.elim0 k
        invFun := fun _ => PUnit.unit
        map_add' := fun _ _ => funext fun k => Fin.elim0 k
        map_smul' := fun _ _ => funext fun k => Fin.elim0 k
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => funext fun k => Fin.elim0 k }
    exact Module.Flat.of_linearEquiv e0.symm
  | m + 1, M, _, _, hM => by
    have _ : Module.Flat R (M 0) := hM 0
    have _ : Module.Flat R (∀ k : Fin m, M k.succ) :=
      flat_fin_pi m (fun k => M k.succ) (fun k => hM k.succ)
    have _ : Module.Flat R (M 0 × (∀ k : Fin m, M k.succ)) :=
      Module.Flat.iff_rTensor_injective'.mpr fun I => by
        intro z1 z2 hz
        let N2 := ∀ k : Fin m, M k.succ
        let ep1 : I ⊗[R] (M 0 × N2) ≃ₗ[R] (I ⊗[R] M 0) × (I ⊗[R] N2) :=
          TensorProduct.prodRight R R I (M 0) N2
        let ep2 : R ⊗[R] (M 0 × N2) ≃ₗ[R] (R ⊗[R] M 0) × (R ⊗[R] N2) :=
          TensorProduct.prodRight R R R (M 0) N2
        have hcomm : ∀ w : I ⊗[R] (M 0 × N2), ep2 (LinearMap.rTensor (M 0 × N2) I.subtype w) =
            (LinearMap.rTensor (M 0) I.subtype (ep1 w).1,
             LinearMap.rTensor N2 I.subtype (ep1 w).2) := fun w => by
          induction w using TensorProduct.induction_on with
          | zero => simp only [map_zero]; rfl
          | tmul x p => rfl
          | add u v hu hv =>
            rw [map_add, map_add, map_add, hu, hv]
            exact Prod.ext (map_add _ _ _).symm (map_add _ _ _).symm
        have heq := congr_arg ep2 hz
        rw [hcomm z1, hcomm z2] at heq
        apply ep1.injective; apply Prod.ext
        · exact Module.Flat.rTensor_preserves_injective_linearMap (M := M 0)
            I.subtype Subtype.val_injective (congr_arg Prod.fst heq)
        · exact Module.Flat.rTensor_preserves_injective_linearMap (M := N2)
            I.subtype Subtype.val_injective (congr_arg Prod.snd heq)
    let e : (M 0 × (∀ k : Fin m, M k.succ)) ≃ₗ[R] (∀ k : Fin (m + 1), M k) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun k => f k.succ)
        map_add' := fun _ _ => funext fun k => Fin.cases rfl (fun _ => rfl) k
        map_smul' := fun _ _ => funext fun k => Fin.cases rfl (fun _ => rfl) k
        left_inv := fun _ => rfl
        right_inv := fun _ => funext fun k => Fin.cases rfl (fun _ => rfl) k }
    exact Module.Flat.of_linearEquiv e.symm

private lemma algebraMap_injective_of_faithfullyFlat {T T' : Type u}
    [CommRing T] [CommRing T'] [Algebra T T'] [Module.FaithfullyFlat T T'] :
    Function.Injective (algebraMap T T') := by
  intro u v huv
  rw [← sub_eq_zero]
  have hs : (u - v) • (1 : T') = 0 := by
    rw [Algebra.smul_def, mul_one, map_sub, huv, sub_self]
  have hinj := Module.FaithfullyFlat.tensorProduct_mk_injective (A := T) (B := T') (M := T)
  apply hinj
  change (1 : T') ⊗ₜ[T] (u - v) = (1 : T') ⊗ₜ[T] (0 : T)
  rw [TensorProduct.tmul_zero, ← mul_one (u - v), ← smul_eq_mul,
    ← TensorProduct.smul_tmul, hs, TensorProduct.zero_tmul]

private lemma spfHom_fpqc_descent {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (K : Ideal B) {T T' : Type u} [CommRing T] [CommRing T'] [Algebra T T']
    [Module.FaithfullyFlat T T']
    (r0 : R →+* T) (psi' : SpfHom K T' ((algebraMap T T').comp r0))
    (h12 : (Algebra.TensorProduct.includeLeft : T' →ₐ[T] T' ⊗[T] T').toRingHom.comp psi'.1 =
      (Algebra.TensorProduct.includeRight : T' →ₐ[T] T' ⊗[T] T').toRingHom.comp psi'.1) :
    ∃! psi : SpfHom K T r0, (algebraMap T T').comp psi.1 = psi'.1 := by
  let i0 : T →+* T' := algebraMap T T'
  let p1 : T' →+* T' ⊗[T] T' :=
    (Algebra.TensorProduct.includeLeft : T' →ₐ[T] T' ⊗[T] T').toRingHom
  let p2 : T' →+* T' ⊗[T] T' :=
    (Algebra.TensorProduct.includeRight : T' →ₐ[T] T' ⊗[T] T').toRingHom
  have hi0_inj : Function.Injective i0 := algebraMap_injective_of_faithfullyFlat
  let d12 : T' →ₗ[T] (T' ⊗[T] T') :=
    (Algebra.TensorProduct.includeLeft : T' →ₐ[T] T' ⊗[T] T').toLinearMap -
    (Algebra.TensorProduct.includeRight : T' →ₐ[T] T' ⊗[T] T').toLinearMap
  let i0L : T →ₗ[T] T' := Algebra.linearMap T T'
  have hexact : Function.Exact i0L d12 := by
    rw [← Module.FaithfullyFlat.lTensor_exact_iff_exact T T']
    intro w
    simp only [Set.mem_range]
    constructor
    · intro hw
      let mult0 : T' ⊗[T] T' →ₗ[T] T' :=
        (Algebra.TensorProduct.lift (AlgHom.id T T') (AlgHom.id T T')
          (fun _ _ => Commute.all _ _)).toLinearMap
      let mult : T' ⊗[T] T' →ₗ[T] T' ⊗[T] T :=
        (TensorProduct.rid T T').symm.toLinearMap.comp mult0
      let ret : T' ⊗[T] (T' ⊗[T] T') →ₗ[T] T' ⊗[T] T' :=
        TensorProduct.lift
          { toFun := fun a =>
              TensorProduct.lift
                { toFun := fun b =>
                    { toFun := fun c => (a * b) ⊗ₜ[T] c
                      map_add' := fun _ _ => by rw [TensorProduct.tmul_add]
                      map_smul' := fun _ _ => by simp [TensorProduct.tmul_smul] }
                  map_add' := fun _ _ => by ext c; simp [mul_add, TensorProduct.add_tmul]
                  map_smul' := fun _ _ => by
                    ext c; simp [Algebra.mul_smul_comm, TensorProduct.smul_tmul] }
            map_add' := fun _ _ => by
              apply TensorProduct.ext'; intro b c; simp [add_mul, TensorProduct.add_tmul]
            map_smul' := fun _ _ => by
              apply TensorProduct.ext'; intro b c; simp [TensorProduct.smul_tmul] }
      have hret : ∀ z : T' ⊗[T] T',
          ret (LinearMap.lTensor T' d12 z) =
            LinearMap.lTensor T' i0L (mult z) - z := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp only [map_zero]; exact (sub_zero _).symm
        | tmul a b =>
          have hl : ret (LinearMap.lTensor T' d12 (a ⊗ₜ[T] b)) =
              (a * b) ⊗ₜ[T] (1 : T') - (a * 1) ⊗ₜ[T] b := by
            change ret (a ⊗ₜ[T] (b ⊗ₜ[T] 1 - 1 ⊗ₜ[T] b)) = _
            rw [TensorProduct.tmul_sub, map_sub]; rfl
          have hr : LinearMap.lTensor T' i0L (mult (a ⊗ₜ[T] b)) = (a * b) ⊗ₜ[T] i0 1 := rfl
          rw [hl, hr, map_one, mul_one]
        | add u v hu hv =>
          rw [map_add, map_add, hu, hv, map_add, map_add]; abel
      refine ⟨mult w, ?_⟩
      have h0 := (hret w).symm; rw [hw, map_zero, sub_eq_zero] at h0; exact h0
    · rintro ⟨z, rfl⟩
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a t =>
        change a ⊗ₜ[T] (i0 t ⊗ₜ[T] 1 - 1 ⊗ₜ[T] i0 t) = 0
        have : (i0 t ⊗ₜ[T] (1 : T') : T' ⊗[T] T') = 1 ⊗ₜ[T] i0 t := by
          rw [show i0 t = t • (1 : T') by rw [Algebra.smul_def, mul_one],
            TensorProduct.smul_tmul, TensorProduct.tmul_smul]
        rw [this, sub_self, TensorProduct.tmul_zero]
      | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  have hmem : ∀ b : B, ∃ t : T, i0 t = psi'.1 b := fun b =>
    (hexact (psi'.1 b)).mp (by
      change p1 (psi'.1 b) - p2 (psi'.1 b) = 0
      rw [sub_eq_zero]; exact RingHom.congr_fun h12 b)
  let fn : B → T := fun b => Classical.choose (hmem b)
  have hfn : ∀ b, i0 (fn b) = psi'.1 b := fun b => Classical.choose_spec (hmem b)
  let psi : B →+* T :=
    { toFun := fn
      map_one' := hi0_inj (by rw [hfn, map_one, map_one])
      map_mul' := fun u v => hi0_inj (by rw [hfn, map_mul, map_mul, hfn, hfn])
      map_zero' := hi0_inj (by rw [hfn, map_zero, map_zero])
      map_add' := fun u v => hi0_inj (by rw [hfn, map_add, map_add, hfn, hfn]) }
  have hpsi_apply : ∀ b, i0 (psi b) = psi'.1 b := hfn
  have hpsi_r : psi.comp (algebraMap R B) = r0 := by
    ext r
    exact hi0_inj (by rw [RingHom.comp_apply, hpsi_apply]; exact RingHom.congr_fun psi'.2.1 r)
  have hpsi_nil : ∀ b ∈ K, IsNilpotent (psi b) := fun b hb => by
    obtain ⟨n, hn⟩ := psi'.2.2 b hb
    exact ⟨n, hi0_inj (by rw [map_pow, hpsi_apply, hn, map_zero])⟩
  refine ⟨⟨psi, hpsi_r, hpsi_nil⟩, RingHom.ext hpsi_apply, fun q hq =>
    Subtype.ext (RingHom.ext fun b => hi0_inj ?_)⟩
  change i0 (q.1 b) = i0 (psi b)
  rw [hpsi_apply]; exact RingHom.congr_fun hq b

private lemma sheaf_spec_fpqc_descent {F : Scheme.{u}ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf Scheme.fpqcTopology F)
    {T T' : Type u} [CommRing T] [CommRing T'] [Algebra T T'] [Module.FaithfullyFlat T T']
    (x' : F.obj (op (Spec (CommRingCat.of T'))))
    (hx' : F.map (specHom
        (Algebra.TensorProduct.includeLeft : T' →ₐ[T] T' ⊗[T] T').toRingHom).op x' =
      F.map (specHom
        (Algebra.TensorProduct.includeRight : T' →ₐ[T] T' ⊗[T] T').toRingHom).op x') :
    ∃! x : F.obj (op (Spec (CommRingCat.of T))), F.map (specHom (algebraMap T T')).op x = x' := by
  let i0 : T →+* T' := algebraMap T T'
  let p1 : T' →+* T' ⊗[T] T' :=
    (Algebra.TensorProduct.includeLeft : T' →ₐ[T] T' ⊗[T] T').toRingHom
  let p2 : T' →+* T' ⊗[T] T' :=
    (Algebra.TensorProduct.includeRight : T' →ₐ[T] T' ⊗[T] T').toRingHom
  have hF' := (isSheaf_iff_isSheaf_of_type _ _).mp hF
  have hZar' : Presieve.IsSheaf Scheme.zariskiTopology F :=
    Presieve.isSheaf_of_le F Scheme.zariskiTopology_le_fpqcTopology hF'
  let fi : Spec (CommRingCat.of T') ⟶ Spec (CommRingCat.of T) := specHom i0
  have hflat_i0 : RingHom.Flat i0 := by
    unfold RingHom.Flat
    convert (inferInstance : Module.Flat T T')
    exact Algebra.algebra_ext _ _ fun _ => rfl
  have _ : Flat fi := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hflat_i0
  have _ : Surjective fi := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  have hmemS : Presieve.singleton fi ∈ Scheme.fpqcPrecoverage (Spec (CommRingCat.of T)) :=
    Scheme.Hom.singleton_mem_fpqcPrecoverage fi
  have hsh : Presieve.IsSheafFor F (Presieve.singleton fi) :=
    (Presieve.isSheafFor_iff_generate _).mpr
      (hF' _ (Precoverage.generate_mem_toGrothendieck hmemS))
  let fam : Presieve.FamilyOfElements F (Presieve.singleton fi) :=
    fun _ _ hf => by cases hf; exact x'
  have hcomp : fam.Compatible := by
    rintro _ _ Z g1 g2 _ _ ⟨⟩ ⟨⟩ hcomm
    dsimp only [fam]
    let 𝒰Z := Z.affineCover
    refine (hZar' _ (Precoverage.generate_mem_toGrothendieck 𝒰Z.mem₀)).isSeparatedFor.ext
      fun Y hY hhY => ?_
    rcases hhY with ⟨_, h0, _, ⟨iz⟩, rfl⟩
    rw [op_comp, Functor.map_comp, types_comp_apply, types_comp_apply]
    let W : Type u := Γ(𝒰Z.X iz, ⊤)
    let jz : Spec (CommRingCat.of W) ⟶ Z := (𝒰Z.X iz).isoSpec.inv ≫ 𝒰Z.f iz
    suffices hjz : F.map jz.op (F.map g1.op x') = F.map jz.op (F.map g2.op x') by
      have h1 := congr_arg (F.map (𝒰Z.X iz).isoSpec.hom.op) hjz
      simp only [jz, op_comp, Functor.map_comp, types_comp_apply] at h1
      have h2 : F.map (𝒰Z.f iz).op (F.map g1.op x') = F.map (𝒰Z.f iz).op (F.map g2.op x') := by
        simpa only [← types_comp_apply (F.map (𝒰Z.X iz).isoSpec.inv.op), ← Functor.map_comp,
          ← op_comp, Iso.hom_inv_id, op_id, F.map_id, types_id_apply] using h1
      rw [h2]
    let u1 : T' →+* W := ringHomOfSpec (jz ≫ g1)
    let u2 : T' →+* W := ringHomOfSpec (jz ≫ g2)
    have hu12 : ∀ t : T, u1 (i0 t) = u2 (i0 t) := fun t => by
      have hc : (jz ≫ g1) ≫ fi = (jz ≫ g2) ≫ fi := by simp only [Category.assoc, hcomm]
      have hr : u1.comp i0 = u2.comp i0 := by
        have h1 : specHom (u1.comp i0) = specHom (u2.comp i0) := by
          simpa only [u1, u2, fi, specHom_comp, specHom_ringHom] using hc
        simpa only [ringHom_specHom] using congr_arg ringHomOfSpec h1
      exact RingHom.congr_fun hr t
    obtain ⟨u, hu⟩ := tensor_ringHom_lift (R := T) u1 u2 hu12
    have hup1 : u.comp p1 = u1 := by ext a; change u (a ⊗ₜ 1) = _; rw [hu, map_one, mul_one]
    have hup2 : u.comp p2 = u2 := by ext a; change u (1 ⊗ₜ a) = _; rw [hu, map_one, one_mul]
    have hg1 : jz ≫ g1 = specHom u ≫ specHom p1 := by
      rw [← specHom_comp, hup1]; exact (specHom_ringHom _).symm
    have hg2 : jz ≫ g2 = specHom u ≫ specHom p2 := by
      rw [← specHom_comp, hup2]; exact (specHom_ringHom _).symm
    rw [← types_comp_apply (F.map g1.op), ← types_comp_apply (F.map g2.op),
      ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hg1, hg2,
      op_comp, op_comp, Functor.map_comp, Functor.map_comp,
      types_comp_apply, types_comp_apply, hx']
  have hvg : F.map fi.op (hsh.amalgamate fam hcomp) = x' :=
    hsh.valid_glue hcomp fi Presieve.singleton.mk
  exact ⟨hsh.amalgamate fam hcomp, hvg,
    fun y hy => hsh.isSeparatedFor.ext fun _ _ hf => by cases hf; exact hy.trans hvg.symm⟩

private lemma fpqc_fn_exists {R R' B : Type u}
    [CommRing R] [CommRing R'] [Algebra R R'] [Module.FaithfullyFlat R R']
    [CommRing B] [Algebra R B] (K : Ideal B)
    {F : Scheme.{u}ᵒᵖ ⥤ Type u} (p : F ⟶ yoneda.obj (Spec (CommRingCat.of R)))
    (mapB : ∀ {T : Type u} [CommRing T] (f : R' →+* T),
      FiberPt F p (specHom (algebraMap R R')) T (specHom f) ≃
        SpfHom K T (f.comp (algebraMap R R')))
    (hmapB_nat : ∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2]
      (f : R' →+* T1) (h : T1 →+* T2)
      (x : FiberPt F p (specHom (algebraMap R R')) T1 (specHom f)),
      (mapB (h.comp f) (FiberPt.map p (specHom (algebraMap R R')) h
        (specHom_comp f h).symm x)).1 = h.comp (mapB f x).1)
    (hmapB_indep : ∀ {T : Type u} [CommRing T] (f1 f2 : R' →+* T)
      (h12 : f1.comp (algebraMap R R') = f2.comp (algebraMap R R'))
      (x : FiberPt F p (specHom (algebraMap R R')) T (specHom f1)),
      (mapB f2 ⟨x.1, by rw [x.2, ← specHom_comp, ← specHom_comp, h12]⟩).1 = (mapB f1 x).1)
    (T : CommRingCat.{u}) (x : F.obj (op (Spec T))) :
    let r0 : R →+* T := ringHomOfSpec (p.app (op (Spec T)) x)
    let _ : Algebra R T := RingHom.toAlgebra r0
    let i0 : T →+* T ⊗[R] R' :=
      (Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] R').toRingHom
    let f' : R' →+* T ⊗[R] R' :=
      (Algebra.TensorProduct.includeRight : R' →ₐ[R] T ⊗[R] R').toRingHom
    ∃! psi : SpfHom K T r0, i0.comp psi.1 =
      (mapB f' ⟨F.map (specHom i0).op x, by
        have hn : p.app (op (Spec (CommRingCat.of (T ⊗[R] R')))) (F.map (specHom i0).op x) =
            specHom i0 ≫ p.app (op (Spec T)) x :=
          ConcreteCategory.congr_hom (p.naturality (specHom i0).op) x
        rw [hn, show p.app (op (Spec T)) x = specHom r0 from (Scheme.Spec.map_preimage _).symm,
          ← specHom_comp, ← specHom_comp]
        congr 1; ext r; exact (Algebra.TensorProduct.includeLeft.commutes r).trans
          (Algebra.TensorProduct.includeRight.commutes r).symm⟩).1 := by
  let r0 : R →+* T := ringHomOfSpec (p.app (op (Spec T)) x)
  let _ : Algebra R T := RingHom.toAlgebra r0
  have _ : Module.FaithfullyFlat T (T ⊗[R] R') := inferInstance
  let i0 : T →+* T ⊗[R] R' :=
    (Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] R').toRingHom
  let f' : R' →+* T ⊗[R] R' :=
    (Algebra.TensorProduct.includeRight : R' →ₐ[R] T ⊗[R] R').toRingHom
  have hir : f'.comp (algebraMap R R') = i0.comp r0 := by
    ext r; exact (Algebra.TensorProduct.includeRight.commutes r).trans
      (Algebra.TensorProduct.includeLeft.commutes r).symm
  let p1 : (T ⊗[R] R') →+* (T ⊗[R] R') ⊗[T] (T ⊗[R] R') :=
    (Algebra.TensorProduct.includeLeft : (T ⊗[R] R') →ₐ[T] _).toRingHom
  let p2 : (T ⊗[R] R') →+* (T ⊗[R] R') ⊗[T] (T ⊗[R] R') :=
    (Algebra.TensorProduct.includeRight : (T ⊗[R] R') →ₐ[T] _).toRingHom
  let xfib : FiberPt F p (specHom (algebraMap R R')) (T ⊗[R] R') (specHom f') :=
    ⟨F.map (specHom i0).op x, by
      have hn : p.app (op (Spec (CommRingCat.of (T ⊗[R] R')))) (F.map (specHom i0).op x) =
          specHom i0 ≫ p.app (op (Spec T)) x :=
        ConcreteCategory.congr_hom (p.naturality (specHom i0).op) x
      rw [hn, show p.app (op (Spec T)) x = specHom r0 from (Scheme.Spec.map_preimage _).symm,
        ← specHom_comp, ← specHom_comp, hir]⟩
  let psi0 := mapB f' xfib
  let psi' : SpfHom K (T ⊗[R] R') (i0.comp r0) := ⟨psi0.1, by rw [psi0.2.1, hir], psi0.2.2⟩
  refine spfHom_fpqc_descent K r0 psi' ?_
  let p1r : (T ⊗[R] R') →+* (T ⊗[R] R') ⊗[T] (T ⊗[R] R') :=
    { toFun := p1.toFun, map_one' := p1.map_one', map_mul' := p1.map_mul',
      map_zero' := p1.map_zero', map_add' := p1.map_add' }
  let p2r : (T ⊗[R] R') →+* (T ⊗[R] R') ⊗[T] (T ⊗[R] R') :=
    { toFun := p2.toFun, map_one' := p2.map_one', map_mul' := p2.map_mul',
      map_zero' := p2.map_zero', map_add' := p2.map_add' }
  change p1r.comp (mapB f' xfib).1 = p2r.comp (mapB f' xfib).1
  rw [← @hmapB_nat (T ⊗[R] R') ((T ⊗[R] R') ⊗[T] (T ⊗[R] R'))
        Algebra.TensorProduct.instCommRing Algebra.TensorProduct.instCommRing f' p1r xfib,
      ← @hmapB_nat (T ⊗[R] R') ((T ⊗[R] R') ⊗[T] (T ⊗[R] R'))
        Algebra.TensorProduct.instCommRing Algebra.TensorProduct.instCommRing f' p2r xfib]
  have h12r : (p1r.comp f').comp (algebraMap R R') = (p2r.comp f').comp (algebraMap R R') := by
    ext r; change p1 (f' (algebraMap R R' r)) = p2 (f' (algebraMap R R' r))
    rw [show f' (algebraMap R R' r) = i0 (r0 r) from RingHom.congr_fun hir r]
    exact ((Algebra.TensorProduct.includeLeft
      (R := T) (A := T ⊗[R] R') (B := T ⊗[R] R')).commutes (r0 r)).trans
      ((Algebra.TensorProduct.includeRight
        (R := T) (A := T ⊗[R] R') (B := T ⊗[R] R')).commutes (r0 r)).symm
  rw [← @hmapB_indep ((T ⊗[R] R') ⊗[T] (T ⊗[R] R')) Algebra.TensorProduct.instCommRing
        (p1r.comp f') (p2r.comp f') h12r]
  refine congr_arg Subtype.val (congr_arg
    (@mapB ((T ⊗[R] R') ⊗[T] (T ⊗[R] R')) Algebra.TensorProduct.instCommRing (p2r.comp f'))
    (Subtype.ext ?_))
  let sp1 := @specHom (T ⊗[R] R') ((T ⊗[R] R') ⊗[T] (T ⊗[R] R'))
    Algebra.TensorProduct.instCommRing Algebra.TensorProduct.instCommRing p1r
  let sp2 := @specHom (T ⊗[R] R') ((T ⊗[R] R') ⊗[T] (T ⊗[R] R'))
    Algebra.TensorProduct.instCommRing Algebra.TensorProduct.instCommRing p2r
  change F.map sp1.op (F.map (specHom i0).op x) = F.map sp2.op (F.map (specHom i0).op x)
  have hsp12 : sp1 ≫ specHom i0 = sp2 ≫ specHom i0 := by
    rw [← @specHom_comp T (T ⊗[R] R') ((T ⊗[R] R') ⊗[T] (T ⊗[R] R')) _
          Algebra.TensorProduct.instCommRing Algebra.TensorProduct.instCommRing i0 p1r,
        ← @specHom_comp T (T ⊗[R] R') ((T ⊗[R] R') ⊗[T] (T ⊗[R] R')) _
          Algebra.TensorProduct.instCommRing Algebra.TensorProduct.instCommRing i0 p2r]
    congr 1; ext t
    exact ((Algebra.TensorProduct.includeLeft
      (R := T) (A := T ⊗[R] R') (B := T ⊗[R] R')).commutes t).trans
      ((Algebra.TensorProduct.includeRight
        (R := T) (A := T ⊗[R] R') (B := T ⊗[R] R')).commutes t).symm
  rw [← types_comp_apply (F.map _), ← types_comp_apply (F.map _),
    ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hsp12]

private lemma fpqc_surj_step {R R' B : Type u}
    [CommRing R] [CommRing R'] [Algebra R R'] [Module.FaithfullyFlat R R']
    [CommRing B] [Algebra R B] (K : Ideal B)
    {F : Scheme.{u}ᵒᵖ ⥤ Type u} (hF : Presheaf.IsSheaf Scheme.fpqcTopology F)
    (p : F ⟶ yoneda.obj (Spec (CommRingCat.of R)))
    (mapB : ∀ {T : Type u} [CommRing T] (f : R' →+* T),
      FiberPt F p (specHom (algebraMap R R')) T (specHom f) ≃
        SpfHom K T (f.comp (algebraMap R R')))
    (hmapB_nat : ∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2]
      (f : R' →+* T1) (h : T1 →+* T2)
      (x : FiberPt F p (specHom (algebraMap R R')) T1 (specHom f)),
      (mapB (h.comp f) (FiberPt.map p (specHom (algebraMap R R')) h
        (specHom_comp f h).symm x)).1 = h.comp (mapB f x).1)
    (hmapB_indep : ∀ {T : Type u} [CommRing T] (f1 f2 : R' →+* T)
      (h12 : f1.comp (algebraMap R R') = f2.comp (algebraMap R R'))
      (x : FiberPt F p (specHom (algebraMap R R')) T (specHom f1)),
      (mapB f2 ⟨x.1, by rw [x.2, ← specHom_comp, ← specHom_comp, h12]⟩).1 = (mapB f1 x).1)
    (T : CommRingCat.{u}) (psi : B →+* T) (hnil : ∀ b ∈ K, IsNilpotent (psi b)) :
    let r0 : R →+* T := psi.comp (algebraMap R B)
    let _ : Algebra R T := RingHom.toAlgebra r0
    let i0 : T →+* T ⊗[R] R' :=
      (Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] R').toRingHom
    let f' : R' →+* T ⊗[R] R' :=
      (Algebra.TensorProduct.includeRight : R' →ₐ[R] T ⊗[R] R').toRingHom
    ∃ x : F.obj (op (Spec T)),
      p.app (op (Spec T)) x = specHom r0 ∧
      ∃ hpf, (mapB f' ⟨F.map (specHom i0).op x, hpf⟩).1 = i0.comp psi := by
  let r0 : R →+* T := psi.comp (algebraMap R B)
  let _ : Algebra R T := RingHom.toAlgebra r0
  have _ : Module.FaithfullyFlat T (T ⊗[R] R') := inferInstance
  let i0 : T →+* T ⊗[R] R' :=
    (Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] R').toRingHom
  let f' : R' →+* T ⊗[R] R' :=
    (Algebra.TensorProduct.includeRight : R' →ₐ[R] T ⊗[R] R').toRingHom
  have hir : f'.comp (algebraMap R R') = i0.comp r0 := by
    ext r; exact (Algebra.TensorProduct.includeRight.commutes r).trans
      (Algebra.TensorProduct.includeLeft.commutes r).symm
  let psi' : SpfHom K (T ⊗[R] R') (f'.comp (algebraMap R R')) :=
    ⟨i0.comp psi, by rw [hir, RingHom.comp_assoc], fun b hb => (hnil b hb).map i0⟩
  let xfib := (mapB f').symm psi'
  have hxfib : mapB f' xfib = psi' := (mapB f').apply_symm_apply psi'
  let p1 := (Algebra.TensorProduct.includeLeft :
    (T ⊗[R] R') →ₐ[T] (T ⊗[R] R') ⊗[T] (T ⊗[R] R')).toRingHom
  let p2 := (Algebra.TensorProduct.includeRight :
    (T ⊗[R] R') →ₐ[T] (T ⊗[R] R') ⊗[T] (T ⊗[R] R')).toRingHom
  let p1r : (T ⊗[R] R') →+* (T ⊗[R] R') ⊗[T] (T ⊗[R] R') :=
    { toFun := p1.toFun, map_one' := p1.map_one', map_mul' := p1.map_mul',
      map_zero' := p1.map_zero', map_add' := p1.map_add' }
  let p2r : (T ⊗[R] R') →+* (T ⊗[R] R') ⊗[T] (T ⊗[R] R') :=
    { toFun := p2.toFun, map_one' := p2.map_one', map_mul' := p2.map_mul',
      map_zero' := p2.map_zero', map_add' := p2.map_add' }
  have h12r : (p1r.comp f').comp (algebraMap R R') = (p2r.comp f').comp (algebraMap R R') := by
    ext r; change p1 (f' (algebraMap R R' r)) = p2 (f' (algebraMap R R' r))
    rw [show f' (algebraMap R R' r) = i0 (r0 r) from RingHom.congr_fun hir r]
    exact ((Algebra.TensorProduct.includeLeft
      (R := T) (A := T ⊗[R] R') (B := T ⊗[R] R')).commutes (r0 r)).trans
      ((Algebra.TensorProduct.includeRight
        (R := T) (A := T ⊗[R] R') (B := T ⊗[R] R')).commutes (r0 r)).symm
  let sp1 := @specHom (T ⊗[R] R') ((T ⊗[R] R') ⊗[T] (T ⊗[R] R'))
    Algebra.TensorProduct.instCommRing Algebra.TensorProduct.instCommRing p1r
  let sp2 := @specHom (T ⊗[R] R') ((T ⊗[R] R') ⊗[T] (T ⊗[R] R'))
    Algebra.TensorProduct.instCommRing Algebra.TensorProduct.instCommRing p2r
  have hp1p2 : F.map sp1.op xfib.1 = F.map sp2.op xfib.1 := by
    let y1f := @FiberPt.map F _ _ p (specHom (algebraMap R R'))
      (T ⊗[R] R') ((T ⊗[R] R') ⊗[T] (T ⊗[R] R'))
      Algebra.TensorProduct.instCommRing Algebra.TensorProduct.instCommRing
      _ _ p1r (@specHom_comp R' (T ⊗[R] R') ((T ⊗[R] R') ⊗[T] (T ⊗[R] R')) _
        Algebra.TensorProduct.instCommRing
        Algebra.TensorProduct.instCommRing f' p1r).symm xfib
    have hy1f : p.app (op (Spec (CommRingCat.of ((T ⊗[R] R') ⊗[T] (T ⊗[R] R'))))) y1f.1 =
        @specHom R' ((T ⊗[R] R') ⊗[T] (T ⊗[R] R')) _
          Algebra.TensorProduct.instCommRing (p2r.comp f') ≫ specHom (algebraMap R R') :=
      y1f.2.trans (by
        rw [← @specHom_comp R R' _ _ _ Algebra.TensorProduct.instCommRing,
            ← @specHom_comp R R' _ _ _ Algebra.TensorProduct.instCommRing, h12r])
    suffices hfeq : (⟨y1f.1, hy1f⟩ :
          @FiberPt F _ _ p (specHom (algebraMap R R')) ((T ⊗[R] R') ⊗[T] (T ⊗[R] R'))
            Algebra.TensorProduct.instCommRing
            (@specHom R' ((T ⊗[R] R') ⊗[T] (T ⊗[R] R')) _
              Algebra.TensorProduct.instCommRing (p2r.comp f'))) =
        @FiberPt.map F _ _ p _ (T ⊗[R] R') ((T ⊗[R] R') ⊗[T] (T ⊗[R] R'))
          Algebra.TensorProduct.instCommRing Algebra.TensorProduct.instCommRing
          _ _ p2r (@specHom_comp R' (T ⊗[R] R') ((T ⊗[R] R') ⊗[T] (T ⊗[R] R')) _
            Algebra.TensorProduct.instCommRing
            Algebra.TensorProduct.instCommRing f' p2r).symm xfib from
      congr_arg Subtype.val hfeq
    apply (@mapB ((T ⊗[R] R') ⊗[T] (T ⊗[R] R')) Algebra.TensorProduct.instCommRing
      (p2r.comp f')).injective
    apply Subtype.ext
    rw [@hmapB_indep _ Algebra.TensorProduct.instCommRing _ _ h12r,
        @hmapB_nat _ _ Algebra.TensorProduct.instCommRing Algebra.TensorProduct.instCommRing,
        @hmapB_nat _ _ Algebra.TensorProduct.instCommRing Algebra.TensorProduct.instCommRing,
        hxfib]
    ext b; change p1 (i0 (psi b)) = p2 (i0 (psi b))
    exact ((Algebra.TensorProduct.includeLeft
      (R := T) (A := T ⊗[R] R') (B := T ⊗[R] R')).commutes (psi b)).trans
      ((Algebra.TensorProduct.includeRight
        (R := T) (A := T ⊗[R] R') (B := T ⊗[R] R')).commutes (psi b)).symm
  obtain ⟨x, hx, _⟩ := @sheaf_spec_fpqc_descent F hF T (T ⊗[R] R') _
    Algebra.TensorProduct.instCommRing Algebra.TensorProduct.leftAlgebra inferInstance xfib.1 hp1p2
  have hi0_inj : Function.Injective i0 :=
    algebraMap_injective_of_faithfullyFlat (T := T) (T' := T ⊗[R] R')
  have hpx : p.app (op (Spec T)) x = specHom r0 := by
    have hn : p.app (op (Spec (CommRingCat.of (T ⊗[R] R')))) (F.map (specHom i0).op x) =
        specHom i0 ≫ p.app (op (Spec T)) x :=
      ConcreteCategory.congr_hom (p.naturality (specHom i0).op) x
    have hpx0 : p.app (op (Spec T)) x = specHom (ringHomOfSpec (p.app (op (Spec T)) x)) :=
      (Scheme.Spec.map_preimage _).symm
    have hx' : F.map (specHom i0).op x = xfib.1 := hx
    have hn' : specHom i0 ≫ p.app (op (Spec T)) x =
        specHom f' ≫ specHom (algebraMap R R') := hn.symm.trans (hx' ▸ xfib.2)
    rw [← specHom_comp, hir, hpx0, ← specHom_comp] at hn'
    have hr := congr_arg ringHomOfSpec hn'.symm
    rw [ringHom_specHom, ringHom_specHom] at hr
    rw [hpx0]; congr 1; ext r; exact hi0_inj (RingHom.congr_fun hr.symm r)
  refine ⟨x, hpx, hx.symm ▸ xfib.2, ?_⟩
  rw [show (⟨F.map (specHom i0).op x, hx.symm ▸ xfib.2⟩ : FiberPt F p _ _ (specHom f')) = xfib from
    Subtype.ext hx, hxfib]

private lemma fpqc_inj_congr {R R' B T : Type u}
    [CommRing R] [CommRing R'] [Algebra R R'] [CommRing B] [CommRing T]
    {F : Scheme.{u}ᵒᵖ ⥤ Type u} (p : F ⟶ yoneda.obj (Spec (CommRingCat.of R)))
    (K : Ideal B) [Algebra R B]
    (mapB : ∀ {S : Type u} [CommRing S] (f : R' →+* S),
      FiberPt F p (specHom (algebraMap R R')) S (specHom f) ≃
        SpfHom K S (f.comp (algebraMap R R')))
    (x1 x2 : F.obj (op (Spec (CommRingCat.of T))))
    {r1 r2 : R →+* T} (hr : r1 = r2) {phi1 phi2 : B →+* T} (hphi : phi1 = phi2)
    (h1 : letI : Algebra R T := RingHom.toAlgebra r1
      ∃ hpf1, (Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] R').toRingHom.comp phi1 =
        (mapB (Algebra.TensorProduct.includeRight : R' →ₐ[R] T ⊗[R] R').toRingHom
          ⟨F.map (specHom (Algebra.TensorProduct.includeLeft :
            T →ₐ[R] T ⊗[R] R').toRingHom).op x1, hpf1⟩).1)
    (h2 : letI : Algebra R T := RingHom.toAlgebra r2
      ∃ hpf2, (Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] R').toRingHom.comp phi2 =
        (mapB (Algebra.TensorProduct.includeRight : R' →ₐ[R] T ⊗[R] R').toRingHom
          ⟨F.map (specHom (Algebra.TensorProduct.includeLeft :
            T →ₐ[R] T ⊗[R] R').toRingHom).op x2, hpf2⟩).1) :
    let _ : Algebra R T := RingHom.toAlgebra r1
    F.map (specHom (Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] R').toRingHom).op x1 =
      F.map (specHom (Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] R').toRingHom).op x2 := by
  subst hr; subst hphi
  let _ : Algebra R T := RingHom.toAlgebra r1
  rcases h1 with ⟨_, e1⟩
  rcases h2 with ⟨_, e2⟩
  have hfib := (mapB (Algebra.TensorProduct.includeRight : R' →ₐ[R] T ⊗[R] R').toRingHom).injective
    (Subtype.ext (e1.symm.trans e2))
  exact congr_arg Subtype.val hfib

private lemma fpqc_surj_congr {R R' B T : Type u}
    [CommRing R] [CommRing R'] [Algebra R R'] [Module.FaithfullyFlat R R']
    [CommRing B] [Algebra R B] [CommRing T]
    {F : Scheme.{u}ᵒᵖ ⥤ Type u} (p : F ⟶ yoneda.obj (Spec (CommRingCat.of R)))
    (K : Ideal B)
    (mapB : ∀ {S : Type u} [CommRing S] (f : R' →+* S),
      FiberPt F p (specHom (algebraMap R R')) S (specHom f) ≃
        SpfHom K S (f.comp (algebraMap R R')))
    (x : F.obj (op (Spec (CommRingCat.of T))))
    {r1 r2 : R →+* T} (hr : r1 = r2) {phi1 phi2 : B →+* T}
    (h1 : letI : Algebra R T := RingHom.toAlgebra r1
      ∃ hpf1, (Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] R').toRingHom.comp phi1 =
        (mapB (Algebra.TensorProduct.includeRight : R' →ₐ[R] T ⊗[R] R').toRingHom
          ⟨F.map (specHom (Algebra.TensorProduct.includeLeft :
            T →ₐ[R] T ⊗[R] R').toRingHom).op x, hpf1⟩).1)
    (h2 : letI : Algebra R T := RingHom.toAlgebra r2
      ∃ hpf2, (Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] R').toRingHom.comp phi2 =
        (mapB (Algebra.TensorProduct.includeRight : R' →ₐ[R] T ⊗[R] R').toRingHom
          ⟨F.map (specHom (Algebra.TensorProduct.includeLeft :
            T →ₐ[R] T ⊗[R] R').toRingHom).op x, hpf2⟩).1) :
    phi1 = phi2 := by
  subst hr
  let _ : Algebra R T := RingHom.toAlgebra r1
  have _ : Module.FaithfullyFlat T (T ⊗[R] R') := inferInstance
  have hinj : Function.Injective (algebraMap T (T ⊗[R] R')) :=
    algebraMap_injective_of_faithfullyFlat
  rcases h1 with ⟨_, e1⟩
  rcases h2 with ⟨_, e2⟩
  have heq := e1.trans e2.symm
  ext b; exact hinj (RingHom.congr_fun heq b)

private lemma fpqc_inj_close {R R' T : Type u}
    [CommRing R] [CommRing R'] [Algebra R R'] [Module.FaithfullyFlat R R']
    [CommRing T] [Algebra R T]
    {F : Scheme.{u}ᵒᵖ ⥤ Type u} (hF : Presheaf.IsSheaf Scheme.fpqcTopology F)
    {x1 x2 : F.obj (op (Spec (CommRingCat.of T)))}
    (hx' : F.map (specHom (Algebra.TensorProduct.includeLeft :
        T →ₐ[R] T ⊗[R] R').toRingHom).op x1 =
      F.map (specHom (Algebra.TensorProduct.includeLeft :
        T →ₐ[R] T ⊗[R] R').toRingHom).op x2) :
    x1 = x2 := by
  have _ : Module.FaithfullyFlat T (T ⊗[R] R') := inferInstance
  let i0 : T →+* T ⊗[R] R' :=
    (Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] R').toRingHom
  let p1 := (Algebra.TensorProduct.includeLeft :
    (T ⊗[R] R') →ₐ[T] (T ⊗[R] R') ⊗[T] (T ⊗[R] R')).toRingHom
  let p2 := (Algebra.TensorProduct.includeRight :
    (T ⊗[R] R') →ₐ[T] (T ⊗[R] R') ⊗[T] (T ⊗[R] R')).toRingHom
  let p1r : (T ⊗[R] R') →+* (T ⊗[R] R') ⊗[T] (T ⊗[R] R') :=
    { toFun := p1.toFun, map_one' := p1.map_one', map_mul' := p1.map_mul',
      map_zero' := p1.map_zero', map_add' := p1.map_add' }
  let p2r : (T ⊗[R] R') →+* (T ⊗[R] R') ⊗[T] (T ⊗[R] R') :=
    { toFun := p2.toFun, map_one' := p2.map_one', map_mul' := p2.map_mul',
      map_zero' := p2.map_zero', map_add' := p2.map_add' }
  let sp1 := @specHom (T ⊗[R] R') ((T ⊗[R] R') ⊗[T] (T ⊗[R] R'))
    Algebra.TensorProduct.instCommRing Algebra.TensorProduct.instCommRing p1r
  let sp2 := @specHom (T ⊗[R] R') ((T ⊗[R] R') ⊗[T] (T ⊗[R] R'))
    Algebra.TensorProduct.instCommRing Algebra.TensorProduct.instCommRing p2r
  have hp1p2 : F.map sp1.op (F.map (specHom i0).op x1) =
      F.map sp2.op (F.map (specHom i0).op x1) := by
    have hsp : sp1 ≫ specHom i0 = sp2 ≫ specHom i0 := by
      rw [← @specHom_comp T (T ⊗[R] R') _ _ Algebra.TensorProduct.instCommRing
            Algebra.TensorProduct.instCommRing i0 p1r,
          ← @specHom_comp T (T ⊗[R] R') _ _ Algebra.TensorProduct.instCommRing
            Algebra.TensorProduct.instCommRing i0 p2r]
      congr 1; ext t
      exact ((Algebra.TensorProduct.includeLeft
        (R := T) (A := T ⊗[R] R') (B := T ⊗[R] R')).commutes t).trans
        ((Algebra.TensorProduct.includeRight
          (R := T) (A := T ⊗[R] R') (B := T ⊗[R] R')).commutes t).symm
    rw [← types_comp_apply (F.map (specHom i0).op), ← types_comp_apply (F.map (specHom i0).op),
      ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hsp]
  have huniq := (Classical.choose_spec (@sheaf_spec_fpqc_descent F hF T (T ⊗[R] R') _
    Algebra.TensorProduct.instCommRing Algebra.TensorProduct.leftAlgebra inferInstance
    (F.map (specHom i0).op x1) hp1p2)).2
  exact (huniq x1 rfl).trans (huniq x2 hx'.symm).symm

private lemma fpqc_descent_spec {R : Type u} [CommRing R]
    (F : Scheme.{u}ᵒᵖ ⥤ Type u) (hF : Presheaf.IsSheaf Scheme.fpqcTopology F)
    (p : F ⟶ yoneda.obj (Spec (CommRingCat.of R)))
    (𝒰 : (Spec (CommRingCat.of R)).Cover.{v} Scheme.fpqcPrecoverage)
    (hloc : ∀ i : 𝒰.I₀, IsFormalAffine (restrictAlong p (𝒰.f i))) :
    IsFormalAffine F := by
  have hZar : Presheaf.IsSheaf Scheme.zariskiTopology F :=
    (isSheaf_iff_isSheaf_of_type _ _).mpr
      (Presieve.isSheaf_of_le F Scheme.zariskiTopology_le_fpqcTopology
        ((isSheaf_iff_isSheaf_of_type _ _).mp hF))
  have hmem : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage (Spec (CommRingCat.of R)) := 𝒰.mem₀
  have hqc : QuasiCompactCover 𝒰.toPreZeroHypercover :=
    (Scheme.presieve₀_mem_qcPrecoverage_iff (E := 𝒰.toPreZeroHypercover)).mp hmem.1
  have hflat : ∀ i : 𝒰.I₀, Flat (𝒰.f i) := fun i =>
    hmem.2.2 (Presieve.ofArrows.mk i)
  have htop_cp : IsCompact ((⊤ : (Spec (CommRingCat.of R)).Opens) : Set (Spec (CommRingCat.of R))) :=
    isCompact_univ
  obtain ⟨m, idx, V, hVaff, hVcov⟩ :=
    @QuasiCompactCover.exists_isAffineOpen_of_isCompact _ 𝒰.toPreZeroHypercover hqc ⊤ htop_cp
  let Rk (k : Fin m) : Type u := Γ(𝒰.X (idx k), V k)
  let jk (k : Fin m) : Spec (CommRingCat.of (Rk k)) ⟶ 𝒰.X (idx k) :=
    (hVaff k).isoSpec.inv ≫ (V k).ι
  let rk (k : Fin m) : R →+* Rk k := ringHomOfSpec (jk k ≫ 𝒰.f (idx k))
  let algRk (k : Fin m) : Algebra R (Rk k) := RingHom.toAlgebra (rk k)
  have hjkf (k : Fin m) : jk k ≫ 𝒰.f (idx k) = specHom (algebraMap R (Rk k)) :=
    (specHom_ringHom _).symm
  have hflat_k : ∀ k : Fin m, Module.Flat R (Rk k) := fun k => by
    have : IsOpenImmersion (jk k) := inferInstance
    have : Flat (jk k) := inferInstance
    have : Flat (𝒰.f (idx k)) := hflat (idx k)
    have : Flat (specHom (algebraMap R (Rk k))) := by rw [← hjkf k]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).mp this
  let R' : Type u := ∀ k : Fin m, Rk k
  have _ : Module.Flat R R' := flat_fin_pi m Rk hflat_k
  have hsurj_R' : Function.Surjective (PrimeSpectrum.comap (algebraMap R R')) := by
    intro q
    have hq_mem : (q : (Spec (CommRingCat.of R)).carrier) ∈
        ⋃ k, (𝒰.f (idx k)).base '' (V k : Set _) := by
      rw [hVcov]; trivial
    obtain ⟨k, u, huV, huq⟩ := Set.mem_iUnion.mp hq_mem
    let uV : (V k : Scheme.{u}) := ⟨u, huV⟩
    let qk : Spec (CommRingCat.of (Rk k)) := (hVaff k).isoSpec.hom.base uV
    have hqk : (specHom (algebraMap R (Rk k))).base qk = q := by
      rw [← hjkf k, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      dsimp only [jk, qk]
      rw [← Scheme.Hom.comp_apply (hVaff k).isoSpec.hom (hVaff k).isoSpec.inv, Iso.hom_inv_id]
      exact huq
    refine ⟨PrimeSpectrum.comap (Pi.evalRingHom Rk k) qk, ?_⟩
    change PrimeSpectrum.comap ((Pi.evalRingHom Rk k).comp (algebraMap R R')) qk = q
    exact hqk
  have : Module.FaithfullyFlat R R' := Module.FaithfullyFlat.of_comap_surjective hsurj_R'
  have hloc_k : ∀ k : Fin m, _ := fun k =>
    restrict_to_affine_adic p (𝒰.f (idx k)) (jk k) (hjkf k) (hloc (idx k))
  choose Ck cRing cAlg Lk hLk_adic repk hnatk using hloc_k
  let _ := cRing; let _ := cAlg
  obtain ⟨J, hJadic, repA, hnatA⟩ := pi_adic_rep hZar p Rk Ck Lk hLk_adic repk hnatk
  let _ : ∀ k : Fin m, Algebra R (Ck k) := fun k =>
    RingHom.toAlgebra ((algebraMap (Rk k) (Ck k)).comp (algebraMap R (Rk k)))
  have _ : ∀ k : Fin m, IsScalarTower R (Rk k) (Ck k) := fun k =>
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let A : Type u := ∀ k : Fin m, Ck k
  let castFib {T : Type u} [CommRing T] {f1 f2 : R' →+* T}
      (h12 : f1.comp (algebraMap R R') = f2.comp (algebraMap R R')) :
      FiberPt F p (specHom (algebraMap R R')) T (specHom f1) →
      FiberPt F p (specHom (algebraMap R R')) T (specHom f2) :=
    fun x => ⟨x.1, by rw [x.2, ← specHom_comp, ← specHom_comp, h12]⟩
  let dd : SpfDescentDatum R R' A J :=
    { exch := fun f1 f2 h12 x => repA _ f2 (castFib h12 ((repA _ f1).symm x))
      exch_refl := fun f x => by
        change repA _ f ((repA _ f).symm x) = x
        exact (repA _ f).apply_symm_apply x
      exch_trans := fun f1 f2 f3 h12 h23 x => by
        change repA _ f3 (castFib h23 ((repA _ f2).symm (repA _ f2 (castFib h12 ((repA _ f1).symm x))))) =
          repA _ f3 (castFib (h12.trans h23) ((repA _ f1).symm x))
        rw [(repA _ f2).symm_apply_apply]
      exch_nat := fun f1 f2 h12 g x => by
        apply Subtype.ext
        let y1 := (repA _ f1).symm x
        have hy1 : repA _ f1 y1 = x := (repA _ f1).apply_symm_apply x
        have hmap1 : (repA _ (g.comp f1)).symm (SpfHom.map J g rfl x) =
            FiberPt.map p (specHom (algebraMap R R')) g (specHom_comp f1 g).symm y1 := by
          apply (repA _ (g.comp f1)).injective
          rw [Equiv.apply_symm_apply]
          apply Subtype.ext
          rw [hnatA f1 g y1, hy1]; rfl
        have hg12 : (g.comp f1).comp (algebraMap R R') = (g.comp f2).comp (algebraMap R R') := by
          rw [RingHom.comp_assoc, h12, ← RingHom.comp_assoc]
        change (repA _ (g.comp f2) (castFib hg12
          ((repA _ (g.comp f1)).symm (SpfHom.map J g rfl x)))).1 =
          g.comp (repA _ f2 (castFib h12 y1)).1
        rw [hmap1, ← hnatA f2 g (castFib h12 y1)]
        rfl }
  obtain ⟨B, bRing, bAlg, K, beta, hKfg, ⟨hKJ, hbijB⟩, hexchB⟩ := spfDescent_effective hJadic dd
  let := bRing; let := bAlg
  let G : Scheme.{u}ᵒᵖ ⥤ Type u := formalCompletion (Spec (CommRingCat.of B)) (specZeroLocus K)
  let mapB {T : Type u} [CommRing T] (f : R' →+* T) :
      FiberPt F p (specHom (algebraMap R R')) T (specHom f) ≃
        SpfHom K T (f.comp (algebraMap R R')) :=
    (repA T f).trans (Equiv.ofBijective _ (hbijB T f))
  have hmapB_nat : ∀ {T1 T2 : Type u} [CommRing T1] [CommRing T2]
      (f : R' →+* T1) (h : T1 →+* T2)
      (x : FiberPt F p (specHom (algebraMap R R')) T1 (specHom f)),
      (mapB (h.comp f) (FiberPt.map p (specHom (algebraMap R R')) h
        (specHom_comp f h).symm x)).1 = h.comp (mapB f x).1 := by
    intro T1 T2 _ _ f h x
    change ((repA T2 (h.comp f) _).1).comp beta.toRingHom = h.comp ((repA T1 f x).1.comp beta.toRingHom)
    rw [hnatA f h x, RingHom.comp_assoc]
  have hmapB_indep : ∀ {T : Type u} [CommRing T] (f1 f2 : R' →+* T)
      (h12 : f1.comp (algebraMap R R') = f2.comp (algebraMap R R'))
      (x : FiberPt F p (specHom (algebraMap R R')) T (specHom f1)),
      (mapB f2 (castFib h12 x)).1 = (mapB f1 x).1 := by
    intro T _ f1 f2 h12 x
    have := hexchB T f1 f2 h12 (repA T f1 x)
    change (dd.exch f1 f2 h12 (repA T f1 x)).1.comp beta.toRingHom = _ at this
    dsimp only [dd] at this
    rw [(repA T f1).symm_apply_apply] at this
    exact this
  have hspec_bij : ∀ (T : CommRingCat.{u}),
      ∃ fn : F.obj (op (Spec T)) → G.obj (op (Spec T)),
        Function.Bijective fn ∧
        ∀ (x : F.obj (op (Spec T))),
          let r0 : R →+* T := ringHomOfSpec (p.app (op (Spec T)) x)
          let algRT : Algebra R T := RingHom.toAlgebra r0
          let T' : Type u := @TensorProduct R _ T R' _ _ algRT.toModule _
          let := algRT
          let i0 : T →+* T' := (Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] R').toRingHom
          let f' : R' →+* T' := (Algebra.TensorProduct.includeRight : R' →ₐ[R] T ⊗[R] R').toRingHom
          (ringHomOfSpec (fn x).1).comp (algebraMap R B) = r0 ∧
          i0.comp (ringHomOfSpec (fn x).1) =
            (mapB f' ⟨F.map (specHom i0).op x, by
              have hn : p.app (op (Spec (CommRingCat.of (T ⊗[R] R')))) (F.map (specHom i0).op x) =
                  specHom i0 ≫ p.app (op (Spec T)) x :=
                ConcreteCategory.congr_hom (p.naturality (specHom i0).op) x
              rw [hn, show p.app (op (Spec T)) x = specHom r0 from (Scheme.Spec.map_preimage _).symm,
                ← specHom_comp, ← specHom_comp]
              congr 1; ext r; exact (Algebra.TensorProduct.includeLeft.commutes r).trans
                (Algebra.TensorProduct.includeRight.commutes r).symm⟩).1 := by
    intro T
    have hfn_ex := fpqc_fn_exists K p mapB hmapB_nat hmapB_indep T
    let fn : F.obj (op (Spec T)) → G.obj (op (Spec T)) := fun x =>
      let psi := Classical.choose (hfn_ex x)
      ⟨specHom psi.1, (range_specHom_subset_iff K psi.1).mpr psi.2.2⟩
    have hfn_prop : ∀ x : F.obj (op (Spec T)),
        let r0 : R →+* T := ringHomOfSpec (p.app (op (Spec T)) x)
        let : Algebra R T := RingHom.toAlgebra r0
        let i0 : T →+* T ⊗[R] R' :=
          (Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] R').toRingHom
        let f' : R' →+* T ⊗[R] R' :=
          (Algebra.TensorProduct.includeRight : R' →ₐ[R] T ⊗[R] R').toRingHom
        (ringHomOfSpec (fn x).1).comp (algebraMap R B) = r0 ∧
        i0.comp (ringHomOfSpec (fn x).1) = (mapB f' ⟨F.map (specHom i0).op x, by
          have hn : p.app (op (Spec (CommRingCat.of (T ⊗[R] R')))) (F.map (specHom i0).op x) =
              specHom i0 ≫ p.app (op (Spec T)) x :=
            ConcreteCategory.congr_hom (p.naturality (specHom i0).op) x
          rw [hn, show p.app (op (Spec T)) x = specHom r0 from (Scheme.Spec.map_preimage _).symm,
            ← specHom_comp, ← specHom_comp]
          congr 1; ext r; exact (Algebra.TensorProduct.includeLeft.commutes r).trans
            (Algebra.TensorProduct.includeRight.commutes r).symm⟩).1 := by
      intro x
      dsimp only [fn]
      rw [ringHom_specHom]
      exact ⟨(Classical.choose (hfn_ex x)).2.1, (Classical.choose_spec (hfn_ex x)).1⟩
    refine ⟨fn, ⟨?_, ?_⟩, hfn_prop⟩
    · intro x1 x2 h12
      have hphi : ringHomOfSpec (fn x1).1 = ringHomOfSpec (fn x2).1 := by rw [h12]
      have hr : ringHomOfSpec (p.app (op (Spec T)) x1) =
          ringHomOfSpec (p.app (op (Spec T)) x2) := by
        rw [← (hfn_prop x1).1, ← (hfn_prop x2).1, hphi]
      let _ : Algebra R T := RingHom.toAlgebra (ringHomOfSpec (p.app (op (Spec T)) x1))
      exact fpqc_inj_close (R := R) (R' := R') hF
        (fpqc_inj_congr p K mapB x1 x2 hr hphi ⟨_, (hfn_prop x1).2⟩ ⟨_, (hfn_prop x2).2⟩)
    · intro gB
      let psi : B →+* T := ringHomOfSpec gB.1
      have hnil : ∀ b ∈ K, IsNilpotent (psi b) :=
        (range_specHom_subset_iff K psi).mp
          (by rw [show specHom psi = gB.1 from Scheme.Spec.map_preimage gB.1]; exact gB.2)
      let r0 : R →+* T := psi.comp (algebraMap R B)
      obtain ⟨x, hpx, hpf_x, hmap_x⟩ :=
        fpqc_surj_step K hF p mapB hmapB_nat hmapB_indep T psi hnil
      have hr0_eq : ringHomOfSpec (p.app (op (Spec T)) x) = r0 := by
        rw [hpx]; exact ringHom_specHom r0
      refine ⟨x, Subtype.ext ?_⟩
      dsimp only [fn]
      suffices hpsieq : (Classical.choose (hfn_ex x)).1 = psi by
        rw [hpsieq]; exact Scheme.Spec.map_preimage gB.1
      exact fpqc_surj_congr p K mapB x hr0_eq
        ⟨_, (Classical.choose_spec (hfn_ex x)).1⟩ ⟨hpf_x, hmap_x.symm⟩
  let eSpec (T : CommRingCat.{u}) : F.obj (op (Spec T)) ≃ G.obj (op (Spec T)) :=
    Equiv.ofBijective (Classical.choose (hspec_bij T)) (Classical.choose_spec (hspec_bij T)).1
  have heSpec_nat : ∀ {T1 T2 : CommRingCat.{u}} (h : T1 ⟶ T2) (x : F.obj (op (Spec T1))),
      eSpec T2 (F.map (Spec.map h).op x) = G.map (Spec.map h).op (eSpec T1 x) := by
    intro T1 T2 h x
    apply Subtype.ext
    change (eSpec T2 (F.map (specHom h.hom).op x)).1 = specHom h.hom ≫ (eSpec T1 x).1
    have h1 := (Classical.choose_spec (hspec_bij T1)).2 x
    have h2 := (Classical.choose_spec (hspec_bij T2)).2 (F.map (specHom h.hom).op x)
    let r1 : R →+* T1 := ringHomOfSpec (p.app (op (Spec T1)) x)
    let r2 : R →+* T2 := ringHomOfSpec (p.app (op (Spec T2)) (F.map (specHom h.hom).op x))
    have hr2 : r2 = h.hom.comp r1 := by
      have hn : p.app (op (Spec T2)) (F.map (specHom h.hom).op x) =
          specHom h.hom ≫ p.app (op (Spec T1)) x :=
        ConcreteCategory.congr_hom (p.naturality (specHom h.hom).op) x
      dsimp only [r2]
      rw [hn, show p.app (op (Spec T1)) x = specHom r1 from (Scheme.Spec.map_preimage _).symm,
        ← specHom_comp, ringHom_specHom]
    let _ : Algebra R T1 := RingHom.toAlgebra r1
    let _ : Algebra R T2 := RingHom.toAlgebra r2
    have _ : Module.FaithfullyFlat T2 (T2 ⊗[R] R') := inferInstance
    let i1 : T1 →+* T1 ⊗[R] R' :=
      (Algebra.TensorProduct.includeLeft : T1 →ₐ[R] T1 ⊗[R] R').toRingHom
    let f1 : R' →+* T1 ⊗[R] R' :=
      (Algebra.TensorProduct.includeRight : R' →ₐ[R] T1 ⊗[R] R').toRingHom
    let i2 : T2 →+* T2 ⊗[R] R' :=
      (Algebra.TensorProduct.includeLeft : T2 →ₐ[R] T2 ⊗[R] R').toRingHom
    let f2 : R' →+* T2 ⊗[R] R' :=
      (Algebra.TensorProduct.includeRight : R' →ₐ[R] T2 ⊗[R] R').toRingHom
    obtain ⟨hT, hhT⟩ := tensor_ringHom_lift (R := R) (i2.comp h.hom) f2 (fun r => by
      change i2 (h.hom (r1 r)) = f2 (algebraMap R R' r)
      rw [← RingHom.comp_apply h.hom r1, ← hr2]
      exact (Algebra.TensorProduct.includeLeft (R := R) (A := T2) (B := R')).commutes r |>.trans
        ((Algebra.TensorProduct.includeRight (R := R) (A := T2) (B := R')).commutes r).symm)
    have hhT_i : hT.comp i1 = i2.comp h.hom := by
      ext t; change hT (t ⊗ₜ[R] 1) = _; rw [hhT, map_one, mul_one]
    have hhT_f : hT.comp f1 = f2 := by
      apply RingHom.ext; intro r'; change hT (1 ⊗ₜ[R] r') = _; rw [hhT, map_one, one_mul]
    have hi2_inj : Function.Injective i2 :=
      algebraMap_injective_of_faithfullyFlat (T := T2) (T' := T2 ⊗[R] R')
    rw [show (eSpec T2 (F.map (specHom h.hom).op x)).1 =
          specHom (ringHomOfSpec (eSpec T2 (F.map (specHom h.hom).op x)).1) from
          (Scheme.Spec.map_preimage _).symm,
        show (eSpec T1 x).1 = specHom (ringHomOfSpec (eSpec T1 x).1) from
          (Scheme.Spec.map_preimage _).symm,
        ← specHom_comp]
    have heq2 : i2.comp (ringHomOfSpec (Classical.choose (hspec_bij T2)
          (F.map (specHom h.hom).op x)).1) =
        (i2.comp h.hom).comp (ringHomOfSpec (Classical.choose (hspec_bij T1) x).1) := by
      refine h2.2.trans ?_
      rw [← hhT_i, RingHom.comp_assoc, h1.2]
      refine Eq.trans ?_ (hmapB_nat f1 hT _)
      have hsp_i : specHom hT ≫ specHom i1 = specHom i2 ≫ specHom h.hom := by
        rw [← specHom_comp, ← specHom_comp, hhT_i]
      have hsub : F.map (specHom hT).op (F.map (specHom i1).op x) =
          F.map (specHom i2).op (F.map (specHom h.hom).op x) := by
        rw [← types_comp_apply (F.map (specHom i1).op),
          ← types_comp_apply (F.map (specHom h.hom).op),
          ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hsp_i]
      have hfeq : ∀ (f2' : R' →+* T2 ⊗[R] R')
          (z1 : FiberPt F p (specHom (algebraMap R R')) (T2 ⊗[R] R') (specHom f2'))
          (z2 : FiberPt F p (specHom (algebraMap R R')) (T2 ⊗[R] R') (specHom f2)),
          f2' = f2 → z1.1 = z2.1 → (mapB f2 z2).1 = (mapB f2' z1).1 := by
        rintro _ z1 z2 rfl hz; rw [show z2 = z1 from Subtype.ext hz.symm]
      exact hfeq (hT.comp f1) _ _ hhT_f hsub
    congr 1; apply RingHom.ext; intro b; apply hi2_inj
    exact RingHom.congr_fun heq2 b
  obtain ⟨isoFG⟩ := natIso_of_spec_equiv hZar
    (formalCompletion_isZariskiSheaf (Spec (CommRingCat.of B)) (specZeroLocus K))
    eSpec heSpec_nat
  exact ⟨Spec (CommRingCat.of B), inferInstance, specZeroLocus K,
    isClosed_specZeroLocus K, isCompact_compl_specZeroLocus hKfg, ⟨isoFG⟩⟩

private lemma fpqc_descent_general (S : Scheme.{u}) [IsAffine S]
    (F : Scheme.{u}ᵒᵖ ⥤ Type u) (hF : Presheaf.IsSheaf Scheme.fpqcTopology F)
    (p : F ⟶ yoneda.obj S) (𝒰 : S.Cover.{v} Scheme.fpqcPrecoverage)
    (hloc : ∀ i : 𝒰.I₀, IsFormalAffine (restrictAlong p (𝒰.f i))) :
    IsFormalAffine F := by
  let R : Type u := Γ(S, ⊤)
  let eS : S ≅ Spec (CommRingCat.of R) := S.isoSpec
  let p' : F ⟶ yoneda.obj (Spec (CommRingCat.of R)) := p ≫ yoneda.map eS.hom
  let 𝒰' : (Spec (CommRingCat.of R)).Cover.{v} Scheme.fpqcPrecoverage :=
    { I₀ := 𝒰.I₀
      X := 𝒰.X
      f := fun i => 𝒰.f i ≫ eS.hom
      mem₀ := by
        have hmemS := 𝒰.mem₀
        have hqcS : QuasiCompactCover 𝒰.toPreZeroHypercover :=
          (Scheme.presieve₀_mem_qcPrecoverage_iff (E := 𝒰.toPreZeroHypercover)).mp hmemS.1
        have hflatS : ∀ i : 𝒰.I₀, Flat (𝒰.f i) := fun i =>
          hmemS.2.2 (Presieve.ofArrows.mk i)
        refine ⟨(Scheme.presieve₀_mem_qcPrecoverage_iff
          (E := ⟨𝒰.I₀, 𝒰.X, fun i => 𝒰.f i ≫ eS.hom⟩)).mpr ⟨fun {U} hU => ?_⟩,
          ⟨fun x => ?_, fun {_ _} hf => ?_⟩⟩
        · have hUS : IsAffineOpen ((TopologicalSpace.Opens.map eS.hom.base).obj U) := by
            have heq : (TopologicalSpace.Opens.map eS.hom.base).obj U = eS.inv ''ᵁ U := by
              ext y
              simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage,
                Scheme.Hom.coe_image, Set.mem_image]
              refine ⟨fun hy => ⟨eS.hom.base y, hy, ?_⟩, fun ⟨z, hz, hzy⟩ => ?_⟩
              · rw [← Scheme.Hom.comp_apply, eS.hom_inv_id]; rfl
              · rwa [← hzy, ← Scheme.Hom.comp_apply, eS.inv_hom_id]
            rw [heq]; exact hU.image_of_isOpenImmersion eS.inv
          obtain ⟨s, hsfin, V, hVcp, hVcov⟩ :=
            @QuasiCompactCover.isCompactOpenCovered_of_isAffineOpen _ _ hqcS _ hUS
          refine ⟨s, hsfin, V, hVcp, ?_⟩
          ext x
          simp only [Set.mem_iUnion, Set.mem_image]
          constructor
          · rintro ⟨i, hi, y, hy, rfl⟩
            rw [Scheme.Hom.comp_apply]
            have hmemU : (𝒰.f i).base y ∈
                ((TopologicalSpace.Opens.map eS.hom.base).obj U : Set S) := by
              rw [← hVcov]; exact Set.mem_iUnion₂.mpr ⟨i, hi, y, hy, rfl⟩
            exact hmemU
          · intro hx
            have hmemU : eS.inv.base x ∈
                ((TopologicalSpace.Opens.map eS.hom.base).obj U : Set S) := by
              change eS.hom.base (eS.inv.base x) ∈ (U : Set _)
              rwa [← Scheme.Hom.comp_apply, eS.inv_hom_id]
            rw [← hVcov] at hmemU
            obtain ⟨i, hi, y, hy, hyx⟩ := Set.mem_iUnion₂.mp hmemU
            have hyx' : (𝒰.f i).base y = eS.inv.base x := hyx
            refine ⟨i, hi, y, hy, ?_⟩
            rw [Scheme.Hom.comp_apply, hyx', ← Scheme.Hom.comp_apply, eS.inv_hom_id]; rfl
        · obtain ⟨_, _, hmf, y, hy⟩ := hmemS.2.1 (eS.inv.base x)
          cases hmf with
          | @of Y f0 hf =>
            cases hf with
            | mk i =>
              have hfi : (Presieve.ofArrows 𝒰.X (fun j => 𝒰.f j ≫ eS.hom)) (𝒰.f i ≫ eS.hom) :=
                Presieve.ofArrows.mk i
              refine ⟨_, _, Presieve.map.of (F := Scheme.forget) hfi, y, ?_⟩
              have hy' : (𝒰.f i).base y = eS.inv.base x := hy
              change (𝒰.f i ≫ eS.hom).base y = x
              rw [Scheme.Hom.comp_apply, hy', ← Scheme.Hom.comp_apply, eS.inv_hom_id]; rfl
        · rcases hf with ⟨i⟩
          have _ : Flat (𝒰.f i) := hflatS i
          infer_instance }
  refine fpqc_descent_spec F hF p' 𝒰' fun i => ?_
  rcases hloc i with ⟨X, hX, Z, hZcl, hZcp, ⟨iso⟩⟩
  have hiso : Nonempty (restrictAlong p' (𝒰'.f i) ≅ restrictAlong p (𝒰.f i)) := by
    let eY : yoneda.obj S ≅ yoneda.obj (Spec (CommRingCat.of R)) := yoneda.mapIso eS
    have hc : IsLimit (PullbackCone.mk
        (pullback.fst p (yoneda.map (𝒰.f i)))
        (pullback.snd p (yoneda.map (𝒰.f i)))
        (show pullback.fst p (yoneda.map (𝒰.f i)) ≫ p' =
            pullback.snd p (yoneda.map (𝒰.f i)) ≫ yoneda.map (𝒰'.f i) by
          simp only [p', 𝒰', Functor.map_comp, ← Category.assoc, pullback.condition])) :=
      PullbackCone.IsLimit.mk _
        (fun s => pullback.lift s.fst s.snd (by
          have := s.condition =≫ eY.inv
          simpa [p', 𝒰', eY, Category.assoc, ← Functor.map_comp] using this))
        (fun s => pullback.lift_fst _ _ _)
        (fun s => pullback.lift_snd _ _ _)
        (fun s m hm1 hm2 => pullback.hom_ext
          (hm1.trans (pullback.lift_fst _ _ _).symm)
          (hm2.trans (pullback.lift_snd _ _ _).symm))
    exact ⟨(pullbackIsPullback p' (yoneda.map (𝒰'.f i))).conePointUniqueUpToIso hc⟩
  exact ⟨X, hX, Z, hZcl, hZcp, ⟨(Classical.choice hiso).trans iso⟩⟩

private lemma etalePrecoverage_le_fpqcPrecoverage :
    Scheme.etalePrecoverage.{u} ≤ Scheme.fpqcPrecoverage.{u} :=
  le_trans (Scheme.precoverage_mono fun _ _ _ _ => ⟨inferInstance, inferInstance⟩)
    Scheme.fppfPrecoverage_le_fpqcPrecoverage

end MO500587Proof

end

theorem OMA.solution : type_of% @OMA.S_mo_500587.main :=
  ⟨fun S _ F hF p 𝒰 hloc =>
      MO500587Proof.fpqc_descent_general S F hF.1 p
        (𝒰.weaken AlgebraicGeometry.Scheme.zariskiPrecoverage_le_fpqcPrecoverage) hloc,
   fun S _ F hF p 𝒰 hloc =>
      MO500587Proof.fpqc_descent_general S F hF.1 p
        (𝒰.weaken MO500587Proof.etalePrecoverage_le_fpqcPrecoverage) hloc,
   fun S _ F hF p 𝒰 hloc =>
      MO500587Proof.fpqc_descent_general S F hF.1 p
        (𝒰.weaken AlgebraicGeometry.Scheme.fppfPrecoverage_le_fpqcPrecoverage) hloc,
   fun S _ F hF p 𝒰 hloc =>
      MO500587Proof.fpqc_descent_general S F hF.1 p 𝒰 hloc⟩
