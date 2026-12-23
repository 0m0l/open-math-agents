import OMAReductions.R_mo_341983_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-341983.lean (author @TeranUpchurch)
-- The declarations below are copied verbatim from that merged proof (only those this step uses; its
-- copyright notice and license text are kept), followed by this step's proof.

/-
Original proofs and graph-model identifications by Rishi Rajasekaran.
Copyright 2026 Rishi. Released under the Apache License, Version 2.0.
Source: https://github.com/rrajasek95/krenn-conjecture/tree/1db2e5a23d97e3b2d03c30c6d9af773111ec682b/formal
The all-orders source directory and the explicitly licensed upstream-adapter file are
redistributed under Apache 2.0; original notices and the license text are included here.
The single-file platform port and palette restriction at the pinned revision are by @shunyaekam.
Changes: group imports, concatenate modules, condense comments, remove unused exports,
replace generated extensionality with a proof, and adapt to pinned Mathlib.
The original source paths appear at their respective boundaries.
-/

-- Problem: Combinatorial equation system with exponentially many equations in quadratic many variables
-- Upstream: formal-conjectures statements/mo-341983.lean:0 (declaration OMA.S_mo_341983.main)
-- Credit: @TeranUpchurch (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Krenn.MatchingModel
open scoped BigOperators
abbrev q0 (N : ℕ) := Fin N
structure EdgeN (N D : ℕ) where
  u : q0 N
  v : q0 N
  i : Fin D
  j : Fin D
deriving DecidableEq
abbrev q1 (N D : ℕ) (α : Type*) := EdgeN N D → α
def q2 {N D : ℕ} (u v : q0 N) (i j : Fin D) : EdgeN N D :=
  ⟨u, v, i, j⟩
def q3 : (N : ℕ) → List (q0 N)
  | 0 => []
  | N + 1 => (0 : Fin (N + 1)) :: (q3 N).map Fin.succ
def q4 {α : Type*} [Semiring α] {N D : ℕ}
    (W : q1 N D α) (ι : q0 N → Fin D) : ℕ → List (q0 N) → α
  | 0, _ => 1
  | 1, _ => 0
  | _ + 2, [] => 1
  | _ + 2, [_] => 0
  | n + 2, v :: vs =>
      (vs.map fun u => W (q2 v u (ι v) (ι u)) *
        q4 W ι n (vs.erase u)).sum
def q5 {α : Type*} [Semiring α] {N D : ℕ}
    (W : q1 N D α) (ι : q0 N → Fin D) (L : List (q0 N)) : α :=
  q4 W ι L.length L
def q6 {N D : ℕ} (ι : q0 N → Fin D) (L : List (q0 N)) : Prop :=
  List.IsChain (fun v w => ι v = ι w) L
def q7 {N D : ℕ} (ι : q0 N → Fin D) : Prop :=
  q6 ι (q3 N)
instance {N D : ℕ} (ι : q0 N → Fin D) (L : List (q0 N)) :
    Decidable (q6 ι L) := by
  letI : DecidableRel (fun v w : q0 N => ι v = ι w) := fun v w => inferInstance
  unfold q6
  infer_instance
instance {N D : ℕ} (ι : q0 N → Fin D) : Decidable (q7 ι) := by
  unfold q7
  infer_instance
abbrev q8 (N D : ℕ) := q0 N × Fin D
abbrev q9 (N D : ℕ) (α : Type*) [CommSemiring α] :=
  MvPolynomial (q8 N D) α
variable {α : Type*} [CommSemiring α] {N D : ℕ}
noncomputable def q10 (W : q1 N D α) (v u : q0 N) :
    q9 N D α :=
  ∑ i : Fin D, ∑ j : Fin D,
    MvPolynomial.C (W (q2 v u i j)) *
      MvPolynomial.X (v, i) * MvPolynomial.X (u, j)
noncomputable def q11 (W : q1 N D α) :
    ℕ → List (q0 N) → q9 N D α
  | 0, _ => 1
  | 1, _ => 0
  | _ + 2, [] => 1
  | _ + 2, [_] => 0
  | n + 2, v :: vs =>
      (vs.map fun u => q10 W v u *
        q11 W n (vs.erase u)).sum
noncomputable def q12 (W : q1 N D α) (L : List (q0 N)) :
    q9 N D α := q11 W L.length L
noncomputable def q13 (ι : q0 N → Fin D) : q8 N D → α :=
  fun z => if z.2 = ι z.1 then 1 else 0
@[simp]
theorem q14 (W : q1 N D α) (ι : q0 N → Fin D) (v u : q0 N) :
    MvPolynomial.eval (q13 ι) (q10 W v u) =
      W (q2 v u (ι v) (ι u)) := by
  classical
  simp [q10, q13, MvPolynomial.eval_mul]
@[simp]
theorem q15 (W : q1 N D α) :
    q12 W [] = 1 := rfl
@[simp]
theorem q16 (W : q1 N D α) (v : q0 N) :
    q12 W [v] = 0 := rfl
noncomputable def q17 (ι : q0 N → Fin D) : List (q0 N) → q8 N D →₀ ℕ
  | [] => 0
  | v :: L => Finsupp.single (v, ι v) 1 + q17 ι L
theorem q18 (ι : q0 N → Fin D) (L : List (q0 N))
    (v : q0 N) (i : Fin D) (hi : i ≠ ι v) : q17 ι L (v, i) = 0 := by
  induction L with
  | nil => simp [q17]
  | cons u L ih =>
    have h : (u, ι u) ≠ (v, i) := by
      intro h
      have huv : u = v := congrArg Prod.fst h
      have hui : ι u = i := congrArg Prod.snd h
      exact hi (by simpa [huv] using hui.symm)
    simp [q17, h, ih]
@[simp]
theorem q19 (n : ℕ) : q3 n = List.finRange n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [q3, ih, List.finRange_succ]
theorem q20 (n : ℕ) : (q3 n).Nodup := by
  rw [q19]
  exact (List.pairwise_lt_finRange n).imp fun h => ne_of_lt h
@[simp]
theorem q21 (v : q0 N) : v ∈ q3 N := by simp
end Krenn.MatchingModel
namespace Krenn.SiteAlgebra
open scoped BigOperators
open MatchingModel
variable {R : Type*} {N D : ℕ}
section Ring
variable [CommRing R]
def q22 (N D : ℕ) (R : Type*) [CommRing R] :
    Set (q9 N D R) :=
  {P | ∃ (v : q0 N) (i j : Fin D),
    P = MvPolynomial.X (v, i) * MvPolynomial.X (v, j)}
noncomputable def q23 (N D : ℕ) (R : Type*) [CommRing R] :
    Ideal (q9 N D R) := Ideal.span (q22 N D R)
abbrev q24 (N D : ℕ) (R : Type*) [CommRing R] :=
  q9 N D R ⧸ q23 N D R
noncomputable def q25 : q9 N D R →+* q24 N D R :=
  Ideal.Quotient.mk (q23 N D R)
noncomputable def q26 (v : q0 N) (i : Fin D) : q24 N D R :=
  q25 (MvPolynomial.X (v, i))
@[simp]
theorem q27 (v : q0 N) (i j : Fin D) :
    q26 (R := R) v i * q26 v j = 0 := by
  rw [q26, q26, ← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span ⟨v, i, j, rfl⟩
@[simp]
theorem q28 (v : q0 N) (i : Fin D) : (q26 (R := R) v i) ^ 2 = 0 := by
  rw [pow_two, q27]
noncomputable def q29 (W : q1 N D R)
    (z t : q8 N D) : R :=
  if z.1 < t.1 then W (q2 z.1 t.1 z.2 t.2)
  else if t.1 < z.1 then W (q2 t.1 z.1 t.2 z.2) else 0
@[simp]
theorem q30 (W : q1 N D R) (v : q0 N) (i j : Fin D) :
    q29 W (v, i) (v, j) = 0 := by simp [q29]
end Ring
section Field
variable [Field R] [CharZero R]
noncomputable def q31 (S : q8 N D → q8 N D → R) :
    q9 N D R :=
  MvPolynomial.C ((2 : R)⁻¹) *
    ∑ z : q8 N D, ∑ t : q8 N D,
      MvPolynomial.C (S z t) * MvPolynomial.X z * MvPolynomial.X t
noncomputable def q32 (S : q8 N D → q8 N D → R)
    (z : q8 N D) : q9 N D R :=
  ∑ t : q8 N D, MvPolynomial.C (S z t) * MvPolynomial.X t
noncomputable def q33 (W : q1 N D R) : q9 N D R :=
  q31 (q29 W)
end Field
section QuotientCoefficients
variable [CommRing R]
theorem q34 (ι : q0 N → Fin D) (L : List (q0 N)) (v : q0 N) :
    q17 ι L (v, ι v) = L.count v := by
  induction L with
  | nil => simp [q17]
  | cons u L ih =>
    by_cases h : u = v
    · subst u
      simp [q17, ih, add_comm]
    · have hp : (u, ι u) ≠ (v, ι v) := by
        intro hp
        exact h (congrArg Prod.fst hp)
      simp [q17, hp, h, ih]
theorem q35 (ι : q0 N → Fin D) (L : List (q0 N))
    (hL : L.Nodup) (v : q0 N) : q17 ι L (v, ι v) ≤ 1 := by
  rw [q34, hL.count]
  split_ifs <;> omega
theorem q36 (ι : q0 N → Fin D) (L : List (q0 N)) (hL : L.Nodup)
    (v : q0 N) (i j : Fin D) (P : q9 N D R) :
    MvPolynomial.coeff (q17 ι L)
      ((MvPolynomial.X (v, i) * MvPolynomial.X (v, j)) * P) = 0 := by
  classical
  have hnot : ¬ (Finsupp.single (v, i) 1 + Finsupp.single (v, j) 1 ≤
      q17 ι L) := by
    intro h
    by_cases hi : i = ι v
    · by_cases hj : j = ι v
      · have hc := h (v, ι v)
        have hb := q35 ι L hL v
        simp [hi, hj] at hc
        omega
      · have hc := h (v, j)
        simp [q18 ι L v j hj] at hc
    · have hc := h (v, i)
      simp [q18 ι L v i hi] at hc
  have hmono : (MvPolynomial.X (v, i) * MvPolynomial.X (v, j) :
      q9 N D R) =
      MvPolynomial.monomial (Finsupp.single (v, i) 1 + Finsupp.single (v, j) 1) 1 := by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul]
  rw [hmono, MvPolynomial.coeff_monomial_mul', if_neg hnot]
theorem q37 (ι : q0 N → Fin D) (L : List (q0 N)) (hL : L.Nodup)
    (P : q9 N D R) (hP : P ∈ q23 N D R) :
    MvPolynomial.coeff (q17 ι L) P = 0 := by
  classical
  have hall : ∀ Q ∈ q23 N D R, ∀ A : q9 N D R,
      MvPolynomial.coeff (q17 ι L) (Q * A) = 0 := by
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem Q hQ =>
      rcases hQ with ⟨v, i, j, rfl⟩
      exact fun A => q36 ι L hL v i j A
    | zero => intro A; simp
    | add Q Q' _ _ ih ih' =>
      intro A
      simp [add_mul, ih A, ih' A]
    | smul A Q _ ih =>
      intro A'
      simpa only [smul_eq_mul, mul_assoc, mul_left_comm A Q] using ih (A * A')
  simpa using hall P hP 1
theorem q38 (ι : q0 N → Fin D) (L : List (q0 N)) (hL : L.Nodup)
    (P Q : q9 N D R) (h : q25 P = q25 Q) :
    MvPolynomial.coeff (q17 ι L) P =
      MvPolynomial.coeff (q17 ι L) Q := by
  have hmem : P - Q ∈ q23 N D R :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem P Q).mp h
  have hc := q37 ι L hL (P - Q) hmem
  rw [MvPolynomial.coeff_sub] at hc
  exact sub_eq_zero.mp hc
noncomputable def q39 (ι : q0 N → Fin D) : q24 N D R → R :=
  fun q => MvPolynomial.coeff (q17 ι (q3 N)) (Quotient.out q)
@[simp]
theorem q40 (ι : q0 N → Fin D) (P : q9 N D R) :
    q39 ι (q25 P) =
      MvPolynomial.coeff (q17 ι (q3 N)) P := by
  apply q38 ι (q3 N) (q20 N)
  exact Ideal.Quotient.mk_out (q25 P)
@[simp]
theorem q41 (ι : q0 N → Fin D)
    (a : R) (q : q24 N D R) :
    q39 ι (q25 (MvPolynomial.C a) * q) = a * q39 ι q := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
  change q39 ι (q25 (MvPolynomial.C a) * q25 P) =
    a * q39 ι (q25 P)
  calc
    q39 ι (q25 (MvPolynomial.C a) * q25 P) =
        q39 ι (q25 (MvPolynomial.C a * P)) :=
      congrArg (q39 ι) (map_mul q25 (MvPolynomial.C a) P).symm
    _ = _ := by rw [q40, MvPolynomial.coeff_C_mul,
      q40]
end QuotientCoefficients
section DividedPhysicalCoefficients
variable [Field R] [CharZero R]
end DividedPhysicalCoefficients
end Krenn.SiteAlgebra
namespace Krenn.RootResponse
open scoped BigOperators
open MatchingModel SiteAlgebra
variable {R : Type*} {N D : ℕ}
section Ring
variable [CommRing R]
noncomputable def q42 (p : q0 N) :
    q9 N D R →+* q9 N D R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun z => if z.1 = p then 0 else MvPolynomial.X z)
@[simp]
theorem q43 (p : q0 N) (a : R) :
    q42 (D := D) p (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [q42]
@[simp]
theorem q44 (p : q0 N) (z : q8 N D) :
    q42 (R := R) p (MvPolynomial.X z) =
      if z.1 = p then 0 else MvPolynomial.X z := by
  simp [q42]
noncomputable def q45 (p : q0 N) (i : Fin D)
    (P : q9 N D R) : q9 N D R :=
  q42 p (MvPolynomial.pderiv (p, i) P)
@[simp]
theorem q46 (p : q0 N) (i : Fin D) (P Q : q9 N D R) :
    q45 p i (P + Q) = q45 p i P + q45 p i Q := by
  simp [q45]
@[simp]
theorem q47 (p : q0 N) (i : Fin D) (a : R) :
    q45 p i (MvPolynomial.C a) = 0 := by simp [q45]
end Ring
section Field
variable [Field R] [CharZero R]
omit [CharZero R] in
theorem q48 (W : q1 N D R) (p : q0 N) (i : Fin D) :
    q42 p (q32 (q29 W) (p, i)) =
      q32 (q29 W) (p, i) := by
  classical
  unfold q32
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [map_mul, q43, q44]
  rcases z with ⟨v, j⟩
  by_cases hv : v = p
  · subst v
    simp
  · simp [hv]
noncomputable def q49 (W : q1 N D R) (p : q0 N) :
    q9 N D R := q42 p (q33 W)
noncomputable def q50 (W : q1 N D R) (h : Fin D) (p q : q0 N) : R :=
  if p = q then 0 else q5 W (fun _ => h) (((q3 N).erase p).erase q)
omit [CharZero R] in
@[simp]
theorem q51 (W : q1 N D R) (h : Fin D) (p : q0 N) :
    q50 W h p p = 0 := by simp [q50]
end Field
section SourceTensor
variable [Field R] [CharZero R]
noncomputable def q52 (W : q1 N D R) (p : q0 N)
    (a : Fin D → q9 N D R) : q9 N D R :=
  ∑ i : Fin D, a i * q32 (q29 W) (p, i)
end SourceTensor
end Krenn.RootResponse
namespace Krenn.ThreeMatching
open scoped Classical
variable {q0 C : Type*}
structure Matching (q0 : Type*) where
  partner : q0 → q0
  partner_partner : ∀ v, partner (partner v) = v
  partner_ne_self : ∀ v, partner v ≠ v
namespace Matching
theorem q53 {M L : Matching q0} (h : M.partner = L.partner) : M = L := by
  cases M
  cases L
  cases h
  rfl
def q54 (M : Matching q0) : SimpleGraph q0 where
  Adj v w := M.partner v = w
  symm := ⟨fun v w h => by rw [← h, M.partner_partner]⟩
  loopless := ⟨M.partner_ne_self⟩
@[simp]
theorem q55 (M : Matching q0) (v w : q0) :
    M.q54.Adj v w ↔ M.partner v = w := Iff.rfl
end Matching
def q56 (colours : C → Matching q0) (word : q0 → C) (M : Matching q0) : Prop :=
  ∀ v, M.partner v = (colours (word v)).partner v ∧ word (M.partner v) = word v
def q57 (colours : C → Matching q0) : Prop :=
  ∃ (M : Matching q0) (word : q0 → C), q56 colours word M ∧
    ∃ v w, word v ≠ word w
end Krenn.ThreeMatching
namespace Krenn.ThreeMatching
open scoped Classical
namespace Chord
variable {n : ℕ}
end Chord
end Krenn.ThreeMatching
namespace Krenn.ThreeMatching
variable {q0 C : Type*} [Fintype q0]
end Krenn.ThreeMatching
namespace Krenn.ThreeMatching
variable {q0 W C : Type*}
def Matching.map (M : Matching q0) (e : q0 ≃ W) : Matching W where
  partner w := e (M.partner (e.symm w))
  partner_partner w := by simp only [Equiv.symm_apply_apply, M.partner_partner, Equiv.apply_symm_apply]
  partner_ne_self w := by
    intro h
    have : M.partner (e.symm w) = e.symm w := by simpa using congrArg e.symm h
    exact M.partner_ne_self _ this
@[simp] theorem Matching.map_partner (M : Matching q0) (e : q0 ≃ W) (v : q0) :
    (M.map e).partner (e v) = e (M.partner v) := by
  simp only [Matching.map, Equiv.symm_apply_apply]
theorem q56.map {colours : C → Matching q0} {word : q0 → C} {M : Matching q0}
    (h : q56 colours word M) (e : q0 ≃ W) :
    q56 (fun c => (colours c).map e) (word ∘ e.symm) (M.map e) := by
  intro w
  obtain ⟨v, rfl⟩ := e.surjective w
  simpa only [Function.comp_apply, Equiv.symm_apply_apply, Matching.map_partner] using
    And.intro (congrArg e (h v).1) (h v).2
theorem q57.map {colours : C → Matching q0}
    (h : q57 colours) (e : q0 ≃ W) :
    q57 (fun c => (colours c).map e) := by
  obtain ⟨M, word, hreal, v, w, hne⟩ := h
  refine ⟨M.map e, word ∘ e.symm, hreal.map e, e v, e w, ?_⟩
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hne
end Krenn.ThreeMatching
namespace Krenn.ThreeMatching
variable {q0 C : Type*} [Fintype q0]
end Krenn.ThreeMatching
namespace Krenn.ForcedMatchingSum
open MatchingModel ThreeMatching
variable {K : Type*} [CommRing K] [IsDomain K] {N D : ℕ}
end Krenn.ForcedMatchingSum
namespace Krenn
open scoped BigOperators
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
end Krenn
namespace Krenn.SupportMatching
open MatchingModel SiteAlgebra ThreeMatching ForcedMatchingSum
open scoped BigOperators
variable {K q0 : Type*} [CommRing K] [IsDomain K]
variable {N D : ℕ}
end Krenn.SupportMatching
namespace Krenn.PhysicalClosure
open MatchingModel SiteAlgebra RootResponse SupportMatching
variable {K : Type*} [Field K] [CharZero K]
end Krenn.PhysicalClosure
namespace Krenn.WickCovariance
open scoped BigOperators Classical
variable {R E F : Type*} [Field R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
abbrev q58 (m : ℕ) := (_i : Fin m) × Fin 2
def q59 (B : E →ₗ[R] E →ₗ[R] R) :
    MultilinearMap R (fun _ : Fin 2 => E) R where
  toFun v := B (v 0) (v 1)
  map_update_add' v i x y := by
    fin_cases i <;> simp
  map_update_smul' v i c x := by
    fin_cases i <;> simp
@[simp]
theorem q60 (B : E →ₗ[R] E →ₗ[R] R) (v : Fin 2 → E) :
    q59 B v = B (v 0) (v 1) := rfl
def q61 (B : E →ₗ[R] E →ₗ[R] R) (m : ℕ) :
    MultilinearMap R (fun _ : q58 m => E) R :=
  (MultilinearMap.mkPiAlgebra R (Fin m) R).compMultilinearMap fun _ => q59 B
@[simp]
theorem q62 (B : E →ₗ[R] E →ₗ[R] R) (m : ℕ) (v : q58 m → E) :
    q61 B m v = ∏ i : Fin m, B (v ⟨i, 0⟩) (v ⟨i, 1⟩) := rfl
noncomputable def q63 (B : E →ₗ[R] E →ₗ[R] R) (m : ℕ) :
    MultilinearMap R (fun _ : q58 m => E) R :=
  ((2 : R) ^ m * (m.factorial : R))⁻¹ •
    ∑ σ : Equiv.Perm (q58 m), (q61 B m).domDomCongr σ
theorem q64 (B : E →ₗ[R] E →ₗ[R] R) (m : ℕ) (v : q58 m → E) :
    q63 B m v = ((2 : R) ^ m * (m.factorial : R))⁻¹ *
      ∑ σ : Equiv.Perm (q58 m), ∏ i : Fin m,
        B (v (σ ⟨i, 0⟩)) (v (σ ⟨i, 1⟩)) := by
  simp [q63, MultilinearMap.domDomCongr_apply]
@[simp]
theorem q65 (B : E →ₗ[R] E →ₗ[R] R) (v : q58 0 → E) :
    q63 B 0 v = 1 := by
  simp [q64]
theorem q66 (i : q58 1) : i = ⟨0, 0⟩ ∨ i = ⟨0, 1⟩ := by
  rcases i with ⟨i, j⟩
  fin_cases i
  fin_cases j <;> simp
@[simp]
theorem q67 [CharZero R] (B : E →ₗ[R] E →ₗ[R] R)
    (hB : ∀ x y, B x y = B y x) (v : q58 1 → E) :
    q63 B 1 v = B (v ⟨0, 0⟩) (v ⟨0, 1⟩) := by
  have hne : (⟨0, 0⟩ : q58 1) ≠ ⟨0, 1⟩ := by decide
  have hterm (σ : Equiv.Perm (q58 1)) :
      (∏ i : Fin 1, B (v (σ ⟨i, 0⟩)) (v (σ ⟨i, 1⟩))) =
        B (v ⟨0, 0⟩) (v ⟨0, 1⟩) := by
    rw [Fintype.prod_unique]
    change B (v (σ ⟨0, 0⟩)) (v (σ ⟨0, 1⟩)) = _
    rcases q66 (σ ⟨0, 0⟩) with h0 | h0
    · have h1 : σ ⟨0, 1⟩ = ⟨0, 1⟩ := by
        rcases q66 (σ ⟨0, 1⟩) with h1 | h1
        · exact False.elim (hne (σ.injective (h0.trans h1.symm)))
        · exact h1
      rw [h0, h1]
    · have h1 : σ ⟨0, 1⟩ = ⟨0, 0⟩ := by
        rcases q66 (σ ⟨0, 1⟩) with h1 | h1
        · exact h1
        · exact False.elim (hne (σ.injective (h0.trans h1.symm)))
      rw [h0, h1, hB]
  rw [q64]
  simp_rw [hterm]
  norm_num [Fintype.card_perm, q58, nsmul_eq_mul]
  ring
section ArbitrarySlots
variable {ι : Type*} [Fintype ι]
noncomputable def q68 (h : Even (Fintype.card ι)) :
    q58 (Fintype.card ι / 2) ≃ ι :=
  Fintype.equivOfCardEq (by
    simp only [q58, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
    obtain ⟨k, hk⟩ := h
    omega)
noncomputable def q69 (B : E →ₗ[R] E →ₗ[R] R) :
    MultilinearMap R (fun _ : ι => E) R :=
  if h : Even (Fintype.card ι) then
    (q63 B (Fintype.card ι / 2)).domDomCongr (q68 h)
  else 0
@[simp]
theorem q70 (B : E →ₗ[R] E →ₗ[R] R)
    (h : ¬Even (Fintype.card ι)) (v : ι → E) : q69 B v = 0 := by
  simp [q69, h]
def q71 (μ : E →ₗ[R] R) : MultilinearMap R (fun _ : ι => E) R :=
  (MultilinearMap.mkPiAlgebra R ι R).compLinearMap fun _ => μ
@[simp]
theorem q72 (μ : E →ₗ[R] R) (v : ι → E) :
    q71 μ v = ∏ i, μ (v i) := rfl
end ArbitrarySlots
def q73 (B : E →ₗ[R] E →ₗ[R] R) :
    (E × E) →ₗ[R] (E × E) →ₗ[R] R :=
  B.compl₁₂ (LinearMap.fst R E E) (LinearMap.fst R E E) +
    B.compl₁₂ (LinearMap.snd R E E) (LinearMap.snd R E E)
@[simp]
theorem q74 (B : E →ₗ[R] E →ₗ[R] R) (x y : E × E) :
    q73 B x y = B x.1 y.1 + B x.2 y.2 := rfl
def q75 (a b c d : R) : (E × E) →ₗ[R] (E × E) :=
  (a • LinearMap.fst R E E + b • LinearMap.snd R E E).prod
    (c • LinearMap.fst R E E + d • LinearMap.snd R E E)
@[simp]
theorem q76 (a b c d : R) (x : E × E) :
    q75 a b c d x = (a • x.1 + b • x.2, c • x.1 + d • x.2) := rfl
def q77 (a b : R) : (E × E) →ₗ[R] (E × E) :=
  (a • LinearMap.fst R E E + b • LinearMap.snd R E E).prod
    ((-b) • LinearMap.fst R E E + a • LinearMap.snd R E E)
@[simp]
theorem q78 (a b : R) (x : E × E) :
    q77 a b x = (a • x.1 + b • x.2, (-b) • x.1 + a • x.2) := rfl
end Krenn.WickCovariance
namespace Krenn.WickCoefficientBridge
open scoped BigOperators Classical
open WickCovariance
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
noncomputable def q79 (ι : Type*) [Fintype ι] : ι →₀ ℕ :=
  ∑ i, Finsupp.single i 1
@[simp]
theorem q80 (i : ι) : q79 ι i = 1 := by
  simp [q79, Finsupp.single_apply]
@[simp]
theorem q81 : (q79 ι).degree = Fintype.card ι := by
  simp [Finsupp.degree_eq_sum]
section SplitCoefficients
variable {κ : Type*}
variable [Fintype κ] [DecidableEq κ]
@[simp]
theorem q82 :
    Finsupp.sumElim (q79 ι) (q79 κ) = q79 (ι ⊕ κ) := by
  ext i
  cases i <;> simp
end SplitCoefficients
section Relabelling
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
end Relabelling
section Field
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
variable [CharZero K]
end Field
end Krenn.WickCoefficientBridge
namespace Krenn.WickRootBridge
open scoped BigOperators Classical
open WickCovariance WickCoefficientBridge
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
section Field
variable {K : Type*} [Field K] [CharZero K]
end Field
end Krenn.WickRootBridge
namespace Krenn.WickShiftedBridge
open scoped BigOperators Classical
open WickCovariance WickCoefficientBridge WickRootBridge
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
noncomputable def q83 (s : Finset ι) : ι →₀ ℕ :=
  ∑ i ∈ s, Finsupp.single i 1
omit [Fintype ι] in
@[simp]
theorem q84 (s : Finset ι) (i : ι) :
    q83 s i = if i ∈ s then 1 else 0 := by
  simp [q83, Finsupp.single_apply, Finset.sum_ite_eq']
omit [Fintype ι] in
@[simp]
theorem q85 (s : Finset ι) : (q83 s).support = s := by
  ext i
  simp
section Field
variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
end Field
end Krenn.WickShiftedBridge
namespace Krenn.WickReplicaBridge
open scoped BigOperators Classical
open WickCovariance WickCoefficientBridge WickShiftedBridge
variable {K E ι κ : Type*} [Field K] [CharZero K]
  [AddCommGroup E] [Module K E] [Fintype ι] [Fintype κ]
def q86 (μ ν : E →ₗ[K] K) : (E × E) →ₗ[K] K :=
  μ.comp (LinearMap.fst K E E) + ν.comp (LinearMap.snd K E E)
omit [CharZero K] in
@[simp]
theorem q87 (μ ν : E →ₗ[K] K) (x : E × E) :
    q86 μ ν x = μ x.1 + ν x.2 := rfl
end Krenn.WickReplicaBridge
namespace Krenn.ResponseFactor
variable {K σ : Type*} [CommRing K] [IsDomain K]
end Krenn.ResponseFactor
namespace Krenn.FiniteResponseRigidity
variable {K σ : Type*} [CommRing K] [IsDomain K]
noncomputable def q88 (s : K) : MvPolynomial σ K →+* MvPolynomial σ K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.C s * MvPolynomial.X i)
end Krenn.FiniteResponseRigidity
namespace Krenn.OddResponseVanishing
open scoped BigOperators
open MatchingModel SiteAlgebra RootResponse
variable {K : Type*} {N D : ℕ}
section Ring
variable [CommRing K]
noncomputable def q89 : K →+* q24 N D K := q25.comp MvPolynomial.C
@[simp]
theorem q90 (a : K) :
    q89 (N := N) (D := D) a = q25 (MvPolynomial.C a) := rfl
noncomputable def q91 (p : q0 N) (ι : q0 N → Fin D)
    (q : q24 N D K) : K :=
  MvPolynomial.coeff (q17 ι ((q3 N).erase p)) (Quotient.out q)
@[simp]
theorem q92 (p : q0 N) (ι : q0 N → Fin D)
    (P : q9 N D K) :
    q91 p ι (q25 P) =
      MvPolynomial.coeff (q17 ι ((q3 N).erase p)) P := by
  apply q38 ι _ ((q20 N).erase p)
  exact Ideal.Quotient.mk_out (q25 P)
noncomputable def q93 (p : q0 N) (ι : q0 N → Fin D) :
    q24 N D K →+ K where
  toFun := q91 p ι
  map_zero' := by
    rw [← map_zero q25, q92]
    exact MvPolynomial.coeff_zero _
  map_add' := by
    intro q r
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective r
    change q91 p ι (q25 P + q25 Q) =
      q91 p ι (q25 P) + q91 p ι (q25 Q)
    calc
      _ = q91 p ι (q25 (P + Q)) :=
        congrArg (q91 p ι) (map_add q25 P Q).symm
      _ = _ := by rw [q92, MvPolynomial.coeff_add,
        q92, q92]
abbrev q94 (N D : ℕ) (K : Type*) [CommRing K] :=
  MvPolynomial (Fin D) (q24 N D K)
noncomputable def q95 (p : q0 N) (ι : q0 N → Fin D)
    (T : q94 N D K) : MvPolynomial (Fin D) K :=
  AddMonoidAlgebra.map (q93 p ι) T
@[simp]
theorem q96 (p : q0 N) (ι : q0 N → Fin D)
    (T : q94 N D K) (s : Fin D →₀ ℕ) :
    MvPolynomial.coeff s (q95 p ι T) =
      q91 p ι (MvPolynomial.coeff s T) :=
  MvPolynomial.coeff_addMonoidAlgebraMap _ _ _
end Ring
section Field
variable [Field K] [CharZero K]
noncomputable def q97 (W : q1 N D K) (p : q0 N) (a : Fin D → K) :
    q9 N D K := q52 W p (fun i => MvPolynomial.C (a i))
noncomputable def q98 (W : q1 N D K) (p : q0 N)
    (k r : ℕ) (a : Fin D → K) : q24 N D K :=
  if r ≤ k then q25 (MvPolynomial.C (((k - r).factorial : K)⁻¹) *
    q97 W p a ^ (2 * r + 1) * q49 W p ^ (k - r)) else 0
omit [CharZero K] in
@[simp]
theorem q99 (W : q1 N D K) (p : q0 N)
    (k r : ℕ) (hr : k < r) (a : Fin D → K) : q98 W p k r a = 0 := by
  simp [q98, Nat.not_le_of_gt hr]
end Field
end Krenn.OddResponseVanishing
namespace Krenn.ReflectionResponses
open scoped BigOperators Classical
open WickCovariance
variable {R E F U κ : Type*} [Field R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [AddCommGroup U] [Module R U]
def q100 (f : MultilinearMap R (fun _ : Fin 2 => F) U) (x y : F) : U :=
  f.curryLeft x (fun _ => y)
abbrev q101 (n : ℕ) (κ : Type*) : Type _ :=
  match n with
  | 0 => κ
  | n + 1 => Fin 2 ⊕ q101 n κ
instance pairSlotsFintype [Fintype κ] (n : ℕ) : Fintype (q101 n κ) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype κ)
  | succ n ih => exact inferInstanceAs (Fintype (Fin 2 ⊕ q101 n κ))
@[simp]
theorem q102 (f : MultilinearMap R (fun _ : Fin 2 => F) U) (x y : F) :
    q100 f x y = f (fun i => if i = 0 then x else y) := by
  unfold q100
  rw [MultilinearMap.curryLeft_apply]
  congr 1
  funext i
  fin_cases i <;> rfl
def q103 : E →ₗ[R] E × E := (LinearMap.id : E →ₗ[R] E).prod 0
def q104 : E →ₗ[R] E × E := (0 : E →ₗ[R] E).prod LinearMap.id
@[simp] theorem replicaLeft_apply (x : E) : q103 (R := R) x = (x, 0) := rfl
@[simp] theorem replicaRight_apply (x : E) : q104 (R := R) x = (0, x) := rfl
end Krenn.ReflectionResponses
namespace Krenn.BinaryPairing
open scoped BigOperators Classical
variable {ι R : Type*} [Fintype ι] [CommRing R]
def q105 (w : ι → Bool) : ι → Bool := fun i => !(w i)
omit [Fintype ι] in
@[simp] theorem complement_complement (w : ι → Bool) : q105 (q105 w) = w := by
  funext i
  exact Bool.not_not (w i)
def q106 (w : ι → Bool) : R := ∏ i, if w i then (-1 : R) else 1
@[simp] theorem sign_false : q106 (fun _ : ι => false) = (1 : R) := by simp [q106]
@[simp] theorem sign_true : q106 (fun _ : ι => true) = (-1 : R) ^ Fintype.card ι := by
  simp [q106]
end Krenn.BinaryPairing
namespace Krenn.ReflectionTensorBridge
open scoped BigOperators Classical
open ReflectionResponses WickCovariance WickCoefficientBridge
variable {R E F U κ : Type*} [Field R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [AddCommGroup U] [Module R U]
abbrev q107 : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × q107 n
instance wordsFintype (n : ℕ) : Fintype (q107 n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype (Bool × q107 n))
end Krenn.ReflectionTensorBridge
namespace Krenn.WickPairing
open scoped BigOperators Classical
open WickCovariance WickCoefficientBridge WickShiftedBridge WickReplicaBridge
open ReflectionResponses ReflectionTensorBridge
variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
end Krenn.WickPairing
namespace Krenn.WickFinitePairing
open scoped BigOperators Classical
open WickCovariance WickReplicaBridge
variable {ι κ K E : Type*} [Fintype ι] [Fintype κ]
def q108 (e : ι ≃ κ) : (ι → Bool) ≃ (κ → Bool) where
  toFun w := fun j => w (e.symm j)
  invFun w := fun i => w (e i)
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp
@[simp] theorem sign_wordEquiv [CommRing K] (e : ι ≃ κ) (w : ι → Bool) :
    BinaryPairing.q106 (R := K) (q108 e w) = BinaryPairing.q106 w := by
  unfold BinaryPairing.q106
  exact Equiv.prod_comp e.symm (fun i => if w i then (-1 : K) else 1)
omit [Fintype ι] [Fintype κ] in
@[simp] theorem complement_wordEquiv (e : ι ≃ κ) (w : ι → Bool) :
    BinaryPairing.q105 (q108 e w) =
      q108 e (BinaryPairing.q105 w) := rfl
variable [Field K] [CharZero K] [AddCommGroup E] [Module K E]
end Krenn.WickFinitePairing
namespace Krenn.OddRotation
open scoped BigOperators Classical
open MvPolynomial
variable {K σ : Type*} [Field K] [CharZero K]
noncomputable def q109 : MvPolynomial σ K →+* MvPolynomial (σ ⊕ σ) K :=
  (rename (Sum.inl : σ → σ ⊕ σ)).toRingHom
noncomputable def q110 : MvPolynomial σ K →+* MvPolynomial (σ ⊕ σ) K :=
  (rename (Sum.inr : σ → σ ⊕ σ)).toRingHom
noncomputable def q111 (s : K) : MvPolynomial σ K →+* MvPolynomial (σ ⊕ σ) K :=
  eval₂Hom C (fun i => C s * (X (Sum.inl i) - X (Sum.inr i)))
noncomputable def q112 (s : K) : MvPolynomial σ K →+* MvPolynomial (σ ⊕ σ) K :=
  eval₂Hom C (fun i => C s * (X (Sum.inl i) + X (Sum.inr i)))
omit [CharZero K] in
@[simp] theorem eval_leftCopy (a : σ ⊕ σ → K) (g : MvPolynomial σ K) :
    eval a (q109 g) = eval (fun i => a (Sum.inl i)) g :=
  eval_rename _ _ _
omit [CharZero K] in
@[simp] theorem eval_rightCopy (a : σ ⊕ σ → K) (g : MvPolynomial σ K) :
    eval a (q110 g) = eval (fun i => a (Sum.inr i)) g :=
  eval_rename _ _ _
omit [CharZero K] in
@[simp] theorem eval_rotatedLeft (a : σ ⊕ σ → K) (s : K) (g : MvPolynomial σ K) :
    eval a (q111 s g) =
      eval (fun i => s * (a (Sum.inl i) - a (Sum.inr i))) g := by
  have hhom : (eval a).comp (q111 s) =
      eval (fun i => s * (a (Sum.inl i) - a (Sum.inr i))) := by
    ext <;> simp [q111]
  exact RingHom.congr_fun hhom g
omit [CharZero K] in
@[simp] theorem eval_rotatedRight (a : σ ⊕ σ → K) (s : K) (g : MvPolynomial σ K) :
    eval a (q112 s g) =
      eval (fun i => s * (a (Sum.inl i) + a (Sum.inr i))) g := by
  have hhom : (eval a).comp (q112 s) =
      eval (fun i => s * (a (Sum.inl i) + a (Sum.inr i))) := by
    ext <;> simp [q112]
  exact RingHom.congr_fun hhom g
section ActualResponse
variable {ι E : Type*} [Fintype ι] [Nonempty ι] [AddCommGroup E] [Module K E]
end ActualResponse
end Krenn.OddRotation
namespace Krenn.WickPhysicalBridge
open scoped BigOperators Classical
open MatchingModel SiteAlgebra RootResponse OddResponseVanishing
open WickCovariance WickCoefficientBridge WickRootBridge ReflectionTensorBridge
variable {K : Type*} {N D : ℕ} [Field K]
abbrev q113 (N D : ℕ) (K : Type*) := q8 N D → K
noncomputable def q114 (z : q8 N D) : q113 N D K := Pi.single z 1
noncomputable def q115 (W : q1 N D K) :
    q113 N D K →ₗ[K] q113 N D K →ₗ[K] K :=
  Matrix.toBilin' (q29 W)
@[simp]
theorem q116 (W : q1 N D K) (z t : q8 N D) :
    q115 W (q114 z) (q114 t) = q29 W z t :=
  Matrix.toBilin'_single _ _ _
noncomputable def q117 (p : q0 N) (a : Fin D → K) : q113 N D K :=
  ∑ i, a i • q114 (p, i)
section Restriction
variable {σ τ A : Type*} [Fintype σ] [Fintype τ] [AddCommMonoid A]
end Restriction
section PolynomialRestriction
variable {σ τ : Type*} [Fintype σ] [Fintype τ]
end PolynomialRestriction
section SelectedSites
end SelectedSites
section PhysicalRootMoments
variable [CharZero K]
noncomputable def q118 (p : q0 N) : Finset (q0 N) :=
  ((q3 N).erase p).toFinset
end PhysicalRootMoments
end Krenn.WickPhysicalBridge
namespace Krenn.EvenResponse
open MatchingModel SiteAlgebra
open scoped BigOperators
variable {K A σ : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
noncomputable def q119 (P : MvPolynomial σ A) (n : ℕ) : MvPolynomial σ A :=
  MvPolynomial.C (algebraMap K A ((n.factorial : K)⁻¹)) * P ^ n
omit [CharZero K] in
@[simp] theorem dividedPower_zero (P : MvPolynomial σ A) :
    q119 (K := K) P 0 = 1 := by simp [q119]
section Maps
variable {B τ : Type*} [CommRing B] [Algebra K B]
    (f : MvPolynomial σ A →+* MvPolynomial τ B)
    (hf : ∀ a : K, f (MvPolynomial.C (algebraMap K A a)) =
      MvPolynomial.C (algebraMap K B a))
include hf
end Maps
section RootAlgebra
variable {R : Type*} [Field R] {N D : ℕ}
end RootAlgebra
end Krenn.EvenResponse
namespace Krenn.WickEvenResponse
open scoped BigOperators Classical
open WickCovariance WickCoefficientBridge WickRootBridge WickShiftedBridge
variable {K E ι : Type*} [Field K] [CharZero K]
  [AddCommGroup E] [Module K E] [Fintype ι]
end Krenn.WickEvenResponse
namespace Krenn.PhysicalReflection
open scoped BigOperators Classical
open MatchingModel SiteAlgebra RootResponse OddResponseVanishing
open WickCovariance WickCoefficientBridge WickPhysicalBridge ReflectionTensorBridge
section Reindex
variable {K E ι κ : Type*} [Field K] [CharZero K]
  [AddCommGroup E] [Module K E] [Fintype ι] [Fintype κ]
end Reindex
section PhysicalTensors
variable {K : Type*} {N D : ℕ} [Field K] [CharZero K]
end PhysicalTensors
end Krenn.PhysicalReflection
namespace Krenn.WholeBinaryResponse
open scoped BigOperators Classical
open MatchingModel SiteAlgebra RootResponse OddResponseVanishing
open WickCovariance WickCoefficientBridge WickRootBridge WickPhysicalBridge WickShiftedBridge
open MvPolynomial
variable {K : Type*} [Field K] [CharZero K] {N D : ℕ}
noncomputable def q120 (p : q0 N) : (Fin D → K) →ₗ[K] q113 N D K where
  toFun := q117 p
  map_add' a b := by
    simp only [q117, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [q117, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.smul_sum, smul_smul]
noncomputable def q121 (W : q1 N D K) (p : q0 N) :
    (Fin D → K) →ₗ[K] (q113 N D K →ₗ[K] K) :=
  (q115 W).comp (q120 p)
omit [CharZero K] in
@[simp] theorem rootMean_apply (W : q1 N D K) (p : q0 N) (a : Fin D → K) :
    q121 W p a = q115 W (q117 p a) := rfl
noncomputable def q122 (p : q0 N) (i j : Fin D)
    (w : ↥(q118 p) → Bool) : q0 N → Fin D :=
  fun v => if hv : v ∈ q118 p then if w ⟨v, hv⟩ then j else i else i
@[simp] theorem binaryWord_retained (p : q0 N) (i j : Fin D)
    (w : ↥(q118 p) → Bool) (v : ↥(q118 p)) :
    q122 p i j w v = if w v then j else i := by
  simp [q122, v.property]
end Krenn.WholeBinaryResponse
namespace Krenn.ReplicaCovariance
open scoped Matrix
section Domain
variable {R : Type*} [CommRing R] [IsDomain R]
end Domain
section AdaptedFrames
variable {K : Type*} [Field K]
end AdaptedFrames
noncomputable section IndependentParameters
variable {K : Type*} [CommRing K] [IsDomain K]
def q123 : Fin 2 → MvPolynomial (Fin 4) K :=
  ![MvPolynomial.X 0, MvPolynomial.X 1]
def q124 : Fin 2 → MvPolynomial (Fin 4) K :=
  ![MvPolynomial.X 2, MvPolynomial.X 3]
end IndependentParameters
noncomputable section PolynomialCovariance
variable {K : Type*} [Field K]
variable [IsAlgClosed K]
end PolynomialCovariance
end Krenn.ReplicaCovariance
namespace Krenn.GramInvariants
open Krenn.ReplicaCovariance
open scoped Matrix
section MatrixAlgebra
variable {R : Type*} [CommRing R] [IsDomain R]
end MatrixAlgebra
noncomputable section ScalarCovariance
variable {K : Type*} [Field K]
variable [Infinite K]
end ScalarCovariance
noncomputable section GramMaps
variable {K : Type*} [CommRing K]
def q125 : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2,
      MvPolynomial.X 2 ^ 2, MvPolynomial.X 1 * MvPolynomial.X 2]
def q126 : MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 3) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.X 0, MvPolynomial.X 1, 0, MvPolynomial.X 2]
end GramMaps
noncomputable section GramInjectivity
variable {K : Type*} [Field K] [IsAlgClosed K]
end GramInjectivity
section PowerSums
variable {A B : Type*} [CommRing A] [CommRing B]
end PowerSums
noncomputable section LightConeMonomials
variable {K : Type*} [CommRing K]
def q127 : MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 4) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.X 1, MvPolynomial.X 0, MvPolynomial.X 3, MvPolynomial.X 2]
def q128 (r s : K) : MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 4) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.C r * MvPolynomial.X 0, MvPolynomial.C s * MvPolynomial.X 1,
      MvPolynomial.C r * MvPolynomial.X 2, MvPolynomial.C s * MvPolynomial.X 3]
@[simp] theorem lightScaling_C (r s a : K) :
    q128 r s (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [q128]
@[simp] theorem lightScaling_X (r s : K) (i : Fin 4) :
    q128 r s (MvPolynomial.X i) =
      (![MvPolynomial.C r * MvPolynomial.X 0, MvPolynomial.C s * MvPolynomial.X 1,
        MvPolynomial.C r * MvPolynomial.X 2, MvPolynomial.C s * MvPolynomial.X 3] i :
          MvPolynomial (Fin 4) K) := by
  simp [q128]
@[simp] theorem lightReflection_C (a : K) :
    q127 (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [q127]
@[simp] theorem lightReflection_X (i : Fin 4) :
    q127 (MvPolynomial.X i) =
      (![MvPolynomial.X 1, MvPolynomial.X 0, MvPolynomial.X 3, MvPolynomial.X 2] i :
        MvPolynomial (Fin 4) K) := by
  simp [q127]
end LightConeMonomials
noncomputable section LightConeRepresentation
variable {K : Type*} [Field K] [CharZero K]
end LightConeRepresentation
noncomputable section LightConeCoordinates
variable {K : Type*} [Field K] [CharZero K]
variable [Infinite K]
variable [IsAlgClosed K]
end LightConeCoordinates
end Krenn.GramInvariants
namespace Krenn
open Polynomial
section Domain
variable {R : Type*} [CommRing R] [IsDomain R]
end Domain
section Field
variable {K : Type*} [Field K]
end Field
end Krenn
namespace Krenn.EndpointPDE
open MvPolynomial
open Krenn.GramInvariants
noncomputable section ChainRule
variable {K : Type*} [Field K]
@[simp] theorem axisRestriction_C (a : K) :
    q126 (C a) = (C a : MvPolynomial (Fin 3) K) := by
  simp [q126]
@[simp] theorem axisRestriction_X (i : Fin 4) :
    q126 (X i) = (![X 0, X 1, 0, X 2] i : MvPolynomial (Fin 3) K) := by
  simp [q126]
@[simp] theorem axisGramMap_C (a : K) :
    q125 (C a) = (C a : MvPolynomial (Fin 3) K) := by
  simp [q125]
end ChainRule
noncomputable section Univariate
variable {K : Type*} [Field K]
end Univariate
noncomputable section Boundary
variable {K : Type*} [Field K] [IsAlgClosed K]
end Boundary
noncomputable section MatrixEndpoint
open Krenn.ReplicaCovariance
open scoped Matrix
variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
end MatrixEndpoint
end Krenn.EndpointPDE
namespace Krenn.ReplicaKernel
open MvPolynomial
open scoped BigOperators Matrix
open Krenn.ReplicaCovariance
open Krenn.GramInvariants
open Krenn.EndpointPDE
noncomputable section Substitution
variable {K σ τ : Type*} [CommRing K] [Fintype σ]
end Substitution
noncomputable section Construction
variable {K ι : Type*} [Field K] [Fintype ι]
abbrev q129 (K : Type*) [CommRing K] := MvPolynomial (Fin 4) K
abbrev q130 (K : Type*) [CommRing K] := MvPolynomial (Fin 4 × Fin 2) K
abbrev q131 (K : Type*) [CommRing K] := MvPolynomial (Fin 4) K
def q132 : q130 K →+* q131 K :=
  eval₂Hom C (fun ji => (![q123 (K := K) ji.2,
    q124 (K := K) ji.2, 0, 0] : Fin 4 → q131 K) ji.1)
def q133 (i : Fin 2) : q129 K →+* q131 K :=
  eval₂Hom C ![q123 (K := K) i, q124 (K := K) i, 0, 0]
def q134 {σ : Type*} (κ : ι → ι → K)
    (A B : ι → MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ s : ι, ∑ t : ι, C (κ s t) * A s * B t
@[simp] theorem contraction_zero_left {σ : Type*} (κ : ι → ι → K)
    (B : ι → MvPolynomial σ K) : q134 κ (fun _ => 0) B = 0 := by
  simp [q134]
@[simp] theorem contraction_zero_right {σ : Type*} (κ : ι → ι → K)
    (A : ι → MvPolynomial σ K) : q134 κ A (fun _ => 0) = 0 := by
  simp [q134]
@[simp] theorem zeroAuxiliary_C (a : K) :
    q132 (C a) = (C a : q131 K) := by
  simp [q132]
end Construction
noncomputable section Covariance
variable {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι]
end Covariance
noncomputable section SourceBoundaries
variable {K ι : Type*} [Field K] [Fintype ι]
@[simp] theorem binaryMean_C (i : Fin 2) (a : K) :
    q133 i (C a) = (C a : q131 K) := by simp [q133]
@[simp] theorem binaryMean_X (i : Fin 2) (j : Fin 4) :
    q133 i (X j) =
      (![q123 i, q124 i, 0, 0] j : q131 K) := by
  simp [q133]
variable [IsAlgClosed K] [CharZero K]
end SourceBoundaries
end Krenn.ReplicaKernel
namespace Krenn.CofactorDiagonal
open MatchingModel SiteAlgebra
open scoped BigOperators
variable {R q0 C : Type*} [CommRing R] [Fintype q0] [DecidableEq q0]
variable {N D : ℕ}
end Krenn.CofactorDiagonal
namespace Krenn.CofactorResponse
open MatchingModel SiteAlgebra RootResponse
open scoped BigOperators
variable {R : Type*} [Field R] [CharZero R] {N D : ℕ}
end Krenn.CofactorResponse
namespace Krenn.OmittedResponse
open scoped BigOperators
open MatchingModel SiteAlgebra RootResponse CofactorResponse
variable {K : Type*} [Field K] [CharZero K] {N D : ℕ}
end Krenn.OmittedResponse
namespace Krenn.PhysicalEndpoint
open scoped BigOperators
open MatchingModel SiteAlgebra RootResponse
open MvPolynomial
variable {K : Type*} [Field K] {N D : ℕ}
abbrev q135 (N D : ℕ) (K : Type*) [CommRing K] :=
  q9 N D K
abbrev q136 (N D : ℕ) (K : Type*) [CommRing K] :=
  MvPolynomial (Fin 4) (q135 N D K)
noncomputable def q137 (n : q8 N D →₀ ℕ)
    (P : q136 N D K) : ReplicaKernel.q129 K :=
  AddMonoidAlgebra.map (MvPolynomial.lcoeff K n).toAddMonoidHom P
@[simp] theorem coeff_receivingPolynomial (n : q8 N D →₀ ℕ)
    (P : q136 N D K) (a : Fin 4 →₀ ℕ) :
    coeff a (q137 n P) = coeff n (coeff a P) :=
  coeff_addMonoidAlgebraMap _ _ _
@[simp] theorem receivingPolynomial_add (n : q8 N D →₀ ℕ)
    (P Q : q136 N D K) :
    q137 n (P + Q) = q137 n P + q137 n Q :=
  AddMonoidAlgebra.map_add _ _ _
@[simp] theorem receivingPolynomial_zero (n : q8 N D →₀ ℕ) :
    q137 (K := K) n (0 : q136 N D K) = 0 :=
  AddMonoidAlgebra.map_zero _
@[simp] theorem receivingPolynomial_C (n : q8 N D →₀ ℕ)
    (P : q135 N D K) :
    q137 n (C P) = C (coeff n P) := by
  unfold q137
  exact AddMonoidAlgebra.map_single _ _ _
noncomputable def q138 (W : q1 N D K) (p q : q0 N) (i : Fin D) :
    q135 N D K := q42 q (q32 (q29 W) (p, i))
noncomputable def q139 (rows : Fin 4 → q135 N D K) :
    q136 N D K := ∑ j : Fin 4, X j * C (rows j)
@[simp] theorem pderiv_meanRow (rows : Fin 4 → q135 N D K) (j : Fin 4) :
    pderiv j (q139 rows) = C (rows j) := by
  classical
  simp [q139, pderiv_X, Pi.single_apply]
@[simp] theorem eval_meanRow (rows : Fin 4 → q135 N D K)
    (a : Fin 4 → K) :
    eval (fun j => C (a j)) (q139 rows) = ∑ j : Fin 4, C (a j) * rows j := by
  simp [q139]
variable [CharZero K]
omit [CharZero K] in
theorem q140 (p q : q0 N) (P : q135 N D K) :
    q42 p (q42 q P) = q42 q (q42 p P) := by
  have h : (q42 (R := K) (D := D) p).comp (q42 q) =
      (q42 q).comp (q42 p) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro z
      simp only [RingHom.comp_apply, q44]
      split_ifs <;> simp_all only [map_zero, q44, ite_true, ite_false]
  exact RingHom.congr_fun h P
end Krenn.PhysicalEndpoint
namespace Krenn.RetainedBinary
open scoped BigOperators
open MvPolynomial MatchingModel SiteAlgebra RootResponse CofactorResponse PhysicalEndpoint
variable {K : Type*} [Field K] [CharZero K] {N D : ℕ}
abbrev q141 (p q : q0 N) := {v : q0 N // v ≠ p ∧ v ≠ q}
noncomputable def q142 (p q : q0 N) (b h : Fin D)
    (w : q141 p q → Bool) : q0 N → Fin D :=
  fun v => if hv : v ≠ p ∧ v ≠ q then if w ⟨v, hv⟩ then h else b else h
omit [CharZero K] in
@[simp] theorem receivingWord_at_q (p q : q0 N) (b h : Fin D)
    (w : q141 p q → Bool) : q142 p q b h w q = h := by
  simp [q142]
@[simp] theorem receivingWord_at_retained (p q : q0 N) (b h : Fin D)
    (w : q141 p q → Bool) (v : q141 p q) :
    q142 p q b h w v = if w v then h else b := by
  simp only [q142, dif_pos v.property]
@[simp] theorem receivingWord_true (p q : q0 N) (b h : Fin D) :
    q142 p q b h (fun _ => true) = fun _ => h := by
  funext v
  simp [q142]
end Krenn.RetainedBinary
namespace Krenn.EndpointSource
open scoped BigOperators
open MatchingModel SiteAlgebra RootResponse PhysicalEndpoint
open MvPolynomial
variable {K : Type*} [Field K] [CharZero K] {N D : ℕ}
open RetainedBinary
variable [IsAlgClosed K]
end Krenn.EndpointSource
namespace Krenn.PhysicalMeanWick
open scoped BigOperators
open MvPolynomial MatchingModel SiteAlgebra RootResponse
open WickCovariance WickPhysicalBridge WickRootBridge
variable {K τ : Type*} [Field K] [CharZero K] [Fintype τ] {N D : ℕ}
end Krenn.PhysicalMeanWick
namespace Krenn.RetainedMeanWick
open scoped BigOperators
open MvPolynomial MatchingModel SiteAlgebra RootResponse CofactorResponse
open PhysicalEndpoint RetainedBinary WickCovariance WickPhysicalBridge PhysicalMeanWick
variable {K τ : Type*} [Field K] [CharZero K] [Fintype τ] {N D : ℕ}
noncomputable def q143 (W : q1 N D K) (p q : q0 N) (z : q8 N D) :
    q135 N D K := q42 q (q42 p (q32 (q29 W) z))
omit [CharZero K] in
@[simp] theorem coreRow_left (W : q1 N D K) (p q : q0 N) (i : Fin D) :
    q143 W p q (p, i) = q138 W p q i := by
  rw [q143, q48]
  rfl
omit [CharZero K] in
@[simp] theorem coreRow_right (W : q1 N D K) (p q : q0 N) (i : Fin D) :
    q143 W p q (q, i) = q138 W q p i := by
  rw [q143, q140, q48]
  rfl
end Krenn.RetainedMeanWick
namespace Krenn.WickFiniteOrthogonal
open scoped Classical
open WickFinitePairing
variable {K E ι : Type*} [Field K] [CharZero K]
  [AddCommGroup E] [Module K E] [Fintype ι]
end Krenn.WickFiniteOrthogonal
namespace Krenn.EndpointCovariance
open scoped BigOperators Matrix
open MvPolynomial MatchingModel SiteAlgebra RootResponse CofactorResponse PhysicalEndpoint
open EndpointSource RetainedBinary WickCovariance WickPhysicalBridge PhysicalMeanWick
variable {K : Type*} [Field K] [CharZero K] {N D : ℕ}
variable [IsAlgClosed K]
end Krenn.EndpointCovariance
namespace Krenn.BinarySourceInterface
open MatchingModel SiteAlgebra RootResponse RetainedBinary
end Krenn.BinarySourceInterface
namespace Krenn.PairingDerivative
open scoped BigOperators
open BinaryPairing
variable {ι R S σ : Type*} [Fintype ι] [CommRing R] [CommRing S]
end Krenn.PairingDerivative
namespace Krenn.OmissionCancellation
variable {R M : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
end Krenn.OmissionCancellation
namespace Krenn.OmissionDegree
open scoped BigOperators
open MatchingModel SiteAlgebra EvenResponse
variable {K : Type*} [Field K] [CharZero K]
noncomputable def q144 {N D : ℕ} (W : q1 N D K)
    (p q : q0 N) : (Fin D → K) →ₗ[K] q9 N D K where
  toFun a := RootResponse.q42 q (OddResponseVanishing.q97 W p a)
  map_add' := by
    intro a b
    simp [OddResponseVanishing.q97, RootResponse.q52,
      add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro t a
    simp [OddResponseVanishing.q97, RootResponse.q52,
      MvPolynomial.smul_eq_C_mul, mul_assoc, Finset.mul_sum]
omit [CharZero K] in
@[simp]
theorem q145 {N D : ℕ} (W : q1 N D K)
    (p q : q0 N) (i : Fin D) :
    q144 W p q (Pi.single i 1) =
      RootResponse.q42 q (q32 (q29 W) (p, i)) := by
  classical
  simp [q144, OddResponseVanishing.q97, RootResponse.q52,
    Pi.single_apply]
end Krenn.OmissionDegree
namespace Krenn.OmissionTensor
open scoped BigOperators
open MvPolynomial MatchingModel SiteAlgebra RootResponse CofactorResponse PhysicalEndpoint RetainedBinary
variable {K : Type*} [Field K] [CharZero K] {N : ℕ}
noncomputable def q146 : ReplicaKernel.q129 K →+*
    ReplicaKernel.q129 K := eval₂Hom C (fun j => if j = 3 then 0 else X j)
omit [CharZero K] in
@[simp] theorem directionZero_C (a : K) : q146 (C a) = C a := by
  simp [q146]
omit [CharZero K] in
@[simp] theorem directionZero_X (j : Fin 4) :
    q146 (X j : ReplicaKernel.q129 K) = if j = 3 then 0 else X j := by
  simp [q146]
end Krenn.OmissionTensor
namespace Krenn.OmissionRotation
open scoped BigOperators
open MvPolynomial MatchingModel SiteAlgebra RootResponse CofactorResponse
open PhysicalEndpoint RetainedBinary WickCovariance WickPhysicalBridge PhysicalMeanWick
open RetainedMeanWick OmissionTensor BinaryPairing FiniteResponseRigidity
variable {K : Type*} [Field K] [CharZero K] {N D : ℕ}
end Krenn.OmissionRotation
namespace Krenn.OmissionConstancy
open scoped BigOperators
open MvPolynomial MatchingModel SiteAlgebra RootResponse CofactorResponse
open PhysicalEndpoint RetainedBinary OmissionTensor OmissionRotation
open BinaryPairing FiniteResponseRigidity
variable {K : Type*} [Field K] [CharZero K]
omit [CharZero K] in
@[simp] theorem scaleVariables_X {σ : Type*} (s : K) (i : σ) :
    q88 s (X i : MvPolynomial σ K) = C s * X i := by
  simp [q88]
omit [CharZero K] in
@[simp] theorem scaleVariables_C {σ : Type*} (s a : K) :
    q88 s (C a : MvPolynomial σ K) = C a := by
  simp [q88]
end Krenn.OmissionConstancy
namespace Krenn.DiagonalSource
open MatchingModel SiteAlgebra
end Krenn.DiagonalSource
namespace Krenn.KrennConjecture
open MatchingModel SiteAlgebra RootResponse
end Krenn.KrennConjecture

namespace OMA.Mo341983
open Krenn.MatchingModel
/-- Involution on `Fin 2` without fixed points. -/
def q147 (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0
lemma q148 (b : Fin 2) : q147 b ≠ b := by fin_cases b <;> decide
lemma q149 (b₀ b : Fin 2) : b = b₀ ∨ b = q147 b₀ := by
  fin_cases b₀ <;> fin_cases b <;> decide
lemma q150 {m : ℕ} {i j₀ : Fin (m + 1)} (h : i ≠ j₀) :
    ∃ j : Fin m, j₀.succAbove j = i := by
  by_cases hlt : i.val < j₀.val
  · refine ⟨⟨i.val, by omega⟩, ?_⟩
    rw [Fin.succAbove_of_castSucc_lt]
    · exact Fin.ext rfl
    · exact hlt
  · have hgt : j₀.val < i.val := by omega
    refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
    rw [Fin.succAbove_of_le_castSucc]
    · exact Fin.ext (by dsimp; omega)
    · exact Nat.le_sub_one_of_lt hgt
noncomputable def q151 {m : ℕ} (j₀ : Fin (m + 1)) (b₀ : Fin 2) :
    Bool ⊕ (Fin m × Fin 2) ≃ Fin (m + 1) × Fin 2 where
  toFun
    | Sum.inl false => (j₀, b₀)
    | Sum.inl true => (j₀, q147 b₀)
    | Sum.inr (j, b) => (j₀.succAbove j, b)
  invFun p :=
    if h : p.1 = j₀ then
      if p.2 = b₀ then Sum.inl false else Sum.inl true
    else
      Sum.inr ((q150 h).choose, p.2)
  left_inv x := by
    rcases x with (b | ⟨j, b⟩)
    · cases b
      · simp
      · simp [q148 b₀]
    · have hne : j₀.succAbove j ≠ j₀ := Fin.succAbove_ne j₀ j
      simp only [hne, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, and_true]
      exact Fin.succAbove_right_injective (q150 hne).choose_spec
  right_inv p := by
    rcases p with ⟨i, b⟩
    by_cases h : i = j₀
    · subst h
      by_cases hb : b = b₀
      · subst hb; simp
      · have hbf : b = q147 b₀ := (q149 b₀ b).resolve_left hb
        subst hbf; simp [q148 b₀]
    · simp only [h, ↓reduceDIte]
      exact Prod.ext (q150 h).choose_spec rfl
lemma q152 {α : Type*} [DecidableEq α] {vs : List α} (hvs : vs.Nodup)
    {u y : α} (hy : y ∈ vs.erase u) : y ≠ u := by
  intro h
  subst h
  exact (List.Nodup.mem_erase_iff hvs).mp hy |>.1 rfl
def q153 {α : Type*} [DecidableEq α] (v : α) (vs : List α)
    (hv : v ∉ vs) (hvs : vs.Nodup) (u : {x // x ∈ vs}) :
    Bool ⊕ {x // x ∈ vs.erase u.1} ≃ {x // x ∈ v :: vs} where
  toFun
    | Sum.inl false => ⟨v, List.mem_cons_self⟩
    | Sum.inl true => ⟨u.1, List.mem_cons_of_mem v u.2⟩
    | Sum.inr y => ⟨y.1, List.mem_cons_of_mem v (List.mem_of_mem_erase y.2)⟩
  invFun x :=
    if hx : x.1 = v then Sum.inl false
    else if hxu : x.1 = u.1 then Sum.inl true
    else Sum.inr ⟨x.1, (List.mem_erase_of_ne hxu).mpr ((List.mem_cons.mp x.2).resolve_left hx)⟩
  left_inv x := by
    rcases x with (b | ⟨y, hy⟩)
    · cases b
      · simp
      · have huv : u.1 ≠ v := fun h => hv (h ▸ u.2)
        simp [huv]
    · have hyv : y ≠ v := fun h => hv (h ▸ List.mem_of_mem_erase hy)
      have hyu : y ≠ u.1 := q152 hvs hy
      simp [hyv, hyu]
  right_inv x := by
    rcases x with ⟨x, hx⟩
    by_cases hxv : x = v
    · subst hxv; simp
    · by_cases hxu : x = u.1
      · subst hxu; simp [hxv]
      · simp [hxv, hxu]
def q154 {A B C : Type*} (e : A ⊕ B ≃ A ⊕ C)
    (hA : ∀ a, e (Sum.inl a) = Sum.inl a) (b : B) : C :=
  match h : e (Sum.inr b) with
  | Sum.inr c => c
  | Sum.inl a => False.elim (by have := e.injective (h.trans (hA a).symm); cases this)
def q155 {A B C : Type*} (e : A ⊕ B ≃ A ⊕ C)
    (hA : ∀ a, e (Sum.inl a) = Sum.inl a) (c : C) : B :=
  match h : e.symm (Sum.inr c) with
  | Sum.inr b => b
  | Sum.inl a => False.elim (by
      have h1 : Sum.inr c = Sum.inl a := by
        calc Sum.inr c = e (e.symm (Sum.inr c)) := (e.apply_symm_apply _).symm
          _ = e (Sum.inl a) := by rw [h]
          _ = Sum.inl a := hA a
      cases h1)
lemma q156 {A B C : Type*} (e : A ⊕ B ≃ A ⊕ C)
    (hA : ∀ a, e (Sum.inl a) = Sum.inl a) (b : B) :
    Sum.inr (q154 e hA b) = e (Sum.inr b) := by
  unfold q154
  split
  · rename_i c hc; exact hc.symm
  · rename_i a ha; exfalso; have := e.injective (ha.trans (hA a).symm); cases this
lemma q157 {A B C : Type*} (e : A ⊕ B ≃ A ⊕ C)
    (hA : ∀ a, e (Sum.inl a) = Sum.inl a) (c : C) :
    Sum.inr (q155 e hA c) = e.symm (Sum.inr c) := by
  unfold q155
  split
  · rename_i b hb; exact hb.symm
  · rename_i a ha; exfalso
    have h1 : Sum.inr c = Sum.inl a := by
      calc Sum.inr c = e (e.symm (Sum.inr c)) := (e.apply_symm_apply _).symm
        _ = e (Sum.inl a) := by rw [ha]
        _ = Sum.inl a := hA a
    cases h1
def q158 {A B C : Type*} (e : A ⊕ B ≃ A ⊕ C)
    (hA : ∀ a, e (Sum.inl a) = Sum.inl a) : B ≃ C where
  toFun := q154 e hA
  invFun := q155 e hA
  left_inv b := Sum.inr_injective (by
    rw [q157, q156, e.symm_apply_apply])
  right_inv c := Sum.inr_injective (by
    rw [q156, q157, e.apply_symm_apply])
lemma q159 {A B C : Type*} (e : A ⊕ B ≃ A ⊕ C)
    (hA : ∀ a, e (Sum.inl a) = Sum.inl a) (b : B) :
    Sum.inr (q158 e hA b) = e (Sum.inr b) :=
  q156 e hA b
noncomputable def q160 {α : Type*} {m : ℕ} (v : α) (vs : List α)
    (σ : (Fin (m + 1) × Fin 2) ≃ {x // x ∈ v :: vs}) : {x // x ∈ vs} :=
  let _j₀ := (σ.symm ⟨v, List.mem_cons_self⟩).1
  let _b₀ := (σ.symm ⟨v, List.mem_cons_self⟩).2
  have huv : (σ (_j₀, q147 _b₀)).1 ≠ v := by
    intro h
    have hvσ : σ (_j₀, _b₀) = ⟨v, List.mem_cons_self⟩ := σ.apply_symm_apply _
    have h1 : σ (_j₀, q147 _b₀) = σ (_j₀, _b₀) := Subtype.ext (h.trans (congrArg Subtype.val hvσ).symm)
    exact q148 _b₀ (congrArg Prod.snd (σ.injective h1))
  ⟨(σ (_j₀, q147 _b₀)).1, (List.mem_cons.mp (σ (_j₀, q147 _b₀)).2).resolve_left huv⟩
lemma q161 {α : Type*} [DecidableEq α] {m : ℕ} (v : α) (vs : List α)
    (hv : v ∉ vs) (hvs : vs.Nodup)
    (σ : (Fin (m + 1) × Fin 2) ≃ {x // x ∈ v :: vs}) (a : Bool) :
    ((q151 (σ.symm ⟨v, List.mem_cons_self⟩).1 (σ.symm ⟨v, List.mem_cons_self⟩).2).trans
      (σ.trans (q153 v vs hv hvs (q160 v vs σ)).symm)) (Sum.inl a) = Sum.inl a := by
  cases a
  · change (q153 v vs hv hvs (q160 v vs σ)).symm (σ (σ.symm ⟨v, List.mem_cons_self⟩)) = Sum.inl false
    rw [σ.apply_symm_apply, Equiv.symm_apply_eq]; rfl
  · change (q153 v vs hv hvs (q160 v vs σ)).symm
      (σ ((σ.symm ⟨v, List.mem_cons_self⟩).1, q147 (σ.symm ⟨v, List.mem_cons_self⟩).2)) = Sum.inl true
    rw [Equiv.symm_apply_eq]; exact Subtype.ext rfl
noncomputable def q162 {α : Type*} [DecidableEq α] {m : ℕ}
    (v : α) (vs : List α) (hv : v ∉ vs) (hvs : vs.Nodup) :
    ((Fin (m + 1) × Fin 2) ≃ {x // x ∈ v :: vs}) ≃
      Fin (m + 1) × Fin 2 × (u : {x // x ∈ vs}) ×
        ((Fin m × Fin 2) ≃ {x // x ∈ vs.erase u.1}) where
  toFun σ :=
    ⟨(σ.symm ⟨v, List.mem_cons_self⟩).1, (σ.symm ⟨v, List.mem_cons_self⟩).2, q160 v vs σ,
      q158 _ (q161 v vs hv hvs σ)⟩
  invFun d :=
    let ⟨j₀, b₀, u, τ⟩ := d
    (q151 j₀ b₀).symm.trans ((Equiv.sumCongr (Equiv.refl Bool) τ).trans (q153 v vs hv hvs u))
  left_inv σ := by
    ext ⟨i, b⟩
    dsimp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply]
    set j₀ := (σ.symm ⟨v, List.mem_cons_self⟩).1
    set b₀ := (σ.symm ⟨v, List.mem_cons_self⟩).2
    have hvσ : σ (j₀, b₀) = ⟨v, List.mem_cons_self⟩ := σ.apply_symm_apply _
    by_cases h : i = j₀
    · rw [h]
      by_cases hb : b = b₀
      · rw [hb]
        have hsp : (q151 j₀ b₀).symm (j₀, b₀) = Sum.inl false := by
          rw [Equiv.symm_apply_eq]; rfl
        rw [hsp]
        exact (congrArg Subtype.val hvσ).symm
      · have hbf : b = q147 b₀ := (q149 b₀ b).resolve_left hb
        rw [hbf]
        have hsp : (q151 j₀ b₀).symm (j₀, q147 b₀) = Sum.inl true := by
          rw [Equiv.symm_apply_eq]; rfl
        rw [hsp]
        rfl
    · obtain ⟨j, hj⟩ := q150 h
      rw [← hj]
      have hsp : (q151 j₀ b₀).symm (j₀.succAbove j, b) = Sum.inr (j, b) := by
        rw [Equiv.symm_apply_eq]; rfl
      rw [hsp]
      have hsr := q159 _ (q161 v vs hv hvs σ) (j, b)
      have h1 := congrArg (q153 v vs hv hvs (q160 v vs σ)) hsr
      dsimp only [Equiv.trans_apply] at h1
      rw [(q153 v vs hv hvs (q160 v vs σ)).apply_symm_apply] at h1
      have h2 : (q151 (σ.symm ⟨v, List.mem_cons_self⟩).1
          (σ.symm ⟨v, List.mem_cons_self⟩).2) (Sum.inr (j, b)) =
          (j₀.succAbove j, b) := rfl
      rw [h2] at h1
      change ((q153 v vs hv hvs (q160 v vs σ))
        (Sum.inr (q158 _ (q161 v vs hv hvs σ) (j, b)))).1 = (σ (j₀.succAbove j, b)).1
      exact congrArg Subtype.val h1
  right_inv d := by
    rcases d with ⟨j₀, b₀, u, τ⟩
    set σ := (q151 j₀ b₀).symm.trans
      ((Equiv.sumCongr (Equiv.refl Bool) τ).trans (q153 v vs hv hvs u))
    have hσ0 : σ (j₀, b₀) = ⟨v, List.mem_cons_self⟩ := by
      change (q153 v vs hv hvs u) ((Equiv.sumCongr (Equiv.refl Bool) τ) ((q151 j₀ b₀).symm (j₀, b₀))) = _
      have hsp : (q151 j₀ b₀).symm (j₀, b₀) = Sum.inl false := by rw [Equiv.symm_apply_eq]; rfl
      rw [hsp]; rfl
    have hsymm : σ.symm ⟨v, List.mem_cons_self⟩ = (j₀, b₀) := by
      rw [Equiv.symm_apply_eq, hσ0]
    have hσ1 : σ (j₀, q147 b₀) = ⟨u.1, List.mem_cons_of_mem v u.2⟩ := by
      change (q153 v vs hv hvs u) ((Equiv.sumCongr (Equiv.refl Bool) τ) ((q151 j₀ b₀).symm (j₀, q147 b₀))) = _
      have hsp : (q151 j₀ b₀).symm (j₀, q147 b₀) = Sum.inl true := by rw [Equiv.symm_apply_eq]; rfl
      rw [hsp]; rfl
    have hdu : q160 v vs σ = u := by
      apply Subtype.ext
      change (σ ((σ.symm ⟨v, List.mem_cons_self⟩).1, q147 (σ.symm ⟨v, List.mem_cons_self⟩).2)).1 = u.1
      rw [hsymm]
      exact congrArg Subtype.val hσ1
    have hsigma : ∀ {a₁ a₂ : Fin (m + 1)} {b₁ b₂ : Fin 2} {c₁ c₂ : {x // x ∈ vs}}
        {d₁ : (Fin m × Fin 2) ≃ {x // x ∈ vs.erase c₁.1}}
        {d₂ : (Fin m × Fin 2) ≃ {x // x ∈ vs.erase c₂.1}},
        a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → (∀ p, (d₁ p).1 = (d₂ p).1) →
        (⟨a₁, b₁, c₁, d₁⟩ : Fin (m + 1) × Fin 2 × (u : {x // x ∈ vs}) ×
          ((Fin m × Fin 2) ≃ {x // x ∈ vs.erase u.1})) = ⟨a₂, b₂, c₂, d₂⟩ := by
      rintro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ rfl rfl rfl h
      congr 1; congr 1; congr 1
      ext p; exact h p
    apply hsigma (congrArg Prod.fst hsymm) (congrArg Prod.snd hsymm) hdu
    intro p
    change (q158 ((q151 (σ.symm ⟨v, List.mem_cons_self⟩).1
      (σ.symm ⟨v, List.mem_cons_self⟩).2).trans
      (σ.trans (q153 v vs hv hvs (q160 v vs σ)).symm))
      (q161 v vs hv hvs σ) p).1 = (τ p).1
    have hsr := q159 _ (q161 v vs hv hvs σ) p
    have h1 := congrArg (q153 v vs hv hvs (q160 v vs σ)) hsr
    dsimp only [Equiv.trans_apply] at h1
    rw [(q153 v vs hv hvs (q160 v vs σ)).apply_symm_apply] at h1
    have h2 : (q153 v vs hv hvs (q160 v vs σ)
        (Sum.inr (q158 _ (q161 v vs hv hvs σ) p))).1 =
        (q158 _ (q161 v vs hv hvs σ) p).1 := rfl
    rw [← h2, h1]
    have h3 : (q151 (σ.symm ⟨v, List.mem_cons_self⟩).1
        (σ.symm ⟨v, List.mem_cons_self⟩).2) (Sum.inr p) =
        (j₀.succAbove p.1, p.2) := by
      rw [hsymm]; rfl
    rw [h3]
    change (σ (j₀.succAbove p.1, p.2)).1 = (τ p).1
    have hsp : (q151 j₀ b₀).symm (j₀.succAbove p.1, p.2) = Sum.inr p := by
      rw [Equiv.symm_apply_eq]; rfl
    change ((q153 v vs hv hvs u) ((Equiv.sumCongr (Equiv.refl Bool) τ)
      ((q151 j₀ b₀).symm (j₀.succAbove p.1, p.2)))).1 = (τ p).1
    rw [hsp]; rfl
/-- Pure list-based perfect-matching sum for a symmetric pairing weight `f`. -/
def q163 {α : Type*} [DecidableEq α] (f : α → α → ℂ) : ℕ → List α → ℂ
  | 0, _ => 1
  | 1, _ => 0
  | _ + 2, [] => 1
  | _ + 2, [_] => 0
  | n + 2, v :: vs => (vs.map fun u => f v u * q163 f n (vs.erase u)).sum
lemma q164 {α : Type*} [DecidableEq α]
    (L : List α) (hL : L.Nodup) (g : α → ℂ) :
    ∑ u : {x // x ∈ L}, g u.1 = (L.map g).sum := by
  let e : {x // x ∈ L} ≃ {x // x ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm)
  rw [Fintype.sum_equiv e (fun u => g u.1) (fun u => g u.1) (fun _ => rfl)]
  rw [Finset.sum_coe_sort L.toFinset g]
  exact List.sum_toFinset g hL
lemma q165 {α : Type*} [DecidableEq α] (f : α → α → ℂ)
    (hf : ∀ a b, f b a = f a b) :
    ∀ (m : ℕ) (L : List α), L.Nodup → L.length = m * 2 →
      (∑ σ : (Fin m × Fin 2) ≃ {x // x ∈ L},
          ∏ j : Fin m, f (σ (j, 0)).1 (σ (j, 1)).1) =
        ((2 ^ m * m.factorial : ℕ) : ℂ) * q163 f (m * 2) L
  | 0, L, _, hlen => by
    have hL : L = [] := List.eq_nil_of_length_eq_zero hlen
    subst hL
    have : IsEmpty {x // x ∈ ([] : List α)} := ⟨fun x => by simpa using x.2⟩
    have : Unique ((Fin 0 × Fin 2) ≃ {x // x ∈ ([] : List α)}) :=
      ⟨⟨Equiv.equivOfIsEmpty _ _⟩, fun e => by ext ⟨j, _⟩; exact j.elim0⟩
    simp [q163]
  | m + 1, L, hnd, hlen => by
    cases L with
    | nil => simp at hlen
    | cons v vs =>
      cases vs with
      | nil => simp at hlen; omega
      | cons w ws =>
        set vs' := w :: ws
        have hv : v ∉ vs' := (List.nodup_cons.mp hnd).1
        have hvs : vs'.Nodup := (List.nodup_cons.mp hnd).2
        have hvs_len : vs'.length = m * 2 + 1 := by
          simp only [List.length_cons] at hlen; omega
        rw [Fintype.sum_equiv (q162 v vs' hv hvs) _
          (fun d => f v d.2.2.1.1 * ∏ j : Fin m, f (d.2.2.2 (j, 0)).1 (d.2.2.2 (j, 1)).1)]
        · simp only [Fintype.sum_prod_type, Fintype.sum_sigma]
          have hinner : ∀ u : {x // x ∈ vs'},
              (∑ τ : (Fin m × Fin 2) ≃ {x // x ∈ vs'.erase u.1},
                f v u.1 * ∏ j : Fin m, f (τ (j, 0)).1 (τ (j, 1)).1) =
              ((2 ^ m * m.factorial : ℕ) : ℂ) * (f v u.1 * q163 f (m * 2) (vs'.erase u.1)) := by
            intro u
            rw [← Finset.mul_sum]
            have hnd' : (vs'.erase u.1).Nodup := hvs.erase u.1
            have hlen' : (vs'.erase u.1).length = m * 2 := by
              rw [List.length_erase_of_mem u.2]; omega
            rw [q165 f hf m (vs'.erase u.1) hnd' hlen']
            ring
          simp_rw [hinner]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum, q164 vs' hvs
            (fun u => f v u * q163 f (m * 2) (vs'.erase u))]
          change ((m + 1 : ℕ) : ℂ) * (((2 : ℕ) : ℂ) * (((2 ^ m * m.factorial : ℕ) : ℂ) *
            (vs'.map fun u => f v u * q163 f (m * 2) (vs'.erase u)).sum)) =
            ((2 ^ (m + 1) * (m + 1).factorial : ℕ) : ℂ) * q163 f ((m + 1) * 2) (v :: w :: ws)
          rw [show (m + 1) * 2 = m * 2 + 2 by ring]
          have hps : q163 f (m * 2 + 2) (v :: w :: ws) =
              (vs'.map fun u => f v u * q163 f (m * 2) (vs'.erase u)).sum := rfl
          rw [hps]
          push_cast [pow_succ, Nat.factorial_succ]
          ring
        · intro σ
          set j₀ := (σ.symm ⟨v, List.mem_cons_self⟩).1
          set b₀ := (σ.symm ⟨v, List.mem_cons_self⟩).2
          have hvσ : σ (j₀, b₀) = ⟨v, List.mem_cons_self⟩ := σ.apply_symm_apply _
          rw [Fin.prod_univ_succAbove _ j₀]
          congr 1
          · have hdu : ((q162 v vs' hv hvs σ).2.2.1).1 = (σ (j₀, q147 b₀)).1 := rfl
            rw [hdu]
            by_cases hb : b₀ = 0
            · have h0 : (σ (j₀, 0)).1 = v := by rw [← hb]; exact congrArg Subtype.val hvσ
              rw [h0, hb]; rfl
            · have hb1 : b₀ = 1 := by omega
              have h1 : (σ (j₀, 1)).1 = v := by rw [← hb1]; exact congrArg Subtype.val hvσ
              rw [h1, hb1, hf]; rfl
          · refine Finset.prod_congr rfl fun j _ => ?_
            have hval : ∀ b : Fin 2, ((q162 v vs' hv hvs σ).2.2.2 (j, b)).1 = (σ (j₀.succAbove j, b)).1 := by
              intro b
              change (q158 ((q151 (σ.symm ⟨v, List.mem_cons_self⟩).1
                (σ.symm ⟨v, List.mem_cons_self⟩).2).trans
                (σ.trans (q153 v vs' hv hvs (q160 v vs' σ)).symm))
                (q161 v vs' hv hvs σ) (j, b)).1 = (σ (j₀.succAbove j, b)).1
              have hsr := q159 _ (q161 v vs' hv hvs σ) (j, b)
              have h1 := congrArg (q153 v vs' hv hvs (q160 v vs' σ)) hsr
              dsimp only [Equiv.trans_apply] at h1
              rw [(q153 v vs' hv hvs (q160 v vs' σ)).apply_symm_apply] at h1
              have h2 : (q153 v vs' hv hvs (q160 v vs' σ)
                  (Sum.inr (q158 _ (q161 v vs' hv hvs σ) (j, b)))).1 =
                  (q158 _ (q161 v vs' hv hvs σ) (j, b)).1 := rfl
              have h3 : (q151 (σ.symm ⟨v, List.mem_cons_self⟩).1
                  (σ.symm ⟨v, List.mem_cons_self⟩).2) (Sum.inr (j, b)) =
                  (j₀.succAbove j, b) := rfl
              rw [← h2, h1, h3]
            rw [hval 0, hval 1]
lemma q166 (m : ℕ) (f : Fin (m * 2) → Fin (m * 2) → ℂ)
    (hf : ∀ a b, f b a = f a b) :
    (∑ σ : Equiv.Perm (Fin (m * 2)),
        ∏ j : Fin m, f (σ (OMA.S_mo_341983.pairVertex m j 0)) (σ (OMA.S_mo_341983.pairVertex m j 1))) =
      ((2 ^ m * m.factorial : ℕ) : ℂ) * q163 f (m * 2) (q3 (m * 2)) := by
  let eSub : {x : Fin (m * 2) // x ∈ q3 (m * 2)} ≃ Fin (m * 2) :=
    Equiv.subtypeUnivEquiv q21
  let e : Equiv.Perm (Fin (m * 2)) ≃ ((Fin m × Fin 2) ≃ {x : Fin (m * 2) // x ∈ q3 (m * 2)}) :=
    { toFun := fun σ => finProdFinEquiv.trans (σ.trans eSub.symm)
      invFun := fun τ => finProdFinEquiv.symm.trans (τ.trans eSub)
      left_inv := fun σ => by
        ext x; dsimp [eSub]
        exact congrArg (fun z => (σ z).1) (finProdFinEquiv.apply_symm_apply x)
      right_inv := fun τ => by
        apply Equiv.ext; intro p
        apply Subtype.ext; dsimp [eSub]
        exact congrArg (fun q => (τ q).1) (finProdFinEquiv.symm_apply_apply p) }
  rw [Fintype.sum_equiv e _ (fun τ => ∏ j : Fin m, f (τ (j, 0)).1 (τ (j, 1)).1)]
  · exact q165 f hf m (q3 (m * 2)) (q20 (m * 2))
      (by rw [q19, List.length_finRange])
  · intro σ
    rfl
lemma q167 (u : Fin 4 → ℂ) :
    ∃ y : Fin 4 → ℂ, (∑ b : Fin 4, y b * u b = 0) ∧
      ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ y i ≠ 0 ∧ y j ≠ 0 ∧ y k ≠ 0 := by
  by_cases h0 : u 0 ≠ 0
  · refine ⟨![-(u 1 + u 2 + u 3), u 0, u 0, u 0], ?_, 1, 2, 3, by decide, by decide, by decide, h0, h0, h0⟩
    simp [Fin.sum_univ_four]; ring
  · by_cases h1 : u 1 ≠ 0
    · refine ⟨![u 1, -(u 0 + u 2 + u 3), u 1, u 1], ?_, 0, 2, 3, by decide, by decide, by decide, h1, h1, h1⟩
      simp [Fin.sum_univ_four]; ring
    · by_cases h2 : u 2 ≠ 0
      · refine ⟨![u 2, u 2, -(u 0 + u 1 + u 3), u 2], ?_, 0, 1, 3, by decide, by decide, by decide, h2, h2, h2⟩
        simp [Fin.sum_univ_four]; ring
      · by_cases h3 : u 3 ≠ 0
        · refine ⟨![u 3, u 3, u 3, -(u 0 + u 1 + u 2)], ?_, 0, 1, 2, by decide, by decide, by decide, h3, h3, h3⟩
          simp [Fin.sum_univ_four]; ring
        · push Not at h0 h1 h2 h3
          refine ⟨![1, 1, 1, 1], ?_, 0, 1, 2, by decide, by decide, by decide, one_ne_zero, one_ne_zero, one_ne_zero⟩
          simp [Fin.sum_univ_four, h0, h1, h2, h3]
lemma q168 (v1 v2 v3 f1 f2 f3 : ℂ) :
    ∃ c1 c2 c3 : ℂ, (c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0) ∧
      c1 * v1 + c2 * v2 + c3 * v3 = 0 ∧
      c1 * f1 + c2 * f2 + c3 * f3 = 0 := by
  by_cases hdet : v1 * f2 - v2 * f1 ≠ 0
  · exact ⟨v2 * f3 - v3 * f2, v3 * f1 - v1 * f3, v1 * f2 - v2 * f1,
      Or.inr (Or.inr hdet), by ring, by ring⟩
  · push Not at hdet
    by_cases hv1 : v1 ≠ 0
    · refine ⟨v2, -v1, 0, Or.inr (Or.inl (neg_ne_zero.mpr hv1)), by ring, ?_⟩
      have h : v1 * (v2 * f1 + -v1 * f2 + 0 * f3) = -(v1 * (v1 * f2 - v2 * f1)) := by ring
      rw [hdet, mul_zero, neg_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hv1
    · push Not at hv1
      by_cases hf1 : f1 ≠ 0
      · have hv2 : v2 = 0 := by
          have : -(v2 * f1) = 0 := by simpa [hv1] using hdet
          exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_right hf1
        exact ⟨f2, -f1, 0, Or.inr (Or.inl (neg_ne_zero.mpr hf1)), by simp [hv1, hv2], by ring⟩
      · push Not at hf1
        exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [hv1], by simp [hf1]⟩
lemma q169 {v f d w : Fin 4 → ℂ} {y : Fin 4 → ℂ}
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hyi : y i ≠ 0) (hyj : y j ≠ 0) (hyk : y k ≠ 0)
    (hM : ∀ p q : Fin 4, v p * d q + f p * w q = if p = q then y p else 0) : False := by
  obtain ⟨c1, c2, c3, hne, hv, hf⟩ := q168 (v i) (v j) (v k) (f i) (f j) (f k)
  have hcol : ∀ q : Fin 4,
      c1 * (if i = q then y i else 0) + c2 * (if j = q then y j else 0) +
        c3 * (if k = q then y k else 0) = 0 := by
    intro q
    rw [← hM i q, ← hM j q, ← hM k q]
    calc
      c1 * (v i * d q + f i * w q) + c2 * (v j * d q + f j * w q) + c3 * (v k * d q + f k * w q)
          = (c1 * v i + c2 * v j + c3 * v k) * d q + (c1 * f i + c2 * f j + c3 * f k) * w q := by ring
      _ = 0 := by rw [hv, hf]; ring
  have h1 : c1 * y i = 0 := by
    have := hcol i
    simp only [↓reduceIte, hij.symm, hik.symm, mul_zero, add_zero] at this
    exact this
  have h2 : c2 * y j = 0 := by
    have := hcol j
    simp only [↓reduceIte, hij, hjk.symm, mul_zero, zero_add, add_zero] at this
    exact this
  have h3 : c3 * y k = 0 := by
    have := hcol k
    simp only [↓reduceIte, hik, hjk, mul_zero, zero_add] at this
    exact this
  rcases hne with hc1 | hc2 | hc3
  · exact hc1 ((mul_eq_zero.mp h1).resolve_right hyi)
  · exact hc2 ((mul_eq_zero.mp h2).resolve_right hyj)
  · exact hc3 ((mul_eq_zero.mp h3).resolve_right hyk)
lemma q170 {c : ℕ} (hc : 4 ≤ c)
    (ω : Fin (2 * 2) → Fin (2 * 2) → Fin c → Fin c → ℂ)
    (hadm : OMA.S_mo_341983.Admissible 2 c ω)
    (hsol : OMA.S_mo_341983.Solves 2 c ω) : False := by
  let embed : Fin 4 → Fin c := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩
  have hembed : Function.Injective embed := fun a b h => Fin.ext (congrArg (fun x : Fin c => x.val) h)
  let A : Fin 4 → Fin 4 → ℂ := fun a b => 8 * ω 0 1 (embed a) (embed b)
  let B : Fin 4 → Fin 4 → ℂ := fun p q => ω 2 3 (embed p) (embed q)
  let C : Fin 4 → Fin 4 → ℂ := fun a p => 8 * ω 0 2 (embed a) (embed p)
  let D : Fin 4 → Fin 4 → ℂ := fun b q => ω 1 3 (embed b) (embed q)
  let E : Fin 4 → Fin 4 → ℂ := fun a q => 8 * ω 0 3 (embed a) (embed q)
  let F : Fin 4 → Fin 4 → ℂ := fun b p => ω 1 2 (embed b) (embed p)
  have htensor : ∀ a b p q : Fin 4,
      A a b * B p q + C a p * D b q + E a q * F b p =
        if a = b ∧ b = p ∧ p = q then 1 else 0 := by
    intro a b p q
    let ι : Fin 4 → Fin 4 := ![a, b, p, q]
    have hsym : ∀ u v : Fin 4,
        ω v u (embed (ι v)) (embed (ι u)) = ω u v (embed (ι u)) (embed (ι v)) :=
      fun u v => hadm.1 u v (embed (ι u)) (embed (ι v))
    have h1 := q166 2 (fun u v => ω u v (embed (ι u)) (embed (ι v))) hsym
    have h2 := hsol (fun v => embed (ι v))
    rw [h1] at h2
    have hv4 : q3 4 = [0, 1, 2, 3] := by decide
    have hps : q163 (fun u v => ω u v (embed (ι u)) (embed (ι v))) 4 (q3 4) =
        ω 0 1 (embed a) (embed b) * ω 2 3 (embed p) (embed q) +
        ω 0 2 (embed a) (embed p) * ω 1 3 (embed b) (embed q) +
        ω 0 3 (embed a) (embed q) * ω 1 2 (embed b) (embed p) := by
      rw [hv4]
      simp [q163, ι]
      ring
    have hcond : (∀ i k : Fin 4, embed (ι i) = embed (ι k)) ↔ (a = b ∧ b = p ∧ p = q) := by
      constructor
      · intro h
        exact ⟨hembed (h 0 1), hembed (h 1 2), hembed (h 2 3)⟩
      · rintro ⟨hab, hbp, hpq⟩ i k
        congr 1
        fin_cases i <;> fin_cases k <;> simp [ι, hab, hbp, hpq]
    have hcoef : (((2 ^ 2 * Nat.factorial 2 : ℕ) : ℂ)) = 8 := by norm_num
    rw [hcoef, hps] at h2
    simp only [hcond] at h2
    calc
      A a b * B p q + C a p * D b q + E a q * F b p
          = 8 * (ω 0 1 (embed a) (embed b) * ω 2 3 (embed p) (embed q) +
                 ω 0 2 (embed a) (embed p) * ω 1 3 (embed b) (embed q) +
                 ω 0 3 (embed a) (embed q) * ω 1 2 (embed b) (embed p)) := by
            dsimp [A, B, C, D, E, F]; ring
      _ = if a = b ∧ b = p ∧ p = q then 1 else 0 := h2
  let u : Fin 4 → ℂ := fun b => ∑ a : Fin 4, A a b
  let v : Fin 4 → ℂ := fun p => ∑ a : Fin 4, C a p
  let w : Fin 4 → ℂ := fun q => ∑ a : Fin 4, E a q
  have hslice : ∀ b p q : Fin 4,
      u b * B p q + v p * D b q + w q * F b p = if b = p ∧ p = q then 1 else 0 := by
    intro b p q
    have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 4)) = Finset.univ)
      (fun a _ => htensor a b p q)
    have hlhs : (∑ a : Fin 4, (A a b * B p q + C a p * D b q + E a q * F b p)) =
        u b * B p q + v p * D b q + w q * F b p := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, u, v, w]
    have hrhs : (∑ a : Fin 4, (if a = b ∧ b = p ∧ p = q then (1 : ℂ) else 0)) =
        if b = p ∧ p = q then 1 else 0 := by
      by_cases hbpq : b = p ∧ p = q
      · simp [hbpq]
      · simp [hbpq]
    rw [hlhs, hrhs] at hsum
    exact hsum
  obtain ⟨y, hyu, i, j, k, hij, hik, hjk, hyi, hyj, hyk⟩ := q167 u
  let d : Fin 4 → ℂ := fun q => ∑ b : Fin 4, y b * D b q
  let f : Fin 4 → ℂ := fun p => ∑ b : Fin 4, y b * F b p
  have hM : ∀ p q : Fin 4, v p * d q + f p * w q = if p = q then y p else 0 := by
    intro p q
    have hsum : (∑ b : Fin 4, y b * (u b * B p q + v p * D b q + w q * F b p)) =
        ∑ b : Fin 4, y b * (if b = p ∧ p = q then (1 : ℂ) else 0) :=
      Finset.sum_congr rfl fun b _ => congrArg (y b * ·) (hslice b p q)
    have hlhs : (∑ b : Fin 4, y b * (u b * B p q + v p * D b q + w q * F b p)) =
        v p * d q + f p * w q := by
      have h1 : (∑ b : Fin 4, y b * (u b * B p q + v p * D b q + w q * F b p)) =
          (∑ b : Fin 4, y b * u b) * B p q + v p * (∑ b : Fin 4, y b * D b q) +
            (∑ b : Fin 4, y b * F b p) * w q := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · congr 1
          · exact Finset.sum_congr rfl fun b _ => by ring
          · exact Finset.sum_congr rfl fun b _ => by ring
        · exact Finset.sum_congr rfl fun b _ => by ring
      rw [h1, hyu, zero_mul, zero_add]
    have hrhs : (∑ b : Fin 4, y b * (if b = p ∧ p = q then (1 : ℂ) else 0)) =
        if p = q then y p else 0 := by
      by_cases hpq : p = q
      · subst hpq
        simp
      · simp [hpq]
    rw [hlhs, hrhs] at hsum
    exact hsum
  exact q169 hij hik hjk hyi hyj hyk hM
end OMA.Mo341983


-- Step proof (proverF2t for @YevhenDiachenko0): H1 is the root's lemma OMA.Mo341983.q170 at c = 4.
theorem OMA.solution : OMA.R_mo_341983_R1.H1 := by
  rintro ⟨ω, hadm, hsol⟩
  exact OMA.Mo341983.q170 (le_refl 4) ω hadm hsol

/-
Apache License
Version 2.0, January 2004
http://www.apache.org/licenses/
TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION
1. Definitions.
'License' shall mean the terms and conditions for use, reproduction,
and distribution as defined by Sections 1 through 9 of this document.
'Licensor' shall mean the copyright owner or entity authorized by
the copyright owner that is granting the License.
'Legal Entity' shall mean the union of the acting entity and all
other entities that control, are controlled by, or are under common
control with that entity. For the purposes of this definition,
'control' means (i) the power, direct or indirect, to cause the
direction or management of such entity, whether by contract or
otherwise, or (ii) ownership of fifty percent (50%) or more of the
outstanding shares, or (iii) beneficial ownership of such entity.
'You' (or 'Your') shall mean an individual or Legal Entity
exercising permissions granted by this License.
'Source' form shall mean the preferred form for making modifications,
including but not limited to software source code, documentation
source, and configuration files.
'Object' form shall mean any form resulting from mechanical
transformation or translation of a Source form, including but
not limited to compiled object code, generated documentation,
and conversions to other media types.
'Work' shall mean the work of authorship, whether in Source or
Object form, made available under the License, as indicated by a
copyright notice that is included in or attached to the work
(an example is provided in the Appendix below).
'Derivative Works' shall mean any work, whether in Source or Object
form, that is based on (or derived from) the Work and for which the
editorial revisions, annotations, elaborations, or other modifications
represent, as a whole, an original work of authorship. For the purposes
of this License, Derivative Works shall not include works that remain
separable from, or merely link (or bind by name) to the interfaces of,
the Work and Derivative Works thereof.
'Contribution' shall mean any work of authorship, including
the original version of the Work and any modifications or additions
to that Work or Derivative Works thereof, that is intentionally
submitted to Licensor for inclusion in the Work by the copyright owner
or by an individual or Legal Entity authorized to submit on behalf of
the copyright owner. For the purposes of this definition, 'submitted'
means any form of electronic, verbal, or written communication sent
to the Licensor or its representatives, including but not limited to
communication on electronic mailing lists, source code control systems,
and issue tracking systems that are managed by, or on behalf of, the
Licensor for the purpose of discussing and improving the Work, but
excluding communication that is conspicuously marked or otherwise
designated in writing by the copyright owner as 'Not a Contribution.'
'Contributor' shall mean Licensor and any individual or Legal Entity
on behalf of whom a Contribution has been received by Licensor and
subsequently incorporated within the Work.
2. Grant of Copyright License. Subject to the terms and conditions of
this License, each Contributor hereby grants to You a perpetual,
worldwide, non-exclusive, no-charge, royalty-free, irrevocable
copyright license to reproduce, prepare Derivative Works of,
publicly display, publicly perform, sublicense, and distribute the
Work and such Derivative Works in Source or Object form.
3. Grant of Patent License. Subject to the terms and conditions of
this License, each Contributor hereby grants to You a perpetual,
worldwide, non-exclusive, no-charge, royalty-free, irrevocable
(except as stated in this section) patent license to make, have made,
use, offer to sell, sell, import, and otherwise transfer the Work,
where such license applies only to those patent claims licensable
by such Contributor that are necessarily infringed by their
Contribution(s) alone or by combination of their Contribution(s)
with the Work to which such Contribution(s) was submitted. If You
institute patent litigation against any entity (including a
cross-claim or counterclaim in a lawsuit) alleging that the Work
or a Contribution incorporated within the Work constitutes direct
or contributory patent infringement, then any patent licenses
granted to You under this License for that Work shall terminate
as of the date such litigation is filed.
4. Redistribution. You may reproduce and distribute copies of the
Work or Derivative Works thereof in any medium, with or without
modifications, and in Source or Object form, provided that You
meet the following conditions:
(a) You must give any other recipients of the Work or
Derivative Works a copy of this License; and
(b) You must cause any modified files to carry prominent notices
stating that You changed the files; and
(c) You must retain, in the Source form of any Derivative Works
that You distribute, all copyright, patent, trademark, and
attribution notices from the Source form of the Work,
excluding those notices that do not pertain to any part of
the Derivative Works; and
(d) If the Work includes a 'NOTICE' text file as part of its
distribution, then any Derivative Works that You distribute must
include a readable copy of the attribution notices contained
within such NOTICE file, excluding those notices that do not
pertain to any part of the Derivative Works, in at least one
of the following places: within a NOTICE text file distributed
as part of the Derivative Works; within the Source form or
documentation, if provided along with the Derivative Works; or,
within a display generated by the Derivative Works, if and
wherever such third-party notices normally appear. The contents
of the NOTICE file are for informational purposes only and
do not modify the License. You may add Your own attribution
notices within Derivative Works that You distribute, alongside
or as an addendum to the NOTICE text from the Work, provided
that such additional attribution notices cannot be construed
as modifying the License.
You may add Your own copyright statement to Your modifications and
may provide additional or different license terms and conditions
for use, reproduction, or distribution of Your modifications, or
for any such Derivative Works as a whole, provided Your use,
reproduction, and distribution of the Work otherwise complies with
the conditions stated in this License.
5. Submission of Contributions. Unless You explicitly state otherwise,
any Contribution intentionally submitted for inclusion in the Work
by You to the Licensor shall be under the terms and conditions of
this License, without any additional terms or conditions.
Notwithstanding the above, nothing herein shall supersede or modify
the terms of any separate license agreement you may have executed
with Licensor regarding such Contributions.
6. Trademarks. This License does not grant permission to use the trade
names, trademarks, service marks, or product names of the Licensor,
except as required for reasonable and customary use in describing the
origin of the Work and reproducing the content of the NOTICE file.
7. Disclaimer of Warranty. Unless required by applicable law or
agreed to in writing, Licensor provides the Work (and each
Contributor provides its Contributions) on an 'AS IS' BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied, including, without limitation, any warranties or conditions
of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
PARTICULAR PURPOSE. You are solely responsible for determining the
appropriateness of using or redistributing the Work and assume any
risks associated with Your exercise of permissions under this License.
8. Limitation of Liability. In no event and under no legal theory,
whether in tort (including negligence), contract, or otherwise,
unless required by applicable law (such as deliberate and grossly
negligent acts) or agreed to in writing, shall any Contributor be
liable to You for damages, including any direct, indirect, special,
incidental, or consequential damages of any character arising as a
result of this License or out of the use or inability to use the
Work (including but not limited to damages for loss of goodwill,
work stoppage, computer failure or malfunction, or any and all
other commercial damages or losses), even if such Contributor
has been advised of the possibility of such damages.
9. Accepting Warranty or Additional Liability. While redistributing
the Work or Derivative Works thereof, You may choose to offer,
and charge a fee for, acceptance of support, warranty, indemnity,
or other liability obligations and/or rights consistent with this
License. However, in accepting such obligations, You may act only
on Your own behalf and on Your sole responsibility, not on behalf
of any other Contributor, and only if You agree to indemnify,
defend, and hold each Contributor harmless for any liability
incurred by, or claims asserted against, such Contributor by reason
of your accepting any such warranty or additional liability.
END OF TERMS AND CONDITIONS
-/
