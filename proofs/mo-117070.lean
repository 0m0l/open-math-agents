import OMAStatements.S_mo_117070
import Mathlib
-- Credit: @pankajarm
-- Proof of the full statement. Parts 1-3: tensor-induced complexes, preservation of k-homotopy
-- equivalences, comparison lifts and well-definedness of the Evens norm. Part 4: explicit
-- C2 <= C4 witness; the H^4 claim uses an explicit G-chain map rho from the tensor-induced
-- resolution to resC4 in degrees 0..4 (augC4 o rho_4 = -9 * alpha^(x2)) and a vanishing lemma,
-- so the norm class evaluated at delta_e is odd for every comparison lift.
open OMA.S_mo_117070

namespace OMA.H117070



theorem degSign_eq (m : ℕ) : degSign m = (-1) ^ m := by
  unfold degSign
  split_ifs with h
  · exact (Even.neg_one_pow (Nat.even_iff.mpr h)).symm
  · exact (Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))).symm

theorem neg_one_pow_congr {m n : ℕ} (h : (m : ZMod 2) = n) : (-1 : ℤ) ^ m = (-1) ^ n := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-- Koszul exponent. -/
def KE {d : ℕ} (σ : Fin d → Fin d) (a : Fin d → ℕ) : ℕ :=
  ∑ i, ∑ j, if i < j ∧ σ j < σ i then a i * a j else 0

theorem koszul_eq {d : ℕ} (σ : Fin d → Fin d) (a : Fin d → ℕ) :
    koszulSign σ a = (-1) ^ (KE σ a) := by
  unfold koszulSign KE
  rw [← Fin.prod_univ_def, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Fin.prod_univ_def, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : i < j ∧ σ j < σ i
  · have h' : i.val < j.val ∧ (σ j).val < (σ i).val := h
    rw [if_pos h', if_pos h, degSign_eq]
  · have h' : ¬ (i.val < j.val ∧ (σ j).val < (σ i).val) := h
    rw [if_neg h', if_neg h, pow_zero]

theorem prefix_eq {d : ℕ} (a : Fin d → ℕ) (i : Fin d) :
    prefixDegSum a i = ∑ j, if j < i then a j else 0 := by
  unfold prefixDegSum
  rw [Fin.sum_univ_def]
  generalize List.finRange d = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← ih]
    by_cases h : x < i
    · have h' : x.val < i.val := h
      simp [h, h']
    · have h' : ¬ x.val < i.val := h
      simp [h, h']

/-- Sum over ordered pairs of a symmetric zero-diagonal function. -/
theorem sum_lt_reindex {d : ℕ} (F : Fin d → Fin d → ℕ) (hs : ∀ p q, F p q = F q p)
    (hz : ∀ p, F p p = 0) (e : Fin d ≃ Fin d) :
    (∑ i, ∑ j, if i < j then F (e i) (e j) else 0) = ∑ p, ∑ q, if p < q then F p q else 0 := by
  have key : ∀ F : Fin d → Fin d → ℕ, (∀ p q, F p q = F q p) → (∀ p, F p p = 0) →
      (∑ p, ∑ q, F p q) = 2 * ∑ p, ∑ q, if p < q then F p q else 0 := by
    intro F hs hz
    have h1 : ∀ p q, F p q = (if p < q then F p q else 0) + (if q < p then F q p else 0) := by
      intro p q
      rcases lt_trichotomy p q with h | h | h
      · simp [h, not_lt.mpr h.le]
      · subst h; simp [hz]
      · simp [h, not_lt.mpr h.le, hs p q]
    rw [Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => h1 p q]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun p q => if q < p then F q p else 0)]
    ring
  have h2 := key (fun i j => F (e i) (e j)) (fun p q => hs _ _) (fun p => hz _)
  have h3 := key F hs hz
  have h4 : (∑ p, ∑ q, F (e p) (e q)) = ∑ p, ∑ q, F p q := by
    rw [Equiv.sum_comp e (fun p => ∑ q, F p (e q))]
    exact Finset.sum_congr rfl fun p _ => Equiv.sum_comp e (fun q => F p q)
  omega


theorem KE_comp {d : ℕ} (σ τ τ' : Fin d → Fin d) (hτ1 : ∀ i, τ' (τ i) = i) (hτ2 : ∀ j, τ (τ' j) = j)
    (hσ : Function.Injective σ) (a : Fin d → ℕ) :
    ((KE (σ ∘ τ) a : ℕ) : ZMod 2) = (KE τ a : ZMod 2) + (KE σ (a ∘ τ') : ZMod 2) := by
  have hτ : Function.Injective τ := fun x y h => by rw [← hτ1 x, h, hτ1]
  let U : Fin d → Fin d → ℕ := fun p q =>
    if p < q ∧ σ q < σ p then 1 else if q < p ∧ σ p < σ q then 1 else 0
  let e : Fin d ≃ Fin d := ⟨τ, τ', hτ1, hτ2⟩
  have step2 := sum_lt_reindex (fun p q => a (τ' p) * a (τ' q) * U p q)
    (fun p q => by
      have hU : U p q = U q p := by
        simp only [U]
        by_cases hA : p < q ∧ σ q < σ p <;> by_cases hB : q < p ∧ σ p < σ q <;> simp [hA, hB]
      rw [hU]; ring)
    (fun p => by simp [U]) e
  have step3 : (∑ p, ∑ q, if p < q then a (τ' p) * a (τ' q) * U p q else 0) = KE σ (a ∘ τ') := by
    unfold KE
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p < q
    · by_cases h2 : σ q < σ p
      · simp [U, h, h2]
      · simp [U, h, h2, not_lt.mpr h.le]
    · simp [h]
  have step1 : ((KE (σ ∘ τ) a : ℕ) : ZMod 2) = (KE τ a : ZMod 2) +
      ((∑ i, ∑ j, if i < j then a (τ' (e i)) * a (τ' (e j)) * U (e i) (e j) else 0 : ℕ) : ZMod 2) := by
    unfold KE
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : τ' (e i) = i := hτ1 i
    have e2 : τ' (e j) = j := hτ1 j
    have e3 : e i = τ i := rfl
    have e4 : e j = τ j := rfl
    rw [e1, e2, e3, e4]
    simp only [Function.comp_apply, U]
    have hne : i ≠ j → τ i ≠ τ j := fun h h' => h (hτ h')
    have hne' : i ≠ j → σ (τ i) ≠ σ (τ j) := fun h h' => hne h (hσ h')
    rcases lt_trichotomy i j with h | h | h
    · have hn := hne' h.ne
      have hn2 := hne h.ne
      generalize ((a i : ℕ) : ZMod 2) * ((a j : ℕ) : ZMod 2) = w
      rcases lt_or_gt_of_ne hn2 with h2 | h2 <;> rcases lt_or_gt_of_ne hn with h3 | h3 <;>
        simp [h, h2, h3, not_lt.mpr h2.le, not_lt.mpr h3.le] <;> revert w <;> decide
    · subst h; simp
    · simp [not_lt.mpr h.le]
  rw [step1, step2, step3]

theorem koszul_comp {d : ℕ} (σ τ τ' : Fin d → Fin d) (hτ1 : ∀ i, τ' (τ i) = i) (hτ2 : ∀ j, τ (τ' j) = j)
    (hσ : Function.Injective σ) (a : Fin d → ℕ) :
    koszulSign (σ ∘ τ) a = koszulSign τ a * koszulSign σ (a ∘ τ') := by
  rw [koszul_eq, koszul_eq, koszul_eq, ← pow_add]
  apply neg_one_pow_congr
  push_cast
  exact KE_comp σ τ τ' hτ1 hτ2 hσ a

theorem diff_sign {d : ℕ} (σ π : Fin d → Fin d) (h1 : ∀ i, π (σ i) = i) (h2 : ∀ j, σ (π j) = j)
    (a : Fin d → ℕ) (i : Fin d) (n : ℕ) (hi : a i = n + 1) :
    koszulSign σ a * degSign (prefixDegSum (fun j => a (π j)) (σ i)) =
      degSign (prefixDegSum a i) * koszulSign σ (fun j => if j = i then n else a j) := by
  rw [koszul_eq, koszul_eq, degSign_eq, degSign_eq, ← pow_add, ← pow_add]
  apply neg_one_pow_congr
  set a' : Fin d → ℕ := fun j => if j = i then n else a j with ha'
  have hA : ∀ p, (a p : ZMod 2) = a' p + if p = i then 1 else 0 := by
    intro p; by_cases hp : p = i
    · subst hp; simp [a', hi]
    · simp [a', hp]
  have hσ : Function.Injective σ := fun x y h => by rw [← h1 x, h, h1]
  let e : Fin d ≃ Fin d := ⟨σ, π, h1, h2⟩
  unfold KE
  rw [prefix_eq, prefix_eq]
  push_cast
  -- expand KE σ a
  have hK : ∀ p q, (if p < q ∧ σ q < σ p then (a p : ZMod 2) * (a q : ZMod 2) else 0) =
      (if p < q ∧ σ q < σ p then (a' p : ZMod 2) * (a' q : ZMod 2) else 0) +
      (if p = i then (if i < q ∧ σ q < σ i then (a' q : ZMod 2) else 0) else 0) +
      (if q = i then (if p < i ∧ σ i < σ p then (a' p : ZMod 2) else 0) else 0) := by
    intro p q
    rw [hA p, hA q]
    by_cases hp : p = i <;> by_cases hq : q = i
    · subst hp; subst hq; simp
    · subst hp; by_cases hc : p < q ∧ σ q < σ p <;> simp [hc, hq]; ring
    · subst hq; by_cases hc : p < q ∧ σ q < σ p <;> simp [hc, hp]; ring
    · simp [hp, hq]
  simp only [hK, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h2s : (∑ x, ∑ y, if x = i then (if i < y ∧ σ y < σ i then ((a' y : ℕ) : ZMod 2) else 0) else 0)
      = ∑ y, if i < y ∧ σ y < σ i then ((a' y : ℕ) : ZMod 2) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [h2s]
  -- reindex prefix of a ∘ π
  have hP : (∑ q, if q < σ i then ((a (π q) : ℕ) : ZMod 2) else 0) =
      ∑ j, if σ j < σ i then ((a' j : ℕ) : ZMod 2) else 0 := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : e j = σ j := rfl
    rw [e1, h1]
    by_cases hj : σ j < σ i
    · have hji : j ≠ i := fun h => by subst h; exact lt_irrefl _ hj
      simp [hj, a', hji]
    · simp [hj]
  have hQ : (∑ j, if j < i then ((a j : ℕ) : ZMod 2) else 0) =
      ∑ j, if j < i then ((a' j : ℕ) : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j < i
    · simp [hj, a', ne_of_lt hj]
    · simp [hj]
  rw [hP, hQ]
  have hfin : (∑ q, if i < q ∧ σ q < σ i then ((a' q : ℕ) : ZMod 2) else 0) +
      (∑ p, if p < i ∧ σ i < σ p then ((a' p : ℕ) : ZMod 2) else 0) +
      (∑ j, if σ j < σ i then ((a' j : ℕ) : ZMod 2) else 0) =
      ∑ j, if j < i then ((a' j : ℕ) : ZMod 2) else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize ((a' j : ℕ) : ZMod 2) = w
    rcases lt_trichotomy j i with h | h | h
    · have hs : σ j ≠ σ i := fun h' => (ne_of_lt h) (hσ h')
      rcases lt_or_gt_of_ne hs with h3 | h3 <;>
        simp [h, h3, not_lt.mpr h.le, not_lt.mpr h3.le] <;> revert w <;> decide
    · subst h; simp
    · have hs : σ j ≠ σ i := fun h' => (ne_of_gt h) (hσ h')
      rcases lt_or_gt_of_ne hs with h3 | h3 <;>
        simp [h, h3, not_lt.mpr h.le, not_lt.mpr h3.le] <;> revert w <;> decide
  linear_combination hfin


variable {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}

theorem ind_on {C : GChainComplex k (HSub H)} {d m : ℕ} (p : TensorIndObj C d m → Prop)
    (h0 : p 0) (hp : ∀ t, p (tensorPure t)) (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (r : k) x, p x → p (r • x)) : ∀ x, p x := by
  intro x
  induction x using Quot.ind with
  | mk e =>
    induction e with
    | zero => exact h0
    | pure t => exact hp t
    | add e₁ e₂ ih₁ ih₂ => exact hadd _ _ ih₁ ih₂
    | smul r e ih => exact hsmul r _ ih

theorem lift_pure {C : GChainComplex k (HSub H)} {d m : ℕ} {N : Type} [AddCommGroup N] [Module k N]
    (f : TensorTuple C d m → N) (ha hs) (t : TensorTuple C d m) :
    tensorLift f ha hs (tensorPure t) = f t := rfl

theorem lift_add {C : GChainComplex k (HSub H)} {d m : ℕ} {N : Type} [AddCommGroup N] [Module k N]
    (f : TensorTuple C d m → N) (ha hs) (x y : TensorIndObj C d m) :
    tensorLift f ha hs (x + y) = tensorLift f ha hs x + tensorLift f ha hs y := by
  induction x using Quot.ind; induction y using Quot.ind; rfl

theorem lift_smul {C : GChainComplex k (HSub H)} {d m : ℕ} {N : Type} [AddCommGroup N] [Module k N]
    (f : TensorTuple C d m → N) (ha hs) (r : k) (x : TensorIndObj C d m) :
    tensorLift f ha hs (r • x) = r • tensorLift f ha hs x := by
  induction x using Quot.ind; rfl

theorem lift_zero {C : GChainComplex k (HSub H)} {d m : ℕ} {N : Type} [AddCommGroup N] [Module k N]
    (f : TensorTuple C d m → N) (ha hs) :
    tensorLift f ha hs (0 : TensorIndObj C d m) = 0 := rfl

/-- Extensionality for linear maps out of the tensor object. -/
theorem lin_ext {C : GChainComplex k (HSub H)} {d m : ℕ} {N : Type} [AddCommGroup N] [Module k N]
    (F G' : TensorIndObj C d m → N)
    (hFa : ∀ x y, F (x + y) = F x + F y) (hFs : ∀ (r : k) x, F (r • x) = r • F x)
    (hGa : ∀ x y, G' (x + y) = G' x + G' y) (hGs : ∀ (r : k) x, G' (r • x) = r • G' x)
    (hp : ∀ t, F (tensorPure t) = G' (tensorPure t)) : ∀ x, F x = G' x := by
  refine ind_on _ ?_ hp ?_ ?_
  · have h1 := hFs 0 0; have h2 := hGs 0 0
    simp only [zero_smul] at h1 h2; rw [h1, h2]
  · intro x y hx hy; rw [hFa, hGa, hx, hy]
  · intro r x hx; rw [hFs, hGs, hx]

theorem tuple_ext {C : GChainComplex k (HSub H)} {d m : ℕ} (t s : TensorTuple C d m)
    (hdeg : t.deg = s.deg) (hvec : ∀ i, HEq (t.vec i) (s.vec i)) : t = s := by
  cases t with
  | mk a ha v =>
  cases s with
  | mk b hb w =>
  simp only at hdeg; subst hdeg
  simp only at hvec
  have : v = w := funext fun i => eq_of_heq (hvec i)
  subst this; rfl

theorem act_add' (T : Transversal H d) (C : GChainComplex k (HSub H)) (m : ℕ) (g : G) (x y) :
    tensorIndAct T C m g (x + y) = tensorIndAct T C m g x + tensorIndAct T C m g y := by
  induction x using Quot.ind; induction y using Quot.ind; rfl

theorem act_smul' (T : Transversal H d) (C : GChainComplex k (HSub H)) (m : ℕ) (g : G) (r : k) (x) :
    tensorIndAct T C m g (r • x) = r • tensorIndAct T C m g x := by
  induction x using Quot.ind; rfl


theorem hdec' {d m : ℕ} (a : Fin d → ℕ) (n : ℕ) (ha : ((List.finRange d).map a).sum = m + 1)
    (i : Fin d) (hi : a i = n + 1) :
    ((List.finRange d).map (fun j => if j = i then n else a j)).sum = m := by
  have haux : ∀ (l : List (Fin d)), l.Nodup → i ∈ l →
      (l.map fun j => if j = i then n else a j).sum + 1 = (l.map a).sum := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons x xs ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with hix | hxs
      · subst hix
        have hnot : ∀ j ∈ xs, (if j = i then n else a j) = a j := fun j hj => by
          have hne : j ≠ i := fun h => hnd.1 (h ▸ hj)
          simp [hne]
        rw [List.map_congr_left hnot, if_pos rfl, hi]
        omega
      · have hne : x ≠ i := fun h => hnd.1 (h ▸ hxs)
        simp only [hne, ↓reduceIte]
        have hrec := ih hnd.2 hxs
        omega
  have htot := haux (List.finRange d) (List.nodup_finRange d) (List.mem_finRange i)
  omega

/-- The `i`-th Leibniz term of the differential of a pure tensor. -/
def dterm {d m : ℕ} (C : GChainComplex k (HSub H)) (t : TensorTuple C d (m + 1)) (i : Fin d) :
    TensorIndObj C d m :=
  match h : t.deg i with
  | 0 => 0
  | n + 1 =>
    let a' : Fin d → ℕ := fun j => if j = i then n else t.deg j
    have ha' : ((List.finRange d).map a').sum = m := hdec' t.deg n t.sum_eq i h
    let v' : ∀ j : Fin d, (C.obj (a' j)).carrier := fun j =>
      if hj : j = i then
        castObj C (show n = a' j by simp [a', hj])
          ((C.d n).toFun (castObj C (show t.deg j = n + 1 by rw [hj, h]) (t.vec j)))
      else
        castObj C (show t.deg j = a' j by simp [a', hj]) (t.vec j)
    ((degSign (prefixDegSum t.deg i) : ℤ) : k) • tensorPure ⟨a', ha', v'⟩

theorem diff_pure {d m : ℕ} (C : GChainComplex k (HSub H)) (t : TensorTuple C d (m + 1)) :
    tensorIndDiff C m (tensorPure t) = ((List.finRange d).map (dterm C t)).sum := rfl

theorem diff_add {d m : ℕ} (C : GChainComplex k (HSub H)) (x y : TensorIndObj C d (m + 1)) :
    tensorIndDiff C m (x + y) = tensorIndDiff C m x + tensorIndDiff C m y := by
  induction x using Quot.ind; induction y using Quot.ind; rfl

theorem diff_smul {d m : ℕ} (C : GChainComplex k (HSub H)) (r : k) (x : TensorIndObj C d (m + 1)) :
    tensorIndDiff C m (r • x) = r • tensorIndDiff C m x := by
  induction x using Quot.ind; rfl

theorem tmap_add {d m : ℕ} {C D : GChainComplex k (HSub H)} (φ : GChainMap C D) (x y : TensorIndObj C d m) :
    tensorIndMap φ m (x + y) = tensorIndMap φ m x + tensorIndMap φ m y := by
  induction x using Quot.ind; induction y using Quot.ind; rfl

theorem tmap_smul {d m : ℕ} {C D : GChainComplex k (HSub H)} (φ : GChainMap C D) (r : k) (x : TensorIndObj C d m) :
    tensorIndMap φ m (r • x) = r • tensorIndMap φ m x := by
  induction x using Quot.ind; rfl

theorem tmap_pure {d m : ℕ} {C D : GChainComplex k (HSub H)} (φ : GChainMap C D) (t : TensorTuple C d m) :
    tensorIndMap φ m (tensorPure t) =
      tensorPure ⟨t.deg, t.sum_eq, fun i => (φ.f (t.deg i)).toFun (t.vec i)⟩ := rfl

theorem act_pure (T : Transversal H d) (C : GChainComplex k (HSub H)) (m : ℕ) (g : G)
    (t : TensorTuple C d m) : ∃ h, tensorIndAct T C m g (tensorPure t) =
      ((koszulSign (T.perm g) t.deg : ℤ) : k) •
        tensorPure ⟨fun j => t.deg (T.perm g⁻¹ j), h,
          fun j => (C.obj (t.deg (T.perm g⁻¹ j))).act (T.sub g (T.perm g⁻¹ j)) (t.vec (T.perm g⁻¹ j))⟩ :=
  ⟨_, rfl⟩

theorem tmap_act {d : ℕ} (T : Transversal H d) {C D : GChainComplex k (HSub H)} (φ : GChainMap C D) (m : ℕ)
    (g : G) (x : TensorIndObj C d m) :
    tensorIndMap φ m (tensorIndAct T C m g x) = tensorIndAct T D m g (tensorIndMap φ m x) := by
  revert x
  refine lin_ext _ _ (fun x y => by rw [act_add', tmap_add]) (fun r x => by rw [act_smul', tmap_smul])
    (fun x y => by rw [tmap_add, act_add']) (fun r x => by rw [tmap_smul, act_smul']) ?_
  intro t
  obtain ⟨h1, e1⟩ := act_pure T C m g t
  rw [e1, tmap_smul, tmap_pure, tmap_pure]
  obtain ⟨h2, e2⟩ := act_pure T D m g ⟨t.deg, t.sum_eq, fun i => (φ.f (t.deg i)).toFun (t.vec i)⟩
  rw [e2]
  congr 2
  refine tuple_ext _ _ rfl ?_
  intro i
  simp only
  rw [(φ.f _).map_act]


theorem dterm_zero {d m : ℕ} (C : GChainComplex k (HSub H)) (t : TensorTuple C d (m + 1)) (i : Fin d)
    (h : t.deg i = 0) : dterm C t i = 0 := by
  unfold dterm
  split
  · rfl
  · omega

theorem dterm_succ {d m : ℕ} (C : GChainComplex k (HSub H)) (t : TensorTuple C d (m + 1)) (i : Fin d)
    (n : ℕ) (h : t.deg i = n + 1) : dterm C t i =
      ((degSign (prefixDegSum t.deg i) : ℤ) : k) • tensorPure ⟨fun j => if j = i then n else t.deg j,
        hdec' t.deg n t.sum_eq i h, fun j =>
      if hj : j = i then
        castObj C (show n = (if j = i then n else t.deg j) by simp [hj])
          ((C.d n).toFun (castObj C (show t.deg j = n + 1 by rw [hj, h]) (t.vec j)))
      else
        castObj C (show t.deg j = (if j = i then n else t.deg j) by simp [hj]) (t.vec j)⟩ := by
  unfold dterm
  split
  · omega
  · rename_i n' h'
    have : n' = n := by omega
    subst this
    rfl

theorem tmap_comp {d : ℕ} {C D E : GChainComplex k (HSub H)} (φ : GChainMap D E) (ψ : GChainMap C D) (m : ℕ)
    (x : TensorIndObj C d m) :
    tensorIndMap (φ.comp ψ) m x = tensorIndMap φ m (tensorIndMap ψ m x) := by
  revert x
  refine lin_ext _ _ (fun x y => by rw [tmap_add]) (fun r x => by rw [tmap_smul])
    (fun x y => by rw [tmap_add, tmap_add]) (fun r x => by rw [tmap_smul, tmap_smul]) ?_
  intro t; rfl

theorem tmap_id {d : ℕ} {C : GChainComplex k (HSub H)} (m : ℕ) (x : TensorIndObj C d m) :
    tensorIndMap (GChainMap.id C) m x = x := by
  revert x
  refine lin_ext _ _ (fun x y => by rw [tmap_add]) (fun r x => by rw [tmap_smul])
    (fun x y => rfl) (fun r x => rfl) ?_
  intro t; rfl

theorem pure_upd_smul {d m : ℕ} {C : GChainComplex k (HSub H)} (a : Fin d → ℕ)
    (ha : ((List.finRange d).map a).sum = m)
    (v : ∀ j : Fin d, (C.obj (a j)).carrier) (i : Fin d) (r : k) (x : (C.obj (a i)).carrier) :
    tensorPure (⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i (r • x)⟩ : TensorTuple C d m) =
      r • tensorPure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i x⟩ :=
  Quot.sound (.pure_smul a ha v i r x)

theorem pure_upd_add {d m : ℕ} {C : GChainComplex k (HSub H)} (a : Fin d → ℕ)
    (ha : ((List.finRange d).map a).sum = m)
    (v : ∀ j : Fin d, (C.obj (a j)).carrier) (i : Fin d) (x y : (C.obj (a i)).carrier) :
    tensorPure (⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i (x + y)⟩ : TensorTuple C d m) =
      tensorPure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i x⟩ +
      tensorPure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i y⟩ :=
  Quot.sound (.pure_add a ha v i x y)

theorem depUpdate_self {d : ℕ} {M : ℕ → Type} {a : Fin d → ℕ} (v : ∀ j : Fin d, M (a j)) (i : Fin d) :
    depUpdate v i (v i) = v := by
  funext j; unfold depUpdate; split
  · rename_i h; subst h; rfl
  · rfl

theorem pure_scale_list {d m : ℕ} {C : GChainComplex k (HSub H)} (a : Fin d → ℕ)
    (ha : ((List.finRange d).map a).sum = m) (w : ∀ j : Fin d, (C.obj (a j)).carrier) (c : k) :
    ∀ l : List (Fin d), l.Nodup →
    tensorPure (⟨a, ha, fun j => if j ∈ l then c • w j else w j⟩ : TensorTuple C d m) =
      c ^ l.length • tensorPure ⟨a, ha, w⟩ := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons i l ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    have e : (fun j => if j ∈ i :: l then c • w j else w j) =
        depUpdate (M := fun n => (C.obj n).carrier) (fun j => if j ∈ l then c • w j else w j) i
          (c • w i) := by
      funext j
      unfold depUpdate
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [e, pure_upd_smul]
    have e2 : depUpdate (M := fun n => (C.obj n).carrier) (fun j => if j ∈ l then c • w j else w j) i (w i)
        = (fun j => if j ∈ l then c • w j else w j) := by
      conv_rhs => rw [← depUpdate_self (M := fun n => (C.obj n).carrier) (fun j => if j ∈ l then c • w j else w j) i]
      simp [hnd.1]
    rw [e2, ih hnd.2, smul_smul, List.length_cons, pow_succ, mul_comm]

theorem pure_scale_all {d m : ℕ} {C : GChainComplex k (HSub H)} (a : Fin d → ℕ)
    (ha : ((List.finRange d).map a).sum = m) (w : ∀ j : Fin d, (C.obj (a j)).carrier) (c : k) :
    tensorPure (⟨a, ha, fun j => c • w j⟩ : TensorTuple C d m) = c ^ d • tensorPure ⟨a, ha, w⟩ := by
  have := pure_scale_list a ha w c (List.finRange d) (List.nodup_finRange d)
  simpa using this

theorem tmap_smul_map {d : ℕ} {C D : GChainComplex k (HSub H)} (φ : GChainMap C D) (m : ℕ) (c : k)
    (x : TensorIndObj C d m) :
    tensorIndMap (φ.smul c) m x = (c ^ d) • tensorIndMap φ m x := by
  revert x
  refine lin_ext _ _ (fun x y => by rw [tmap_add]) (fun r x => by rw [tmap_smul])
    (fun x y => by rw [tmap_add, smul_add]) (fun r x => by rw [tmap_smul, smul_comm]) ?_
  intro t
  exact pure_scale_all (C := D) t.deg t.sum_eq _ c


theorem castObj_heq {G' : Type} [Group G'] (C : GChainComplex k G') {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (x : (C.obj n₁).carrier) : HEq (castObj C h x) x := by
  subst h; rfl

theorem tmap_sum {d m : ℕ} {C D : GChainComplex k (HSub H)} (φ : GChainMap C D) (l : List (TensorIndObj C d m)) :
    tensorIndMap φ m l.sum = (l.map (tensorIndMap φ m)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.sum_cons, tmap_add, ih, List.map_cons, List.sum_cons]

theorem phi_cast_eq {C D : GChainComplex k (HSub H)} (φ : GChainMap C D) {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (x : (C.obj n₁).carrier) :
    (φ.f n₂).toFun (castObj C h x) = castObj D h ((φ.f n₁).toFun x) := by
  subst h; rfl

theorem tmap_dterm {d m : ℕ} {C D : GChainComplex k (HSub H)} (φ : GChainMap C D)
    (t : TensorTuple C d (m + 1)) (i : Fin d) :
    tensorIndMap φ m (dterm C t i) =
      dterm D ⟨t.deg, t.sum_eq, fun i => (φ.f (t.deg i)).toFun (t.vec i)⟩ i := by
  rcases h : t.deg i with _ | n
  · rw [dterm_zero C t i h, dterm_zero D _ i h]; rfl
  · rw [dterm_succ C t i n h, dterm_succ D _ i n h, tmap_smul, tmap_pure]
    congr 2
    refine tuple_ext _ _ rfl ?_
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceDIte]
      rw [phi_cast_eq, ← φ.comm, phi_cast_eq]
    · simp only [hj, ↓reduceDIte]
      rw [phi_cast_eq]


theorem tmap_diff {d : ℕ} {C D : GChainComplex k (HSub H)} (φ : GChainMap C D) (m : ℕ)
    (x : TensorIndObj C d (m + 1)) :
    tensorIndDiff D m (tensorIndMap φ (m + 1) x) = tensorIndMap φ m (tensorIndDiff C m x) := by
  revert x
  refine lin_ext _ _ (fun x y => by rw [tmap_add, diff_add]) (fun r x => by rw [tmap_smul, diff_smul])
    (fun x y => by rw [diff_add, tmap_add]) (fun r x => by rw [diff_smul, tmap_smul]) ?_
  intro t
  rw [tmap_pure, diff_pure, diff_pure, tmap_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  exact (tmap_dterm φ t i).symm


theorem perm_one {d : ℕ} (T : Transversal H d) (i : Fin d) : T.perm 1 i = i := by
  have h := T.decomp 1 i
  rw [one_mul] at h
  exact T.unique_rep (T.perm 1 i) i (T.sub 1 i) h.symm

theorem sub_one {d : ℕ} (T : Transversal H d) (i : Fin d) : T.sub 1 i = 1 := by
  have h := T.decomp 1 i
  rw [one_mul, perm_one] at h
  apply Subtype.ext
  have : T.rep i * 1 = T.rep i * (T.sub 1 i).1 := by rw [mul_one]; exact h
  exact (mul_left_cancel this).symm

theorem koszul_id {d : ℕ} (a : Fin d → ℕ) : koszulSign (fun i : Fin d => i) a = 1 := by
  unfold koszulSign
  apply List.prod_eq_one
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  apply List.prod_eq_one
  intro y hy
  rw [List.mem_map] at hy
  obtain ⟨j, _, rfl⟩ := hy
  rw [if_neg]
  simp only
  omega

theorem act_one' {d : ℕ} (T : Transversal H d) (C : GChainComplex k (HSub H)) (m : ℕ)
    (x : TensorIndObj C d m) : tensorIndAct T C m 1 x = x := by
  revert x
  refine lin_ext _ _ (fun x y => by rw [act_add']) (fun r x => by rw [act_smul'])
    (fun x y => rfl) (fun r x => rfl) ?_
  intro t
  obtain ⟨h1, e1⟩ := act_pure T C m 1 t
  rw [e1]
  have hp : ∀ j, T.perm 1⁻¹ j = j := fun j => by rw [inv_one]; exact perm_one T j
  have hk : T.perm 1 = fun i => i := funext (perm_one T)
  rw [hk, koszul_id]
  simp only [Int.cast_one, one_smul]
  congr 1
  refine tuple_ext _ _ (funext fun j => by simp only [hp]) ?_
  intro j
  have key : ∀ j', (C.obj (t.deg j')).act (T.sub 1 j') (t.vec j') = t.vec j' := fun j' => by
    rw [sub_one]; exact (C.obj _).act_one _
  simp only
  rw [key, hp]


theorem perm_mul {d : ℕ} (T : Transversal H d) (g₁ g₂ : G) (i : Fin d) :
    T.perm (g₁ * g₂) i = T.perm g₁ (T.perm g₂ i) := by
  have h1 := T.decomp (g₁ * g₂) i
  have h2 := T.decomp g₂ i
  have h3 := T.decomp g₁ (T.perm g₂ i)
  have hcomb : T.rep (T.perm (g₁ * g₂) i) * (T.sub (g₁ * g₂) i).1 =
      T.rep (T.perm g₁ (T.perm g₂ i)) * ((T.sub g₁ (T.perm g₂ i)).1 * (T.sub g₂ i).1) := by
    rw [← h1, mul_assoc, h2, ← mul_assoc, h3, mul_assoc]
  have hmul : T.rep (T.perm (g₁ * g₂) i) *
      ((T.sub (g₁ * g₂) i).1 * ((T.sub g₁ (T.perm g₂ i)).1 * (T.sub g₂ i).1)⁻¹) =
      T.rep (T.perm g₁ (T.perm g₂ i)) := by
    rw [← mul_assoc, hcomb, mul_assoc, mul_inv_cancel, mul_one]
  exact T.unique_rep _ _ ⟨_, H.mul_mem (T.sub (g₁ * g₂) i).2
    (H.inv_mem (H.mul_mem (T.sub g₁ (T.perm g₂ i)).2 (T.sub g₂ i).2))⟩ hmul

theorem sub_mul {d : ℕ} (T : Transversal H d) (g₁ g₂ : G) (i : Fin d) :
    T.sub (g₁ * g₂) i = T.sub g₁ (T.perm g₂ i) * T.sub g₂ i := by
  have h1 := T.decomp (g₁ * g₂) i
  have h2 := T.decomp g₂ i
  have h3 := T.decomp g₁ (T.perm g₂ i)
  have hcomb : T.rep (T.perm (g₁ * g₂) i) * (T.sub (g₁ * g₂) i).1 =
      T.rep (T.perm g₁ (T.perm g₂ i)) * ((T.sub g₁ (T.perm g₂ i)).1 * (T.sub g₂ i).1) := by
    rw [← h1, mul_assoc, h2, ← mul_assoc, h3, mul_assoc]
  rw [perm_mul] at hcomb
  apply Subtype.ext
  exact mul_left_cancel hcomb

theorem perm_inv_left {d : ℕ} (T : Transversal H d) (g : G) (i : Fin d) :
    T.perm g⁻¹ (T.perm g i) = i := by
  rw [← perm_mul, inv_mul_cancel, perm_one]

theorem perm_inv_right {d : ℕ} (T : Transversal H d) (g : G) (i : Fin d) :
    T.perm g (T.perm g⁻¹ i) = i := by
  rw [← perm_mul, mul_inv_cancel, perm_one]

theorem perm_inj {d : ℕ} (T : Transversal H d) (g : G) : Function.Injective (T.perm g) :=
  fun x y h => by rw [← perm_inv_left T g x, h, perm_inv_left]

theorem act_mul' {d : ℕ} (T : Transversal H d) (C : GChainComplex k (HSub H)) (m : ℕ)
    (g₁ g₂ : G) (x : TensorIndObj C d m) :
    tensorIndAct T C m (g₁ * g₂) x = tensorIndAct T C m g₁ (tensorIndAct T C m g₂ x) := by
  revert x
  refine lin_ext _ _ (fun x y => by rw [act_add']) (fun r x => by rw [act_smul'])
    (fun x y => by rw [act_add', act_add']) (fun r x => by rw [act_smul', act_smul']) ?_
  intro t
  obtain ⟨h1, e1⟩ := act_pure T C m (g₁ * g₂) t
  obtain ⟨h2, e2⟩ := act_pure T C m g₂ t
  rw [e1, e2, act_smul']
  obtain ⟨h3, e3⟩ := act_pure T C m g₁ ⟨fun j => t.deg (T.perm g₂⁻¹ j), h2,
          fun j => (C.obj (t.deg (T.perm g₂⁻¹ j))).act (T.sub g₂ (T.perm g₂⁻¹ j)) (t.vec (T.perm g₂⁻¹ j))⟩
  rw [e3, smul_smul]
  have hk : T.perm (g₁ * g₂) = T.perm g₁ ∘ T.perm g₂ := funext fun i => perm_mul T g₁ g₂ i
  have hsign : koszulSign (T.perm (g₁ * g₂)) t.deg =
      koszulSign (T.perm g₂) t.deg * koszulSign (T.perm g₁) (fun j => t.deg (T.perm g₂⁻¹ j)) := by
    rw [hk]
    exact koszul_comp _ _ _ (perm_inv_left T g₂) (perm_inv_right T g₂) (perm_inj T g₁) t.deg
  rw [hsign]
  push_cast
  congr 2
  have hp : ∀ j, T.perm (g₁ * g₂)⁻¹ j = T.perm g₂⁻¹ (T.perm g₁⁻¹ j) := fun j => by
    rw [mul_inv_rev, perm_mul]
  refine tuple_ext _ _ (funext fun j => by simp only [hp]) ?_
  intro j
  have key : ∀ i, (C.obj (t.deg i)).act (T.sub (g₁ * g₂) i) (t.vec i) =
      (C.obj (t.deg i)).act (T.sub g₁ (T.perm g₂ i)) ((C.obj (t.deg i)).act (T.sub g₂ i) (t.vec i)) := by
    intro i; rw [sub_mul]; exact (C.obj _).act_mul _ _ _
  simp only
  rw [key, hp, perm_inv_right]


theorem act_zero' {d : ℕ} (T : Transversal H d) (C : GChainComplex k (HSub H)) (m : ℕ) (g : G) :
    tensorIndAct T C m g 0 = 0 := rfl

theorem act_sum {d : ℕ} (T : Transversal H d) (C : GChainComplex k (HSub H)) (m : ℕ) (g : G)
    (l : List (TensorIndObj C d m)) :
    tensorIndAct T C m g l.sum = (l.map (tensorIndAct T C m g)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.sum_cons, act_add', ih, List.map_cons, List.sum_cons]

theorem act_cast {G' : Type} [Group G'] (C : GChainComplex k G') {n₁ n₂ : ℕ} (h : n₁ = n₂) (g : G')
    (x : (C.obj n₁).carrier) :
    (C.obj n₂).act g (castObj C h x) = castObj C h ((C.obj n₁).act g x) := by
  subst h; rfl

theorem act_dterm {d m : ℕ} (T : Transversal H d) (C : GChainComplex k (HSub H)) (g : G)
    (t : TensorTuple C d (m + 1)) (h1) (i : Fin d) :
    ((koszulSign (T.perm g) t.deg : ℤ) : k) • dterm C ⟨fun j => t.deg (T.perm g⁻¹ j), h1,
          fun j => (C.obj (t.deg (T.perm g⁻¹ j))).act (T.sub g (T.perm g⁻¹ j)) (t.vec (T.perm g⁻¹ j))⟩
        (T.perm g i) = tensorIndAct T C m g (dterm C t i) := by
  rcases h : t.deg i with _ | n
  · have h' : t.deg (T.perm g⁻¹ (T.perm g i)) = 0 := by rw [perm_inv_left, h]
    rw [dterm_zero C t i h, act_zero', dterm_zero C _ (T.perm g i) h', smul_zero]
  · have h' : t.deg (T.perm g⁻¹ (T.perm g i)) = n + 1 := by rw [perm_inv_left, h]
    rw [dterm_succ C t i n h, dterm_succ C _ (T.perm g i) n h', act_smul']
    obtain ⟨h3, e3⟩ := act_pure T C m g ⟨fun j => if j = i then n else t.deg j, hdec' t.deg n t.sum_eq i h, fun j =>
      if hj : j = i then
        castObj C (show n = (if j = i then n else t.deg j) by simp [hj])
          ((C.d n).toFun (castObj C (show t.deg j = n + 1 by rw [hj, h]) (t.vec j)))
      else
        castObj C (show t.deg j = (if j = i then n else t.deg j) by simp [hj]) (t.vec j)⟩
    rw [e3, smul_smul, smul_smul]
    have hs := diff_sign (T.perm g) (T.perm g⁻¹) (perm_inv_left T g) (perm_inv_right T g) t.deg i n h
    have hs' : ((koszulSign (T.perm g) t.deg : ℤ) : k) *
        ((degSign (prefixDegSum (fun j => t.deg (T.perm g⁻¹ j)) (T.perm g i)) : ℤ) : k) =
        ((degSign (prefixDegSum t.deg i) : ℤ) : k) *
        ((koszulSign (T.perm g) (fun j => if j = i then n else t.deg j) : ℤ) : k) := by
      rw [← Int.cast_mul, hs, Int.cast_mul]
    rw [hs']
    congr 2
    have hiff : ∀ j, (j = T.perm g i) ↔ (T.perm g⁻¹ j = i) := fun j =>
      ⟨fun h => by rw [h, perm_inv_left], fun h => by rw [← h, perm_inv_right]⟩
    refine tuple_ext _ _ (funext fun j => by
      show (if j = T.perm g i then n else t.deg (T.perm g⁻¹ j)) =
        (if T.perm g⁻¹ j = i then n else t.deg (T.perm g⁻¹ j))
      simp only [hiff]) ?_
    intro j
    simp only
    by_cases hj : T.perm g⁻¹ j = i
    · have hj' : j = T.perm g i := (hiff j).mpr hj
      rw [dif_pos hj', dif_pos hj, act_cast]
      refine (castObj_heq _ _ _).trans (HEq.trans ?_ (castObj_heq _ _ _).symm)
      apply heq_of_eq
      rw [← (C.d n).map_act, act_cast]
    · have hj' : ¬ j = T.perm g i := fun h => hj ((hiff j).mp h)
      rw [dif_neg hj', dif_neg hj, act_cast]
      exact (castObj_heq _ _ _).trans (castObj_heq _ _ _).symm

theorem act_diff' {d : ℕ} (T : Transversal H d) (C : GChainComplex k (HSub H)) (m : ℕ) (g : G)
    (x : TensorIndObj C d (m + 1)) :
    tensorIndDiff C m (tensorIndAct T C (m + 1) g x) = tensorIndAct T C m g (tensorIndDiff C m x) := by
  revert x
  refine lin_ext _ _ (fun x y => by rw [act_add', diff_add]) (fun r x => by rw [act_smul', diff_smul])
    (fun x y => by rw [diff_add, act_add']) (fun r x => by rw [diff_smul, act_smul']) ?_
  intro t
  obtain ⟨h1, e1⟩ := act_pure T C (m + 1) g t
  rw [e1, diff_smul, diff_pure, diff_pure, act_sum, List.map_map, ← Fin.sum_univ_def,
    ← Fin.sum_univ_def, Finset.smul_sum]
  let e : Fin d ≃ Fin d := ⟨T.perm g, T.perm g⁻¹, perm_inv_left T g, perm_inv_right T g⟩
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact act_dterm T C g t h1 i


def lowerDeg {d : ℕ} (a : Fin d → ℕ) (S : Finset (Fin d)) : Fin d → ℕ :=
  fun l => if l ∈ S then a l - 1 else a l

theorem lowerDeg_sum {d : ℕ} (a : Fin d → ℕ) (S : Finset (Fin d)) (hS : ∀ l ∈ S, 1 ≤ a l) :
    ((List.finRange d).map (lowerDeg a S)).sum + S.card = ((List.finRange d).map a).sum := by
  rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
  have : S.card = ∑ l, if l ∈ S then 1 else 0 := by
    rw [Finset.sum_boole]; simp
  rw [this, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold lowerDeg
  by_cases h : l ∈ S
  · have := hS l h; simp [h]; omega
  · simp [h]

def lowerTuple {d m m' : ℕ} {C : GChainComplex k (HSub H)} (t : TensorTuple C d m) (S : Finset (Fin d))
    (hS : ∀ l ∈ S, 1 ≤ t.deg l) (hsum : ((List.finRange d).map (lowerDeg t.deg S)).sum = m') :
    TensorTuple C d m' :=
  ⟨lowerDeg t.deg S, hsum, fun l =>
    if hl : l ∈ S then
      castObj C (show t.deg l - 1 = lowerDeg t.deg S l by simp [lowerDeg, hl])
        ((C.d (t.deg l - 1)).toFun (castObj C (show t.deg l = t.deg l - 1 + 1 by have := hS l hl; omega)
          (t.vec l)))
    else castObj C (show t.deg l = lowerDeg t.deg S l by simp [lowerDeg, hl]) (t.vec l)⟩

theorem lowerTuple_congr {d m m' : ℕ} {C : GChainComplex k (HSub H)} (t : TensorTuple C d m)
    (S S' : Finset (Fin d)) (e : S = S') (hS hsum hS' hsum') :
    (lowerTuple (m' := m') t S hS hsum) = lowerTuple t S' hS' hsum' := by
  subst e; rfl

theorem d_heq {G' : Type} [Group G'] (C : GChainComplex k G') {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (x₁ : (C.obj (n₁ + 1)).carrier) (x₂ : (C.obj (n₂ + 1)).carrier) (hx : HEq x₁ x₂) :
    HEq ((C.d n₁).toFun x₁) ((C.d n₂).toFun x₂) := by
  subst h; cases hx; rfl

theorem dterm_lower1 {d m : ℕ} (C : GChainComplex k (HSub H)) (t : TensorTuple C d (m + 1)) (i : Fin d)
    (n : ℕ) (h : t.deg i = n + 1) (hS hsum) :
    dterm C t i = ((degSign (prefixDegSum t.deg i) : ℤ) : k) • tensorPure (lowerTuple t {i} hS hsum) := by
  rw [dterm_succ C t i n h]
  congr 2
  refine tuple_ext _ _ (funext fun l => ?_) ?_
  · show (if l = i then n else t.deg l) = lowerDeg t.deg {i} l
    unfold lowerDeg
    by_cases hl : l = i
    · subst hl; simp [h]
    · simp [hl]
  · intro l
    show HEq (if hj : l = i then _ else _) (if hl : l ∈ ({i} : Finset (Fin d)) then _ else _)
    by_cases hl : l = i
    · have hl' : l ∈ ({i} : Finset (Fin d)) := by simp [hl]
      rw [dif_pos hl]; simp only [hl', ↓reduceDIte]
      refine (castObj_heq _ _ _).trans (HEq.trans ?_ (castObj_heq _ _ _).symm)
      apply d_heq C (by subst hl; omega)
      exact (castObj_heq _ _ _).trans (castObj_heq _ _ _).symm
    · have hl' : l ∉ ({i} : Finset (Fin d)) := by simp [hl]
      rw [dif_neg hl]; simp only [hl', ↓reduceDIte]
      exact (castObj_heq _ _ _).trans (castObj_heq _ _ _).symm


theorem pure_zero_comp {d m : ℕ} {C : GChainComplex k (HSub H)} (a : Fin d → ℕ)
    (ha : ((List.finRange d).map a).sum = m) (v : ∀ j : Fin d, (C.obj (a j)).carrier) (i : Fin d)
    (hv : v i = 0) : tensorPure (⟨a, ha, v⟩ : TensorTuple C d m) = 0 := by
  have e : v = depUpdate (M := fun n => (C.obj n).carrier) v i ((0 : k) • (0 : (C.obj (a i)).carrier)) := by
    rw [zero_smul, ← hv, depUpdate_self]
  rw [e, pure_upd_smul, zero_smul]

theorem castObj_castObj {G' : Type} [Group G'] (C : GChainComplex k G') {n₁ n₂ n₃ : ℕ} (h₁ : n₁ = n₂)
    (h₂ : n₂ = n₃) (x : (C.obj n₁).carrier) :
    castObj C h₂ (castObj C h₁ x) = castObj C (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

theorem dd_cast {G' : Type} [Group G'] (C : GChainComplex k G') (p q : ℕ) (e : p = q + 1)
    (y : (C.obj (p + 1)).carrier) :
    (C.d q).toFun (castObj C e ((C.d p).toFun y)) = 0 := by
  subst e; exact C.d_sq q y

theorem dd_cast2 {G' : Type} [Group G'] (C : GChainComplex k G') (p r q : ℕ) (e₂ : p = r) (e₁ : r = q + 1)
    (y : (C.obj (p + 1)).carrier) :
    (C.d q).toFun (castObj C e₁ (castObj C e₂ ((C.d p).toFun y))) = 0 := by
  subst e₂; subst e₁; exact C.d_sq _ y

theorem castObj_zero {G' : Type} [Group G'] (C : GChainComplex k G') {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    castObj C h (0 : (C.obj n₁).carrier) = 0 := by
  subst h; rfl

theorem dterm_lower_same {d m : ℕ} (C : GChainComplex k (HSub H)) (t : TensorTuple C d (m + 2)) (i : Fin d)
    (hS hsum) : dterm C (lowerTuple (m' := m + 1) t {i} hS hsum) i = 0 := by
  rcases h : (lowerTuple (m' := m + 1) t {i} hS hsum).deg i with _ | q
  · exact dterm_zero C _ i h
  · rw [dterm_succ C _ i q h]
    rw [pure_zero_comp _ _ _ i, smul_zero]
    simp only [↓reduceDIte]
    have hv : (lowerTuple (m' := m + 1) t {i} hS hsum).vec i =
        castObj C (show t.deg i - 1 = lowerDeg t.deg {i} i by simp [lowerDeg])
          ((C.d (t.deg i - 1)).toFun (castObj C (show t.deg i = t.deg i - 1 + 1 by
            have := hS i (by simp); omega) (t.vec i))) := by
      simp [lowerTuple]
    rw [hv]
    have key : ∀ (r : ℕ) (e₁ : r = q + 1) (x : (C.obj r).carrier),
        HEq x ((C.d (t.deg i - 1)).toFun (castObj C (show t.deg i = t.deg i - 1 + 1 by
            have := hS i (by simp); omega) (t.vec i))) →
        (C.d q).toFun (castObj C e₁ x) = 0 := by
      intro r e₁ x hx
      subst e₁
      have hq : t.deg i - 1 = q + 1 := by
        have := hS i (by simp)
        simp [lowerTuple, lowerDeg] at h; omega
      have : x = castObj C hq ((C.d (t.deg i - 1)).toFun (castObj C (show t.deg i = t.deg i - 1 + 1 by
            have := hS i (by simp); omega) (t.vec i))) :=
        eq_of_heq (hx.trans (castObj_heq _ _ _).symm)
      show (C.d q).toFun x = 0
      rw [this, dd_cast]
    exact (congrArg (castObj C _) (key _ _ _ (castObj_heq _ _ _))).trans (castObj_zero C _)


theorem dterm_lower_other {d m : ℕ} (C : GChainComplex k (HSub H)) (t : TensorTuple C d (m + 2))
    (i j : Fin d) (hij : i ≠ j) (q : ℕ) (hq : t.deg j = q + 1) (hS hsum hS2 hsum2) :
    dterm C (lowerTuple (m' := m + 1) t {i} hS hsum) j =
      ((degSign (prefixDegSum (lowerDeg t.deg {i}) j) : ℤ) : k) •
        tensorPure (lowerTuple (m' := m) t {i, j} hS2 hsum2) := by
  have hji : j ∉ ({i} : Finset (Fin d)) := by simp [Ne.symm hij]
  have h : (lowerTuple (m' := m + 1) t {i} hS hsum).deg j = q + 1 := by
    simp [lowerTuple, lowerDeg, Ne.symm hij, hq]
  rw [dterm_succ C _ j q h]
  congr 2
  refine tuple_ext _ _ (funext fun l => ?_) ?_
  · show (if l = j then q else lowerDeg t.deg {i} l) = lowerDeg t.deg {i, j} l
    unfold lowerDeg
    by_cases hl : l = j
    · subst hl; simp [hq, Ne.symm hij]
    · by_cases hli : l = i
      · subst hli; simp [hl]
      · simp [hl, hli]
  · intro l
    by_cases hl : l = j
    · subst hl
      have hl2 : l ∈ ({i, l} : Finset (Fin d)) := by simp
      simp only [↓reduceDIte]
      refine (castObj_heq _ _ _).trans ?_
      simp only [lowerTuple, hl2, hji, ↓reduceDIte]
      refine HEq.trans ?_ (castObj_heq _ _ _).symm
      apply d_heq C (by omega)
      exact (castObj_heq _ _ _).trans ((castObj_heq _ _ _).trans (castObj_heq _ _ _).symm)
    · simp only [hl, ↓reduceDIte]
      refine (castObj_heq _ _ _).trans ?_
      by_cases hli : l = i
      · subst hli
        have h1 : l ∈ ({l} : Finset (Fin d)) := by simp
        have h2 : l ∈ ({l, j} : Finset (Fin d)) := by simp
        simp only [lowerTuple, h1, h2, ↓reduceDIte]
        exact (castObj_heq _ _ _).trans (castObj_heq _ _ _).symm
      · have h1 : l ∉ ({i} : Finset (Fin d)) := by simp [hli]
        have h2 : l ∉ ({i, j} : Finset (Fin d)) := by simp [hli, hl]
        simp only [lowerTuple, h1, h2, ↓reduceDIte]
        exact (castObj_heq _ _ _).trans (castObj_heq _ _ _).symm


theorem antisym_sum_zero {d : ℕ} {M : Type} [AddCommGroup M] (X : Fin d → Fin d → M)
    (hd : ∀ i, X i i = 0) (ha : ∀ i j, X j i = -X i j) : ∑ i, ∑ j, X i j = 0 := by
  have h1 : ∀ i j, X i j = (if i < j then X i j else 0) + (if j < i then X i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst h; simp [hd]
    · simp [h, not_lt.mpr h.le]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then X i j else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : i < j
  · simp [h, ha i j]
  · simp [h]

theorem prefix_lower {d : ℕ} (a : Fin d → ℕ) (i j : Fin d) (hi : 1 ≤ a i) :
    prefixDegSum (lowerDeg a {i}) j + (if i < j then 1 else 0) = prefixDegSum a j := by
  rw [prefix_eq, prefix_eq]
  have : (if i < j then 1 else 0) = ∑ l : Fin d, if l < j then (if l = i then 1 else 0) else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases h : i < j <;> simp [h]
    · intro b _ hb; simp [hb]
    · simp
  rw [this, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold lowerDeg
  by_cases hl : l < j
  · by_cases hli : l = i
    · subst hli; simp [hl]; omega
    · simp [hl, hli]
  · simp [hl]

theorem dd_sign {d : ℕ} (a : Fin d → ℕ) (i j : Fin d) (hij : i ≠ j) (hi : 1 ≤ a i) (hj : 1 ≤ a j) :
    degSign (prefixDegSum a j) * degSign (prefixDegSum (lowerDeg a {j}) i) =
      -(degSign (prefixDegSum a i) * degSign (prefixDegSum (lowerDeg a {i}) j)) := by
  have e1 := prefix_lower a i j hi
  have e2 := prefix_lower a j i hj
  rw [degSign_eq, degSign_eq, degSign_eq, degSign_eq, ← pow_add, ← pow_add]
  rw [show -((-1 : ℤ) ^ (prefixDegSum a i + prefixDegSum (lowerDeg a {i}) j)) =
    (-1) ^ (prefixDegSum a i + prefixDegSum (lowerDeg a {i}) j + 1) by rw [pow_succ]; ring]
  apply neg_one_pow_congr
  rw [ZMod.natCast_eq_natCast_iff']
  rcases lt_or_gt_of_ne hij with h | h
  · simp [h, not_lt.mpr h.le] at e1 e2; omega
  · simp [h, not_lt.mpr h.le] at e1 e2; omega

theorem diff_sum {d m : ℕ} (C : GChainComplex k (HSub H)) (l : List (TensorIndObj C d (m + 1))) :
    tensorIndDiff C m l.sum = (l.map (tensorIndDiff C m)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.sum_cons, diff_add, ih, List.map_cons, List.sum_cons]

theorem card_pair {d : ℕ} (i j : Fin d) (h : i ≠ j) : ({i, j} : Finset (Fin d)).card = 2 := by
  rw [Finset.card_pair h]


theorem pairS {d : ℕ} (a : Fin d → ℕ) (i j : Fin d) (h : 1 ≤ a i ∧ 1 ≤ a j ∧ i ≠ j) :
    ∀ l ∈ ({i, j} : Finset (Fin d)), 1 ≤ a l := by
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with hl | hl <;> subst hl
  · exact h.1
  · exact h.2.1

theorem pairSum {d m : ℕ} (a : Fin d → ℕ) (ha : ((List.finRange d).map a).sum = m + 2) (i j : Fin d)
    (h : 1 ≤ a i ∧ 1 ≤ a j ∧ i ≠ j) :
    ((List.finRange d).map (lowerDeg a {i, j})).sum = m := by
  have := lowerDeg_sum a {i, j} (pairS a i j h)
  rw [card_pair i j h.2.2] at this
  omega

theorem oneS {d : ℕ} (a : Fin d → ℕ) (i : Fin d) (h : 1 ≤ a i) :
    ∀ l ∈ ({i} : Finset (Fin d)), 1 ≤ a l := by
  intro l hl
  rw [Finset.mem_singleton] at hl
  subst hl; exact h

theorem oneSum {d m : ℕ} (a : Fin d → ℕ) (ha : ((List.finRange d).map a).sum = m + 1) (i : Fin d)
    (h : 1 ≤ a i) : ((List.finRange d).map (lowerDeg a {i})).sum = m := by
  have := lowerDeg_sum a {i} (oneS a i h)
  rw [Finset.card_singleton] at this
  omega

/-- The double-differential term. -/
def ddX {d m : ℕ} (C : GChainComplex k (HSub H)) (t : TensorTuple C d (m + 2)) (i j : Fin d) :
    TensorIndObj C d m :=
  if h : 1 ≤ t.deg i ∧ 1 ≤ t.deg j ∧ i ≠ j then
    (((degSign (prefixDegSum t.deg i) * degSign (prefixDegSum (lowerDeg t.deg {i}) j) : ℤ) : k)) •
      tensorPure (lowerTuple (m' := m) t {i, j} (pairS t.deg i j h) (pairSum t.deg t.sum_eq i j h))
  else 0

theorem ddX_anti {d m : ℕ} (C : GChainComplex k (HSub H)) (t : TensorTuple C d (m + 2)) (i j : Fin d) :
    ddX C t j i = -ddX C t i j := by
  unfold ddX
  by_cases h : 1 ≤ t.deg i ∧ 1 ≤ t.deg j ∧ i ≠ j
  · have h' : 1 ≤ t.deg j ∧ 1 ≤ t.deg i ∧ j ≠ i := ⟨h.2.1, h.1, Ne.symm h.2.2⟩
    rw [dif_pos h', dif_pos h, dd_sign t.deg i j h.2.2 h.1 h.2.1,
      lowerTuple_congr t {j, i} {i, j} (Finset.pair_comm j i)]
    rw [Int.cast_neg, neg_smul]
  · have h' : ¬ (1 ≤ t.deg j ∧ 1 ≤ t.deg i ∧ j ≠ i) := fun h' => h ⟨h'.2.1, h'.1, Ne.symm h'.2.2⟩
    rw [dif_neg h', dif_neg h, neg_zero]

theorem diff_dterm_eq {d m : ℕ} (C : GChainComplex k (HSub H)) (t : TensorTuple C d (m + 2)) (i : Fin d) :
    tensorIndDiff C m (dterm C t i) = ∑ j, ddX C t i j := by
  rcases h : t.deg i with _ | n
  · rw [dterm_zero C t i h]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold ddX
    rw [dif_neg (by omega)]
  · have hi : 1 ≤ t.deg i := by omega
    rw [dterm_lower1 C t i n h (oneS t.deg i hi) (oneSum t.deg t.sum_eq i hi), diff_smul, diff_pure,
      ← Fin.sum_univ_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      rw [dterm_lower_same, smul_zero]
      unfold ddX
      rw [dif_neg (by simp)]
    · rcases hq : t.deg j with _ | q
      · have h0 : (lowerTuple (m' := m + 1) t {i} (oneS t.deg i hi)
            (oneSum t.deg t.sum_eq i hi)).deg j = 0 := by
          simp [lowerTuple, lowerDeg, hji, hq]
        rw [dterm_zero C _ j h0, smul_zero]
        unfold ddX
        rw [dif_neg (by omega)]
      · have hh : 1 ≤ t.deg i ∧ 1 ≤ t.deg j ∧ i ≠ j := ⟨hi, by omega, Ne.symm hji⟩
        rw [dterm_lower_other C t i j (Ne.symm hji) q hq _ _ (pairS t.deg i j hh)
          (pairSum t.deg t.sum_eq i j hh), smul_smul]
        unfold ddX
        rw [dif_pos hh, Int.cast_mul]

theorem diff_diff' {d : ℕ} (C : GChainComplex k (HSub H)) (m : ℕ) (x : TensorIndObj C d (m + 2)) :
    tensorIndDiff (d := d) C m (tensorIndDiff (d := d) C (m + 1) x) = 0 := by
  revert x
  refine lin_ext _ (fun _ => 0) (fun x y => by rw [diff_add, diff_add])
    (fun r x => by rw [diff_smul, diff_smul]) (fun x y => by simp) (fun r x => by simp) ?_
  intro t
  rw [diff_pure, diff_sum, List.map_map, ← Fin.sum_univ_def]
  simp only [Function.comp_apply, diff_dterm_eq]
  refine antisym_sum_zero _ (fun i => ?_) (fun i j => ddX_anti C t i j)
  unfold ddX
  rw [dif_neg (by simp)]


theorem part1 : ∀ (k : Type) [CommRing k] (G : Type) [Group G] (H : SubgroupPred G) (d : ℕ)
      (T : Transversal H d) (C : GChainComplex k (HSub H)),
      (∀ m x, tensorIndAct T C m 1 x = x) ∧
      (∀ m g₁ g₂ x, tensorIndAct T C m (g₁ * g₂) x =
        tensorIndAct T C m g₁ (tensorIndAct T C m g₂ x)) ∧
      (∀ m g x y, tensorIndAct T C m g (x + y) =
        tensorIndAct T C m g x + tensorIndAct T C m g y) ∧
      (∀ m g (r : k) x, tensorIndAct T C m g (r • x) = r • tensorIndAct T C m g x) ∧
      (∀ m g x, tensorIndDiff C m (tensorIndAct T C (m + 1) g x) =
        tensorIndAct T C m g (tensorIndDiff C m x)) ∧
      (∀ m (x : TensorIndObj C d (m + 2)), tensorIndDiff (d := d) C m (tensorIndDiff (d := d) C (m + 1) x) = 0) ∧
      (∀ (D : GChainComplex k (HSub H)) (φ : GChainMap C D) (m : ℕ),
        (∀ g x, tensorIndMap (d := d) φ m (tensorIndAct T C m g x) =
          tensorIndAct T D m g (tensorIndMap (d := d) φ m x)) ∧
        (∀ x, tensorIndDiff D m (tensorIndMap (d := d) φ (m + 1) x) =
          tensorIndMap (d := d) φ m (tensorIndDiff C m x)) ∧
        (∀ (c : k) x, tensorIndMap (d := d) (φ.smul c) m x =
          (c ^ d) • tensorIndMap (d := d) φ m x)) ∧
      (∀ (D E : GChainComplex k (HSub H)) (φ : GChainMap D E) (ψ : GChainMap C D) (m : ℕ) x,
        tensorIndMap (d := d) (φ.comp ψ) m x =
          tensorIndMap (d := d) φ m (tensorIndMap (d := d) ψ m x)) ∧
      (∀ m x, tensorIndMap (d := d) (GChainMap.id C) m x = x) := by
  intro k _ G _ H d T C
  exact ⟨fun m x => act_one' T C m x, fun m g₁ g₂ x => act_mul' T C m g₁ g₂ x,
    fun m g x y => act_add' T C m g x y, fun m g r x => act_smul' T C m g r x,
    fun m g x => act_diff' T C m g x, fun m x => diff_diff' C m x,
    fun D φ m => ⟨fun g x => tmap_act T φ m g x, fun x => tmap_diff φ m x,
      fun c x => tmap_smul_map φ m c x⟩,
    fun D E φ ψ m x => tmap_comp φ ψ m x, fun m x => tmap_id m x⟩


theorem ctp_add {d n : ℕ} {P : GChainComplex k (HSub H)} (α : GLinearMap (P.obj n) (TrivialGMod k (HSub H)))
    (x y : TensorIndObj P d (n * d)) :
    cocycleTensorPow α (x + y) = cocycleTensorPow α x + cocycleTensorPow α y := by
  induction x using Quot.ind; induction y using Quot.ind; rfl

theorem ctp_smul {d n : ℕ} {P : GChainComplex k (HSub H)} (α : GLinearMap (P.obj n) (TrivialGMod k (HSub H)))
    (r : k) (x : TensorIndObj P d (n * d)) :
    cocycleTensorPow α (r • x) = r • cocycleTensorPow α x := by
  induction x using Quot.ind; rfl

theorem ctp_pure {d n : ℕ} {P : GChainComplex k (HSub H)} (α : GLinearMap (P.obj n) (TrivialGMod k (HSub H)))
    (t : TensorTuple P d (n * d)) :
    cocycleTensorPow α (tensorPure t) = if h : ∀ i : Fin d, t.deg i = n then
        ((List.finRange d).map fun i => (show k from α.toFun (castObj P (h i) (t.vec i)))).prod
      else 0 := rfl

theorem ctp_scale {d n : ℕ} {P : GChainComplex k (HSub H)} (α : GLinearMap (P.obj n) (TrivialGMod k (HSub H)))
    (c : k) (x : TensorIndObj P d (n * d)) :
    cocycleTensorPow (α.smul c) x = c ^ d • cocycleTensorPow α x := by
  revert x
  refine lin_ext _ _ (fun x y => ctp_add _ x y) (fun r x => ctp_smul _ r x)
    (fun x y => by rw [ctp_add, smul_add]) (fun r x => by rw [ctp_smul, smul_comm]) ?_
  intro t
  rw [ctp_pure, ctp_pure]
  split_ifs with h
  · change ((List.finRange d).map fun i => c * (show k from α.toFun (castObj P (h i) (t.vec i)))).prod = _
    rw [List.prod_map_mul]
    simp
  · exact (smul_zero _).symm

theorem norm_homog {d n : ℕ} {T : Transversal H d} {P : GChainComplex k (HSub H)}
    {Q : GChainComplex k G} {augP : GLinearMap (P.obj 0) (TrivialGMod k (HSub H))}
    {augQ : GLinearMap (Q.obj 0) (TrivialGMod k G)}
    (Φ : ComparisonLift T P Q augP augQ) (α : Cocycle P (TrivialGMod k (HSub H)) n) (c : k) (x) :
    evensNormFun Φ (α.smul c) x = (c ^ d) • evensNormFun Φ α x :=
  ctp_scale α.map c _


theorem sum_zero_each {d : ℕ} (a : Fin d → ℕ) (ha : ((List.finRange d).map a).sum = 0) (i : Fin d) :
    a i = 0 := by
  rw [← Fin.sum_univ_def] at ha
  exact (Finset.sum_eq_zero_iff.mp ha) i (Finset.mem_univ _)

theorem aug_pure {d : ℕ} {P : GChainComplex k (HSub H)} (aug : GLinearMap (P.obj 0) (TrivialGMod k (HSub H)))
    (t : TensorTuple P d 0) :
    tensorIndAug aug (tensorPure t) =
      ((List.finRange d).map fun i =>
        (show k from aug.toFun (castObj P (sum_zero_each t.deg t.sum_eq i) (t.vec i)))).prod := rfl

theorem aug_add {d : ℕ} {P : GChainComplex k (HSub H)} (aug : GLinearMap (P.obj 0) (TrivialGMod k (HSub H)))
    (x y : TensorIndObj P d 0) : tensorIndAug aug (x + y) = tensorIndAug aug x + tensorIndAug aug y := by
  induction x using Quot.ind; induction y using Quot.ind; rfl

theorem aug_smul {d : ℕ} {P : GChainComplex k (HSub H)} (aug : GLinearMap (P.obj 0) (TrivialGMod k (HSub H)))
    (r : k) (x : TensorIndObj P d 0) : tensorIndAug aug (r • x) = r • tensorIndAug aug x := by
  induction x using Quot.ind; rfl

/-- Transport between tensor degrees. -/
def castT {d : ℕ} {P : GChainComplex k (HSub H)} {m₁ m₂ : ℕ} (h : m₁ = m₂) (z : TensorIndObj P d m₁) :
    TensorIndObj P d m₂ := h ▸ z

theorem castT_add {d : ℕ} {P : GChainComplex k (HSub H)} {m₁ m₂ : ℕ} (h : m₁ = m₂) (x y : TensorIndObj P d m₁) :
    castT h (x + y) = castT h x + castT h y := by subst h; rfl

theorem castT_smul {d : ℕ} {P : GChainComplex k (HSub H)} {m₁ m₂ : ℕ} (h : m₁ = m₂) (r : k)
    (x : TensorIndObj P d m₁) : castT h (r • x) = r • castT h x := by subst h; rfl

theorem castT_pure {d : ℕ} {P : GChainComplex k (HSub H)} {m₁ m₂ : ℕ} (h : m₁ = m₂) (t : TensorTuple P d m₁) :
    castT h (tensorPure t) = tensorPure ⟨t.deg, t.sum_eq.trans h, t.vec⟩ := by subst h; rfl

theorem lift_cast {d : ℕ} {T : Transversal H d} {P : GChainComplex k (HSub H)}
    {Q : GChainComplex k G} {augP : GLinearMap (P.obj 0) (TrivialGMod k (HSub H))}
    {augQ : GLinearMap (Q.obj 0) (TrivialGMod k G)}
    (Φ : ComparisonLift T P Q augP augQ) {m : ℕ} (h : 0 = m) (x : (Q.obj 0).carrier) :
    Φ.toFun m (castObj Q h x) = castT h (Φ.toFun 0 x) := by subst h; rfl

theorem norm_deg0 {d : ℕ} {T : Transversal H d} {P : GChainComplex k (HSub H)}
    {Q : GChainComplex k G} {augP : GLinearMap (P.obj 0) (TrivialGMod k (HSub H))}
    {augQ : GLinearMap (Q.obj 0) (TrivialGMod k G)}
    (Φ : ComparisonLift T P Q augP augQ) (c : k) (α : Cocycle P (TrivialGMod k (HSub H)) 0)
    (hα : ∀ x, α.map.toFun x = c • augP.toFun x) (x : (Q.obj 0).carrier) :
    evensNormFun Φ α (castObj Q (Nat.zero_mul d).symm x) = (c ^ d) • augQ.toFun x := by
  unfold evensNormFun
  rw [lift_cast, ← Φ.lifts_aug]
  generalize Φ.toFun 0 x = z
  revert z
  refine lin_ext _ (fun z => (c ^ d) • (show k from tensorIndAug augP z))
    (fun x y => by rw [castT_add, ctp_add]) (fun r x => by rw [castT_smul, ctp_smul])
    (fun x y => by simp only [aug_add, smul_add]) (fun r x => by
      simp only [aug_smul]; rw [smul_comm]) ?_
  intro t
  rw [castT_pure, ctp_pure, dif_pos (fun i => sum_zero_each t.deg t.sum_eq i)]
  simp only
  rw [aug_pure]
  change _ = c ^ d * _
  have : ∀ i, (show k from α.map.toFun (castObj P (sum_zero_each t.deg t.sum_eq i) (t.vec i))) =
      c * (show k from augP.toFun (castObj P (sum_zero_each t.deg t.sum_eq i) (t.vec i))) :=
    fun i => hα _
  simp only [this]
  have e := List.prod_map_mul (l := List.finRange d) (f := fun _ => c)
    (g := fun i => (show k from augP.toFun (castObj P (sum_zero_each t.deg t.sum_eq i) (t.vec i))))
  rw [List.map_const', List.prod_replicate, List.length_finRange] at e
  exact e



theorem alpha2_cob :
    CohomRel (alphaC2.add alphaC2) (Cocycle.zero resC2 (TrivialGMod ℤ (HSub subC2)) 2) := by
  refine ⟨augC2, fun f => ?_⟩
  show (f ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩ + f ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ +
      (f ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩ + f ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩)) + -(0 : ℤ) =
    (f (⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ * ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩) +
        f ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩) +
      (f (⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ * ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩) +
        f ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩)
  have h1 : (⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ : HSub subC2) * ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩ =
      ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ := rfl
  have h2 : (⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ : HSub subC2) * ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ =
      ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩ := rfl
  rw [h1, h2]; ring


theorem deg0_nonadd (Φ : ComparisonLift transC2C4 resC2 resC4 augC2 augC4)
    (norm2 norm1 : Cocycle resC4 (DetSignGMod transC2C4 0) 0)
    (h2 : ∀ x, norm2.map.toFun x = evensNormFun Φ (deg0CocycleC2 2) x)
    (h1 : ∀ x, norm1.map.toFun x = evensNormFun Φ (deg0CocycleC2 1) x) :
    ¬ CohomRel norm2 (norm1.add norm1) := by
  intro hc
  let δ : (resC4.obj 0).carrier := (fun y : C4 => if y = 1 then (1 : ℤ) else 0 : C4 → ℤ)
  have hc' := hc δ
  have e2 := norm_deg0 Φ 2 (deg0CocycleC2 2) (fun x => rfl) δ
  have e1 := norm_deg0 Φ 1 (deg0CocycleC2 1) (fun x => rfl) δ
  have ha : augC4.toFun δ = (1 : ℤ) := rfl
  have hx : castObj resC4 (Nat.zero_mul 2).symm δ = δ := rfl
  rw [hx] at e2 e1
  change norm2.map.toFun δ + -(norm1.map.toFun δ + norm1.map.toFun δ) = 0 at hc'
  rw [h2, h1, e2, e1] at hc'
  rw [ha] at hc'
  exact absurd hc' (by decide : ¬ ((2 : ℤ) ^ 2 • (1 : ℤ) + -((1 : ℤ) ^ 2 • (1 : ℤ) + (1 : ℤ) ^ 2 • (1 : ℤ)) = 0))


theorem ctp_dterm {d n : ℕ} {P : GChainComplex k (HSub H)} (α : Cocycle P (TrivialGMod k (HSub H)) n)
    (t : TensorTuple P d (n * d + 1)) (i : Fin d) : cocycleTensorPow α.map (dterm P t i) = 0 := by
  rcases h : t.deg i with _ | q
  · rw [dterm_zero P t i h]; rfl
  · rw [dterm_succ P t i q h, ctp_smul, ctp_pure]
    split_ifs with hall
    · have hq : q = n := by have := hall i; simpa using this
      subst hq
      have hz : (show k from α.map.toFun (castObj P (hall i) (if hj : i = i then
          castObj P (show q = (if i = i then q else t.deg i) by simp)
            ((P.d q).toFun (castObj P (show t.deg i = q + 1 by rw [h]) (t.vec i)))
          else castObj P (show t.deg i = (if i = i then q else t.deg i) by exact absurd rfl hj) (t.vec i)))) = 0 := by
        rw [dif_pos rfl, castObj_castObj]
        exact α.is_cocycle _
      rw [List.prod_eq_zero, smul_zero]
      rw [List.mem_map]
      exact ⟨i, List.mem_finRange i, hz⟩
    · exact smul_zero _

theorem ctp_diff {d n : ℕ} {P : GChainComplex k (HSub H)} (α : Cocycle P (TrivialGMod k (HSub H)) n)
    (z : TensorIndObj P d (n * d + 1)) : cocycleTensorPow α.map (tensorIndDiff P (n * d) z) = 0 := by
  revert z
  refine lin_ext _ (fun _ => 0) (fun x y => by rw [diff_add, ctp_add])
    (fun r x => by rw [diff_smul, ctp_smul]) (fun x y => by simp) (fun r x => by simp) ?_
  intro t
  rw [diff_pure]
  generalize List.finRange d = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, ctp_add, ih, ctp_dterm]
    simp


theorem koszul_const {d : ℕ} (σ : Fin d → Fin d) (n : ℕ) :
    koszulSign σ (fun _ => n) = permSign σ ^ n := by
  unfold permSign
  rw [koszul_eq, koszul_eq, ← pow_mul]
  apply neg_one_pow_congr
  have hK : KE σ (fun _ => n) = n * n * KE σ (fun _ => 1) := by
    unfold KE
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hK]
  push_cast
  generalize (n : ZMod 2) = x
  generalize ((KE σ fun _ => 1 : ℕ) : ZMod 2) = y
  revert x y; decide

/-- Evaluation of a linear form valued in a trivial module. -/
def ev' {n : ℕ} {P : GChainComplex k (HSub H)} (α : GLinearMap (P.obj n) (TrivialGMod k (HSub H)))
    (x : (P.obj n).carrier) : k := α.toFun x

theorem list_prod_perm {d : ℕ} (f : Fin d → k) (e : Fin d ≃ Fin d) :
    ((List.finRange d).map fun i => f (e i)).prod = ((List.finRange d).map f).prod := by
  rw [← Fin.prod_univ_def, ← Fin.prod_univ_def]
  exact Equiv.prod_comp e f

theorem ctp_act {d n : ℕ} (T : Transversal H d) {P : GChainComplex k (HSub H)}
    (α : GLinearMap (P.obj n) (TrivialGMod k (HSub H))) (g : G) (y : TensorIndObj P d (n * d)) :
    cocycleTensorPow α (tensorIndAct T P (n * d) g y) =
      ((permSign (T.perm g) ^ n : ℤ) : k) * cocycleTensorPow α y := by
  revert y
  refine lin_ext _ _ (fun x y => by rw [act_add', ctp_add])
    (fun r x => by rw [act_smul', ctp_smul]) (fun x y => by rw [ctp_add, mul_add])
    (fun r x => by rw [ctp_smul, smul_eq_mul, smul_eq_mul]; ring) ?_
  intro t
  obtain ⟨h1, e1⟩ := act_pure T P (n * d) g t
  rw [e1, ctp_smul, ctp_pure, ctp_pure]
  by_cases hall : ∀ i, t.deg i = n
  · have hall' : ∀ j, t.deg (T.perm g⁻¹ j) = n := fun j => hall _
    rw [dif_pos hall, dif_pos hall']
    have ha : t.deg = fun _ => n := funext hall
    have hk : koszulSign (T.perm g) t.deg = permSign (T.perm g) ^ n := by
      rw [ha, koszul_const]
    rw [hk, smul_eq_mul]
    congr 1
    have hinv : ∀ j, ev' α (castObj P (hall' j)
        ((P.obj (t.deg (T.perm g⁻¹ j))).act (T.sub g (T.perm g⁻¹ j)) (t.vec (T.perm g⁻¹ j)))) =
        ev' α (castObj P (hall (T.perm g⁻¹ j)) (t.vec (T.perm g⁻¹ j))) := by
      intro j
      unfold ev'
      rw [← act_cast]
      exact α.map_act _ _
    change ((List.finRange d).map fun j => ev' α (castObj P (hall' j)
        ((P.obj (t.deg (T.perm g⁻¹ j))).act (T.sub g (T.perm g⁻¹ j)) (t.vec (T.perm g⁻¹ j))))).prod =
      ((List.finRange d).map fun i => ev' α (castObj P (hall i) (t.vec i))).prod
    simp only [hinv]
    let e : Fin d ≃ Fin d := ⟨T.perm g⁻¹, T.perm g, perm_inv_right T g, perm_inv_left T g⟩
    exact list_prod_perm (fun i => ev' α (castObj P (hall i) (t.vec i))) e
  · have hall' : ¬ ∀ j, t.deg (T.perm g⁻¹ j) = n := fun h => hall fun i => by
      have := h (T.perm g i); rwa [perm_inv_left] at this
    rw [dif_neg hall, dif_neg hall']
    simp


/-- The Evens norm cocycle. -/
def normCocycle {d n : ℕ} {T : Transversal H d} {P : GChainComplex k (HSub H)}
    {Q : GChainComplex k G} {augP : GLinearMap (P.obj 0) (TrivialGMod k (HSub H))}
    {augQ : GLinearMap (Q.obj 0) (TrivialGMod k G)}
    (Φ : ComparisonLift T P Q augP augQ) (α : Cocycle P (TrivialGMod k (HSub H)) n) :
    Cocycle Q (DetSignGMod T n) (n * d) where
  map :=
    { toFun := evensNormFun Φ α
      map_add := fun x y => by
        unfold evensNormFun; rw [Φ.map_add, ctp_add]; rfl
      map_smul := fun r x => by
        unfold evensNormFun; rw [Φ.map_smul, ctp_smul]; rfl
      map_act := fun g x => by
        unfold evensNormFun; rw [Φ.map_act, ctp_act]; rfl }
  is_cocycle := fun x => by
    change cocycleTensorPow α.map (Φ.toFun (n * d) ((Q.d (n * d)).toFun x)) = 0
    rw [← Φ.comm, ctp_diff]

theorem normCocycle_spec {d n : ℕ} {T : Transversal H d} {P : GChainComplex k (HSub H)}
    {Q : GChainComplex k G} {augP : GLinearMap (P.obj 0) (TrivialGMod k (HSub H))}
    {augQ : GLinearMap (Q.obj 0) (TrivialGMod k G)}
    (Φ : ComparisonLift T P Q augP augQ) (α : Cocycle P (TrivialGMod k (HSub H)) n) (x) :
    (normCocycle Φ α).map.toFun x = evensNormFun Φ α x := rfl


theorem tneg_eq {d m : ℕ} {P : GChainComplex k (HSub H)} (y : TensorIndObj P d m) : -y = (-1 : k) • y := by
  induction y using Quot.ind; rfl

/-- Homotopic comparison lifts give cohomologous norms (general form). -/
theorem cob_of_htpy {d n : ℕ} {T : Transversal H d} {P : GChainComplex k (HSub H)}
    {Q : GChainComplex k G} {augP : GLinearMap (P.obj 0) (TrivialGMod k (HSub H))}
    {augQ : GLinearMap (Q.obj 0) (TrivialGMod k G)}
    (Φ Φ' : ComparisonLift T P Q augP augQ)
    (hh : ∀ m, (Q.obj m).carrier → TensorIndObj P d (m + 1))
    (hadd : ∀ m x y, hh m (x + y) = hh m x + hh m y)
    (hsmul : ∀ m (r : k) x, hh m (r • x) = r • hh m x)
    (hact : ∀ m g x, hh m ((Q.obj m).act g x) = tensorIndAct T P (m + 1) g (hh m x))
    (h0 : ∀ x, Φ.toFun 0 x - Φ'.toFun 0 x = tensorIndDiff P 0 (hh 0 x))
    (hs : ∀ m x, Φ.toFun (m + 1) x - Φ'.toFun (m + 1) x =
      tensorIndDiff P (m + 1) (hh (m + 1) x) + hh m ((Q.d m).toFun x)) :
    ∀ (m : ℕ) (F : TensorIndObj P d m → k)
      (Fadd : ∀ x y, F (x + y) = F x + F y) (Fsmul : ∀ (r : k) x, F (r • x) = r * F x)
      (Fact : ∀ g y, F (tensorIndAct T P m g y) = ((permSign (T.perm g) ^ n : ℤ) : k) * F y)
      (Fd : ∀ z : TensorIndObj P d (m + 1), F (tensorIndDiff P m z) = 0)
      (Fd0 : ∀ (m' : ℕ) (e : m = m' + 1) (z : TensorIndObj P d (m' + 2)),
        F (castT e.symm (tensorIndDiff P (m' + 1) z)) = 0)
      (N N' : GLinearMap (Q.obj m) (DetSignGMod (k := k) T n)),
      (∀ x, N.toFun x = F (Φ.toFun m x)) → (∀ x, N'.toFun x = F (Φ'.toFun m x)) →
      IsCoboundary (N.sub N') := by
  have Fsub : ∀ (m : ℕ) (F : TensorIndObj P d m → k), (∀ x y, F (x + y) = F x + F y) →
      (∀ (r : k) x, F (r • x) = r * F x) → ∀ x y, F (x - y) = F x - F y := by
    intro m F Fa Fs x y
    rw [sub_eq_add_neg, Fa, tneg_eq, Fs]; ring
  intro m
  cases m with
  | zero =>
    intro F Fa Fs _ Fd _ N N' hN hN' x
    change N.toFun x + -N'.toFun x = 0
    change (show k from N.toFun x) + -(show k from N'.toFun x) = 0
    rw [hN, hN', ← sub_eq_add_neg, ← Fsub 0 F Fa Fs, h0, Fd]
  | succ m =>
    intro F Fa Fs Fact _ Fd0 N N' hN hN'
    refine ⟨{ toFun := fun x => F (castT rfl (hh m x))
              map_add := fun x y => by simp only [hadd, castT_add, Fa]; rfl
              map_smul := fun r x => by simp only [hsmul, castT_smul, Fs]; rfl
              map_act := fun g x => by
                simp only [hact]
                exact Fact g _ }, fun x => ?_⟩
    change (show k from N.toFun x) + -(show k from N'.toFun x) = F (castT rfl (hh m ((Q.d m).toFun x)))
    rw [hN, hN', ← sub_eq_add_neg, ← Fsub _ F Fa Fs, hs, Fa]
    have := Fd0 m rfl (hh (m + 1) x)
    simp only [castT] at this
    rw [this, zero_add]
    rfl

end OMA.H117070

namespace OMA.H117070

variable {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}

/-- A degree-wise `k`-linear family between complexes. -/
structure KMap (C D : GChainComplex k (HSub H)) where
  f : ∀ n, (C.obj n).carrier → (D.obj n).carrier
  add : ∀ n x y, f n (x + y) = f n x + f n y
  smul : ∀ n (r : k) x, f n (r • x) = r • f n x

/-- A degree-raising `k`-linear family. -/
structure KHtp (C D : GChainComplex k (HSub H)) where
  f : ∀ n, (C.obj n).carrier → (D.obj (n + 1)).carrier
  add : ∀ n x y, f n (x + y) = f n x + f n y
  smul : ∀ n (r : k) x, f n (r • x) = r • f n x

/-- A slotwise operator on tensor objects. -/
structure SlotOp (C D : GChainComplex k (HSub H)) (d m m' : ℕ) where
  nd : (Fin d → ℕ) → Fin d → ℕ
  nd_sum : ∀ a : Fin d → ℕ, ((List.finRange d).map a).sum = m →
    ((List.finRange d).map (nd a)).sum = m'
  g : ∀ (a : Fin d → ℕ) (j : Fin d), (C.obj (a j)).carrier → (D.obj (nd a j)).carrier
  g_add : ∀ a j x y, g a j (x + y) = g a j x + g a j y
  g_smul : ∀ a j (r : k) x, g a j (r • x) = r • g a j x
  c : (Fin d → ℕ) → k

theorem slot_upd {C D : GChainComplex k (HSub H)} {d m m' : ℕ} (P : SlotOp C D d m m')
    (a : Fin d → ℕ) (v : ∀ j : Fin d, (C.obj (a j)).carrier) (i : Fin d) (u : (C.obj (a i)).carrier) :
    (fun j => P.g a j (depUpdate (M := fun n => (C.obj n).carrier) v i u j)) =
      depUpdate (M := fun n => (D.obj n).carrier) (a := P.nd a) (fun j => P.g a j (v j)) i
        (P.g a i u) := by
  funext j; by_cases hj : j = i
  · subst hj; simp [depUpdate]
  · simp [depUpdate, hj]

def SlotOp.apply {C D : GChainComplex k (HSub H)} {d m m' : ℕ} (P : SlotOp C D d m m') :
    TensorIndObj C d m → TensorIndObj D d m' :=
  tensorLift (fun t => P.c t.deg • tensorPure ⟨P.nd t.deg, P.nd_sum _ t.sum_eq,
      fun j => P.g t.deg j (t.vec j)⟩)
    (fun a ha v i x y => by
      dsimp only
      rw [slot_upd, slot_upd, slot_upd, P.g_add, pure_upd_add, smul_add])
    (fun a ha v i r x => by
      dsimp only
      rw [slot_upd, slot_upd, P.g_smul, pure_upd_smul, smul_comm])

theorem ap_pure {C D : GChainComplex k (HSub H)} {d m m' : ℕ} (P : SlotOp C D d m m')
    (t : TensorTuple C d m) : P.apply (tensorPure t) = P.c t.deg • tensorPure ⟨P.nd t.deg,
      P.nd_sum _ t.sum_eq, fun j => P.g t.deg j (t.vec j)⟩ := rfl

theorem ap_add {C D : GChainComplex k (HSub H)} {d m m' : ℕ} (P : SlotOp C D d m m') (x y) :
    P.apply (x + y) = P.apply x + P.apply y := by
  induction x using Quot.ind; induction y using Quot.ind; rfl

theorem ap_smul {C D : GChainComplex k (HSub H)} {d m m' : ℕ} (P : SlotOp C D d m m') (r : k) (x) :
    P.apply (r • x) = r • P.apply x := by
  induction x using Quot.ind; rfl

theorem ap_zero {C D : GChainComplex k (HSub H)} {d m m' : ℕ} (P : SlotOp C D d m m') :
    P.apply (0 : TensorIndObj C d m) = 0 := rfl

theorem ap_sub {C D : GChainComplex k (HSub H)} {d m m' : ℕ} (P : SlotOp C D d m m') (x y) :
    P.apply (x - y) = P.apply x - P.apply y := by
  rw [sub_eq_add_neg, ap_add, tneg_eq, ap_smul, ← tneg_eq, ← sub_eq_add_neg]

theorem ap_list {C D : GChainComplex k (HSub H)} {d m m' : ℕ} (P : SlotOp C D d m m')
    (l : List (TensorIndObj C d m)) : P.apply l.sum = (l.map P.apply).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.sum_cons, ap_add, ih, List.map_cons, List.sum_cons]

theorem castObj_add {G' : Type} [Group G'] (C : GChainComplex k G') {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (x y : (C.obj n₁).carrier) : castObj C h (x + y) = castObj C h x + castObj C h y := by
  subst h; rfl

theorem castObj_smul {G' : Type} [Group G'] (C : GChainComplex k G') {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (r : k) (x : (C.obj n₁).carrier) : castObj C h (r • x) = r • castObj C h x := by
  subst h; rfl

/-- Position-dependent tensor map. -/
def tmapP {C D : GChainComplex k (HSub H)} {d m : ℕ} (F : Fin d → KMap C D) : SlotOp C D d m m where
  nd a := a
  nd_sum _ h := h
  g a j x := (F j).f (a j) x
  g_add a j x y := (F j).add _ x y
  g_smul a j r x := (F j).smul _ r x
  c _ := 1

theorem kmap_cast {C D : GChainComplex k (HSub H)} (F : KMap C D) {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (x : (C.obj n₁).carrier) : F.f n₂ (castObj C h x) = castObj D h (F.f n₁ x) := by
  subst h; rfl

theorem tmapP_dterm {C D : GChainComplex k (HSub H)} {d m : ℕ} (F : Fin d → KMap C D)
    (hF : ∀ j n x, (D.d n).toFun ((F j).f (n + 1) x) = (F j).f n ((C.d n).toFun x))
    (t : TensorTuple C d (m + 1)) (i : Fin d) :
    (tmapP (m := m) F).apply (dterm C t i) =
      dterm D ⟨t.deg, t.sum_eq, fun j => (F j).f (t.deg j) (t.vec j)⟩ i := by
  rcases h : t.deg i with _ | n
  · rw [dterm_zero C t i h, dterm_zero D _ i h]; rfl
  · rw [dterm_succ C t i n h, dterm_succ D _ i n h, ap_smul, ap_pure]
    change _ • ((1 : k) • _) = _
    rw [one_smul]
    congr 2
    refine tuple_ext _ _ rfl ?_
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceDIte]
      show HEq ((F j).f _ _) _
      rw [kmap_cast, ← hF, kmap_cast]
    · simp only [hj, ↓reduceDIte]
      show HEq ((F j).f _ _) _
      rw [kmap_cast]

theorem tmapP_diff {C D : GChainComplex k (HSub H)} {d : ℕ} (F : Fin d → KMap C D)
    (hF : ∀ j n x, (D.d n).toFun ((F j).f (n + 1) x) = (F j).f n ((C.d n).toFun x)) (m : ℕ)
    (x : TensorIndObj C d (m + 1)) :
    tensorIndDiff D m ((tmapP F).apply x) = (tmapP F).apply (tensorIndDiff C m x) := by
  revert x
  refine lin_ext _ _ (fun x y => by rw [ap_add, diff_add]) (fun r x => by rw [ap_smul, diff_smul])
    (fun x y => by rw [diff_add, ap_add]) (fun r x => by rw [diff_smul, ap_smul]) ?_
  intro t
  rw [ap_pure, diff_pure, ap_list, List.map_map]
  change tensorIndDiff D m ((1 : k) • _) = _
  rw [one_smul, diff_pure]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  exact (tmapP_dterm F hF t i).symm

end OMA.H117070

namespace OMA.H117070

variable {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}

def raiseDeg {d : ℕ} (i : Fin d) (a : Fin d → ℕ) : Fin d → ℕ := fun j => if j = i then a j + 1 else a j

theorem raise_sum {d m : ℕ} (i : Fin d) (a : Fin d → ℕ) (h : ((List.finRange d).map a).sum = m) :
    ((List.finRange d).map (raiseDeg i a)).sum = m + 1 := by
  rw [← Fin.sum_univ_def] at h ⊢
  have e : ∀ j, raiseDeg i a j = a j + (if j = i then 1 else 0) := by
    intro j; unfold raiseDeg; split_ifs <;> simp
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, h]

theorem raise_self {d : ℕ} (i : Fin d) (a : Fin d → ℕ) : raiseDeg i a i = a i + 1 := by
  simp [raiseDeg]

theorem raise_ne {d : ℕ} (i j : Fin d) (a : Fin d → ℕ) (h : j ≠ i) : raiseDeg i a j = a j := by
  simp [raiseDeg, h]

def hg {C : GChainComplex k (HSub H)} {d : ℕ} (s : KHtp C C) (i : Fin d) (a : Fin d → ℕ) (j : Fin d)
    (x : (C.obj (a j)).carrier) : (C.obj (raiseDeg i a j)).carrier :=
  if hj : j = i then castObj C (by subst hj; exact (raise_self _ _).symm) (s.f (a j) x)
  else castObj C (raise_ne i j a hj).symm x

/-- One-slot homotopy operator. -/
def slotHom {C : GChainComplex k (HSub H)} {d m : ℕ} (s : KHtp C C) (i : Fin d) :
    SlotOp C C d m (m + 1) where
  nd := raiseDeg i
  nd_sum a h := raise_sum i a h
  g := hg s i
  g_add a j x y := by unfold hg; split_ifs <;> simp only [s.add, castObj_add]
  g_smul a j r x := by unfold hg; split_ifs <;> simp only [s.smul, castObj_smul]
  c a := ((degSign (prefixDegSum a i) : ℤ) : k)

/-- Slot family: `u` on the slots in `L`, identity elsewhere. -/
def slotFam {C : GChainComplex k (HSub H)} {d : ℕ} (u : KMap C C) (L : List (Fin d)) (j : Fin d) :
    KMap C C where
  f n x := if j ∈ L then u.f n x else x
  add n x y := by split_ifs <;> simp [u.add]
  smul n r x := by split_ifs <;> simp [u.smul]

theorem prefix_raise {d : ℕ} (a : Fin d → ℕ) (i j : Fin d) :
    prefixDegSum (raiseDeg i a) j = prefixDegSum a j + (if i < j then 1 else 0) := by
  rw [prefix_eq, prefix_eq]
  have : (if i < j then 1 else 0) = ∑ l : Fin d, if l < j then (if l = i then 1 else 0) else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases h : i < j <;> simp [h]
    · intro b _ hb; simp [hb]
    · simp
  rw [this, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold raiseDeg
  by_cases hl : l < j
  · by_cases hli : l = i
    · subst hli; simp [hl]
    · simp [hl, hli]
  · simp [hl]

theorem prefix_low {d : ℕ} (a : Fin d → ℕ) (i j : Fin d) (q : ℕ) (hq : a j = q + 1) :
    prefixDegSum (fun l => if l = j then q else a l) i + (if j < i then 1 else 0) =
      prefixDegSum a i := by
  rw [prefix_eq, prefix_eq]
  have : (if j < i then 1 else 0) = ∑ l : Fin d, if l < i then (if l = j then 1 else 0) else 0 := by
    rw [Finset.sum_eq_single j]
    · by_cases h : j < i <;> simp [h]
    · intro b _ hb; simp [hb]
    · simp
  rw [this, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l < i
  · by_cases hli : l = j
    · subst hli; simp [hl, hq]
    · simp [hl, hli]
  · simp [hl]

theorem s_heq {C : GChainComplex k (HSub H)} (s : KHtp C C) {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (x₁ : (C.obj n₁).carrier) (x₂ : (C.obj n₂).carrier) (hx : HEq x₁ x₂) :
    HEq (s.f n₁ x₁) (s.f n₂ x₂) := by
  subst h; cases hx; rfl

theorem dsimple_heq {G' : Type} [Group G'] (C : GChainComplex k G') {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (x₁ : (C.obj (n₁ + 1)).carrier) (x₂ : (C.obj (n₂ + 1)).carrier) (hx : HEq x₁ x₂) :
    HEq ((C.d n₁).toFun x₁) ((C.d n₂).toFun x₂) := by
  subst h; cases hx; rfl

theorem depUpdate_heq {d : ℕ} {M : ℕ → Type} {a : Fin d → ℕ} (v : ∀ j : Fin d, M (a j)) (i j : Fin d)
    (val : M (a i)) (h : j = i) : HEq (depUpdate v i val j) val := by
  subst h; simp [depUpdate]

theorem depUpdate_ne' {d : ℕ} {M : ℕ → Type} {a : Fin d → ℕ} (v : ∀ j : Fin d, M (a j)) (i j : Fin d)
    (val : M (a i)) (h : j ≠ i) : depUpdate v i val j = v j := by
  simp [depUpdate, h]

theorem hg_self {C : GChainComplex k (HSub H)} {d : ℕ} (s : KHtp C C) (i : Fin d) (a : Fin d → ℕ)
    (x : (C.obj (a i)).carrier) : HEq (hg s i a i x) (s.f (a i) x) := by
  unfold hg; rw [dif_pos rfl]; exact castObj_heq _ _ _

theorem hg_ne {C : GChainComplex k (HSub H)} {d : ℕ} (s : KHtp C C) (i j : Fin d) (a : Fin d → ℕ)
    (h : j ≠ i) (x : (C.obj (a j)).carrier) : HEq (hg s i a j x) x := by
  unfold hg; rw [dif_neg h]; exact castObj_heq _ _ _

/-- The raised tuple. -/
def hT {C : GChainComplex k (HSub H)} {d m : ℕ} (s : KHtp C C) (i : Fin d) (t : TensorTuple C d m) :
    TensorTuple C d (m + 1) :=
  ⟨raiseDeg i t.deg, raise_sum i t.deg t.sum_eq, fun j => hg s i t.deg j (t.vec j)⟩

theorem hom_pure {C : GChainComplex k (HSub H)} {d m : ℕ} (s : KHtp C C) (i : Fin d) (t : TensorTuple C d m) :
    (slotHom (m := m) s i).apply (tensorPure t) =
      ((degSign (prefixDegSum t.deg i) : ℤ) : k) • tensorPure (hT s i t) := rfl

theorem dterm_hT_self {C : GChainComplex k (HSub H)} {d m : ℕ} (s : KHtp C C) (i : Fin d)
    (t : TensorTuple C d m) :
    dterm C (hT s i t) i = ((degSign (prefixDegSum t.deg i) : ℤ) : k) •
      tensorPure ⟨t.deg, t.sum_eq, depUpdate (M := fun n => (C.obj n).carrier) t.vec i
        ((C.d (t.deg i)).toFun (s.f (t.deg i) (t.vec i)))⟩ := by
  rw [dterm_succ C (hT s i t) i (t.deg i) (raise_self i t.deg)]
  have hp : prefixDegSum (hT s i t).deg i = prefixDegSum t.deg i := by
    show prefixDegSum (raiseDeg i t.deg) i = _
    rw [prefix_raise]; simp
  rw [hp]
  congr 2
  refine tuple_ext _ _ (funext fun l => ?_) ?_
  · show (if l = i then t.deg i else raiseDeg i t.deg l) = t.deg l
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl, raise_ne i l t.deg hl]
  · intro l
    by_cases hl : l = i
    · subst hl
      simp only [↓reduceDIte]
      refine (castObj_heq _ _ _).trans (HEq.trans ?_ (depUpdate_heq _ _ _ _ rfl).symm)
      apply dsimple_heq C rfl
      exact (castObj_heq _ _ _).trans (hg_self s l t.deg (t.vec l))
    · simp only [hl, ↓reduceDIte]
      refine (castObj_heq _ _ _).trans ?_
      rw [depUpdate_ne' _ _ _ _ hl]
      exact hg_ne s i l t.deg hl (t.vec l)

end OMA.H117070

namespace OMA.H117070

variable {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}

theorem degSign_sq (p : ℕ) : ((degSign p : ℤ) : k) * ((degSign p : ℤ) : k) = 1 := by
  unfold degSign; split_ifs <;> simp

theorem degSign_succ (p : ℕ) : degSign (p + 1) = -degSign p := by
  unfold degSign; split_ifs <;> first | rfl | omega

theorem hom_dterm_self {C : GChainComplex k (HSub H)} {d m : ℕ} (s : KHtp C C) (i : Fin d)
    (t : TensorTuple C d (m + 1)) (n : ℕ) (h : t.deg i = n + 1) :
    (slotHom (m := m) s i).apply (dterm C t i) =
      tensorPure ⟨t.deg, t.sum_eq, depUpdate (M := fun n => (C.obj n).carrier) t.vec i
        (castObj C h.symm (s.f n ((C.d n).toFun (castObj C h (t.vec i)))))⟩ := by
  rw [dterm_succ C t i n h, ap_smul, ap_pure, smul_smul]
  have hp : prefixDegSum (fun l => if l = i then n else t.deg l) i = prefixDegSum t.deg i := by
    have := prefix_low t.deg i i n h; simpa using this
  have hc : ((degSign (prefixDegSum t.deg i) : ℤ) : k) *
      (slotHom (m := m) s i).c (fun l => if l = i then n else t.deg l) = 1 := by
    show ((degSign (prefixDegSum t.deg i) : ℤ) : k) *
      ((degSign (prefixDegSum (fun l => if l = i then n else t.deg l) i) : ℤ) : k) = 1
    rw [hp, degSign_sq]
  rw [hc, one_smul]
  congr 1
  refine tuple_ext _ _ (funext fun l => ?_) ?_
  · show raiseDeg i (fun l => if l = i then n else t.deg l) l = t.deg l
    by_cases hl : l = i
    · subst hl; rw [raise_self]; simp [h]
    · rw [raise_ne i l _ hl]; simp [hl]
  · intro l
    dsimp only [slotHom]
    by_cases hl : l = i
    · subst hl
      refine (hg_self s l _ _).trans (HEq.trans ?_ (depUpdate_heq _ _ _ _ rfl).symm)
      refine HEq.trans ?_ (castObj_heq _ _ _).symm
      apply s_heq s (by simp)
      simp only [↓reduceDIte]
      refine (castObj_heq _ _ _).trans ?_
      apply dsimple_heq C rfl
      exact (castObj_heq _ _ _).trans (castObj_heq _ _ _).symm
    · refine (hg_ne s i l _ hl _).trans ?_
      rw [depUpdate_ne' _ _ _ _ hl]
      simp only [hl, ↓reduceDIte]
      exact castObj_heq _ _ _

theorem comb_zero {M : Type} [AddCommGroup M] [Module k M] (c1 c2 : k) (X Y : M) (hc : c1 + c2 = 0)
    (hXY : X = Y) : c1 • X + c2 • Y = 0 := by
  rw [hXY, ← add_smul, hc, zero_smul]

theorem cross_sign (A B L : ℕ) (hlt : Prop) [Decidable hlt] (hgt : Prop) [Decidable hgt]
    (hx : hlt ↔ ¬ hgt) (hL : L + (if hgt then 1 else 0) = A) :
    ((degSign A : ℤ) : k) * ((degSign (B + if hlt then 1 else 0) : ℤ) : k) +
      ((degSign B : ℤ) : k) * ((degSign L : ℤ) : k) = 0 := by
  by_cases h : hgt
  · have h' : ¬ hlt := fun h'' => (hx.mp h'') h
    simp only [h, h', if_true, if_false, add_zero] at hL ⊢
    subst hL
    rw [degSign_succ]; push_cast; ring
  · have h' : hlt := hx.mpr h
    simp only [h, h', if_true, if_false, add_zero] at hL ⊢
    subst hL
    rw [degSign_succ]; push_cast; ring

theorem cross_term {C : GChainComplex k (HSub H)} {d m : ℕ} (s : KHtp C C) (i j : Fin d) (hji : j ≠ i)
    (t : TensorTuple C d (m + 1)) (q : ℕ) (hq : t.deg j = q + 1) :
    ((degSign (prefixDegSum t.deg i) : ℤ) : k) • dterm C (hT s i t) j +
      (slotHom (m := m) s i).apply (dterm C t j) = 0 := by
  have h1 : (hT s i t).deg j = q + 1 := by
    show raiseDeg i t.deg j = q + 1; rw [raise_ne _ _ _ hji]; exact hq
  rw [dterm_succ C _ j q h1, dterm_succ C t j q hq, ap_smul, ap_pure, smul_smul, smul_smul]
  refine comb_zero _ _ _ _ ?_ ?_
  · show ((degSign (prefixDegSum t.deg i) : ℤ) : k) *
        ((degSign (prefixDegSum (raiseDeg i t.deg) j) : ℤ) : k) +
      ((degSign (prefixDegSum t.deg j) : ℤ) : k) *
        ((degSign (prefixDegSum (fun l => if l = j then q else t.deg l) i) : ℤ) : k) = 0
    rw [prefix_raise]
    refine cross_sign _ _ _ (i < j) (j < i) ?_ (prefix_low t.deg i j q hq)
    constructor
    · intro h h'; exact lt_asymm h h'
    · intro h; rcases lt_or_gt_of_ne hji with h' | h'
      · exact absurd h' h
      · exact h'
  · congr 1
    refine tuple_ext _ _ (funext fun l => ?_) ?_
    · show (if l = j then q else raiseDeg i t.deg l) =
        raiseDeg i (fun l => if l = j then q else t.deg l) l
      unfold raiseDeg
      by_cases hl : l = j
      · subst hl; simp [hji]
      · by_cases hli : l = i
        · subst hli; simp [hl]
        · simp [hl, hli]
    · intro l
      dsimp only [slotHom]
      by_cases hl : l = j
      · subst hl
        simp only [↓reduceDIte]
        refine (castObj_heq _ _ _).trans (HEq.trans ?_ (hg_ne s i l _ hji _).symm)
        try simp only [↓reduceDIte]
        refine HEq.trans ?_ (castObj_heq _ _ _).symm
        apply dsimple_heq C rfl
        refine (castObj_heq _ _ _).trans ?_
        refine (hg_ne s i l _ hji _).trans ?_
        exact (castObj_heq _ _ _).symm
      · simp only [hl, ↓reduceDIte]
        refine (castObj_heq _ _ _).trans ?_
        by_cases hli : l = i
        · subst hli
          refine (hg_self s l _ _).trans (HEq.trans ?_ (hg_self s l _ _).symm)
          apply s_heq s (by simp [hl])
          try simp only [hl, ↓reduceDIte]
          exact (castObj_heq _ _ _).symm
        · refine (hg_ne s i l _ hli _).trans (HEq.trans ?_ (hg_ne s i l _ hli _).symm)
          try simp only [hl, ↓reduceDIte]
          exact (castObj_heq _ _ _).symm

end OMA.H117070

namespace OMA.H117070

variable {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}

theorem slotU_pure {C : GChainComplex k (HSub H)} {d m : ℕ} (u : KMap C C) (i : Fin d)
    (t : TensorTuple C d m) :
    (tmapP (m := m) (slotFam u [i])).apply (tensorPure t) =
      tensorPure ⟨t.deg, t.sum_eq, depUpdate (M := fun n => (C.obj n).carrier) t.vec i
        (u.f (t.deg i) (t.vec i))⟩ := by
  rw [ap_pure]
  change (1 : k) • _ = _
  rw [one_smul]
  congr 1
  refine tuple_ext _ _ rfl ?_
  intro j
  dsimp only [tmapP, slotFam]
  by_cases hj : j = i
  · subst hj
    simp only [List.mem_singleton, if_true]
    exact (depUpdate_heq (M := fun n => (C.obj n).carrier) t.vec j j _ rfl).symm
  · simp only [List.mem_singleton, hj, if_false]
    rw [depUpdate_ne' _ _ _ _ hj]

theorem pure_upd_sub {C : GChainComplex k (HSub H)} {d m : ℕ} (a : Fin d → ℕ)
    (ha : ((List.finRange d).map a).sum = m)
    (v : ∀ j : Fin d, (C.obj (a j)).carrier) (i : Fin d) (x y : (C.obj (a i)).carrier) :
    tensorPure (⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i (x - y)⟩ : TensorTuple C d m) =
      tensorPure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i x⟩ -
      tensorPure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i y⟩ := by
  rw [sub_eq_add_neg x y, ← neg_one_smul k y, pure_upd_add, pure_upd_smul, sub_eq_add_neg, tneg_eq]

theorem diff_zero' {C : GChainComplex k (HSub H)} {d m : ℕ} :
    tensorIndDiff (d := d) C m 0 = 0 := rfl

theorem slot_htpy {C : GChainComplex k (HSub H)} {d : ℕ} (u : KMap C C) (s : KHtp C C)
    (h0 : ∀ x, u.f 0 x - x = (C.d 0).toFun (s.f 0 x))
    (hs : ∀ n x, u.f (n + 1) x - x = (C.d (n + 1)).toFun (s.f (n + 1) x) + s.f n ((C.d n).toFun x))
    (i : Fin d) :
    (∀ x : TensorIndObj C d 0, (tmapP (slotFam u [i])).apply x - x =
      tensorIndDiff C 0 ((slotHom s i).apply x)) ∧
    (∀ m (x : TensorIndObj C d (m + 1)), (tmapP (slotFam u [i])).apply x - x =
      tensorIndDiff C (m + 1) ((slotHom s i).apply x) + (slotHom s i).apply (tensorIndDiff C m x)) := by
  have hd0 : ∀ p (hp : p = 0) (x : (C.obj p).carrier), (C.d p).toFun (s.f p x) = u.f p x - x := by
    intro p hp x; subst hp; exact (h0 x).symm
  have hdS : ∀ p n (h : p = n + 1) (x : (C.obj p).carrier),
      (C.d p).toFun (s.f p x) + castObj C h.symm (s.f n ((C.d n).toFun (castObj C h x))) =
        u.f p x - x := by
    intro p n h x; subst h; exact (hs n x).symm
  constructor
  · refine lin_ext _ _ (fun x y => by rw [ap_add]; abel) (fun r x => by rw [ap_smul, smul_sub])
      (fun x y => by rw [ap_add, diff_add]) (fun r x => by rw [ap_smul, diff_smul]) ?_
    intro t
    rw [hom_pure, diff_smul, diff_pure, ← Fin.sum_univ_def, Finset.smul_sum, Finset.sum_eq_single i]
    · rw [dterm_hT_self, smul_smul, degSign_sq, one_smul, slotU_pure,
        hd0 _ (sum_zero_each t.deg t.sum_eq i), pure_upd_sub, depUpdate_self]
    · intro j _ hji
      have hz : (hT s i t).deg j = 0 := by
        show raiseDeg i t.deg j = 0
        rw [raise_ne _ _ _ hji]; exact sum_zero_each t.deg t.sum_eq j
      rw [dterm_zero C _ j hz, smul_zero]
    · simp
  · intro m
    refine lin_ext _ _ (fun x y => by rw [ap_add]; abel) (fun r x => by rw [ap_smul, smul_sub])
      (fun x y => by rw [ap_add, diff_add, diff_add, ap_add]; abel)
      (fun r x => by rw [ap_smul, diff_smul, diff_smul, ap_smul, smul_add]) ?_
    intro t
    rw [hom_pure, diff_smul, diff_pure, diff_pure, ap_list, List.map_map, ← Fin.sum_univ_def,
      ← Fin.sum_univ_def, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · show _ = ((degSign (prefixDegSum t.deg i) : ℤ) : k) • dterm C (hT s i t) i +
        (slotHom (m := m) s i).apply (dterm C t i)
      rw [dterm_hT_self, smul_smul, degSign_sq, one_smul, slotU_pure]
      rcases Nat.eq_zero_or_eq_succ_pred (t.deg i) with h | h
      · rw [dterm_zero C t i h, ap_zero, add_zero, hd0 _ h, pure_upd_sub, depUpdate_self]
      · rw [hom_dterm_self s i t _ h, ← pure_upd_add, hdS _ _ h, pure_upd_sub, depUpdate_self]
    · intro j _ hji
      show ((degSign (prefixDegSum t.deg i) : ℤ) : k) • dterm C (hT s i t) j +
        (slotHom (m := m) s i).apply (dterm C t j) = 0
      rcases hq : t.deg j with _ | q
      · have hz : (hT s i t).deg j = 0 := by
          show raiseDeg i t.deg j = 0
          rw [raise_ne _ _ _ hji]; exact hq
        rw [dterm_zero C _ j hz, dterm_zero C t j hq, smul_zero, ap_zero, add_zero]
      · exact cross_term s i j hji t q hq
    · simp

/-- Homotopy-to-identity data. -/
def HtpId (C : GChainComplex k (HSub H)) (d : ℕ) (X : ∀ m, TensorIndObj C d m → TensorIndObj C d m)
    (S : ∀ m, TensorIndObj C d m → TensorIndObj C d (m + 1)) : Prop :=
  (∀ x, X 0 x - x = tensorIndDiff C 0 (S 0 x)) ∧
  (∀ m x, X (m + 1) x - x = tensorIndDiff C (m + 1) (S (m + 1) x) + S m (tensorIndDiff C m x))

theorem htpy_comp {C : GChainComplex k (HSub H)} {d : ℕ}
    (X Y : ∀ m, TensorIndObj C d m → TensorIndObj C d m)
    (S T : ∀ m, TensorIndObj C d m → TensorIndObj C d (m + 1))
    (hX : HtpId C d X S) (hY : HtpId C d Y T)
    (hYd : ∀ m x, tensorIndDiff C m (Y (m + 1) x) = Y m (tensorIndDiff C m x)) :
    HtpId C d (fun m x => X m (Y m x)) (fun m x => S m (Y m x) + T m x) := by
  constructor
  · intro x
    have h1 := hX.1 (Y 0 x); have h2 := hY.1 x
    show X 0 (Y 0 x) - x = tensorIndDiff C 0 (S 0 (Y 0 x) + T 0 x)
    rw [diff_add, ← h1, ← h2]; abel
  · intro m x
    have h1 := hX.2 m (Y (m + 1) x); have h2 := hY.2 m x
    rw [hYd] at h1
    show X (m + 1) (Y (m + 1) x) - x = tensorIndDiff C (m + 1) (S (m + 1) (Y (m + 1) x) + T (m + 1) x) +
      (S m (Y m (tensorIndDiff C m x)) + T m (tensorIndDiff C m x))
    rw [diff_add, show X (m + 1) (Y (m + 1) x) - x =
      (X (m + 1) (Y (m + 1) x) - Y (m + 1) x) + (Y (m + 1) x - x) by abel, h1, h2]
    abel

theorem slotFam_comm {C : GChainComplex k (HSub H)} {d : ℕ} (u : KMap C C)
    (hu : ∀ n x, (C.d n).toFun (u.f (n + 1) x) = u.f n ((C.d n).toFun x)) (L : List (Fin d)) :
    ∀ j n x, (C.d n).toFun ((slotFam u L j).f (n + 1) x) = (slotFam u L j).f n ((C.d n).toFun x) := by
  intro j n x
  dsimp only [slotFam]
  split_ifs
  · exact hu n x
  · rfl

theorem slotFam_cons {C : GChainComplex k (HSub H)} {d m : ℕ} (u : KMap C C) (i : Fin d)
    (L : List (Fin d)) (hi : i ∉ L) (x : TensorIndObj C d m) :
    (tmapP (slotFam u (i :: L))).apply x = (tmapP (slotFam u [i])).apply ((tmapP (slotFam u L)).apply x) := by
  revert x
  refine lin_ext _ _ (fun x y => by rw [ap_add]) (fun r x => by rw [ap_smul])
    (fun x y => by rw [ap_add, ap_add]) (fun r x => by rw [ap_smul, ap_smul]) ?_
  intro t
  rw [ap_pure, ap_pure]
  change (1 : k) • _ = (tmapP (slotFam u [i])).apply ((1 : k) • _)
  rw [one_smul, one_smul, ap_pure]
  change _ = (1 : k) • _
  rw [one_smul]
  congr 1
  refine tuple_ext _ _ rfl ?_
  intro j
  dsimp only [tmapP, slotFam]
  by_cases hj : j = i
  · subst hj
    simp [hi]
  · simp [hj]

theorem fam_htpy {C : GChainComplex k (HSub H)} {d : ℕ} (u : KMap C C)
    (hu : ∀ n x, (C.d n).toFun (u.f (n + 1) x) = u.f n ((C.d n).toFun x)) (s : KHtp C C)
    (h0 : ∀ x, u.f 0 x - x = (C.d 0).toFun (s.f 0 x))
    (hs : ∀ n x, u.f (n + 1) x - x = (C.d (n + 1)).toFun (s.f (n + 1) x) + s.f n ((C.d n).toFun x)) :
    ∀ L : List (Fin d), L.Nodup →
      ∃ S : ∀ m, TensorIndObj C d m → TensorIndObj C d (m + 1),
        (∀ m x y, S m (x + y) = S m x + S m y) ∧ (∀ m (r : k) x, S m (r • x) = r • S m x) ∧
        HtpId C d (fun m x => (tmapP (m := m) (slotFam u L)).apply x) S := by
  intro L
  induction L with
  | nil =>
    intro _
    have hid : ∀ m (x : TensorIndObj C d m), (tmapP (m := m) (slotFam u ([] : List (Fin d)))).apply x = x := by
      intro m
      refine lin_ext _ _ (fun x y => by rw [ap_add]) (fun r x => by rw [ap_smul])
        (fun x y => rfl) (fun r x => rfl) ?_
      intro t
      rw [ap_pure]
      change (1 : k) • _ = _
      rw [one_smul]
      rfl
    refine ⟨fun m _ => 0, fun m x y => (add_zero 0).symm, fun m r x => (smul_zero r).symm, ?_, ?_⟩
    · intro x; simp only [hid, sub_self]; rfl
    · intro m x; simp only [hid, sub_self]; rw [diff_zero', add_zero]
  | cons i L ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    obtain ⟨S, hSa, hSs, hS⟩ := ih hnd.2
    have hc := htpy_comp (fun m x => (tmapP (m := m) (slotFam u [i])).apply x)
      (fun m x => (tmapP (m := m) (slotFam u L)).apply x)
      (fun m x => (slotHom s i).apply x) S (slot_htpy u s h0 hs i) hS
      (fun m x => tmapP_diff _ (slotFam_comm u hu L) m x)
    refine ⟨fun m x => (slotHom s i).apply ((tmapP (m := m) (slotFam u L)).apply x) + S m x,
      fun m x y => by simp only [ap_add, hSa]; abel,
      fun m r x => by simp only [ap_smul, hSs, smul_add], ?_⟩
    have e : (fun m (x : TensorIndObj C d m) => (tmapP (m := m) (slotFam u (i :: L))).apply x) =
        (fun m x => (tmapP (m := m) (slotFam u [i])).apply ((tmapP (m := m) (slotFam u L)).apply x)) := by
      funext m x; exact slotFam_cons u i L hnd.1 x
    rw [e]
    exact hc

end OMA.H117070

namespace OMA.H117070

variable {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}

theorem tmapP_congr {C D : GChainComplex k (HSub H)} {d m : ℕ} (F F' : Fin d → KMap C D)
    (h : ∀ j n x, (F j).f n x = (F' j).f n x) (x : TensorIndObj C d m) :
    (tmapP F).apply x = (tmapP F').apply x := by
  revert x
  refine lin_ext _ _ (fun x y => by rw [ap_add]) (fun r x => by rw [ap_smul])
    (fun x y => by rw [ap_add]) (fun r x => by rw [ap_smul]) ?_
  intro t
  rw [ap_pure, ap_pure]
  show (1 : k) • tensorPure (⟨t.deg, t.sum_eq, fun j => (F j).f (t.deg j) (t.vec j)⟩ : TensorTuple D d m) =
    (1 : k) • tensorPure ⟨t.deg, t.sum_eq, fun j => (F' j).f (t.deg j) (t.vec j)⟩
  simp only [h]

def KMap.comp' {C D E : GChainComplex k (HSub H)} (F : KMap D E) (F' : KMap C D) : KMap C E where
  f n x := F.f n (F'.f n x)
  add n x y := by rw [F'.add, F.add]
  smul n r x := by rw [F'.smul, F.smul]

def KMap.ofChain {C D : GChainComplex k (HSub H)} (φ : GChainMap C D) : KMap C D where
  f n x := (φ.f n).toFun x
  add n x y := (φ.f n).map_add x y
  smul n r x := (φ.f n).map_smul r x

theorem tmapP_comp {C D E : GChainComplex k (HSub H)} {d m : ℕ} (F : KMap D E) (F' : KMap C D)
    (x : TensorIndObj C d m) :
    (tmapP (fun _ : Fin d => F)).apply ((tmapP (fun _ : Fin d => F')).apply x) =
      (tmapP (fun _ : Fin d => F.comp' F')).apply x := by
  revert x
  refine lin_ext _ _ (fun x y => by rw [ap_add, ap_add]) (fun r x => by rw [ap_smul, ap_smul])
    (fun x y => by rw [ap_add]) (fun r x => by rw [ap_smul]) ?_
  intro t
  rw [ap_pure]
  change (tmapP (fun _ : Fin d => F)).apply ((1 : k) • _) = (1 : k) • _
  rw [one_smul, ap_pure]
  rfl

theorem tmap_eq {C D : GChainComplex k (HSub H)} {d m : ℕ} (φ : GChainMap C D) (x : TensorIndObj C d m) :
    tensorIndMap φ m x = (tmapP (fun _ : Fin d => KMap.ofChain φ)).apply x := by
  revert x
  refine lin_ext _ _ (fun x y => by rw [tmap_add]) (fun r x => by rw [tmap_smul])
    (fun x y => by rw [ap_add]) (fun r x => by rw [ap_smul]) ?_
  intro t
  rw [tmap_pure, ap_pure]
  change _ = (1 : k) • _
  rw [one_smul]
  rfl

theorem tens_htpy {C : GChainComplex k (HSub H)} {d : ℕ} (u : KMap C C)
    (hu : ∀ n x, (C.d n).toFun (u.f (n + 1) x) = u.f n ((C.d n).toFun x)) (s : KHtp C C)
    (h0 : ∀ x, u.f 0 x - x = (C.d 0).toFun (s.f 0 x))
    (hs : ∀ n x, u.f (n + 1) x - x = (C.d (n + 1)).toFun (s.f (n + 1) x) + s.f n ((C.d n).toFun x)) :
    ∃ S : ∀ m, TensorIndObj C d m → TensorIndObj C d (m + 1),
      (∀ m x y, S m (x + y) = S m x + S m y) ∧ (∀ m (r : k) x, S m (r • x) = r • S m x) ∧
      HtpId C d (fun m x => (tmapP (m := m) (fun _ : Fin d => u)).apply x) S := by
  obtain ⟨S, hSa, hSs, hS⟩ := fam_htpy u hu s h0 hs (List.finRange d) (List.nodup_finRange d)
  refine ⟨S, hSa, hSs, ?_⟩
  have e : ∀ m (x : TensorIndObj C d m), (tmapP (m := m) (fun _ : Fin d => u)).apply x =
      (tmapP (m := m) (slotFam u (List.finRange d))).apply x := by
    intro m x
    refine tmapP_congr _ _ (fun j n y => ?_) x
    simp [slotFam]
  constructor
  · intro x; dsimp only; rw [e]; exact hS.1 x
  · intro m x; dsimp only; rw [e]; exact hS.2 m x

theorem part2a : ∀ (k : Type) [CommRing k] (G : Type) [Group G] (H : SubgroupPred G) (d : ℕ)
      (C D : GChainComplex k (HSub H)) (φ : GChainMap C D),
      IsKHomotopyEquiv φ →
      ∃ (ψ : ∀ m : ℕ, TensorIndObj D d m → TensorIndObj C d m),
        (∀ m x y, ψ m (x + y) = ψ m x + ψ m y) ∧
        (∀ m (r : k) x, ψ m (r • x) = r • ψ m x) ∧
        (∀ m x, tensorIndDiff C m (ψ (m + 1) x) = ψ m (tensorIndDiff D m x)) ∧
        (∃ s : ∀ m, TensorIndObj C d m → TensorIndObj C d (m + 1),
          (∀ m x y, s m (x + y) = s m x + s m y) ∧
          (∀ m (r : k) x, s m (r • x) = r • s m x) ∧
          (∀ x, ψ 0 (tensorIndMap (d := d) φ 0 x) - x = tensorIndDiff C 0 (s 0 x)) ∧
          (∀ m x, ψ (m + 1) (tensorIndMap (d := d) φ (m + 1) x) - x =
            tensorIndDiff C (m + 1) (s (m + 1) x) + s m (tensorIndDiff C m x))) ∧
        (∃ t : ∀ m, TensorIndObj D d m → TensorIndObj D d (m + 1),
          (∀ m x y, t m (x + y) = t m x + t m y) ∧
          (∀ m (r : k) x, t m (r • x) = r • t m x) ∧
          (∀ x, tensorIndMap (d := d) φ 0 (ψ 0 x) - x = tensorIndDiff D 0 (t 0 x)) ∧
          (∀ m x, tensorIndMap (d := d) φ (m + 1) (ψ (m + 1) x) - x =
            tensorIndDiff D (m + 1) (t (m + 1) x) + t m (tensorIndDiff D m x))) := by
  intro k _ G _ H d C D φ hφ
  obtain ⟨ψ, ψa, ψs, ψc, ⟨s, sa, ss, s0, sS⟩, ⟨t, ta, ts, t0, tS⟩⟩ := hφ
  let Ψ : KMap D C := ⟨ψ, ψa, ψs⟩
  let Φk : KMap C D := KMap.ofChain φ
  have hΨ : ∀ (j : Fin d) n x, (C.d n).toFun ((fun _ : Fin d => Ψ) j |>.f (n + 1) x) =
      ((fun _ : Fin d => Ψ) j).f n ((D.d n).toFun x) := fun j n x => ψc n x
  obtain ⟨S, Sa, Ss, hS⟩ := tens_htpy (d := d) (Ψ.comp' Φk)
    (fun n x => by
      show (C.d n).toFun (ψ (n + 1) ((φ.f (n + 1)).toFun x)) = ψ n ((φ.f n).toFun ((C.d n).toFun x))
      rw [ψc, φ.comm])
    ⟨s, sa, ss⟩ s0 sS
  obtain ⟨Tt, Ta, Ts, hT'⟩ := tens_htpy (d := d) (Φk.comp' Ψ)
    (fun n x => by
      show (D.d n).toFun ((φ.f (n + 1)).toFun (ψ (n + 1) x)) = (φ.f n).toFun (ψ n ((D.d n).toFun x))
      rw [φ.comm, ψc])
    ⟨t, ta, ts⟩ t0 tS
  have e1 : ∀ m (x : TensorIndObj C d m), (tmapP (fun _ : Fin d => Ψ)).apply (tensorIndMap φ m x) =
      (tmapP (m := m) (fun _ : Fin d => Ψ.comp' Φk)).apply x := by
    intro m x; rw [tmap_eq, tmapP_comp]
  have e2 : ∀ m (x : TensorIndObj D d m), tensorIndMap φ m ((tmapP (fun _ : Fin d => Ψ)).apply x) =
      (tmapP (m := m) (fun _ : Fin d => Φk.comp' Ψ)).apply x := by
    intro m x; rw [tmap_eq, tmapP_comp]
  refine ⟨fun m x => (tmapP (fun _ : Fin d => Ψ)).apply x, fun m x y => ap_add _ x y,
    fun m r x => ap_smul _ r x, fun m x => tmapP_diff _ hΨ m x, ⟨S, Sa, Ss, ?_, ?_⟩, ⟨Tt, Ta, Ts, ?_, ?_⟩⟩
  · intro x; dsimp only; rw [e1]; exact hS.1 x
  · intro m x; dsimp only; rw [e1]; exact hS.2 m x
  · intro x; dsimp only; rw [e2]; exact hT'.1 x
  · intro m x; dsimp only; rw [e2]; exact hT'.2 m x

end OMA.H117070

namespace OMA.H117070

variable {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}

theorem pure_scale_each_list {d m : ℕ} {C : GChainComplex k (HSub H)} (a : Fin d → ℕ)
    (ha : ((List.finRange d).map a).sum = m) (w : ∀ j : Fin d, (C.obj (a j)).carrier) (c : Fin d → k) :
    ∀ l : List (Fin d), l.Nodup →
    tensorPure (⟨a, ha, fun j => if j ∈ l then c j • w j else w j⟩ : TensorTuple C d m) =
      (l.map c).prod • tensorPure ⟨a, ha, w⟩ := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons i l ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    have e : (fun j => if j ∈ i :: l then c j • w j else w j) =
        depUpdate (M := fun n => (C.obj n).carrier) (fun j => if j ∈ l then c j • w j else w j) i
          (c i • w i) := by
      funext j
      unfold depUpdate
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [e, pure_upd_smul]
    have e2 : depUpdate (M := fun n => (C.obj n).carrier) (fun j => if j ∈ l then c j • w j else w j) i (w i)
        = (fun j => if j ∈ l then c j • w j else w j) := by
      conv_rhs => rw [← depUpdate_self (M := fun n => (C.obj n).carrier) (fun j => if j ∈ l then c j • w j else w j) i]
      simp [hnd.1]
    rw [e2, ih hnd.2, smul_smul, List.map_cons, List.prod_cons]

theorem pure_scale_each {d m : ℕ} {C : GChainComplex k (HSub H)} (a : Fin d → ℕ)
    (ha : ((List.finRange d).map a).sum = m) (w : ∀ j : Fin d, (C.obj (a j)).carrier) (c : Fin d → k) :
    tensorPure (⟨a, ha, fun j => c j • w j⟩ : TensorTuple C d m) =
      ((List.finRange d).map c).prod • tensorPure ⟨a, ha, w⟩ := by
  have := pure_scale_each_list a ha w c (List.finRange d) (List.nodup_finRange d)
  simpa using this

/-- The split-resolution endomorphism `sec ∘ aug` (zero in positive degrees). -/
def splitU {P : GChainComplex k (HSub H)} (hP : IsKSplitProjRes P (TrivialGMod k (HSub H))) : KMap P P where
  f n := match n with
    | 0 => fun x => hP.sec (hP.aug.toFun x)
    | _ + 1 => fun _ => 0
  add n x y := by
    cases n with
    | zero => show hP.sec _ = hP.sec _ + hP.sec _; rw [hP.aug.map_add, hP.sec_add]
    | succ n => show (0 : (P.obj (n + 1)).carrier) = 0 + 0; rw [add_zero]
  smul n r x := by
    cases n with
    | zero => show hP.sec _ = r • hP.sec _; rw [hP.aug.map_smul, hP.sec_smul]
    | succ n => show (0 : (P.obj (n + 1)).carrier) = r • 0; rw [smul_zero]

theorem glin_zero {G' : Type} [Group G'] {M N : GMod k G'} (f : GLinearMap M N) : f.toFun 0 = 0 := by
  have := f.map_smul 0 0; simpa using this

theorem sec_zero {P : GChainComplex k (HSub H)} (hP : IsKSplitProjRes P (TrivialGMod k (HSub H))) :
    hP.sec 0 = 0 := by
  have := hP.sec_smul 0 0; simpa using this

theorem splitU_pos {P : GChainComplex k (HSub H)} (hP : IsKSplitProjRes P (TrivialGMod k (HSub H)))
    (p : ℕ) (hp : p ≠ 0) (x : (P.obj p).carrier) : (splitU hP).f p x = 0 := by
  cases p with
  | zero => exact absurd rfl hp
  | succ p => rfl

def toK (c : (TrivialGMod k (HSub H)).carrier) : k := c
def ofK (c : k) : (TrivialGMod k (HSub H)).carrier := c

theorem sec_eq {P : GChainComplex k (HSub H)} (hP : IsKSplitProjRes P (TrivialGMod k (HSub H)))
    (c : (TrivialGMod k (HSub H)).carrier) : hP.sec c = toK c • hP.sec (ofK 1) := by
  rw [← hP.sec_smul]
  congr 1
  exact (mul_one (toK c)).symm

theorem splitU_heq {P : GChainComplex k (HSub H)} (hP : IsKSplitProjRes P (TrivialGMod k (HSub H)))
    (p : ℕ) (hp : p = 0) (x : (P.obj p).carrier) :
    HEq ((splitU hP).f p x) (toK (hP.aug.toFun (castObj P hp x)) • hP.sec (ofK 1)) := by
  subst hp
  apply heq_of_eq
  exact sec_eq hP _

theorem sum_const_zero (d : ℕ) : ((List.finRange d).map fun _ : Fin d => (0 : ℕ)).sum = 0 := by
  simp

/-- The unit element `sec 1 ⊗ ⋯ ⊗ sec 1`. -/
def unitE {P : GChainComplex k (HSub H)} (hP : IsKSplitProjRes P (TrivialGMod k (HSub H))) (d : ℕ) :
    TensorIndObj P d 0 :=
  tensorPure ⟨fun _ => 0, sum_const_zero d, fun _ => hP.sec (ofK 1)⟩

theorem U_zero {P : GChainComplex k (HSub H)} (hP : IsKSplitProjRes P (TrivialGMod k (HSub H))) {d : ℕ}
    (x : TensorIndObj P d 0) :
    (tmapP (fun _ : Fin d => splitU hP)).apply x = tensorIndAug hP.aug x • unitE hP d := by
  revert x
  refine lin_ext _ _ (fun x y => by rw [ap_add]) (fun r x => by rw [ap_smul])
    (fun x y => by rw [aug_add, add_smul]) (fun r x => by rw [aug_smul, smul_assoc]) ?_
  intro t
  rw [ap_pure, aug_pure]
  change (1 : k) • _ = _
  rw [one_smul]
  have e : (⟨t.deg, t.sum_eq, fun j => (splitU hP).f (t.deg j) (t.vec j)⟩ : TensorTuple P d 0) =
      ⟨fun _ => 0, sum_const_zero d, fun j =>
        toK (hP.aug.toFun (castObj P (sum_zero_each t.deg t.sum_eq j) (t.vec j))) • hP.sec (ofK 1)⟩ := by
    refine tuple_ext _ _ (funext fun j => sum_zero_each t.deg t.sum_eq j) fun j => ?_
    exact splitU_heq hP _ _ _
  show tensorPure (⟨t.deg, t.sum_eq, fun j => (splitU hP).f (t.deg j) (t.vec j)⟩ : TensorTuple P d 0) = _
  rw [e, pure_scale_each]
  rfl

theorem U_pos {P : GChainComplex k (HSub H)} (hP : IsKSplitProjRes P (TrivialGMod k (HSub H))) {d m : ℕ}
    (x : TensorIndObj P d (m + 1)) : (tmapP (fun _ : Fin d => splitU hP)).apply x = 0 := by
  revert x
  refine lin_ext _ (fun _ => 0) (fun x y => by rw [ap_add]) (fun r x => by rw [ap_smul])
    (fun x y => by simp) (fun r x => by simp) ?_
  intro t
  have hex : ∃ j, t.deg j ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 : ((List.finRange d).map t.deg).sum = 0 := by
      rw [← Fin.sum_univ_def]; exact Finset.sum_eq_zero (fun j _ => hall j)
    have := t.sum_eq; omega
  obtain ⟨j, hj⟩ := hex
  rw [ap_pure]
  show _ • tensorPure (⟨t.deg, t.sum_eq, fun j => (splitU hP).f (t.deg j) (t.vec j)⟩ : TensorTuple P d (m + 1)) = 0
  rw [pure_zero_comp _ _ _ j (splitU_pos hP _ hj _), smul_zero]

theorem aug_E {P : GChainComplex k (HSub H)} (hP : IsKSplitProjRes P (TrivialGMod k (HSub H))) (d : ℕ) :
    tensorIndAug hP.aug (unitE hP d) = 1 := by
  unfold unitE
  rw [aug_pure]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact hP.aug_sec (ofK 1)

theorem aug_dterm {P : GChainComplex k (HSub H)} (aug : GLinearMap (P.obj 0) (TrivialGMod k (HSub H)))
    (haug : ∀ y, aug.toFun ((P.d 0).toFun y) = 0) {d : ℕ} (t : TensorTuple P d 1) (j : Fin d) :
    tensorIndAug aug (dterm P t j) = 0 := by
  rcases Nat.eq_zero_or_eq_succ_pred (t.deg j) with h | h
  · rw [dterm_zero P t j h]; rfl
  · rw [dterm_succ P t j _ h, aug_smul, aug_pure]
    have key : ∀ (n p : ℕ) (h1 : n = p) (h2 : p = 0) (y : (P.obj (n + 1)).carrier),
        aug.toFun (castObj P h2 (castObj P h1 ((P.d n).toFun y))) = 0 := by
      intro n p h1 h2 y; subst h1; subst h2; exact haug y
    rw [List.prod_eq_zero, smul_zero]
    refine List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩
    dsimp only
    rw [dif_pos rfl]
    exact key _ _ _ _ _

theorem aug_diff {P : GChainComplex k (HSub H)} (aug : GLinearMap (P.obj 0) (TrivialGMod k (HSub H)))
    (haug : ∀ y, aug.toFun ((P.d 0).toFun y) = 0) {d : ℕ} (y : TensorIndObj P d 1) :
    tensorIndAug aug (tensorIndDiff P 0 y) = 0 := by
  revert y
  refine lin_ext _ (fun _ => 0) (fun x y => by rw [diff_add, aug_add])
    (fun r x => by rw [diff_smul, aug_smul]) (fun x y => by simp) (fun r x => by simp) ?_
  intro t
  rw [diff_pure]
  show _ = (0 : k)
  generalize List.finRange d = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, aug_add, ih, aug_dterm aug haug, add_zero]

theorem part2b : ∀ (k : Type) [CommRing k] (G : Type) [Group G] (H : SubgroupPred G) (d : ℕ)
      (P : GChainComplex k (HSub H)) (hP : IsKSplitProjRes P (TrivialGMod k (HSub H))),
      Function.Surjective (tensorIndAug (d := d) hP.aug) ∧
      (∀ x, tensorIndAug (d := d) hP.aug x = 0 ↔ ∃ y, tensorIndDiff P 0 y = x) ∧
      (∀ m (x : TensorIndObj P d (m + 1)), tensorIndDiff (d := d) P m x = 0 ↔
        ∃ y, tensorIndDiff (d := d) P (m + 1) y = x) := by
  intro k _ G _ H d P hP
  have haug : ∀ y, hP.aug.toFun ((P.d 0).toFun y) = 0 := fun y => (hP.exact_zero _).mpr ⟨y, rfl⟩
  obtain ⟨S, Sa, Ss, hS⟩ := tens_htpy (d := d) (splitU hP)
    (fun n x => by
      cases n with
      | zero =>
        show (P.d 0).toFun 0 = hP.sec (hP.aug.toFun ((P.d 0).toFun x))
        rw [haug, glin_zero, sec_zero]
      | succ n =>
        show (P.d (n + 1)).toFun 0 = 0
        rw [glin_zero])
    ⟨hP.contr, hP.contr_add, hP.contr_smul⟩ (fun x => hP.contr_zero x)
    (fun n x => by
      show 0 - x = _
      rw [zero_sub]; exact hP.contr_succ n x)
  refine ⟨fun c => ⟨c • unitE hP d, by rw [aug_smul, aug_E]; exact mul_one c⟩, fun x => ⟨fun hx => ?_, ?_⟩,
    fun m x => ⟨fun hx => ?_, ?_⟩⟩
  · refine ⟨(-1 : k) • S 0 x, ?_⟩
    have h1 := hS.1 x
    dsimp only at h1
    rw [U_zero, hx, zero_smul, zero_sub] at h1
    rw [diff_smul, ← h1, ← tneg_eq, neg_neg]
  · rintro ⟨y, rfl⟩; exact aug_diff hP.aug haug y
  · refine ⟨(-1 : k) • S (m + 1) x, ?_⟩
    have h1 := hS.2 m x
    dsimp only at h1
    have hS0 : S m 0 = 0 := by
      have := Ss m 0 0; simpa using this
    rw [U_pos, hx, hS0, add_zero, zero_sub] at h1
    rw [diff_smul, ← h1, ← tneg_eq, neg_neg]
  · rintro ⟨y, rfl⟩; exact diff_diff' P m y

end OMA.H117070

namespace OMA.H117070

variable {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}

/-- The tensor-induced module in degree `m`. -/
def TGMod {d : ℕ} (T : Transversal H d) (P : GChainComplex k (HSub H)) (m : ℕ) : GMod k G where
  carrier := TensorIndObj P d m
  addCommGroup := inferInstance
  module := inferInstance
  act := tensorIndAct T P m
  act_one := act_one' T P m
  act_mul := act_mul' T P m
  act_add := act_add' T P m
  act_smul := act_smul' T P m

/-- The tensor-induced complex. -/
def TC {d : ℕ} (T : Transversal H d) (P : GChainComplex k (HSub H)) : GChainComplex k G where
  obj := TGMod T P
  d m := ⟨tensorIndDiff P m, diff_add P, diff_smul P, fun g x => act_diff' T P m g x⟩
  d_sq m x := diff_diff' P m x

theorem aug_act {d : ℕ} (T : Transversal H d) {P : GChainComplex k (HSub H)}
    (aug : GLinearMap (P.obj 0) (TrivialGMod k (HSub H))) (g : G) (y : TensorIndObj P d 0) :
    tensorIndAug aug (tensorIndAct T P 0 g y) = tensorIndAug aug y := by
  revert y
  refine lin_ext _ _ (fun x y => by rw [act_add', aug_add]) (fun r x => by rw [act_smul', aug_smul])
    (fun x y => by rw [aug_add]) (fun r x => by rw [aug_smul]) ?_
  intro t
  obtain ⟨h1, e1⟩ := act_pure T P 0 g t
  rw [e1, aug_smul, aug_pure, aug_pure]
  have hall : ∀ i, t.deg i = 0 := sum_zero_each t.deg t.sum_eq
  have hk : koszulSign (T.perm g) t.deg = 1 := by
    rw [koszul_eq]
    have : KE (T.perm g) t.deg = 0 := by
      unfold KE
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      simp [hall]
    rw [this, pow_zero]
  rw [hk, Int.cast_one, one_smul]
  have hinv : ∀ j, toK (aug.toFun (castObj P (sum_zero_each _ h1 j)
      ((P.obj (t.deg (T.perm g⁻¹ j))).act (T.sub g (T.perm g⁻¹ j)) (t.vec (T.perm g⁻¹ j))))) =
      toK (aug.toFun (castObj P (sum_zero_each t.deg t.sum_eq (T.perm g⁻¹ j)) (t.vec (T.perm g⁻¹ j)))) := by
    intro j
    unfold toK
    rw [← act_cast]
    exact aug.map_act _ _
  change ((List.finRange d).map fun j => toK (aug.toFun (castObj P (sum_zero_each _ h1 j)
      ((P.obj (t.deg (T.perm g⁻¹ j))).act (T.sub g (T.perm g⁻¹ j)) (t.vec (T.perm g⁻¹ j)))))).prod =
    ((List.finRange d).map fun i => toK (aug.toFun (castObj P (sum_zero_each t.deg t.sum_eq i) (t.vec i)))).prod
  simp only [hinv]
  let e : Fin d ≃ Fin d := ⟨T.perm g⁻¹, T.perm g, perm_inv_right T g, perm_inv_left T g⟩
  exact list_prod_perm (fun i => toK (aug.toFun (castObj P (sum_zero_each t.deg t.sum_eq i) (t.vec i)))) e

/-- The augmentation of the tensor-induced complex as a `kG`-map. -/
def augT {d : ℕ} (T : Transversal H d) {P : GChainComplex k (HSub H)}
    (aug : GLinearMap (P.obj 0) (TrivialGMod k (HSub H))) :
    GLinearMap ((TC T P).obj 0) (TrivialGMod k G) where
  toFun := tensorIndAug aug
  map_add := aug_add aug
  map_smul := aug_smul aug
  map_act g x := aug_act T aug g x

theorem glin_sub {G' : Type} [Group G'] {M N : GMod k G'} (f : GLinearMap M N) (x y : M.carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := by
  rw [sub_eq_add_neg, ← neg_one_smul k y, f.map_add, f.map_smul, neg_one_smul, ← sub_eq_add_neg]

/-- Linear map underlying a `kG`-map. -/
def glin {G' : Type} [Group G'] {M N : GMod k G'} (f : GLinearMap M N) : M.carrier →ₗ[k] N.carrier where
  toFun := f.toFun
  map_add' := f.map_add
  map_smul' := f.map_smul

/-- The image of a `kG`-map as a `kG`-module. -/
def ImG {G' : Type} [Group G'] {E B : GMod k G'} (π : GLinearMap E B) : GMod k G' where
  carrier := LinearMap.range (glin π)
  addCommGroup := inferInstance
  module := inferInstance
  act g y := ⟨B.act g y.1, by
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp y.2
    exact LinearMap.mem_range.mpr ⟨E.act g z, by
      show π.toFun (E.act g z) = _
      rw [π.map_act]; congr 1⟩⟩
  act_one y := Subtype.ext (B.act_one y.1)
  act_mul g₁ g₂ y := Subtype.ext (B.act_mul g₁ g₂ y.1)
  act_add g x y := Subtype.ext (B.act_add g x.1 y.1)
  act_smul g r y := Subtype.ext (B.act_smul g r y.1)

theorem liftThrough {G' : Type} [Group G'] {Pm E B : GMod k G'} (hP : IsGProj Pm) (π : GLinearMap E B)
    (g : GLinearMap Pm B) (hg : ∀ x, ∃ z, π.toFun z = g.toFun x) :
    ∃ h : GLinearMap Pm E, ∀ x, π.toFun (h.toFun x) = g.toFun x := by
  let π' : GLinearMap E (ImG π) :=
    { toFun := fun z => ⟨π.toFun z, LinearMap.mem_range.mpr ⟨z, rfl⟩⟩
      map_add := fun x y => Subtype.ext (π.map_add x y)
      map_smul := fun r x => Subtype.ext (π.map_smul r x)
      map_act := fun a x => Subtype.ext (π.map_act a x) }
  let g' : GLinearMap Pm (ImG π) :=
    { toFun := fun x => ⟨g.toFun x, LinearMap.mem_range.mpr (hg x)⟩
      map_add := fun x y => Subtype.ext (g.map_add x y)
      map_smul := fun r x => Subtype.ext (g.map_smul r x)
      map_act := fun a x => Subtype.ext (g.map_act a x) }
  have hs : Function.Surjective π'.toFun := by
    intro y
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp y.2
    exact ⟨z, Subtype.ext hz⟩
  obtain ⟨h, hh⟩ := hP E (ImG π) π' hs g'
  exact ⟨h, fun x => congrArg Subtype.val (hh x)⟩

theorem lemL {G' : Type} [Group G'] {Q W : GChainComplex k G'} (hQp : ∀ n, IsGProj (Q.obj n))
    (F : ∀ j, GLinearMap (Q.obj j) (W.obj j))
    (hF : ∀ j x, (W.d j).toFun ((F (j + 1)).toFun x) = (F j).toFun ((Q.d j).toFun x))
    (h0 : ∀ x, ∃ y, (W.d 0).toFun y = (F 0).toFun x) :
    ∀ M : ℕ, (∀ j, j < M → ∀ y : (W.obj (j + 1)).carrier, (W.d j).toFun y = 0 →
      ∃ z, (W.d (j + 1)).toFun z = y) →
    ∃ h : GLinearMap (Q.obj M) (W.obj (M + 1)),
      ∀ x, (W.d M).toFun ((F (M + 1)).toFun x - h.toFun ((Q.d M).toFun x)) = 0 := by
  intro M
  induction M with
  | zero =>
    intro _
    obtain ⟨h, hh⟩ := liftThrough (hQp 0) (W.d 0) (F 0) h0
    exact ⟨h, fun x => by rw [glin_sub, hF, hh, sub_self]⟩
  | succ M ih =>
    intro hex
    obtain ⟨h, hh⟩ := ih (fun j hj => hex j (by omega))
    obtain ⟨h', hh'⟩ := liftThrough (hQp (M + 1)) (W.d (M + 1)) ((F (M + 1)).sub (h.comp (Q.d M)))
      (fun x => hex M (by omega) _ (by
        show (W.d M).toFun ((F (M + 1)).toFun x + -(h.toFun ((Q.d M).toFun x))) = 0
        rw [← sub_eq_add_neg]; exact hh x))
    refine ⟨h', fun x => ?_⟩
    rw [glin_sub, hF, hh']
    show (F (M + 1)).toFun ((Q.d (M + 1)).toFun x) - ((F (M + 1)).toFun ((Q.d (M + 1)).toFun x) +
      -(h.toFun ((Q.d M).toFun ((Q.d (M + 1)).toFun x)))) = 0
    rw [Q.d_sq, glin_zero, neg_zero, add_zero, sub_self]

section Lift

variable {Q W : GChainComplex k G} (hQp : ∀ n, IsGProj (Q.obj n))
  (augQ : GLinearMap (Q.obj 0) (TrivialGMod k G)) (hQ0 : ∀ x, augQ.toFun ((Q.d 0).toFun x) = 0)
  (augW : GLinearMap (W.obj 0) (TrivialGMod k G)) (hWs : Function.Surjective augW.toFun)
  (hW0 : ∀ y, augW.toFun y = 0 → ∃ z, (W.d 0).toFun z = y)
  (hWe : ∀ j y, (W.d j).toFun y = 0 → ∃ z, (W.d (j + 1)).toFun z = y)

include hQp augQ hQ0 augW hWs hW0 in
theorem lift_base : ∃ Φ : GLinearMap (Q.obj 0) (W.obj 0), (∀ x, augW.toFun (Φ.toFun x) = augQ.toFun x) ∧
    (∀ x, ∃ y, (W.d 0).toFun y = Φ.toFun ((Q.d 0).toFun x)) := by
  obtain ⟨Φ, hΦ⟩ := liftThrough (hQp 0) augW augQ (fun x => hWs _)
  exact ⟨Φ, hΦ, fun x => hW0 _ (by rw [hΦ, hQ0])⟩

include hQp hWe in
theorem lift_step (j : ℕ) (Φ : GLinearMap (Q.obj j) (W.obj j))
    (hΦ : ∀ x, ∃ y, (W.d j).toFun y = Φ.toFun ((Q.d j).toFun x)) :
    ∃ Φ' : GLinearMap (Q.obj (j + 1)) (W.obj (j + 1)),
      (∀ x, (W.d j).toFun (Φ'.toFun x) = Φ.toFun ((Q.d j).toFun x)) ∧
      (∀ x, ∃ y, (W.d (j + 1)).toFun y = Φ'.toFun ((Q.d (j + 1)).toFun x)) := by
  obtain ⟨Φ', hΦ'⟩ := liftThrough (hQp (j + 1)) (W.d j) (Φ.comp (Q.d j)) hΦ
  refine ⟨Φ', hΦ', fun x => hWe j _ ?_⟩
  rw [hΦ']
  show Φ.toFun ((Q.d j).toFun ((Q.d (j + 1)).toFun x)) = 0
  rw [Q.d_sq, glin_zero]

/-- Inductively chosen comparison maps. -/
noncomputable def stageF : (j : ℕ) → {Φ : GLinearMap (Q.obj j) (W.obj j) //
    ∀ x, ∃ y, (W.d j).toFun y = Φ.toFun ((Q.d j).toFun x)}
  | 0 => ⟨Classical.choose (lift_base hQp augQ hQ0 augW hWs hW0),
      (Classical.choose_spec (lift_base hQp augQ hQ0 augW hWs hW0)).2⟩
  | j + 1 => ⟨Classical.choose (lift_step hQp hWe j (stageF j).1 (stageF j).2),
      (Classical.choose_spec (lift_step hQp hWe j (stageF j).1 (stageF j).2)).2⟩

theorem stageF_comm (j : ℕ) (x : (Q.obj (j + 1)).carrier) :
    (W.d j).toFun ((stageF hQp augQ hQ0 augW hWs hW0 hWe (j + 1)).1.toFun x) =
      (stageF hQp augQ hQ0 augW hWs hW0 hWe j).1.toFun ((Q.d j).toFun x) :=
  (Classical.choose_spec (lift_step hQp hWe j (stageF hQp augQ hQ0 augW hWs hW0 hWe j).1
    (stageF hQp augQ hQ0 augW hWs hW0 hWe j).2)).1 x

theorem stageF_aug (x : (Q.obj 0).carrier) :
    augW.toFun ((stageF hQp augQ hQ0 augW hWs hW0 hWe 0).1.toFun x) = augQ.toFun x :=
  (Classical.choose_spec (lift_base hQp augQ hQ0 augW hWs hW0)).1 x

end Lift

theorem lift_exists {d : ℕ} (T : Transversal H d) (P : GChainComplex k (HSub H))
    (hP : IsKSplitProjRes P (TrivialGMod k (HSub H))) (Q : GChainComplex k G)
    (hQ : IsProjRes Q (TrivialGMod k G)) : Nonempty (ComparisonLift T P Q hP.aug hQ.aug) := by
  obtain ⟨hs, h0, he⟩ := part2b k G H d P hP
  have hQ0 : ∀ x, hQ.aug.toFun ((Q.d 0).toFun x) = 0 := fun x => (hQ.exact_zero _).mpr ⟨x, rfl⟩
  let St := stageF (W := TC T P) hQ.proj hQ.aug hQ0 (augT T hP.aug) hs (fun y hy => (h0 y).mp hy)
    (fun j y hy => (he j y).mp hy)
  exact ⟨{ toFun := fun m x => (St m).1.toFun x
           map_add := fun m x y => (St m).1.map_add x y
           map_smul := fun m r x => (St m).1.map_smul r x
           map_act := fun m g x => (St m).1.map_act g x
           comm := fun m x => stageF_comm (W := TC T P) hQ.proj hQ.aug hQ0 (augT T hP.aug) hs
             (fun y hy => (h0 y).mp hy) (fun j y hy => (he j y).mp hy) m x
           lifts_aug := fun x => stageF_aug (W := TC T P) hQ.proj hQ.aug hQ0 (augT T hP.aug) hs
             (fun y hy => (h0 y).mp hy) (fun j y hy => (he j y).mp hy) x }⟩

end OMA.H117070

namespace OMA.H117070

variable {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}

/-- `D` kills the cycles (degree `0`: the boundaries). -/
def KillCyc {W : GChainComplex k G} {Mo : GMod k G} : ∀ {N : ℕ}, GLinearMap (W.obj N) Mo → Prop
  | 0, D => ∀ z, D.toFun ((W.d 0).toFun z) = 0
  | M + 1, D => ∀ y, (W.d M).toFun y = 0 → D.toFun y = 0

theorem killCyc_ex {W : GChainComplex k G} {Mo : GMod k G} (N : ℕ) (D : GLinearMap (W.obj N) Mo)
    (hDb : ∀ z, D.toFun ((W.d N).toFun z) = 0)
    (hexW : ∀ j y, (W.d j).toFun y = 0 → ∃ z, (W.d (j + 1)).toFun z = y) : KillCyc D := by
  cases N with
  | zero => exact hDb
  | succ M => intro y hy; obtain ⟨z, rfl⟩ := hexW M y hy; exact hDb z

theorem cob_general {Q W : GChainComplex k G} {Mo : GMod k G} (hQp : ∀ n, IsGProj (Q.obj n))
    (F : ∀ j, GLinearMap (Q.obj j) (W.obj j))
    (hF : ∀ j x, (W.d j).toFun ((F (j + 1)).toFun x) = (F j).toFun ((Q.d j).toFun x))
    (h0 : ∀ x, ∃ y, (W.d 0).toFun y = (F 0).toFun x) (N : ℕ)
    (hex : ∀ j, j + 1 < N → ∀ y : (W.obj (j + 1)).carrier, (W.d j).toFun y = 0 →
      ∃ z, (W.d (j + 1)).toFun z = y)
    (D : GLinearMap (W.obj N) Mo) (hD : KillCyc D) (A : GLinearMap (Q.obj N) Mo)
    (hA : ∀ x, A.toFun x = D.toFun ((F N).toFun x)) : IsCoboundary A := by
  cases N with
  | zero =>
    intro x; rw [hA]; obtain ⟨y, hy⟩ := h0 x; rw [← hy]; exact hD y
  | succ M =>
    obtain ⟨h, hh⟩ := lemL hQp F hF h0 M (fun j hj => hex j (by omega))
    refine ⟨D.comp h, fun x => ?_⟩
    have := hD _ (hh x)
    rw [glin_sub, sub_eq_zero] at this
    rw [hA]; exact this

/-- The tensor power cochain as a `kG`-map. -/
def ctpG {d n : ℕ} (T : Transversal H d) {P : GChainComplex k (HSub H)}
    (α : GLinearMap (P.obj n) (TrivialGMod k (HSub H))) :
    GLinearMap ((TC T P).obj (n * d)) (DetSignGMod (k := k) T n) where
  toFun := cocycleTensorPow α
  map_add := ctp_add α
  map_smul := ctp_smul α
  map_act g x := ctp_act T α g x

theorem diff_sub' {d m : ℕ} (C : GChainComplex k (HSub H)) (x y : TensorIndObj C d (m + 1)) :
    tensorIndDiff C m (x - y) = tensorIndDiff C m x - tensorIndDiff C m y := by
  rw [sub_eq_add_neg, diff_add, tneg_eq, diff_smul, ← tneg_eq, ← sub_eq_add_neg]

theorem act_sub' {d : ℕ} (T : Transversal H d) (C : GChainComplex k (HSub H)) (m : ℕ) (g : G) (x y) :
    tensorIndAct T C m g (x - y) = tensorIndAct T C m g x - tensorIndAct T C m g y := by
  rw [sub_eq_add_neg, act_add', tneg_eq, act_smul', ← tneg_eq, ← sub_eq_add_neg]

theorem aug_sub' {d : ℕ} {P : GChainComplex k (HSub H)} (aug : GLinearMap (P.obj 0) (TrivialGMod k (HSub H)))
    (x y : TensorIndObj P d 0) : tensorIndAug aug (x - y) = tensorIndAug aug x - tensorIndAug aug y := by
  rw [sub_eq_add_neg, aug_add, tneg_eq, aug_smul, sub_eq_add_neg]
  congr 1
  show (-1 : k) * _ = _
  ring

theorem ctp_sub' {d n : ℕ} {P : GChainComplex k (HSub H)} (α : GLinearMap (P.obj n) (TrivialGMod k (HSub H)))
    (x y : TensorIndObj P d (n * d)) :
    cocycleTensorPow α (x - y) = cocycleTensorPow α x - cocycleTensorPow α y := by
  rw [sub_eq_add_neg, ctp_add, tneg_eq, ctp_smul, sub_eq_add_neg]
  congr 1
  show (-1 : k) * _ = _
  ring

/-- Difference of two comparison lifts as a family of `kG`-maps. -/
def liftDiff {d : ℕ} {T : Transversal H d} {P : GChainComplex k (HSub H)} {Q : GChainComplex k G}
    {augP : GLinearMap (P.obj 0) (TrivialGMod k (HSub H))} {augQ : GLinearMap (Q.obj 0) (TrivialGMod k G)}
    (Φ Φ' : ComparisonLift T P Q augP augQ) (j : ℕ) : GLinearMap (Q.obj j) ((TC T P).obj j) where
  toFun x := Φ.toFun j x - Φ'.toFun j x
  map_add x y := by
    show Φ.toFun j (x + y) - Φ'.toFun j (x + y) = (Φ.toFun j x - Φ'.toFun j x) + (Φ.toFun j y - Φ'.toFun j y)
    rw [Φ.map_add, Φ'.map_add]; abel
  map_smul r x := by
    show Φ.toFun j (r • x) - Φ'.toFun j (r • x) = r • (Φ.toFun j x - Φ'.toFun j x)
    rw [Φ.map_smul, Φ'.map_smul, smul_sub]
  map_act g x := by
    show Φ.toFun j _ - Φ'.toFun j _ = tensorIndAct T P j g (Φ.toFun j x - Φ'.toFun j x)
    rw [Φ.map_act, Φ'.map_act, act_sub']

theorem two_lifts {d n : ℕ} (T : Transversal H d) (P : GChainComplex k (HSub H))
    (hP : IsKSplitProjRes P (TrivialGMod k (HSub H))) (Q : GChainComplex k G)
    (hQ : IsProjRes Q (TrivialGMod k G)) (Φ Φ' : ComparisonLift T P Q hP.aug hQ.aug)
    (α : Cocycle P (TrivialGMod k (HSub H)) n) (N1 N2 : Cocycle Q (DetSignGMod T n) (n * d))
    (h1 : ∀ x, N1.map.toFun x = evensNormFun Φ α x) (h2 : ∀ x, N2.map.toFun x = evensNormFun Φ' α x) :
    CohomRel N1 N2 := by
  obtain ⟨_, h0e, he⟩ := part2b k G H d P hP
  refine cob_general (W := TC T P) hQ.proj (liftDiff Φ Φ') (fun j x => ?_) (fun x => ?_) (n * d)
    (fun j _ y hy => (he j y).mp hy) (ctpG T α.map)
    (killCyc_ex (W := TC T P) _ _ (fun z => ctp_diff α z) (fun j y hy => (he j y).mp hy)) _ (fun x => ?_)
  · show tensorIndDiff P j (Φ.toFun (j + 1) x - Φ'.toFun (j + 1) x) =
      Φ.toFun j ((Q.d j).toFun x) - Φ'.toFun j ((Q.d j).toFun x)
    rw [diff_sub', Φ.comm, Φ'.comm]
  · refine (h0e _).mp ?_
    show tensorIndAug hP.aug (Φ.toFun 0 x - Φ'.toFun 0 x) = 0
    rw [aug_sub', Φ.lifts_aug, Φ'.lifts_aug]
    exact sub_self (toK (H := H) (hQ.aug.toFun x))
  · show N1.map.toFun x + -N2.map.toFun x = cocycleTensorPow α.map (Φ.toFun (n * d) x - Φ'.toFun (n * d) x)
    rw [h1, h2, ctp_sub']
    exact (sub_eq_add_neg (evensNormFun Φ α x) (evensNormFun Φ' α x)).symm

theorem ctp_tmapP {d n : ℕ} {C D : GChainComplex k (HSub H)} (F : KMap C D)
    (α : GLinearMap (D.obj n) (TrivialGMod k (HSub H))) (α' : GLinearMap (C.obj n) (TrivialGMod k (HSub H)))
    (hα : ∀ x, α'.toFun x = α.toFun (F.f n x)) (z : TensorIndObj C d (n * d)) :
    cocycleTensorPow α ((tmapP (fun _ : Fin d => F)).apply z) = cocycleTensorPow α' z := by
  revert z
  refine lin_ext _ _ (fun x y => by rw [ap_add, ctp_add]) (fun r x => by rw [ap_smul, ctp_smul])
    (fun x y => by rw [ctp_add]) (fun r x => by rw [ctp_smul]) ?_
  intro t
  rw [ap_pure]
  change cocycleTensorPow α ((1 : k) • tensorPure ⟨t.deg, t.sum_eq, fun j => F.f (t.deg j) (t.vec j)⟩) = _
  rw [one_smul, ctp_pure, ctp_pure]
  by_cases hall : ∀ i : Fin d, t.deg i = n
  · rw [dif_pos hall, dif_pos hall]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    show α.toFun (castObj D (hall i) (F.f (t.deg i) (t.vec i))) = α'.toFun (castObj C (hall i) (t.vec i))
    rw [← kmap_cast, hα]
  · rw [dif_neg hall, dif_neg hall]

theorem aug_tmap {d : ℕ} {P P' : GChainComplex k (HSub H)} (ψ : GChainMap P P')
    (aug : GLinearMap (P.obj 0) (TrivialGMod k (HSub H))) (aug' : GLinearMap (P'.obj 0) (TrivialGMod k (HSub H)))
    (hψ : ∀ x, aug'.toFun ((ψ.f 0).toFun x) = aug.toFun x) (z : TensorIndObj P d 0) :
    tensorIndAug aug' (tensorIndMap ψ 0 z) = tensorIndAug aug z := by
  revert z
  refine lin_ext _ _ (fun x y => by rw [tmap_add, aug_add]) (fun r x => by rw [tmap_smul, aug_smul])
    (fun x y => by rw [aug_add]) (fun r x => by rw [aug_smul]) ?_
  intro t
  rw [tmap_pure, aug_pure, aug_pure]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  show aug'.toFun (castObj P' _ ((ψ.f (t.deg i)).toFun (t.vec i))) = aug.toFun (castObj P _ (t.vec i))
  rw [← phi_cast_eq, hψ]

/-- Composite comparison lift `⊗ψ ∘ Φ`. -/
def compLift {d : ℕ} {T : Transversal H d} {P P' : GChainComplex k (HSub H)} {Q : GChainComplex k G}
    {augP : GLinearMap (P.obj 0) (TrivialGMod k (HSub H))} {augP' : GLinearMap (P'.obj 0) (TrivialGMod k (HSub H))}
    {augQ : GLinearMap (Q.obj 0) (TrivialGMod k G)} (ψ : GChainMap P P')
    (hψ : ∀ x, augP'.toFun ((ψ.f 0).toFun x) = augP.toFun x)
    (Φ : ComparisonLift T P Q augP augQ) : ComparisonLift T P' Q augP' augQ where
  toFun m x := tensorIndMap ψ m (Φ.toFun m x)
  map_add m x y := by rw [Φ.map_add, tmap_add]
  map_smul m r x := by rw [Φ.map_smul, tmap_smul]
  map_act m g x := by rw [Φ.map_act, tmap_act]
  comm m x := by rw [tmap_diff, Φ.comm]
  lifts_aug x := by rw [aug_tmap ψ augP augP' hψ, Φ.lifts_aug]

end OMA.H117070

namespace OMA.H117070

variable {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}

def cZ (n' j : ℕ) : ℕ := if j = n' + 1 then 2 else if j = n' then 1 else 0

theorem cZ_top (n' : ℕ) : cZ n' (n' + 1) = 2 := by simp [cZ]
theorem cZ_mid (n' : ℕ) : cZ n' n' = 1 := by simp [cZ]
theorem cZ_other (n' j : ℕ) (h1 : j ≠ n' + 1) (h2 : j ≠ n') : cZ n' j = 0 := by simp [cZ, h1, h2]

/-- The path-object complex: `k²` in degree `n'+1`, `k` in degree `n'`. -/
def ZG (k : Type) [CommRing k] {G : Type} [Group G] (H : SubgroupPred G) (n' j : ℕ) : GMod k (HSub H) where
  carrier := Fin (cZ n' j) → k
  addCommGroup := inferInstance
  module := inferInstance
  act _ x := x
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_add _ _ _ := rfl
  act_smul _ _ _ := rfl

theorem fin_lt_top {n' j : ℕ} (h : j = n' + 1) (i : ℕ) (hi : i < 2) : i < cZ n' j := by
  subst h; rw [cZ_top]; exact hi

theorem fin_lt_mid {n' j : ℕ} (h : j = n') : 0 < cZ n' j := by
  subst h; rw [cZ_mid]; exact Nat.one_pos

def dZf (n' j : ℕ) (x : Fin (cZ n' (j + 1)) → k) : Fin (cZ n' j) → k :=
  if h : j = n' then fun _ => x ⟨0, fin_lt_top (by rw [h]) 0 (by norm_num)⟩ -
    x ⟨1, fin_lt_top (by rw [h]) 1 (by norm_num)⟩ else 0

theorem dZf_add (n' j : ℕ) (x y : Fin (cZ n' (j + 1)) → k) :
    dZf n' j (x + y) = dZf n' j x + dZf n' j y := by
  unfold dZf; split_ifs
  · funext i; simp only [Pi.add_apply]; ring
  · simp

theorem dZf_smul (n' j : ℕ) (r : k) (x : Fin (cZ n' (j + 1)) → k) :
    dZf n' j (r • x) = r • dZf n' j x := by
  unfold dZf; split_ifs
  · funext i; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · simp

def ZC (k : Type) [CommRing k] {G : Type} [Group G] (H : SubgroupPred G) (n' : ℕ) :
    GChainComplex k (HSub H) where
  obj := ZG k H n'
  d j :=
    { toFun := dZf n' j
      map_add := fun x y => dZf_add n' j x y
      map_smul := fun r x => dZf_smul n' j r x
      map_act := fun _ _ => rfl }
  d_sq j x := by
    show dZf n' j (dZf n' (j + 1) x) = 0
    by_cases h : j = n'
    · have h' : j + 1 ≠ n' := by omega
      unfold dZf
      simp only [h, dite_true]
      funext i; simp
    · unfold dZf; simp [h]

end OMA.H117070

namespace OMA.H117070

variable {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}

def e0Z (n' : ℕ) : GLinearMap ((ZC k H n').obj (n' + 1)) (TrivialGMod k (HSub H)) where
  toFun x := (show Fin (cZ n' (n' + 1)) → k from x) ⟨0, by rw [cZ_top]; norm_num⟩
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_act _ _ := rfl

def e1Z (n' : ℕ) : GLinearMap ((ZC k H n').obj (n' + 1)) (TrivialGMod k (HSub H)) where
  toFun x := (show Fin (cZ n' (n' + 1)) → k from x) ⟨1, by rw [cZ_top]; norm_num⟩
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_act _ _ := rfl

theorem dZf_top (n' : ℕ) (x : Fin (cZ n' (n' + 1 + 1)) → k) : dZf n' (n' + 1) x = 0 := by
  unfold dZf; rw [dif_neg (by omega)]

def c0Z (n' : ℕ) : Cocycle (ZC k H n') (TrivialGMod k (HSub H)) (n' + 1) :=
  ⟨e0Z n', fun x => by
    exact congrFun (dZf_top n' x) _⟩

def c1Z (n' : ℕ) : Cocycle (ZC k H n') (TrivialGMod k (HSub H)) (n' + 1) :=
  ⟨e1Z n', fun x => by
    exact congrFun (dZf_top n' x) _⟩

section FZ
variable {P : GChainComplex k (HSub H)} (n' : ℕ) (α α' : GLinearMap (P.obj (n' + 1)) (TrivialGMod k (HSub H)))
  (β : GLinearMap (P.obj n') (TrivialGMod k (HSub H)))

def fZf (j : ℕ) (p : (P.obj j).carrier) : Fin (cZ n' j) → k :=
  if h1 : j = n' + 1 then fun i => if i.val = 0 then toK (α.toFun (castObj P h1 p))
    else toK (α'.toFun (castObj P h1 p))
  else if h2 : j = n' then fun _ => toK (β.toFun (castObj P h2 p)) else 0

theorem fZf_add (j : ℕ) (p q : (P.obj j).carrier) :
    fZf n' α α' β j (p + q) = fZf n' α α' β j p + fZf n' α α' β j q := by
  unfold fZf; split_ifs with h1 h2
  · funext i; simp only [Pi.add_apply, castObj_add]; split_ifs
    · exact α.map_add _ _
    · exact α'.map_add _ _
  · funext i; simp only [Pi.add_apply, castObj_add]; exact β.map_add _ _
  · simp

theorem fZf_smul (j : ℕ) (r : k) (p : (P.obj j).carrier) :
    fZf n' α α' β j (r • p) = r • fZf n' α α' β j p := by
  unfold fZf; split_ifs with h1 h2
  · funext i; simp only [Pi.smul_apply, castObj_smul]; split_ifs
    · exact α.map_smul _ _
    · exact α'.map_smul _ _
  · funext i; simp only [Pi.smul_apply, castObj_smul]; exact β.map_smul _ _
  · simp

theorem fZf_act (j : ℕ) (g : HSub H) (p : (P.obj j).carrier) :
    fZf n' α α' β j ((P.obj j).act g p) = fZf n' α α' β j p := by
  unfold fZf; split_ifs with h1 h2
  · funext i; split_ifs
    · unfold toK; rw [← act_cast]; exact α.map_act _ _
    · unfold toK; rw [← act_cast]; exact α'.map_act _ _
  · funext i; unfold toK; rw [← act_cast]; exact β.map_act _ _
  · rfl

theorem fZf_comm (hα : ∀ x, α.toFun ((P.d (n' + 1)).toFun x) = 0)
    (hα' : ∀ x, α'.toFun ((P.d (n' + 1)).toFun x) = 0)
    (hβ : ∀ x, toK (α.toFun x) - toK (α'.toFun x) = toK (β.toFun ((P.d n').toFun x)))
    (j : ℕ) (p : (P.obj (j + 1)).carrier) :
    dZf n' j (fZf n' α α' β (j + 1) p) = fZf n' α α' β j ((P.d j).toFun p) := by
  by_cases hj : j = n'
  · subst hj
    unfold dZf
    rw [dif_pos rfl]
    funext i
    unfold fZf
    rw [dif_pos rfl, dif_neg (by omega), dif_pos rfl]
    simp only [if_true, one_ne_zero, if_false]
    exact hβ p
  · by_cases hj2 : j = n' + 1
    · subst hj2
      unfold dZf fZf
      rw [dif_neg hj, dif_pos rfl]
      funext i
      split_ifs
      · exact (hα p).symm
      · exact (hα' p).symm
    · unfold dZf fZf
      rw [dif_neg hj, dif_neg hj2, dif_neg hj]

def fZ (hα : ∀ x, α.toFun ((P.d (n' + 1)).toFun x) = 0)
    (hα' : ∀ x, α'.toFun ((P.d (n' + 1)).toFun x) = 0)
    (hβ : ∀ x, toK (α.toFun x) - toK (α'.toFun x) = toK (β.toFun ((P.d n').toFun x))) :
    GChainMap P (ZC k H n') where
  f j := ⟨fZf n' α α' β j, fZf_add n' α α' β j, fZf_smul n' α α' β j, fZf_act n' α α' β j⟩
  comm j p := fZf_comm n' α α' β hα hα' hβ j p

end FZ

end OMA.H117070

namespace OMA.H117070

variable {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}

def uZf (n' j : ℕ) (x : Fin (cZ n' j) → k) : Fin (cZ n' j) → k :=
  if h : j = n' + 1 then fun _ => x ⟨0, fin_lt_top h 0 (by norm_num)⟩ else 0

def sZf (n' j : ℕ) (x : Fin (cZ n' j) → k) : Fin (cZ n' (j + 1)) → k :=
  if h : j = n' then fun i => if i.val = 0 then 0 else x ⟨0, fin_lt_mid h⟩ else 0

theorem uZ_comm (n' j : ℕ) (x : Fin (cZ n' (j + 1)) → k) :
    dZf n' j (uZf n' (j + 1) x) = uZf n' j (dZf n' j x) := by
  funext i
  unfold dZf uZf
  by_cases h1 : j = n'
  · subst h1; simp
  · by_cases h2 : j = n' + 1
    · subst h2; simp
    · simp [h1, h2]

theorem uZ_succ (n' j : ℕ) (x : Fin (cZ n' (j + 1)) → k) :
    uZf n' (j + 1) x - x = dZf n' (j + 1) (sZf n' (j + 1) x) + sZf n' j (dZf n' j x) := by
  funext i
  obtain ⟨iv, hi⟩ := i
  by_cases h1 : j = n'
  · subst h1
    have hi' : iv < 2 := by rwa [cZ_top] at hi
    unfold uZf sZf dZf
    interval_cases iv <;> simp
  · by_cases h2 : j + 1 = n'
    · subst h2
      have hi' : iv < 1 := by rwa [cZ_mid] at hi
      unfold uZf sZf dZf
      interval_cases iv
      simp
    · have : cZ n' (j + 1) = 0 := cZ_other n' (j + 1) (by omega) h2
      rw [this] at hi; omega

theorem uZ_zero (n' : ℕ) (x : Fin (cZ n' 0) → k) :
    uZf n' 0 x - x = dZf n' 0 (sZf n' 0 x) := by
  funext i
  obtain ⟨iv, hi⟩ := i
  by_cases h2 : 0 = n'
  · subst h2
    have hi' : iv < 1 := by rwa [cZ_mid] at hi
    unfold uZf sZf dZf
    interval_cases iv
    simp
  · have : cZ n' 0 = 0 := cZ_other n' 0 (by omega) h2
    rw [this] at hi; omega

theorem uZf_add (n' j : ℕ) (x y : Fin (cZ n' j) → k) : uZf n' j (x + y) = uZf n' j x + uZf n' j y := by
  unfold uZf; split_ifs
  · funext i; rfl
  · simp

theorem uZf_smul (n' j : ℕ) (r : k) (x : Fin (cZ n' j) → k) : uZf n' j (r • x) = r • uZf n' j x := by
  unfold uZf; split_ifs
  · funext i; rfl
  · simp

theorem sZf_add (n' j : ℕ) (x y : Fin (cZ n' j) → k) : sZf n' j (x + y) = sZf n' j x + sZf n' j y := by
  unfold sZf; split_ifs
  · funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  · simp

theorem sZf_smul (n' j : ℕ) (r : k) (x : Fin (cZ n' j) → k) : sZf n' j (r • x) = r • sZf n' j x := by
  unfold sZf; split_ifs
  · funext i; simp only [Pi.smul_apply]; split_ifs <;> simp
  · simp

def uZ (n' : ℕ) : KMap (ZC k H n') (ZC k H n') where
  f := uZf n'
  add j x y := uZf_add n' j x y
  smul j r x := uZf_smul n' j r x

def sZ (n' : ℕ) : KHtp (ZC k H n') (ZC k H n') where
  f := sZf n'
  add j x y := sZf_add n' j x y
  smul j r x := sZf_smul n' j r x

theorem uZf_ne (n' j : ℕ) (h : j ≠ n' + 1) (x : Fin (cZ n' j) → k) : uZf n' j x = 0 := by
  unfold uZf; rw [dif_neg h]

theorem cob_of_eq {Q : GChainComplex k G} {Mo : GMod k G} (N : ℕ) (A : GLinearMap (Q.obj N) Mo)
    (hA : ∀ x, A.toFun x = 0) : IsCoboundary A := by
  cases N with
  | zero => exact hA
  | succ M => exact ⟨GLinearMap.zero _ _, fun x => by rw [hA]; rfl⟩

theorem killCyc_htpy {d : ℕ} (T : Transversal H d) {C : GChainComplex k (HSub H)} {Mo : GMod k G} (N : ℕ)
    (D : GLinearMap ((TC T C).obj N) Mo) (hDb : ∀ z, D.toFun (tensorIndDiff C N z) = 0)
    (X : ∀ m, TensorIndObj C d m → TensorIndObj C d m)
    (S : ∀ m, TensorIndObj C d m → TensorIndObj C d (m + 1)) (hS : HtpId C d X S)
    (hS0 : ∀ m, S m 0 = 0) (hDX : ∀ y, D.toFun (X N y) = 0) : KillCyc D := by
  cases N with
  | zero => exact hDb
  | succ M =>
    intro y hy
    change TensorIndObj C d (M + 1) at y
    have h := hS.2 M y
    have hy' : tensorIndDiff C M y = 0 := hy
    rw [hy', hS0, add_zero] at h
    have e : y = X (M + 1) y - tensorIndDiff C (M + 1) (S (M + 1) y) := by rw [← h]; abel
    have key := glin_sub D (X (M + 1) y) (tensorIndDiff C (M + 1) (S (M + 1) y))
    rw [hDX, hDb, sub_zero] at key
    conv_lhs => rw [e]
    exact key

theorem exact_htpy {d : ℕ} {C : GChainComplex k (HSub H)}
    (X : ∀ m, TensorIndObj C d m → TensorIndObj C d m)
    (S : ∀ m, TensorIndObj C d m → TensorIndObj C d (m + 1)) (hS : HtpId C d X S)
    (hS0 : ∀ m, S m 0 = 0) (m : ℕ) (hX : ∀ y, X (m + 1) y = 0) (y : TensorIndObj C d (m + 1))
    (hy : tensorIndDiff C m y = 0) : ∃ z, tensorIndDiff C (m + 1) z = y := by
  have h := hS.2 m y
  rw [hy, hS0, add_zero, hX, zero_sub] at h
  exact ⟨(-1 : k) • S (m + 1) y, by rw [diff_smul, ← h, ← tneg_eq, neg_neg]⟩

theorem exact0_htpy {d : ℕ} {C : GChainComplex k (HSub H)}
    (X : ∀ m, TensorIndObj C d m → TensorIndObj C d m)
    (S : ∀ m, TensorIndObj C d m → TensorIndObj C d (m + 1)) (hS : HtpId C d X S)
    (hX : ∀ y, X 0 y = 0) (y : TensorIndObj C d 0) : ∃ z, tensorIndDiff C 0 z = y := by
  have h := hS.1 y
  rw [hX, zero_sub] at h
  exact ⟨(-1 : k) • S 0 y, by rw [diff_smul, ← h, ← tneg_eq, neg_neg]⟩

theorem U_vanish {d : ℕ} (n' m : ℕ) (hm : m ≠ (n' + 1) * d) (y : TensorIndObj (ZC k H n') d m) :
    (tmapP (fun _ : Fin d => uZ (H := H) n')).apply y = 0 := by
  revert y
  refine lin_ext _ (fun _ => 0) (fun x y => by rw [ap_add]) (fun r x => by rw [ap_smul])
    (fun x y => by simp) (fun r x => by simp) ?_
  intro t
  have hex : ∃ j, t.deg j ≠ n' + 1 := by
    by_contra hall
    push Not at hall
    have h1 : ((List.finRange d).map t.deg).sum = (n' + 1) * d := by
      rw [← Fin.sum_univ_def, Finset.sum_congr rfl (fun j _ => hall j)]
      simp [mul_comm]
    exact hm (t.sum_eq.symm.trans h1)
  obtain ⟨j, hj⟩ := hex
  rw [ap_pure, pure_zero_comp _ _ _ j ?_, smul_zero]
  exact uZf_ne n' _ hj _

theorem ctp_congr {d n : ℕ} {P : GChainComplex k (HSub H)}
    (α α' : GLinearMap (P.obj n) (TrivialGMod k (HSub H))) (h : ∀ x, α.toFun x = α'.toFun x) :
    α = α' := by
  cases α; cases α'
  congr
  funext x; exact h x

theorem ctp_d0 {n : ℕ} {P : GChainComplex k (HSub H)}
    (α α' : GLinearMap (P.obj n) (TrivialGMod k (HSub H))) (z : TensorIndObj P 0 (n * 0)) :
    cocycleTensorPow α z = cocycleTensorPow α' z := by
  revert z
  refine lin_ext _ _ (fun x y => by rw [ctp_add]) (fun r x => by rw [ctp_smul])
    (fun x y => by rw [ctp_add]) (fun r x => by rw [ctp_smul]) ?_
  intro t
  rw [ctp_pure, ctp_pure, dif_pos (fun i => i.elim0), dif_pos (fun i => i.elim0)]
  rfl

end OMA.H117070

namespace OMA.H117070

variable {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}

theorem coh_inv {d n : ℕ} (T : Transversal H d) (P : GChainComplex k (HSub H))
    (hP : IsKSplitProjRes P (TrivialGMod k (HSub H))) (Q : GChainComplex k G)
    (hQ : IsProjRes Q (TrivialGMod k G)) (Φ : ComparisonLift T P Q hP.aug hQ.aug)
    (α α' : Cocycle P (TrivialGMod k (HSub H)) n) (N1 N2 : Cocycle Q (DetSignGMod T n) (n * d))
    (h1 : ∀ x, N1.map.toFun x = evensNormFun Φ α x) (h2 : ∀ x, N2.map.toFun x = evensNormFun Φ α' x)
    (hc : CohomRel α α') : CohomRel N1 N2 := by
  have eqcase : (∀ z : TensorIndObj P d (n * d), cocycleTensorPow α.map z = cocycleTensorPow α'.map z) →
      CohomRel N1 N2 := by
    intro hz
    refine cob_of_eq _ _ (fun x => ?_)
    show N1.map.toFun x + -N2.map.toFun x = 0
    rw [h1, h2]
    unfold evensNormFun
    rw [hz]
    exact add_neg_cancel (cocycleTensorPow α'.map (Φ.toFun (n * d) x))
  cases n with
  | zero =>
    apply eqcase
    have : α.map = α'.map := ctp_congr (d := 0) _ _ (fun x => by
      have := hc x
      exact add_neg_eq_zero.mp this)
    intro z; rw [this]
  | succ n' =>
    cases d with
    | zero => exact eqcase (fun z => ctp_d0 _ _ z)
    | succ d' =>
      obtain ⟨β, hβ⟩ := hc
      have hβ' : ∀ x, toK (α.map.toFun x) - toK (α'.map.toFun x) = toK (β.toFun ((P.d n').toFun x)) := by
        intro x; rw [← hβ x]; exact sub_eq_add_neg _ _
      let f := fZ n' α.map α'.map β α.is_cocycle α'.is_cocycle hβ'
      let F : ∀ j, GLinearMap (Q.obj j) ((TC T (ZC k H n')).obj j) := fun j =>
        { toFun := fun x => tensorIndMap f j (Φ.toFun j x)
          map_add := fun x y => by
            show tensorIndMap f j (Φ.toFun j (x + y)) = _
            rw [Φ.map_add, tmap_add]; rfl
          map_smul := fun r x => by
            show tensorIndMap f j (Φ.toFun j (r • x)) = _
            rw [Φ.map_smul, tmap_smul]; rfl
          map_act := fun g x => by
            show tensorIndMap f j (Φ.toFun j _) = _
            rw [Φ.map_act, tmap_act]; rfl }
      obtain ⟨S, _, Ss, hS⟩ := tens_htpy (d := d' + 1) (uZ (k := k) (H := H) n') (fun j x => uZ_comm (k := k) n' j x)
        (sZ (k := k) (H := H) n') (fun x => uZ_zero (k := k) n' x) (fun j x => uZ_succ (k := k) n' j x)
      have hS0 : ∀ m, S m 0 = 0 := fun m => by have h := Ss m 0 0; rwa [zero_smul, zero_smul] at h
      have hNpos : (n' + 1) * (d' + 1) ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
      refine cob_general (W := TC T (ZC k H n')) hQ.proj F (fun j x => ?_) (fun x => ?_) _
        (fun j hj y hy => ?_) ((ctpG T (c0Z (H := H) n').map).sub (ctpG T (c1Z n').map))
        (killCyc_htpy T _ _ (fun z => ?_) _ S hS hS0 (fun y => ?_)) (N1.map.sub N2.map) (fun x => ?_)
      · show tensorIndDiff (ZC k H n') j (tensorIndMap f (j + 1) (Φ.toFun (j + 1) x)) =
          tensorIndMap f j (Φ.toFun j ((Q.d j).toFun x))
        rw [tmap_diff, Φ.comm]
      · exact exact0_htpy _ S hS (fun y => U_vanish n' 0 (fun h => hNpos h.symm) y) _
      · exact exact_htpy _ S hS hS0 j (fun y => U_vanish n' (j + 1) (by omega) y) y hy
      · have a0 : cocycleTensorPow (e0Z (k := k) (H := H) n') (tensorIndDiff _ _ z) = 0 := ctp_diff (c0Z n') z
        have a1 : cocycleTensorPow (e1Z (k := k) (H := H) n') (tensorIndDiff _ _ z) = 0 := ctp_diff (c1Z n') z
        show cocycleTensorPow (e0Z n') (tensorIndDiff _ _ z) + -cocycleTensorPow (e1Z n') (tensorIndDiff _ _ z) = (0 : k)
        rw [a0, a1, neg_zero, add_zero]
      · have b0 : cocycleTensorPow (e0Z (k := k) (H := H) n') ((tmapP (fun _ : Fin (d' + 1) => uZ n')).apply y) =
            cocycleTensorPow (e0Z n') y := ctp_tmapP (uZ n') (e0Z n') (e0Z n') (fun x => by
              show x ⟨0, _⟩ = uZf n' (n' + 1) x ⟨0, _⟩
              unfold uZf; rw [dif_pos rfl]) y
        have b1 : cocycleTensorPow (e1Z (k := k) (H := H) n') ((tmapP (fun _ : Fin (d' + 1) => uZ n')).apply y) =
            cocycleTensorPow (e0Z n') y := ctp_tmapP (uZ n') (e1Z n') (e0Z n') (fun x => by
              show x ⟨0, _⟩ = uZf n' (n' + 1) x ⟨1, _⟩
              unfold uZf; rw [dif_pos rfl]) y
        show cocycleTensorPow (e0Z n') ((tmapP (fun _ : Fin (d' + 1) => uZ n')).apply y) +
          -cocycleTensorPow (e1Z n') ((tmapP (fun _ : Fin (d' + 1) => uZ n')).apply y) = (0 : k)
        rw [b0, b1, add_neg_cancel]
      · have c1 : N1.map.toFun x = cocycleTensorPow (e0Z n') (tensorIndMap f _ (Φ.toFun _ x)) := by
          rw [h1]; unfold evensNormFun; rw [tmap_eq]
          exact (ctp_tmapP (KMap.ofChain f) (e0Z n') α.map (fun x => by
            show α.map.toFun x = fZf n' α.map α'.map β (n' + 1) x ⟨0, _⟩
            unfold fZf; rw [dif_pos rfl]; rfl) _).symm
        have c2 : N2.map.toFun x = cocycleTensorPow (e1Z n') (tensorIndMap f _ (Φ.toFun _ x)) := by
          rw [h2]; unfold evensNormFun; rw [tmap_eq]
          exact (ctp_tmapP (KMap.ofChain f) (e1Z n') α'.map (fun x => by
            show α'.map.toFun x = fZf n' α.map α'.map β (n' + 1) x ⟨1, _⟩
            unfold fZf; rw [dif_pos rfl]; rfl) _).symm
        show N1.map.toFun x + -N2.map.toFun x =
          cocycleTensorPow (e0Z n') (tensorIndMap f _ (Φ.toFun _ x)) +
            -cocycleTensorPow (e1Z n') (tensorIndMap f _ (Φ.toFun _ x))
        rw [c1, c2]
        rfl

end OMA.H117070

namespace OMA.H117070

theorem part3 : ∀ (k : Type) [CommRing k] (G : Type) [Group G] (H : SubgroupPred G) (d : ℕ)
      (T : Transversal H d)
      (P : GChainComplex k (HSub H)) (hP : IsKSplitProjRes P (TrivialGMod k (HSub H)))
      (Q : GChainComplex k G) (hQ : IsProjRes Q (TrivialGMod k G)),
      (Nonempty (ComparisonLift T P Q hP.aug hQ.aug)) ∧
      (∀ (Φ : ComparisonLift T P Q hP.aug hQ.aug) (n : ℕ)
        (α : Cocycle P (TrivialGMod k (HSub H)) n),
        ∃ normα : Cocycle Q (DetSignGMod T n) (n * d),
          (∀ x, normα.map.toFun x = evensNormFun Φ α x) ∧
          (∀ (α' : Cocycle P (TrivialGMod k (HSub H)) n)
             (normα' : Cocycle Q (DetSignGMod T n) (n * d)),
            (∀ x, normα'.map.toFun x = evensNormFun Φ α' x) →
            CohomRel α α' → CohomRel normα normα') ∧
          (∀ (Φ' : ComparisonLift T P Q hP.aug hQ.aug)
             (normα' : Cocycle Q (DetSignGMod T n) (n * d)),
            (∀ x, normα'.map.toFun x = evensNormFun Φ' α x) →
            CohomRel normα normα') ∧
          (∀ (c : k) x, evensNormFun Φ (α.smul c) x = (c ^ d) • evensNormFun Φ α x)) ∧
      (∀ (Φ : ComparisonLift T P Q hP.aug hQ.aug) (c : k)
        (α : Cocycle P (TrivialGMod k (HSub H)) 0),
        (∀ x, α.map.toFun x = c • hP.aug.toFun x) →
        ∀ x : (Q.obj 0).carrier, evensNormFun Φ α (castObj Q (Nat.zero_mul d).symm x) = (c ^ d) • hQ.aug.toFun x) ∧
      (∀ (P' : GChainComplex k (HSub H)) (hP' : IsKSplitProjRes P' (TrivialGMod k (HSub H)))
        (ψ : GChainMap P P') (hψ : ∀ x, hP'.aug.toFun ((ψ.f 0).toFun x) = hP.aug.toFun x)
        (Φ : ComparisonLift T P Q hP.aug hQ.aug)
        (Φ' : ComparisonLift T P' Q hP'.aug hQ.aug)
        (n : ℕ) (α' : Cocycle P' (TrivialGMod k (HSub H)) n)
        (norm1 norm2 : Cocycle Q (DetSignGMod T n) (n * d)),
        (∀ x, norm1.map.toFun x = evensNormFun Φ ⟨α'.map.comp (ψ.f n), fun x => by
          change α'.map.toFun ((ψ.f n).toFun ((P.d n).toFun x)) = 0
          rw [← ψ.comm, α'.is_cocycle]⟩ x) →
        (∀ x, norm2.map.toFun x = evensNormFun Φ' α' x) →
        CohomRel norm1 norm2) := by
  intro k _ G _ H d T P hP Q hQ
  refine ⟨lift_exists T P hP Q hQ, fun Φ n α => ⟨normCocycle Φ α, fun x => rfl,
    fun α' N' hN' hc => coh_inv T P hP Q hQ Φ α α' _ N' (fun x => rfl) hN' hc,
    fun Φ' N' hN' => two_lifts T P hP Q hQ Φ Φ' α _ N' (fun x => rfl) hN',
    fun c x => norm_homog Φ α c x⟩, fun Φ c α hα x => norm_deg0 Φ c α hα x, ?_⟩
  intro P' hP' ψ hψ Φ Φ' n α' norm1 norm2 h1 h2
  refine two_lifts T P' hP' Q hQ (compLift ψ hψ Φ) Φ' α' norm1 norm2 (fun x => ?_) h2
  rw [h1]
  unfold evensNormFun
  show cocycleTensorPow (α'.map.comp (ψ.f n)) _ = cocycleTensorPow α'.map (tensorIndMap ψ _ _)
  rw [tmap_eq, ctp_tmapP (KMap.ofChain ψ) α'.map (α'.map.comp (ψ.f n)) (fun y => rfl)]

end OMA.H117070
open OMA.S_mo_117070

namespace OMA.H117070

def c2e : HSub subC2 := ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩
def c2t : HSub subC2 := ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩
def q0 : C4 := ⟨⟨0, by decide⟩⟩
def q1 : C4 := ⟨⟨1, by decide⟩⟩
def q2 : C4 := ⟨⟨2, by decide⟩⟩
def q3 : C4 := ⟨⟨3, by decide⟩⟩

theorem c2_cases (x : HSub subC2) : x = c2e ∨ x = c2t := by
  rcases x with ⟨⟨⟨v, hv⟩⟩, hm⟩
  change v = 0 ∨ v = 2 at hm
  rcases hm with rfl | rfl
  · left; rfl
  · right; rfl

theorem c4_cases (z : C4) : z = q0 ∨ z = q1 ∨ z = q2 ∨ z = q3 := by
  rcases z with ⟨⟨v, hv⟩⟩
  interval_cases v
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

@[simp] theorem m_tt : c2t * c2t = c2e := rfl
@[simp] theorem m_te : c2t * c2e = c2t := rfl
@[simp] theorem m_et : c2e * c2t = c2t := rfl
@[simp] theorem m_ee : c2e * c2e = c2e := rfl
@[simp] theorem inv_t : c2t⁻¹ = c2t := rfl
@[simp] theorem inv_e : c2e⁻¹ = c2e := rfl
@[simp] theorem s0 : q1 * q0 = q1 := rfl
@[simp] theorem s1 : q1 * q1 = q2 := rfl
@[simp] theorem s2 : q1 * q2 = q3 := rfl
@[simp] theorem s3 : q1 * q3 = q0 := rfl
@[simp] theorem ne_et : c2e ≠ c2t := by decide
@[simp] theorem ne_te : c2t ≠ c2e := by decide

instance instFintypeC4 : Fintype C4 :=
  Fintype.ofEquiv (Fin 4) ⟨C4.mk, C4.val, fun _ => rfl, fun ⟨_⟩ => rfl⟩

instance instDecPredC2 : DecidablePred subC2.mem := fun g => by
  change Decidable (g.val.val = 0 ∨ g.val.val = 2); infer_instance

theorem glinZ {k : Type} [CommRing k] {G' : Type} [Group G'] {M N : GMod k G'} (f : GLinearMap M N) :
    f.toFun 0 = 0 := by
  have h := f.map_add 0 0
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

/-- Build a `ℤ`-linear `G`-map from an additive equivariant map. -/
def mkZ {G' : Type} [Group G'] {M N : GMod ℤ G'} (f : M.carrier → N.carrier)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hact : ∀ g x, f (M.act g x) = N.act g (f x)) :
    GLinearMap M N where
  toFun := f
  map_add := hadd
  map_smul r x := by
    have e1 := int_smul_eq_zsmul M.module r x
    have e2 := int_smul_eq_zsmul N.module r (f x)
    have e3 := map_zsmul (AddMonoidHom.mk' f hadd) r x
    exact (congrArg f e1).trans (e3.trans e2.symm)
  map_act := hact

theorem glin_zsmul {G' : Type} [Group G'] {M N : GMod ℤ G'} (f : GLinearMap M N) (c : ℤ) (x : M.carrier) :
    f.toFun (c • x) = c • f.toFun x := map_zsmul (AddMonoidHom.mk' f.toFun f.map_add) c x

theorem glin_sum {G' : Type} [Group G'] {M N : GMod ℤ G'} (f : GLinearMap M N) {ι : Type}
    (s : Finset ι) (c : ι → M.carrier) : f.toFun (∑ i ∈ s, c i) = ∑ i ∈ s, f.toFun (c i) :=
  map_sum (AddMonoidHom.mk' f.toFun f.map_add) c s

theorem zsb {A B : Type} [AddCommGroup A] [AddCommGroup B] (hA : Module ℤ A) (hB : Module ℤ B)
    (f : A → B) (hadd : ∀ x y, f (x + y) = f x + f y) (r : ℤ) (x : A) :
    f (@SMul.smul ℤ A hA.toSMul r x) = @SMul.smul ℤ B hB.toSMul r (f x) :=
  (congrArg f (int_smul_eq_zsmul hA r x)).trans
    ((map_zsmul (AddMonoidHom.mk' f hadd) r x).trans (int_smul_eq_zsmul hB r (f x)).symm)

def evR {G' : Type} [Group G'] (φ : (RegGMod G').carrier) (x : G') : ℤ := φ x

theorem regProj (G' : Type) [Group G'] [Fintype G'] [DecidableEq G'] : IsGProj (RegGMod G') := by
  intro E B π hπ f
  let δ : G' → (RegGMod G').carrier := fun h => ((fun x => if x = h then 1 else 0 : G' → ℤ))
  obtain ⟨e, he⟩ := hπ (f.toFun (δ 1))
  have hdec0 : ∀ φ : G' → ℤ, φ = ∑ h, (φ h) • (fun x => if x = h then 1 else 0 : G' → ℤ) := by
    intro φ; funext x
    simp [Finset.sum_apply]
  have hdec : ∀ φ : (RegGMod G').carrier, φ = ∑ h, (evR φ h) • δ h := fun φ => hdec0 φ
  have hδ : ∀ h, δ h = (RegGMod G').act h (δ 1) := by
    intro h
    change (fun x => if x = h then 1 else 0 : G' → ℤ) = fun x => if h⁻¹ * x = 1 then 1 else 0
    funext x; simp [inv_mul_eq_one, eq_comm]
  let g0 : (RegGMod G').carrier → E.carrier := fun φ => ∑ h, (evR φ h) • E.act h e
  let actE : G' → E.carrier →+ E.carrier := fun g => AddMonoidHom.mk' (E.act g) (E.act_add g)
  refine ⟨mkZ g0 ?_ ?_, ?_⟩
  · intro φ ψ
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    exact add_smul _ _ _
  · intro g φ
    show ∑ h, evR φ (g⁻¹ * h) • E.act h e = E.act g (∑ h, evR φ h • E.act h e)
    rw [← Equiv.sum_comp (Equiv.mulLeft g)]
    have : E.act g (∑ h, evR φ h • E.act h e) = actE g (∑ h, evR φ h • E.act h e) := rfl
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [map_zsmul]
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
    show _ = evR φ h • E.act g (E.act h e)
    rw [E.act_mul]
  · intro φ
    show π.toFun (g0 φ) = f.toFun φ
    rw [glin_sum]
    conv_rhs => rw [hdec φ]
    rw [glin_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [glin_zsmul, glin_zsmul, π.map_act, he, ← f.map_act, ← hδ]

theorem dR2 (n : ℕ) (f : (resC2.obj (n + 1)).carrier) (x : HSub subC2) :
    (resC2.d n).toFun f x = if n % 2 = 0 then f (c2t * x) - f x else f (c2t * x) + f x := rfl

theorem dR4 (n : ℕ) (f : (resC4.obj (n + 1)).carrier) (x : C4) :
    (resC4.d n).toFun f x = if n % 2 = 0 then f (q1 * x) - f x
      else f x + f (q1 * x) + f (q1 * (q1 * x)) + f (q1 * (q1 * (q1 * x))) := rfl

theorem augC2_eq (f : (resC2.obj 0).carrier) : augC2.toFun f = f c2e + f c2t := rfl
theorem augC4_eq (f : (resC4.obj 0).carrier) : augC4.toFun f = f q0 + f q1 + f q2 + f q3 := rfl

theorem funext2 {n : ℕ} (f g : (resC2.obj n).carrier) (h1 : f c2e = g c2e) (h2 : f c2t = g c2t) : f = g := by
  funext w; rcases c2_cases w with rfl | rfl
  · exact h1
  · exact h2

theorem funext4 {n : ℕ} (f g : (resC4.obj n).carrier) (h0 : f q0 = g q0) (h1 : f q1 = g q1)
    (h2 : f q2 = g q2) (h3 : f q3 = g q3) : f = g := by
  funext w; rcases c4_cases w with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem ap2 {n : ℕ} {f g : (resC2.obj n).carrier} (h : f = g) (w : HSub subC2) : f w = g w := by rw [h]
theorem ap4 {n : ℕ} {f g : (resC4.obj n).carrier} (h : f = g) (w : C4) : f w = g w := by rw [h]

@[simp] theorem add_ap2 {n : ℕ} (f g : (resC2.obj n).carrier) (w : HSub subC2) : (f + g) w = f w + g w := rfl
@[simp] theorem sub_ap2 {n : ℕ} (f g : (resC2.obj n).carrier) (w : HSub subC2) : (f - g) w = f w - g w := rfl
@[simp] theorem neg_ap2 {n : ℕ} (f : (resC2.obj n).carrier) (w : HSub subC2) : (-f) w = -f w := rfl
@[simp] theorem zero_ap2 {n : ℕ} (w : HSub subC2) : (0 : (resC2.obj n).carrier) w = 0 := rfl
@[simp] theorem add_ap4 {n : ℕ} (f g : (resC4.obj n).carrier) (w : C4) : (f + g) w = f w + g w := rfl
@[simp] theorem sub_ap4 {n : ℕ} (f g : (resC4.obj n).carrier) (w : C4) : (f - g) w = f w - g w := rfl
@[simp] theorem neg_ap4 {n : ℕ} (f : (resC4.obj n).carrier) (w : C4) : (-f) w = -f w := rfl
@[simp] theorem zero_ap4 {n : ℕ} (w : C4) : (0 : (resC4.obj n).carrier) w = 0 := rfl

@[simp] theorem ne_q01 : q0 ≠ q1 := by decide
@[simp] theorem ne_q02 : q0 ≠ q2 := by decide
@[simp] theorem ne_q03 : q0 ≠ q3 := by decide
@[simp] theorem ne_q10 : q1 ≠ q0 := by decide
@[simp] theorem ne_q12 : q1 ≠ q2 := by decide
@[simp] theorem ne_q13 : q1 ≠ q3 := by decide
@[simp] theorem ne_q20 : q2 ≠ q0 := by decide
@[simp] theorem ne_q21 : q2 ≠ q1 := by decide
@[simp] theorem ne_q23 : q2 ≠ q3 := by decide
@[simp] theorem ne_q30 : q3 ≠ q0 := by decide
@[simp] theorem ne_q31 : q3 ≠ q1 := by decide
@[simp] theorem ne_q32 : q3 ≠ q2 := by decide

instance instFintypeC2 : Fintype (HSub subC2) := Subtype.fintype _

/-- The underlying integer of a trivial-module element. -/
def zc {G' : Type} [Group G'] (c : (TrivialGMod ℤ G').carrier) : ℤ := c

/-- A function on `C_2` given by its two values. -/
def mk2 (n : ℕ) (a b : ℤ) : (resC2.obj n).carrier := fun w => if w = c2e then a else b
@[simp] theorem mk2_e (n : ℕ) (a b : ℤ) : mk2 n a b c2e = a := by simp [mk2]
@[simp] theorem mk2_t (n : ℕ) (a b : ℤ) : mk2 n a b c2t = b := by simp [mk2]

def mk4 (n : ℕ) (a b c e : ℤ) : (resC4.obj n).carrier :=
  fun w => if w = q0 then a else if w = q1 then b else if w = q2 then c else e
@[simp] theorem mk4_0 (n : ℕ) (a b c e : ℤ) : mk4 n a b c e q0 = a := by simp [mk4]
@[simp] theorem mk4_1 (n : ℕ) (a b c e : ℤ) : mk4 n a b c e q1 = b := by simp [mk4]
@[simp] theorem mk4_2 (n : ℕ) (a b c e : ℤ) : mk4 n a b c e q2 = c := by simp [mk4]
@[simp] theorem mk4_3 (n : ℕ) (a b c e : ℤ) : mk4 n a b c e q3 = e := by simp [mk4]

theorem resC2_exact_succ (n : ℕ) (x : (resC2.obj (n + 1)).carrier) :
    (resC2.d n).toFun x = 0 ↔ ∃ y, (resC2.d (n + 1)).toFun y = x := by
  constructor
  · intro h
    have he := ap2 h c2e
    rw [dR2] at he
    simp only [m_te, zero_ap2] at he
    by_cases hn : n % 2 = 0
    · rw [if_pos hn] at he
      refine ⟨mk2 (n + 2) (x c2e) 0, funext2 _ _ ?_ ?_⟩ <;>
        simp [dR2, show ¬ (n + 1) % 2 = 0 by omega] <;> linarith
    · rw [if_neg hn] at he
      refine ⟨mk2 (n + 2) 0 (x c2e), funext2 _ _ ?_ ?_⟩ <;>
        simp [dR2, show (n + 1) % 2 = 0 by omega] <;> linarith
  · rintro ⟨y, rfl⟩; exact resC2.d_sq n y

theorem resC4_exact_succ (n : ℕ) (x : (resC4.obj (n + 1)).carrier) :
    (resC4.d n).toFun x = 0 ↔ ∃ y, (resC4.d (n + 1)).toFun y = x := by
  constructor
  · intro h
    have h0 := ap4 h q0
    have h1 := ap4 h q1
    have h2 := ap4 h q2
    simp only [dR4, s0, s1, s2, s3, zero_ap4] at h0 h1 h2
    by_cases hn : n % 2 = 0
    · simp only [hn, if_true] at h0 h1 h2
      refine ⟨mk4 (n + 2) (x q0) 0 0 0, funext4 _ _ ?_ ?_ ?_ ?_⟩ <;>
        simp [dR4, show ¬ (n + 1) % 2 = 0 by omega] <;> linarith
    · simp only [hn, if_false] at h0 h1 h2
      refine ⟨mk4 (n + 2) 0 (x q0) (x q0 + x q1) (x q0 + x q1 + x q2), funext4 _ _ ?_ ?_ ?_ ?_⟩ <;>
        simp [dR4, show (n + 1) % 2 = 0 by omega] <;> linarith
  · rintro ⟨y, rfl⟩; exact resC4.d_sq n y

/-- `resC4` is a projective resolution. -/
def projC4 : IsProjRes resC4 (TrivialGMod ℤ C4) where
  proj _ := regProj C4
  aug := augC4
  aug_surj c := ⟨mk4 0 (zc c) 0 0 0, by
    rw [augC4_eq, mk4_0, mk4_1, mk4_2, mk4_3]
    have : zc c + 0 + 0 + 0 = zc c := by ring
    exact this⟩
  exact_zero x := by
    constructor
    · intro h
      have h' : x q0 + x q1 + x q2 + x q3 = 0 := h
      refine ⟨mk4 1 0 (x q0) (x q0 + x q1) (x q0 + x q1 + x q2), funext4 _ _ ?_ ?_ ?_ ?_⟩ <;>
        simp [dR4] <;> omega
    · rintro ⟨y, rfl⟩
      rw [augC4_eq]; simp only [dR4, s0, s1, s2, s3]; simp; rfl
  exact_succ := resC4_exact_succ

def contrC2 (n : ℕ) (x : (resC2.obj n).carrier) : (resC2.obj (n + 1)).carrier :=
  if n % 2 = 0 then mk2 (n + 1) 0 (x c2t) else mk2 (n + 1) (-x c2e) 0

theorem contrC2_add (n : ℕ) (x y : (resC2.obj n).carrier) : contrC2 n (x + y) = contrC2 n x + contrC2 n y := by
  unfold contrC2; split_ifs <;> exact funext2 _ _ (by simp <;> ring) (by simp <;> ring)

def secC2 (c : (TrivialGMod ℤ (HSub subC2)).carrier) : (resC2.obj 0).carrier := mk2 0 (zc c) 0

theorem secC2_add (a b : (TrivialGMod ℤ (HSub subC2)).carrier) : secC2 (a + b) = secC2 a + secC2 b := by
  refine funext2 _ _ ?_ ?_
  · rw [add_ap2]; unfold secC2; rw [mk2_e, mk2_e, mk2_e]; rfl
  · rw [add_ap2]; unfold secC2; rw [mk2_t, mk2_t, mk2_t]; exact (add_zero 0).symm

/-- `resC2` is a `ℤ`-split projective resolution. -/
def splitC2 : IsKSplitProjRes resC2 (TrivialGMod ℤ (HSub subC2)) where
  proj _ := regProj (HSub subC2)
  aug := augC2
  aug_surj c := ⟨mk2 0 (zc c) 0, by rw [augC2_eq, mk2_e, mk2_t]; exact add_zero (zc c)⟩
  exact_zero x := by
    constructor
    · intro h
      have h' : x c2e + x c2t = 0 := h
      refine ⟨mk2 1 0 (x c2e), funext2 _ _ ?_ ?_⟩ <;> simp [dR2] <;> omega
    · rintro ⟨y, rfl⟩
      rw [augC2_eq]; simp [dR2]; rfl
  exact_succ := resC2_exact_succ
  sec := secC2
  sec_add := secC2_add
  sec_smul r a := zsb _ _ secC2 secC2_add r a
  aug_sec c := by unfold secC2; rw [augC2_eq, mk2_e, mk2_t]; exact add_zero (zc c)
  contr := contrC2
  contr_add := contrC2_add
  contr_smul n r x := zsb _ _ (contrC2 n) (contrC2_add n) r x
  contr_zero x := by
    refine funext2 _ _ ?_ ?_ <;> simp [secC2, contrC2, dR2, augC2_eq, zc] <;> ring
  contr_succ n x := by
    by_cases hn : n % 2 = 0
    · refine funext2 _ _ ?_ ?_ <;>
        simp [contrC2, dR2, hn, show ¬ (n + 1) % 2 = 0 by omega] <;> ring
    · refine funext2 _ _ ?_ ?_ <;>
        simp [contrC2, dR2, hn, show (n + 1) % 2 = 0 by omega] <;> ring

end OMA.H117070

namespace OMA.H117070

/-- Coefficient table of the comparison map `ρ` (values at `q0..q3`). -/
def Bv (j a0 xy : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  match j with
  | 0 =>
    match a0 with
    | 0 =>
      match xy with
      | 0 => (1, 0, 0, 0)
      | 1 => (0, 0, 0, 1)
      | 2 => (0, 1, 0, 0)
      | _ => (0, 0, 1, 0)
    | _ => (0, 0, 0, 0)
  | 1 =>
    match a0 with
    | 0 =>
      match xy with
      | 0 => (0, -1, -1, -1)
      | 1 => (0, 1, 1, 1)
      | 2 => (1, 1, 0, 1)
      | _ => (-1, -1, 0, -1)
    | 1 =>
      match xy with
      | 0 => (1, 0, 1, 1)
      | 1 => (-1, -1, -1, 0)
      | 2 => (-1, 0, -1, -1)
      | _ => (1, 1, 1, 0)
    | _ => (0, 0, 0, 0)
  | 2 =>
    match a0 with
    | 1 =>
      match xy with
      | 0 => (3, 0, 0, 0)
      | 1 => (0, 0, 0, -3)
      | 2 => (0, -3, 0, 0)
      | _ => (0, 0, 3, 0)
    | _ => (0, 0, 0, 0)
  | 3 =>
    match a0 with
    | 1 =>
      match xy with
      | 0 => (0, -3, -3, -3)
      | 1 => (0, -3, -3, -3)
      | 2 => (-3, -3, 0, -3)
      | _ => (-3, -3, 0, -3)
    | 2 =>
      match xy with
      | 0 => (-3, 0, -3, -3)
      | 1 => (-3, -3, -3, 0)
      | 2 => (-3, 0, -3, -3)
      | _ => (-3, -3, -3, 0)
    | _ => (0, 0, 0, 0)
  | 4 =>
    match a0 with
    | 2 =>
      match xy with
      | 0 => (-9, 0, 0, 0)
      | 1 => (0, 0, 0, -9)
      | 2 => (0, -9, 0, 0)
      | _ => (0, 0, -9, 0)
    | _ => (0, 0, 0, 0)
  | _ => (0, 0, 0, 0)

/-- Select a coordinate. -/
def sel (p : ℤ × ℤ × ℤ × ℤ) (z : ℕ) : ℤ :=
  match z with
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | _ => p.2.2.2

def Bt (j a0 xy z : ℕ) : ℤ := sel (Bv j a0 xy) z

@[simp] theorem qv0 : q0.val.val = 0 := rfl
@[simp] theorem qv1 : q1.val.val = 1 := rfl
@[simp] theorem qv2 : q2.val.val = 2 := rfl
@[simp] theorem qv3 : q3.val.val = 3 := rfl

/-- The comparison map on a pure tensor `u ⊗ v` of bidegree `(a0, j - a0)`. -/
def rhoF (j a0 : ℕ) (u v : HSub subC2 → ℤ) : (resC4.obj j).carrier := fun z =>
  u c2e * v c2e * Bt j a0 0 z.val.val + u c2e * v c2t * Bt j a0 1 z.val.val +
  u c2t * v c2e * Bt j a0 2 z.val.val + u c2t * v c2t * Bt j a0 3 z.val.val

/-- Slot of a tuple as a plain function. -/
def vf {m : ℕ} (t : TensorTuple resC2 2 m) (i : Fin 2) : HSub subC2 → ℤ := t.vec i

def rhoT (j : ℕ) (t : TensorTuple resC2 2 j) : (resC4.obj j).carrier :=
  rhoF j (t.deg 0) (vf t 0) (vf t 1)

theorem rhoF_addL (j a0 : ℕ) (u u' v : HSub subC2 → ℤ) :
    rhoF j a0 (fun w => u w + u' w) v = rhoF j a0 u v + rhoF j a0 u' v := by
  refine funext4 _ _ ?_ ?_ ?_ ?_ <;> simp only [rhoF, add_ap4] <;> ring

theorem rhoF_addR (j a0 : ℕ) (u v v' : HSub subC2 → ℤ) :
    rhoF j a0 u (fun w => v w + v' w) = rhoF j a0 u v + rhoF j a0 u v' := by
  refine funext4 _ _ ?_ ?_ ?_ ?_ <;> simp only [rhoF, add_ap4] <;> ring

theorem rhoT_add (j : ℕ) (a : Fin 2 → ℕ) (ha : ((List.finRange 2).map a).sum = j)
    (v : ∀ i : Fin 2, (resC2.obj (a i)).carrier) (i : Fin 2) (x y : (resC2.obj (a i)).carrier) :
    rhoT j ⟨a, ha, depUpdate (M := fun n => (resC2.obj n).carrier) v i (x + y)⟩ =
      rhoT j ⟨a, ha, depUpdate (M := fun n => (resC2.obj n).carrier) v i x⟩ +
      rhoT j ⟨a, ha, depUpdate (M := fun n => (resC2.obj n).carrier) v i y⟩ := by
  fin_cases i
  · have e1 : ∀ w : (resC2.obj (a 0)).carrier,
        vf (⟨a, ha, depUpdate (M := fun n => (resC2.obj n).carrier) v 0 w⟩ : TensorTuple resC2 2 j) 0 = w := by
      intro w; simp [vf, depUpdate] <;> rfl
    have e2 : ∀ w : (resC2.obj (a 0)).carrier,
        vf (⟨a, ha, depUpdate (M := fun n => (resC2.obj n).carrier) v 0 w⟩ : TensorTuple resC2 2 j) 1 = v 1 := by
      intro w; simp [vf, depUpdate] <;> rfl
    simp only [rhoT, Fin.zero_eta, Fin.isValue] at *
    rw [e1, e1, e1, e2, e2, e2]
    exact rhoF_addL j (a 0) x y (v 1)
  · have e1 : ∀ w : (resC2.obj (a 1)).carrier,
        vf (⟨a, ha, depUpdate (M := fun n => (resC2.obj n).carrier) v 1 w⟩ : TensorTuple resC2 2 j) 1 = w := by
      intro w; simp [vf, depUpdate] <;> rfl
    have e2 : ∀ w : (resC2.obj (a 1)).carrier,
        vf (⟨a, ha, depUpdate (M := fun n => (resC2.obj n).carrier) v 1 w⟩ : TensorTuple resC2 2 j) 0 = v 0 := by
      intro w; simp [vf, depUpdate] <;> rfl
    simp only [rhoT, Fin.mk_one, Fin.isValue] at *
    rw [e1, e1, e1, e2, e2, e2]
    exact rhoF_addR j (a 0) (v 0) x y

/-- The comparison map `ρ_j : (⊗Ind P)_j → Q_j` as a function. -/
def rhoL (j : ℕ) : TensorIndObj resC2 2 j → (resC4.obj j).carrier :=
  tensorLift (rhoT j) (rhoT_add j)
    (fun a ha v i r x => zsb _ _ (fun w => rhoT j ⟨a, ha, depUpdate (M := fun n => (resC2.obj n).carrier) v i w⟩)
      (fun x y => rhoT_add j a ha v i x y) r x)

theorem rhoL_add (j : ℕ) (x y : TensorIndObj resC2 2 j) : rhoL j (x + y) = rhoL j x + rhoL j y :=
  lift_add _ _ _ x y
theorem rhoL_pure (j : ℕ) (t : TensorTuple resC2 2 j) : rhoL j (tensorPure t) = rhoT j t := rfl

end OMA.H117070

namespace OMA.H117070

theorem sum_fin2 (a : Fin 2 → ℕ) : ((List.finRange 2).map a).sum = a 0 + a 1 := by
  simp [List.finRange_succ]

@[simp] theorem pq1_0 : transC2C4.perm q1 0 = 1 := by decide
@[simp] theorem pq1_1 : transC2C4.perm q1 1 = 0 := by decide
@[simp] theorem pq1i_0 : transC2C4.perm q1⁻¹ 0 = 1 := by decide
@[simp] theorem pq1i_1 : transC2C4.perm q1⁻¹ 1 = 0 := by decide
@[simp] theorem sq1_0 : transC2C4.sub q1 0 = c2e := by decide
@[simp] theorem sq1_1 : transC2C4.sub q1 1 = c2t := by decide
@[simp] theorem q1inv : q1⁻¹ = q3 := rfl
@[simp] theorem t30 : q3 * q0 = q3 := rfl
@[simp] theorem t31 : q3 * q1 = q0 := rfl
@[simp] theorem t32 : q3 * q2 = q1 := rfl
@[simp] theorem t33 : q3 * q3 = q2 := rfl

@[simp] theorem act_ap4 {n : ℕ} (g : C4) (f : (resC4.obj n).carrier) (z : C4) :
    ((resC4.obj n).act g f) z = f (g⁻¹ * z) := rfl

theorem koszul_q1 (a : Fin 2 → ℕ) : koszulSign (transC2C4.perm q1) a = degSign (a 0 * a 1) := by
  simp [koszulSign, List.finRange_succ]

theorem rho_act (j : ℕ) (t : TensorTuple resC2 2 j) :
    rhoL j (tensorIndAct transC2C4 resC2 j q1 (tensorPure t)) =
      (fun z => degSign (t.deg 0 * t.deg 1) * rhoF j (t.deg 1) (fun w => vf t 1 (c2t * w)) (vf t 0) z :
        (resC4.obj j).carrier) := by
  obtain ⟨h1, e1⟩ := act_pure transC2C4 resC2 j q1 t
  rw [e1]
  funext z
  show ((koszulSign (transC2C4.perm q1) t.deg : ℤ) : ℤ) * rhoT j _ z = _
  rw [koszul_q1]
  congr 1

end OMA.H117070

namespace OMA.H117070

@[simp] theorem degSign_0 : degSign 0 = 1 := rfl
@[simp] theorem degSign_1 : degSign 1 = -1 := rfl
@[simp] theorem degSign_2 : degSign 2 = 1 := rfl
@[simp] theorem degSign_3 : degSign 3 = -1 := rfl
@[simp] theorem degSign_4 : degSign 4 = 1 := rfl

set_option maxHeartbeats 4000000 in
theorem rhoF_equiv (j a0 a1 : ℕ) (h : a0 + a1 = j) (hj : j ≤ 4) (u v : HSub subC2 → ℤ) :
    (fun z => degSign (a0 * a1) * rhoF j a1 (fun w => v (c2t * w)) u z : (resC4.obj j).carrier) =
      (resC4.obj j).act q1 (rhoF j a0 u v) := by
  subst h
  have ha0 : a0 ≤ 4 := by omega
  have ha1 : a1 ≤ 4 - a0 := by omega
  interval_cases a0 <;> interval_cases a1 <;>
    refine funext4 _ _ ?_ ?_ ?_ ?_ <;>
    simp only [rhoF, act_ap4, q1inv, t30, t31, t32, t33, qv0, qv1, qv2, qv3, m_te, m_tt, Nat.mul_zero,
      Nat.zero_mul, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, degSign_0, degSign_1, degSign_2, degSign_3, degSign_4] <;>
    simp only [Bt, Bv, sel] <;> ring

end OMA.H117070

namespace OMA.H117070

theorem tsum2 {j : ℕ} (t : TensorTuple resC2 2 j) : t.deg 0 + t.deg 1 = j := by
  have := t.sum_eq; rwa [sum_fin2] at this

theorem rho_eqv_q1 (j : ℕ) (hj : j ≤ 4) : ∀ x : TensorIndObj resC2 2 j,
    rhoL j (tensorIndAct transC2C4 resC2 j q1 x) = (resC4.obj j).act q1 (rhoL j x) := by
  refine lin_ext _ _ (fun x y => by rw [act_add', rhoL_add])
    (fun r x => by rw [act_smul']; exact lift_smul (rhoT j) _ _ r _)
    (fun x y => by rw [rhoL_add]; exact (resC4.obj j).act_add _ _ _)
    (fun r x => (congrArg _ (lift_smul (rhoT j) _ _ r x)).trans ((resC4.obj j).act_smul q1 r _)) ?_
  intro t
  rw [rho_act]
  exact rhoF_equiv j (t.deg 0) (t.deg 1) (tsum2 t) hj (vf t 0) (vf t 1)

theorem rho_eqv (j : ℕ) (hj : j ≤ 4) (g : C4) (x : TensorIndObj resC2 2 j) :
    rhoL j (tensorIndAct transC2C4 resC2 j g x) = (resC4.obj j).act g (rhoL j x) := by
  rcases c4_cases g with rfl | rfl | rfl | rfl
  · have e : q0 = 1 := rfl
    rw [e, act_one', (resC4.obj j).act_one]
  · exact rho_eqv_q1 j hj x
  · have e : q2 = q1 * q1 := rfl
    rw [e, act_mul', (resC4.obj j).act_mul, rho_eqv_q1 j hj, rho_eqv_q1 j hj]
  · have e : q3 = q1 * (q1 * q1) := rfl
    rw [e, act_mul', act_mul', (resC4.obj j).act_mul, (resC4.obj j).act_mul,
      rho_eqv_q1 j hj, rho_eqv_q1 j hj, rho_eqv_q1 j hj]

/-- The comparison map `ρ_j` as a `G`-map (for `j ≤ 4`). -/
def rhoG (j : ℕ) (hj : j ≤ 4) : GLinearMap ((TC transC2C4 resC2).obj j) (resC4.obj j) where
  toFun := rhoL j
  map_add := rhoL_add j
  map_smul r x := lift_smul (rhoT j) _ _ r x
  map_act g x := rho_eqv j hj g x

end OMA.H117070

namespace OMA.H117070

/-- The differential of `resC2` on plain functions. -/
def dP (n : ℕ) (f : HSub subC2 → ℤ) : HSub subC2 → ℤ :=
  fun x => if n % 2 = 0 then f (c2t * x) - f x else f (c2t * x) + f x

theorem castR {n₁ n₂ : ℕ} (h : n₁ = n₂) (x : (resC2.obj n₁).carrier) :
    (castObj resC2 h x : HSub subC2 → ℤ) = (x : HSub subC2 → ℤ) := by
  subst h; rfl

theorem prefix0 (a : Fin 2 → ℕ) : prefixDegSum a 0 = 0 := by
  rw [prefix_eq]; simp

theorem prefix1 (a : Fin 2 → ℕ) : prefixDegSum a 1 = a 0 := by
  rw [prefix_eq]; simp [Fin.sum_univ_two]

theorem sum_fin2' {M : Type} [AddCommMonoid M] (f : Fin 2 → M) :
    ((List.finRange 2).map f).sum = f 0 + f 1 := by
  simp [List.finRange_succ]

theorem rho_dterm0 (j : ℕ) (t : TensorTuple resC2 2 (j + 1)) (n : ℕ) (h : t.deg 0 = n + 1) :
    rhoL j (dterm resC2 t 0) = rhoF j n (dP n (vf t 0)) (vf t 1) := by
  rw [dterm_succ resC2 t 0 n h]
  funext z
  show ((degSign (prefixDegSum t.deg 0) : ℤ) : ℤ) * rhoT j _ z = _
  rw [prefix0, degSign_0, one_mul]
  unfold rhoT
  congr 1
  all_goals (funext w; simp [vf, dP, castR])
  all_goals rfl

theorem rho_dterm1 (j : ℕ) (t : TensorTuple resC2 2 (j + 1)) (n : ℕ) (h : t.deg 1 = n + 1) :
    rhoL j (dterm resC2 t 1) =
      (fun z => degSign (t.deg 0) * rhoF j (t.deg 0) (vf t 0) (dP n (vf t 1)) z : (resC4.obj j).carrier) := by
  rw [dterm_succ resC2 t 1 n h]
  funext z
  show ((degSign (prefixDegSum t.deg 1) : ℤ) : ℤ) * rhoT j _ z = _
  rw [prefix1]
  congr 1
  unfold rhoT
  congr 1
  all_goals (funext w; simp [vf, dP, castR])
  all_goals rfl

end OMA.H117070

namespace OMA.H117070

set_option maxHeartbeats 4000000 in
theorem chainF (j a0 a1 : ℕ) (h : a0 + a1 = j + 1) (hj : j ≤ 3) (u v : HSub subC2 → ℤ) (z : C4) :
    (resC4.d j).toFun (rhoF (j + 1) a0 u v) z =
      (if a0 = 0 then 0 else rhoF j (a0 - 1) (dP (a0 - 1) u) v z) +
      (if a1 = 0 then 0 else degSign a0 * rhoF j a0 u (dP (a1 - 1) v) z) := by
  obtain rfl : j = a0 + a1 - 1 := by omega
  have ha0 : a0 ≤ 4 := by omega
  have ha1 : a1 ≤ 4 - a0 := by omega
  interval_cases a0 <;> interval_cases a1 <;> (try omega) <;>
    rcases c4_cases z with rfl | rfl | rfl | rfl <;> simp [rhoF, dR4, dP, Bt, Bv, sel] <;> ring

end OMA.H117070

namespace OMA.H117070

theorem rhoL_zero (j : ℕ) : rhoL j 0 = 0 := rfl

theorem rho_comm (j : ℕ) (hj : j ≤ 3) : ∀ x : TensorIndObj resC2 2 (j + 1),
    (resC4.d j).toFun (rhoL (j + 1) x) = rhoL j (tensorIndDiff resC2 j x) := by
  refine lin_ext _ _ (fun x y => by rw [rhoL_add]; exact (resC4.d j).map_add _ _)
    (fun r x => (congrArg _ (lift_smul (rhoT (j + 1)) _ _ r x)).trans ((resC4.d j).map_smul r _))
    (fun x y => by rw [diff_add, rhoL_add])
    (fun r x => by rw [diff_smul]; exact lift_smul (rhoT j) _ _ r _) ?_
  intro t
  rw [diff_pure, sum_fin2', rhoL_add]
  funext z
  rw [add_ap4]
  show (resC4.d j).toFun (rhoF (j + 1) (t.deg 0) (vf t 0) (vf t 1)) z = _
  rw [chainF j _ _ (tsum2 t) hj]
  congr 1
  · rcases h0 : t.deg 0 with _ | n
    · rw [dterm_zero resC2 t 0 h0, rhoL_zero]; simp
    · rw [rho_dterm0 j t n h0]; simp
  · rcases h1 : t.deg 1 with _ | n
    · rw [dterm_zero resC2 t 1 h1, rhoL_zero]; simp
    · rw [rho_dterm1 j t n h1]; simp

end OMA.H117070

namespace OMA.H117070

theorem prod_fin2 {M : Type} [CommMonoid M] (f : Fin 2 → M) :
    ((List.finRange 2).map f).prod = f 0 * f 1 := by
  simp [List.finRange_succ]

theorem augC2_cast {n : ℕ} (h : n = 0) (x : (resC2.obj n).carrier) :
    augC2.toFun (castObj resC2 h x) = x c2e + x c2t := by
  subst h; rfl

theorem rho_aug : ∀ x : TensorIndObj resC2 2 0,
    zc (augC4.toFun (rhoL 0 x)) = tensorIndAug augC2 x := by
  refine lin_ext _ _ (fun x y => by rw [rhoL_add]; exact augC4.map_add _ _)
    (fun r x => (congrArg _ (lift_smul (rhoT 0) _ _ r x)).trans (augC4.map_smul r _))
    (fun x y => aug_add augC2 x y) (fun r x => aug_smul augC2 r x) ?_
  intro t
  rw [aug_pure, prod_fin2]
  have h0 : t.deg 0 = 0 := sum_zero_each t.deg t.sum_eq 0
  show zc (augC4.toFun (rhoF 0 (t.deg 0) (vf t 0) (vf t 1))) = _
  rw [augC2_cast, augC2_cast, augC4_eq, h0]
  simp [rhoF, Bt, Bv, sel, vf, zc]
  ring

theorem alpha_cast {n : ℕ} (h : n = 2) (x : (resC2.obj n).carrier) :
    alphaC2.map.toFun (castObj resC2 h x) = x c2e + x c2t := by
  subst h; rfl

theorem rho_ctp : ∀ y : TensorIndObj resC2 2 4,
    zc (augC4.toFun (rhoL 4 y)) = -9 * cocycleTensorPow (d := 2) (n := 2) alphaC2.map y := by
  refine lin_ext _ _ (fun x y => by rw [rhoL_add]; exact augC4.map_add _ _)
    (fun r x => (congrArg _ (lift_smul (rhoT 4) _ _ r x)).trans (augC4.map_smul r _))
    (fun x y => by rw [ctp_add, mul_add])
    (fun r x => by rw [ctp_smul, smul_eq_mul, smul_eq_mul]; ring) ?_
  intro t
  rw [ctp_pure]
  have hs := tsum2 t
  show rhoF 4 (t.deg 0) (vf t 0) (vf t 1) q0 + rhoF 4 (t.deg 0) (vf t 0) (vf t 1) q1 +
    rhoF 4 (t.deg 0) (vf t 0) (vf t 1) q2 + rhoF 4 (t.deg 0) (vf t 0) (vf t 1) q3 = _
  by_cases h2 : t.deg 0 = 2
  · have h2' : t.deg 1 = 2 := by omega
    have hall : ∀ i : Fin 2, t.deg i = 2 := by
      intro i; fin_cases i
      · exact h2
      · exact h2'
    rw [dif_pos hall, prod_fin2, alpha_cast, alpha_cast, h2]
    simp [rhoF, Bt, Bv, sel, vf, zc]
    ring
  · have hall : ¬ ∀ i : Fin 2, t.deg i = 2 := fun h => h2 (h 0)
    rw [dif_neg hall]
    have ha0 : t.deg 0 ≤ 4 := by omega
    generalize t.deg 0 = a0 at h2 ha0
    interval_cases a0 <;> simp_all [rhoF, Bt, Bv, sel, zc]

end OMA.H117070

namespace OMA.H117070

theorem lemLw {k : Type} [CommRing k] {G' : Type} [Group G'] {Q W : GChainComplex k G'}
    (hQp : ∀ n, IsGProj (Q.obj n))
    (F : ∀ j, GLinearMap (Q.obj j) (W.obj j))
    (h0 : ∀ x, ∃ y, (W.d 0).toFun y = (F 0).toFun x) :
    ∀ M : ℕ, (∀ j, j ≤ M → ∀ x, (W.d j).toFun ((F (j + 1)).toFun x) = (F j).toFun ((Q.d j).toFun x)) →
    (∀ j, j < M → ∀ y : (W.obj (j + 1)).carrier, (W.d j).toFun y = 0 →
      ∃ z, (W.d (j + 1)).toFun z = y) →
    ∃ h : GLinearMap (Q.obj M) (W.obj (M + 1)),
      ∀ x, (W.d M).toFun ((F (M + 1)).toFun x - h.toFun ((Q.d M).toFun x)) = 0 := by
  intro M
  induction M with
  | zero =>
    intro hF _
    obtain ⟨h, hh⟩ := liftThrough (hQp 0) (W.d 0) (F 0) h0
    exact ⟨h, fun x => by rw [glin_sub, hF 0 le_rfl, hh, sub_self]⟩
  | succ M ih =>
    intro hF hex
    obtain ⟨h, hh⟩ := ih (fun j hj => hF j (by omega)) (fun j hj => hex j (by omega))
    obtain ⟨h', hh'⟩ := liftThrough (hQp (M + 1)) (W.d (M + 1)) ((F (M + 1)).sub (h.comp (Q.d M)))
      (fun x => hex M (by omega) _ (by
        show (W.d M).toFun ((F (M + 1)).toFun x + -(h.toFun ((Q.d M).toFun x))) = 0
        rw [← sub_eq_add_neg]; exact hh x))
    refine ⟨h', fun x => ?_⟩
    rw [glin_sub, hF (M + 1) le_rfl, hh']
    show (F (M + 1)).toFun ((Q.d (M + 1)).toFun x) - ((F (M + 1)).toFun ((Q.d (M + 1)).toFun x) +
      -(h.toFun ((Q.d M).toFun ((Q.d (M + 1)).toFun x)))) = 0
    rw [Q.d_sq, glin_zero, neg_zero, add_zero, sub_self]

theorem cobW {k : Type} [CommRing k] {G' : Type} [Group G'] {Q W : GChainComplex k G'} {Mo : GMod k G'}
    (hQp : ∀ n, IsGProj (Q.obj n))
    (F : ∀ j, GLinearMap (Q.obj j) (W.obj j))
    (h0 : ∀ x, ∃ y, (W.d 0).toFun y = (F 0).toFun x) (M : ℕ)
    (hF : ∀ j, j ≤ M → ∀ x, (W.d j).toFun ((F (j + 1)).toFun x) = (F j).toFun ((Q.d j).toFun x))
    (hex : ∀ j, j < M → ∀ y : (W.obj (j + 1)).carrier, (W.d j).toFun y = 0 →
      ∃ z, (W.d (j + 1)).toFun z = y)
    (D : GLinearMap (W.obj (M + 1)) Mo) (hD : ∀ y, (W.d M).toFun y = 0 → D.toFun y = 0) :
    ∃ β : GLinearMap (Q.obj M) Mo, ∀ x, D.toFun ((F (M + 1)).toFun x) = β.toFun ((Q.d M).toFun x) := by
  obtain ⟨h, hh⟩ := lemLw hQp F h0 M hF hex
  refine ⟨D.comp h, fun x => ?_⟩
  have := hD _ (hh x)
  rw [glin_sub, sub_eq_zero] at this
  exact this

end OMA.H117070

namespace OMA.H117070

theorem psq (g : C4) : ((permSign (transC2C4.perm g) ^ 2 : ℤ) : ℤ) = 1 := by
  rw [permSign, koszul_eq, ← pow_mul]
  exact Even.neg_one_pow ⟨_, mul_two _⟩

/-- The comparison map minus the identity, in degrees `≤ 4`. -/
def Fm (Φ : ComparisonLift transC2C4 resC2 resC4 augC2 augC4) (j : ℕ) :
    GLinearMap (resC4.obj j) (resC4.obj j) :=
  if h : j ≤ 4 then
    mkZ (fun x => rhoL j (Φ.toFun j x) - x)
      (fun x y => by rw [Φ.map_add, rhoL_add]; abel)
      (fun g x => by rw [Φ.map_act, rho_eqv j h]; rfl)
  else GLinearMap.zero _ _

theorem Fval (Φ : ComparisonLift transC2C4 resC2 resC4 augC2 augC4) (j : ℕ) (h : j ≤ 4)
    (x : (resC4.obj j).carrier) : (Fm Φ j).toFun x = rhoL j (Φ.toFun j x) - x := by
  unfold Fm; rw [dif_pos h]; rfl

/-- The degree-4 augmentation cocycle with values in the (trivial) determinant twist. -/
def D4 : GLinearMap (resC4.obj 4) (DetSignGMod (k := ℤ) transC2C4 2) :=
  mkZ (fun f => augC4.toFun f) (fun x y => augC4.map_add x y) (fun g f => by
    show zc (augC4.toFun ((resC4.obj 0).act g f)) = ((permSign (transC2C4.perm g) ^ 2 : ℤ) : ℤ) * zc (augC4.toFun f)
    rw [psq, one_mul]
    exact augC4.map_act g f)

@[simp] theorem q2inv : q2⁻¹ = q2 := rfl
@[simp] theorem q3inv : q3⁻¹ = q1 := rfl
@[simp] theorem u20 : q2 * q0 = q2 := rfl
@[simp] theorem u21 : q2 * q1 = q3 := rfl
@[simp] theorem u22 : q2 * q2 = q0 := rfl
@[simp] theorem u23 : q2 * q3 = q1 := rfl
@[simp] theorem u10 : q1 * q0 = q1 := rfl

def dz (c : (DetSignGMod (k := ℤ) transC2C4 2).carrier) : ℤ := c

theorem beta_const (β : GLinearMap (resC4.obj 3) (DetSignGMod (k := ℤ) transC2C4 2)) :
    dz (β.toFun (mk4 3 1 1 1 1)) = 4 * dz (β.toFun (mk4 3 1 0 0 0)) := by
  have hact0 : ∀ g : C4, dz (β.toFun ((resC4.obj 3).act g (mk4 3 1 0 0 0))) = dz (β.toFun (mk4 3 1 0 0 0)) := by
    intro g
    rw [β.map_act]
    show ((permSign (transC2C4.perm g) ^ 2 : ℤ) : ℤ) * dz (β.toFun (mk4 3 1 0 0 0)) = _
    rw [psq, one_mul]
  have hact : ∀ g : C4, β.toFun ((resC4.obj 3).act g (mk4 3 1 0 0 0)) = β.toFun (mk4 3 1 0 0 0) :=
    fun g => hact0 g
  have hsum : mk4 3 1 1 1 1 = mk4 3 1 0 0 0 + (resC4.obj 3).act q1 (mk4 3 1 0 0 0) +
      (resC4.obj 3).act q2 (mk4 3 1 0 0 0) + (resC4.obj 3).act q3 (mk4 3 1 0 0 0) := by
    refine funext4 _ _ ?_ ?_ ?_ ?_ <;> simp
  rw [hsum, β.map_add, β.map_add, β.map_add, hact, hact, hact]
  have h4 : ∀ c : ℤ, c + c + c + c = 4 * c := fun c => by ring
  exact h4 _

theorem norm_odd (Φ : ComparisonLift transC2C4 resC2 resC4 augC2 augC4) :
    ∃ b : ℤ, -9 * cocycleTensorPow (d := 2) (n := 2) alphaC2.map (Φ.toFun 4 (mk4 4 1 0 0 0)) - 1 = 4 * b := by
  have hF : ∀ j, j ≤ 3 → ∀ x, (resC4.d j).toFun ((Fm Φ (j + 1)).toFun x) =
      (Fm Φ j).toFun ((resC4.d j).toFun x) := by
    intro j hj x
    rw [Fval Φ (j + 1) (by omega), Fval Φ j (by omega), glin_sub, rho_comm j hj, Φ.comm]
  have h0 : ∀ x, ∃ y, (resC4.d 0).toFun y = (Fm Φ 0).toFun x := by
    intro x
    refine (projC4.exact_zero _).mp ?_
    rw [Fval Φ 0 (by omega)]
    show augC4.toFun (rhoL 0 (Φ.toFun 0 x) - x) = 0
    rw [glin_sub]
    have e1 := rho_aug (Φ.toFun 0 x)
    have e2 := Φ.lifts_aug x
    unfold zc at e1
    rw [e1, e2, sub_self]
  have hex : ∀ j, j < 3 → ∀ y : (resC4.obj (j + 1)).carrier, (resC4.d j).toFun y = 0 →
      ∃ z, (resC4.d (j + 1)).toFun z = y := fun j _ y hy => (resC4_exact_succ j y).mp hy
  have hD : ∀ y, (resC4.d 3).toFun y = 0 → D4.toFun y = 0 := by
    intro y hy
    have h := ap4 hy q0
    simp only [dR4, s0, s1, s2, s3, zero_ap4] at h
    exact h
  obtain ⟨β, hβ⟩ := cobW projC4.proj (Fm Φ) h0 3 hF hex D4 hD
  have hx := hβ (mk4 4 1 0 0 0)
  have hd : (resC4.d 3).toFun (mk4 4 1 0 0 0) = mk4 3 1 1 1 1 := by
    refine funext4 _ _ ?_ ?_ ?_ ?_ <;> simp [dR4]
  rw [hd, Fval Φ 4 (by omega)] at hx
  have hc := beta_const β
  have e3 : dz (D4.toFun (rhoL 4 (Φ.toFun 4 (mk4 4 1 0 0 0)) - mk4 4 1 0 0 0)) =
      -9 * cocycleTensorPow (d := 2) (n := 2) alphaC2.map (Φ.toFun 4 (mk4 4 1 0 0 0)) - 1 := by
    rw [glin_sub]
    have := rho_ctp (Φ.toFun 4 (mk4 4 1 0 0 0))
    unfold zc at this
    unfold dz
    show augC4.toFun (rhoL 4 (Φ.toFun 4 (mk4 4 1 0 0 0))) - augC4.toFun (mk4 4 1 0 0 0) = _
    rw [this]
    have h1 : zc (augC4.toFun (mk4 4 1 0 0 0)) = 1 := by
      show mk4 4 1 0 0 0 q0 + mk4 4 1 0 0 0 q1 + mk4 4 1 0 0 0 q2 + mk4 4 1 0 0 0 q3 = (1 : ℤ)
      simp
    show _ - zc (augC4.toFun (mk4 4 1 0 0 0)) = _
    rw [h1]
  refine ⟨dz (β.toFun (mk4 3 1 0 0 0)), ?_⟩
  rw [← e3, ← hc, hx]

end OMA.H117070

namespace OMA.H117070

theorem d3_delta : (resC4.d 3).toFun (mk4 4 1 0 0 0) = mk4 3 1 1 1 1 := by
  refine funext4 _ _ ?_ ?_ ?_ ?_ <;> simp [dR4]

theorem part4c (Φ : ComparisonLift transC2C4 resC2 resC4 augC2 augC4)
    (normα : Cocycle resC4 (DetSignGMod transC2C4 2) 4)
    (hn : ∀ x, normα.map.toFun x = evensNormFun Φ alphaC2 x) :
    ¬ CohomRel normα (Cocycle.zero resC4 (DetSignGMod transC2C4 2) 4) ∧
    ¬ CohomRel (normα.add normα) (Cocycle.zero resC4 (DetSignGMod transC2C4 2) 4) := by
  obtain ⟨b, hb⟩ := norm_odd Φ
  have hv : dz (normα.map.toFun (mk4 4 1 0 0 0)) =
      cocycleTensorPow (d := 2) (n := 2) alphaC2.map (Φ.toFun 4 (mk4 4 1 0 0 0)) := hn _
  constructor
  · rintro ⟨β, hβ⟩
    have h1 := hβ (mk4 4 1 0 0 0)
    rw [d3_delta] at h1
    have h3 : dz (normα.map.toFun (mk4 4 1 0 0 0)) + -0 = dz (β.toFun (mk4 3 1 1 1 1)) := h1
    rw [hv, beta_const β] at h3
    omega
  · rintro ⟨β, hβ⟩
    have h1 := hβ (mk4 4 1 0 0 0)
    rw [d3_delta] at h1
    have h3 : dz (normα.map.toFun (mk4 4 1 0 0 0)) + dz (normα.map.toFun (mk4 4 1 0 0 0)) + -0 =
        dz (β.toFun (mk4 3 1 1 1 1)) := h1
    rw [hv, beta_const β] at h3
    omega

theorem part4 :
    (Nonempty (IsKSplitProjRes resC2 (TrivialGMod ℤ (HSub subC2)))) ∧
     (Nonempty (IsProjRes resC4 (TrivialGMod ℤ C4))) ∧
     CohomRel (alphaC2.add alphaC2) (Cocycle.zero resC2 (TrivialGMod ℤ (HSub subC2)) 2) ∧
     (∀ (Φ : ComparisonLift transC2C4 resC2 resC4 augC2 augC4),
       (∀ (norm2 norm1 : Cocycle resC4 (DetSignGMod transC2C4 0) 0),
         (∀ x, norm2.map.toFun x = evensNormFun Φ (deg0CocycleC2 2) x) →
         (∀ x, norm1.map.toFun x = evensNormFun Φ (deg0CocycleC2 1) x) →
         ¬ CohomRel norm2 (norm1.add norm1)) ∧
       (∀ (normα : Cocycle resC4 (DetSignGMod transC2C4 2) 4),
         (∀ x, normα.map.toFun x = evensNormFun Φ alphaC2 x) →
         ¬ CohomRel normα (Cocycle.zero resC4 (DetSignGMod transC2C4 2) 4) ∧
         ¬ CohomRel (normα.add normα) (Cocycle.zero resC4 (DetSignGMod transC2C4 2) 4))) :=
  ⟨⟨splitC2⟩, ⟨projC4⟩, alpha2_cob, fun Φ => ⟨fun n2 n1 h2 h1 => deg0_nonadd Φ n2 n1 h2 h1,
    fun normα hn => part4c Φ normα hn⟩⟩

end OMA.H117070

theorem OMA.solution : type_of% @OMA.S_mo_117070.main :=
  ⟨OMA.H117070.part1, OMA.H117070.part2a, OMA.H117070.part2b, OMA.H117070.part3, OMA.H117070.part4⟩
