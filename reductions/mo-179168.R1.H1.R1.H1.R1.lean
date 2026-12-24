import OMAReductions.R_mo_179168_R1_H1_R1

-- Reduction mo-179168.R1.H1.R1.H1.R1 of step mo-179168.R1.H1.R1.H1
-- Credit: @winsid96

namespace OMA.R_mo_179168_R1_H1_R1_H1_R1

/-!
In the support-five case of the reduction by @Deldor14, normalized
differences are covered by two spans. Four support points must belong
to a single independent set, so three differences of their ratios are
freely adjustable while keeping the zero points on that side fixed.

A degree-six selector for the 24 separated triples transfers a nonzero
evaluation to every fiber with the same top-degree part. This handles
sections moving at most six constraints by reducing to escape from a
subspace of codimension at least two. The two remaining questions concern
only projections of functionals avoiding two finite independent sets.
-/

/-- Two-coordinate escape. The section can move the two coordinates
arbitrarily while staying zero on B. Every such section must change
at least eight members of A. Can a good functional escape the origin? -/
def H1 : Prop :=
  ∀ (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    (A B : Finset V) (P : (V →ₗ[K] K) →ₗ[K] (Fin 2 → K)),
    Fintype.card K = 5 → LinearIndepOn K id (A : Set V) → LinearIndepOn K id (B : Set V) →
    let good (f : V →ₗ[K] K) := (∀ z ∈ A, f z ≠ 0) ∧ (∀ z ∈ B, f z ≠ 0)
    let lift (R : (Fin 2 → K) →ₗ[K] (V →ₗ[K] K)) :=
      (∀ t, P (R t) = t) ∧ ∀ z ∈ B, ∀ t, R t z = 0
    (∃ h, good h) → (∃ R, lift R) →
    (∀ R, lift R → ∀ T : Finset V, T ⊆ A →
      (∀ z ∈ A, z ∉ T → ∀ t, R t z = 0) → 8 ≤ T.card) →
    ∃ f, good f ∧ P f ≠ 0

/-- Three-coordinate collision. Two good functionals have projectively
different images and every section changes at least seven members of A.
Find a good image with a zero or a repeated coordinate. -/
def H2 : Prop :=
  ∀ (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    (A B : Finset V) (P : (V →ₗ[K] K) →ₗ[K] (Fin 3 → K)),
    Fintype.card K = 5 → LinearIndepOn K id (A : Set V) → LinearIndepOn K id (B : Set V) →
    let good (f : V →ₗ[K] K) := (∀ z ∈ A, f z ≠ 0) ∧ (∀ z ∈ B, f z ≠ 0)
    let lift (R : (Fin 3 → K) →ₗ[K] (V →ₗ[K] K)) :=
      (∀ t, P (R t) = t) ∧ ∀ z ∈ B, ∀ t, R t z = 0
    (∃ h k, good h ∧ good k ∧ P h ≠ 0 ∧ ∀ c : K, P k ≠ c • P h) →
    (∃ R, lift R) →
    (∀ R, lift R → ∀ T : Finset V, T ⊆ A →
      (∀ z ∈ A, z ∉ T → ∀ t, R t z = 0) → 7 ≤ T.card) →
    ∃ f, good f ∧ ¬ ((∀ i, P f i ≠ 0) ∧ Function.Injective (P f))

section Degree

open MvPolynomial Finset

variable {ι σ K : Type} [Field K]

lemma prod_le (s : Finset ι) (L : ι → MvPolynomial σ K)
    (h : ∀ i, (L i).totalDegree ≤ 1) :
    (∏ i ∈ s, L i).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd s L).trans ?_
  simpa using (sum_le_sum (fun i (_ : i ∈ s) => h i))

lemma affine_le (s : Finset ι) (L : ι → MvPolynomial σ K) (b : ι → K)
    (h : ∀ i, (L i).totalDegree ≤ 1) :
    (∏ i ∈ s, (L i + C (b i))).totalDegree ≤ s.card := by
  refine prod_le s _ (fun i => (totalDegree_add _ _).trans ?_)
  exact max_le (h i) (by simp)

lemma drop_degree (s : Finset ι) (L : ι → MvPolynomial σ K) (b : ι → K)
    (h : ∀ i, (L i).totalDegree ≤ 1) :
    ((∏ i ∈ s, (L i + C (b i))) - ∏ i ∈ s, L i).totalDegree ≤ s.card-1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,card_insert_of_notMem ha,Nat.add_sub_cancel]
    by_cases hem : s = ∅
    · simp [hem]
    let P := ∏ i ∈ s, (L i + C (b i))
    let Q := ∏ i ∈ s, L i
    change ((L a + C (b a))*P - L a*Q).totalDegree ≤ s.card
    rw [show (L a + C (b a))*P - L a*Q = L a*(P-Q) + C (b a)*P by ring]
    apply (totalDegree_add _ _).trans
    apply max_le
    · apply (totalDegree_mul _ _).trans
      have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hem)
      exact (Nat.add_le_add (h a) ih).trans (by omega)
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, zero_add]
      exact affine_le _ _ _ h

variable [Fintype K]

lemma top_sum {P Q T U : MvPolynomial (Fin 3) K} (q : Fintype.card K = 5)
    (hp : P.totalDegree ≤ 6) (hu : U.totalDegree ≤ 6)
    (hd : (P-Q).totalDegree ≤ 5) (ht : (T-U).totalDegree ≤ 5) :
    (∑ x, eval x P * eval x T) = ∑ x, eval x Q * eval x U := by
  have h : (P*(T-U)+(P-Q)*U).totalDegree < (Fintype.card K-1)*Fintype.card (Fin 3) := by
    rw [q,Fintype.card_fin]
    exact lt_of_le_of_lt ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans (Nat.add_le_add hp ht))
        ((totalDegree_mul _ _).trans ((Nat.add_le_add hd hu).trans (by decide : 5+6 ≤ 6+5))))) (by decide)
  have e := MvPolynomial.sum_eval_eq_zero _ h
  rw [show P*(T-U)+(P-Q)*U = P*T-Q*U by ring] at e
  simpa only [map_sub,map_mul,Finset.sum_sub_distrib,sub_eq_zero] using e

lemma fifth (q : Fintype.card K = 5) (t : Fin 3 → K)
    (nz : ∀ i, t i ≠ 0) (inj : Function.Injective t) :
    ∃ d : K, d ≠ 0 ∧ (∀ i, t i ≠ d) ∧
      ∀ b : K, b = 0 ∨ b = t 0 ∨ b = t 1 ∨ b = t 2 ∨ b = d := by
  classical
  let s : Finset K := {0,t 0,t 1,t 2}
  have h₀₁ := inj.ne (by decide : (0:Fin 3) ≠ 1)
  have h₀₂ := inj.ne (by decide : (0:Fin 3) ≠ 2)
  have h₁₂ := inj.ne (by decide : (1:Fin 3) ≠ 2)
  have hs : s.card = 4 := by
    simp [s,Finset.card_insert_of_notMem,h₀₁,h₀₂,h₁₂,Ne.symm (nz 0),Ne.symm (nz 1),Ne.symm (nz 2)]
  obtain ⟨d,_,hd⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < (Finset.univ : Finset K).card by rw [hs,card_univ,q]; decide)
  have hall : insert d s = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_insert_of_notMem hd,hs,card_univ,q])
  have avoid {x} (hx : x ∈ s) : x ≠ d := by rintro rfl; exact hd hx
  refine ⟨d,(avoid (by simp [s] : (0:K) ∈ s)).symm,?_,?_⟩
  · intro i
    apply avoid
    fin_cases i <;> simp [s]
  intro b
  have hb : b ∈ insert d s := by rw [hall]; exact mem_univ _
  simp only [s,mem_insert,mem_singleton] at hb
  exact or_iff_not_imp_left.mpr (fun h0 => by
    rcases hb with hd|h|h|h|h
    · exact Or.inr (Or.inr (Or.inr hd))
    · exact False.elim (h0 h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h)))

end Degree

section Selector

open MvPolynomial Finset
variable {K : Type} [Field K] [Fintype K]

/-- Among triples with distinct nonzero labels, a polynomial of degree six
isolates any fixed one. The degree-six part is independent of the triple. -/
lemma isolate (q : Fintype.card K = 5) (t : Fin 3 → K)
    (nz : ∀ i, t i ≠ 0) (inj : Function.Injective t) :
    let r : Fin 6 → Fin 3 := ![0,0,0,1,1,2]
    ∃ T : MvPolynomial (Fin 3) K,
      (T - ∏ j, X (r j)).totalDegree ≤ 5 ∧ eval t T ≠ 0 ∧
        ∀ x : Fin 3 → K, (∀ i, x i ≠ 0) → Function.Injective x → eval x T ≠ 0 → x = t := by
  intro r
  obtain ⟨d,_,avoid,hK⟩ := fifth q t nz inj
  let y : Fin 6 → K := ![t 1,t 2,d,t 2,d,d]
  let L : Fin 6 → MvPolynomial (Fin 3) K := fun j => X (r j)
  let T : MvPolynomial (Fin 3) K := ∏ j, (L j + C (-y j))
  have ev (x : Fin 3 → K) : eval x T ≠ 0 ↔ ∀ j, x (r j) ≠ y j := by
    simp only [T,L,map_prod,map_add,eval_X,eval_C,← sub_eq_add_neg,ne_eq,
      Finset.prod_eq_zero_iff,mem_univ,true_and,not_exists,sub_eq_zero]
  have h₀₁ := inj.ne (by decide : (0:Fin 3) ≠ 1)
  have h₀₂ := inj.ne (by decide : (0:Fin 3) ≠ 2)
  have h₁₂ := inj.ne (by decide : (1:Fin 3) ≠ 2)
  refine ⟨T,?_,(ev _).mpr ?_,?_⟩
  · have e := drop_degree univ L (fun j => -y j)
      (by intro i; simp [L])
    rw [card_univ,Fintype.card_fin] at e
    exact e
  · intro j
    fin_cases j
    · exact h₀₁
    · exact h₀₂
    · exact avoid 0
    · exact h₁₂
    · exact avoid 1
    · exact avoid 2
  intro x xn xi hx
  have miss := (ev x).mp hx
  have e₀ : x 0 = t 0 := by
    rcases hK (x 0) with h | h | h | h | h
    · exact False.elim (xn _ h)
    · exact h
    · exact False.elim (miss 0 h)
    · exact False.elim (miss 1 h)
    · exact False.elim (miss 2 h)
  have e₁ : x 1 = t 1 := by
    rcases hK (x 1) with h | h | h | h | h
    · exact False.elim (xn _ h)
    · exact False.elim (xi.ne (by decide : (1:Fin 3) ≠ 0) (h.trans e₀.symm))
    · exact h
    · exact False.elim (miss 3 h)
    · exact False.elim (miss 4 h)
  have e₂ : x 2 = t 2 := by
    rcases hK (x 2) with h | h | h | h | h
    · exact False.elim (xn _ h)
    · exact False.elim (xi.ne (by decide : (2:Fin 3) ≠ 0) (h.trans e₀.symm))
    · exact False.elim (xi.ne (by decide : (2:Fin 3) ≠ 1) (h.trans e₁.symm))
    · exact h
    · exact False.elim (miss 5 h)
  funext i
  fin_cases i
  · exact e₀
  · exact e₁
  · exact e₂

/-- Nonzero values confined to the 24 triples of distinct nonzero elements
force a nonzero leading moment. Products with the same linear factors
have the same moment, even when the constant terms are changed. -/
lemma moment {ι : Type} (q : Fintype.card K = 5)
    (s : Finset ι) (L : ι → MvPolynomial (Fin 3) K) (b : ι → K)
    (h : ∀ i, (L i).totalDegree ≤ 1) (size : s.card ≤ 6)
    (hs : ∀ x : Fin 3 → K, (∏ i ∈ s, (eval x (L i) + b i)) ≠ 0 →
      (∀ i, x i ≠ 0) ∧ Function.Injective x)
    (t : Fin 3 → K) (nz : ∀ i, t i ≠ 0) (inj : Function.Injective t) :
    let r : Fin 6 → Fin 3 := ![0,0,0,1,1,2]
    (∏ i ∈ s, (eval t (L i) + b i)) ≠ 0 ↔
      (∑ x : Fin 3 → K, eval x (∏ i ∈ s, L i) *
        eval x (∏ j, (X (r j) : MvPolynomial (Fin 3) K))) ≠ 0 := by
  classical
  intro r
  obtain ⟨T,hl,ht,honly⟩ := isolate q t nz inj
  let P := ∏ i ∈ s, (L i + C (b i))
  have ev (x : Fin 3 → K) : eval x P = ∏ i ∈ s, (eval x (L i) + b i) := by
    simp only [P,map_prod,map_add,eval_C]
  have dm := drop_degree s L b h
  have dd : (P - ∏ i ∈ s, L i).totalDegree ≤ 5 := dm.trans (by omega)
  have hu : (∏ j, (X (r j) : MvPolynomial (Fin 3) K)).totalDegree ≤ 6 := by
    simpa using prod_le (univ : Finset (Fin 6)) (fun j => (X (r j) : MvPolynomial (Fin 3) K))
      (by intro i; simp)
  have sum := top_sum (T := T) q ((affine_le s L b h).trans size) hu dd hl
  rw [← sum, Finset.sum_eq_single t,ev]
  · exact (mul_ne_zero_iff.trans (and_iff_left ht)).symm
  · intro x _ hxt
    by_cases e : eval x P = 0
    · rw [e,zero_mul]
    have good := hs x (by rwa [← ev])
    have e' : eval x T = 0 := by
      by_contra k
      exact hxt (honly x good.1 good.2 k)
    rw [e',mul_zero]
  · simp

end Selector

section LinearFactors

open MvPolynomial Finset
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

lemma linear_polys {m : ℕ} (R : (Fin m → K) →ₗ[K] (V →ₗ[K] K)) :
    ∃ L : V → MvPolynomial (Fin m) K, (∀ z, (L z).totalDegree ≤ 1) ∧
      ∀ t z, eval t (L z) = R t z := by
  let v (i : Fin m) := R (fun j => if i = j then 1 else 0)
  refine ⟨fun z => ∑ i, X i * C (v i z),?_,?_⟩
  · intro z
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simp)
  intro t z
  conv_rhs => rw [LinearMap.pi_apply_eq_sum_univ R t]
  simp only [map_sum,map_mul,eval_X,eval_C,LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, v]

variable [Fintype K]

lemma detect (q : Fintype.card K = 5)
    (R : (Fin 3 → K) →ₗ[K] (V →ₗ[K] K)) (z : V)
    (active : ∃ t, R t z ≠ 0) (u : Fin 3 → K)
    (nz : ∀ i, u i ≠ 0) (inj : Function.Injective u) :
    ∃ t : Fin 3 → K, ((∀ i, t i ≠ 0) ∧ Function.Injective t) ∧ R t z ≠ 0 := by
  obtain ⟨d,hd,havoid,_⟩ := fifth q u nz inj
  by_contra! bad
  have zero : R u z = 0 := bad u ⟨nz,inj⟩
  have each (i : Fin 3) : R (fun j => if i = j then 1 else 0) z = 0 := by
    let w : Fin 3 → K := fun j => if i = j then 1 else 0
    let t := u + (d - u i) • w
    have ev (j : Fin 3) : t j = if i = j then d else u j := by
      by_cases h : i = j
      · subst j; simp [t,w]
      · simp [t,w,h]
    have good : (∀ j, t j ≠ 0) ∧ Function.Injective t := by
      constructor
      · intro j; rw [ev]; split <;> first | exact hd | exact nz _
      intro a b h
      rw [ev,ev] at h
      split at h <;> split at h
      · grind
      · exact False.elim (havoid _ h.symm)
      · exact False.elim (havoid _ h)
      exact inj h
    have hzero := bad t good
    rw [show t = u + (d-u i) • w from rfl,map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,zero,zero_add] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (havoid i).symm)
  obtain ⟨t,ht⟩ := active
  apply ht
  rw [LinearMap.pi_apply_eq_sum_univ R t, LinearMap.sum_apply]
  apply sum_eq_zero
  intro i _
  rw [LinearMap.smul_apply,each,smul_zero]

lemma kill_constant (q : Fintype.card K = 5)
    (R : (Fin 3 → K) →ₗ[K] (V →ₗ[K] K)) (z : V)
    (active : ∃ t, R t z ≠ 0) (u : Fin 3 → K)
    (good : (∀ i, u i ≠ 0) ∧ Function.Injective u) (c : K)
    (h : ∀ t, ((∀ i, t i ≠ 0) ∧ Function.Injective t) → R t z + c ≠ 0) :
    c = 0 := by
  obtain ⟨t,⟨nz,inj⟩,ht⟩ := detect q R z active u good.1 good.2
  by_contra hc
  let a := -c / R t z
  have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) ht
  have g : (∀ i, (a • t) i ≠ 0) ∧ Function.Injective (a • t) := by
    constructor
    · exact fun i => mul_ne_zero ha (nz i)
    exact fun _ _ he => inj (mul_left_cancel₀ ha he)
  apply h (a • t) g
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,div_mul_cancel₀ _ ht,neg_add_cancel]

end LinearFactors

section SmallSections

open MvPolynomial Finset
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]

/-- A section changing at most six constraints is rigid. On removing the
changed constraints, all good functionals have the six missing values
prescribed by their three projected coordinates. -/
lemma six (q : Fintype.card K = 5) (A B T : Finset V)
    (P : (V →ₗ[K] K) →ₗ[K] (Fin 3 → K))
    (R : (Fin 3 → K) →ₗ[K] (V →ₗ[K] K)) (rinv : ∀ t, P (R t) = t)
    (hB : ∀ z ∈ B, ∀ t, R t z = 0) (hT : T ⊆ A)
    (hA : ∀ z ∈ A, z ∉ T → ∀ t, R t z = 0)
    (active : ∀ z ∈ T, ∃ t, R t z ≠ 0) (size : T.card ≤ 6)
    (h : V →ₗ[K] K) (ha : ∀ z ∈ A, h z ≠ 0) (hb : ∀ z ∈ B, h z ≠ 0)
    (sep : ∀ f : V →ₗ[K] K, (∀ z ∈ A, f z ≠ 0) → (∀ z ∈ B, f z ≠ 0) →
      (∀ i, P f i ≠ 0) ∧ Function.Injective (P f)) :
    T.card = 6 ∧ ∀ f : V →ₗ[K] K, (∀ z ∈ A, z ∉ T → f z ≠ 0) →
      (∀ z ∈ B, f z ≠ 0) → ∀ z ∈ T, f z = R (P f) z := by
  classical
  obtain ⟨L,hl,ev⟩ := linear_polys R
  let b (f : V →ₗ[K] K) (z : V) := f z - R (P f) z
  have supported (f : V →ₗ[K] K) (fa : ∀ z ∈ A, z ∉ T → f z ≠ 0)
      (fb : ∀ z ∈ B, f z ≠ 0) (t : Fin 3 → K)
      (nonzero : (∏ z ∈ T, (eval t (L z) + b f z)) ≠ 0) :
      (∀ i, t i ≠ 0) ∧ Function.Injective t := by
    let g := R t + (f - R (P f))
    have pg : P g = t := by simp [g,rinv]
    have gb : ∀ z ∈ B, g z ≠ 0 := by
      intro z hz
      simpa [g,hB z hz] using fb z hz
    have ga : ∀ z ∈ A, g z ≠ 0 := by
      intro z hz
      by_cases ht : z ∈ T
      · have z0 := (Finset.prod_ne_zero_iff.mp nonzero) z ht
        rwa [ev] at z0
      simpa [g,hA z hz ht] using fa z hz ht
    simpa only [pg] using sep g ga gb
  have hsep := sep h ha hb
  have start : (∏ z ∈ T, (eval (P h) (L z) + b h z)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    rw [ev,show b h z = h z - R (P h) z from rfl,add_sub_cancel]
    exact ha z (hT hz)
  let r : Fin 6 → Fin 3 := ![0,0,0,1,1,2]
  let U : MvPolynomial (Fin 3) K := ∏ j, X (r j)
  have lead : (∑ t : Fin 3 → K, eval t (∏ z ∈ T, L z) * eval t U) ≠ 0 :=
    (moment q T L (b h) hl size (supported h (fun z hz _ => ha z hz) hb)
      (P h) hsep.1 hsep.2).mp start
  constructor
  · by_contra ne
    apply lead
    have low : U.totalDegree ≤ 6 := by
      simpa using prod_le (univ : Finset (Fin 6)) (fun j => (X (r j) : MvPolynomial (Fin 3) K))
        (by intro i; simp)
    have deg : ((∏ z ∈ T, L z)*U).totalDegree < (Fintype.card K-1)*Fintype.card (Fin 3) :=
      lt_of_le_of_lt ((totalDegree_mul _ _).trans (Nat.add_le_add (prod_le T L hl) low))
        (by rw [q,Fintype.card_fin]; omega)
    simpa only [map_mul] using MvPolynomial.sum_eval_eq_zero _ deg
  intro f fa fb z hz
  apply sub_eq_zero.mp
  apply kill_constant q R z (active z hz) (P h) hsep (b f z)
  intro t ht
  have good := (moment q T L (b f) hl size (supported f fa fb) t ht.1 ht.2).mpr lead
  have hgood := Finset.prod_ne_zero_iff.mp good z hz
  rwa [ev] at hgood

/-- If a projection to two coordinates vanishes on all good functionals,
each of its sections fixed on B must change at least eight constraints in A. -/
lemma eight (q : Fintype.card K = 5) (A B T : Finset V)
    (P : (V →ₗ[K] K) →ₗ[K] (Fin 2 → K))
    (R : (Fin 2 → K) →ₗ[K] (V →ₗ[K] K)) (rinv : ∀ t, P (R t) = t)
    (hB : ∀ z ∈ B, ∀ t, R t z = 0) (hT : T ⊆ A)
    (hA : ∀ z ∈ A, z ∉ T → ∀ t, R t z = 0)
    (h : V →ₗ[K] K) (ha : ∀ z ∈ A, h z ≠ 0) (hb : ∀ z ∈ B, h z ≠ 0)
    (zero : ∀ f : V →ₗ[K] K, (∀ z ∈ A, f z ≠ 0) → (∀ z ∈ B, f z ≠ 0) → P f = 0) :
    8 ≤ T.card := by
  classical
  obtain ⟨L,hl,ev⟩ := linear_polys R
  let Q : MvPolynomial (Fin 2) K := ∏ z ∈ T, (L z + C (h z))
  have eq (t : Fin 2 → K) : eval t Q = ∏ z ∈ T, (R t z + h z) := by
    simp only [Q,map_prod,map_add,eval_C,ev]
  have only (t : Fin 2 → K) (ht : eval t Q ≠ 0) : t = 0 := by
    rw [eq] at ht
    have allA : ∀ z ∈ A, (R t + h) z ≠ 0 := by
      intro z hz
      by_cases hh : z ∈ T
      · exact (Finset.prod_ne_zero_iff.mp ht) z hh
      simpa [hA z hz hh] using ha z hz
    have allB : ∀ z ∈ B, (R t + h) z ≠ 0 := by
      intro z hz
      simpa [hB z hz] using hb z hz
    have res := zero _ allA allB
    rwa [map_add,rinv,zero h ha hb,add_zero] at res
  by_contra! few
  have hd : Q.totalDegree < (Fintype.card K-1)*Fintype.card (Fin 2) := by
    rw [q,Fintype.card_fin]
    exact lt_of_le_of_lt (affine_le _ _ _ hl) few
  have e := MvPolynomial.sum_eval_eq_zero _ hd
  rw [Finset.sum_eq_single 0] at e
  · rw [eq] at e
    apply (Finset.prod_ne_zero_iff.mpr ?_) e
    intro z hz
    simpa using ha z (hT hz)
  · intro t _ ne
    by_contra nz
    exact ne (only _ nz)
  · simp

end SmallSections

section Interpolation

open Module
variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Prescribe values on an independent set by extending it to a basis. -/
lemma assign (D : Set V) (hd : LinearIndepOn K id D) (f : V → K) :
    ∃ g : V →ₗ[K] K, ∀ z ∈ D, g z = f z := by
  let b : Basis _ K V := .mk (hd.linearIndepOn_extend (Set.subset_univ _)) <| by
    simpa using hd.span_extend_eq_span (Set.subset_univ _)
  refine ⟨b.constr K (fun j => f j.val),fun z hz => ?_⟩
  let i : hd.extend (Set.subset_univ _) := ⟨z,hd.subset_extend _ hz⟩
  have hi : b i = z := by simp [b,i]
  simpa only [hi] using b.constr_basis K (fun j => f j.val) i

lemma assign_block [Fintype ι] (D : Set V) (hd : LinearIndepOn K id D)
    (p : ι → V) (hp : ∀ i, p i ∈ D) (inj : Function.Injective p) :
    ∃ R : (ι → K) →ₗ[K] (V →ₗ[K] K), (∀ t i, R t (p i) = t i) ∧
      ∀ z ∈ D, (∀ i, z ≠ p i) → ∀ t, R t z = 0 := by
  classical
  choose g hg using fun i => assign D hd (fun z => if z = p i then 1 else 0)
  let R : (ι → K) →ₗ[K] (V →ₗ[K] K) :=
    { toFun := fun t => ∑ i, t i • g i
      map_add' := by intro a b; simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := by intro a b; simp only [Pi.smul_apply,smul_eq_mul,mul_smul,
        RingHom.id_apply,Finset.smul_sum] }
  have e (t : ι → K) (z : V) (hz : z ∈ D) :
      R t z = ∑ i, t i * (if z = p i then 1 else 0) := by
    change (∑ i, t i • g i) z = _
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,fun i => hg i z hz]
  refine ⟨R,?_,?_⟩
  · intro t i
    rw [e _ _ (hp i)]
    simp [inj.eq_iff]
  · intro z hz h t
    rw [e _ _ hz]
    simp [h]

/-- At codimension at least two, project onto two coordinates while
annihilating the entire given image. -/
lemma quotient_two [Fintype ι] {d : ℕ} (L : (Fin d → K) →ₗ[K] (ι → K))
    (h : d+2 ≤ Fintype.card ι) :
    ∃ (Q : (ι → K) →ₗ[K] (Fin 2 → K)) (S : (Fin 2 → K) →ₗ[K] (ι → K)),
      (∀ x, Q (L x) = 0) ∧ ∀ t, Q (S t) = t := by
  let W := LinearMap.range L
  let M := (ι → K) ⧸ W
  have dim : 2 ≤ finrank K M := by
    have a : finrank K M + finrank K W = Fintype.card ι :=
      W.finrank_quotient_add_finrank.trans (finrank_pi K)
    have b : finrank K W ≤ d := by
      simpa only [Module.finrank_pi,Fintype.card_fin] using L.finrank_range_le
    omega
  let e := (Module.finBasis K M).equivFun
  let r := LinearMap.funLeft K K (Fin.castLE dim)
  have sr : Function.Surjective r :=
    LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.castLE_injective dim)
  let Q := r.comp (e.toLinearMap.comp W.mkQ)
  have sq : Function.Surjective Q := sr.comp (e.surjective.comp W.mkQ_surjective)
  obtain ⟨S,hS⟩ := Q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sq)
  refine ⟨Q,S,?_,fun t => LinearMap.congr_fun hS t⟩
  intro x
  have hz : W.mkQ (L x) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr ⟨x,rfl⟩
  simp only [Q,LinearMap.comp_apply,hz,map_zero]

end Interpolation

section Projection

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]

/-- H1 excludes concentration in every subspace of codimension at least
two. The degree argument supplies its lower bound for every section. -/
lemma escape (small : H1) (q : Fintype.card K = 5)
    {ι : Type} [Fintype ι] {d : ℕ} (dim : d+2 ≤ Fintype.card ι)
    (A B : Finset V) (ia : LinearIndepOn K id (A : Set V)) (ib : LinearIndepOn K id (B : Set V))
    (h : V →ₗ[K] K) (ha : ∀ z ∈ A, h z ≠ 0) (hb : ∀ z ∈ B, h z ≠ 0)
    (P : (V →ₗ[K] K) →ₗ[K] (ι → K)) (L : (Fin d → K) →ₗ[K] (ι → K))
    (R : (ι → K) →ₗ[K] (V →ₗ[K] K))
    (rinv : ∀ t, P (R t) = t) (hB : ∀ z ∈ B, ∀ t, R t z = 0) :
    ∃ f : V →ₗ[K] K, (∀ z ∈ A, f z ≠ 0) ∧ (∀ z ∈ B, f z ≠ 0) ∧
      ∀ t, P f ≠ L t := by
  obtain ⟨Q,S,kill,inv⟩ := quotient_two L dim
  let F := Q.comp P
  by_contra! bad
  have zero (f : V →ₗ[K] K) (fa : ∀ z ∈ A, f z ≠ 0) (fb : ∀ z ∈ B, f z ≠ 0) :
      F f = 0 := by
    obtain ⟨t,eq⟩ := bad f fa fb
    rw [show F f = Q (P f) from rfl,eq,kill]
  have applySmall := small K V A B F q ia ib ⟨h,ha,hb⟩
    ⟨R.comp S,fun t => by simp only [F,LinearMap.comp_apply,rinv,inv],
      fun z hz t => hB z hz (S t)⟩
  obtain ⟨f,⟨fa,fb⟩,nz⟩ := applySmall
    (fun D hd T ht support => eight q A B T F D hd.1 hd.2 ht support h ha hb zero)
  exact nz (zero f fa fb)

/-- If at most six rows move, the good values on those rows lie in a
three-dimensional image after removing the rows. Use independence to
interpolate all six coordinates and apply escape with the sides swapped. -/
lemma many (small : H1) (q : Fintype.card K = 5)
    (A B T : Finset V) (ia : LinearIndepOn K id (A : Set V)) (ib : LinearIndepOn K id (B : Set V))
    (h : V →ₗ[K] K) (ha : ∀ z ∈ A, h z ≠ 0) (hb : ∀ z ∈ B, h z ≠ 0)
    (P : (V →ₗ[K] K) →ₗ[K] (Fin 3 → K)) (R : (Fin 3 → K) →ₗ[K] (V →ₗ[K] K))
    (rinv : ∀ t, P (R t) = t) (hB : ∀ z ∈ B, ∀ t, R t z = 0)
    (hT : T ⊆ A) (hA : ∀ z ∈ A, z ∉ T → ∀ t, R t z = 0)
    (sep : ∀ f : V →ₗ[K] K, (∀ z ∈ A, f z ≠ 0) → (∀ z ∈ B, f z ≠ 0) →
      (∀ i, P f i ≠ 0) ∧ Function.Injective (P f)) :
    7 ≤ T.card := by
  classical
  by_contra! few
  let S := T.filter fun z => ∃ t, R t z ≠ 0
  have sa : S ⊆ A := (Finset.filter_subset _ T).trans hT
  have off : ∀ z ∈ A, z ∉ S → ∀ t, R t z = 0 := by
    intro z hz hzs t
    by_cases hz' : z ∈ T
    · by_contra ne
      exact hzs (Finset.mem_filter.mpr ⟨hz',t,ne⟩)
    exact hA z hz hz' t
  have smallS : S.card ≤ 6 := (Finset.card_filter_le _ _).trans (by omega)
  obtain ⟨cardS,rigid⟩ := six q A B S P R rinv hB sa off
    (fun _ hz => (Finset.mem_filter.mp hz).2) smallS h ha hb sep
  let U := A \ S
  have ua : U ⊆ A := Finset.sdiff_subset
  have iu : LinearIndepOn K id (U : Set V) := ia.mono ua
  let Q : (V →ₗ[K] K) →ₗ[K] (S → K) := LinearMap.pi fun i => LinearMap.applyₗ (R := K) (M₂ := K) i.val
  have dim : 3+2 ≤ Fintype.card S := by rw [Fintype.card_coe,cardS]; decide
  obtain ⟨D,ev,out⟩ := assign_block (A : Set V) ia (fun i : S => i.val)
    (fun i => sa i.property) Subtype.val_injective
  have inv : ∀ t, Q (D t) = t := fun t => funext (ev t)
  have hz : ∀ z ∈ U, ∀ t, D t z = 0 := by
    intro z hzu
    apply out z (ua hzu)
    intro i eq
    exact (Finset.mem_sdiff.mp hzu).2 (eq.symm ▸ i.property)
  obtain ⟨f,fb,fu,avoid⟩ := escape small q dim B U ib iu h hb
    (fun z hzu => ha z (ua hzu)) Q (Q.comp R) D inv hz
  apply avoid (P f)
  funext i
  exact rigid f (fun z hza hzs => fu z (Finset.mem_sdiff.mpr ⟨hza,hzs⟩)) fb i.val i.property

lemma collision (small : H1) (dense : H2) (q : Fintype.card K = 5)
    (A B : Finset V) (ia : LinearIndepOn K id (A : Set V)) (ib : LinearIndepOn K id (B : Set V))
    (h : V →ₗ[K] K) (ha : ∀ z ∈ A, h z ≠ 0) (hb : ∀ z ∈ B, h z ≠ 0)
    (P : (V →ₗ[K] K) →ₗ[K] (Fin 3 → K)) (R : (Fin 3 → K) →ₗ[K] (V →ₗ[K] K))
    (rinv : ∀ t, P (R t) = t) (hB : ∀ z ∈ B, ∀ t, R t z = 0) :
    ∃ f : V →ₗ[K] K, (∀ z ∈ A, f z ≠ 0) ∧ (∀ z ∈ B, f z ≠ 0) ∧
      ¬ ((∀ i, P f i ≠ 0) ∧ Function.Injective (P f)) := by
  by_contra miss
  have sep (f : V →ₗ[K] K) (fa : ∀ z ∈ A, f z ≠ 0) (fb : ∀ z ∈ B, f z ≠ 0) :
      (∀ i, P f i ≠ 0) ∧ Function.Injective (P f) := by
    by_contra ne
    exact miss ⟨f,fa,fb,ne⟩
  have hn : P h ≠ 0 := fun e => (sep h ha hb).1 0 (by rw [e]; rfl)
  let L : (Fin 1 → K) →ₗ[K] (Fin 3 → K) :=
    (LinearMap.toSpanSingleton K (Fin 3 → K) (P h)).comp (LinearMap.proj 0)
  obtain ⟨k,ka,kb,diff⟩ := escape small q (by simp : 1+2 ≤ Fintype.card (Fin 3)) A B ia ib h ha hb
    P L R rinv hB
  have hdiff : ∀ c : K, P k ≠ c • P h := fun c => diff (fun _ => c)
  obtain ⟨f,⟨fa,fb⟩,bad⟩ := dense K V A B P q ia ib
    ⟨h,k,⟨ha,hb⟩,⟨ka,kb⟩,hn,hdiff⟩ ⟨R,rinv,hB⟩
    (fun D hd T ht sup => many small q A B T ia ib h ha hb P D hd.1 hd.2 ht sup sep)
  exact bad (sep f fa fb)

end Projection

section Support

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- A clique in the union of two equivalence relations is already
contained in one equivalence class. Here the relations are congruence
modulo the two spans. -/
lemma one_side (S : Finset V) (p : V → V) (U W : Submodule K V)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → p x - p y ∈ U ∨ p x - p y ∈ W) :
    (∀ x ∈ S, ∀ y ∈ S, p x - p y ∈ U) ∨ (∀ x ∈ S, ∀ y ∈ S, p x - p y ∈ W) := by
  by_cases allU : ∀ x ∈ S, ∀ y ∈ S, p x - p y ∈ U
  · exact Or.inl allU
  push Not at allU
  obtain ⟨a,ha,b,hb,bad⟩ := allU
  have ab := (h a ha b hb (by rintro rfl; simp at bad)).resolve_left bad
  have fixed (x : V) (hx : x ∈ S) : p x - p b ∈ W := by
    by_cases xb : p x - p b ∈ W
    · exact xb
    have ub := (h x hx b hb (by rintro rfl; simp at xb)).resolve_right xb
    have ax : p a - p x ∉ U := by
      intro ua
      exact bad (by simpa using U.add_mem ua ub)
    have wx := (h a ha x hx (by rintro rfl; simp at ax)).resolve_left ax
    simpa using W.sub_mem ab wx
  right
  intro x hx y hy
  simpa using W.sub_mem (fixed x hx) (fixed y hy)

lemma four (A B : Set V) (D : Finset V) (g : V →ₗ[K] K) (S : Finset V)
    (ia : LinearIndepOn K id A) (hs : S.card = 5) (cover : (S : Set V) ⊆ A ∪ B)
    (nz : ∀ x ∈ S, g x ≠ 0) (zero : ∀ x ∈ D, g x = 0)
    (side : ∀ x ∈ S, ∀ y ∈ S, (g x)⁻¹ • x - (g y)⁻¹ • y ∈
      Submodule.span K (A ∩ (D : Set V))) :
    ∃ p : Fin 4 → V, Function.Injective p ∧ (∀ i, p i ∈ S) ∧ ∀ i, p i ∈ B := by
  classical
  let T := S.filter (fun x => x ∈ B)
  have one : (S \ T).card ≤ 1 := by
    by_contra! lt
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp lt
    have inside : ∀ z ∈ S \ T, z ∈ S ∧ z ∈ A := by
      intro z hz
      obtain ⟨s,t⟩ := Finset.mem_sdiff.mp hz
      exact ⟨s,(cover s).resolve_right (fun he => t (Finset.mem_filter.mpr ⟨s,he⟩))⟩
    obtain ⟨sx,ax⟩ := inside x hx
    obtain ⟨sy,ay⟩ := inside y hy
    obtain ⟨f,hf⟩ := assign A ia (fun z => if z = x then 1 else 0)
    have zA : Submodule.span K (A ∩ (D : Set V)) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      intro z hz
      have n : z ≠ x := fun hzx => nz x sx (hzx ▸ zero z hz.2)
      exact LinearMap.mem_ker.mpr (by rw [hf z hz.1,if_neg n])
    have e := LinearMap.mem_ker.mp (zA (side x sx y sy))
    simp only [map_sub,map_smul,smul_eq_mul,hf x ax,hf y ay,if_true,
      if_neg ne.symm,mul_one,mul_zero,sub_zero] at e
    exact inv_ne_zero (nz x sx) e
  have size : Fintype.card (Fin 4) ≤ Fintype.card T := by
    have eq := Finset.card_sdiff_add_card_eq_card (show T ⊆ S from Finset.filter_subset _ S)
    rw [Fintype.card_fin,Fintype.card_coe]
    omega
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le size
  exact ⟨fun i => (p i).val, Subtype.val_injective.comp p.injective,
    fun i => (Finset.mem_filter.mp (p i).property).1,
    fun i => (Finset.mem_filter.mp (p i).property).2⟩

end Support

section Labels

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]

/-- Interpolating on four points of B supplies a section on which the
three differences of ratios are independent coordinates. -/
lemma from_four (small : H1) (dense : H2) (q : Fintype.card K = 5)
    (A B : Set V) (D : Finset V) (g : V →ₗ[K] K) (S : Finset V)
    (ia : LinearIndepOn K id A) (ib : LinearIndepOn K id B)
    (cover : (D : Set V) ⊆ A ∪ B)
    (nz : ∀ x ∈ S, g x ≠ 0) (zero : ∀ x ∈ D, g x = 0)
    (p : Fin 4 → V) (inj : Function.Injective p)
    (hs : ∀ i, p i ∈ S) (pb : ∀ i, p i ∈ B)
    (h : V →ₗ[K] K) (hh : ∀ z ∈ D, h z ≠ 0) :
    ∃ f : V →ₗ[K] K, (∀ z ∈ D, f z ≠ 0) ∧
      ¬ Set.InjOn (fun z => f z / g z) (S : Set V) := by
  classical
  let X := D.filter fun z => z ∈ A
  let Y := D.filter fun z => z ∈ B
  have ix : LinearIndepOn K id (X : Set V) :=
    ia.mono (fun _ hz => (Finset.mem_filter.mp hz).2)
  have iy : LinearIndepOn K id (Y : Set V) :=
    ib.mono (fun _ hz => (Finset.mem_filter.mp hz).2)
  let v (i : Fin 3) := p i.succ
  have vi : Function.Injective v := fun _ _ e => Fin.succ_injective _ (inj e)
  have va (i : Fin 3) : v i ≠ p 0 := inj.ne (Fin.succ_ne_zero i)
  have vn (i : Fin 3) : g (v i) ≠ 0 := nz (v i) (hs _)
  obtain ⟨M,ev,out⟩ := assign_block B ib v (fun i => pb i.succ) vi
  let scale : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
    LinearMap.pi fun i => g (v i) • (LinearMap.proj i : (Fin 3 → K) →ₗ[K] K)
  let R := M.comp scale
  let val (x : V) : (V →ₗ[K] K) →ₗ[K] K :=
    (g x)⁻¹ • LinearMap.applyₗ (R := K) (M₂ := K) x
  let P : (V →ₗ[K] K) →ₗ[K] (Fin 3 → K) :=
    LinearMap.pi (fun i => val (v i) - val (p 0))
  have pe (f : V →ₗ[K] K) (i : Fin 3) :
      P f i = f (v i) / g (v i) - f (p 0) / g (p 0) := by
    change (g (v i))⁻¹ * f (v i) - (g (p 0))⁻¹ * f (p 0) = _
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_comm (f (v i)),mul_comm (f (p 0))]
  have inv (t : Fin 3 → K) : P (R t) = t := by
    funext i
    have e : R t (p 0) = 0 := out _ (pb 0) (fun j => (va j).symm) (scale t)
    have d : R t (v i) = g (v i) * t i := ev (scale t) i
    rw [pe,e,d,zero_div,sub_zero,mul_div_cancel_left₀ _ (vn i)]
  have y0 : ∀ z ∈ Y, ∀ t, R t z = 0 := by
    intro z hz t
    obtain ⟨hd,hb⟩ := Finset.mem_filter.mp hz
    exact out z hb (fun i e => vn i (e ▸ zero z hd)) (scale t)
  obtain ⟨f,fx,fy,bad⟩ := collision small dense q X Y ix iy h
    (fun z hz => hh z (Finset.mem_filter.mp hz).1)
    (fun z hz => hh z (Finset.mem_filter.mp hz).1) P R inv y0
  refine ⟨f,?_,?_⟩
  · intro z hz
    rcases cover hz with a | b
    · exact fx z (Finset.mem_filter.mpr ⟨hz,a⟩)
    exact fy z (Finset.mem_filter.mpr ⟨hz,b⟩)
  intro hi
  apply bad
  constructor
  · intro i e
    rw [pe] at e
    exact va i (hi (hs i.succ) (hs 0) (sub_eq_zero.mp e))
  intro i j e
  rw [pe,pe] at e
  exact vi (hi (hs i.succ) (hs j.succ) (sub_left_inj.mp e))

end Labels

theorem main : H1 → H2 → OMA.R_mo_179168_R1_H1_R1.H1 := by
  intro small dense K V _ _ _ _ _ I A B q cover ia ib _ _ g size pairs ok
  obtain ⟨h,hh⟩ := ok
  let S := I.filter fun z => g z ≠ 0
  let D := I.filter fun z => g z = 0
  have cs : (S : Set V) ⊆ A ∪ B := fun _ hz => cover (Finset.mem_filter.mp hz).1
  have cd : (D : Set V) ⊆ A ∪ B := fun _ hz => cover (Finset.mem_filter.mp hz).1
  have nz : ∀ z ∈ S, g z ≠ 0 := fun _ hz => (Finset.mem_filter.mp hz).2
  have zero : ∀ z ∈ D, g z = 0 := fun _ hz => (Finset.mem_filter.mp hz).2
  have good : ∀ z ∈ D, h z ≠ 0 :=
    fun z hz => hh z (Finset.mem_filter.mp hz).1 (zero z hz)
  have avail : ∃ f : V →ₗ[K] K, (∀ z ∈ D, f z ≠ 0) ∧
      ¬ Set.InjOn (fun z => f z / g z) (S : Set V) := by
    let v (z : V) := (g z)⁻¹ • z
    let U := Submodule.span K (A ∩ (D : Set V))
    let W := Submodule.span K (B ∩ (D : Set V))
    have edges : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → v x - v y ∈ U ∨ v x - v y ∈ W :=
      fun x hx y hy ne => pairs x (Finset.mem_filter.mp hx).1 (nz x hx)
        y (Finset.mem_filter.mp hy).1 (nz y hy) ne
    rcases one_side S v U W edges with side | side
    · obtain ⟨p,inj,hs,pb⟩ := four A B D g S ia size cs nz zero side
      exact from_four small dense q A B D g S ia ib cd nz zero p inj hs pb h good
    · have cs' : (S : Set V) ⊆ B ∪ A := by rwa [Set.union_comm]
      have cd' : (D : Set V) ⊆ B ∪ A := by rwa [Set.union_comm]
      obtain ⟨p,inj,hs,pa⟩ := four B A D g S ib size cs' nz zero side
      exact from_four small dense q B A D g S ib ia cd' nz zero p inj hs pa h good
  obtain ⟨f,hf,ne⟩ := avail
  exact ⟨f,fun z hz eq => hf z (Finset.mem_filter.mpr ⟨hz,eq⟩),ne⟩

end OMA.R_mo_179168_R1_H1_R1_H1_R1
