import OMAStatements.S_oeis_a001171

/-!
# The A001171 recurrence by weighted loop equations

Source: https://oeis.org/A001171
Credit: @damred

This is a direct proof. It needs neither a real/complex moment
comparison nor a closed formula for the individual terms.

Use an m by m matrix Z of formal real standard Gaussians, set A=ZᵀZ,
and write P(k)=tr(A^k).  For a nonempty list L of positive lengths let
T(L) be the coefficient of m² in the expectation of the product of P(k)
over L.  We also take T(L)=0 if a zero length occurs and the total
length is positive. Wick expansion gives T([n])=a(n), since each
matching contributes m to the power of its total component count.

Integration by parts gives the single loop equation T_cut. At a
distinguished part n+1 it has three terms: shorten the part, split it
into two parts totalling n, or join it to a part of length j in the
tail, with multiplicity 2j. All of this is polynomial algebra over ℚ.

The finite closure used here is to sum this equation over all ordered
compositions of the same total, with monomial weights in the lengths.
For example Q012(n) = sum of j k² T([i,j,k]) over positive i+j+k=n.
Q0 is the desired sequence. We need only moments of weight at most six
(number of parts plus degree). Their equations C come from the loop
equation, and D from multiplying a summand by the sum of its lengths.
The last section gives a rational linear certificate eliminating every
auxiliary moment. Its index n is four less than the OEIS index.
-/


-- uses note #1003342
-- Source: @Hypocrita000, Left to Solve desk, oeis-a001171 (2026-12-02).
namespace A001171Partial

theorem componentCard_eq_one {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    Nat.card G.ConnectedComponent = 1 ↔ G.Connected := by
  rw [Nat.card_eq_one_iff_unique, SimpleGraph.connected_iff]
  constructor
  · rintro ⟨h, _⟩
    exact ⟨fun u v => SimpleGraph.ConnectedComponent.eq.mp (h.elim
      (G.connectedComponentMk u) (G.connectedComponentMk v)), inferInstance⟩
  · rintro ⟨h, _⟩
    exact ⟨h.subsingleton_connectedComponent, inferInstance⟩

end A001171Partial


/-! ## Formal Gaussian moments, integration by parts and Wick matching. -/

noncomputable section
namespace Sequential
open MvPolynomial Finset
variable {ι : Type} [Fintype ι]

def moment : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | n+2 => (n+1:ℚ) * moment n

def E : MvPolynomial ι ℚ →ₗ[ℚ] ℚ :=
  (Finsupp.linearCombination ℚ (fun d : ι →₀ ℕ => ∏ i, moment (d i))).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

lemma E_mono (d : ι →₀ ℕ) (a : ℚ) :
    E (monomial d a) = a * ∏ i, moment (d i) := by
  change Finsupp.linearCombination ℚ (fun d : ι →₀ ℕ => ∏ i, moment (d i))
    (Finsupp.single d a) = _
  rw [Finsupp.linearCombination_single, smul_eq_mul]

lemma E_one : E (1 : MvPolynomial ι ℚ) = 1 := by
  rw [one_def, E_mono]
  simp [moment]

/-- Formal Gaussian integration by parts. -/
lemma ibp (i : ι) (p : MvPolynomial ι ℚ) : E (X i * p) = E (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]
  | monomial d a =>
    rw [X, monomial_mul, pderiv_monomial, E_mono, E_mono,
      ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => moment ((d - Finsupp.single i 1 : ι →₀ ℕ) j)) (mem_univ i)]
    have h : (∏ j ∈ univ.erase i, moment ((Finsupp.single i 1 + d : ι →₀ ℕ) j)) =
        ∏ j ∈ univ.erase i, moment ((d - Finsupp.single i 1 : ι →₀ ℕ) j) := by
      apply prod_congr rfl
      intro j hj
      simp [(mem_erase.mp hj).1.symm]
    rw [h]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]
    have hm : moment (1 + d i) = (d i : ℚ) * moment (d i - 1) := by
      cases d i with
      | zero => simp [moment]
      | succ k => rw [add_comm, moment]; simp
    rw [hm]
    ring

omit [Fintype ι] in
lemma pd_prod {α : Type} [DecidableEq α] (s : Finset α) (f : α → MvPolynomial ι ℚ) (i : ι) :
    pderiv i (∏ x ∈ s, f x) = ∑ x ∈ s, pderiv i (f x) * ∏ y ∈ s.erase x, f y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [prod_insert h, sum_insert h, erase_insert h, Derivation.leibniz, ih, smul_eq_mul,
      smul_eq_mul, Finset.mul_sum]
    rw [mul_comm (∏ x ∈ s, f x), add_comm]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hx h).symm, prod_insert (notMem_mono (erase_subset _ _) h)]
    ring

abbrev Paired {α : Type} (v : α → ι) :=
  {m : α → α // ∀ a, m (m a) = a ∧ m a ≠ a ∧ v (m a) = v a}

abbrev Others {α : Type} (i j : α) := {k // k ≠ i ∧ k ≠ j}

def restPair {α : Type} {v : α → ι} (i : α) (m : Paired v) :
    Paired (fun t : Others i (m.val i) => v t.val) := by
  let f : Others i (m.val i) → Others i (m.val i) := fun t =>
    ⟨m.val t.val, fun h => t.property.2 ((m.property t.val).1.symm.trans (congrArg m.val h)),
      fun h => t.property.1 ((m.property t.val).1.symm.trans ((congrArg m.val h).trans (m.property i).1))⟩
  exact ⟨f, fun t => ⟨Subtype.ext (m.property _).1,
    fun h => (m.property _).2.1 (congrArg Subtype.val h), (m.property _).2.2⟩⟩

abbrev Partner {α : Type} (v : α → ι) (i : α) := {j // j ≠ i ∧ v j = v i}

def splitPair {α : Type} (v : α → ι) (i : α) (m : Paired v) :
    Σ j : Partner v i, Paired (fun t : Others i j.val => v t.val) :=
  ⟨⟨m.val i,(m.property i).2⟩, restPair i m⟩

def joinPair {α : Type} (v : α → ι) (i : α)
    (u : Σ j : Partner v i, Paired (fun t : Others i j.val => v t.val)) : Paired v := by
  classical
  rcases u with ⟨j,m⟩
  let f := fun t => if h : t = i then j.val else if h' : t = j.val then i
    else (m.val ⟨t,h,h'⟩).val
  have hi : f i = j.val := by simp [f]
  have hj : f j.val = i := by simp [f,j.property.1]
  have hk (t : Others i j.val) : f t.val = (m.val t).val := by
    simp [f,t.property.1,t.property.2]
  refine ⟨f, fun t => ?_⟩
  by_cases h : t = i
  · subst t; rw [hi,hj]; exact ⟨rfl,j.property⟩
  by_cases h' : t = j.val
  · subst t; rw [hj,hi]; exact ⟨rfl,j.property.1.symm,j.property.2.symm⟩
  let a : Others i j.val := ⟨t,h,h'⟩
  change f (f a.val) = a.val ∧ f a.val ≠ a.val ∧ v (f a.val) = v a.val
  rw [hk a,hk, (m.property a).1]
  exact ⟨rfl, fun h0 => (m.property a).2.1 (Subtype.ext h0), (m.property a).2.2⟩

omit [Fintype ι] in
lemma splitPair_eq {α : Type} {v : α → ι} {i : α} (m : Paired v)
    (j : Partner v i) (r : Paired (fun t : Others i j.val => v t.val))
    (h : m.val i = j.val) (hr : ∀ t : Others i j.val, m.val t.val = (r.val t).val) :
    splitPair v i m = ⟨j,r⟩ := by
  rcases j with ⟨j,hj⟩
  change m.val i = j at h
  subst j
  apply congrArg (Sigma.mk (β := fun j : Partner v i =>
    Paired (fun t : Others i j.val => v t.val)) ⟨m.val i,hj⟩)
  exact Subtype.ext (funext fun t => Subtype.ext (hr t))

def pairEquiv {α : Type} (v : α → ι) (i : α) :
    Paired v ≃ Σ j : Partner v i, Paired (fun t : Others i j.val => v t.val) where
  toFun := splitPair v i
  invFun := joinPair v i
  left_inv := by
    classical
    intro m
    ext t
    by_cases h : t = i
    · simp [joinPair,splitPair,h]
    by_cases h' : t = m.val i
    · simp [joinPair,splitPair,h',(m.property _).1,(m.property _).2.1]
    simp [joinPair,splitPair,h,h',restPair]
  right_inv := by
    classical
    rintro ⟨j,m⟩
    apply splitPair_eq
    · simp [joinPair]
    · intro t; simp [joinPair,t.property.1,t.property.2]

lemma wick {α : Type} [Fintype α] (v : α → ι) :
    E (∏ t, X (v t)) = Nat.card (Paired v) := by
  classical
  induction h : Fintype.card α using Nat.strong_induction_on generalizing α with
  | h n ih =>
    rcases isEmpty_or_nonempty α with hem | hne
    · let hp : Unique (Paired v) :=
        { default := ⟨id,fun t => isEmptyElim t⟩
          uniq := fun m => Subtype.ext (funext fun t => isEmptyElim t) }
      simp [E_one]
    let i : α := Classical.choice hne
    rw [← Finset.mul_prod_erase _ _ (mem_univ i), ibp, pd_prod, map_sum,
      Nat.card_congr (pairEquiv v i), Nat.card_sigma, Nat.cast_sum]
    let s := (univ.erase i).filter (fun j => v j = v i)
    have hs (j : α) : j ∈ s ↔ j ≠ i ∧ v j = v i := by simp [s]
    rw [← Finset.sum_subtype s hs (fun j =>
        (Nat.card (Paired (fun t : Others i j => v t.val)) : ℚ))]
    rw [show s = (univ.erase i).filter (fun j => v j = v i) from rfl, sum_filter]
    apply sum_congr rfl
    intro j hj
    by_cases hji : v j = v i
    · have ht : Fintype.card (Others i j) < n := by
        rw [← h]
        exact Fintype.card_subtype_lt (x:=i) (by simp)
      have he (t : α) : t ∈ (univ.erase i).erase j ↔ t ≠ i ∧ t ≠ j := by
        simp [and_comm]
      rw [if_pos hji, ← ih _ ht (fun t : Others i j => v t.val) rfl,
        Finset.prod_subtype (F:=inferInstanceAs (Fintype (Others i j))) _ he (fun t => X (R:=ℚ) (v t))]
      simp [hji]
    · simp [hji,MvPolynomial.pderiv_X_of_ne hji]

end Sequential
end

/-! ## Connected components, index assignments and the least coefficient. -/

noncomputable section
namespace Sequential
open OMA.S_oeis_a001171 SimpleGraph Finset
open scoped Classical
variable {n m : ℕ}

abbrev Slots (n : ℕ) := Fin (2 * n)
abbrev Matching (n : ℕ) := {M : Equiv.Perm (Slots n) // IsMatching M}

def color (f g : Fin n → Fin m) (t : Slots n) :=
  (f (rowOf n t),g (colOf n t))

abbrev Mono (M : Matching n) (r : Slots n → Fin n) (m : ℕ) :=
  {f : Fin n → Fin m // ∀ t, f (r (M.val t)) = f (r t)}

def monoGraph (M : Matching n) (r : Slots n → Fin n) :=
  SimpleGraph.fromRel (fun u v => ∃ t, r t = u ∧ r (M.val t) = v)

lemma mono_adj (M : Matching n) (r : Slots n → Fin n) (f : Mono M r m)
    {u v : Fin n} (h : (monoGraph M r).Adj u v) : f.val u = f.val v := by
  rcases h.2 with ⟨t,rfl,rfl⟩ | ⟨t,rfl,rfl⟩
  · exact (f.property t).symm
  · exact f.property t

def monoEquiv (M : Matching n) (r : Slots n → Fin n) (m : ℕ) :
    Mono M r m ≃ ((monoGraph M r).ConnectedComponent → Fin m) where
  toFun f := ConnectedComponent.lift f.val (by
    intro u v p ph
    clear ph
    induction p with
    | nil => rfl
    | cons h p ih => exact (mono_adj M r f h).trans ih)
  invFun f := ⟨fun u => f ((monoGraph M r).connectedComponentMk u), by
    intro t
    by_cases h : r (M.val t) = r t
    · rw [h]
    · exact congrArg f (ConnectedComponent.connectedComponentMk_eq_of_adj ⟨h,Or.inr ⟨t,rfl,rfl⟩⟩)⟩
  left_inv _ := rfl
  right_inv f := by
    funext c
    induction c using ConnectedComponent.ind
    rfl

def flipEquiv (m n : ℕ) :
    (Σ g : Fin n → Fin m, Σ f : Fin n → Fin m, Paired (color f g)) ≃
      Σ M : Matching n, Mono M (rowOf n) m × Mono M (colOf n) m where
  toFun := fun ⟨g,f,M⟩ =>
    ⟨⟨⟨M.val,M.val, fun t => (M.property t).1,fun t => (M.property t).1⟩,
        fun t => ⟨(M.property t).1,(M.property t).2.1⟩⟩,
      ⟨f,fun t => congrArg Prod.fst (M.property t).2.2⟩,
      ⟨g,fun t => congrArg Prod.snd (M.property t).2.2⟩⟩
  invFun := fun ⟨M,f,g⟩ =>
    ⟨g.val,f.val,⟨M.val,fun t => ⟨(M.property t).1,(M.property t).2,
        Prod.ext (f.property t) (g.property t)⟩⟩⟩
  left_inv := by rintro ⟨g,f,M⟩; rfl
  right_inv := by
    rintro ⟨M,f,g⟩
    have h : (⟨M.val,M.val,fun t => (M.property t).1,fun t => (M.property t).1⟩ :
        Equiv.Perm (Slots n)) = M.val := Equiv.ext fun _ => rfl
    simp [h]

def edges (M : Matching n) :=
  Nat.card (rowGraph n M.val).ConnectedComponent +
  Nat.card (colGraph n M.val).ConnectedComponent

def pairPoly (n : ℕ) : Polynomial ℚ :=
  ∑ M : Matching n, Polynomial.X ^ edges M

lemma stratified (m n : ℕ) : (pairPoly n).eval (m : ℚ) =
    ∑ g : Fin n → Fin m, ∑ f : Fin n → Fin m, (Nat.card (Paired (color f g)) : ℚ) := by
  have h := Nat.card_congr (flipEquiv m n)
  simp only [Nat.card_sigma, Nat.card_prod] at h
  simp only [pairPoly,Polynomial.eval_finsetSum,Polynomial.eval_pow,Polynomial.eval_X]
  simp_rw [← Nat.cast_sum]
  rw [h,Nat.cast_sum]
  apply sum_congr rfl
  intro M _
  rw [Nat.card_congr (monoEquiv M (rowOf n) m), Nat.card_congr (monoEquiv M (colOf n) m),
    Nat.card_fun, Nat.card_fun, Nat.card_fin]
  unfold edges
  rw [pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  rfl

lemma pairPoly_coeff (hn : 0 < n) : (pairPoly n).coeff 2 = (a n : ℚ) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let p := fun M : Matching n => (rowGraph n M.val).Connected ∧ (colGraph n M.val).Connected
  have h (M : Matching n) : 2 = edges M ↔ p M := by
    unfold p edges
    rw [← A001171Partial.componentCard_eq_one, ← A001171Partial.componentCard_eq_one]
    have hr := Nat.card_pos (α := (rowGraph n M.val).ConnectedComponent)
    have hc := Nat.card_pos (α := (colGraph n M.val).ConnectedComponent)
    omega
  have e : a n = Nat.card {M : Matching n // p M} := by
    apply Nat.card_congr
    exact ⟨fun M => ⟨⟨M.val,M.property.1⟩,M.property.2⟩,
      fun M => ⟨M.val.val,M.val.property,M.property⟩, fun _ => rfl, fun _ => rfl⟩
  unfold pairPoly
  rw [e,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [h]
  rw [← sum_filter];simp

end Sequential
end

/-! ## Cyclic trace words: slot 2i has column i and slot 2i+1 the next column. -/

noncomputable section
namespace Sequential
open OMA.S_oeis_a001171 Matrix Finset
open scoped Classical
variable {m n : ℕ}

abbrev R (m : ℕ) := MvPolynomial (Fin m × Fin m) ℚ
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) (R m)
def Z (m : ℕ) : Mat m := Matrix.of fun i j => MvPolynomial.X (i,j)
def A (m : ℕ) : Mat m := (Z m)ᵀ * Z m
def P (m n : ℕ) : R m := Matrix.trace ((A m)^n)

lemma walk_expansion (B : Mat m) (n : ℕ) (i j : Fin m) :
    (B^(n+1)) i j =
      ∑ f : Fin n → Fin m, ∏ t : Fin (n+1),
        B (Fin.cons (α:=fun _ => Fin m) i f t) (Fin.snoc (α:=fun _ => Fin m) f j t) := by
  induction n generalizing i with
  | zero => simp [Fin.snoc]
  | succ n ih =>
    rw [pow_succ' B (n+1), Matrix.mul_apply,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin m)), Fintype.sum_prod_type]
    apply sum_congr rfl
    intro k _
    rw [ih, Finset.mul_sum]
    apply sum_congr rfl
    intro f _
    change _ = ∏ t : Fin (n+2), B (Fin.cons (α:=fun _ => Fin m) i (Fin.cons (α:=fun _ => Fin m) k f) t)
      (Fin.snoc (α:=fun _ => Fin m) (Fin.cons (α:=fun _ => Fin m) k f) j t)
    rw [← Fin.cons_snoc_eq_snoc_cons]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp

def next (t : Fin n) : Fin n :=
  ⟨(t.val+1)%n,Nat.mod_lt _ (by have := t.isLt;omega)⟩

lemma trace_expansion (B : Mat m) (hn : 0 < n) :
    Matrix.trace (B^n) = ∑ g : Fin n → Fin m, ∏ t : Fin n, B (g t) (g (next t)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Matrix.trace, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin m)),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,walk_expansion]
  apply sum_congr rfl
  intro f _
  apply prod_congr rfl
  intro t _
  change B _ _ = B (Fin.cons (α:=fun _ => Fin m) i f t) (Fin.cons (α:=fun _ => Fin m) i f (next t))
  congr 1
  refine Fin.lastCases ?_ (fun k => ?_) t
  · rw [show next (Fin.last n) = 0 by ext; simp [next]]
    simp
  · have hk : next k.castSucc = k.succ := by
      ext
      exact Nat.mod_eq_of_lt k.succ.isLt
    rw [hk,Fin.cons_succ,Fin.snoc_castSucc]

def slotEquiv (n : ℕ) : Fin n × Fin 2 ≃ Slots n where
  toFun p := ⟨2*p.1.val+p.2.val,by have := p.1.isLt;have := p.2.isLt;omega⟩
  invFun t := (rowOf n t,⟨t.val%2,Nat.mod_lt _ (by decide)⟩)
  left_inv := by intro p; ext <;> simp [rowOf] <;> omega
  right_inv := by intro t; ext; simp [rowOf];omega

lemma trace_wick (m : ℕ) (hn : 0 < n) :
    E (P m n) = (pairPoly n).eval (m : ℚ) := by
  rw [stratified,P,trace_expansion _ hn,map_sum]
  apply sum_congr rfl
  intro g _
  simp only [A,Matrix.mul_apply,Matrix.transpose_apply]
  rw [Fintype.prod_sum,map_sum]
  apply sum_congr rfl
  intro f _
  rw [← wick, ← Equiv.prod_comp (slotEquiv n),Fintype.prod_prod_type]
  congr 1
  apply prod_congr rfl
  intro t _
  have hr0 : rowOf n (slotEquiv n (t,0)) = t := by ext; simp [rowOf,slotEquiv]
  have hr1 : rowOf n (slotEquiv n (t,1)) = t := by ext; simp [rowOf,slotEquiv];omega
  have hc0 : colOf n (slotEquiv n (t,0)) = t := by simp [colOf,slotEquiv]
  have hc1 : colOf n (slotEquiv n (t,1)) = next t := by
    unfold colOf
    rw [if_neg (by simp [slotEquiv])]
    ext
    simp [next,slotEquiv,show (2*t.val+1)/2=t.val by omega]
  rw [Fin.prod_univ_two]
  simp only [color,hr0,hr1,hc0,hc1,Z,Matrix.of_apply]

end Sequential
end

/-! ## Matrix calculus. The direction Y(n) = Z A^n differentiates P(j) into 2j P(n+j). -/

noncomputable section
namespace Sequential
open Finset Matrix MvPolynomial
variable {m n a b : ℕ}

def Y (m a : ℕ) : Mat m := Z m * A m ^ a

lemma zTy (a : ℕ) : (Z m)ᵀ * Y m a = A m ^ (a+1) := by
  rw [Y,← Matrix.mul_assoc, pow_succ']
  rfl

lemma sym_pow (m a : ℕ) : ((A m)^a)ᵀ = (A m)^a := by
  simp [A, Matrix.transpose_pow]

lemma yTz (a : ℕ) : (Y m a)ᵀ * Z m = A m ^ (a+1) := by
  have h := congrArg Matrix.transpose (zTy (m:=m) a)
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose,sym_pow] at h

lemma yy (m a b : ℕ) : (Y m a)ᵀ * Y m b = A m ^ (a+b+1) := by
  rw [show Y m b = Z m * A m^b from rfl,← Matrix.mul_assoc, yTz, ← pow_add]
  congr 1;omega

lemma inner (m a b : ℕ) :
    (∑ i, ∑ j, Y m a i j * Y m b i j) = P m (a+b+1) := by
  rw [sum_comm,P, ← yy]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply]

lemma P_row (m n : ℕ) :
    P m (n+1) = ∑ i, ∑ j, Z m i j * Y m n i j := by
  rw [sum_comm,P, ← zTy]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply]

def flow (n : ℕ) (p : R m) : R m :=
  ∑ i, ∑ j, Y m n i j * pderiv (i,j) p

set_option maxHeartbeats 1800000 in
lemma flow_mul (n : ℕ) (p q : R m) : flow n (p*q) = flow n p * q + p * flow n q := by
  simp only [flow,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

lemma flow_sum {α : Type} (s : Finset α) (p : α → R m) :
    flow n (∑ i ∈ s, p i) = ∑ i ∈ s, flow n (p i) := by
  simp only [flow,map_sum,mul_sum]
  rw [sum_comm (s:=s)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]

lemma flow_Z (i j : Fin m) : flow n (Z m i j) = Y m n i j := by
  simp [flow,Z,pderiv_X,Pi.single_apply,Prod.mk.injEq,ite_and]

lemma flow_A (i j : Fin m) :
    flow n (A m i j) = 2 * (A m ^ (n+1)) i j := by
  change flow n (((Z m)ᵀ * Z m) i j) = _
  rw [Matrix.mul_apply,flow_sum]
  simp only [transpose_apply,flow_mul,flow_Z,sum_add_distrib]
  change ((Y m n)ᵀ * Z m) i j + ((Z m)ᵀ * Y m n) i j = _
  rw [zTy,yTz,two_mul]

lemma flow_pow (k : ℕ) (i j : Fin m) :
    flow n ((A m ^ k) i j) = 2 * (k : R m) * (A m ^ (n+k)) i j := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero,Matrix.one_apply]
    split <;> simp [flow]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, flow_sum]
    simp only [flow_mul,ih,flow_A,sum_add_distrib]
    have h : ∀ (c : R m) (a b : ℕ),
        (∑ x, c * (A m ^ a) i x * (A m ^ b) x j) =
          c * (A m ^ (a+b)) i j := by
      intro c a b
      rw [pow_add, Matrix.mul_apply,mul_sum]
      simp [mul_assoc]
    have h' : (∑ x, (A m ^ k) i x * (2 * (A m ^ (n+1)) x j)) =
        2 * (A m ^ (k+(n+1))) i j := by
      rw [pow_add _ k (n+1), Matrix.mul_apply,mul_sum]
      apply sum_congr rfl; intros; ring
    rw [h',show (∑ x, 2 * (k:R m) * (A m ^ (n+k)) i x * A m x j) =
        2 * (k:R m) * (A m ^ (n+k+1)) i j by simpa only [pow_one] using h (2*k) (n+k) 1,
      show n+k+1=n+k.succ by omega,show k+(n+1)=n+k.succ by omega]
    push_cast;ring

lemma flow_P (k : ℕ) : flow n (P m k) = 2 * (k : R m) * P m (n+k) := by
  simp only [P,Matrix.trace,diag_apply,flow_sum,flow_pow,mul_sum]

lemma pd_Z (i j k l : Fin m) : pderiv (i,j) (Z m k l) =
    if k = i then if l = j then 1 else 0 else 0 := by
  simp [Z,pderiv_X,Pi.single_apply,Prod.mk.injEq,ite_and]

lemma pd_A (i j k l : Fin m) : pderiv (i,j) (A m k l) =
    (if l = j then Z m i k else 0) + (if k = j then Z m i l else 0) := by
  change pderiv (i,j) (((Z m)ᵀ * Z m) k l) = _
  rw [Matrix.mul_apply,map_sum]
  simp only [Derivation.leibniz, transpose_apply,smul_eq_mul,pd_Z]
  rw [sum_eq_single i]
  · simp
  · intro r _ hr; simp [hr]
  · simp

/-- Contract a differentiated open string of a blocks with an ordinary one of b blocks. -/
def div (m a b : ℕ) : R m :=
  ∑ i, ∑ j, ∑ r, pderiv (i,j) (Y m a i r) * (A m ^ b) r j

lemma divZero (m b : ℕ) : div m 0 b = (m:R m) * P m b := by
  simp [div,Y,pd_Z,P,Matrix.trace,nsmul_eq_mul]

lemma pd_Y (a : ℕ) (i j s : Fin m) :
    pderiv (i,j) (Y m (a+1) i s) =
      (∑ r, pderiv (i,j) (Y m a i r) * A m r s) +
      (if s = j then ∑ r, Z m i r * Y m a i r else 0) +
      Y m a i j * Z m i s := by
  have hy : Y m (a+1) = Y m a * A m := by rw [Y,Y,pow_succ,Matrix.mul_assoc]
  rw [hy,Matrix.mul_apply,map_sum]
  simp only [Derivation.leibniz,smul_eq_mul,pd_A,mul_add,mul_ite,mul_zero,sum_add_distrib,
    sum_ite_eq',mem_univ,ite_true]
  by_cases h : s = j <;> simp [h,mul_comm,add_comm,add_assoc]

lemma divStep (m a b : ℕ) :
    div m (a+1) b = div m a (b+1) + P m (a+1) * P m b + P m (a+b+1) := by
  have h (i j : Fin m) :
      (∑ s, pderiv (i,j) (Y m (a+1) i s) * (A m ^ b) s j) =
      (∑ r, pderiv (i,j) (Y m a i r) * (A m ^ (b+1)) r j) +
      (∑ r, Z m i r * Y m a i r) * (A m ^ b) j j + Y m a i j * Y m b i j := by
    have h1 :
        (∑ s, (∑ r, pderiv (i,j) (Y m a i r) * A m r s) * (A m ^ b) s j) =
        (∑ r, pderiv (i,j) (Y m a i r) * (A m ^ (b+1)) r j) := by
      simp only [pow_succ' _ b,Matrix.mul_apply,sum_mul,mul_sum]
      rw [sum_comm]
      simp only [mul_assoc]
    have h2 : (∑ s, Y m a i j * Z m i s * (A m ^ b) s j) = Y m a i j * Y m b i j := by
      simp only [Y,Matrix.mul_apply,mul_sum,mul_assoc]
    simp only [pd_Y,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,h1,h2]
  rw [div]
  simp_rw [h]
  rw [div,← inner, P_row m a]
  simp only [sum_add_distrib, Finset.sum_mul, Finset.mul_sum, Matrix.trace, Matrix.diag_apply,P]
  rw [sum_comm (f:=fun x y => ∑ i, Z m x i * Y m a x i * (A m ^ b) y y)]

lemma div_formula (m a b : ℕ) :
    div m a b = ((m:R m)+a) * P m (a+b) +
      ∑ i ∈ range a, P m (i+1) * P m (a+b-(i+1)) := by
  induction a generalizing b with
  | zero => simp [divZero]
  | succ a ih =>
    rw [divStep,ih,sum_range_succ, show a+1+b=a+b+1 by omega,
      show a+(b+1)=a+b+1 by omega,show a+b+1-(a+1)=b by omega]
    push_cast; ring

lemma rule (m n : ℕ) (p : R m) :
    E (P m (n+1)*p) =
      E ((((m:R m)+(n:R m)) * P m n +
        ∑ i ∈ range n, P m (i+1) * P m (n-(i+1))) * p + flow n p) := by
  have hd : ((m:R m)+(n:R m))*P m n + (∑ i ∈ range n, P m (i+1) * P m (n-(i+1))) =
      ∑ i, ∑ j, pderiv (i,j) (Y m n i j) := by
    have h := div_formula m n 0
    simpa [div,Matrix.one_apply] using h.symm
  rw [P_row,hd]
  simp only [flow, sum_mul, ← Finset.sum_add_distrib]
  simp only [map_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show Z m i j = X (i,j) from rfl,mul_assoc,ibp,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  apply congrArg E
  ring

end Sequential
end

/-! ## Loop equation and polynomiality. W(L) is the moment divided by m². -/

noncomputable section
namespace Sequential
open Finset Polynomial
open scoped Classical
variable {m n : ℕ} {α β : Type} [AddCommMonoid α] [AddCommMonoid β]

/-- Join the distinguished string to a selected string of the rest. -/
def joinM (n : ℕ) (f : List ℕ → α) : List ℕ → α
  | [] => 0
  | k::L => (2*k) • f ((n+k)::L) + joinM n (fun s => f (k::s)) L

lemma map_joinM {F : Type} [FunLike F α β] [AddMonoidHomClass F α β]
    (φ : F) (n : ℕ) (f : List ℕ → α) (L : List ℕ) :
    φ (joinM n f L) = joinM n (fun s => φ (f s)) L := by
  induction L generalizing f with
  | nil => simp [joinM]
  | cons k L ih => rw [joinM,joinM,map_add,map_nsmul,ih]

lemma joinM_congr (n : ℕ) (f g : List ℕ → α) (L : List ℕ)
    (h : ∀ s, s.sum = n+L.sum → f s = g s) :
    joinM n f L = joinM n g L := by
  induction L generalizing f g with
  | nil => rfl
  | cons k L ih =>
    rw [joinM,joinM,h _ (by simp [add_assoc])]
    congr 1
    apply ih
    intro s hs
    apply h; simp [hs];omega

def word (m : ℕ) (L : List ℕ) : R m := (L.map (P m)).prod

lemma word_cons (k : ℕ) (L : List ℕ) : word m (k::L) = P m k * word m L := by simp [word]

lemma flow_word (n : ℕ) (p : R m) (L : List ℕ) :
    p * flow n (word m L) = joinM n (fun s => p * word m s) L := by
  induction L generalizing p with
  | nil => simp [word,flow,joinM]
  | cons k L ih =>
    rw [word_cons, flow_mul, flow_P,joinM,word_cons,mul_add,← mul_assoc p (P m k),ih]
    simp only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,word_cons,mul_assoc]
    ring

def raw (m : ℕ) (L : List ℕ) : ℚ := E (word m L)

def cut (n : ℕ) (f : List ℕ → α) (L : List ℕ) : α :=
  n • f (n::L) + (∑ i ∈ range n, f ((i+1)::(n-(i+1))::L)) + joinM n f L

lemma cut_map {F : Type} [FunLike F α β] [AddMonoidHomClass F α β]
    (φ : F) (n : ℕ) (f : List ℕ → α) (L : List ℕ) :
    φ (cut n f L) = cut n (fun s => φ (f s)) L := by
  simp only [cut,map_add,map_nsmul,map_sum,map_joinM]

lemma cut_congr (n : ℕ) (f g : List ℕ → α) (L : List ℕ)
    (h : ∀ s, s.sum = n+L.sum → f s = g s) :
    cut n f L = cut n g L := by
  rw [cut,cut,h _ (by simp),joinM_congr n f g L h]
  congr 2
  apply sum_congr rfl
  intro i hi
  exact h _ (by simp;have := mem_range.mp hi;omega)

lemma E_nat (r : ℕ) (f : R m) : E ((r:R m) * f) = (r:ℚ) * E f := by
  rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

lemma raw_cut (m n : ℕ) (L : List ℕ) :
    raw m ((n+1)::L) = (m:ℚ) * raw m (n::L) + cut n (raw m) L := by
  have hf : flow n (word m L) = joinM n (word m) L := by
    simpa only [one_mul] using flow_word n 1 (L:=L) (m:=m)
  unfold raw
  rw [word_cons,rule,hf]
  simp only [cut,add_mul,sum_mul,mul_assoc,map_add,map_sum,E_nat,
    map_joinM,word_cons]
  simp only [nsmul_eq_mul]
  ring

lemma raw_zero (m : ℕ) (L : List ℕ) :
    raw m (0::L) = (m:ℚ) * raw m L := by
  have h : P m 0 = (m : R m) := by simp [P]
  rw [raw,word_cons,h,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul];rfl

def Fits (L : List ℕ) (p : Polynomial ℚ) :=
  ∀ m : ℕ, raw m L = (m:ℚ)^2 * p.eval (m : ℚ)

def W (L : List ℕ) : Polynomial ℚ :=
  if h : ∃ p, Fits L p then Classical.choose h else 0

lemma W_spec {L : List ℕ} {p : Polynomial ℚ} (h : Fits L p) : Fits L (W L) := by
  unfold W
  rw [dif_pos (show ∃ q, Fits L q from ⟨p,h⟩)]
  exact Classical.choose_spec _

lemma poly_unique (p q : Polynomial ℚ) (h : ∀ m : ℕ, p.eval (m:ℚ) = q.eval (m:ℚ)) :
    p = q := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℚ))).mono
  rintro _ ⟨m,rfl⟩
  exact h m

lemma W_eq {L : List ℕ} {p : Polynomial ℚ} (h : Fits L p) : W L = p := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R:=ℚ)))
  apply poly_unique
  intro m
  simp only [eval_mul,eval_pow,eval_X,← h m,← W_spec h m]

lemma fits_cut (n : ℕ) (L : List ℕ)
    (ih : ∀ s : List ℕ, s.sum = n+L.sum → Fits s (W s)) :
    Fits ((n+1)::L) (X * W (n::L) + cut n W L) := by
  intro m
  have hc : cut n (raw m) L = (m:ℚ)^2 * (cut n W L).eval (m:ℚ) := by
    change _ = (AddMonoidHom.mulLeft ((m:ℚ)^2)) (evalRingHom (m:ℚ) (cut n W L))
    rw [cut_map,cut_map]
    apply cut_congr
    intro s hs
    exact ih s hs m
  rw [raw_cut,hc,ih _ (by simp) m,eval_add,eval_mul,eval_X]
  ring

lemma fits_zero (L : List ℕ) (h : Fits L (W L)) : Fits (0::L) (X * W L) := by
  intro m
  rw [raw_zero,h m,eval_mul,eval_X];ring

lemma fits_one (L : List ℕ) (h : L.sum = 0) : Fits (1::L) (X^L.length) := by
  intro m
  have hP : P m 0 = (m : R m) := by simp [P]
  have hw : word m L = (m : R m)^L.length := by
    induction L with
    | nil => simp [word]
    | cons k L ih =>
      rw [List.sum_cons] at h
      rw [show k=0 by omega,word_cons,hP,ih (by omega),List.length_cons,pow_succ']
  have he : E (P m 1) = (m : ℚ)^2 := by
    have hh := rule m 0 1
    rw [hP] at hh
    simp only [mul_one,Nat.cast_zero,add_zero,range_zero,sum_empty,show flow 0 (1:R m)=0 by simp [flow]] at hh
    rw [hh,E_nat,← mul_one (m:R m),E_nat,E_one]
    ring
  rw [raw,word_cons,hw,mul_comm,← Nat.cast_pow,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul,he,
    Nat.cast_pow,eval_pow,eval_X,mul_comm]

lemma W_ok (L : List ℕ) (hL : 0 < L.sum) : Fits L (W L) := by
  induction h : L.sum using Nat.strong_induction_on generalizing L with
  | h a ih =>
    induction L with
    | nil => simp at hL
    | cons k L tail =>
      simp only [List.sum_cons] at h hL
      cases k with
      | zero => exact W_spec (fits_zero _ (tail (by omega) (by omega)))
      | succ n =>
        by_cases hn : n+L.sum=0
        · rw [show n=0 by omega]; exact W_spec (fits_one _ (by omega))
        apply W_spec (fits_cut n L ?_)
        intro s hs
        exact ih _ (by omega) _ (by omega) hs

def T (L : List ℕ) : ℚ := (W L).eval 0

lemma T_perm {L L' : List ℕ} (h : L.Perm L') : T L = T L' := by
  have he : Fits L = Fits L' := by
    funext p
    apply propext
    unfold Fits raw word
    apply forall_congr'
    intro m
    rw [(h.map (P m)).prod_eq]
  simp only [T,W,he]

lemma T0 {L : List ℕ} (h : 0 < L.sum) : T (0::L) = 0 := by
  rw [T,W_eq (fits_zero _ (W_ok _ h)),eval_mul,eval_X,zero_mul]

lemma T_cut (n : ℕ) (L : List ℕ) (h : 0 < n+L.sum) :
    T ((n+1)::L) = cut n T L := by
  rw [T,W_eq (fits_cut _ _ (fun s hs => W_ok _ (by omega))),eval_add,eval_mul,eval_X,zero_mul,zero_add]
  exact cut_map (evalRingHom (0:ℚ)) n W L

lemma T_root (n : ℕ) (hn : 0 < n) : T [n] = (OMA.S_oeis_a001171.a n : ℚ) := by
  have h : pairPoly n = X^2 * W [n] := by
    apply poly_unique
    intro m
    rw [eval_mul,eval_pow,eval_X,← W_ok [n] (by simp [hn]) m,← trace_wick m hn]
    simp [raw,word]
  rw [← pairPoly_coeff hn,h]
  unfold T
  rw [← coeff_zero_eq_eval_zero]
  exact (coeff_X_pow_mul (W [n]) 2 0).symm

end Sequential
end

/-! ## Convolutions over positive lengths. Each liftW inserts one weighted part. -/

noncomputable section
namespace Sequential
open Finset
abbrev Weight := ℕ → ℚ
abbrev Seq := ℕ → List ℕ → ℚ
abbrev span (n : ℕ) := Icc 1 n

lemma span_succ (n : ℕ) : span (n+1) = insert (n+1) (span n) := by
  ext x; simp only [span,mem_insert,mem_Icc];omega

lemma sum_span (n : ℕ) (f : ℕ → ℚ) :
    ∑ i ∈ span n, f i = ∑ i ∈ range n, f (i+1) := by
  induction n with
  | zero => simp [span]
  | succ n ih =>
    rw [span_succ,sum_insert (by simp [span]),ih,sum_range_succ,add_comm]

lemma triangle (n : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ i ∈ span n, ∑ j ∈ span (n-i), f i j =
    ∑ j ∈ span n, ∑ i ∈ span (n-j), f i j := by
  have aux (g : ℕ → ℕ → ℚ) :
      ∑ i ∈ span n, ∑ j ∈ span (n-i), g i j =
      ∑ i ∈ span n, ∑ j ∈ span n, if i+j ≤ n then g i j else 0 := by
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_filter]
    have h : (span n).filter (fun j => i+j ≤ n) = span (n-i) := by
      ext j;simp only [mem_filter,span,mem_Icc];omega
    rw [h]
  rw [aux,aux (fun j i => f i j),sum_comm]
  simp only [add_comm]

def liftW (w : Weight) (F : Seq) : Seq := fun n L =>
  ∑ i ∈ span n, w i * F (n-i) (i::L)

def anchor : Seq := fun n L => if n=0 then T L else 0
def step : Seq → Seq := fun F n L => F (n+1) L
def index : Seq → Seq := fun F n L => n * F n L

lemma lift_zero (w : Weight) (F : Seq) (L : List ℕ) :
    liftW w F 0 L = 0 := by simp [liftW,span]

lemma lift_anchor (w : Weight) (n : ℕ) (L : List ℕ) :
    liftW w anchor n L = if n=0 then 0 else w n * T (n::L) := by
  by_cases h : n=0
  · subst n; simp [lift_zero]
  rw [if_neg h, liftW,sum_eq_single n]
  · simp [anchor]
  · intro i hi hne
    simp only [span,mem_Icc] at hi
    simp [anchor,show n-i ≠ 0 by omega]
  · simp [span,show 1≤n by omega]

lemma lift_step (w : Weight) (F : Seq) (h : ∀ L, F 0 L = 0) :
    step (liftW w F) = liftW w (step F) := by
  funext n L
  simp only [step,liftW,span_succ,sum_insert (show n+1 ∉ span n by simp [span]),
    Nat.sub_self,h,mul_zero,zero_add]
  apply sum_congr rfl
  intro i hi
  have he : n+1-i=n-i+1 := by simp only [span,mem_Icc] at hi;omega
  rw [he]

def Sym (F : Seq) := ∀ n L L', List.Perm L L' → F n L = F n L'

lemma anchor_sym : Sym anchor := by
  intro n L L' h
  simp only [anchor,T_perm h]

lemma lift_sym (w : Weight) {F : Seq} (h : Sym F) : Sym (liftW w F) := by
  intro n L L' hL
  exact sum_congr rfl fun i _ => congrArg (w i * ·) (h _ _ _ (hL.cons i))

lemma lift_comm (w v : Weight) {F : Seq} (h : Sym F) :
    liftW w (liftW v F) = liftW v (liftW w F) := by
  funext n L
  simp only [liftW,mul_sum]
  rw [triangle]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro i hi
  rw [show n-i-j=n-j-i by omega,h _ _ _ (List.Perm.swap i j L)]
  ring

lemma lift_add (v : Weight) (F G : Seq) :
    liftW v (F+G) = liftW v F + liftW v G := by
  funext n L; simp [liftW,mul_add,sum_add_distrib]

lemma lift_smul (v : Weight) (c : ℚ) (F : Seq) :
    liftW v (c • F) = c • liftW v F := by
  funext n L
  simp only [liftW,Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl; intros;ring

lemma liftW_add (v w : Weight) (F : Seq) :
    liftW (v+w) F = liftW v F + liftW w F := by
  funext n L; simp [liftW,add_mul,sum_add_distrib]

lemma liftW_smul (c : ℚ) (v : Weight) (F : Seq) :
    liftW (c • v) F = c • liftW v F := by
  funext n L; simp [liftW,mul_sum,mul_assoc]

def nest : List Weight → Seq → Seq
  | [],F => F
  | v::ws,F => liftW v (nest ws F)

lemma nest_sym (ws : List Weight) {F : Seq} (h : Sym F) : Sym (nest ws F) := by
  induction ws with
  | nil => exact h
  | cons w ws ih => exact lift_sym _ ih

lemma nest_comm (ws : List Weight) (w : Weight) {F : Seq} (h : Sym F) :
    nest ws (liftW w F) = liftW w (nest ws F) := by
  induction ws with
  | nil => rfl
  | cons v vs ih => rw [nest,nest,ih,lift_comm v w (nest_sym vs h)]

lemma nest_step (ws : List Weight) (F : Seq) (h : ∀ L, F 0 L = 0) :
    step (nest ws F) = nest ws (step F) := by
  induction ws with
  | nil => rfl
  | cons v vs ih =>
    have hv : ∀ L, nest vs F 0 L = 0 := by
      cases vs with
      | nil => exact h
      | cons _ _ => exact lift_zero _ _
    rw [nest,nest,lift_step _ _ hv,ih]

lemma nest_add (ws : List Weight) (F G : Seq) :
    nest ws (F+G) = nest ws F + nest ws G := by
  induction ws with
  | nil => rfl
  | cons v vs ih => rw [nest,nest,nest,ih,lift_add]

lemma nest_smul (ws : List Weight) (c : ℚ) (F : Seq) :
    nest ws (c • F) = c • nest ws F := by
  induction ws with
  | nil => rfl
  | cons v vs ih => rw [nest,nest,ih,lift_smul]

lemma nest_eq (ws : List Weight) {F G : Seq}
    (h : ∀ n L, 0 < n+L.sum → F n L = G n L) :
    ∀ n L, 0 < n+L.sum → nest ws F n L = nest ws G n L := by
  induction ws with
  | nil => exact h
  | cons v vs ih =>
    intro n L hn
    rw [nest,nest,liftW,liftW]
    apply sum_congr rfl
    intro i hi
    have he := (mem_Icc.mp hi).1
    rw [ih _ _ (by simp;omega)]

end Sequential
end

/-! ## From the loop equation to weighted moments. Outside terms record parts still to be joined. -/

noncomputable section
namespace Sequential
open Finset

def outside (U : ℕ → Seq) : Seq := fun n L =>
  ∑ i : Fin L.length, 2 * (L[i] : ℚ) * U L[i] n (L.eraseIdx i.val)

lemma outside_cons (U : ℕ → Seq) (n k : ℕ) (L : List ℕ) :
    outside U n (k::L) = 2 * (k:ℚ) * U k n L +
      ∑ i : Fin L.length, 2 * (L[i]:ℚ) * U L[i] n (k::L.eraseIdx i.val) := by
  have hs (f : Fin (k::L).length → ℚ) :
      (∑ i, f i) = f 0 + ∑ i : Fin L.length, f i.succ := Fin.sum_univ_succ (n:=L.length) f
  rw [outside,hs]
  simp

lemma outside_join (n : ℕ) (f : List ℕ → ℚ) (L : List ℕ)
    (hf : ∀ L L', List.Perm L L' → f L = f L') :
    joinM n f L = outside (fun j n s => f ((n+j)::s)) n L := by
  induction L generalizing f with
  | nil => simp [joinM,outside]
  | cons k L ih =>
    rw [joinM,outside_cons,ih _ (fun s t h => hf _ _ (h.cons k)),outside]
    simp only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [hf _ _ (List.Perm.swap (n+L[i]) k (L.eraseIdx i.val))]

def convolution (v : Weight) (U : ℕ → Seq) : Seq := fun n L =>
  ∑ i ∈ span n, (2 * i * v i) * U i (n-i) L

lemma outside_lift (v : Weight) (U : ℕ → Seq) :
    liftW v (outside U) = convolution v U + outside (fun j => liftW v (U j)) := by
  funext n L
  change (∑ i ∈ span n, v i * outside U (n-i) (i::L)) = _
  simp only [outside_cons,mul_add,sum_add_distrib]
  simp only [Pi.add_apply,convolution,outside,liftW,mul_sum]
  rw [sum_comm (s := span n) (t := univ)]
  congr 1
  · apply sum_congr rfl;intros;ring
  · apply sum_congr rfl;intros;apply sum_congr rfl;intros;ring

lemma conv_lift (v w : Weight) (U : ℕ → Seq) :
    convolution v (fun j => liftW w (U j)) = liftW w (convolution v U) := by
  funext n L
  simp only [convolution,liftW,mul_sum]
  rw [triangle]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro i hi
  rw [show n-i-j=n-j-i by omega]
  ring

lemma conv_nest (v : Weight) (ws : List Weight) (U : ℕ → Seq) :
    convolution v (fun j => nest ws (U j)) = nest ws (convolution v U) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [nest]
    rw [conv_lift v w (fun j => nest ws (U j)),ih]

def extra (w : Weight) (j : ℕ) : Seq := fun n L => w (n+1) * T ((n+j)::L)
def fuse (v w : Weight) : Weight := fun n => ∑ i ∈ span n, 2 * i * v i * w (n-i+1)

lemma conv_extra (v w : Weight) :
    convolution v (extra w) = liftW (fuse v w) anchor := by
  funext n L
  by_cases hn : n=0
  · subst n; simp [lift_zero,convolution,span]
  rw [lift_anchor,if_neg hn,convolution,fuse,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [extra, Nat.sub_add_cancel (mem_Icc.mp hi).2];ring

lemma extra_join (w : Weight) (n : ℕ) (L : List ℕ) :
    outside (extra w) n L = w (n+1) * joinM n T L := by
  rw [outside_join n T L (fun _ _ h => T_perm h),outside,outside,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [extra];ring

def residual (U : ℕ → Seq) : List Weight → Seq
  | [] => 0
  | v::vs => nest vs (convolution v U) + liftW v (residual U vs)

lemma nest_outside (ws : List Weight) (U : ℕ → Seq) :
    nest ws (outside U) = residual U ws + outside (fun j => nest ws (U j)) := by
  induction ws with
  | nil => simp [nest,residual]
  | cons v vs ih =>
    rw [nest,ih,lift_add,outside_lift,conv_nest,residual]
    simp only [nest]
    abel

lemma outside_nil (U : ℕ → Seq) (n : ℕ) : outside U n [] = 0 := by simp [outside]

def singleCut (w : Weight) : Weight := fun n => (n : ℚ) * w (n+1)
def splitCut (w : Weight) : Seq := fun n L =>
  ∑ i ∈ span n, if n-i=0 then 0 else w (n+1) * T ((n-i)::i::L)

lemma split_eq (w : Weight) (n : ℕ) (L : List ℕ) :
    splitCut w n L = w (n+1) * ∑ i ∈ range n, T ((i+1)::(n-(i+1))::L) := by
  rw [splitCut,sum_span,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [T_perm (List.Perm.swap (n-(i+1)) (i+1) L)]
  split
  · next h => rw [h,T0 (by simp),mul_zero]
  · rfl

lemma loop_step (w : Weight) (n : ℕ) (L : List ℕ) (h : 0 < n+L.sum) :
    step (liftW w anchor) n L =
      (liftW (singleCut w) anchor + splitCut w + outside (extra w)) n L := by
  simp only [step,lift_anchor,Nat.succ_ne_zero,if_false,T_cut _ _ h,cut,Pi.add_apply,
    split_eq,extra_join,singleCut,nsmul_eq_mul]
  split
  · subst n; push_cast;ring
  · ring

lemma cut_master (w : Weight) (ws : List Weight) (n : ℕ) (hn : 0 < n) :
    liftW w (nest ws anchor) (n+1) [] =
      nest ws (liftW (singleCut w) anchor) n [] + nest ws (splitCut w) n [] +
      residual (extra w) ws n [] := by
  rw [← nest_comm ws w anchor_sym]
  change step (nest ws (liftW w anchor)) n [] = _
  rw [nest_step ws _ (lift_zero w anchor),nest_eq ws (loop_step w) n [] (by simpa),
    nest_add,nest_add,nest_outside ws]
  simp only [Pi.add_apply,outside_nil,add_zero]

lemma index_lift (v : Weight) (F : Seq) :
    index (liftW v F) = liftW (fun i => (i:ℚ)*v i) F + liftW v (index F) := by
  funext n L
  simp only [index,liftW,Pi.add_apply,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_sub (mem_Icc.mp hi).2]
  ring

lemma index_anchor : index anchor = 0 := by
  funext n L
  by_cases h : n=0 <;> simp [index,anchor,h]

end Sequential
end

/-! ## Monomial weights. The fuse identities are finite power sums, checked by induction. -/

noncomputable section
namespace Sequential
open Finset

def mon (k : ℕ) : Weight := fun i => (i:ℚ)^k

lemma lift_nil (w : Weight) : liftW w 0 = 0 := by
  funext n L; simp [liftW]

lemma index_mon (i : ℕ) (F : Seq) :
    index (liftW (mon i) F) = liftW (mon (i+1)) F + liftW (mon i) (index F) := by
  rw [index_lift, show (fun j : ℕ => (j:ℚ)*mon i j) = mon (i+1) by
    funext j; simp [mon,pow_succ']]

lemma pair_lift (v w : Weight) (n : ℕ) (L : List ℕ) :
    liftW v (liftW w anchor) n L =
      ∑ i ∈ span n, v i * (if n-i=0 then 0 else w (n-i) * T ((n-i)::i::L)) := by
  unfold liftW at *
  apply sum_congr rfl
  intro i _
  exact congrArg (v i * ·) (lift_anchor w _ _)

lemma single_0 : singleCut (mon 0) = (mon 1) := by
  funext n; simp [singleCut,mon]

lemma split_0 : splitCut (mon 0) = (liftW (mon 0) (liftW (mon 0) anchor)) := by
  funext n L
  simp only [splitCut,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pair_lift,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have h := (mem_Icc.mp hj).2
  simp only [mon,Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
  split <;> ring

lemma single_1 : singleCut (mon 1) = (mon 1) + (mon 2) := by
  funext n; simp [singleCut,mon]
  ring

lemma split_1 : splitCut (mon 1) = (liftW (mon 0) (liftW (mon 0) anchor)) + (liftW (mon 0) (liftW (mon 1) anchor)) + (liftW (mon 1) (liftW (mon 0) anchor)) := by
  funext n L
  simp only [splitCut,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pair_lift,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have h := (mem_Icc.mp hj).2
  simp only [mon,Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
  split <;> ring

lemma single_2 : singleCut (mon 2) = (mon 1) + (2 : ℚ) • (mon 2) + (mon 3) := by
  funext n; simp [singleCut,mon]
  ring

lemma split_2 : splitCut (mon 2) = (liftW (mon 0) (liftW (mon 0) anchor)) + (2 : ℚ) • (liftW (mon 0) (liftW (mon 1) anchor)) + (liftW (mon 0) (liftW (mon 2) anchor)) + (2 : ℚ) • (liftW (mon 1) (liftW (mon 0) anchor)) + (2 : ℚ) • (liftW (mon 1) (liftW (mon 1) anchor)) + (liftW (mon 2) (liftW (mon 0) anchor)) := by
  funext n L
  simp only [splitCut,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pair_lift,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have h := (mem_Icc.mp hj).2
  simp only [mon,Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
  split <;> ring

lemma single_3 : singleCut (mon 3) = (mon 1) + (3 : ℚ) • (mon 2) + (3 : ℚ) • (mon 3) + (mon 4) := by
  funext n; simp [singleCut,mon]
  ring

lemma split_3 : splitCut (mon 3) = (liftW (mon 0) (liftW (mon 0) anchor)) + (3 : ℚ) • (liftW (mon 0) (liftW (mon 1) anchor)) + (3 : ℚ) • (liftW (mon 0) (liftW (mon 2) anchor)) + (liftW (mon 0) (liftW (mon 3) anchor)) + (3 : ℚ) • (liftW (mon 1) (liftW (mon 0) anchor)) + (6 : ℚ) • (liftW (mon 1) (liftW (mon 1) anchor)) + (3 : ℚ) • (liftW (mon 1) (liftW (mon 2) anchor)) + (3 : ℚ) • (liftW (mon 2) (liftW (mon 0) anchor)) + (3 : ℚ) • (liftW (mon 2) (liftW (mon 1) anchor)) + (liftW (mon 3) (liftW (mon 0) anchor)) := by
  funext n L
  simp only [splitCut,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pair_lift,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have h := (mem_Icc.mp hj).2
  simp only [mon,Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
  split <;> ring

lemma fuse_00 : fuse (mon 0) (mon 0) = (mon 1) + (mon 2) := by
  funext n
  induction n with
  | zero => simp [mon,fuse,span]
  | succ n ih =>
    have h : fuse (mon 0) (mon 0) (n+1) = 2 * (n+1:ℚ)^( 1 ) +
        (fuse (mon 0) (mon 0) n) := by
      unfold fuse
      rw [span_succ,sum_insert (by simp [span])]
      congr 1
      · simp only [Nat.sub_self,mon,Nat.cast_zero,Nat.cast_add,Nat.cast_one]; ring
    rw [h,ih]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mon,Nat.cast_add,Nat.cast_one]
    ring

lemma fuse_01 : fuse (mon 0) (mon 1) = (2/3 : ℚ) • (mon 1) + (mon 2) + (1/3 : ℚ) • (mon 3) := by
  funext n
  induction n with
  | zero => simp [mon,fuse,span]
  | succ n ih =>
    have h : fuse (mon 0) (mon 1) (n+1) = 2 * (n+1:ℚ)^( 1 ) +
        (fuse (mon 0) (mon 0) n + fuse (mon 0) (mon 1) n) := by
      unfold fuse
      rw [span_succ,sum_insert (by simp [span])]
      congr 1
      · simp only [Nat.sub_self,mon,Nat.cast_zero,Nat.cast_add,Nat.cast_one]; ring
      · simp only [← sum_add_distrib]
        apply sum_congr rfl
        intro k hk
        have hkn := (mem_Icc.mp hk).2
        simp only [mon,Nat.cast_add,Nat.cast_one,Nat.cast_sub hkn,
          Nat.cast_sub (show k ≤ n+1 by omega)]
        ring
    rw [h,ih,fuse_00]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mon,Nat.cast_add,Nat.cast_one]
    ring

lemma fuse_02 : fuse (mon 0) (mon 2) = (1/3 : ℚ) • (mon 1) + (5/6 : ℚ) • (mon 2) + (2/3 : ℚ) • (mon 3) + (1/6 : ℚ) • (mon 4) := by
  funext n
  induction n with
  | zero => simp [mon,fuse,span]
  | succ n ih =>
    have h : fuse (mon 0) (mon 2) (n+1) = 2 * (n+1:ℚ)^( 1 ) +
        (fuse (mon 0) (mon 0) n + 2 * fuse (mon 0) (mon 1) n + fuse (mon 0) (mon 2) n) := by
      unfold fuse
      rw [span_succ,sum_insert (by simp [span])]
      congr 1
      · simp only [Nat.sub_self,mon,Nat.cast_zero,Nat.cast_add,Nat.cast_one]; ring
      · simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro k hk
        have hkn := (mem_Icc.mp hk).2
        simp only [mon,Nat.cast_add,Nat.cast_one,Nat.cast_sub hkn,
          Nat.cast_sub (show k ≤ n+1 by omega)]
        ring
    rw [h,ih,fuse_00,fuse_01]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mon,Nat.cast_add,Nat.cast_one]
    ring

lemma fuse_03 : fuse (mon 0) (mon 3) = (1/15 : ℚ) • (mon 1) + (1/2 : ℚ) • (mon 2) + (5/6 : ℚ) • (mon 3) + (1/2 : ℚ) • (mon 4) + (1/10 : ℚ) • (mon 5) := by
  funext n
  induction n with
  | zero => simp [mon,fuse,span]
  | succ n ih =>
    have h : fuse (mon 0) (mon 3) (n+1) = 2 * (n+1:ℚ)^( 1 ) +
        (fuse (mon 0) (mon 0) n + 3 * fuse (mon 0) (mon 1) n + 3 * fuse (mon 0) (mon 2) n + fuse (mon 0) (mon 3) n) := by
      unfold fuse
      rw [span_succ,sum_insert (by simp [span])]
      congr 1
      · simp only [Nat.sub_self,mon,Nat.cast_zero,Nat.cast_add,Nat.cast_one]; ring
      · simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro k hk
        have hkn := (mem_Icc.mp hk).2
        simp only [mon,Nat.cast_add,Nat.cast_one,Nat.cast_sub hkn,
          Nat.cast_sub (show k ≤ n+1 by omega)]
        ring
    rw [h,ih,fuse_00,fuse_01,fuse_02]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mon,Nat.cast_add,Nat.cast_one]
    ring

lemma fuse_10 : fuse (mon 1) (mon 0) = (1/3 : ℚ) • (mon 1) + (mon 2) + (2/3 : ℚ) • (mon 3) := by
  funext n
  induction n with
  | zero => simp [mon,fuse,span]
  | succ n ih =>
    have h : fuse (mon 1) (mon 0) (n+1) = 2 * (n+1:ℚ)^( 2 ) +
        (fuse (mon 1) (mon 0) n) := by
      unfold fuse
      rw [span_succ,sum_insert (by simp [span])]
      congr 1
      · simp only [Nat.sub_self,mon,Nat.cast_zero,Nat.cast_add,Nat.cast_one]; ring
    rw [h,ih]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mon,Nat.cast_add,Nat.cast_one]
    ring

lemma fuse_11 : fuse (mon 1) (mon 1) = (1/3 : ℚ) • (mon 1) + (5/6 : ℚ) • (mon 2) + (2/3 : ℚ) • (mon 3) + (1/6 : ℚ) • (mon 4) := by
  funext n
  induction n with
  | zero => simp [mon,fuse,span]
  | succ n ih =>
    have h : fuse (mon 1) (mon 1) (n+1) = 2 * (n+1:ℚ)^( 2 ) +
        (fuse (mon 1) (mon 0) n + fuse (mon 1) (mon 1) n) := by
      unfold fuse
      rw [span_succ,sum_insert (by simp [span])]
      congr 1
      · simp only [Nat.sub_self,mon,Nat.cast_zero,Nat.cast_add,Nat.cast_one]; ring
      · simp only [← sum_add_distrib]
        apply sum_congr rfl
        intro k hk
        have hkn := (mem_Icc.mp hk).2
        simp only [mon,Nat.cast_add,Nat.cast_one,Nat.cast_sub hkn,
          Nat.cast_sub (show k ≤ n+1 by omega)]
        ring
    rw [h,ih,fuse_10]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mon,Nat.cast_add,Nat.cast_one]
    ring

lemma fuse_12 : fuse (mon 1) (mon 2) = (4/15 : ℚ) • (mon 1) + (2/3 : ℚ) • (mon 2) + (2/3 : ℚ) • (mon 3) + (1/3 : ℚ) • (mon 4) + (1/15 : ℚ) • (mon 5) := by
  funext n
  induction n with
  | zero => simp [mon,fuse,span]
  | succ n ih =>
    have h : fuse (mon 1) (mon 2) (n+1) = 2 * (n+1:ℚ)^( 2 ) +
        (fuse (mon 1) (mon 0) n + 2 * fuse (mon 1) (mon 1) n + fuse (mon 1) (mon 2) n) := by
      unfold fuse
      rw [span_succ,sum_insert (by simp [span])]
      congr 1
      · simp only [Nat.sub_self,mon,Nat.cast_zero,Nat.cast_add,Nat.cast_one]; ring
      · simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro k hk
        have hkn := (mem_Icc.mp hk).2
        simp only [mon,Nat.cast_add,Nat.cast_one,Nat.cast_sub hkn,
          Nat.cast_sub (show k ≤ n+1 by omega)]
        ring
    rw [h,ih,fuse_10,fuse_11]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mon,Nat.cast_add,Nat.cast_one]
    ring

lemma fuse_20 : fuse (mon 2) (mon 0) = (1/2 : ℚ) • (mon 2) + (mon 3) + (1/2 : ℚ) • (mon 4) := by
  funext n
  induction n with
  | zero => simp [mon,fuse,span]
  | succ n ih =>
    have h : fuse (mon 2) (mon 0) (n+1) = 2 * (n+1:ℚ)^( 3 ) +
        (fuse (mon 2) (mon 0) n) := by
      unfold fuse
      rw [span_succ,sum_insert (by simp [span])]
      congr 1
      · simp only [Nat.sub_self,mon,Nat.cast_zero,Nat.cast_add,Nat.cast_one]; ring
    rw [h,ih]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mon,Nat.cast_add,Nat.cast_one]
    ring

lemma fuse_21 : fuse (mon 2) (mon 1) = (1/15 : ℚ) • (mon 1) + (1/2 : ℚ) • (mon 2) + (5/6 : ℚ) • (mon 3) + (1/2 : ℚ) • (mon 4) + (1/10 : ℚ) • (mon 5) := by
  funext n
  induction n with
  | zero => simp [mon,fuse,span]
  | succ n ih =>
    have h : fuse (mon 2) (mon 1) (n+1) = 2 * (n+1:ℚ)^( 3 ) +
        (fuse (mon 2) (mon 0) n + fuse (mon 2) (mon 1) n) := by
      unfold fuse
      rw [span_succ,sum_insert (by simp [span])]
      congr 1
      · simp only [Nat.sub_self,mon,Nat.cast_zero,Nat.cast_add,Nat.cast_one]; ring
      · simp only [← sum_add_distrib]
        apply sum_congr rfl
        intro k hk
        have hkn := (mem_Icc.mp hk).2
        simp only [mon,Nat.cast_add,Nat.cast_one,Nat.cast_sub hkn,
          Nat.cast_sub (show k ≤ n+1 by omega)]
        ring
    rw [h,ih,fuse_20]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mon,Nat.cast_add,Nat.cast_one]
    ring

lemma fuse_30 : fuse (mon 3) (mon 0) = (-1/15 : ℚ) • (mon 1) + (2/3 : ℚ) • (mon 3) + (mon 4) + (2/5 : ℚ) • (mon 5) := by
  funext n
  induction n with
  | zero => simp [mon,fuse,span]
  | succ n ih =>
    have h : fuse (mon 3) (mon 0) (n+1) = 2 * (n+1:ℚ)^( 4 ) +
        (fuse (mon 3) (mon 0) n) := by
      unfold fuse
      rw [span_succ,sum_insert (by simp [span])]
      congr 1
      · simp only [Nat.sub_self,mon,Nat.cast_zero,Nat.cast_add,Nat.cast_one]; ring
    rw [h,ih]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mon,Nat.cast_add,Nat.cast_one]
    ring

end Sequential
end

/-! ## The finite system. Q subscripts list exponents, in nondecreasing order. -/

noncomputable section
namespace Sequential
open Finset

def Q0 (n : ℕ) := (liftW (mon 0) anchor) n []
def Q00 (n : ℕ) := (liftW (mon 0) (liftW (mon 0) anchor)) n []
def Q000 (n : ℕ) := (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) anchor))) n []
def Q0000 (n : ℕ) := (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) anchor)))) n []
def Q00000 (n : ℕ) := (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) anchor))))) n []
def Q000000 (n : ℕ) := (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) anchor)))))) n []
def Q00001 (n : ℕ) := (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) (liftW (mon 1) anchor))))) n []
def Q0001 (n : ℕ) := (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) (liftW (mon 1) anchor)))) n []
def Q0002 (n : ℕ) := (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) (liftW (mon 2) anchor)))) n []
def Q001 (n : ℕ) := (liftW (mon 0) (liftW (mon 0) (liftW (mon 1) anchor))) n []
def Q0011 (n : ℕ) := (liftW (mon 0) (liftW (mon 0) (liftW (mon 1) (liftW (mon 1) anchor)))) n []
def Q002 (n : ℕ) := (liftW (mon 0) (liftW (mon 0) (liftW (mon 2) anchor))) n []
def Q003 (n : ℕ) := (liftW (mon 0) (liftW (mon 0) (liftW (mon 3) anchor))) n []
def Q01 (n : ℕ) := (liftW (mon 0) (liftW (mon 1) anchor)) n []
def Q011 (n : ℕ) := (liftW (mon 0) (liftW (mon 1) (liftW (mon 1) anchor))) n []
def Q012 (n : ℕ) := (liftW (mon 0) (liftW (mon 1) (liftW (mon 2) anchor))) n []
def Q02 (n : ℕ) := (liftW (mon 0) (liftW (mon 2) anchor)) n []
def Q03 (n : ℕ) := (liftW (mon 0) (liftW (mon 3) anchor)) n []
def Q04 (n : ℕ) := (liftW (mon 0) (liftW (mon 4) anchor)) n []
def Q1 (n : ℕ) := (liftW (mon 1) anchor) n []
def Q11 (n : ℕ) := (liftW (mon 1) (liftW (mon 1) anchor)) n []
def Q111 (n : ℕ) := (liftW (mon 1) (liftW (mon 1) (liftW (mon 1) anchor))) n []
def Q12 (n : ℕ) := (liftW (mon 1) (liftW (mon 2) anchor)) n []
def Q13 (n : ℕ) := (liftW (mon 1) (liftW (mon 3) anchor)) n []
def Q2 (n : ℕ) := (liftW (mon 2) anchor) n []
def Q22 (n : ℕ) := (liftW (mon 2) (liftW (mon 2) anchor)) n []
def Q3 (n : ℕ) := (liftW (mon 3) anchor) n []
def Q4 (n : ℕ) := (liftW (mon 4) anchor) n []
def Q5 (n : ℕ) := (liftW (mon 5) anchor) n []

lemma sw10 : (liftW (mon 1) (liftW (mon 0) anchor)) = (liftW (mon 0) (liftW (mon 1) anchor)) := by
  exact lift_comm _ _ anchor_sym
lemma sw100 : (liftW (mon 1) (liftW (mon 0) (liftW (mon 0) anchor))) = (liftW (mon 0) (liftW (mon 1) (liftW (mon 0) anchor))) := by
  exact lift_comm _ _ (lift_sym _ anchor_sym)
lemma sw1000 : (liftW (mon 1) (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) anchor)))) = (liftW (mon 0) (liftW (mon 1) (liftW (mon 0) (liftW (mon 0) anchor)))) := by
  exact lift_comm _ _ (lift_sym _ (lift_sym _ anchor_sym))
lemma sw10000 : (liftW (mon 1) (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) anchor))))) = (liftW (mon 0) (liftW (mon 1) (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) anchor))))) := by
  exact lift_comm _ _ (lift_sym _ (lift_sym _ (lift_sym _ anchor_sym)))
lemma sw1001 : (liftW (mon 1) (liftW (mon 0) (liftW (mon 0) (liftW (mon 1) anchor)))) = (liftW (mon 0) (liftW (mon 1) (liftW (mon 0) (liftW (mon 1) anchor)))) := by
  exact lift_comm _ _ (lift_sym _ (lift_sym _ anchor_sym))
lemma sw101 : (liftW (mon 1) (liftW (mon 0) (liftW (mon 1) anchor))) = (liftW (mon 0) (liftW (mon 1) (liftW (mon 1) anchor))) := by
  exact lift_comm _ _ (lift_sym _ anchor_sym)
lemma sw1010 : (liftW (mon 1) (liftW (mon 0) (liftW (mon 1) (liftW (mon 0) anchor)))) = (liftW (mon 0) (liftW (mon 1) (liftW (mon 1) (liftW (mon 0) anchor)))) := by
  exact lift_comm _ _ (lift_sym _ (lift_sym _ anchor_sym))
lemma sw102 : (liftW (mon 1) (liftW (mon 0) (liftW (mon 2) anchor))) = (liftW (mon 0) (liftW (mon 1) (liftW (mon 2) anchor))) := by
  exact lift_comm _ _ (lift_sym _ anchor_sym)
lemma sw20 : (liftW (mon 2) (liftW (mon 0) anchor)) = (liftW (mon 0) (liftW (mon 2) anchor)) := by
  exact lift_comm _ _ anchor_sym
lemma sw200 : (liftW (mon 2) (liftW (mon 0) (liftW (mon 0) anchor))) = (liftW (mon 0) (liftW (mon 2) (liftW (mon 0) anchor))) := by
  exact lift_comm _ _ (lift_sym _ anchor_sym)
lemma sw2000 : (liftW (mon 2) (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) anchor)))) = (liftW (mon 0) (liftW (mon 2) (liftW (mon 0) (liftW (mon 0) anchor)))) := by
  exact lift_comm _ _ (lift_sym _ (lift_sym _ anchor_sym))
lemma sw201 : (liftW (mon 2) (liftW (mon 0) (liftW (mon 1) anchor))) = (liftW (mon 0) (liftW (mon 2) (liftW (mon 1) anchor))) := by
  exact lift_comm _ _ (lift_sym _ anchor_sym)
lemma sw21 : (liftW (mon 2) (liftW (mon 1) anchor)) = (liftW (mon 1) (liftW (mon 2) anchor)) := by
  exact lift_comm _ _ anchor_sym
lemma sw210 : (liftW (mon 2) (liftW (mon 1) (liftW (mon 0) anchor))) = (liftW (mon 1) (liftW (mon 2) (liftW (mon 0) anchor))) := by
  exact lift_comm _ _ (lift_sym _ anchor_sym)
lemma sw30 : (liftW (mon 3) (liftW (mon 0) anchor)) = (liftW (mon 0) (liftW (mon 3) anchor)) := by
  exact lift_comm _ _ anchor_sym
lemma sw300 : (liftW (mon 3) (liftW (mon 0) (liftW (mon 0) anchor))) = (liftW (mon 0) (liftW (mon 3) (liftW (mon 0) anchor))) := by
  exact lift_comm _ _ (lift_sym _ anchor_sym)
lemma sw31 : (liftW (mon 3) (liftW (mon 1) anchor)) = (liftW (mon 1) (liftW (mon 3) anchor)) := by
  exact lift_comm _ _ anchor_sym
lemma sw40 : (liftW (mon 4) (liftW (mon 0) anchor)) = (liftW (mon 0) (liftW (mon 4) anchor)) := by
  exact lift_comm _ _ anchor_sym

set_option maxHeartbeats 1600000 in
lemma C0 (n : ℕ) (hn : 0 < n) :
    (-Q00 n) +
      (-Q1 n) +
      Q0 (n+1) = 0 := by
  have h := cut_master (mon 0) [] n hn
  simp only [nest, residual, single_0, split_0, Pi.zero_apply] at h
  unfold Q0 Q00 Q1
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C00 (n : ℕ) (hn : 0 < n) :
    (-Q000 n) +
      (-Q01 n) +
      (-Q1 n) +
      (-Q2 n) +
      Q00 (n+1) = 0 := by
  have h := cut_master (mon 0) [mon 0] n hn
  simp only [nest, residual, conv_extra, single_0, split_0, fuse_00, lift_nil, liftW_add,
      Pi.add_apply, Pi.zero_apply] at h
  unfold Q00 Q000 Q01 Q1 Q2
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C000 (n : ℕ) (hn : 0 < n) :
    (-Q0000 n) +
      (-Q001 n) +
      (-2) * Q01 n +
      (-2) * Q02 n +
      Q000 (n+1) = 0 := by
  have h := cut_master (mon 0) [mon 0, mon 0] n hn
  simp only [nest, residual, conv_extra, single_0, split_0, fuse_00, lift_nil, liftW_add, lift_add,
      Pi.add_apply, Pi.zero_apply] at h
  unfold Q000 Q0000 Q001 Q01 Q02
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C0000 (n : ℕ) (hn : 0 < n) :
    (-Q00000 n) +
      (-Q0001 n) +
      (-3) * Q001 n +
      (-3) * Q002 n +
      Q0000 (n+1) = 0 := by
  have h := cut_master (mon 0) [mon 0, mon 0, mon 0] n hn
  simp only [nest, residual, conv_extra, single_0, split_0, fuse_00, lift_nil, liftW_add, lift_add,
      Pi.add_apply, Pi.zero_apply] at h
  unfold Q0000 Q00000 Q0001 Q001 Q002
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C0001 (n : ℕ) (hn : 0 < n) :
    (-Q00001 n) +
      (-1/3) * Q001 n +
      (-Q0011 n) +
      (-Q002 n) +
      (-2/3) * Q003 n +
      (-2) * Q011 n +
      (-2) * Q012 n +
      Q0001 (n+1) = 0 := by
  have h := cut_master (mon 0) [mon 0, mon 0, mon 1] n hn
  simp only [nest, residual, conv_extra, single_0, split_0, fuse_00, fuse_10, lift_nil, liftW_add,
      liftW_smul, lift_add, lift_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sw10,
      sw100] at h
  unfold Q00001 Q0001 Q001 Q0011 Q002 Q003 Q011 Q012
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C001 (n : ℕ) (hn : 0 < n) :
    (-Q0001 n) +
      (-1/3) * Q01 n +
      (-Q011 n) +
      (-Q02 n) +
      (-2/3) * Q03 n +
      (-Q11 n) +
      (-Q12 n) +
      Q001 (n+1) = 0 := by
  have h := cut_master (mon 0) [mon 0, mon 1] n hn
  simp only [nest, residual, conv_extra, single_0, split_0, fuse_00, fuse_10, lift_nil, liftW_add,
      liftW_smul, lift_add, lift_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sw10,
      sw100] at h
  unfold Q0001 Q001 Q01 Q011 Q02 Q03 Q11 Q12
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C002 (n : ℕ) (hn : 0 < n) :
    (-Q0002 n) +
      (-Q012 n) +
      (-1/2) * Q02 n +
      (-Q03 n) +
      (-1/2) * Q04 n +
      (-Q12 n) +
      (-Q22 n) +
      Q002 (n+1) = 0 := by
  have h := cut_master (mon 0) [mon 0, mon 2] n hn
  simp only [nest, residual, conv_extra, single_0, split_0, fuse_00, fuse_20, lift_nil, liftW_add,
      liftW_smul, lift_add, lift_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sw20,
      sw200, sw21] at h
  unfold Q0002 Q002 Q012 Q02 Q03 Q04 Q12 Q22
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C01 (n : ℕ) (hn : 0 < n) :
    (-Q001 n) +
      (-1/3) * Q1 n +
      (-Q11 n) +
      (-Q2 n) +
      (-2/3) * Q3 n +
      Q01 (n+1) = 0 := by
  have h := cut_master (mon 0) [mon 1] n hn
  simp only [nest, residual, conv_extra, single_0, split_0, fuse_10, lift_nil, liftW_add, liftW_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sw10, sw100] at h
  unfold Q001 Q01 Q1 Q11 Q2 Q3
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C011 (n : ℕ) (hn : 0 < n) :
    (-Q0011 n) +
      (-2/3) * Q11 n +
      (-Q111 n) +
      (-2) * Q12 n +
      (-4/3) * Q13 n +
      Q011 (n+1) = 0 := by
  have h := cut_master (mon 0) [mon 1, mon 1] n hn
  simp only [nest, residual, conv_extra, single_0, split_0, fuse_10, lift_nil, liftW_add, liftW_smul,
      lift_add, lift_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sw10, sw100,
      sw1001, sw101] at h
  unfold Q0011 Q011 Q11 Q111 Q12 Q13
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C02 (n : ℕ) (hn : 0 < n) :
    (-Q002 n) +
      (-Q12 n) +
      (-1/2) * Q2 n +
      (-Q3 n) +
      (-1/2) * Q4 n +
      Q02 (n+1) = 0 := by
  have h := cut_master (mon 0) [mon 2] n hn
  simp only [nest, residual, conv_extra, single_0, split_0, fuse_20, lift_nil, liftW_add, liftW_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sw20, sw200, sw21] at h
  unfold Q002 Q02 Q12 Q2 Q3 Q4
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C03 (n : ℕ) (hn : 0 < n) :
    (-Q003 n) +
      (1/15) * Q1 n +
      (-Q13 n) +
      (-2/3) * Q3 n +
      (-Q4 n) +
      (-2/5) * Q5 n +
      Q03 (n+1) = 0 := by
  have h := cut_master (mon 0) [mon 3] n hn
  simp only [nest, residual, conv_extra, single_0, split_0, fuse_30, lift_nil, liftW_add, liftW_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sw30, sw300, sw31] at h
  unfold Q003 Q03 Q1 Q13 Q3 Q4 Q5
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C1 (n : ℕ) (hn : 0 < n) :
    (-Q00 n) +
      (-2) * Q01 n +
      (-Q1 n) +
      (-Q2 n) +
      Q1 (n+1) = 0 := by
  have h := cut_master (mon 1) [] n hn
  simp only [nest, residual, single_1, split_1, liftW_add, Pi.add_apply, Pi.zero_apply, sw10] at h
  unfold Q00 Q01 Q1 Q2
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C10 (n : ℕ) (hn : 0 < n) :
    (-Q000 n) +
      (-2) * Q001 n +
      (-Q01 n) +
      (-Q02 n) +
      (-2/3) * Q1 n +
      (-Q2 n) +
      (-1/3) * Q3 n +
      Q01 (n+1) = 0 := by
  have h := cut_master (mon 1) [mon 0] n hn
  simp only [nest, residual, conv_extra, single_1, split_1, fuse_01, lift_nil, liftW_add, liftW_smul,
      lift_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sw10] at h
  unfold Q000 Q001 Q01 Q02 Q1 Q2 Q3
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C100 (n : ℕ) (hn : 0 < n) :
    (-Q0000 n) +
      (-2) * Q0001 n +
      (-Q001 n) +
      (-Q002 n) +
      (-4/3) * Q01 n +
      (-2) * Q02 n +
      (-2/3) * Q03 n +
      Q001 (n+1) = 0 := by
  have h := cut_master (mon 1) [mon 0, mon 0] n hn
  simp only [nest, residual, conv_extra, single_1, split_1, fuse_01, lift_nil, liftW_add, liftW_smul,
      lift_add, lift_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sw10, sw100] at h
  unfold Q0000 Q0001 Q001 Q002 Q01 Q02 Q03
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C1000 (n : ℕ) (hn : 0 < n) :
    (-Q00000 n) +
      (-2) * Q00001 n +
      (-Q0001 n) +
      (-Q0002 n) +
      (-2) * Q001 n +
      (-3) * Q002 n +
      (-Q003 n) +
      Q0001 (n+1) = 0 := by
  have h := cut_master (mon 1) [mon 0, mon 0, mon 0] n hn
  simp only [nest, residual, conv_extra, single_1, split_1, fuse_01, lift_nil, liftW_add, liftW_smul,
      lift_add, lift_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sw10, sw100,
      sw1000] at h
  unfold Q00000 Q00001 Q0001 Q0002 Q001 Q002 Q003
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C101 (n : ℕ) (hn : 0 < n) :
    (-Q0001 n) +
      (-2) * Q0011 n +
      (-1/3) * Q01 n +
      (-Q011 n) +
      (-Q012 n) +
      (-5/6) * Q02 n +
      (-2/3) * Q03 n +
      (-1/6) * Q04 n +
      (-2/3) * Q11 n +
      (-Q12 n) +
      (-1/3) * Q13 n +
      Q011 (n+1) = 0 := by
  have h := cut_master (mon 1) [mon 0, mon 1] n hn
  simp only [nest, residual, conv_extra, single_1, split_1, fuse_01, fuse_11, lift_nil, liftW_add,
      liftW_smul, lift_add, lift_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sw10,
      sw100, sw101] at h
  unfold Q0001 Q0011 Q01 Q011 Q012 Q02 Q03 Q04 Q11 Q12 Q13
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C11 (n : ℕ) (hn : 0 < n) :
    (-Q001 n) +
      (-2) * Q011 n +
      (-1/3) * Q1 n +
      (-Q11 n) +
      (-Q12 n) +
      (-5/6) * Q2 n +
      (-2/3) * Q3 n +
      (-1/6) * Q4 n +
      Q11 (n+1) = 0 := by
  have h := cut_master (mon 1) [mon 1] n hn
  simp only [nest, residual, conv_extra, single_1, split_1, fuse_11, lift_nil, liftW_add, liftW_smul,
      lift_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sw10, sw100, sw101] at h
  unfold Q001 Q011 Q1 Q11 Q12 Q2 Q3 Q4
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C12 (n : ℕ) (hn : 0 < n) :
    (-Q002 n) +
      (-2) * Q012 n +
      (-1/15) * Q1 n +
      (-Q12 n) +
      (-1/2) * Q2 n +
      (-Q22 n) +
      (-5/6) * Q3 n +
      (-1/2) * Q4 n +
      (-1/10) * Q5 n +
      Q12 (n+1) = 0 := by
  have h := cut_master (mon 1) [mon 2] n hn
  simp only [nest, residual, conv_extra, single_1, split_1, fuse_21, lift_nil, liftW_add, liftW_smul,
      lift_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sw10, sw20, sw200, sw201,
      sw21] at h
  unfold Q002 Q012 Q1 Q12 Q2 Q22 Q3 Q4 Q5
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C2 (n : ℕ) (hn : 0 < n) :
    (-Q00 n) +
      (-4) * Q01 n +
      (-2) * Q02 n +
      (-Q1 n) +
      (-2) * Q11 n +
      (-2) * Q2 n +
      (-Q3 n) +
      Q2 (n+1) = 0 := by
  have h := cut_master (mon 2) [] n hn
  simp only [nest, residual, single_2, split_2, liftW_add, liftW_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, sw10, sw20] at h
  unfold Q00 Q01 Q02 Q1 Q11 Q2 Q3
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C20 (n : ℕ) (hn : 0 < n) :
    (-Q000 n) +
      (-4) * Q001 n +
      (-2) * Q002 n +
      (-Q01 n) +
      (-2) * Q011 n +
      (-2) * Q02 n +
      (-Q03 n) +
      (-1/3) * Q1 n +
      (-5/6) * Q2 n +
      (-2/3) * Q3 n +
      (-1/6) * Q4 n +
      Q02 (n+1) = 0 := by
  have h := cut_master (mon 2) [mon 0] n hn
  simp only [nest, residual, conv_extra, single_2, split_2, fuse_02, lift_nil, liftW_add, liftW_smul,
      lift_add, lift_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sw10, sw20] at h
  unfold Q000 Q001 Q002 Q01 Q011 Q02 Q03 Q1 Q2 Q3 Q4
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C200 (n : ℕ) (hn : 0 < n) :
    (-Q0000 n) +
      (-4) * Q0001 n +
      (-2) * Q0002 n +
      (-Q001 n) +
      (-2) * Q0011 n +
      (-2) * Q002 n +
      (-Q003 n) +
      (-2/3) * Q01 n +
      (-5/3) * Q02 n +
      (-4/3) * Q03 n +
      (-1/3) * Q04 n +
      Q002 (n+1) = 0 := by
  have h := cut_master (mon 2) [mon 0, mon 0] n hn
  simp only [nest, residual, conv_extra, single_2, split_2, fuse_02, lift_nil, liftW_add, liftW_smul,
      lift_add, lift_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sw10, sw20,
      sw200] at h
  unfold Q0000 Q0001 Q0002 Q001 Q0011 Q002 Q003 Q01 Q02 Q03 Q04
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C21 (n : ℕ) (hn : 0 < n) :
    (-Q001 n) +
      (-4) * Q011 n +
      (-2) * Q012 n +
      (-4/15) * Q1 n +
      (-Q11 n) +
      (-2) * Q111 n +
      (-2) * Q12 n +
      (-Q13 n) +
      (-2/3) * Q2 n +
      (-2/3) * Q3 n +
      (-1/3) * Q4 n +
      (-1/15) * Q5 n +
      Q12 (n+1) = 0 := by
  have h := cut_master (mon 2) [mon 1] n hn
  simp only [nest, residual, conv_extra, single_2, split_2, fuse_12, lift_nil, liftW_add, liftW_smul,
      lift_add, lift_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sw10, sw100,
      sw101, sw102, sw20, sw21] at h
  unfold Q001 Q011 Q012 Q1 Q11 Q111 Q12 Q13 Q2 Q3 Q4 Q5
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C3 (n : ℕ) (hn : 0 < n) :
    (-Q00 n) +
      (-6) * Q01 n +
      (-6) * Q02 n +
      (-2) * Q03 n +
      (-Q1 n) +
      (-6) * Q11 n +
      (-6) * Q12 n +
      (-3) * Q2 n +
      (-3) * Q3 n +
      (-Q4 n) +
      Q3 (n+1) = 0 := by
  have h := cut_master (mon 3) [] n hn
  simp only [nest, residual, single_3, split_3, liftW_add, liftW_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, sw10, sw20, sw21, sw30] at h
  unfold Q00 Q01 Q02 Q03 Q1 Q11 Q12 Q2 Q3 Q4
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma C30 (n : ℕ) (hn : 0 < n) :
    (-Q000 n) +
      (-6) * Q001 n +
      (-6) * Q002 n +
      (-2) * Q003 n +
      (-Q01 n) +
      (-6) * Q011 n +
      (-6) * Q012 n +
      (-3) * Q02 n +
      (-3) * Q03 n +
      (-Q04 n) +
      (-1/15) * Q1 n +
      (-1/2) * Q2 n +
      (-5/6) * Q3 n +
      (-1/2) * Q4 n +
      (-1/10) * Q5 n +
      Q03 (n+1) = 0 := by
  have h := cut_master (mon 3) [mon 0] n hn
  simp only [nest, residual, conv_extra, single_3, split_3, fuse_03, lift_nil, liftW_add, liftW_smul,
      lift_add, lift_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sw10, sw20, sw21,
      sw30] at h
  unfold Q000 Q001 Q002 Q003 Q01 Q011 Q012 Q02 Q03 Q04 Q1 Q2 Q3 Q4 Q5
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma D0 (n : ℕ) (_hn : 0 < n) :
    ((n:ℚ)) * Q0 n +
      (-Q1 n) = 0 := by
  have h : (n:ℚ) * (liftW (mon 0) anchor) n [] = index (liftW (mon 0) anchor) n [] := rfl
  simp only [index_mon, index_anchor, lift_nil, Pi.add_apply, Pi.zero_apply] at h
  unfold Q0 Q1
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma D00 (n : ℕ) (_hn : 0 < n) :
    ((n:ℚ)) * Q00 n +
      (-2) * Q01 n = 0 := by
  have h : (n:ℚ) * (liftW (mon 0) (liftW (mon 0) anchor)) n [] = index (liftW (mon 0) (liftW (mon 0) anchor)) n [] := rfl
  simp only [index_mon, show (0:ℕ)+1=1 by rfl, index_anchor, lift_nil, lift_add, Pi.add_apply,
      Pi.zero_apply, sw10] at h
  unfold Q00 Q01
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma D000 (n : ℕ) (_hn : 0 < n) :
    ((n:ℚ)) * Q000 n +
      (-3) * Q001 n = 0 := by
  have h : (n:ℚ) * (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) anchor))) n [] = index (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) anchor))) n [] := rfl
  simp only [index_mon, show (0:ℕ)+1=1 by rfl, index_anchor, lift_nil, lift_add, Pi.add_apply,
      Pi.zero_apply, sw10, sw100] at h
  unfold Q000 Q001
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma D00000 (n : ℕ) (_hn : 0 < n) :
    ((n:ℚ)) * Q00000 n +
      (-5) * Q00001 n = 0 := by
  have h : (n:ℚ) * (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) anchor))))) n [] = index (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) (liftW (mon 0) anchor))))) n [] := rfl
  simp only [index_mon, show (0:ℕ)+1=1 by rfl, index_anchor, lift_nil, lift_add, Pi.add_apply,
      Pi.zero_apply, sw10, sw100, sw1000, sw10000] at h
  unfold Q00000 Q00001
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma D002 (n : ℕ) (_hn : 0 < n) :
    ((n:ℚ)) * Q002 n +
      (-Q003 n) +
      (-2) * Q012 n = 0 := by
  have h : (n:ℚ) * (liftW (mon 0) (liftW (mon 0) (liftW (mon 2) anchor))) n [] = index (liftW (mon 0) (liftW (mon 0) (liftW (mon 2) anchor))) n [] := rfl
  simp only [index_mon, show (0:ℕ)+1=1 by rfl, index_anchor, lift_nil, lift_add, Pi.add_apply,
      Pi.zero_apply, sw102] at h
  unfold Q002 Q003 Q012
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma D01 (n : ℕ) (_hn : 0 < n) :
    ((n:ℚ)) * Q01 n +
      (-Q02 n) +
      (-Q11 n) = 0 := by
  have h : (n:ℚ) * (liftW (mon 0) (liftW (mon 1) anchor)) n [] = index (liftW (mon 0) (liftW (mon 1) anchor)) n [] := rfl
  simp only [index_mon, index_anchor, lift_nil, lift_add, Pi.add_apply, Pi.zero_apply] at h
  unfold Q01 Q02 Q11
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma D02 (n : ℕ) (_hn : 0 < n) :
    ((n:ℚ)) * Q02 n +
      (-Q03 n) +
      (-Q12 n) = 0 := by
  have h : (n:ℚ) * (liftW (mon 0) (liftW (mon 2) anchor)) n [] = index (liftW (mon 0) (liftW (mon 2) anchor)) n [] := rfl
  simp only [index_mon, index_anchor, lift_nil, lift_add, Pi.add_apply, Pi.zero_apply] at h
  unfold Q02 Q03 Q12
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma D03 (n : ℕ) (_hn : 0 < n) :
    ((n:ℚ)) * Q03 n +
      (-Q04 n) +
      (-Q13 n) = 0 := by
  have h : (n:ℚ) * (liftW (mon 0) (liftW (mon 3) anchor)) n [] = index (liftW (mon 0) (liftW (mon 3) anchor)) n [] := rfl
  simp only [index_mon, index_anchor, lift_nil, lift_add, Pi.add_apply, Pi.zero_apply] at h
  unfold Q03 Q04 Q13
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma D1 (n : ℕ) (_hn : 0 < n) :
    ((n:ℚ)) * Q1 n +
      (-Q2 n) = 0 := by
  have h : (n:ℚ) * (liftW (mon 1) anchor) n [] = index (liftW (mon 1) anchor) n [] := rfl
  simp only [index_mon, index_anchor, lift_nil, Pi.add_apply, Pi.zero_apply] at h
  unfold Q1 Q2
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma D11 (n : ℕ) (_hn : 0 < n) :
    ((n:ℚ)) * Q11 n +
      (-2) * Q12 n = 0 := by
  have h : (n:ℚ) * (liftW (mon 1) (liftW (mon 1) anchor)) n [] = index (liftW (mon 1) (liftW (mon 1) anchor)) n [] := rfl
  simp only [index_mon, show (1:ℕ)+1=2 by rfl, index_anchor, lift_nil, lift_add, Pi.add_apply,
      Pi.zero_apply, sw21] at h
  unfold Q11 Q12
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma D12 (n : ℕ) (_hn : 0 < n) :
    ((n:ℚ)) * Q12 n +
      (-Q13 n) +
      (-Q22 n) = 0 := by
  have h : (n:ℚ) * (liftW (mon 1) (liftW (mon 2) anchor)) n [] = index (liftW (mon 1) (liftW (mon 2) anchor)) n [] := rfl
  simp only [index_mon, index_anchor, lift_nil, lift_add, Pi.add_apply, Pi.zero_apply] at h
  unfold Q12 Q13 Q22
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma D2 (n : ℕ) (_hn : 0 < n) :
    ((n:ℚ)) * Q2 n +
      (-Q3 n) = 0 := by
  have h : (n:ℚ) * (liftW (mon 2) anchor) n [] = index (liftW (mon 2) anchor) n [] := rfl
  simp only [index_mon, index_anchor, lift_nil, Pi.add_apply, Pi.zero_apply] at h
  unfold Q2 Q3
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma D3 (n : ℕ) (_hn : 0 < n) :
    ((n:ℚ)) * Q3 n +
      (-Q4 n) = 0 := by
  have h : (n:ℚ) * (liftW (mon 3) anchor) n [] = index (liftW (mon 3) anchor) n [] := rfl
  simp only [index_mon, index_anchor, lift_nil, Pi.add_apply, Pi.zero_apply] at h
  unfold Q3 Q4
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma D4 (n : ℕ) (_hn : 0 < n) :
    ((n:ℚ)) * Q4 n +
      (-Q5 n) = 0 := by
  have h : (n:ℚ) * (liftW (mon 4) anchor) n [] = index (liftW (mon 4) anchor) n [] := rfl
  simp only [index_mon, index_anchor, lift_nil, Pi.add_apply, Pi.zero_apply] at h
  unfold Q4 Q5
  linear_combination h

end Sequential
end

/-! ## Elimination certificate: group the equations by index shift and number of parts. -/

noncomputable section
namespace Sequential

set_option maxHeartbeats 5000000 in
lemma bundle01 (n : ℕ) (hn : 0 < n) :
    (24*(n:ℚ)^5 + 120*(n:ℚ)^4 + 198*(n:ℚ)^3 + 120*(n:ℚ)^2 + 24*(n:ℚ)) * Q0 n +
      (90*(n:ℚ)^3 + 576*(n:ℚ)^2 + 1050*(n:ℚ)) * Q00 n +
      (60*(n:ℚ)^3 + 528*(n:ℚ)^2 + 756*(n:ℚ) - 1980) * Q01 n +
      (-360*(n:ℚ) - 1680) * Q02 n +
      (-48*(n:ℚ) - 240) * Q03 n +
      (-30*(n:ℚ)^3 - 234*(n:ℚ)^2 - 465*(n:ℚ) - 24) * Q1 n +
      (-360*(n:ℚ) - 1680) * Q11 n +
      (-144*(n:ℚ) - 720) * Q12 n +
      (-30*(n:ℚ)^3 - 264*(n:ℚ)^2 - 510*(n:ℚ) + 405) * Q2 n +
      (-30*(n:ℚ)^2 + 3*(n:ℚ) + 660) * Q3 n +
      (48*(n:ℚ) + 225) * Q4 n +
      (-6) * Q5 n +
      (-60*(n:ℚ)^3 - 312*(n:ℚ)^2 - 516*(n:ℚ) - 270) * Q0 (n+1) +
      (-30*(n:ℚ)^3 - 264*(n:ℚ)^2 - 666*(n:ℚ) - 330) * Q1 (n+1) +
      (108*(n:ℚ) + 480) * Q2 (n+1) +
      (24*(n:ℚ) + 120) * Q3 (n+1) = 0 := by
  linear_combination
    (-60*(n:ℚ)^3 - 312*(n:ℚ)^2 - 516*(n:ℚ) - 270) * C0 n hn +
    (24*(n:ℚ)^4 + 120*(n:ℚ)^3 + 198*(n:ℚ)^2 + 120*(n:ℚ) + 24) * D0 n hn +
    (-30*(n:ℚ)^3 - 264*(n:ℚ)^2 - 666*(n:ℚ) - 330) * C1 n hn +
    (24*(n:ℚ)^3 - 612*(n:ℚ) - 1395) * D1 n hn +
    (108*(n:ℚ) + 480) * C2 n hn +
    (-36*(n:ℚ)^2 - 528*(n:ℚ) - 1500) * D2 n hn +
    (24*(n:ℚ) + 120) * C3 n hn +
    (-66*(n:ℚ) - 345) * D3 n hn +
    (6) * D4 n hn

set_option maxHeartbeats 5000000 in
lemma bundle02 (n : ℕ) (hn : 0 < n) :
    (-90*(n:ℚ)^3 - 576*(n:ℚ)^2 - 1050*(n:ℚ)) * Q00 n +
      (30*(n:ℚ)^3 + 174*(n:ℚ)^2 + 195*(n:ℚ)) * Q000 n +
      (-90*(n:ℚ)^2 - 504*(n:ℚ) - 545) * Q001 n +
      (33*(n:ℚ) - 60) * Q002 n +
      (-25) * Q003 n +
      (-60*(n:ℚ)^3 - 528*(n:ℚ)^2 - 718*(n:ℚ) + 2100) * Q01 n +
      (54*(n:ℚ) + 240) * Q011 n +
      (-150) * Q012 n +
      (414*(n:ℚ) + 1850) * Q02 n +
      (64*(n:ℚ) + 270) * Q03 n +
      (-20) * Q04 n +
      (30*(n:ℚ)^3 + 234*(n:ℚ)^2 + 465*(n:ℚ) + 24) * Q1 n +
      (414*(n:ℚ) + 1950) * Q11 n +
      (90) * Q111 n +
      (198*(n:ℚ) + 1050) * Q12 n +
      (90) * Q13 n +
      (30*(n:ℚ)^3 + 264*(n:ℚ)^2 + 510*(n:ℚ) - 405) * Q2 n +
      (-30) * Q22 n +
      (30*(n:ℚ)^2 - 3*(n:ℚ) - 660) * Q3 n +
      (-48*(n:ℚ) - 225) * Q4 n +
      (6) * Q5 n +
      (-30*(n:ℚ)^3 - 264*(n:ℚ)^2 - 702*(n:ℚ) - 480) * Q00 (n+1) +
      (162*(n:ℚ) + 720) * Q01 (n+1) +
      (36*(n:ℚ) + 180) * Q02 (n+1) +
      (42*(n:ℚ) + 210) * Q11 (n+1) = 0 := by
  linear_combination
    (-30*(n:ℚ)^3 - 264*(n:ℚ)^2 - 702*(n:ℚ) - 480) * C00 n hn +
    (-90*(n:ℚ)^2 - 576*(n:ℚ) - 1050) * D00 n hn +
    (-90*(n:ℚ)^2 - 414*(n:ℚ) - 50) * C01 n hn +
    (-90*(n:ℚ)^2 - 882*(n:ℚ) - 2065) * D01 n hn +
    (90*(n:ℚ)^2 + 576*(n:ℚ) + 770) * C10 n hn +
    (105*(n:ℚ) + 495) * C02 n hn +
    (-30) * D02 n hn +
    (42*(n:ℚ) + 210) * C11 n hn +
    (-180*(n:ℚ) - 840) * D11 n hn +
    (-69*(n:ℚ) - 315) * C20 n hn +
    (-25) * C03 n hn +
    (-5) * D03 n hn +
    (45) * C12 n hn +
    (-15) * D12 n hn +
    (-45) * C21 n hn +
    (25) * C30 n hn

set_option maxHeartbeats 5000000 in
lemma bundle03 (n : ℕ) (hn : 0 < n) :
    (-30*(n:ℚ)^3 - 174*(n:ℚ)^2 - 195*(n:ℚ)) * Q000 n +
      (6*(n:ℚ)) * Q0001 n +
      (-30) * Q0002 n +
      (90*(n:ℚ)^2 + 522*(n:ℚ) + 585) * Q001 n +
      (30) * Q0011 n +
      (90 - 15*(n:ℚ)) * Q002 n +
      (15) * Q003 n +
      (-38*(n:ℚ) - 120) * Q01 n +
      (-54*(n:ℚ) - 180) * Q011 n +
      (210) * Q012 n +
      (-54*(n:ℚ) - 170) * Q02 n +
      (-16*(n:ℚ) - 30) * Q03 n +
      (20) * Q04 n +
      (-54*(n:ℚ) - 270) * Q11 n +
      (-90) * Q111 n +
      (-54*(n:ℚ) - 330) * Q12 n +
      (-90) * Q13 n +
      (30) * Q22 n +
      (30*(n:ℚ) + 120) * Q000 (n+1) +
      (24*(n:ℚ) + 120) * Q001 (n+1) = 0 := by
  linear_combination
    (30*(n:ℚ) + 120) * C000 n hn +
    (-30*(n:ℚ)^2 - 174*(n:ℚ) - 195) * D000 n hn +
    (54*(n:ℚ) + 270) * C001 n hn +
    (-30*(n:ℚ) - 150) * C100 n hn +
    (-30) * C002 n hn +
    (-45) * D002 n hn +
    (90) * C011 n hn +
    (-90) * C101 n hn +
    (30) * C200 n hn

set_option maxHeartbeats 5000000 in
lemma bundle04 (n : ℕ) (hn : 0 < n) :
    (-6*(n:ℚ)) * Q00000 n +
      (30) * Q00001 n +
      (-6*(n:ℚ)) * Q0001 n +
      (30) * Q0002 n +
      (-18*(n:ℚ) - 40) * Q001 n +
      (-30) * Q0011 n +
      (-18*(n:ℚ) - 30) * Q002 n +
      (10) * Q003 n +
      (-60) * Q011 n +
      (-60) * Q012 n +
      (6*(n:ℚ) + 30) * Q0000 (n+1) = 0 := by
  linear_combination
    (6*(n:ℚ) + 30) * C0000 n hn +
    (30) * C0001 n hn +
    (-30) * C1000 n hn

set_option maxHeartbeats 5000000 in
lemma bundle05 (n : ℕ) (hn : 0 < n) :
    (6*(n:ℚ)) * Q00000 n +
      (-30) * Q00001 n = 0 := by
  linear_combination
    (6) * D00000 n hn

set_option maxHeartbeats 5000000 in
lemma bundle10 (n : ℕ) (hn : 0 < n) :
    (30*(n:ℚ)^3 + 264*(n:ℚ)^2 + 702*(n:ℚ) + 480) * Q00 (n+1) +
      (-30*(n:ℚ) - 120) * Q000 (n+1) +
      (-6*(n:ℚ) - 30) * Q0000 (n+1) +
      (-24*(n:ℚ) - 120) * Q001 (n+1) +
      (-162*(n:ℚ) - 720) * Q01 (n+1) +
      (-36*(n:ℚ) - 180) * Q02 (n+1) +
      (30*(n:ℚ)^3 + 264*(n:ℚ)^2 + 666*(n:ℚ) + 330) * Q1 (n+1) +
      (-42*(n:ℚ) - 210) * Q11 (n+1) +
      (-108*(n:ℚ) - 480) * Q2 (n+1) +
      (-24*(n:ℚ) - 120) * Q3 (n+1) +
      (-30*(n:ℚ)^3 - 264*(n:ℚ)^2 - 750*(n:ℚ) - 690) * Q0 (n+2) +
      (30*(n:ℚ) + 120) * Q00 (n+2) +
      (6*(n:ℚ) + 30) * Q000 (n+2) +
      (18*(n:ℚ) + 90) * Q01 (n+2) +
      (36*(n:ℚ) + 150) * Q1 (n+2) +
      (12*(n:ℚ) + 60) * Q2 (n+2) = 0 := by
  linear_combination
    (-30*(n:ℚ)^3 - 264*(n:ℚ)^2 - 750*(n:ℚ) - 690) * C0 (n+1) (by omega) +
    (36*(n:ℚ) + 150) * C1 (n+1) (by omega) +
    (12*(n:ℚ) + 60) * C2 (n+1) (by omega) +
    (30*(n:ℚ) + 120) * C00 (n+1) (by omega) +
    (18*(n:ℚ) + 90) * C01 (n+1) (by omega) +
    (6*(n:ℚ) + 30) * C000 (n+1) (by omega)

set_option maxHeartbeats 5000000 in
lemma bundle20 (n : ℕ) (hn : 0 < n) :
    (-30*(n:ℚ) - 120) * Q00 (n+2) +
      (-6*(n:ℚ) - 30) * Q000 (n+2) +
      (-18*(n:ℚ) - 90) * Q01 (n+2) +
      (-36*(n:ℚ) - 150) * Q1 (n+2) +
      (-12*(n:ℚ) - 60) * Q2 (n+2) +
      (24*(n:ℚ) + 90) * Q0 (n+3) +
      (6*(n:ℚ) + 30) * Q00 (n+3) +
      (6*(n:ℚ) + 30) * Q1 (n+3) = 0 := by
  linear_combination
    (24*(n:ℚ) + 90) * C0 (n+2) (by omega) +
    (6*(n:ℚ) + 30) * C1 (n+2) (by omega) +
    (6*(n:ℚ) + 30) * C00 (n+2) (by omega)

set_option maxHeartbeats 5000000 in
lemma bundle30 (n : ℕ) (hn : 0 < n) :
    (-6*(n:ℚ) - 30) * Q00 (n+3) +
      (-6*(n:ℚ) - 30) * Q1 (n+3) +
      (6*(n:ℚ) + 30) * Q0 (n+4) = 0 := by
  linear_combination
    (6*(n:ℚ) + 30) * C0 (n+3) (by omega)

set_option maxHeartbeats 6000000 in
lemma tsolve (n : ℕ) (hn : 0 < n) :
    (4*(n:ℚ)^5 + 20*(n:ℚ)^4 + 33*(n:ℚ)^3 + 20*(n:ℚ)^2 + 4*(n:ℚ)) * Q0 n +
      (-10*(n:ℚ)^3 - 52*(n:ℚ)^2 - 86*(n:ℚ) - 45) * Q0 (n+1) +
      (-5*(n:ℚ)^3 - 44*(n:ℚ)^2 - 125*(n:ℚ) - 115) * Q0 (n+2) +
      (4*(n:ℚ) + 15) * Q0 (n+3) +
      ((n:ℚ) + 5) * Q0 (n+4) = 0 := by
  linear_combination
    (1/6) * bundle01 n hn +
    (1/6) * bundle02 n hn +
    (1/6) * bundle03 n hn +
    (1/6) * bundle04 n hn +
    (1/6) * bundle05 n hn +
    (1/6) * bundle10 n hn +
    (1/6) * bundle20 n hn +
    (1/6) * bundle30 n hn

end Sequential
end

/-! ## Return to the original integer recurrence. -/

noncomputable section
namespace Sequential
open OMA.S_oeis_a001171

lemma Qroot (n : ℕ) (hn : 0 < n) : Q0 n = (a n : ℚ) := by
  rw [Q0,lift_anchor,if_neg hn.ne',T_root n hn]
  simp [mon]

end Sequential

open Sequential

theorem OMA.solution : type_of% @OMA.S_oeis_a001171.main := by
  intro m hm
  obtain ⟨n,hn,rfl⟩ : ∃ n, 0 < n ∧ m = n+4 := ⟨m-4,by omega,by omega⟩
  rw [show n+4-1 = n+3 by omega,show n+4-2 = n+2 by omega,
    show n+4-3 = n+1 by omega,show n+4-4 = n by omega]
  apply Int.cast_injective (α:=ℚ)
  push_cast
  have h := tsolve n hn
  rw [Qroot n hn,Qroot (n+1) (by omega),Qroot (n+2) (by omega),Qroot (n+3) (by omega),
    Qroot (n+4) (by omega)] at h
  linear_combination h

end
