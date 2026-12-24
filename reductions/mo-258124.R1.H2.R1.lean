-- Credit: @Qwert-ly
import OMAReductions.R_mo_258124_R1
import Mathlib

-- Source: reductions/mo-258124.R1.lean
namespace OMA.R_mo_258124_R1_H2_R1

open OMA.S_mo_258124

def H1 : Prop :=
  ∀ (D : Type) [DivisionRing D] (k m : ℕ), 2 ≤ k → 3 ≤ m →
    let R := CentralPolynomial D k
    let S := Polynomial R
    ∀ A : Matrix (Fin m) (Fin m) R, IsNilpotent A →
      ∃ s : ℕ,
        let I := Fin m ⊕ Fin s
        ∃ L : List (Matrix I I S),
          (∀ T ∈ L, ∃ (i j : I) (c : S), i ≠ j ∧
            T = 1 + Matrix.single i j c) ∧
          Matrix.fromBlocks
            (1 - Matrix.of (fun i j : Fin m => Polynomial.C (A i j) * Polynomial.X))
            (0 : Matrix (Fin m) (Fin s) S)
            (0 : Matrix (Fin s) (Fin m) S)
            (1 : Matrix (Fin s) (Fin s) S) = L.prod

def H2 : Prop :=
  ∀ (D : Type) [DivisionRing D] (k m : ℕ), 1 ≤ k → 3 ≤ m →
    let S := Polynomial (CentralPolynomial D k)
    ∀ X : (Matrix (Fin m) (Fin m) S)ˣ,
      (∀ i j, Polynomial.constantCoeff (X.val i j) =
        (1 : Matrix (Fin m) (Fin m) (CentralPolynomial D k)) i j) →
      (let I := Fin m ⊕ Fin 1
       ∃ L : List (Matrix I I S),
         (∀ T ∈ L, ∃ (i j : I) (c : S), i ≠ j ∧
           T = 1 + Matrix.single i j c) ∧
         Matrix.fromBlocks X.val (0 : Matrix (Fin m) (Fin 1) S)
           (0 : Matrix (Fin 1) (Fin m) S)
           (1 : Matrix (Fin 1) (Fin 1) S) = L.prod) →
      ∃ L : List (Matrix (Fin m) (Fin m) S),
        (∀ T ∈ L, ∃ (i j : Fin m) (c : S), i ≠ j ∧
          T = 1 + Matrix.single i j c) ∧ X.val = L.prod

section Helpers

open Matrix Polynomial
open Sum (inl inr)

variable {R S I J : Type} [Ring R] [Ring S] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

private def E (M : Matrix I I R) : Prop :=
  ∃ L : List (Matrix I I R), (∀ T ∈ L, ∃ (i j : I) (c : R), i ≠ j ∧
    T = 1 + Matrix.single i j c) ∧ M = L.prod

private lemma eid : E (1 : Matrix I I R) := ⟨[], by simp, rfl⟩

private lemma shear {i j : I} (h : i ≠ j) (c : R) :
    E (1 + Matrix.single i j c) :=
  ⟨[1 + Matrix.single i j c], fun T ht => ⟨i,j,c,h,List.mem_singleton.mp ht⟩,
    by rw [List.prod_singleton]⟩

private lemma emul {A B : Matrix I I R} (a : E A) (b : E B) : E (A * B) := by
  obtain ⟨L,h,rfl⟩ := a
  obtain ⟨K,g,rfl⟩ := b
  exact ⟨L ++ K, fun T t => (List.mem_append.mp t).elim (h T) (g T),
    by rw [List.prod_append]⟩

private lemma eind {P : Matrix I I R → Prop} {A : Matrix I I R} (h : E A)
    (one : P 1) (step : ∀ (i j : I) (c : R), i ≠ j → ∀ B, P B →
      P ((1 + Matrix.single i j c) * B)) : P A := by
  obtain ⟨L,g,rfl⟩ := h
  induction L with
  | nil => exact one
  | cons T L ih =>
    obtain ⟨i,j,c,n,rfl⟩ := g T (List.mem_cons_self ..)
    rw [List.prod_cons]
    exact step i j c n _ (ih fun U u => g U (List.mem_cons_of_mem _ u))

private lemma einv {A : Matrix I I R} (a : E A) :
    ∃ B, E B ∧ A * B = 1 ∧ B * A = 1 := by
  refine eind (P := fun M => ∃ B, E B ∧ M * B = 1 ∧ B * M = 1) a
    ⟨1,eid,one_mul _,one_mul _⟩ ?_
  rintro i j c n M ⟨B,b,u,v⟩
  refine ⟨_,emul b (shear n (-c)),?_,?_⟩
  · rw [mul_assoc, ← mul_assoc M, u, one_mul]
    simp [mul_add, add_mul, n.symm, ← Matrix.single_neg, add_assoc]
  · rw [mul_assoc, ← mul_assoc (1 + Matrix.single i j (-c))]
    have t : (1 + Matrix.single i j (-c)) * (1 + Matrix.single i j c) = 1 := by
      simp [mul_add, add_mul, n.symm, ← Matrix.single_neg, add_assoc]
    rw [t, one_mul, v]

private lemma eunit {A : Matrix I I R} (h : E A) : IsUnit A := by
  obtain ⟨B,_,u,v⟩ := einv h
  exact ⟨⟨A,B,u,v⟩,rfl⟩

private lemma emap (f : R →+* S) {A : Matrix I I R} (h : E A) :
    E (f.mapMatrix A) := by
  refine eind (P := fun M => E (f.mapMatrix M)) h (by rw [map_one]; exact eid) ?_
  intro i j c n B b
  rw [map_mul, map_add, map_one]
  refine emul ?_ b
  have t : f.mapMatrix (Matrix.single i j c) = Matrix.single i j (f c) := by
    apply Matrix.ext
    intro x y
    change f (Matrix.single i j c x y) = _
    simp [Matrix.single, apply_ite f]
  rw [t]
  exact shear n _

private lemma erename (e : I ≃ J) {A : Matrix I I R} (h : E A) :
    E (reindexRingEquiv R e A) := by
  refine eind (P := fun M => E (reindexRingEquiv R e M)) h
    (by rw [map_one]; exact eid) ?_
  intro i j c n B b
  rw [map_mul, map_add, map_one]
  refine emul ?_ b
  change E (1 + (Matrix.single i j c).submatrix e.symm e.symm)
  rw [submatrix_single_equiv]
  exact shear (e.injective.ne n) _

private lemma unrename (e : I ≃ J) {A : Matrix I I R}
    (h : E (reindexRingEquiv R e A)) : E A := by
  have t := erename e.symm h
  rw [← symm_reindexRingEquiv, RingEquiv.symm_apply_apply] at t
  exact t

private lemma eblock (I : Type) [Fintype I] [DecidableEq I] {A : Matrix J J R}
    (h : E A) : E (fromBlocks (1 : Matrix I I R) 0 0 A) := by
  refine eind (P := fun M => E (fromBlocks (1 : Matrix I I R) 0 0 M)) h
    (by rw [fromBlocks_one]; exact eid) ?_
  intro i j c n B b
  have t : fromBlocks (1 : Matrix I I R) 0 0 (1 + Matrix.single i j c) =
      1 + Matrix.single (inr i) (inr j) c := by
    apply Matrix.ext
    intro x y
    cases x <;> cases y <;> simp [Matrix.single, Matrix.one_apply]
  have a := shear (show (inr i : I ⊕ J) ≠ inr j by simpa using n) c
  rw [← t] at a
  simpa [fromBlocks_multiply] using emul a b

private lemma upper (A : Matrix I J R) :
    E (fromBlocks (1 : Matrix I I R) A 0 (1 : Matrix J J R)) := by
  refine Matrix.induction_on' (P := fun M => E (fromBlocks (1 : Matrix I I R) M 0 (1 : Matrix J J R)))
    A (by rw [fromBlocks_one]; exact eid) ?_ ?_
  · intro B C b c
    simpa [fromBlocks_multiply, add_comm] using emul b c
  · intro i j c
    have t : fromBlocks (1 : Matrix I I R) (Matrix.single i j c) 0 (1 : Matrix J J R) =
        1 + Matrix.single (inl i) (inr j) c := by
      apply Matrix.ext
      intro x y
      cases x <;> cases y <;> simp [Matrix.single, Matrix.one_apply]
    rw [t]
    exact shear (by simp) _

private lemma lower (A : Matrix J I R) :
    E (fromBlocks (1 : Matrix I I R) 0 A (1 : Matrix J J R)) := by
  refine Matrix.induction_on' (P := fun M => E (fromBlocks (1 : Matrix I I R) 0 M (1 : Matrix J J R)))
    A (by rw [fromBlocks_one]; exact eid) ?_ ?_
  · intro B C b c
    simpa [fromBlocks_multiply, add_comm] using emul b c
  · intro i j c
    have t : fromBlocks (1 : Matrix I I R) 0 (Matrix.single i j c) (1 : Matrix J J R) =
        1 + Matrix.single (inr i) (inl j) c := by
      apply Matrix.ext
      intro x y
      cases x <;> cases y <;> simp [Matrix.single, Matrix.one_apply]
    rw [t]
    exact shear (by simp) _

private def GE (A : Matrix I I R) : Prop :=
  ∃ (d : I → Rˣ) (B : Matrix I I R), E B ∧ A = diagonal (fun i => (d i : R)) * B

private lemma moveDiag {A : Matrix I I R} (a : E A) (d : I → Rˣ) :
    ∃ B, E B ∧ A * diagonal (fun i => (d i : R)) =
      diagonal (fun i => (d i : R)) * B := by
  let Δ := diagonal (fun i => (d i : R))
  refine eind (P := fun M => ∃ B, E B ∧ M * Δ = Δ * B) a ⟨1,eid,by simp⟩ ?_
  rintro i j c n M ⟨B,b,t⟩
  let u := (↑(d i)⁻¹ : R) * c * (d j : R)
  have e : Matrix.single i j c * Δ = Δ * Matrix.single i j u := by
    apply Matrix.ext
    intro x y
    rw [mul_diagonal, diagonal_mul]
    by_cases hx : i = x
    · subst x
      by_cases hy : j = y
      · subst y
        simp [Matrix.single, u, ← mul_assoc]
      · simp [Matrix.single, hy]
    · simp [Matrix.single, hx]
  refine ⟨_,emul (shear n u) b,?_⟩
  rw [mul_assoc, t, ← mul_assoc, ← mul_assoc, add_mul, one_mul, e, mul_add, mul_one]

private lemma geleft {A B : Matrix I I R} (a : E A) (b : GE B) : GE (A * B) := by
  obtain ⟨d,M,h,rfl⟩ := b
  obtain ⟨N,g,t⟩ := moveDiag a d
  exact ⟨d,_,emul g h,by rw [← mul_assoc,t,mul_assoc]⟩

private lemma geright {A B : Matrix I I R} (a : GE A) (b : E B) : GE (A * B) := by
  obtain ⟨d,M,h,rfl⟩ := a
  exact ⟨d,_,emul h b,mul_assoc ..⟩

private lemma gemap (f : R →+* S) {A : Matrix I I R} (a : GE A) :
    GE (f.mapMatrix A) := by
  obtain ⟨d,M,h,rfl⟩ := a
  refine ⟨fun i => Units.map f.toMonoidHom (d i),_,emap f h,?_⟩
  rw [map_mul]
  congr 1
  apply Matrix.ext
  intro i j
  change f (diagonal (fun i => (d i : R)) i j) = diagonal (fun i => f (d i)) i j
  simp [diagonal_apply, apply_ite f]

private lemma gerename (e : I ≃ J) {A : Matrix I I R} (a : GE A) :
    GE (reindexRingEquiv R e A) := by
  obtain ⟨d,M,h,rfl⟩ := a
  refine ⟨fun i => d (e.symm i),_,erename e h,?_⟩
  rw [map_mul]
  congr 1
  apply Matrix.ext
  intro i j
  change diagonal (fun i => (d i : R)) (e.symm i) (e.symm j) = _
  simp [diagonal_apply]

-- A degree descent works for left row operations over a division ring polynomial ring.
variable {D : Type} [DivisionRing D]

private lemma dropTerm {p q : Polynomial D} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : q.natDegree ≤ p.natDegree) :
    ∃ c, (p + c * q).degree < p.degree := by
  let a := p.leadingCoeff * q.leadingCoeff⁻¹
  let c := C a * X ^ (p.natDegree - q.natDegree)
  have ha : a ≠ 0 := mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
    (inv_ne_zero (leadingCoeff_ne_zero.mpr hq))
  have hc : c ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ X_ne_zero)
  refine ⟨-c,?_⟩
  rw [neg_mul, ← sub_eq_add_neg]
  refine degree_sub_lt_left ?_ hp ?_
  · rw [degree_eq_natDegree hp, degree_eq_natDegree (mul_ne_zero hc hq),
      natDegree_mul hc hq]
    unfold c
    rw [natDegree_C_mul_X_pow _ _ ha, Nat.sub_add_cancel h]
  · rw [leadingCoeff_mul]
    unfold c
    rw [leadingCoeff_C_mul_X_pow]
    simp [a, mul_assoc, leadingCoeff_ne_zero.mpr hq]

open scoped Classical

private noncomputable def cost (p : Polynomial D) : ℕ :=
  if p = 0 then 0 else p.natDegree + 1

private lemma cost_lt {p q : Polynomial D} (h : p.degree < q.degree) :
    cost p < cost q := by
  have hq : q ≠ 0 := by rintro rfl; simp at h
  by_cases hp : p = 0
  · simp [cost,hp,hq]
  rw [degree_eq_natDegree hp,degree_eq_natDegree hq] at h
  simp [cost,hp,hq,show p.natDegree < q.natDegree by exact_mod_cast h]

private lemma colOp (M : Matrix I I R) (i j k : I) (c : R) :
    ((1 + Matrix.single i j c) * M) i k = M i k + c * M j k := by
  rw [add_mul, one_mul, Matrix.add_apply, single_mul_apply_same]

private lemma colOff (M : Matrix I I R) {x i : I} (h : x ≠ i) (j k : I) (c : R) :
    ((1 + Matrix.single i j c) * M) x k = M x k := by
  rw [add_mul, one_mul, Matrix.add_apply, single_mul_apply_of_ne _ _ _ _ _ h, add_zero]

private lemma column (M : Matrix I I (Polynomial D)) (k r : I)
    (nz : ∃ i, M i k ≠ 0) :
    ∃ P : Matrix I I (Polynomial D), E P ∧ (P * M) r k ≠ 0 ∧ ∀ i, i ≠ r → (P * M) i k = 0 := by
  classical
  let w := fun P : Matrix I I (Polynomial D) => ∑ i, cost ((P * M) i k)
  have ex : ∃ n, ∃ P, E P ∧ w P = n := ⟨_,1,eid,rfl⟩
  obtain ⟨P,a,t⟩ := Nat.find_spec ex
  let B := P * M
  have unique : ∀ i j, B i k ≠ 0 → B j k ≠ 0 →
      (B j k).natDegree ≤ (B i k).natDegree → i = j := by
    intro i j hi hj le
    by_contra ne
    obtain ⟨c,lt⟩ := dropTerm hi hj le
    let T := 1 + Matrix.single i j c
    have small : w (T * P) < w P := by
      unfold w
      rw [mul_assoc]
      change ∑ x, cost ((T * B) x k) < ∑ x, cost (B x k)
      have dec : cost ((T * B) i k) < cost (B i k) := by
        rw [show (T * B) i k = _ from colOp B i j k c]
        exact cost_lt lt
      refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,dec⟩
      intro x _
      by_cases h : x = i
      · subst x; exact dec.le
      · exact le_of_eq (congrArg cost (colOff B h j k c))
    rw [t] at small
    exact (Nat.find_min ex small) ⟨_,emul (shear ne c) a,rfl⟩
  have existsB : ∃ i, B i k ≠ 0 := by
    by_contra! z
    obtain ⟨Q,_,_,v⟩ := einv a
    obtain ⟨i,h⟩ := nz
    apply h
    have e : Q * B = M := by rw [show B = P * M from rfl, ← mul_assoc,v,one_mul]
    rw [← e,Matrix.mul_apply]
    simp [z]
  obtain ⟨i,hi⟩ := existsB
  have off : ∀ j, j ≠ i → B j k = 0 := by
    intro j n
    by_contra hj
    rcases le_total (B i k).natDegree (B j k).natDegree with l|l
    · exact n (unique j i hj hi l)
    · exact n (unique i j hi hj l).symm
  by_cases h : r = i
  · subst r; exact ⟨P,a,hi,off⟩
  let U := 1 + Matrix.single r i (1 : Polynomial D)
  let V := 1 + Matrix.single i r (-1 : Polynomial D)
  have u : (U * B) r k = B i k := by
    unfold U
    rw [colOp,off r h,zero_add,one_mul]
  refine ⟨V * (U * P),emul (shear (Ne.symm h) _) (emul (shear h _) a),?_⟩
  rw [mul_assoc,mul_assoc U]
  change (V * (U * B)) r k ≠ 0 ∧ ∀ j, j ≠ r → (V * (U * B)) j k = 0
  constructor
  · unfold V
    rw [colOff _ h,u]
    exact hi
  intro j n
  by_cases e : j = i
  · subst j
    unfold V
    rw [colOp,u,show (U * B) i k = B i k from colOff B (Ne.symm h) i k 1]
    simp
  · unfold V U
    rw [colOff _ e,colOff _ n,off j e]

private lemma direct {a b : R} [NoZeroDivisors R] [Nontrivial R] (h : a * b = 1) :
    b * a = 1 := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show a * (b * a - 1) = 0 by
    rw [mul_sub,← mul_assoc,h,one_mul,mul_one,sub_self])).resolve_left ha

private lemma splitUnit [NoZeroDivisors R] [Nontrivial R]
    (a : Matrix (Fin 1) (Fin 1) R) (b : Matrix (Fin 1) J R) (d : Matrix J J R)
    (h : IsUnit (fromBlocks a b 0 d)) :
    ∃ u : Rˣ, a = diagonal (fun _ => (u : R)) ∧ IsUnit d := by
  obtain ⟨U,e⟩ := h
  let V : Matrix (Fin 1 ⊕ J) (Fin 1 ⊕ J) R := ↑U⁻¹
  have l : V * U.val = 1 := U.inv_val
  have r : U.val * V = 1 := U.val_inv
  have hV : V = fromBlocks V.toBlocks₁₁ V.toBlocks₁₂ V.toBlocks₂₁ V.toBlocks₂₂ :=
    (fromBlocks_toBlocks V).symm
  rw [e,hV,fromBlocks_multiply,← fromBlocks_one] at l r
  simp only [fromBlocks_inj,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add] at l r
  have t := congrArg (fun A : Matrix (Fin 1) (Fin 1) R => A 0 0) l.1
  simp [Matrix.mul_apply] at t
  have z : V.toBlocks₂₁ = 0 := by
    apply Matrix.ext
    intro i j
    fin_cases j
    have s := congrArg (fun A : Matrix J (Fin 1) R => A i 0) l.2.2.1
    simp [Matrix.mul_apply] at s
    exact s.resolve_right (by intro f; rw [f,mul_zero] at t; exact zero_ne_one t)
  refine ⟨⟨a 0 0,V.toBlocks₁₁ 0 0,direct t,t⟩,?_,?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i; fin_cases j
    simp
  · have v := l.2.2.2
    rw [z,Matrix.zero_mul,zero_add] at v
    exact ⟨⟨d,V.toBlocks₂₂,r.2.2.2,v⟩,rfl⟩

private lemma geTri [NoZeroDivisors R] [Nontrivial R]
    (a : Matrix (Fin 1) (Fin 1) R) (b : Matrix (Fin 1) J R) (d : Matrix J J R)
    (h : IsUnit (fromBlocks a b 0 d)) (ih : IsUnit d → GE d) :
    GE (fromBlocks a b 0 d) := by
  obtain ⟨u,rfl,v⟩ := splitUnit a b d h
  obtain ⟨f,B,g,t⟩ := ih v
  let A : Matrix (Fin 1) (Fin 1) R := diagonal (fun _ => (u : R))
  let A' : Matrix (Fin 1) (Fin 1) R := diagonal (fun _ => (↑u⁻¹ : R))
  have cancel : A * A' = 1 := by
    unfold A A'
    rw [diagonal_mul_diagonal]
    simp
  have base : GE (fromBlocks A 0 0 d) := by
    refine ⟨Sum.elim (fun _ => u) f,_,eblock (Fin 1) g,?_⟩
    have e : diagonal (fun i => (Sum.elim (fun _ : Fin 1 => u) f i : Rˣ).val) =
        fromBlocks A 0 0 (diagonal (fun i => (f i : R))) := by
      unfold A
      rw [fromBlocks_diagonal]
      congr 1
      funext i
      cases i <;> rfl
    rw [e,fromBlocks_multiply]
    simp [t]
  have s := geright base (upper (A' * b))
  rw [fromBlocks_multiply,← Matrix.mul_assoc A A',cancel] at s
  simpa using s

private lemma geStep {n : ℕ}
    (ih : ∀ A : Matrix (Fin n) (Fin n) (Polynomial D), IsUnit A → GE A)
    (M : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) (Polynomial D)) (h : IsUnit M) :
    GE M := by
  let r : Fin 1 ⊕ Fin n := inl 0
  have nz : ∃ i, M i r ≠ 0 := by
    by_contra! z
    obtain ⟨U,e⟩ := h
    have t := U.inv_val
    rw [e] at t
    have s := congrArg (fun A : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) (Polynomial D) => A r r) t
    simp [Matrix.mul_apply,z] at s
  obtain ⟨P,p,_,off⟩ := column M r r nz
  let N := P * M
  have z : N.toBlocks₂₁ = 0 := by
    apply Matrix.ext
    intro i j
    fin_cases j
    exact off (inr i) (by simp [r])
  have u : IsUnit N := (eunit p).mul h
  have g : GE N := by
    rw [← fromBlocks_toBlocks N,z] at u ⊢
    exact geTri _ _ _ u (ih _)
  obtain ⟨Q,q,_,v⟩ := einv p
  have s := geleft q g
  unfold N at s
  rwa [← mul_assoc,v,one_mul] at s

private lemma univariate (n : ℕ) (A : Matrix (Fin n) (Fin n) (Polynomial D))
    (h : IsUnit A) : GE A := by
  induction n with
  | zero =>
    exact ⟨fun _ => 1,1,eid,Matrix.ext fun i => Fin.elim0 i⟩
  | succ n ih =>
    let e : Fin (n+1) ≃ Fin 1 ⊕ Fin n := Fintype.equivOfCardEq (by simp <;> omega)
    have t := gerename e.symm (geStep ih _ (h.map (reindexRingEquiv _ e)))
    rwa [← symm_reindexRingEquiv,RingEquiv.symm_apply_apply] at t

-- Linear pencils and change of basis.
private noncomputable def lin (A : Matrix I J R) : Matrix I J (Polynomial R) :=
  Matrix.of fun i j => C (A i j) * X

private lemma lin_left (A B : Matrix I I R) :
    lin (A * B) = C.mapMatrix A * lin B := by
  apply Matrix.ext
  intro i j
  change C ((A * B) i j) * X = _
  rw [Matrix.mul_apply,map_sum,Finset.sum_mul,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  change C (A i k * B k j) * X = C (A i k) * (C (B k j) * X)
  rw [map_mul,mul_assoc]

private lemma lin_right (A B : Matrix I I R) :
    lin (A * B) = lin A * C.mapMatrix B := by
  apply Matrix.ext
  intro i j
  change C ((A * B) i j) * X = _
  rw [Matrix.mul_apply,map_sum,Finset.sum_mul,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  change C (A i k * B k j) * X = C (A i k) * X * C (B k j)
  rw [map_mul,mul_assoc,mul_assoc,X_mul_C]

private lemma linRename (e : I ≃ J) (A : Matrix I I R) :
    reindexRingEquiv (Polynomial R) e (1 - lin A) =
      1 - lin (reindexRingEquiv R e A) := by
  rw [map_sub,map_one]
  rfl

private lemma nilBlock (B : Matrix I J R) (A : Matrix J J R)
    (h : IsNilpotent (fromBlocks (0 : Matrix I I R) B 0 A)) : IsNilpotent A := by
  let M := fromBlocks (0 : Matrix I I R) B 0 A
  have t : ∀ n : ℕ, ∃ U V, M ^ n = fromBlocks U V 0 (A ^ n) := by
    intro n
    induction n with
    | zero => exact ⟨1,0,by rw [pow_zero,pow_zero,fromBlocks_one]⟩
    | succ n ih =>
      obtain ⟨U,V,u⟩ := ih
      rw [pow_succ,u]
      unfold M
      rw [fromBlocks_multiply,pow_succ]
      simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]
      exact ⟨_,_,rfl⟩
  obtain ⟨n,z⟩ := h
  obtain ⟨U,V,u⟩ := t n
  change M ^ n = 0 at z
  rw [u,← fromBlocks_zero] at z
  exact ⟨n,(fromBlocks_inj.mp z).2.2.2⟩

private lemma nilTri (B : Matrix I J R) (A : Matrix J J R) (h : E (1 - lin A)) :
    E (1 - lin (fromBlocks (0 : Matrix I I R) B 0 A)) := by
  have t := emul (eblock I h) (upper (-lin B))
  rw [fromBlocks_multiply] at t
  convert t using 1
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [lin,Matrix.one_apply,sub_eq_add_neg]

private lemma conjugatePow (P Q A : Matrix I I R) (u : P * Q = 1) (v : Q * P = 1)
    (n : ℕ) : (P * A * Q) ^ n = P * A ^ n * Q := by
  induction n with
  | zero => simp [u]
  | succ n ih =>
    rw [pow_succ,ih,pow_succ]
    rw [mul_assoc (P * A ^ n) Q, ← mul_assoc Q, ← mul_assoc Q P, v, one_mul]
    simp only [mul_assoc]

private lemma kernelCol [Nontrivial R] [Nonempty I] {A : Matrix I I R}
    (h : IsNilpotent A) : ∃ M : Matrix I I R, A * M = 0 ∧ ∃ j i, M i j ≠ 0 := by
  obtain ⟨n,t⟩ := h
  induction n with
  | zero => simp at t
  | succ n ih =>
    by_cases e : A ^ n = 0
    · exact ih e
    refine ⟨A ^ n,by rwa [← pow_succ'],?_⟩
    by_contra! z
    exact e (Matrix.ext fun i j => z j i)

private lemma killColumn [NoZeroDivisors R] (A B : Matrix I I R) (k r : I)
    (z : A * B = 0) (h : B r k ≠ 0) (off : ∀ i, i ≠ r → B i k = 0) :
    ∀ i, A i r = 0 := by
  intro i
  have s := congrArg (fun M : Matrix I I R => M i k) z
  change (A * B) i k = 0 at s
  rw [Matrix.mul_apply,Finset.sum_eq_single r] at s
  · exact (mul_eq_zero.mp s).resolve_right h
  · intro j _ n
    rw [off j n,mul_zero]
  · simp

private lemma nilStep {n : ℕ}
    (ih : ∀ A : Matrix (Fin n) (Fin n) (Polynomial D), IsNilpotent A → E (1 - lin A))
    (A : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) (Polynomial D)) (h : IsNilpotent A) :
    E (1 - lin A) := by
  let r : Fin 1 ⊕ Fin n := inl 0
  obtain ⟨M,z,k,nz⟩ := kernelCol h
  obtain ⟨P,p,a,b⟩ := column M k r nz
  obtain ⟨Q,q,u,v⟩ := einv p
  let N := P * A * Q
  have zero : N * (P * M) = 0 := by
    unfold N
    rw [mul_assoc,← mul_assoc Q,v,one_mul,mul_assoc,z,mul_zero]
  have col := killColumn N _ k r zero a b
  have top : N.toBlocks₁₁ = 0 := by
    apply Matrix.ext
    intro i j
    fin_cases j
    exact col (inl i)
  have bot : N.toBlocks₂₁ = 0 := by
    apply Matrix.ext
    intro i j
    fin_cases j
    exact col (inr i)
  have hn : IsNilpotent N := by
    obtain ⟨d,t⟩ := h
    exact ⟨d,by unfold N; rw [conjugatePow P Q A u v,t,mul_zero,zero_mul]⟩
  have g : E (1 - lin N) := by
    rw [← fromBlocks_toBlocks N,top,bot] at hn ⊢
    exact nilTri _ _ (ih _ (nilBlock _ _ hn))
  let f : Polynomial D →+* Polynomial (Polynomial D) := C
  have t := emul (emul (emap f q) g) (emap f p)
  have eq : f.mapMatrix Q * (1 - lin N) * f.mapMatrix P = 1 - lin A := by
    rw [mul_sub,mul_one,sub_mul,← map_mul,v,map_one]
    change 1 - C.mapMatrix Q * lin N * C.mapMatrix P = 1 - lin A
    rw [← lin_left,← lin_right]
    unfold N
    rw [← mul_assoc,← mul_assoc,v,one_mul,mul_assoc,v,mul_one]
  rwa [eq] at t

private lemma pencilTwo (n : ℕ) (A : Matrix (Fin n) (Fin n) (Polynomial D))
    (h : IsNilpotent A) : E (1 - lin A) := by
  induction n with
  | zero =>
    have t : 1 - lin A = 1 := Matrix.ext fun i => Fin.elim0 i
    rw [t]
    exact eid
  | succ n ih =>
    let e : Fin (n+1) ≃ Fin 1 ⊕ Fin n := Fintype.equivOfCardEq (by simp <;> omega)
    apply unrename e
    rw [linRename]
    apply nilStep ih
    obtain ⟨d,z⟩ := h
    exact ⟨d,by rw [← map_pow,z,map_zero]⟩

-- The coefficients of a polynomial right inverse are consecutive powers.
private def Based (M : Matrix I I (Polynomial R)) : Prop :=
  ∀ i j, constantCoeff (M i j) = (1 : Matrix I I R) i j

private lemma basedEq {M : Matrix I I (Polynomial R)} :
    Based M ↔ constantCoeff.mapMatrix M = (1 : Matrix I I R) :=
  ⟨fun h => Matrix.ext h, fun h i j => congrArg (fun B : Matrix I I R => B i j) h⟩

private lemma linearForm (M : Matrix I I (Polynomial R)) (h : Based M)
    (small : ∀ i j, (M i j).natDegree ≤ 1) : ∃ A : Matrix I I R, M = 1 - lin A := by
  refine ⟨Matrix.of fun i j => -((M i j).coeff 1),?_⟩
  apply Matrix.ext
  intro i j
  have t : C ((M i j).coeff 0) = (1 : Matrix I I (Polynomial R)) i j := by
    change C (constantCoeff (M i j)) = _
    rw [h i j,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  have s : (M i j).divX.natDegree = 0 := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    exact Nat.sub_eq_zero_of_le (small i j)
  have e := divX_mul_X_add (M i j)
  rw [eq_C_of_natDegree_eq_zero s,coeff_divX,t] at e
  rw [Matrix.sub_apply]
  change M i j = _ - C (-((M i j).coeff 1)) * X
  rw [map_neg,neg_mul,sub_neg_eq_add,add_comm]
  exact e.symm

private lemma degreeBound (M : Matrix I I (Polynomial R)) :
    ∃ d : ℕ, ∀ i j, (M i j).natDegree ≤ d := by
  let f := fun i => Finset.univ.sup fun j => (M i j).natDegree
  exact ⟨Finset.univ.sup f,fun i j =>
    le_trans (Finset.le_sup (f := fun j => (M i j).natDegree) (Finset.mem_univ j))
      (Finset.le_sup (f := f) (Finset.mem_univ i))⟩

private lemma inverseNil (A : Matrix I I R) (h : IsUnit (1 - lin A)) : IsNilpotent A := by
  obtain ⟨U,e⟩ := h
  let B := (↑U⁻¹ : Matrix I I (Polynomial R))
  have t : (1 - lin A) * B = 1 := by rw [← e]; exact U.val_inv
  rw [sub_mul,one_mul] at t
  have recB : B = 1 + lin A * B := sub_eq_iff_eq_add.mp t
  have co : ∀ n : ℕ, ∀ i j, (B i j).coeff n = (A ^ n) i j := by
    intro n
    induction n with
    | zero =>
      intro i j
      rw [recB,Matrix.add_apply,coeff_add,Matrix.mul_apply,finsetSum_coeff,pow_zero]
      have o : ((1 : Matrix I I (Polynomial R)) i j).coeff 0 =
          (1 : Matrix I I R) i j := by
        rw [Matrix.one_apply,Matrix.one_apply]
        split <;> simp
      rw [o]
      simp [lin,mul_assoc,coeff_C_mul,coeff_X_mul_zero]
    | succ n ih =>
      intro i j
      rw [recB,Matrix.add_apply,coeff_add,Matrix.mul_apply,finsetSum_coeff,pow_succ',
        Matrix.mul_apply]
      have o : ((1 : Matrix I I (Polynomial R)) i j).coeff (n+1) = 0 := by
        rw [Matrix.one_apply]
        split <;> simp [Polynomial.coeff_one]
      rw [o,zero_add]
      apply Finset.sum_congr rfl
      intro k _
      change (C (A i k) * X * B k j).coeff (n+1) = _
      rw [mul_assoc,coeff_C_mul,coeff_X_mul,ih]
  obtain ⟨d,b⟩ := degreeBound B
  refine ⟨d+1,Matrix.ext fun i j => ?_⟩
  rw [← co]
  exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (b i j))

-- Identity blocks may be removed one coordinate at a time.
private def pad (J : Type) [DecidableEq J] (A : Matrix I I R) :=
  fromBlocks A 0 0 (1 : Matrix J J R)

private lemma padUnit (J : Type) [Fintype J] [DecidableEq J] {A : Matrix I I R}
    (h : IsUnit A) : IsUnit (pad J A) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨⟨pad J (u : Matrix I I R),pad J (↑u⁻¹ : Matrix I I R),by simp [pad,fromBlocks_multiply],
    by simp [pad,fromBlocks_multiply]⟩,rfl⟩

private lemma padBased (J : Type) [Fintype J] [DecidableEq J]
    {A : Matrix I I (Polynomial R)} (h : Based A) : Based (pad J A) := by
  intro i j
  cases i <;> cases j
  · rename_i i j
    change constantCoeff (A i j) = _
    rw [h i j]
    simp [Matrix.one_apply]
  · simp [pad,Matrix.one_apply]
  · simp [pad,Matrix.one_apply]
  · rename_i i j
    by_cases e : i = j <;> simp [pad,Matrix.one_apply,e]

private lemma renameBased (e : I ≃ J) {A : Matrix I I (Polynomial R)} (h : Based A) :
    Based (reindexRingEquiv _ e A) := by
  intro i j
  change constantCoeff (A (e.symm i) (e.symm j)) = _
  rw [h (e.symm i) (e.symm j)]
  simp [Matrix.one_apply]

private lemma padRename {K L : Type} [Fintype K] [Fintype L] [DecidableEq K]
    [DecidableEq L] (e : I ≃ J) (f : K ≃ L) (A : Matrix I I R) :
    reindexRingEquiv R (Equiv.sumCongr e f) (pad K A) =
      pad L (reindexRingEquiv R e A) := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j
  · rfl
  · rfl
  · rfl
  · rename_i i j
    change (1 : Matrix K K R) (f.symm i) (f.symm j) = (1 : Matrix L L R) i j
    simp [Matrix.one_apply]

private lemma peel (h : H2) (D : Type) [DivisionRing D] (k : ℕ) (hk : 1 ≤ k)
    (size : 3 ≤ Fintype.card I) (M : Matrix I I (Polynomial (CentralPolynomial D k)))
    (u : IsUnit M) (b : Based M) (a : E (pad (Fin 1) M)) : E M := by
  let e := Fintype.equivFin I
  have t := erename (Equiv.sumCongr e (Equiv.refl (Fin 1))) a
  rw [padRename] at t
  apply unrename e
  have v := u.map (reindexRingEquiv _ e)
  exact h D k _ hk size v.unit (renameBased e b) t

private lemma unpad (h : H2) (D : Type) [DivisionRing D] (k : ℕ) (hk : 1 ≤ k)
    (size : 3 ≤ Fintype.card I) (M : Matrix I I (Polynomial (CentralPolynomial D k)))
    (u : IsUnit M) (b : Based M) (s : ℕ) (a : E (pad (Fin s) M)) : E M := by
  induction s with
  | zero =>
    let e : I ⊕ Fin 0 ≃ I := Equiv.sumEmpty I (Fin 0)
    have t := erename e a
    have eq : reindexRingEquiv _ e (pad (Fin 0) M) = M := by
      apply Matrix.ext
      intro i j
      rfl
    rwa [eq] at t
  | succ s ih =>
    apply ih
    apply peel h D k hk (by simp <;> omega) _ (padUnit _ u) (padBased _ b)
    let f : Fin (s+1) ≃ Fin s ⊕ Fin 1 := Fintype.equivOfCardEq (by simp)
    have t := erename (Equiv.sumCongr (Equiv.refl I) f) a
    rw [padRename,reindexRingEquiv_refl,RingEquiv.refl_apply] at t
    let e := (Equiv.sumAssoc I (Fin s) (Fin 1)).symm
    have eq : reindexRingEquiv _ e (pad (Fin s ⊕ Fin 1) M) =
        pad (Fin 1) (pad (Fin s) M) := by
      apply Matrix.ext
      intro i j
      rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
        simp [e,coe_reindexRingEquiv,Matrix.reindex_apply,pad,Matrix.one_apply]
    rw [← eq]
    exact erename e t

private lemma pencil (h : H1) (g : H2) (D : Type) [DivisionRing D] (k : ℕ)
    (hk : 1 ≤ k) (size : 3 ≤ Fintype.card I)
    (M : Matrix I I (Polynomial (CentralPolynomial D k))) (u : IsUnit M) (b : Based M)
    (small : ∀ i j, (M i j).natDegree ≤ 1) : E M := by
  let e := Fintype.equivFin I
  apply unrename e
  let N := reindexRingEquiv _ e M
  have v : IsUnit N := u.map (reindexRingEquiv _ e)
  have c : Based N := renameBased e b
  obtain ⟨A,t⟩ := linearForm N c (fun i j => small (e.symm i) (e.symm j))
  change E N
  rw [t] at v c ⊢
  have nil := inverseNil A v
  by_cases z : k = 1
  · subst k
    exact pencilTwo (D := D) _ A nil
  obtain ⟨s,a⟩ := h D k _ (by omega) size A nil
  exact unpad g D k hk (by simpa using size : 3 ≤ Fintype.card (Fin (Fintype.card I)))
    _ v c s a

-- Higman linearization. The new row is linear and has weight zero.
private noncomputable def wt (p : Polynomial R) : ℕ :=
  if 2 ≤ p.natDegree then 3 ^ p.natDegree else 0

private noncomputable def weight (M : Matrix I I (Polynomial R)) : ℕ :=
  ∑ i, ∑ j, wt (M i j)

private lemma wtBound {p : Polynomial R} {d : ℕ} (h : p.natDegree ≤ d) :
    wt p ≤ 3 ^ d := by
  unfold wt
  split
  · exact Nat.pow_le_pow_right (by decide) h
  · exact Nat.zero_le _

private noncomputable def headTerm (p : Polynomial R) :=
  C p.leadingCoeff * X ^ (p.natDegree - 1)

private lemma termDrop (p : Polynomial R) (h : 2 ≤ p.natDegree) :
    wt (p - headTerm p * X) + wt (-headTerm p) < wt p := by
  have e : p - headTerm p * X = p.eraseLead := by
    unfold headTerm
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p.natDegree),
      C_mul_X_pow_eq_monomial,self_sub_monomial_natDegree_leadingCoeff]
  have a := wtBound p.eraseLead_natDegree_le
  have b : wt (-headTerm p) ≤ 3 ^ (p.natDegree - 1) := by
    apply wtBound
    rw [natDegree_neg]
    exact natDegree_C_mul_X_pow_le _ _
  rw [e,show wt p = 3 ^ p.natDegree from if_pos h]
  have t : 3 ^ p.natDegree = 3 ^ (p.natDegree - 1) * (3 : ℕ) := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p.natDegree)]
  rw [t]
  have pos : 0 < 3 ^ (p.natDegree - 1) := by positivity
  omega

private lemma rowDrop (f : I → Polynomial R) (j : I) (h : 2 ≤ (f j).natDegree) :
    (∑ y, wt (f y - (if j = y then headTerm (f j) * X else 0))) +
      wt (-headTerm (f j)) < ∑ y, wt (f y) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ (fun y => wt (f y)) (Finset.mem_univ j)]
  have e : (∑ y ∈ Finset.univ.erase j,
      wt (f y - (if j = y then headTerm (f j) * X else 0))) =
      ∑ y ∈ Finset.univ.erase j, wt (f y) := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [if_neg (Finset.mem_erase.mp hy).1.symm,sub_zero]
  rw [e,if_pos rfl,add_assoc]
  exact Nat.add_lt_add_left (termDrop _ h) _

private noncomputable def hig (M : Matrix I I (Polynomial R))
    (U : Matrix I (Fin 1) (Polynomial R)) (V : Matrix (Fin 1) I (Polynomial R)) :=
  fromBlocks (M - U * V) (-U) V (1 : Matrix (Fin 1) (Fin 1) (Polynomial R))

private lemma higDrop [Nontrivial R] (M : Matrix I I (Polynomial R)) (i j : I)
    (h : 2 ≤ (M i j).natDegree) :
    weight (hig M (Matrix.single i 0 (headTerm (M i j))) (Matrix.single 0 j X)) <
      weight M := by
  let a := headTerm (M i j)
  have z : wt (0 : Polynomial R) = 0 := by simp [wt]
  have o : wt (1 : Polynomial R) = 0 := by simp [wt]
  have x : wt (X : Polynomial R) = 0 := by
    simp [wt]
  unfold weight hig
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂,single_mul_single_same,Fin.sum_univ_one,
    Matrix.one_apply_eq,o,Matrix.neg_apply,Matrix.sub_apply]
  have v : (∑ y, wt (Matrix.single (0 : Fin 1) j (X : Polynomial R) 0 y)) = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    by_cases e : j = y <;> simp [Matrix.single,e,z,x]
  rw [v,add_zero,add_zero]
  have dec : (∑ y, wt (M i y - Matrix.single i j (a * X) i y)) +
      wt (-Matrix.single i (0 : Fin 1) a i 0) < ∑ y, wt (M i y) := by
    simpa [Matrix.single,a] using rowDrop (M i) j h
  refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,dec⟩
  intro y _
  by_cases e : i = y
  · subst y; exact dec.le
  · simp [Matrix.single,e,z]

private lemma higBased (M : Matrix I I (Polynomial R)) (b : Based M) (i j : I)
    (h : 2 ≤ (M i j).natDegree) :
    Based (hig M (Matrix.single i 0 (headTerm (M i j))) (Matrix.single 0 j X)) := by
  have z : constantCoeff (X : Polynomial R) = 0 := coeff_X_zero
  have t : constantCoeff (headTerm (M i j)) = 0 := by
    unfold headTerm
    rw [map_mul,map_pow,z,zero_pow (by omega : (M i j).natDegree - 1 ≠ 0),mul_zero]
  intro x y
  unfold hig
  rw [single_mul_single_same]
  unfold Based at b
  cases x <;> cases y <;>
    simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
      fromBlocks_apply₂₂,Matrix.sub_apply,Matrix.neg_apply,map_sub,map_neg,b] <;>
    simp only [Matrix.single,Matrix.of_apply,apply_ite constantCoeff,map_mul,map_zero,
      map_one,t,z,Matrix.one_apply] <;> simp

private lemma higEq (M : Matrix I I (Polynomial R))
    (U : Matrix I (Fin 1) (Polynomial R)) (V : Matrix (Fin 1) I (Polynomial R)) :
    ∃ P Q, E P ∧ E Q ∧ hig M U V = P * pad (Fin 1) M * Q := by
  refine ⟨_,_,upper (-U),lower V,?_⟩
  simp [hig,pad,fromBlocks_multiply,Matrix.neg_mul,sub_eq_add_neg]

private lemma undo {P Q M : Matrix I I R} (p : E P) (q : E Q)
    (a : E (P * M * Q)) : E M := by
  obtain ⟨B,b,_,v⟩ := einv p
  obtain ⟨C',c,u,_⟩ := einv q
  have t := emul b (emul a c)
  rwa [mul_assoc (P * M),u,mul_one,← mul_assoc,v,one_mul] at t

private lemma towerNontrivial (D : Type) [DivisionRing D] (k : ℕ) :
    Nontrivial (CentralPolynomial D k) := by
  induction k with
  | zero => exact inferInstanceAs (Nontrivial D)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (Nontrivial (Polynomial (CentralPolynomial D k)))

private lemma generate (h : H1) (g : H2) (D : Type) [DivisionRing D] (k : ℕ)
    (hk : 1 ≤ k) (n : ℕ) :
    ∀ (J : Type) [Fintype J] [DecidableEq J], 3 ≤ Fintype.card J →
      ∀ M : Matrix J J (Polynomial (CentralPolynomial D k)),
        weight M = n → IsUnit M → Based M → E M := by
  letI := towerNontrivial D k
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J _ _ size M eq u b
    by_cases small : ∀ i j, (M i j).natDegree ≤ 1
    · exact pencil h g D k hk size M u b small
    push Not at small
    obtain ⟨i,j,d⟩ := small
    let U := Matrix.single i (0 : Fin 1) (headTerm (M i j))
    let V := Matrix.single (0 : Fin 1) j (X : Polynomial (CentralPolynomial D k))
    obtain ⟨P,Q,p,q,t⟩ := higEq M U V
    have v : IsUnit (hig M U V) := by
      rw [t]
      exact ((eunit p).mul (padUnit _ u)).mul (eunit q)
    have lt : weight (hig M U V) < n := by
      rw [← eq]
      exact higDrop M i j d
    have a := ih _ lt (J ⊕ Fin 1) (by simp <;> omega) _ rfl v (higBased M b i j d)
    rw [t] at a
    exact peel g D k hk size M u b (undo p q a)

private lemma liftGE (M : Matrix I I (Polynomial R)) (u : IsUnit M)
    (base : GE (constantCoeff.mapMatrix M))
    (gen : ∀ N : Matrix I I (Polynomial R), IsUnit N → Based N → E N) : GE M := by
  let f : Polynomial R →+* R := constantCoeff
  let c : R →+* Polynomial R := C
  let B := (u.map f.mapMatrix).unit
  let L := c.mapMatrix (B : Matrix I I R)
  let K := c.mapMatrix (↑B⁻¹ : Matrix I I R)
  have cancel : L * K = 1 := by
    unfold L K
    rw [← map_mul,Units.mul_inv,map_one]
  have sectionEq : f.mapMatrix K = (↑B⁻¹ : Matrix I I R) := by
    apply Matrix.ext
    intro i j
    exact coeff_C_zero
  have b : Based (K * M) := by
    apply basedEq.mpr
    change f.mapMatrix (K * M) = 1
    rw [map_mul,sectionEq]
    exact B.inv_val
  have v : IsUnit K := (B⁻¹).isUnit.map c.mapMatrix
  have t : GE (L * (K * M)) := geright (gemap c base) (gen _ (v.mul u) b)
  rwa [← mul_assoc,cancel,one_mul] at t

private lemma towerGE (h : H1) (g : H2) (D : Type) [DivisionRing D] (n m : ℕ)
    (hn : 1 ≤ n) (hm : 3 ≤ m) :
    ∀ M : Matrix (Fin m) (Fin m) (CentralPolynomial D n), IsUnit M → GE M := by
  induction n with
  | zero => omega
  | succ k ih =>
    intro M u
    cases k with
    | zero => exact univariate (D := D) m M u
    | succ k =>
      change Matrix (Fin m) (Fin m) (Polynomial (CentralPolynomial D (k+1))) at M
      apply liftGE M u
      · exact ih (by omega) _ (u.map constantCoeff.mapMatrix)
      · intro N v b
        exact generate h g D (k+1) (by omega) (weight N) (Fin m) (by simpa using hm)
          N rfl v b

end Helpers

theorem main : H1 → H2 → OMA.R_mo_258124_R1.H2 := by
  intro h g D _ n m hn hm X
  obtain ⟨d,B,⟨L,a,rfl⟩,t⟩ := towerGE h g D n m (by omega) hm X.val X.isUnit
  refine ⟨d,L,?_,t⟩
  intro T ht
  obtain ⟨i,j,c,ne,rfl⟩ := a T ht
  refine ⟨i,j,c,ne,?_⟩
  apply congrArg (fun M : Matrix (Fin m) (Fin m) (CentralPolynomial D n) => 1 + M)
  apply Matrix.ext
  intro x y
  simp only [Matrix.single,Matrix.of_apply,eq_comm]

end OMA.R_mo_258124_R1_H2_R1
