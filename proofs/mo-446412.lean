import OMAStatements.S_mo_446412

open OMA.S_mo_446412 MvPolynomial
open scoped BigOperators
namespace WeylAux

lemma hom_int {I S : Type} [CommRing S] {f g : MvPolynomial I ℤ →+* S}
    (h : ∀ i, f (X i) = g (X i)) : f = g := by
  apply MvPolynomial.ringHom_ext
  · intro k; simp
  · exact h
lemma span_kill {P S : Type} [CommRing P] [CommRing S] (f : P →+* S) {s : Set P}
    (h : ∀ p ∈ s, f p = 0) : ∀ p ∈ Ideal.span s, f p = 0 := by
  intro p hp
  exact (Ideal.span_le (I := RingHom.ker f)).2 h hp
lemma all_of_vars {I S : Type} [CommRing S] (f : MvPolynomial I ℤ →+* S) (K : Subring S)
    (h : ∀ i, f (X i) ∈ K) (p : MvPolynomial I ℤ) : f p ∈ K := by
  induction p using MvPolynomial.induction_on with
  | C k => simpa using K.intCast_mem k
  | add p q hp hq => exact map_add f p q ▸ K.add_mem hp hq
  | mul_X p i hp => exact map_mul f p (X i) ▸ K.mul_mem hp (h i)

noncomputable def baseIdeal : Ideal (MvPolynomial Bool ℤ) := Ideal.span {2 * X true - 1}
abbrev R := MvPolynomial Bool ℤ ⧸ baseIdeal
noncomputable def par (c : Bool) : R := Ideal.Quotient.mk baseIdeal (X c)
lemma quot_twice {P : Type} [CommRing P] (I : Ideal P) (t : P) (h : 2 * t - 1 ∈ I) :
    (2 : P ⧸ I) * Ideal.Quotient.mk I t = 1 := by
  have h0 := (Ideal.Quotient.eq_zero_iff_mem (I := I)).2 h
  have h2 : Ideal.Quotient.mk I (2 : P) = 2 := map_ofNat (Ideal.Quotient.mk I) 2
  exact sub_eq_zero.mp (by rwa [map_sub, map_mul, map_one, h2] at h0)
lemma twice : (2 : R) * par true = 1 := quot_twice _ _ (Ideal.subset_span (Set.mem_singleton _))
lemma map_twice {P S : Type} [CommRing P] [CommRing S] (f : P →+* S) (t : P) (ht : 2 * t = 1) : 2 * f t = 1 := by
  have h := congrArg f ht
  rwa [map_mul, map_ofNat, map_one] at h
noncomputable def fromBase {S : Type} [CommRing S] (b t : S) (ht : 2 * t = 1) : R →+* S :=
  Ideal.Quotient.lift baseIdeal (eval₂Hom (Int.castRingHom S) (fun c : Bool => if c then t else b))
    (span_kill _ (by simp [ht]))
@[simp] lemma fromBase_par {S : Type} [CommRing S] (b t : S) (ht : 2 * t = 1) (c : Bool) :
    fromBase b t ht (par c) = if c then t else b := by
  change eval₂Hom (Int.castRingHom S) (fun c : Bool => if c then t else b) (X c) = _
  rw [eval₂Hom_X']
lemma base_ext {S : Type} [CommRing S] {f g : R →+* S} (h : ∀ c, f (par c) = g (par c)) : f = g := by
  apply RingHom.ext
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact DFunLike.congr_fun (hom_int (f := f.comp (Ideal.Quotient.mk baseIdeal)) (g := g.comp (Ideal.Quotient.mk baseIdeal)) h) p

abbrev A (n : ℕ) := CoordPoly n ⧸ coordIdeal n
noncomputable def cq (n : ℕ) : CoordPoly n →+* A n := Ideal.Quotient.mk _
noncomputable def bc (n : ℕ) (c : Bool) := cq n (coordParam n c)
noncomputable def xc (n : ℕ) (i : Fin n) := cq n (x n i)
noncomputable def yc (n : ℕ) (i : Fin n) := cq n (y n i)
noncomputable def uc (n : ℕ) (i : Fin n) := cq n (u n i)
noncomputable def vc (n : ℕ) (i : Fin n) := 2 * xc n i - bc n false * uc n i
noncomputable def Zc (n : ℕ) : A n := ∏ i, vc n i
lemma actwice (n : ℕ) : 2 * bc n true = 1 := quot_twice _ _ (Ideal.subset_span (Set.mem_insert _ _))
lemma acinv (n : ℕ) (i : Fin n) : (1 + bc n false * xc n i) * yc n i = 1 := by
  apply sub_eq_zero.mp
  simpa [coordRelation, cq, bc, xc, yc] using
    (Ideal.Quotient.eq_zero_iff_mem (I := coordIdeal n)).2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i)))
lemma ac_u (n : ℕ) (i : Fin n) : uc n i = xc n i ^ 2 * yc n i := by simp [uc, xc, yc, u]
noncomputable def ac (n : ℕ) : R →+* A n := fromBase (bc n false) (bc n true) (actwice n)
@[simp] lemma ac_par (n : ℕ) (c : Bool) : ac n (par c) = bc n c := by cases c <;> simp [ac]
lemma ac_xu (n : ℕ) (i : Fin n) : xc n i ^ 2 = uc n i * (1 + bc n false * xc n i) := by
  rw [ac_u, mul_assoc, mul_comm (yc n i), acinv, mul_one]
lemma ac_xy (n : ℕ) (i : Fin n) : xc n i * yc n i = xc n i - bc n false * uc n i := by
  rw [ac_u]
  linear_combination xc n i * acinv n i
lemma ac_y (n : ℕ) (i : Fin n) : yc n i = 1 - bc n false * xc n i + bc n false ^ 2 * uc n i := by
  linear_combination acinv n i - bc n false * ac_xy n i
lemma ac_x (n : ℕ) (i : Fin n) : xc n i = bc n true * (vc n i + bc n false * uc n i) := by
  unfold vc
  linear_combination -xc n i * actwice n
lemma ac_vsq (n : ℕ) (i : Fin n) : vc n i ^ 2 = uc n i * (4 + bc n false ^ 2 * uc n i) := by
  unfold vc
  linear_combination 4 * ac_xu n i
noncomputable def coordVal {S : Type} (b t : S) {n : ℕ} (xs ys : Fin n → S) : CoordVars n → S :=
  Sum.elim (fun c : Bool => if c then t else b) (Sum.elim xs ys)
noncomputable def fromCoord {S : Type} [CommRing S] {n : ℕ} (b t : S) (xs ys : Fin n → S)
    (ht : 2 * t = 1) (hxy : ∀ i, (1 + b * xs i) * ys i = 1) : A n →+* S :=
  Ideal.Quotient.lift (coordIdeal n) (eval₂Hom (Int.castRingHom S) (coordVal b t xs ys)) (span_kill _ (by
      intro p hp
      change eval₂Hom _ _ p = 0
      rcases hp with (rfl | ⟨i, rfl⟩)
      · simp [coordVal, coordParam, ht]
      · simp [coordVal, coordRelation, coordParam, x, y, hxy]))
@[simp] lemma fromCoord_b {S : Type} [CommRing S] {n : ℕ} (b t : S) (xs ys : Fin n → S)
    (ht : 2 * t = 1) (hxy : ∀ i, (1 + b * xs i) * ys i = 1) (c : Bool) :
    fromCoord b t xs ys ht hxy (bc n c) = if c then t else b := by
  change eval₂Hom (Int.castRingHom S) (coordVal b t xs ys) (X (Sum.inl c)) = _
  rw [eval₂Hom_X']; rfl
@[simp] lemma fromCoord_x {S : Type} [CommRing S] {n : ℕ} (b t : S) (xs ys : Fin n → S)
    (ht : 2 * t = 1) (hxy : ∀ i, (1 + b * xs i) * ys i = 1) (i : Fin n) :
    fromCoord b t xs ys ht hxy (xc n i) = xs i := by
  change eval₂Hom (Int.castRingHom S) (coordVal b t xs ys) (X (Sum.inr (Sum.inl i))) = _
  rw [eval₂Hom_X']; rfl
@[simp] lemma fromCoord_y {S : Type} [CommRing S] {n : ℕ} (b t : S) (xs ys : Fin n → S)
    (ht : 2 * t = 1) (hxy : ∀ i, (1 + b * xs i) * ys i = 1) (i : Fin n) :
    fromCoord b t xs ys ht hxy (yc n i) = ys i := by
  change eval₂Hom (Int.castRingHom S) (coordVal b t xs ys) (X (Sum.inr (Sum.inr i))) = _
  rw [eval₂Hom_X']; rfl
abbrev UPoly (n : ℕ) := MvPolynomial (Fin n) R
noncomputable def uev (n : ℕ) : UPoly n →+* A n := eval₂Hom (ac n) (uc n)
noncomputable def disc (n : ℕ) (i : Fin n) : UPoly n := X i * (4 + C (par false) ^ 2 * X i)
lemma vcsq (n : ℕ) (i : Fin n) : vc n i ^ 2 = uev n (disc n i) := by simpa [uev, disc] using ac_vsq n i
noncomputable def act (n : ℕ) (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) : A n →+* A n :=
  fromCoord (bc n false) (bc n true)
    (fun i => if i ∈ s then -(xc n (σ i) * yc n (σ i)) else xc n (σ i))
    (fun i => if i ∈ s then 1 + bc n false * xc n (σ i) else yc n (σ i))
    (actwice n) (by
      intro i
      split_ifs
      · linear_combination -(bc n false * xc n (σ i)) * acinv n (σ i)
      · exact acinv n (σ i))
@[simp] lemma act_b (n : ℕ) (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (c : Bool) :
    act n σ s (bc n c) = bc n c := by cases c <;> simp [act]
@[simp] lemma act_u (n : ℕ) (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (i : Fin n) :
    act n σ s (uc n i) = uc n (σ i) := by
  rw [ac_u, ac_u]
  simp only [map_mul, map_pow, act, fromCoord_x, fromCoord_y]
  split_ifs
  · linear_combination xc n (σ i) ^ 2 * yc n (σ i) * acinv n (σ i)
  · rfl
@[simp] lemma act_v (n : ℕ) (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (i : Fin n) :
    act n σ s (vc n i) = if i ∈ s then -vc n (σ i) else vc n (σ i) := by
  simp only [vc, map_sub, map_mul, map_ofNat, act_b, act_u]
  rw [show act n σ s (xc n i) = _ from fromCoord_x ..]
  split_ifs
  · linear_combination -2 * ac_xy n (σ i)
  · rfl
lemma act_ac (n : ℕ) (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) : (act n σ s).comp (ac n) = ac n := by
  apply base_ext
  intro c
  simp
lemma act_uev (n : ℕ) (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (p : UPoly n) :
    act n σ s (uev n p) = uev n (rename σ p) := by
  have h : (act n σ s).comp (uev n) = (uev n).comp (rename σ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simpa [uev] using DFunLike.congr_fun (act_ac n σ s) r
    · intro i; simp [uev]
  exact DFunLike.congr_fun h p
lemma act_cq (n : ℕ) (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (p : CoordPoly n) :
    act n σ s (cq n p) = cq n (signedEval n σ s p) := by
  let g : CoordVars n → CoordPoly n := fun j => match j with
    | Sum.inl c => coordParam n c
    | Sum.inr (Sum.inl i) => if i ∈ s then -(x n (σ i) * y n (σ i)) else x n (σ i)
    | Sum.inr (Sum.inr i) => if i ∈ s then 1 + coordParam n false * x n (σ i) else y n (σ i)
  let f := eval₂Hom (C : ℤ →+* CoordPoly n) g
  have h : (act n σ s).comp (cq n) = (cq n).comp f := by
    apply hom_int
    intro j
    change act n σ s (cq n (X j)) = cq n (eval₂Hom C g (X j))
    rw [eval₂Hom_X']
    rcases j with (c | i | i)
    · exact act_b n σ s c
    · change act n σ s (xc n i) = cq n (if i ∈ s then -(x n (σ i) * y n (σ i)) else x n (σ i))
      rw [show act n σ s (xc n i) = _ from fromCoord_x ..]
      split_ifs <;> simp only [map_neg, map_mul, xc, yc]
    · change act n σ s (yc n i) = cq n (if i ∈ s then 1 + coordParam n false * x n (σ i) else y n (σ i))
      rw [show act n σ s (yc n i) = _ from fromCoord_y ..]
      split_ifs <;> simp only [map_add, map_mul, map_one, bc, xc, yc]
  exact DFunLike.congr_fun h p

lemma quad_convert {S : Type} [CommRing S] (b t U V : S) (ht : 2 * t = 1)
    (hV : V ^ 2 = U * (4 + b ^ 2 * U)) :
    let X := t * (V + b * U)
    let Y := 1 - b * X + b ^ 2 * U
    (1 + b * X) * Y = 1 ∧ X ^ 2 * Y = U ∧ 2 * X - b * U = V := by
  dsimp
  let X := t * (V + b * U)
  let Y := 1 - b * X + b ^ 2 * U
  change (1 + b * X) * Y = 1 ∧ X ^ 2 * Y = U ∧ 2 * X - b * U = V
  have hv : 2 * X - b * U = V := by dsimp [X]; linear_combination (V + b * U) * ht
  have hx : X ^ 2 = U * (1 + b * X) := by
    linear_combination t ^ 2 * (hV + (2 * X - b * U + V) * hv) -
      (2 * t + 1) * (X ^ 2 - U * (1 + b * X)) * ht
  have hy : (1 + b * X) * Y = 1 := by dsimp [Y]; linear_combination -b ^ 2 * hx
  exact ⟨hy, by rw [hx, mul_assoc, hy, mul_one], hv⟩
noncomputable def quad {S : Type} [CommRing S] (d : S) : Polynomial S := Polynomial.X ^ 2 - Polynomial.C d
lemma quad_monic {S : Type} [CommRing S] (d : S) : (quad d).Monic := by
  nontriviality S
  unfold quad
  apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2)
  rw [Polynomial.degree_X_pow]
  exact Polynomial.degree_C_le.trans_lt (by norm_num)
lemma quad_root {S : Type} [CommRing S] (d : S) :
    AdjoinRoot.root (quad d) ^ 2 = AdjoinRoot.of (quad d) d := by
  apply sub_eq_zero.mp
  have h := AdjoinRoot.mk_self (f := quad d)
  change AdjoinRoot.mk (quad d) (Polynomial.X ^ 2 - Polynomial.C d) = 0 at h
  simpa only [map_sub, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using h
lemma quad_linear {S : Type} [CommRing S] (d a c : S)
    (h : AdjoinRoot.of (quad d) a + AdjoinRoot.of (quad d) c * AdjoinRoot.root (quad d) = 0) : a = 0 ∧ c = 0 := by
  nontriviality S
  let p : Polynomial S := Polynomial.C a + Polynomial.C c * Polynomial.X
  have hp : AdjoinRoot.mk (quad d) p = 0 := by simpa [p] using h
  have hdeg : p.degree < (quad d).degree := by
    have hq : (quad d).degree = 2 := by
      unfold quad
      rw [Polynomial.degree_sub_eq_left_of_degree_lt, Polynomial.degree_X_pow]
      · norm_num
      · rw [Polynomial.degree_X_pow]
        exact Polynomial.degree_C_le.trans_lt (by norm_num)
    rw [hq]
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact Polynomial.degree_C_le.trans_lt (by norm_num)
    · calc
        (Polynomial.C c * Polynomial.X).degree ≤ (Polynomial.C c).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
        _ < 2 := by norm_num
  have hzero := congrArg (AdjoinRoot.modByMonicHom (quad_monic d)) hp
  rw [AdjoinRoot.modByMonicHom_mk, (Polynomial.modByMonic_eq_self_iff (quad_monic d)).2 hdeg, map_zero] at hzero
  exact ⟨by simpa [p, Polynomial.coeff_C_mul_X] using congrArg (fun q : Polynomial S => q.coeff 0) hzero,
    by simpa [p, Polynomial.coeff_C_mul_X] using congrArg (fun q : Polynomial S => q.coeff 1) hzero⟩

abbrev Mask (n : ℕ) := Fin n → Bool
noncomputable def piece {T : Type} [CommRing T] {n : ℕ} (v : Fin n → T) (m : Mask n) : T := ∏ i, if m i then v i else 1
noncomputable def expansion {S T : Type} [CommRing S] [CommRing T] {n : ℕ}
    (f : S →+* T) (v : Fin n → T) (c : Mask n → S) : T := ∑ m, f (c m) * piece v m
lemma tower {S : Type} [CommRing S] (n : ℕ) (d : Fin n → S) :
    ∃ (T : Type) (_hT : CommRing T) (f : S →+* T) (v : Fin n → T),
      (∀ i, v i ^ 2 = f (d i)) ∧ (∀ c : Mask n → S, expansion f v c = 0 → ∀ m, c m = 0) := by
  classical
  induction n with
  | zero =>
    refine ⟨S, inferInstance, RingHom.id S, Fin.elim0, (fun i => Fin.elim0 i), ?_⟩
    intro c hc m
    simp [expansion, piece, Finset.univ_unique] at hc
    convert hc using 2
  | succ n ih =>
    obtain ⟨T, hT, f, v, hsq, hi⟩ := ih (d ∘ Fin.succ)
    let q := quad (f (d 0))
    let g := AdjoinRoot.of q
    refine ⟨AdjoinRoot q, inferInstance, g.comp f, Fin.cons (AdjoinRoot.root q) (g ∘ v), ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [q, g] using quad_root (f (d 0))
      · simp [← map_pow, hsq, Function.comp_def]
    · intro c hc
      let e : Bool × Mask n ≃ Mask (n + 1) := Fin.consEquiv (fun _ => Bool)
      have he (b : Bool) (m : Mask n) : e (b,m) = Fin.cons b m := rfl
      have hsplit : expansion (g.comp f) (Fin.cons (AdjoinRoot.root q) (g ∘ v)) c =
          g (expansion f v (fun m => c (Fin.cons false m))) +
            g (expansion f v (fun m => c (Fin.cons true m))) * AdjoinRoot.root q := by
        rw [add_comm (g (expansion f v _))]
        unfold expansion
        rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, map_sum, map_sum, Finset.sum_mul]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro m hm <;>
          simp [he, piece, Fin.prod_univ_succ, map_mul, map_prod, apply_ite g, mul_comm, mul_assoc]
      rw [hsplit] at hc
      obtain ⟨h₀, h₁⟩ := quad_linear (f (d 0)) _ _ hc
      intro m
      obtain ⟨⟨b, k⟩, rfl⟩ := e.surjective m
      cases b
      · exact hi _ h₀ k
      · exact hi _ h₁ k

section
variable {S T : Type} [CommRing S] [CommRing T] {n : ℕ} (f : S →+* T) (v : Fin n → T)
lemma ex_add (c d : Mask n → S) : expansion f v (c + d) = expansion f v c + expansion f v d := by
  simp only [expansion, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
lemma ex_neg (c : Mask n → S) : expansion f v (-c) = -expansion f v c := by
  simp only [expansion, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
lemma ex_sub (c d : Mask n → S) : expansion f v (c - d) = expansion f v c - expansion f v d := by
  simp [sub_eq_add_neg, ex_add, ex_neg]
noncomputable def spike (m : Mask n) (a : S) : Mask n → S := by classical exact fun k => if k = m then a else 0
lemma ex_spike (m : Mask n) (a : S) : expansion f v (spike m a) = f a * piece v m := by
  classical
  unfold expansion
  rw [Finset.sum_eq_single m]
  · simp [spike]
  · intro k hk hkm; simp [spike, hkm]
  · simp
lemma ex_inj (h : ∀ c : Mask n → S, expansion f v c = 0 → ∀ m, c m = 0) : Function.Injective (expansion f v) := by
  intro c d he
  funext m
  exact sub_eq_zero.mp (h (c - d) (by rw [ex_sub, he, sub_self]) m)
lemma product_piece (d : Fin n → S) (hv : ∀ i, v i ^ 2 = f (d i)) (m k : Mask n) :
    piece v m * piece v k = f (∏ i, if m i && k i then d i else 1) * piece v (fun i => xor (m i) (k i)) := by
  simp only [piece, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have aux (a b : Bool) : ((if a then v i else 1) * (if b then v i else 1)) =
      f (if a && b then d i else 1) * (if xor a b then v i else 1) := by
    cases a <;> cases b <;> simp [← sq, hv]
  exact aux (m i) (k i)
noncomputable def can (d : Fin n → S) (hv : ∀ i, v i ^ 2 = f (d i)) : Subring T where
  carrier := Set.range (expansion f v)
  zero_mem' := ⟨0, by simp [expansion]⟩
  one_mem' := ⟨spike (fun _ => false) 1, by rw [ex_spike]; simp [piece]⟩
  add_mem' := by rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩; exact ⟨c + d, ex_add f v c d⟩
  neg_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨-c, ex_neg f v c⟩
  mul_mem' := by
    classical
    rintro _ _ ⟨c, rfl⟩ ⟨e, rfl⟩
    let w := fun m k => spike (fun i => xor (m i) (k i)) (c m * e k * ∏ i, if m i && k i then d i else 1)
    have hsum : ∀ (t : Finset (Mask n)) (G : Mask n → Mask n → S),
        expansion f v (∑ k ∈ t, G k) = ∑ k ∈ t, expansion f v (G k) := by
      intro t G
      induction t using Finset.induction_on with
      | empty => simp [expansion]
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ex_add, ih]
    refine ⟨∑ m, ∑ k, w m k, ?_⟩
    rw [hsum]
    simp only [hsum, w, ex_spike, map_mul]
    rw [expansion, expansion, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [mul_mul_mul_comm, product_piece f v d hv]
    simp only [map_prod]
    ac_rfl
lemma can_f (d : Fin n → S) (hv : ∀ i, v i ^ 2 = f (d i)) (a : S) : f a ∈ can f v d hv :=
  ⟨spike (fun _ => false) a, by rw [ex_spike]; simp [piece]⟩
lemma can_v (d : Fin n → S) (hv : ∀ i, v i ^ 2 = f (d i)) (i : Fin n) : v i ∈ can f v d hv := by
  refine ⟨spike (fun j => decide (j = i)) 1, ?_⟩
  rw [ex_spike, map_one, one_mul, piece, Finset.prod_eq_single i]
  · simp
  · intro j hj hji; simp [hji]
  · simp
lemma piece_sign (g : T →+* T) (s : Finset (Fin n))
    (hv : ∀ i, g (v i) = if i ∈ s then -v i else v i) (m : Mask n) :
    g (piece v m) = f (∏ i, if i ∈ s ∧ m i = true then -1 else 1) * piece v m := by
  simp only [piece, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  cases m i <;> by_cases hs : i ∈ s <;> simp [hs, hv]
lemma ex_sign (g : T →+* T) (s : Finset (Fin n))
    (hf : ∀ a, g (f a) = f a) (hv : ∀ i, g (v i) = if i ∈ s then -v i else v i) (c : Mask n → S) :
    g (expansion f v c) = expansion f v (fun m => (∏ i, if i ∈ s ∧ m i = true then -1 else 1) * c m) := by
  simp only [expansion, map_sum, map_mul, hf, piece_sign f v g s hv]
  apply Finset.sum_congr rfl
  intro m hm
  ac_rfl
lemma sign_pair (m : Mask n) (i j : Fin n) (hi : m i = true) (hj : m j = false) :
    (∏ k : Fin n, if k ∈ ({i,j} : Finset (Fin n)) ∧ m k = true then (-1 : S) else 1) = -1 := by
  rw [Finset.prod_eq_single i]
  · simp [hi]
  · intro k hk hki; simp [hki]; intro hkj; simp [hkj, hj]
  · simp
lemma ex_pair (h : (fun _ : Fin n => false) ≠ (fun _ => true)) (c : Mask n → S)
    (hc : ∀ m, m ≠ (fun _ => false) → m ≠ (fun _ => true) → c m = 0) :
    expansion f v c = f (c (fun _ => false)) + f (c (fun _ => true)) * ∏ i, v i := by
  classical
  unfold expansion
  rw [← Finset.sum_subset (Finset.subset_univ ({(fun _ => false), (fun _ => true)} : Finset (Mask n)))]
  · rw [Finset.sum_insert (by simpa using h), Finset.sum_singleton]
    simp [piece]
  · intro m hm hn
    have hh : m ≠ (fun _ => false) ∧ m ≠ (fun _ => true) := by simpa using hn
    simp [hc m hh.1 hh.2]
end

set_option maxHeartbeats 2000000 in
lemma coord_indep (n : ℕ) : Function.Injective (expansion (S := UPoly n) (T := A n) (uev n) (vc n)) := by
  apply ex_inj
  obtain ⟨T, hT, f, v, hv, hind⟩ := tower (S := UPoly n) n (disc n)
  let U : Fin n → T := fun i => f (X i)
  let b := f (C (par false))
  let t := f (C (par true))
  have ht : 2 * t = 1 := map_twice (f.comp C) _ twice
  let xs : Fin n → T := fun i => t * (v i + b * U i)
  let ys : Fin n → T := fun i => 1 - b * xs i + b ^ 2 * U i
  have hf4 : f 4 = 4 := map_ofNat f 4
  have hh (i : Fin n) : (1 + b * xs i) * ys i = 1 ∧ xs i ^ 2 * ys i = U i ∧ 2 * xs i - b * U i = v i :=
    quad_convert b t (U i) (v i) ht (by simpa [disc, U, b, hf4] using hv i)
  let F := fromCoord b t xs ys ht (fun i => (hh i).1)
  have Fu (i : Fin n) : F (uc n i) = U i := by
    change fromCoord b t xs ys ht _ (uc n i) = _
    rw [ac_u, map_mul, map_pow, fromCoord_x, fromCoord_y]
    exact (hh i).2.1
  have Fv (i : Fin n) : F (vc n i) = v i := by
    simp only [vc, map_sub, map_mul, map_ofNat, Fu]
    change 2 * fromCoord b t xs ys ht _ (xc n i) - fromCoord b t xs ys ht _ (bc n false) * U i = _
    rw [fromCoord_x, fromCoord_b]
    exact (hh i).2.2
  have Fc : F.comp (ac n) = f.comp C := by
    apply base_ext
    intro c
    change F (ac n (par c)) = f (C (par c))
    rw [ac_par]
    cases c <;> exact fromCoord_b ..
  have Fe : F.comp (uev n) = f := by
    apply MvPolynomial.ringHom_ext
    · intro r; simpa [uev] using DFunLike.congr_fun Fc r
    · intro i; simpa [uev, U] using Fu i
  intro c hc
  apply hind c
  have hm := congrArg F hc
  have Fe' (p : UPoly n) : F (uev n p) = f p := DFunLike.congr_fun Fe p
  simp only [expansion, piece, map_sum, map_mul, map_prod, apply_ite F, map_one, map_zero, Fe', Fv] at hm
  exact hm

lemma general_span {S T : Type} [CommRing S] [CommRing T] (n : ℕ)
    (f : S →+* T) (v : Fin n → T) (d : Fin n → S) (hsq : ∀ i, v i ^ 2 = f (d i))
    (q : CoordPoly n →+* T) (hq : Function.Surjective q) (b t : S) (U : Fin n → S)
    (hpar : ∀ j, q (coordParam n j) = f (if j then t else b))
    (hx : ∀ i, q (x n i) = f t * (v i + f b * f (U i)))
    (hy : ∀ i, q (y n i) = 1 - f b * q (x n i) + f b ^ 2 * f (U i)) (a : T) :
    ∃ c, expansion f v c = a := by
  let K := can f v d hsq
  have hf (a : S) : f a ∈ K := can_f f v d hsq a
  have hv (i : Fin n) : v i ∈ K := can_v f v d hsq i
  have hx' (i : Fin n) : q (x n i) ∈ K := (congrArg (fun w : T => w ∈ K) (hx i)).mpr
    (K.mul_mem (hf t) (K.add_mem (hv i) (K.mul_mem (hf b) (hf (U i)))))
  have hy' (i : Fin n) : q (y n i) ∈ K := (congrArg (fun w : T => w ∈ K) (hy i)).mpr
    (K.add_mem (K.sub_mem K.one_mem (K.mul_mem (hf b) (hx' i))) (K.mul_mem (K.pow_mem (hf b) _) (hf (U i))))
  obtain ⟨p, rfl⟩ := hq a
  exact all_of_vars q K (by
    rintro (j | i | i)
    · exact (congrArg (fun w : T => w ∈ K) (hpar j)).mpr (hf _)
    · exact hx' i
    · exact hy' i) p
lemma coord_span (n : ℕ) (a : A n) : ∃ c, expansion (S := UPoly n) (T := A n) (uev n) (vc n) c = a := by
  refine general_span (S := UPoly n) (T := A n) n (uev n) (vc n) (disc n) (vcsq n)
    (cq n) Ideal.Quotient.mk_surjective (C (par false)) (C (par true)) X ?_ ?_ ?_ a
  · intro j
    cases j <;> simp [uev, bc]
  · intro i
    simpa [uev, xc] using ac_x n i
  · intro i
    simpa [uev, xc, yc] using ac_y n i
lemma masks_ne (n : ℕ) : (fun _ : Fin (n+1) => false) ≠ (fun _ => true) := fun h => Bool.false_ne_true (congrFun h 0)
lemma coord_pair_unique (n : ℕ) {a b c d : UPoly (n+1)}
    (h : uev (n+1) a + uev (n+1) b * Zc (n+1) = uev (n+1) c + uev (n+1) d * Zc (n+1)) : a = c ∧ b = d := by
  classical
  have he (p q : UPoly (n+1)) : expansion (S := UPoly (n+1)) (T := A (n+1)) (uev (n+1)) (vc (n+1))
      (spike (fun _ => false) p + spike (fun _ => true) q) = uev (n+1) p + uev (n+1) q * Zc (n+1) := by
    rw [ex_add, ex_spike, ex_spike]
    simp [piece, Zc]
  rw [← he, ← he] at h
  have hh := coord_indep (n+1) h
  exact ⟨by simpa [spike, masks_ne n] using congrFun hh (fun _ => false),
    by simpa [spike, Ne.symm (masks_ne n)] using congrFun hh (fun _ => true)⟩
lemma act_prod {T : Type} [CommRing T] {n : ℕ} (v : Fin n → T) (g : T →+* T) (σ : Equiv.Perm (Fin n))
    (s : Finset (Fin n)) (hv : ∀ i, g (v i) = if i ∈ s then -v (σ i) else v (σ i)) (hs : Even s.card) :
    g (∏ i, v i) = ∏ i, v i := by
  simp only [map_prod, hv]
  have hsign : (∏ i : Fin n, if i ∈ s then (-1 : T) else 1) = 1 := by
    rw [← Finset.prod_filter]
    rw [show (Finset.univ.filter fun i => i ∈ s) = s by ext i; simp, Finset.prod_const]
    exact hs.neg_one_pow
  calc
    _ = (∏ i : Fin n, if i ∈ s then (-1 : T) else 1) * ∏ i, v (σ i) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      split_ifs <;> simp
    _ = _ := by rw [hsign, one_mul, Equiv.prod_comp σ]
lemma act_Zc (n : ℕ) (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (hs : Even s.card) : act n σ s (Zc n) = Zc n :=
  act_prod (T := A n) (vc n) (act n σ s) σ s (act_v n σ s) hs

set_option maxHeartbeats 2000000 in
lemma fixed_pair (n : ℕ) (p : A (n+1))
    (h : ∀ σ s, Even (Finset.card s) → act (n+1) σ s p = p) :
    ∃ a b : UPoly (n+1), IsSymmetric a ∧ IsSymmetric b ∧ p = uev (n+1) a + uev (n+1) b * Zc (n+1) := by
  classical
  obtain ⟨c, rfl⟩ := coord_span (n+1) p
  have hc (m : Mask (n+1)) (hl : m ≠ (fun _ => false)) (hr : m ≠ (fun _ => true)) : c m = 0 := by
    have ⟨i, hi⟩ : ∃ i, m i = true := by
      by_contra! hh
      exact hl (funext fun k => Bool.eq_false_of_not_eq_true (hh k))
    have ⟨j, hj⟩ : ∃ j, m j = false := by
      by_contra! hh
      exact hr (funext fun k => Bool.eq_true_of_not_eq_false (hh k))
    have hij : i ≠ j := by intro he; subst j; simp [hi] at hj
    let s : Finset (Fin (n+1)) := {i,j}
    have hs : Even s.card := by simp [s, hij]
    have he := h (Equiv.refl _) s hs
    rw [ex_sign (S := UPoly (n+1)) (T := A (n+1)) (uev (n+1)) (vc (n+1)) _ s (by intro a; rw [act_uev]; simp) (by intro k; simp) c] at he
    have he' := congrFun (coord_indep (n+1) he) m
    change (∏ k : Fin (n+1), if k ∈ s ∧ m k = true then (-1 : UPoly (n+1)) else 1) * c m = c m at he'
    have hsign : (∏ k : Fin (n+1), if k ∈ s ∧ m k = true then (-1 : UPoly (n+1)) else 1) = -1 :=
      sign_pair (S := UPoly (n+1)) m i j hi hj
    rw [hsign] at he'
    have ht : (2 : UPoly (n+1)) * C (par true) = 1 := map_twice C _ twice
    linear_combination -(C (par true)) * he' - c m * ht
  have hp := ex_pair (S := UPoly (n+1)) (T := A (n+1)) (uev (n+1)) (vc (n+1)) (masks_ne n) c hc
  change _ = uev (n+1) (c (fun _ => false)) + uev (n+1) (c (fun _ => true)) * Zc (n+1) at hp
  have hsym (σ : Equiv.Perm (Fin (n+1))) := h σ ∅ (by simp)
  simp only [hp, map_add, map_mul, act_uev, act_Zc _ _ _ (by simp : Even (∅ : Finset (Fin (n+1))).card)] at hsym
  exact ⟨_, _, (fun σ => (coord_pair_unique n (hsym σ)).1), (fun σ => (coord_pair_unique n (hsym σ)).2), hp⟩

lemma eval_es {ι B S : Type} [Fintype ι] [CommRing B] [CommRing S] (f : B →+* S) (u : ι → S) (k : ℕ) :
    eval₂Hom f u (esymm ι B k) = ∑ t ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ t, u i := by
  classical
  simp [esymm]
lemma symm_prod {ι S : Type} [Fintype ι] [CommRing S] (u : ι → S) (a b : S) :
    (∏ i, (a + b * u i)) = ∑ k ∈ Finset.range (Fintype.card ι + 1), a ^ (Fintype.card ι - k) * b ^ k * eval u (esymm ι S k) := by
  classical
  simp only [add_comm a, Finset.prod_add]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card ι + 1))
    (fun t ht => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ t)))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (Finset.univ.powerset.filter fun t : Finset ι => t.card = k) = Finset.powersetCard k Finset.univ by
    ext t; simp [Finset.mem_powersetCard]]
  rw [show eval u (esymm ι S k) = _ from eval_es (RingHom.id S) u k, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hc := (Finset.mem_powersetCard.1 ht).2
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_sdiff]
  simp only [Finset.card_univ, Finset.inter_univ, hc]
  ac_rfl
lemma symm_prod_fin {S : Type} [CommRing S] (n : ℕ) (u : Fin n → S) (b : S) :
    (∏ i, (4 + b ^ 2 * u i)) = 4 ^ n + ∑ i : Fin n,
      4 ^ (n - (i.val + 1)) * b ^ (2 * (i.val + 1)) * eval u (esymm (Fin n) S (i.val + 1)) := by
  rw [symm_prod]
  simp only [Fintype.card_fin, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ, Fin.val_zero, Nat.sub_zero,
    mul_zero, pow_zero, mul_one, esymm_zero, map_one, Fin.val_succ, ← pow_mul]
noncomputable def sym (n : ℕ) : UPoly n →+* UPoly n := (aeval fun i : Fin n => esymm (Fin n) R (i.val + 1)).toRingHom
lemma sym_eq (n : ℕ) (p : UPoly n) :
    ((esymmAlgEquiv (Fin n) R (Fintype.card_fin n) p : symmetricSubalgebra (Fin n) R) : UPoly n) = sym n p := by
  rw [esymmAlgEquiv_apply, esymmAlgHom_apply]
  rfl
lemma sym_inj (n : ℕ) : Function.Injective (sym n) := by
  intro a b h
  exact (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).injective (Subtype.ext (by rw [sym_eq, sym_eq, h]))
lemma sym_range (n : ℕ) {p : UPoly n} (h : IsSymmetric p) : ∃ a, sym n a = p := by
  obtain ⟨a, ha⟩ := (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).surjective ⟨p, h⟩
  exact ⟨a, (sym_eq n a).symm.trans (congrArg Subtype.val ha)⟩
lemma sym_fixed (n : ℕ) (p : UPoly n) : IsSymmetric (sym n p) := by
  rw [← sym_eq]
  exact (esymmAlgEquiv (Fin n) R (Fintype.card_fin n) p).2
noncomputable def D (n : ℕ) : UPoly (n+1) := X (Fin.last n) *
  (4 ^ (n+1) + ∑ i : Fin (n+1), 4 ^ ((n+1) - (i.val + 1)) * C (par false) ^ (2 * (i.val + 1)) * X i)
lemma pres_formula {S : Type} [CommRing S] (n : ℕ) (f : PresentationPoly (n+1) →+* S) (g : R →+* S)
    (hg : g (par false) = f (presentationParam (n+1) false)) : f (presentationRelation n) =
      f (presentationVar (n+1) none) ^ 2 - eval₂Hom g (fun i => f (presentationVar (n+1) (some i))) (D n) := by
  have h4 : f 4 = 4 := map_ofNat f 4
  simp [presentationRelation, D, hg, h4]
noncomputable def pEval (n : ℕ) : PresentationPoly n →+* A n :=
  eval₂Hom (Int.castRingHom (A n)) (Sum.elim (bc n) (fun j => match j with
    | none => Zc n
    | some i => uev n (esymm (Fin n) R (i.val+1))))
lemma cq_e (n k : ℕ) : cq n (e n k) = uev n (esymm (Fin n) R k) := by
  rw [e, eval₂_comp_left]
  change eval₂Hom ((cq n).comp C) (uc n) (esymm (Fin n) ℤ k) = _
  rw [eval_es, uev, eval_es]
lemma cq_z (n : ℕ) : cq n (z n) = Zc n := by
  unfold z Zc
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [vc, bc, xc, uc, map_sub, map_mul]
  congr 2
lemma pEval_eq (n : ℕ) (p : PresentationPoly n) : pEval n p = cq n (presentationEval n p) := by
  let g : PresentationVars n → CoordPoly n := fun j => match j with
    | Sum.inl c => coordParam n c
    | Sum.inr none => z n
    | Sum.inr (some i) => e n (i.val + 1)
  let f := eval₂Hom (C : ℤ →+* CoordPoly n) g
  have h : pEval n = (cq n).comp f := by
    apply hom_int
    intro j
    change pEval n (X j) = cq n (eval₂Hom C g (X j))
    rw [eval₂Hom_X', pEval, eval₂Hom_X']
    rcases j with (c | _ | i)
    · rfl
    · exact (cq_z n).symm
    · exact (cq_e n _).symm
  exact DFunLike.congr_fun h p
lemma Z_sq (n : ℕ) : Zc (n+1) ^ 2 = eval₂Hom (ac (n+1))
    (fun i : Fin (n+1) => uev (n+1) (esymm (Fin (n+1)) R (i.val+1))) (D n) := by
  classical
  have he (k : ℕ) : uev (n+1) (esymm (Fin (n+1)) R k) = eval (uc (n+1)) (esymm (Fin (n+1)) (A (n+1)) k) := by
    rw [uev, eval_es]
    exact (eval_es (RingHom.id _) _ _).symm
  have htop : eval (uc (n+1)) (esymm (Fin (n+1)) (A (n+1)) (n+1)) = ∏ i, uc (n+1) i := by
    change eval₂Hom (RingHom.id _) _ _ = _
    rw [eval_es]
    have h : Finset.powersetCard (n+1) (Finset.univ : Finset (Fin (n+1))) = {Finset.univ} := by
      ext s
      simp only [Finset.mem_powersetCard, Finset.mem_singleton]
      exact ⟨fun hs => Finset.eq_of_subset_of_card_le hs.1 (by simp [hs.2]), fun hs => by simp [hs]⟩
    rw [h, Finset.sum_singleton]
  simp only [Zc, ← Finset.prod_pow, ac_vsq, Finset.prod_mul_distrib, D, map_mul, map_add, map_pow, map_sum,
    eval₂Hom_C, eval₂Hom_X', ac_par, map_ofNat, Fin.val_last, he, htop, symm_prod_fin]

abbrev Q (n : ℕ) := PresentationPoly (n+1) ⧸ presentationIdeal n
noncomputable def pq (n : ℕ) : PresentationPoly (n+1) →+* Q n := Ideal.Quotient.mk _
noncomputable def pb (n : ℕ) (c : Bool) := pq n (presentationParam (n+1) c)
noncomputable def pv (n : ℕ) (i : Option (Fin (n+1))) := pq n (presentationVar (n+1) i)
lemma p_twice (n : ℕ) : 2 * pb n true = 1 := quot_twice _ _ (Ideal.subset_span (Set.mem_insert _ _))
noncomputable def pc (n : ℕ) : R →+* Q n := fromBase (pb n false) (pb n true) (p_twice n)
@[simp] lemma pc_par (n : ℕ) (c : Bool) : pc n (par c) = pb n c := by cases c <;> simp [pc]
noncomputable def pev (n : ℕ) : UPoly (n+1) →+* Q n := eval₂Hom (pc n) (fun i => pv n (some i))
lemma pv_sq (n : ℕ) : pv n none ^ 2 = pev n (D n) := by
  apply sub_eq_zero.mp
  have h := (Ideal.Quotient.eq_zero_iff_mem (I := presentationIdeal n)).2
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton (presentationRelation n))))
  change pq n (presentationRelation n) = 0 at h
  rw [pres_formula n (pq n) (pc n) (pc_par n false)] at h
  exact h
noncomputable def pairRing {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (v : T) (d : S)
    (h : v ^ 2 = f d) : Subring T where
  carrier := {p | ∃ a c, p = f a + f c * v}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by rintro _ _ ⟨a,c,rfl⟩ ⟨b,e,rfl⟩; exact ⟨a+b,c+e, by simp only [map_add, add_mul]; ac_rfl⟩
  neg_mem' := by rintro _ ⟨a,c,rfl⟩; exact ⟨-a,-c, by simp [neg_mul, add_comm]⟩
  mul_mem' := by
    rintro _ _ ⟨a,c,rfl⟩ ⟨b,e,rfl⟩
    exact ⟨a*b+c*e*d,a*e+c*b, by simp only [map_add, map_mul]; linear_combination f c * f e * h⟩
lemma pre_span (n : ℕ) (p : Q n) : ∃ a c, p = pev n a + pev n c * pv n none := by
  let K := pairRing (pev n) (pv n none) (D n) (pv_sq n)
  have hf (a : UPoly (n+1)) : pev n a ∈ K := ⟨a, 0, by simp⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  apply all_of_vars (pq n) K _ p
  rintro (c | _ | i)
  · change pb n c ∈ K
    simpa [pev] using hf (C (par c))
  · change pv n none ∈ K
    exact ⟨0, 1, by simp⟩
  · change pv n (some i) ∈ K
    simpa [pev] using hf (X i)
noncomputable def qtoa (n : ℕ) : Q n →+* A (n+1) :=
  Ideal.Quotient.lift (presentationIdeal n) (pEval (n+1)) (span_kill _ (by
    intro p hp
    change pEval (n+1) p = 0
    rcases hp with (rfl | hp)
    · simpa [pEval, presentationParam] using sub_eq_zero.mpr (actwice (n+1))
    · have he : p = presentationRelation n := hp
      subst p
      rw [pres_formula n (pEval (n+1)) (ac (n+1)) (by simp [pEval, presentationParam])]
      simpa [pEval, presentationVar] using sub_eq_zero.mpr (Z_sq n)))
lemma qtoa_pq (n : ℕ) (p : PresentationPoly (n+1)) : qtoa n (pq n p) = pEval (n+1) p := rfl
lemma qtoa_pv (n : ℕ) : qtoa n (pv n none) = Zc (n+1) := by
  change qtoa n (pq n (presentationVar _ _)) = _
  rw [qtoa_pq]; simp [pEval, presentationVar]
lemma qtoa_pev (n : ℕ) (p : UPoly (n+1)) : qtoa n (pev n p) = uev (n+1) (sym (n+1) p) := by
  have hc : (qtoa n).comp (pc n) = ac (n+1) := by
    apply base_ext
    intro c
    simp only [RingHom.comp_apply, pc_par, ac_par]
    change qtoa n (pq n (presentationParam _ _)) = _
    rw [qtoa_pq]; simp [pEval, presentationParam]
  have h : (qtoa n).comp (pev n) = (uev (n+1)).comp (sym (n+1)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simpa [pev, sym, uev] using DFunLike.congr_fun hc r
    · intro i
      simp only [RingHom.comp_apply, pev, eval₂Hom_X', sym, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X]
      change qtoa n (pq n (presentationVar _ _)) = _
      rw [qtoa_pq]; simp [pEval, presentationVar]
  exact DFunLike.congr_fun h p
lemma qtoa_inj (n : ℕ) (p : Q n) (h : qtoa n p = 0) : p = 0 := by
  obtain ⟨a,b,rfl⟩ := pre_span n p
  simp only [map_add, map_mul, qtoa_pev, qtoa_pv] at h
  have hu := coord_pair_unique n (c := 0) (d := 0) (by simpa using h)
  have ha : a = 0 := sym_inj (n+1) (by simpa using hu.1)
  have hb : b = 0 := sym_inj (n+1) (by simpa using hu.2)
  simp [ha,hb]

end WeylAux

open WeylAux

theorem OMA.solution : type_of% @OMA.S_mo_446412.main := by
  intro n
  constructor
  · intro p
    have he (q : PresentationPoly (n+1)) : presentationEval (n+1) q - p ∈ coordIdeal (n+1) ↔
        qtoa n (pq n q) = cq (n+1) p := by
      rw [qtoa_pq, pEval_eq, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.symm
    have hf (σ : Equiv.Perm (Fin (n+1))) (s : Finset (Fin (n+1))) :
        signedEval (n+1) σ s p - p ∈ coordIdeal (n+1) ↔ act (n+1) σ s (cq (n+1) p) = cq (n+1) p := by
      rw [act_cq, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.symm
    constructor
    · intro h
      obtain ⟨a,b,ha,hb,hp⟩ := fixed_pair n (cq (n+1) p) (fun σ s hs => (hf σ s).1 (h σ s hs))
      obtain ⟨a',rfl⟩ := sym_range (n+1) ha
      obtain ⟨b',rfl⟩ := sym_range (n+1) hb
      obtain ⟨q,hq⟩ := Ideal.Quotient.mk_surjective (pev n a' + pev n b' * pv n none)
      refine ⟨q, (he q).2 ?_⟩
      change pq n q = _ at hq
      rw [hq, map_add, map_mul, qtoa_pev, qtoa_pev, qtoa_pv, ← hp]
    · rintro ⟨q,hq⟩ σ s hs
      apply (hf σ s).2
      rw [← (he q).1 hq]
      obtain ⟨a,b,hab⟩ := pre_span n (pq n q)
      rw [hab, map_add, map_mul, qtoa_pev, qtoa_pev, qtoa_pv, map_add, map_mul, act_uev, act_uev,
        act_Zc _ _ _ hs, sym_fixed _ _ σ, sym_fixed _ _ σ]
  · intro q
    have h : qtoa n (pq n q) = cq (n+1) (presentationEval (n+1) q) := (qtoa_pq n q).trans (pEval_eq _ _)
    constructor
    · intro hq
      exact Ideal.Quotient.eq_zero_iff_mem.1 (qtoa_inj n _ (h.trans (Ideal.Quotient.eq_zero_iff_mem.2 hq)))
    · intro hq
      apply Ideal.Quotient.eq_zero_iff_mem.1
      change cq (n+1) (presentationEval (n+1) q) = 0
      rw [← h, show pq n q = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hq, map_zero]
