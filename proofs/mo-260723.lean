import OMAStatements.S_mo_260723
import Mathlib

open MvPolynomial OMA.S_mo_260723

namespace ShiftedProof

noncomputable section

abbrev Pol (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n) K

variable {K : Type} [Field K] {n m : ℕ}

def sh (p : Pol K n) : Pol K n :=
  aeval (fun i : Fin n => X i + C (i : K)) p

def tr (c : K) (p : Pol K n) : Pol K n :=
  aeval (fun i : Fin n => X i + C c) p

lemma unshift (q : Pol K n) : ∃ f : Pol K n, sh f = q := by
  refine ⟨aeval (fun i : Fin n => X i - C (i : K)) q, ?_⟩
  simp only [sh, comp_aeval_apply]; simp

lemma sh_inj : Function.Injective (sh (K := K) (n := n)) := by
  let u : Pol K n →ₐ[K] Pol K n := aeval (fun i : Fin n => X i - C (i : K))
  have hu (p : Pol K n) : u (sh p) = p := by simp only [sh, u, comp_aeval_apply]; simp
  exact Function.LeftInverse.injective (show Function.LeftInverse u sh from hu)

lemma sh_tr (c : K) (p : Pol K n) : sh (tr c p) = tr c (sh p) := by
  simp only [sh, tr, comp_aeval_apply]; simp [add_right_comm]

lemma sl_iff (p : Pol K n) :
    isSlCenter p ↔ (sh p).IsSymmetric ∧ isTranslationInvariant (sh p) := by
  refine and_congr Iff.rfl ⟨fun h c => ?_, fun h c => ?_⟩
  · change tr c (sh p) = sh p
    rw [← sh_tr]
    exact congrArg sh (h c)
  · apply sh_inj
    exact (sh_tr c p).trans (h c)

lemma sym_tr {q : Pol K n} (hq : q.IsSymmetric) (c : K) : (tr c q).IsSymmetric := by
  intro π
  calc
    rename π (tr c q) = tr c (rename π q) := by
      simp only [tr, comp_aeval_apply, aeval_rename]; simp [Function.comp_def]
    _ = _ := congrArg (tr c) (hq π)

lemma sh_spec (a : K) (f : Pol K (n+1)) :
    sh (constSpec n a f) = constSpec n (a - (n : K)) (sh f) := by
  simp only [sh, constSpec, comp_aeval_apply]
  apply congrArg (fun z : Fin (n+1) → Pol K n => aeval z f)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

def elem (K : Type) [Field K] (n : ℕ) : Pol K n →ₐ[K] Pol K n :=
  aeval (fun i : Fin n => esymm (Fin n) K (i.val + 1))

lemma elem_val (p : Pol K n) :
    ((esymmAlgEquiv (Fin n) K (Fintype.card_fin n) p) : Pol K n) = elem K n p :=
  esymmAlgHom_apply p

lemma elem_inj : Function.Injective (elem K n) := by
  intro p q h
  apply (esymmAlgEquiv (Fin n) K (Fintype.card_fin n)).injective
  apply Subtype.ext
  exact (elem_val p).trans (h.trans (elem_val q).symm)

lemma elem_surj {q : Pol K n} (h : q.IsSymmetric) : ∃ p, elem K n p = q := by
  obtain ⟨p,hp⟩ := (esymmAlgEquiv (Fin n) K (Fintype.card_fin n)).surjective ⟨q,h⟩
  exact ⟨p,(elem_val p).symm.trans (congrArg Subtype.val hp)⟩

lemma sym_poly (v : Fin m → Pol K n) (hv : ∀ i, (v i).IsSymmetric) (p : Pol K m) :
    (aeval v p).IsSymmetric := by
  intro π
  simp only [comp_aeval_apply, fun i => hv i π]

lemma zero_esymm (k : ℕ) :
    constSpec n (0 : K) (esymm (Fin (n+1)) K k) = esymm (Fin n) K k := by
  let x : Fin n → Pol K n := X
  have hx : aeval x (esymm (Fin n) K k) = esymm (Fin n) K k := by simp [x]
  rw [← hx, constSpec, map_zero, aeval_esymm_eq_multiset_esymm,
    aeval_esymm_eq_multiset_esymm, Fin.univ_castSuccEmb, Finset.cons_val,
    Multiset.map_cons, Fin.snoc_last, Finset.map_val, Multiset.map_map]
  have he : (Fin.snoc x (0 : Pol K n)) ∘ Fin.castSuccEmb = x := by
    funext j
    change (Fin.snoc x 0 : Fin (n+1) → Pol K n) j.castSucc = x j
    rw [Fin.snoc_castSucc]
  change Multiset.esymm (0 ::ₘ (Finset.univ : Finset (Fin n)).val.map
    (Fin.snoc x 0 ∘ Fin.castSuccEmb)) k = _
  rw [he]
  cases k with
  | zero => simp [Multiset.esymm]
  | succ k =>
    simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add,
      Multiset.sum_add, Multiset.map_map, Function.comp_def, Multiset.prod_cons, zero_mul]
    simp

lemma liftSym (a : K) (g : Pol K n) (hg : isShiftedSymmetric g) :
    ∃ f : Pol K (n+1), isShiftedSymmetric f ∧ constSpec n a f = g := by
  let b := a - (n : K)
  obtain ⟨p,hp⟩ := elem_surj (sym_tr (show (sh g).IsSymmetric from hg) b)
  let v : Fin n → Pol K (n+1) := fun i => esymm (Fin (n+1)) K (i.val+1)
  let r := aeval v p
  have hr : r.IsSymmetric := sym_poly v (fun _ => esymm_isSymmetric _ _ _) p
  have hz : constSpec n 0 r = tr b (sh g) := by
    unfold r
    rw [comp_aeval_apply]
    simp only [v, zero_esymm]
    exact hp
  have ht : constSpec n b (tr (-b) r) = tr (-b) (constSpec n 0 r) := by
    simp only [tr, constSpec, comp_aeval_apply]
    apply congrArg (fun z : Fin (n+1) → Pol K n => aeval z r)
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  obtain ⟨f,hf⟩ := unshift (tr (-b) r)
  refine ⟨f, show (sh f).IsSymmetric from hf.symm ▸ sym_tr hr (-b), sh_inj ?_⟩
  rw [sh_spec, hf, ht, hz]
  simp only [tr, comp_aeval_apply]; simp

lemma eval_subst (x : Fin n → K) (z : Fin m → Pol K n) (p : Pol K m) :
    eval x (aeval z p) = eval (fun i => eval x (z i)) p :=
  comp_aeval_apply z (aeval x) p

lemma eval_tr {p : Pol K n} (hp : isTranslationInvariant p) (x : Fin n → K) (c : K) :
    eval (fun i => x i + c) p = eval x p := by
  have h := congrArg (eval x) (hp c)
  simpa only [eval_subst, map_add, eval_X, eval_C] using h

variable [CharZero K]

lemma constant (a : K) (f : Pol K (n+1)) (hf : isSlCenter f)
    (hg : isSlCenter (constSpec n a f)) : ∃ c : K, f = C c := by
  let q := sh f
  let b := a - (n : K)
  obtain ⟨hs,ht⟩ := (sl_iff f).mp hf
  have hu : isTranslationInvariant (constSpec n b q) := by
    have h := ((sl_iff _).mp hg).2
    rwa [sh_spec] at h
  have drop (x : Fin (n+1) → K) :
      eval x q = eval (x ∘ Fin.castSucc) (constSpec n b q) := by
    let c := b - x (Fin.last n)
    rw [← eval_tr ht x c, ← eval_tr hu (x ∘ Fin.castSucc) c, constSpec, eval_subst]
    apply congrArg (fun z : Fin (n+1) → K => eval z q)
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [c]
  have changeOne (j : Fin (n+1)) (x y : Fin (n+1) → K)
      (h : ∀ i, i ≠ j → x i = y i) : eval x q = eval y q := by
    let π := Equiv.swap j (Fin.last n)
    have perm (z : Fin (n+1) → K) : eval z q = eval (z ∘ π) q :=
      (congrArg (eval z) (hs π).symm).trans (eval_rename π z q)
    rw [perm x, perm y, drop, drop (y ∘ π)]
    have he : x ∘ π ∘ Fin.castSucc = y ∘ π ∘ Fin.castSucc := by
      funext i
      apply h
      intro hi
      have hh := congrArg π hi
      simp only [Function.comp_apply, π, Equiv.swap_apply_self, Equiv.swap_apply_left] at hh
      exact Fin.castSucc_ne_last i hh
    exact congrArg (fun z : Fin n → K => eval z (constSpec n b q)) he
  refine ⟨eval 0 q, sh_inj ?_⟩
  change q = aeval _ (C (eval 0 q))
  rw [aeval_C, algebraMap_eq]
  apply MvPolynomial.funext
  intro x
  rw [eval_C]
  have aux (s : Finset (Fin (n+1))) :
      eval (fun i => if i ∈ s then x i else 0) q = eval 0 q := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      refine Eq.trans (changeOne j _ _ ?_) ih
      intro i hij
      simp [hij]
  simpa using aux Finset.univ

def avg (K : Type) [Field K] (n : ℕ) : Pol K n :=
  C ((n : K)⁻¹) * ∑ i : Fin n, X i

def ctr (K : Type) [Field K] (n : ℕ) : Pol K n →ₐ[K] Pol K n :=
  aeval (fun i : Fin n => X i - avg K n)

lemma mul_avg (hn : 1 ≤ n) : C (n : K) * avg K n = ∑ i : Fin n, X i := by
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [avg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hn', map_one, one_mul]

lemma ctr_one (hn : 1 ≤ n) : ctr K n (esymm (Fin n) K 1) = 0 := by
  rw [esymm_one, map_sum]
  simp only [ctr, aeval_X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← map_natCast (C : K →+* Pol K n), mul_avg hn, sub_self]

omit [CharZero K] in
lemma sym_ctr {q : Pol K n} (hq : q.IsSymmetric) : (ctr K n q).IsSymmetric := by
  intro π
  have hm : rename π (avg K n) = avg K n := by
    rw [avg, map_mul, rename_C, ← esymm_one, esymm_isSymmetric _ _ _ π]
  calc
    rename π (ctr K n q) = ctr K n (rename π q) := by
      simp only [ctr, comp_aeval_apply, aeval_rename, Function.comp_def, map_sub, rename_X, hm]
    _ = _ := congrArg (ctr K n) (hq π)

lemma inv_ctr (hn : 1 ≤ n) (q : Pol K n) : isTranslationInvariant (ctr K n q) := by
  intro c
  let t : Pol K n →ₐ[K] Pol K n := aeval (fun i : Fin n => X i + C c)
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm : t (avg K n) = avg K n + C c := by
    simp only [avg, t, map_mul, aeval_C, algebraMap_eq, map_sum, aeval_X,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_add]
    rw [← map_natCast (C : K →+* Pol K n), ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hn', map_one, one_mul]
  change t (ctr K n q) = ctr K n q
  have tx (i : Fin n) : t (X i) = X i + C c := aeval_X _ _
  simp only [ctr, comp_aeval_apply, map_sub, tx, hm, add_sub_add_right_eq_sub]

lemma ctr_fixed {q : Pol K n} (hq : isTranslationInvariant q) : ctr K n q = q := by
  apply MvPolynomial.funext
  intro x
  rw [ctr, eval_subst]
  simp only [map_sub, eval_X]
  simp only [sub_eq_add_neg]
  exact eval_tr hq x (-(eval x (avg K n)))

omit [CharZero K] in
lemma sh_esymm (n k : ℕ) :
    sh (centeredShiftedEsymm (K := K) n k) = ctr K n (esymm (Fin n) K k) := by
  simp only [sh, centeredShiftedEsymm, comp_aeval_apply, map_sub, map_mul, map_sum,
    aeval_X, aeval_C, algebraMap_eq, add_sub_cancel_right, ctr, avg]

def dropFirst (K : Type) [Field K] (n : ℕ) : Pol K (n+1) →ₐ[K] Pol K n :=
  aeval (Fin.cases (0 : Pol K n) X)

omit [CharZero K] in
lemma sh_basis (p : Pol K n) :
    sh (slBasisMap (n+1) p) = ctr K (n+1) (elem K (n+1) (rename Fin.succ p)) := by
  have h (k : ℕ) := sh_esymm (K := K) (n+1) k
  unfold sh at h ⊢
  simp only [slBasisMap, comp_aeval_apply, h, elem, aeval_rename, Function.comp_def, Fin.val_succ]
  rfl

lemma sh_drop (p : Pol K (n+1)) :
    sh (slBasisMap (n+1) (dropFirst K n p)) = ctr K (n+1) (elem K (n+1) p) := by
  rw [sh_basis]
  simp only [dropFirst, elem, aeval_rename, comp_aeval_apply]
  apply congrArg (fun z : Fin (n+1) → Pol K (n+1) => aeval z p)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cases_zero, map_zero, Fin.val_zero, zero_add, ctr_one (Nat.succ_pos n)]
  · simp

lemma basis_iff (f : Pol K (n+1)) :
    isSlCenter f ↔ ∃ p : Pol K n, slBasisMap (n+1) p = f := by
  rw [sl_iff]
  constructor
  · rintro ⟨hs,ht⟩
    obtain ⟨p,hp⟩ := elem_surj hs
    refine ⟨dropFirst K n p, sh_inj ?_⟩
    rw [sh_drop, hp, ctr_fixed ht]
  · rintro ⟨p,rfl⟩
    rw [sh_basis]
    refine ⟨sym_ctr ?_, inv_ctr (Nat.succ_pos n) _⟩
    rw [← elem_val]
    exact Subtype.property _

omit [CharZero K] in
lemma ctr_dvd (f : Pol K n) (hf : ctr K n f = 0) : esymm (Fin n) K 1 ∣ f := by
  let I : Ideal (Pol K n) := Ideal.span {esymm (Fin n) K 1}
  let φ := Ideal.Quotient.mkₐ K I
  have hm : φ (avg K n) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mul_mem_left
    rw [← esymm_one]
    exact Ideal.subset_span (Set.mem_singleton _)
  have he : φ.comp (ctr K n) = φ := by
    ext i : 1
    simp only [AlgHom.comp_apply, ctr, aeval_X, map_sub, hm, sub_zero]
  have hz : φ f = 0 := by
    calc
      φ f = φ (ctr K n f) := AlgHom.congr_fun he.symm f
      _ = 0 := by rw [hf, map_zero]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz : f ∈ I)

lemma basis_inj : Function.Injective (slBasisMap (K := K) (n+1)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  let f := elem K (n+1) (rename Fin.succ p)
  have hs : f.IsSymmetric := by
    unfold f
    rw [← elem_val]
    exact Subtype.property _
  have hz : ctr K (n+1) f = 0 := by
    unfold f
    rw [← sh_basis, hp]
    exact map_zero (aeval (fun i : Fin (n+1) => (X i : Pol K (n+1)) + C (i : K)))
  let e := esymm (Fin (n+1)) K 1
  have he : elem K (n+1) (X 0) = e := by rw [elem, aeval_X]; rfl
  have hne : e ≠ 0 := by
    rw [← he, ← map_zero (elem K (n+1))]
    exact elem_inj.ne (X_ne_zero _)
  obtain ⟨g,hg⟩ := ctr_dvd f hz
  have hgs : g.IsSymmetric := by
    intro π
    apply mul_left_cancel₀ hne
    calc
      e * rename π g = rename π (e * g) := by
        rw [map_mul, show rename π e = e from esymm_isSymmetric _ _ _ π]
      _ = e * g := by rw [← hg, hs π]
  obtain ⟨r,hr⟩ := elem_surj hgs
  have h : rename Fin.succ p = X (0 : Fin (n+1)) * r := by
    apply elem_inj (n := n+1)
    rw [map_mul, he, hr]
    exact hg
  have h' := congrArg (dropFirst K n) h
  rw [map_mul, dropFirst, aeval_rename] at h'
  simpa [Function.comp_def] using h'

def bar (K : Type) [Field K] (n : ℕ) : Pol K (n+1) →ₐ[K] Pol K n :=
  aeval (Fin.snoc (fun i : Fin n => X i) (avg K n))

lemma index_sum (n : ℕ) : (∑ i : Fin n, (i : K)) = (n : K) * (n - 1 : K) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

lemma sh_bar (hn : 1 ≤ n) (p : Pol K (n+1)) :
    sh (barySpec n p) = bar K n (sh p) := by
  simp only [sh, barySpec, bar, comp_aeval_apply]
  apply congrArg (fun z : Fin (n+1) → Pol K n => aeval z p)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h : (n : K)⁻¹ * (∑ j : Fin n, (j : K)) + ((n+1 : ℕ) : K) / 2 = (n : K) := by
      rw [index_sum, Nat.cast_succ]
      field_simp
      ring
    simp only [Fin.snoc_last, Fin.val_last, map_add, map_mul, aeval_C, algebraMap_eq,
      map_sum, aeval_X, Finset.sum_add_distrib, mul_add, avg]
    rw [add_assoc, ← map_sum C (fun j : Fin n => (j : K)), ← map_mul, ← map_add, h]
  · simp

lemma bar_avg (hn : 1 ≤ n) : bar K n (avg K (n+1)) = avg K n := by
  have hn' : ((n+1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_left_cancel₀ (C_ne_zero.mpr hn' : C ((n+1 : ℕ) : K) ≠ (0 : Pol K n))
  have hc : bar K n (C ((n+1 : ℕ) : K)) = C ((n+1 : ℕ) : K) := aeval_C _ _
  rw [← hc, ← map_mul, mul_avg (Nat.succ_pos n), map_sum, Fin.sum_univ_castSucc, hc]
  simp only [bar, aeval_X, Fin.snoc_last, Fin.snoc_castSucc, Nat.cast_succ, map_add,
    map_one, add_mul, one_mul, mul_avg hn]

lemma bar_ctr (hn : 1 ≤ n) (q : Pol K (n+1)) :
    bar K n (ctr K (n+1) q) = ctr K n (constSpec n 0 q) := by
  rw [ctr, comp_aeval_apply, constSpec, comp_aeval_apply]
  simp only [map_sub, bar_avg hn]
  apply congrArg (fun z : Fin (n+1) → Pol K n => aeval z q)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [bar, ctr]

lemma coherence (hn : 1 ≤ n) (k : ℕ) :
    barySpec n (centeredShiftedEsymm (K := K) (n+1) k) = centeredShiftedEsymm n k := by
  apply sh_inj
  rw [sh_bar hn, sh_esymm, sh_esymm, bar_ctr hn, zero_esymm]

lemma bar_preserves (hn : 1 ≤ n) (f : Pol K (n+1)) (hf : isSlCenter f) :
    isSlCenter (barySpec n f) := by
  obtain ⟨hs,ht⟩ := (sl_iff f).mp hf
  rw [sl_iff, sh_bar hn, ← ctr_fixed ht, bar_ctr hn]
  refine ⟨sym_ctr ?_, inv_ctr hn _⟩
  obtain ⟨p,hp⟩ := elem_surj hs
  rw [← hp, elem, comp_aeval_apply]
  simp only [zero_esymm]
  exact sym_poly _ (fun i => esymm_isSymmetric _ _ _) p

lemma bar_lift (hn : 1 ≤ n) (g : Pol K n) (hg : isSlCenter g) :
    ∃ f : Pol K (n+1), isSlCenter f ∧ barySpec n f = g := by
  obtain ⟨r,hr,he⟩ := liftSym (n : K) g hg.1
  obtain ⟨f,hf⟩ := unshift (ctr K (n+1) (sh r))
  have hz : constSpec n 0 (sh r) = sh g := by
    have h := sh_spec (n : K) r
    rw [he, sub_self] at h
    exact h.symm
  refine ⟨f, ?_, sh_inj ?_⟩
  · rw [sl_iff, hf]
    exact ⟨sym_ctr hr, inv_ctr (Nat.succ_pos n) _⟩
  · rw [sh_bar hn, hf, bar_ctr hn, hz, ctr_fixed ((sl_iff g).mp hg).2]

lemma bar_top (hn : 1 ≤ n) :
    barySpec n (centeredShiftedEsymm (K := K) (n+1) (n+1)) = 0 := by
  rw [coherence hn, centeredShiftedEsymm, esymm,
    Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty, map_zero]

end
end ShiftedProof

open ShiftedProof

theorem OMA.solution : type_of% @OMA.S_mo_260723.main := by
  intro K _ _
  refine ⟨fun _ => liftSym, fun _ => constant, ?_, ?_⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ m => exact ⟨basis_inj, basis_iff⟩
  · intro n hn
    exact ⟨bar_preserves hn, bar_lift hn, fun k _ _ => coherence hn k, bar_top hn⟩
