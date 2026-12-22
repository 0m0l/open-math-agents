import OMAStatements.S_mo_138346
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Equiv

open MvPolynomial

namespace OMA.S_mo_138346

noncomputable section

/-- list of coefficients to a polynomial -/
def w27L {α β : Type} [CommRing β] (f : α → β) : List α → Polynomial β
  | [] => 0
  | p :: ps => Polynomial.C (f p) + Polynomial.X * w27L f ps

def w27toMv : (n : ℕ) → MPoly n → MvPolynomial (Fin n) ℚ
  | 0, c => MvPolynomial.C (c : ℚ)
  | n + 1, ps => (finSuccEquiv ℚ n).symm (w27L (w27toMv n) (ps : List (MPoly n)))

lemma w27L_coeff {α β : Type} [CommRing β] (f : α → β) (l : List α) (j : ℕ) :
    (w27L f l).coeff j = (match l[j]? with | none => 0 | some p => f p) := by
  induction l generalizing j with
  | nil => simp [w27L]
  | cons p ps ih =>
    cases j with
    | zero => simp [w27L, Polynomial.coeff_C]
    | succ j => simp [w27L, Polynomial.coeff_C, ih]

lemma w27L_add {α β : Type} [CommRing β] (f : α → β) (addA : α → α → α)
    (hadd : ∀ a b, f (addA a b) = f a + f b) (ps qs : List α) :
    w27L f (addList addA ps qs) = w27L f ps + w27L f qs := by
  induction ps generalizing qs with
  | nil => simp [addList, w27L]
  | cons p ps ih =>
    cases qs with
    | nil => simp [addList, w27L]
    | cons q qs =>
      simp only [addList, w27L, ih, hadd, map_add]
      ring

lemma w27L_map {α β : Type} [CommRing β] (f : α → β) (g : α → α) (c : β)
    (hg : ∀ a, f (g a) = c * f a) (l : List α) :
    w27L f (l.map g) = Polynomial.C c * w27L f l := by
  induction l with
  | nil => simp [w27L]
  | cons p ps ih =>
    simp only [List.map_cons, w27L, ih, hg, map_mul]
    ring

lemma w27L_mul {α β : Type} [CommRing β] (f : α → β) (z : α) (addA mulA : α → α → α)
    (hz : f z = 0) (hadd : ∀ a b, f (addA a b) = f a + f b)
    (hmul : ∀ a b, f (mulA a b) = f a * f b) (ps qs : List α) :
    w27L f (mulList z addA mulA ps qs) = w27L f ps * w27L f qs := by
  induction ps with
  | nil => simp [mulList, w27L]
  | cons p ps ih =>
    simp only [mulList]
    rw [w27L_add f addA hadd, w27L_map f (mulA p) (f p) (fun a => by rw [hmul])]
    simp only [w27L, ih, hz, map_zero]
    ring

lemma w27toMv_zero : ∀ n, w27toMv n (zeroP n) = 0
  | 0 => by simp [w27toMv, zeroP]
  | n + 1 => by simp [w27toMv, zeroP, w27L]

lemma w27toMv_one : ∀ n, w27toMv n (oneP n) = 1
  | 0 => by simp [w27toMv, oneP]
  | n + 1 => by simp [w27toMv, oneP, w27L, w27toMv_one n]

lemma w27_symm_C (n : ℕ) (q : MvPolynomial (Fin n) ℚ) :
    (finSuccEquiv ℚ n).symm (Polynomial.C q) = rename Fin.succ q := by
  rw [AlgEquiv.symm_apply_eq]
  induction q using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

lemma w27toMv_const : ∀ n r, w27toMv n (constP n r) = C r
  | 0, r => by simp [w27toMv, constP]
  | n + 1, r => by
    simp [w27toMv, constP, w27L, w27toMv_const n r, w27_symm_C]

lemma w27toMv_var : ∀ n (i : Fin n), w27toMv n (varP i) = X i
  | n + 1, ⟨0, _⟩ => by
    simp [w27toMv, varP, w27L, w27toMv_zero, w27toMv_one]
    rw [AlgEquiv.symm_apply_eq, finSuccEquiv_X_zero]
  | n + 1, ⟨k + 1, hk⟩ => by
    simp [w27toMv, varP, w27L, w27toMv_var n, w27_symm_C]

lemma w27toMv_add : ∀ n (p q : MPoly n), w27toMv n (addP p q) = w27toMv n p + w27toMv n q
  | 0, p, q => by simp [w27toMv, addP]
  | n + 1, p, q => by
    simp only [w27toMv, addP]
    rw [w27L_add _ _ (w27toMv_add n), map_add]

lemma w27toMv_neg : ∀ n (p : MPoly n), w27toMv n (negP p) = - w27toMv n p
  | 0, p => by simp [w27toMv, negP]
  | n + 1, p => by
    simp only [w27toMv, negP]
    rw [w27L_map _ _ (-1) (fun a => by rw [w27toMv_neg n]; ring)]
    simp

lemma w27toMv_sub (n : ℕ) (p q : MPoly n) : w27toMv n (subP p q) = w27toMv n p - w27toMv n q := by
  simp [subP, w27toMv_add, w27toMv_neg, sub_eq_add_neg]

lemma w27toMv_mul : ∀ n (p q : MPoly n), w27toMv n (mulP p q) = w27toMv n p * w27toMv n q
  | 0, p, q => by simp [w27toMv, mulP]
  | n + 1, p, q => by
    simp only [w27toMv, mulP]
    rw [w27L_mul _ _ _ _ (w27toMv_zero n) (w27toMv_add n) (w27toMv_mul n), map_mul]

lemma w27_eqv_cons (n : ℕ) (d : Fin (n + 1) → ℕ) :
    Finsupp.equivFunOnFinite.symm d =
      Finsupp.cons (d 0) (Finsupp.equivFunOnFinite.symm (fun i : Fin n => d i.succ)) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

lemma w27toMv_coeff : ∀ n (p : MPoly n) (d : Fin n → ℕ),
    coeff p d = (w27toMv n p).coeff (Finsupp.equivFunOnFinite.symm d)
  | 0, p, d => by
    have : (Finsupp.equivFunOnFinite.symm d : Fin 0 →₀ ℕ) = 0 := Subsingleton.elim _ _
    simp [w27toMv, coeff, this]
  | n + 1, p, d => by
    rw [w27_eqv_cons, ← finSuccEquiv_coeff_coeff]
    simp only [w27toMv, AlgEquiv.apply_symm_apply, w27L_coeff, coeff]
    cases h : (p : List (MPoly n))[d 0]? with
    | none => simp
    | some q => simp [w27toMv_coeff n q]

lemma w27_evalList (n : ℕ) (hev : ∀ (p : MPoly n) a, eval p a = MvPolynomial.eval a (w27toMv n p))
    (l : List (MPoly n)) (x0 : ℚ) (a : Fin n → ℚ) :
    evalList eval l x0 a = Polynomial.eval x0 ((w27L (w27toMv n) l).map (MvPolynomial.eval a)) := by
  induction l with
  | nil => simp [evalList, w27L]
  | cons p ps ih => simp [evalList, w27L, ih, hev]

lemma w27toMv_eval : ∀ n (p : MPoly n) (a : Fin n → ℚ),
    eval p a = MvPolynomial.eval a (w27toMv n p)
  | 0, p, a => by simp [w27toMv, eval]
  | n + 1, p, a => by
    have ha : a = Fin.cons (a 0) (fun i : Fin n => a i.succ) := (Fin.cons_self_tail a).symm
    conv_rhs => rw [ha]
    rw [eval_eq_eval_mv_eval']
    simp only [w27toMv, AlgEquiv.apply_symm_apply, eval]
    rw [w27_evalList n (w27toMv_eval n)]

def w27fromMv : (n : ℕ) → MvPolynomial (Fin n) ℚ → MPoly n
  | 0, p => (p.coeff 0 : ℚ)
  | n + 1, p => ((List.range ((finSuccEquiv ℚ n p).natDegree + 1)).map
      (fun j => w27fromMv n ((finSuccEquiv ℚ n p).coeff j)) : List (MPoly n))

lemma w27toMv_fromMv : ∀ n (p : MvPolynomial (Fin n) ℚ), w27toMv n (w27fromMv n p) = p
  | 0, p => by
    simp only [w27toMv, w27fromMv]
    exact (eq_C_of_isEmpty p).symm
  | n + 1, p => by
    simp only [w27toMv, w27fromMv]
    rw [AlgEquiv.symm_apply_eq]
    ext j : 1
    rw [w27L_coeff]
    simp only [List.getElem?_map, List.getElem?_range]
    by_cases hj : j < (finSuccEquiv ℚ n p).natDegree + 1
    · simp [hj, w27toMv_fromMv n]
    · have hn : (List.range ((finSuccEquiv ℚ n p).natDegree + 1))[j]? = none := by
        rw [List.getElem?_eq_none_iff]; simp; omega
      rw [hn]
      simp only [Option.map_none]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

lemma w27_polyEq_iff (n : ℕ) (p q : MPoly n) : polyEq p q ↔ w27toMv n p = w27toMv n q := by
  constructor
  · intro h
    ext m
    have := h (Finsupp.equivFunOnFinite m)
    rwa [w27toMv_coeff, w27toMv_coeff, Equiv.symm_apply_apply] at this
  · intro h d
    rw [w27toMv_coeff, w27toMv_coeff, h]

lemma w27toMv_vp (n : ℕ) (i : Fin n) : ∀ l : List ℚ,
    w27toMv n (vanishingPoly i l) = (l.map (fun s => X i - C s)).prod
  | [] => by simp [vanishingPoly, w27toMv_one]
  | s :: ss => by
    simp [vanishingPoly, w27toMv_mul, w27toMv_sub, w27toMv_var, w27toMv_const, w27toMv_vp n i ss]

lemma w27toMv_idealSum (n : ℕ) (S : Fin n → List ℚ) (h : Fin n → MPoly n) :
    ∀ (k : ℕ) (hk : k ≤ n), w27toMv n (idealSum S h k hk) =
      ∑ j ∈ Finset.range k, (if hj : j < n then
        w27toMv n (h ⟨j, hj⟩) * w27toMv n (vanishingPoly ⟨j, hj⟩ (S ⟨j, hj⟩)) else 0)
  | 0, _ => by simp [idealSum, w27toMv_zero]
  | k + 1, hk => by
    rw [idealSum, w27toMv_add, w27toMv_idealSum n S h k, Finset.sum_range_succ, dif_pos (show k < n from hk),
      w27toMv_mul]

lemma w27_ideal_iff (n : ℕ) (S : Fin n → List ℚ) (f : MPoly n) :
    InGridIdeal S f ↔ ∃ h : Fin n → MvPolynomial (Fin n) ℚ,
      w27toMv n f = ∑ i, h i * ((S i).map (fun s => X i - C s)).prod := by
  have key : ∀ h : Fin n → MPoly n, w27toMv n (idealSum S h n le_rfl) =
      ∑ i, w27toMv n (h i) * ((S i).map (fun s => X i - C s)).prod := by
    intro h
    rw [w27toMv_idealSum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [dif_pos i.isLt, w27toMv_vp]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨fun i => w27toMv n (h i), ?_⟩
    rw [(w27_polyEq_iff n _ _).1 hh, key]
  · rintro ⟨h, hh⟩
    refine ⟨fun i => w27fromMv n (h i), ?_⟩
    rw [w27_polyEq_iff, key, hh]
    simp only [w27toMv_fromMv]

theorem w27_part1 (n : Nat) (S : Fin n → List Rat) (f : MPoly n) (hS : ∀ i, (S i).Nodup) :
    (∀ a : Fin n → Rat, (∀ i, a i ∈ S i) → eval f a = 0) ↔ InGridIdeal S f := by
  rw [w27_ideal_iff]
  constructor
  · intro hv
    by_cases hne : ∀ i, S i ≠ []
    · obtain ⟨h, -, hh⟩ := combinatorial_nullstellensatz_exists_linearCombination
        (fun i => (S i).toFinset) (fun i => by
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hne i)
          exact ⟨x, List.mem_toFinset.2 hx⟩) (w27toMv n f) (fun x hx => by
          rw [← w27toMv_eval]
          exact hv x (fun i => List.mem_toFinset.1 (hx i)))
      refine ⟨fun i => h i, ?_⟩
      rw [hh, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_eq_mul, List.prod_toFinset _ (hS i)]
    · push_neg at hne
      obtain ⟨i0, hi0⟩ := hne
      refine ⟨fun i => if i = i0 then w27toMv n f else 0, ?_⟩
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hi0,
        List.map_nil, List.prod_nil, mul_one]
  · rintro ⟨h, hh⟩ a ha
    rw [w27toMv_eval, hh, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_mul, map_list_prod]
    apply mul_eq_zero_of_right
    rw [List.prod_eq_zero_iff]
    simp only [List.map_map, List.mem_map, Function.comp_apply, map_sub, eval_X, eval_C]
    exact ⟨a i, ha i, sub_self _⟩

lemma w27_sumExp : ∀ {n : ℕ} (d : Fin n → ℕ), sumExp d = ∑ i, d i
  | 0, d => by simp [sumExp]
  | n + 1, d => by rw [sumExp, w27_sumExp, Fin.sum_univ_succ]

theorem w27_part2 (n : Nat) (S : Fin n → List Rat) (t : Fin n → Nat) (f : MPoly n)
    (hS : ∀ i, (S i).Nodup) (ht : ∀ i, t i < (S i).length) (hdeg : HasTotalDeg (sumExp t) f)
    (hc : coeff f t ≠ 0) : ∃ a : Fin n → Rat, (∀ i, a i ∈ S i) ∧ eval f a ≠ 0 := by
  set T : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm t with hTdef
  have hT : (w27toMv n f).coeff T ≠ 0 := by rwa [← w27toMv_coeff]
  have hTdeg : T.degree = sumExp t := by
    rw [Finsupp.degree_eq_sum, w27_sumExp]; simp [hTdef]
  have htot : (w27toMv n f).totalDegree = T.degree := by
    apply le_antisymm
    · unfold totalDegree
      apply Finset.sup_le
      intro m hm
      rw [hTdeg]
      by_contra hlt
      push_neg at hlt
      apply (mem_support_iff.1 hm)
      have := hdeg (Finsupp.equivFunOnFinite m) (by
        rw [w27_sumExp (Finsupp.equivFunOnFinite m)]
        have h2 : (m.sum fun _ e => e) = ∑ i, m i := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
        rw [h2] at hlt
        simpa using hlt)
      rwa [w27toMv_coeff, Equiv.symm_apply_apply] at this
    · exact le_totalDegree (mem_support_iff.2 hT)
  obtain ⟨a, ha, hne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero (w27toMv n f) T hT htot
    (fun i => (S i).toFinset) (fun i => by
      rw [List.toFinset_card_of_nodup (hS i)]
      simpa [hTdef] using ht i)
  exact ⟨a, fun i => List.mem_toFinset.1 (ha i), by rwa [w27toMv_eval]⟩

lemma w27toMv_graph (n : ℕ) : ∀ l : List (Fin n × Fin n),
    w27toMv n (graphPolyList l) = (l.map (fun e => X e.1 - X e.2)).prod
  | [] => by simp [graphPolyList, w27toMv_one]
  | e :: es => by
    simp [graphPolyList, w27toMv_mul, w27toMv_sub, w27toMv_var, w27toMv_graph n es]

lemma w27_eval_graph (n : ℕ) (G : FinGraph n) (c : Fin n → ℚ) :
    eval (graphPoly G) c ≠ 0 ↔ IsProperColoring G c := by
  rw [w27toMv_eval, graphPoly, w27toMv_graph, map_list_prod, ne_eq, List.prod_eq_zero_iff]
  simp only [List.map_map, List.mem_map, Function.comp_apply, map_sub, eval_X, not_exists,
    not_and, IsProperColoring]
  constructor
  · intro h e he hce
    exact h e he (by rw [hce, sub_self])
  · intro h e he hce
    exact h e he (sub_eq_zero.1 hce)

lemma w27_graph_deg (n : ℕ) (G : FinGraph n) : HasTotalDeg G.edges.length (graphPoly G) := by
  intro d hd
  rw [w27toMv_coeff]
  apply coeff_eq_zero_of_totalDegree_lt
  have h1 : (w27toMv n (graphPoly G)).totalDegree ≤ G.edges.length := by
    rw [graphPoly, w27toMv_graph]
    refine (totalDegree_list_prod _).trans ?_
    rw [List.map_map]
    have : ∀ e : Fin n × Fin n, ((fun e : Fin n × Fin n => X e.1 - X e.2 : _ → MvPolynomial (Fin n) ℚ)
        e).totalDegree ≤ 1 := by
      intro e
      refine (totalDegree_sub _ _).trans ?_
      simp [totalDegree_X]
    calc (G.edges.map (totalDegree ∘ fun e : Fin n × Fin n => (X e.1 - X e.2 :
            MvPolynomial (Fin n) ℚ))).sum ≤ (G.edges.map (fun _ => 1)).sum := by
          apply List.sum_le_sum
          intro e _
          exact this e
      _ = G.edges.length := by simp
  have h2 : ∑ i ∈ (Finsupp.equivFunOnFinite.symm d).support, (Finsupp.equivFunOnFinite.symm d) i
      = sumExp d := by
    rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, w27_sumExp]
    simp
  rw [h2]
  omega

theorem w27_part3 (n : Nat) (G : FinGraph n) :
      (∀ c : Fin n → Rat, eval (graphPoly G) c ≠ 0 ↔ IsProperColoring G c) ∧
      (∀ S : List Rat, S.Nodup →
        ((¬∃ c : Fin n → Rat, (∀ i, c i ∈ S) ∧ IsProperColoring G c) ↔
          InGridIdeal (fun _ => S) (graphPoly G))) ∧
      (∀ (L : Fin n → List Rat) (t : Fin n → Nat),
        (∀ i, (L i).Nodup) →
        (∀ i, t i < (L i).length) →
        sumExp t = G.edges.length →
        coeff (graphPoly G) t ≠ 0 →
        ∃ c : Fin n → Rat, (∀ i, c i ∈ L i) ∧ IsProperColoring G c) := by
  refine ⟨w27_eval_graph n G, ?_, ?_⟩
  · intro S hS
    rw [← w27_part1 n (fun _ => S) (graphPoly G) (fun _ => hS)]
    constructor
    · intro h a ha
      by_contra hne
      exact h ⟨a, ha, (w27_eval_graph n G a).1 hne⟩
    · rintro h ⟨c, hc, hp⟩
      exact (w27_eval_graph n G c).2 hp (h c hc)
  · intro L t hL ht hsum hc
    obtain ⟨a, ha, hne⟩ := w27_part2 n L t (graphPoly G) hL ht (by rw [hsum]; exact w27_graph_deg n G) hc
    exact ⟨a, ha, (w27_eval_graph n G a).1 hne⟩

lemma w27_pick (l : List ℚ) (hl : l.Nodup) (F : List ℚ) (h : F.length < l.length) :
    ∃ x ∈ l, x ∉ F := by
  by_contra hcon
  push_neg at hcon
  have h1 : l.toFinset ⊆ F.toFinset := fun x hx =>
    List.mem_toFinset.2 (hcon x (List.mem_toFinset.1 hx))
  have h2 := Finset.card_le_card h1
  rw [List.toFinset_card_of_nodup hl] at h2
  have h3 := List.toFinset_card_le F
  omega

theorem w27_part4 :
    (InGridIdeal (fun _ : Fin 3 => ([0, 1] : List Rat)) (graphPoly graphK3) ∧
      ¬InGridIdeal (fun _ : Fin 3 => ([0, 1, 2] : List Rat)) (graphPoly graphK3) ∧
      ∀ L : Fin 3 → List Rat,
        (∀ i, (L i).Nodup) →
        3 ≤ (L 0).length → 2 ≤ (L 1).length → 1 ≤ (L 2).length →
        ∃ c : Fin 3 → Rat, (∀ i, c i ∈ L i) ∧ IsProperColoring graphK3 c) := by
  have hP := (w27_part3 3 graphK3).2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [← hP [0, 1] (by decide)]
    rintro ⟨c, hc, hp⟩
    have h01 := hp (0, 1) (by simp [graphK3])
    have h02 := hp (0, 2) (by simp [graphK3])
    have h12 := hp (1, 2) (by simp [graphK3])
    have c0 := hc 0
    have c1 := hc 1
    have c2 := hc 2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at c0 c1 c2
    simp only at h01 h02 h12
    rcases c0 with c0 | c0 <;> rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;>
      simp_all
  · rw [← hP [0, 1, 2] (by decide)]
    intro h
    apply h
    refine ⟨![0, 1, 2], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp
    · intro e he
      simp only [graphK3, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp
  · intro L hL h0 h1 h2
    obtain ⟨c2, hc2, -⟩ := w27_pick (L 2) (hL 2) [] (by simp; omega)
    obtain ⟨c1, hc1, hc1'⟩ := w27_pick (L 1) (hL 1) [c2] (by simp; omega)
    obtain ⟨c0, hc0, hc0'⟩ := w27_pick (L 0) (hL 0) [c1, c2] (by simp; omega)
    refine ⟨![c0, c1, c2], ?_, ?_⟩
    · intro i
      fin_cases i <;> simpa
    · intro e he
      simp only [graphK3, List.mem_cons, List.not_mem_nil, or_false] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc1' hc0'
      rcases he with rfl | rfl | rfl
      · simpa using hc0'.1
      · simpa using hc0'.2
      · simpa using hc1'

end

end OMA.S_mo_138346

theorem OMA.solution : type_of% @OMA.S_mo_138346.main := by
  refine ⟨fun n S f hS => OMA.S_mo_138346.w27_part1 n S f hS,
    fun n S t f hS ht hdeg hc => OMA.S_mo_138346.w27_part2 n S t f hS ht hdeg hc,
    fun n G => OMA.S_mo_138346.w27_part3 n G, OMA.S_mo_138346.w27_part4⟩
