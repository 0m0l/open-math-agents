import OMAStatements.S_mo_138346
import Mathlib

open OMA.S_mo_138346
namespace Grid
variable {n : ℕ}
abbrev P (n : ℕ) := MvPolynomial (Fin n) ℚ

open MvPolynomial hiding eval coeff finSuccEquiv

noncomputable def hor (g : MPoly n → P n) : List (MPoly n) → P (n+1)
  | [] => 0
  | p :: ps => rename Fin.succ (g p) + X 0 * hor g ps

noncomputable def tr : {n : ℕ} → MPoly n → P n
  | 0, c => C c
  | _+1, ps => hor tr ps

lemma tz : ∀ n, tr (zeroP n) = 0 := by
  intro n
  cases n <;> simp [tr, zeroP, hor]

lemma to1 : ∀ n, tr (oneP n) = 1 := by
  intro n
  induction n with
  | zero => simp [tr, oneP]
  | succ n ih => simp [oneP, tr, hor, ih]

lemma tc (r : ℚ) : ∀ n, tr (constP n r) = C r := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [constP, tr, hor, ih]

lemma tv (i : Fin n) : tr (varP i) = X i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change tr (n := n+1) [zeroP n, oneP n] = _
      simp [tr, hor, tz, to1]
    | succ i =>
      change tr (n := n+1) [varP i] = _
      simp [tr, hor, ih]

lemma ta (p q : MPoly n) : tr (addP p q) = tr p + tr q := by
  induction n with
  | zero => simp [tr, addP]
  | succ n ih =>
    change List (MPoly n) at p q
    simp only [addP, tr]
    induction p generalizing q with
    | nil => simp [addList, hor]
    | cons a p hp =>
      cases q with
      | nil => simp [addList, hor]
      | cons b q => simp only [addList, hor, ih, map_add, hp]; ring

lemma tn (p : MPoly n) : tr (negP p) = -tr p := by
  induction n with
  | zero => simp [tr, negP]
  | succ n ih =>
    change List (MPoly n) at p
    simp only [negP, tr]
    induction p with
    | nil => simp [hor]
    | cons a p hp => simp [hor, ih, hp, add_comm]

lemma ts (p q : MPoly n) : tr (subP p q) = tr p - tr q := by
  rw [subP, ta, tn, sub_eq_add_neg]

lemma tm (p q : MPoly n) : tr (mulP p q) = tr p * tr q := by
  induction n with
  | zero => simp [tr, mulP]
  | succ n ih =>
    change List (MPoly n) at p q
    have ha (u v : List (MPoly n)) :
        hor tr (addList addP u v) = hor tr u + hor tr v := ta (n := n+1) u v
    simp only [mulP, tr]
    induction p with
    | nil => simp [mulList, hor]
    | cons a p hp =>
      have h : hor tr (q.map (mulP a)) = rename Fin.succ (tr a) * hor tr q := by
        clear hp
        induction q with
        | nil => simp [hor]
        | cons b q hq => simp only [List.map_cons, hor, ih, map_mul, hq]; ring
      simp only [mulList, ha, h, hor, tz, map_zero, hp]
      ring

lemma te (p : MPoly n) (x : Fin n → ℚ) : MvPolynomial.eval x (tr p) = eval p x := by
  induction n with
  | zero => simp [tr, eval]
  | succ n ih =>
    change List (MPoly n) at p
    simp only [tr, eval]
    induction p with
    | nil => simp [hor, evalList]
    | cons a p hp => simp [hor, evalList, eval_rename, ih, hp, Function.comp_def]

lemma shift (p : P n) :
    MvPolynomial.finSuccEquiv ℚ n (rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    apply (MvPolynomial.finSuccEquiv ℚ n).symm.injective
    rw [AlgEquiv.symm_apply_apply, rename_C]
    exact (DFunLike.congr_fun (finSuccEquiv_comp_C_eq_C (R := ℚ) n) a).symm
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

lemma cf (p : MPoly n) (d : Fin n →₀ ℕ) :
    MvPolynomial.coeff d (tr p) = coeff p d := by
  induction n with
  | zero =>
    have hd : d = 0 := Subsingleton.elim _ _
    simp [tr, coeff, hd]
  | succ n ih =>
    let e : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => d i.succ)
    have hd : Finsupp.cons (d 0) e = d := by
      ext i
      cases i using Fin.cases <;> simp [e]
    rw [← hd, ← finSuccEquiv_coeff_coeff, coeff, Finsupp.cons_zero]
    change List (MPoly n) at p
    simp only [Finsupp.cons_succ, tr]
    generalize d 0 = k
    induction p generalizing k with
    | nil => simp [hor]
    | cons a p hp =>
      cases k with
      | zero => simp [hor, shift, finSuccEquiv_X_zero, ih]
      | succ k => simp [hor, shift, finSuccEquiv_X_zero, Polynomial.coeff_X_mul, hp]

lemma se (d : Fin n → ℕ) : sumExp d = ∑ i, d i := by
  induction n with
  | zero => simp [sumExp]
  | succ n ih => rw [sumExp, ih, Fin.sum_univ_succ]

lemma ds (d : Fin n →₀ ℕ) : d.sum (fun _ k => k) = sumExp d := by
  rw [se, Finsupp.sum_fintype _ _ (by simp)]

lemma onto (p : P n) : ∃ f : MPoly n, tr f = p := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨_, tc r n⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨_, ta a b⟩
  | mul_X p i hp =>
    obtain ⟨a, rfl⟩ := hp
    exact ⟨mulP a (varP i), by rw [tm, tv]⟩

lemma nv (S : Fin n → List ℚ) (t : Fin n → ℕ) (f : MPoly n)
    (hn : ∀ i, (S i).Nodup) (hs : ∀ i, t i < (S i).length)
    (hd : (tr f).totalDegree ≤ sumExp t) (hc : coeff f t ≠ 0) :
    ∃ a : Fin n → ℚ, (∀ i, a i ∈ S i) ∧ eval f a ≠ 0 := by
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm t
  have h : MvPolynomial.coeff d (tr f) ≠ 0 := by rw [cf]; exact hc
  have he : (tr f).totalDegree = Finsupp.degree d := by
    change (tr f).totalDegree = d.sum (fun _ k => k)
    apply le_antisymm
    · rw [ds]; exact hd
    · exact le_totalDegree (mem_support_iff.mpr h)
  obtain ⟨a, ha, hb⟩ := combinatorial_nullstellensatz_exists_eval_nonzero (tr f) d h he
    (fun i => (S i).toFinset) (by intro i; rw [List.toFinset_card_of_nodup (hn i)]; exact hs i)
  exact ⟨a, fun i => List.mem_toFinset.mp (ha i), by rwa [te] at hb⟩

lemma bound (f : MPoly n) (D : ℕ) (h : HasTotalDeg D f) : (tr f).totalDegree ≤ D := by
  apply Finset.sup_le
  intro d hd
  rw [ds]
  exact le_of_not_gt fun ht => mem_support_iff.mp hd ((cf f d).trans (h d ht))

noncomputable def gen (S : Fin n → List ℚ) (i : Fin n) : P n :=
  ∏ r ∈ (S i).toFinset, (X i - C r)

lemma van (i : Fin n) (l : List ℚ) (hl : l.Nodup) :
    tr (vanishingPoly i l) = ∏ r ∈ l.toFinset, (X i - C r) := by
  induction l with
  | nil => simp [vanishingPoly, to1]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    rw [vanishingPoly, tm, ts, tv, tc, ih hl, List.toFinset_cons,
      Finset.prod_insert (by simpa using ha)]

lemma isum (S : Fin n → List ℚ) (hn : ∀ i, (S i).Nodup) (h : Fin n → MPoly n)
    (k : ℕ) (hk : k ≤ n) :
    tr (idealSum S h k hk) =
      ∑ i : Fin k, tr (h (i.castLE hk)) * gen S (i.castLE hk) := by
  induction k with
  | zero => simp [idealSum, tz]
  | succ k ih =>
    rw [idealSum, ta, tm, ih, van _ _ (hn _), Fin.sum_univ_castSucc]
    rfl

lemma grid (S : Fin n → List ℚ) (f : MPoly n) (hn : ∀ i, (S i).Nodup) :
    (∀ a : Fin n → ℚ, (∀ i, a i ∈ S i) → eval f a = 0) ↔ InGridIdeal S f := by
  have eq (h : Fin n → MPoly n) :
      tr (idealSum S h n le_rfl) = ∑ i, tr (h i) * gen S i := isum S hn h n le_rfl
  constructor
  · intro hf
    suffices ∃ g : Fin n → P n, tr f = ∑ i, g i * gen S i by
      obtain ⟨g, hg⟩ := this
      choose h hh using fun i => onto (g i)
      refine ⟨h, ?_⟩
      have he : tr f = tr (idealSum S h n le_rfl) := by rw [eq]; simp_rw [hh]; exact hg
      intro t
      let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm t
      have ht := congrArg (MvPolynomial.coeff d) he
      rw [cf, cf] at ht
      exact ht
    by_cases hs : ∀ i, (S i).toFinset.Nonempty
    · obtain ⟨g, _, hg⟩ := combinatorial_nullstellensatz_exists_linearCombination
        (fun i => (S i).toFinset) hs (tr f)
        (fun a ha => by rw [te]; exact hf a (fun i => List.mem_toFinset.mp (ha i)))
      refine ⟨g, ?_⟩
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hg
      exact hg
    · push Not at hs
      obtain ⟨i, hi⟩ := hs
      have hi' : (S i).toFinset = ∅ := hi
      exact ⟨fun j => if j = i then tr f else 0, by simp [ite_mul, gen, hi']⟩
  · rintro ⟨h, hh⟩ a ha
    have he : tr f = tr (idealSum S h n le_rfl) := by
      apply MvPolynomial.ext
      intro d
      rw [cf, cf, hh d]
    rw [← te, he, eq, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_mul, gen, map_prod]
    have hz := Finset.prod_eq_zero (s := (S i).toFinset)
      (f := fun r => MvPolynomial.eval a (X i - C r))
      (List.mem_toFinset.mpr (ha i)) (by simp)
    rw [hz, mul_zero]

lemma proper (G : FinGraph n) (c : Fin n → ℚ) :
    eval (graphPoly G) c ≠ 0 ↔ IsProperColoring G c := by
  rw [← te]
  unfold graphPoly IsProperColoring
  induction G.edges with
  | nil => simp [graphPolyList, to1]
  | cons e es ih =>
    rw [graphPolyList, tm, ts, tv, tv, map_mul, map_sub, eval_X, eval_X,
      mul_ne_zero_iff, sub_ne_zero, ih]
    simp

lemma gd (G : FinGraph n) : (tr (graphPoly G)).totalDegree ≤ G.edges.length := by
  unfold graphPoly
  induction G.edges with
  | nil => simp [graphPolyList, to1]
  | cons e es ih =>
    rw [graphPolyList, tm, ts, tv, tv, List.length_cons, Nat.add_comm]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_sub _ _).trans (by simp)) ih)

lemma color (G : FinGraph n) (L : Fin n → List ℚ) (t : Fin n → ℕ)
    (hn : ∀ i, (L i).Nodup) (hs : ∀ i, t i < (L i).length)
    (ht : sumExp t = G.edges.length) (hc : coeff (graphPoly G) t ≠ 0) :
    ∃ c : Fin n → ℚ, (∀ i, c i ∈ L i) ∧ IsProperColoring G c := by
  obtain ⟨c, h, hc'⟩ := nv L t _ hn hs (ht.symm ▸ gd G) hc
  exact ⟨c, h, (proper G c).mp hc'⟩

lemma noc (G : FinGraph n) (S : List ℚ) (hs : S.Nodup) :
    (¬∃ c : Fin n → ℚ, (∀ i, c i ∈ S) ∧ IsProperColoring G c) ↔
      InGridIdeal (fun _ => S) (graphPoly G) := by
  rw [← grid _ _ (fun _ => hs)]
  simp only [← proper, not_exists, not_and, not_not]

lemma kcoeff : coeff (graphPoly graphK3) ![2,1,0] ≠ 0 := by decide +kernel

end Grid

open Grid

theorem OMA.solution : type_of% @OMA.S_mo_138346.main := by
  refine ⟨fun _ => grid, fun _ S t f hn hs hd => nv S t f hn hs (bound f _ hd),
    fun _ G => ⟨proper G, noc G, color G⟩, ?_, ?_, ?_⟩
  · apply (noc graphK3 [0,1] (by decide)).mp
    rintro ⟨c, h, hc⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp [IsProperColoring, graphK3] at hc
    simp at h0 h1 h2
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      rcases h2 with h2 | h2 <;> simp_all
  · rw [← noc graphK3 [0,1,2] (by decide), not_not]
    refine ⟨![0,1,2], ?_, ?_⟩
    · intro i
      fin_cases i <;> decide
    · simp [IsProperColoring, graphK3]
      <;> norm_num
  · intro L hn h0 h1 h2
    apply color graphK3 L ![2,1,0] hn _ (by decide) kcoeff
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
