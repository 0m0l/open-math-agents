import OMAStatements.S_oeis_a134664
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A134664. Direct sums for the official fold, then Fekete's lemma.
-- The numerical interval comes from the target (Defant, Elvey Price and Guttmann).
namespace OMA.R_oeis_a134664_R1
open OMA.S_oeis_a134664 Filter
open scoped Topology Classical
noncomputable section

/-- Closure estimate for pairs of independently sorted blocks. Proved below. -/
def H1 : Prop :=
  ∀ m n, countThreeStackSortable m * countThreeStackSortable n ≤
    countThreeStackSortable (m+n)

/-- Sparse upper certificates. Neither a global majorant nor a prescribed
sequence of good indices is required. -/
def H2 : Prop :=
  ∀ c : ℝ, 9.69963634565 < c → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    (countThreeStackSortable n : ℝ) ≤ c^n

/-- Lower certificates only require individual finite witnesses. -/
def H3 : Prop :=
  ∀ c : ℝ, 0 < c → c < 9.69963634505 → ∃ n : ℕ, 0 < n ∧
    c^n < (countThreeStackSortable n : ℝ)

lemma keepSmall (m : ℕ) (w a b : List ℕ)
    (hw : ∀ x ∈ w, x < m) (hs : ∀ x ∈ a ++ b, x < m) :
    let f := fun (s : List ℕ × List ℕ) (x : ℕ) =>
    (s.1 ++ s.2.takeWhile (fun y => y < x), x :: s.2.dropWhile (fun y => y < x))
    let z := w.foldl f (a,b)
    ∀ x ∈ z.1 ++ z.2, x < m := by
  intro f
  induction w generalizing a b with
  | nil => exact hs
  | cons y w ih =>
    simp only [List.foldl_cons]
    apply ih _ _ (fun x h => hw x (by simp [h]))
    intro x hx
    simp only [List.mem_append,List.mem_cons] at hx
    have back : x ∈ b.takeWhile (fun t => t < y) ∨ x ∈ b.dropWhile (fun t => t < y) →
        x < m := by
      intro h
      rw [← List.mem_append,List.takeWhile_append_dropWhile] at h
      exact hs _ (by simp [h])
    rcases hx with (ha|ht)|(rfl|hd)
    · exact hs _ (by simp [ha])
    · exact back (Or.inl ht)
    · exact hw _ (by simp)
    · exact back (Or.inr hd)

lemma smallSort (m : ℕ) (w : List ℕ) (hw : ∀ x ∈ w, x < m) :
    ∀ x ∈ stackSort w, x < m :=
  keepSmall m w [] [] hw (by simp)

lemma shiftFold (m : ℕ) (p w a b : List ℕ) :
    let f := fun (s : List ℕ × List ℕ) (x : ℕ) =>
    (s.1 ++ s.2.takeWhile (fun y => y < x), x :: s.2.dropWhile (fun y => y < x))
    let g := (m + ·)
    let z := w.foldl f (a,b)
    let z' := (w.map g).foldl f (p ++ a.map g,b.map g)
    z'.1 ++ z'.2 = p ++ (z.1 ++ z.2).map g := by
  intro f g
  induction w generalizing a b with
  | nil => simp
  | cons y w ih =>
    have eq : ((fun t : ℕ => decide (t < g y)) ∘ g) =
        (fun t : ℕ => decide (t < y)) := by
      ext t
      simp [g]
    simp only [List.map_cons,List.foldl_cons,f,List.takeWhile_map,List.dropWhile_map,eq,
      List.append_assoc]
    simpa only [f,List.map_append,List.map_cons,List.append_assoc] using
      ih (a ++ b.takeWhile (fun t => t < y)) (y :: b.dropWhile (fun t => t < y))

lemma sortJoin (m : ℕ) (u v : List ℕ) (hu : ∀ x ∈ u, x < m) :
    stackSort (u ++ v.map (m + ·)) =
      stackSort u ++ (stackSort v).map (m + ·) := by
  let f := fun (s : List ℕ × List ℕ) (x : ℕ) =>
    (s.1 ++ s.2.takeWhile (fun y => y < x), x :: s.2.dropWhile (fun y => y < x))
  let s := u.foldl f ([],[])
  have small : ∀ x ∈ s.1 ++ s.2, x < m := smallSort m u hu
  cases v with
  | nil => simp [stackSort]
  | cons y v =>
    have h : ∀ x ∈ s.2, decide (x < m+y) = true := by
      intro x hx
      have := small x (by simp [hx])
      simp only [decide_eq_true_eq]
      omega
    let z := (v.map (m+·)).foldl f (f s (m+y))
    change ((u ++ (m+y)::v.map (m+·)).foldl f ([],[])).1 ++
      ((u ++ (m+y)::v.map (m+·)).foldl f ([],[])).2 =
      s.1 ++ s.2 ++ (stackSort (y::v)).map (m+·)
    rw [List.foldl_append,List.foldl_cons]
    have eq : f s (m+y) = (s.1 ++ s.2, [m+y]) := by
      simp only [f,List.takeWhile_eq_self_iff.mpr h,List.dropWhile_eq_nil_iff.mpr h]
    change z.1 ++ z.2 = _
    unfold z
    rw [eq]
    simpa only [stackSort,f,List.foldl_cons,List.takeWhile_nil,List.dropWhile_nil,
      List.map_nil,List.append_nil,List.map_cons] using shiftFold m (s.1 ++ s.2) v [] [y]

lemma finBlocks (m n : ℕ) :
    List.finRange (m+n) = (List.finRange m).map (Fin.castAdd n) ++
      (List.finRange n).map (Fin.natAdd m) := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  by_cases h : i < m
  · rw [List.getElem_append_left (by simpa using h)]
    apply Fin.ext
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    apply Fin.ext
    simp
    omega

lemma joinWord {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    asWord (finSumFinEquiv.permCongr (p.sumCongr q)) =
      asWord p ++ (asWord q).map (m + ·) := by
  have L (i : Fin m) :
      (finSumFinEquiv.permCongr (p.sumCongr q)) (Fin.castAdd n i) =
        Fin.castAdd n (p i) := by
    rw [Equiv.permCongr_apply,← finSumFinEquiv_apply_left,Equiv.symm_apply_apply]
    rfl
  have R (j : Fin n) :
      (finSumFinEquiv.permCongr (p.sumCongr q)) (Fin.natAdd m j) =
        Fin.natAdd m (q j) := by
    rw [Equiv.permCongr_apply,← finSumFinEquiv_apply_right,Equiv.symm_apply_apply]
    rfl
  unfold asWord
  rw [finBlocks m n]
  simp only [List.map_append,List.map_map,Function.comp_def,L,R,Fin.val_castAdd,Fin.val_natAdd]

theorem H1_holds : H1 := by
  intro m n
  unfold countThreeStackSortable
  rw [← Set.ncard_prod]
  apply Set.ncard_le_ncard_of_injOn
    (fun t => finSumFinEquiv.permCongr (Equiv.Perm.sumCongr t.1 t.2))
  · rintro ⟨p,q⟩ ⟨hp,hq⟩
    change stackSort (stackSort (stackSort (asWord p))) = List.range m at hp
    change stackSort (stackSort (stackSort (asWord q))) = List.range n at hq
    have h : ∀ x ∈ asWord p, x < m := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact (p i).isLt
    simp only [Set.mem_ofPred_eq,joinWord,sortJoin _ _ _ h,
      sortJoin _ _ _ (smallSort _ _ h),sortJoin _ _ _ (smallSort _ _ (smallSort _ _ h)),
      hp,hq,List.range_add]
  · rintro ⟨p,q⟩ _ ⟨r,s⟩ _ e
    have e' : p.sumCongr q = r.sumCongr s := finSumFinEquiv.permCongr.injective e
    refine Prod.ext ?_ ?_
    · apply Equiv.ext
      intro i
      exact Sum.inl.inj (congrArg (fun g : Equiv.Perm (Fin m ⊕ Fin n) => g (Sum.inl i)) e')
    · apply Equiv.ext
      intro j
      exact Sum.inr.inj (congrArg (fun g : Equiv.Perm (Fin m ⊕ Fin n) => g (Sum.inr j)) e')

lemma positiveCounts (h : H1) (n : ℕ) : 0 < countThreeStackSortable n := by
  have one : 0 < countThreeStackSortable 1 := by
    unfold countThreeStackSortable
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨Equiv.refl _,by rfl⟩
  induction n with
  | zero =>
    unfold countThreeStackSortable
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨Equiv.refl _,by rfl⟩
  | succ n ih => exact lt_of_lt_of_le (Nat.mul_pos ih one) (h n 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a134664.main := by
  intro prod upper lower
  let A (n : ℕ) := (countThreeStackSortable n : ℝ)
  let u (n : ℕ) := -Real.log (A n)
  let U : ℝ := 9.69963634565
  have up : 0 < U := by unfold U; norm_num
  have pos (n : ℕ) : 0 < A n := by unfold A; exact_mod_cast positiveCounts prod n
  have sub : Subadditive u := by
    intro m n
    have h : A m * A n ≤ A (m+n) := by unfold A; exact_mod_cast prod m n
    have t := Real.log_le_log (mul_pos (pos m) (pos n)) h
    rw [Real.log_mul (pos m).ne' (pos n).ne'] at t
    unfold u
    linarith
  have low (n : ℕ) : -Real.log U ≤ u n / n := by
    by_cases hn : n = 0
    · subst n
      simpa using (Real.log_nonneg (show 1 ≤ U by unfold U; norm_num))
    by_contra! bad
    obtain ⟨b,hb,bu⟩ := exists_between bad
    have big : U < Real.exp (-b) := by
      rw [← Real.log_lt_log_iff up (Real.exp_pos _), Real.log_exp]
      linarith
    obtain ⟨N,hN⟩ := eventually_atTop.1 (sub.eventually_div_lt_of_div_lt hn hb)
    obtain ⟨k,hk,cert⟩ := upper _ big (N+1)
    have t := hN k (by omega)
    have kp : 0 < k := by omega
    rw [div_lt_iff₀ (by positivity : 0 < (k:ℝ))] at t
    have e := Real.log_le_log (pos k) (show A k ≤ Real.exp (-b)^k from cert)
    rw [Real.log_pow,Real.log_exp] at e
    unfold u at t
    linarith
  have bounded : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨-Real.log U,?_⟩
    rintro _ ⟨n,rfl⟩
    exact low n
  have t := sub.tendsto_lim bounded
  let μ := Real.exp (-sub.lim)
  have cap : μ ≤ U := by
    have limlow := ge_of_tendsto t (Eventually.of_forall low)
    unfold μ
    rw [← Real.log_le_log_iff (Real.exp_pos _) up,Real.log_exp]
    linarith
  have witness (n : ℕ) (hn : 0 < n) : A n ≤ μ^n := by
    have h := sub.lim_le_div bounded hn.ne'
    rw [le_div_iff₀ (by positivity : 0 < (n:ℝ))] at h
    unfold μ
    rw [← Real.exp_nat_mul,← Real.log_le_log_iff (pos n) (Real.exp_pos _),Real.log_exp]
    unfold u at h
    linarith
  refine ⟨μ,?_,cap,?_⟩
  · by_contra! h
    obtain ⟨n,hn,hc⟩ := lower μ (Real.exp_pos _) h
    exact hc.not_ge (witness n hn)
  · apply (Real.continuous_exp.continuousAt.tendsto.comp t.neg).congr'
    filter_upwards with n
    change Real.exp (-(u n / n)) = (A n) ^ (1/(n:ℝ))
    rw [Real.rpow_def_of_pos (pos n)]
    unfold u
    congr 1
    ring

end
end OMA.R_oeis_a134664_R1
