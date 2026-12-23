import OMAReductions.R_mo_198423_R1_H2_R1
-- Credit: @Qwert-ly

/-!
# Two selections in a bipartite incidence network

The initial bound, the scalar elimination of a field, the determinant
lemma and the incidence conversion are from the slot contraction argument
of @Qwert-ly. The normalization and binary capacity argument build on
the desk notes of @yxchen-leo. The passage from multisets to finite
edge types adapts @edjez's balanced proof.

For two selections we sum over the old bits of an edge by their count.
The two-copy argument below encodes paths by their pairs of ends. Gluing
two ends shortens a path, or closes it. The resulting sign inequality
and a deletion induction at one vertex supply all the local comparisons.
-/

namespace TwoSelection

open Finset
open scoped BigOperators Classical

noncomputable section

/-! The initial bound with an arbitrary field. -/

set_option maxHeartbeats 1000000 in
private theorem split_choices {I V : Type} [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] (r : I → V) (m : V → ℕ)
    (f : V → Finset I → ℝ) :
    (∑ A ∈ (univ : Finset (Finset I)) with (∀ v, #{i ∈ A | r i = v} = m v),
      ∏ v, f v (A.filter fun i => r i = v)) =
    ∏ v, ∑ B ∈ (univ.filter fun i => r i = v).powersetCard (m v), f v B := by
  let φ (A : Finset I) (v : V) := A.filter fun i => r i = v
  let F (v : V) := (univ.filter fun i => r i = v).powersetCard (m v)
  rw [Finset.prod_univ_sum (κ := fun _ => Finset I) F f]
  refine Finset.sum_bij (fun A _ => φ A) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro A ha
    apply Fintype.mem_piFinset.mpr
    intro v
    exact mem_powersetCard.mpr ⟨filter_subset_filter _ (subset_univ A),
      (mem_filter.mp ha).2 v⟩
  · intro A _ B _ h
    ext i
    have he := congrArg (fun t : Finset I => i ∈ t) (congrFun h (r i))
    simpa [φ] using Iff.of_eq he
  · intro g hg
    have mem (v : V) : g v ∈ F v := Fintype.mem_piFinset.mp hg v
    let A := univ.biUnion g
    have part (v : V) : φ A v = g v := by
      ext i
      constructor
      · intro h
        obtain ⟨hi, hri⟩ := mem_filter.mp h
        obtain ⟨w, _, hw⟩ := mem_biUnion.mp hi
        have he := (mem_filter.mp ((mem_powersetCard.mp (mem w)).1 hw)).2
        have hwv : w = v := he.symm.trans hri
        simpa only [hwv] using hw
      · intro hi
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨v, mem_univ v, hi⟩,
          (mem_filter.mp ((mem_powersetCard.mp (mem v)).1 hi)).2⟩
    refine ⟨A, mem_filter.mpr ⟨mem_univ _, ?_⟩, funext part⟩
    intro v
    exact (congrArg Finset.card (part v)).trans (mem_powersetCard.mp (mem v)).2

set_option maxHeartbeats 1000000 in
private theorem one_block {I : Type} [DecidableEq I] (M N : ℕ)
    (hm : 0 < M) (hmn : M ≤ N) (U : Finset I) (hu : U.card = N) (z : I → ℝ) :
    (N.choose M : ℝ) * Real.exp ((((N-1).choose (M-1) : ℝ) / (N.choose M : ℝ)) *
        ∑ i ∈ U, z i) ≤
      ∑ A ∈ U.powersetCard M, Real.exp (∑ i ∈ A, z i) := by
  let L := (((N-1).choose (M-1) : ℝ) / (N.choose M : ℝ)) * ∑ i ∈ U, z i
  have count (i : I) (hi : i ∈ U) :
      #((U.powersetCard M).filter fun A => i ∈ A) = (N-1).choose (M-1) := by
    simpa [hu] using card_filter_powersetCard_subset ({i} : Finset I) U M
      (singleton_subset_iff.mpr hi) (by rw [card_singleton]; omega)
  have tot : (∑ A ∈ U.powersetCard M, ∑ i ∈ A, z i) = (N.choose M : ℝ) * L := by
    calc
      _ = ∑ A ∈ U.powersetCard M, ∑ i ∈ U, if i ∈ A then z i else 0 := by
        apply sum_congr rfl
        intro A hA
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hA).1]
      _ = ((N-1).choose (M-1) : ℝ) * ∑ i ∈ U, z i := by
        rw [sum_comm, mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [← sum_filter, sum_const, nsmul_eq_mul, count i hi]
      _ = _ := by
        have hc : (N.choose M : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmn).ne'
        dsimp only [L]
        field_simp
  have lower (A : Finset I) :
      ((∑ i ∈ A, z i) - L + 1) * Real.exp L ≤ Real.exp (∑ i ∈ A, z i) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((∑ i ∈ A, z i) - L))
      (Real.exp_pos L).le
    rwa [← Real.exp_add, sub_add_cancel] at h
  have t := sum_le_sum (s := U.powersetCard M) (fun A _ => lower A)
  rw [← sum_mul, sum_add_distrib, sum_sub_distrib, tot, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, card_powersetCard, hu, sub_self, zero_add, mul_one] at t
  exact t

set_option maxHeartbeats 1000000 in
private theorem initial_side {I V : Type} [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] (M N : ℕ) (hm : 0 < M) (hmn : M ≤ N)
    (r : I → V) (hr : ∀ v, #{i | r i = v} = N) (z : I → ℝ) :
    (N.choose M : ℝ) ^ Fintype.card V *
      Real.exp ((((N-1).choose (M-1) : ℝ) / (N.choose M : ℝ)) * ∑ i, z i) ≤
      ∑ A ∈ (univ : Finset (Finset I)) with (∀ v, #{i ∈ A | r i = v} = M),
        Real.exp (∑ i ∈ A, z i) := by
  let c : ℝ := ((N-1).choose (M-1) : ℝ) / (N.choose M : ℝ)
  let U (v : V) := univ.filter fun i => r i = v
  let f (_ : V) (A : Finset I) := Real.exp (∑ i ∈ A, z i)
  calc
    _ = ∏ v, (N.choose M : ℝ) * Real.exp (c * ∑ i ∈ U v, z i) := by
      rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, ← mul_sum]
      unfold U
      rw [Finset.sum_fiberwise]
    _ ≤ ∏ v, ∑ A ∈ (U v).powersetCard M, f v A :=
      prod_le_prod (fun _ _ => mul_nonneg (by positivity) (Real.exp_pos _).le)
        (fun v _ => one_block M N hm hmn _ (hr v) z)
    _ = _ := by
      rw [← split_choices r (fun _ => M) f]
      apply sum_congr rfl
      intro A _
      unfold f
      rw [← Real.exp_sum, Finset.sum_fiberwise]

set_option maxHeartbeats 1000000 in
private theorem initial_pair {I R S : Type} [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (M N : ℕ) (hm : 0 < M) (hmn : M ≤ N)
    (r : I → R) (s : I → S) (hr : ∀ v, #{i | r i = v} = N)
    (hs : ∀ v, #{i | s i = v} = N) (z : I → ℝ) :
    (N.choose M : ℝ) ^ (Fintype.card R + Fintype.card S) ≤
      ∑ p ∈ (univ : Finset (Finset I × Finset I)) with
        ((∀ v, #{i ∈ p.1 | r i = v} = M) ∧ (∀ v, #{i ∈ p.2 | s i = v} = M)),
          Real.exp ((∑ i ∈ p.1, z i) - ∑ i ∈ p.2, z i) := by
  let A := (univ : Finset (Finset I)).filter fun a => ∀ v, #{i ∈ a | r i = v} = M
  let B := (univ : Finset (Finset I)).filter fun a => ∀ v, #{i ∈ a | s i = v} = M
  have eq : ((univ : Finset (Finset I × Finset I)).filter fun p =>
      (∀ v, #{i ∈ p.1 | r i = v} = M) ∧ (∀ v, #{i ∈ p.2 | s i = v} = M)) =
      A ×ˢ B := by ext p; simp [A, B]
  have h := mul_le_mul (initial_side M N hm hmn r hr z)
    (initial_side M N hm hmn s hs (fun i => -z i))
    (by positivity) (sum_nonneg fun _ _ => (Real.exp_pos _).le)
  rw [eq, sum_product, pow_add]
  simp only [sum_neg_distrib, mul_neg] at h
  rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
    Finset.sum_mul_sum] at h
  refine h.trans_eq ?_
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [← Real.exp_add, sub_eq_add_neg]

/-! Removing a single field. An infimum need not be attained. -/

private theorem eliminate_field (K L B C X Y : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hdet : B*C ≤ X*Y)
    (h : ∀ t : ℝ, K ≤ L + B * Real.exp t + C * Real.exp (-t)) :
    K ≤ L + X + Y := by
  have h' (t : ℝ) (ht : 0 < t) : K ≤ L + B*t + C/t := by
    simpa only [Real.exp_neg, Real.exp_log ht, div_eq_mul_inv] using h (Real.log t)
  by_contra! hbad
  let ε := (K - (L + X + Y)) / 2
  have hp : 0 < ε := by dsimp [ε]; linarith
  rcases hB.eq_or_lt with hb | hb
  · have ht : 0 < (C+1) / ε := by positivity
    have hc : C / ((C+1) / ε) ≤ ε := by
      apply (div_le_iff₀ ht).mpr
      rw [mul_div_cancel₀ _ hp.ne']
      linarith
    have hi := h' _ ht
    rw [← hb, zero_mul] at hi
    dsimp [ε] at *
    linarith
  · have ht : 0 < (X+ε) / B := by positivity
    have hc : C / ((X+ε) / B) ≤ Y := by
      apply (div_le_iff₀ ht).mpr
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hb).mpr
      nlinarith only [hdet, mul_nonneg hp.le hY]
    have hi := h' _ ht
    rw [mul_div_cancel₀ _ hb.ne'] at hi
    dsimp [ε] at *
    linarith

/-! The determinant after forgetting a bit. -/

/-- Two diagonal comparisons and two cross comparisons control the
determinant of the sum. All arguments are allowed to vanish. -/
private theorem merge_minors (a b c d e f g k : ℝ)
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (h0 : b*c ≤ a*d) (h1 : f*g ≤ e*k)
    (h2 : b*g ≤ d*e) (h3 : c*f ≤ d*e) :
    (b+f)*(c+g) ≤ (a+e)*(d+k) := by
  have cross : b*g+c*f ≤ a*k+d*e := by
    rcases (mul_nonneg hd he).eq_or_lt with h | h
    · exact (add_le_add (h2.trans_eq h.symm) h3).trans
        (add_le_add (mul_nonneg ha hk) le_rfl)
    have hm : b*c*(f*g) ≤ a*d*(e*k) := mul_le_mul h0 h1 (mul_nonneg hf hg) (mul_nonneg ha hd)
    have hq := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)
    apply (mul_le_mul_iff_right₀ h).mp
    apply sub_nonneg.mp
    calc
      0 ≤ (d*e-b*g)*(d*e-c*f) + (a*d*(e*k)-b*c*(f*g)) :=
        add_nonneg hq (sub_nonneg.mpr hm)
      _ = d*e*(a*k+d*e) - d*e*(b*g+c*f) := by ring
  calc
    (b+f)*(c+g) = b*c + f*g + (b*g+c*f) := by ring
    _ ≤ a*d + e*k + (a*k+d*e) := add_le_add (add_le_add h0 h1) cross
    _ = _ := by ring

/-! ## Pairings and their ends

A color has been reversed on one side of the bipartition. Thus a vertex
pair and a gluing both require different colors. A constant function
leaves all its arguments unpaired. -/

private abbrev Paint := ℕ → Bool

private def bar (i j : ℕ) (f : Paint → ℝ) (x : Paint) : ℝ :=
  if x i = x j then 0 else f x

private inductive Wind : Finset ℕ → (Paint → ℝ) → Prop
  | weight (s : Finset ℕ) (r : ℝ) (hr : 0 ≤ r) : Wind s (fun _ => r)
  | plus {s : Finset ℕ} {f g : Paint → ℝ} (hf : Wind s f) (hg : Wind s g) :
      Wind s (fun x => f x + g x)
  | bond {s : Finset ℕ} {f : Paint → ℝ} (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s)
      (hij : i ≠ j) (hf : Wind ((s.erase i).erase j) f) : Wind s (bar i j f)

section Wiring

variable {s t : Finset ℕ} {f g : Paint → ℝ}

private theorem Wind.pos (h : Wind s f) (x : Paint) : 0 ≤ f x := by
  induction h with
  | weight _ _ hr => exact hr
  | plus _ _ ih ig => exact add_nonneg ih ig
  | bond i j _ _ _ _ ih =>
    unfold bar
    split
    · exact le_rfl
    · exact ih

private theorem Wind.dep (h : Wind s f) {x y : Paint}
    (he : ∀ i ∈ s, x i = y i) : f x = f y := by
  induction h with
  | weight => rfl
  | plus _ _ ih ig => exact congrArg₂ (· + ·) (ih he) (ig he)
  | bond i j hi hj _ _ ih =>
    have sub := ih fun k hk => he k (mem_of_mem_erase (mem_of_mem_erase hk))
    unfold bar
    rw [he i hi, he j hj, sub]

private theorem Wind.scale (h : Wind s f) (a : ℝ) (ha : 0 ≤ a) :
    Wind s (fun x => a * f x) := by
  induction h with
  | weight s r hr => exact Wind.weight s _ (mul_nonneg ha hr)
  | plus _ _ ih ig => simpa only [mul_add] using Wind.plus ih ig
  | @bond s f i j hi hj hij _ ih =>
    have eq : (fun x => a * bar i j f x) = bar i j (fun x => a * f x) := by
      funext x
      by_cases he : x i = x j <;> simp [bar, he]
    rw [eq]
    exact Wind.bond i j hi hj hij ih

private theorem Wind.pull (h : Wind s f) (u : ℕ → ℕ) :
    ∀ t : Finset ℕ, (∀ i ∈ s, u i ∈ t) →
    (∀ i ∈ s, ∀ j ∈ s, u i = u j → i = j) →
    Wind t (fun x => f (fun i => x (u i))) := by
  induction h with
  | weight _ _ hr => exact fun t _ _ => Wind.weight t _ hr
  | plus _ _ ih ig => exact fun t hm hin => Wind.plus (ih t hm hin) (ig t hm hin)
  | @bond s f i j hi hj hij _ ih =>
    intro t hm hin
    have ne : u i ≠ u j := fun e => hij (hin i hi j hj e)
    refine Wind.bond (f := fun x => f (fun k => x (u k))) (u i) (u j)
      (hm i hi) (hm j hj) ne (ih ((t.erase (u i)).erase (u j)) ?_ ?_)
    · intro k hk
      obtain ⟨kj, hk⟩ := mem_erase.mp hk
      obtain ⟨ki, hk⟩ := mem_erase.mp hk
      exact mem_erase.mpr ⟨fun e => kj (hin k hk j hj e),
        mem_erase.mpr ⟨fun e => ki (hin k hk i hi e), hm k hk⟩⟩
    · intro a ha b hb
      exact hin a (mem_of_mem_erase (mem_of_mem_erase ha))
        b (mem_of_mem_erase (mem_of_mem_erase hb))

private theorem Wind.enlarge (h : Wind s f) (hs : s ⊆ t) : Wind t f :=
  h.pull (fun i => i) t (fun _ hi => hs hi) (fun _ _ _ _ e => e)

private theorem Wind.times (h : Wind s f) (hg : Wind t g) (hd : Disjoint s t) :
    Wind (s ∪ t) (fun x => f x * g x) := by
  induction h with
  | weight _ r hr =>
    exact (hg.scale r hr).enlarge (fun _ hi => mem_union.mpr (Or.inr hi))
  | plus _ _ ih ik =>
    simpa only [add_mul] using Wind.plus (ih hd) (ik hd)
  | @bond s f i j hi hj hij _ ih =>
    have hd' : Disjoint ((s.erase i).erase j) t :=
      disjoint_left.mpr fun _ hk => disjoint_left.mp hd
        (mem_of_mem_erase (mem_of_mem_erase hk))
    have sub : ((s.erase i).erase j) ∪ t ⊆ ((s ∪ t).erase i).erase j := by
      intro k hk
      rcases mem_union.mp hk with hks | hkt
      · obtain ⟨kj,hks⟩ := mem_erase.mp hks
        obtain ⟨ki,hks⟩ := mem_erase.mp hks
        exact mem_erase.mpr ⟨kj,mem_erase.mpr ⟨ki,mem_union.mpr (Or.inl hks)⟩⟩
      · have ki : k ≠ i := fun e => disjoint_left.mp hd (e ▸ hi) hkt
        have kj : k ≠ j := fun e => disjoint_left.mp hd (e ▸ hj) hkt
        exact mem_erase.mpr ⟨kj,mem_erase.mpr ⟨ki,mem_union.mpr (Or.inr hkt)⟩⟩
    have eq : (fun x => bar i j f x * g x) = bar i j (fun x => f x * g x) := by
      funext x
      by_cases he : x i = x j <;> simp [bar, he]
    rw [eq]
    exact Wind.bond i j (mem_union.mpr (Or.inl hi)) (mem_union.mpr (Or.inl hj))
      hij ((ih hd').enlarge sub)

private theorem Wind.compare (h : Wind s f) (i j : ℕ) (hs : s ⊆ {i,j})
    (x y : Paint) (he : x i = x j) : f x ≤ f y := by
  induction h with
  | weight => exact le_rfl
  | plus _ _ ih ik => exact add_le_add (ih hs) (ik hs)
  | bond a b ha hb hab hf _ =>
    have hconst (k) (hk : k ∈ ({i,j} : Finset ℕ)) : x k = x j := by
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact he
      · rfl
    have eq := (hconst a (hs ha)).trans (hconst b (hs hb)).symm
    rw [bar, if_pos eq]
    exact (Wind.bond a b ha hb hab hf).pos y

private def put (x : Paint) (i : ℕ) (b : Bool) : Paint :=
  fun k => if k = i then b else x k

private def dropEnd (i : ℕ) (f : Paint → ℝ) (x : Paint) : ℝ :=
  f (put x i false) + f (put x i true)

private def seam (i j : ℕ) (f : Paint → ℝ) (x : Paint) : ℝ :=
  f (put (put x i false) j true) + f (put (put x i true) j false)

private theorem bar_rev (i j : ℕ) (f : Paint → ℝ) : bar i j f = bar j i f := by
  funext x
  by_cases he : x i = x j
  · simp [bar, he]
  · simp [bar, he, Ne.symm he]

private theorem seam_rev {i j : ℕ} (hne : i ≠ j) (f : Paint → ℝ) :
    seam i j f = seam j i f := by
  have comm (x : Paint) (a b : Bool) :
      put (put x i a) j b = put (put x j b) i a := by
    funext k
    by_cases h : k = i
    · subst k
      simp [put, hne]
    · simp [put, h]
  funext x
  unfold seam
  rw [comm, comm x true false, add_comm]

private theorem drop_bar {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (hf : Wind ((s.erase i).erase j) f) :
    Wind (s.erase i) (dropEnd i (bar i j f)) := by
  have eq : dropEnd i (bar i j f) = f := by
    funext x
    have d (b : Bool) : f (put x i b) = f x := by
      refine hf.dep fun k hk => ?_
      exact if_neg (mem_erase.mp (mem_erase.mp hk).2).1
    unfold dropEnd bar
    rw [d, d]
    cases hx : x j <;> simp [put, hne.symm, hx]
  rw [eq]
  exact hf.enlarge (erase_subset _ _)

private theorem Wind.drop (h : Wind s f) (i : ℕ) : Wind (s.erase i) (dropEnd i f) := by
  induction h with
  | weight _ r hr => exact Wind.weight _ _ (add_nonneg hr hr)
  | @plus s f g _ _ ih ik =>
    have eq : dropEnd i (fun x => f x + g x) =
        fun x => dropEnd i f x + dropEnd i g x := by
      funext x
      unfold dropEnd
      ring
    rw [eq]
    exact Wind.plus ih ik
  | @bond s f a b ha hb hab hf ih =>
    by_cases hai : a = i
    · subst a
      exact drop_bar ha hb hab hf
    by_cases hbi : b = i
    · subst b
      rw [bar_rev]
      exact drop_bar hb ha hab.symm (by rw [erase_right_comm]; exact hf)
    have eq : dropEnd i (bar a b f) = bar a b (dropEnd i f) := by
      funext x
      have da (c : Bool) : put x i c a = x a := if_neg hai
      have db (c : Bool) : put x i c b = x b := if_neg hbi
      by_cases hab' : x a = x b <;> simp [dropEnd, bar, da, db, hab']
    rw [eq]
    refine Wind.bond a b (mem_erase.mpr ⟨hai,ha⟩) (mem_erase.mpr ⟨hbi,hb⟩) hab ?_
    apply ih.enlarge
    intro k hk
    simp only [mem_erase] at hk ⊢
    tauto

/-- If an end is paired, gluing transports its partner to the other
argument. If those arguments were partners, both colors are possible. -/
private theorem seam_bar {i j k : ℕ} (hi : i ∈ s) (hk : k ∈ s)
    (hik : i ≠ k) (hij : i ≠ j) (hf : Wind ((s.erase i).erase k) f) :
    Wind ((s.erase i).erase j) (seam i j (bar i k f)) := by
  by_cases hkj : k = j
  · subst k
    have eq : seam i j (bar i j f) = fun x => f x + f x := by
      funext x
      have hd (a b : Bool) : f (put (put x i a) j b) = f x := by
        refine hf.dep fun l hl => ?_
        obtain ⟨lj,hl⟩ := mem_erase.mp hl
        have li := (mem_erase.mp hl).1
        simp [put, lj, li]
      unfold seam bar
      rw [hd, hd]
      simp [put, hij]
    rw [eq]
    exact Wind.plus hf hf
  let u (l : ℕ) := if l = j then k else l
  have hm (l) (hl : l ∈ (s.erase i).erase k) : u l ∈ (s.erase i).erase j := by
    obtain ⟨_,hl⟩ := mem_erase.mp hl
    by_cases h : l = j
    · simp only [u, if_pos h]
      exact mem_erase.mpr ⟨hkj,mem_erase.mpr ⟨hik.symm,hk⟩⟩
    · simp only [u, if_neg h]
      exact mem_erase.mpr ⟨h,hl⟩
  have hin (l) (hl : l ∈ (s.erase i).erase k)
      (m) (hm' : m ∈ (s.erase i).erase k) (e : u l = u m) : l = m := by
    have lk := (mem_erase.mp hl).1
    have mk := (mem_erase.mp hm').1
    by_cases lj : l = j
    · by_cases mj : m = j
      · exact lj.trans mj.symm
      · have bad : k = m := by simpa only [u, if_pos lj, if_neg mj] using e
        exact (mk bad.symm).elim
    · by_cases mj : m = j
      · have bad : l = k := by simpa only [u, if_neg lj, if_pos mj] using e
        exact (lk bad).elim
      · simpa only [u, if_neg lj, if_neg mj] using e
  have eq : seam i j (bar i k f) = fun x => f (fun l => x (u l)) := by
    funext x
    have hd (a b : Bool) (hb : x k = b) :
        f (put (put x i a) j b) = f (fun l => x (u l)) := by
      refine hf.dep fun l hl => ?_
      have li := (mem_erase.mp (mem_erase.mp hl).2).1
      by_cases lj : l = j <;> simp [put, li, lj, u, hb]
    have vi (a b : Bool) : put (put x i a) j b i = a := by simp [put, hij]
    have vk (a b : Bool) : put (put x i a) j b k = x k := by simp [put, hkj, hik.symm]
    unfold seam bar
    simp only [vi, vk]
    cases hx : x k
    · simpa using hd true false hx
    · simpa using hd false true hx
  rw [eq]
  exact hf.pull u ((s.erase i).erase j) hm hin

private theorem Wind.glue (h : Wind s f) (i j : ℕ) (hne : i ≠ j) :
    Wind ((s.erase i).erase j) (seam i j f) := by
  induction h with
  | weight _ r hr => exact Wind.weight _ _ (add_nonneg hr hr)
  | @plus s f g _ _ ih ik =>
    have eq : seam i j (fun x => f x + g x) =
        fun x => seam i j f x + seam i j g x := by
      funext x
      unfold seam
      ring
    rw [eq]
    exact Wind.plus ih ik
  | @bond s f a b ha hb hab hf ih =>
    have hf' : Wind ((s.erase b).erase a) f := by rw [erase_right_comm]; exact hf
    by_cases hai : a = i
    · subst a
      exact seam_bar ha hb hab hne hf
    by_cases hbi : b = i
    · subst b
      rw [bar_rev]
      exact seam_bar hb ha hab.symm hne hf'
    by_cases haj : a = j
    · subst a
      rw [seam_rev hne, erase_right_comm]
      exact seam_bar ha hb hab hne.symm hf
    by_cases hbj : b = j
    · subst b
      rw [seam_rev hne, erase_right_comm, bar_rev]
      exact seam_bar hb ha hab.symm hne.symm hf'
    have eq : seam i j (bar a b f) = bar a b (seam i j f) := by
      funext x
      have da (c d : Bool) : put (put x i c) j d a = x a := by simp [put, hai, haj]
      have db (c d : Bool) : put (put x i c) j d b = x b := by simp [put, hbi, hbj]
      by_cases hab' : x a = x b <;> simp [seam, bar, da, db, hab']
    rw [eq]
    refine Wind.bond a b (by simp [mem_erase, hai, haj, ha])
      (by simp [mem_erase, hbi, hbj, hb]) hab ?_
    apply ih.enlarge
    intro k hk
    simp only [mem_erase] at hk ⊢
    tauto

end Wiring

/-! ## The three count weights of one edge -/

private def w0 (N c : ℕ) : ℝ := (N.choose 2 : ℝ) / ((N-c).choose 2 : ℝ)
private def w1 (N c : ℕ) : ℝ := (N.choose 2 : ℝ) * c / ((N-c : ℕ) : ℝ)
private def w2 (N c : ℕ) : ℝ := (N.choose 2 : ℝ) * (c.choose 2 : ℝ)

private theorem w0_nn (N c : ℕ) : 0 ≤ w0 N c := by unfold w0; positivity
private theorem w1_nn (N c : ℕ) : 0 ≤ w1 N c := by unfold w1; positivity
private theorem w2_nn (N c : ℕ) : 0 ≤ w2 N c := by unfold w2; positivity

private def rate (n : ℕ) : ℝ := ((n : ℝ) - 1) / n
private def ratio (N c : ℕ) : ℝ := rate c / rate (N-c)
private def liftWt (N c : ℕ) : ℝ := Real.sqrt (2 * ratio N c)

private theorem rate_nn (n : ℕ) : 0 ≤ rate n := by
  by_cases h : n = 0
  · simp [rate, h]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  unfold rate
  exact div_nonneg (sub_nonneg.mpr hn) (by positivity)

private theorem rate_mono {a b : ℕ} (hab : a ≤ b) : rate a ≤ rate b := by
  by_cases h : a = 0
  · simpa [rate, h] using rate_nn b
  have ha : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  unfold rate
  apply (div_le_div_iff₀ ha hb).mpr
  rw [sub_mul, sub_mul, one_mul, one_mul, mul_comm (a : ℝ) (b : ℝ)]
  linarith only [show (a : ℝ) ≤ b by exact_mod_cast hab]

private theorem ratio_nn (N c : ℕ) : 0 ≤ ratio N c :=
  div_nonneg (rate_nn _) (rate_nn _)

private theorem ratio_cancel (N c : ℕ) : ratio N c * rate (N-c) ≤ rate c := by
  by_cases h : rate (N-c) = 0
  · rw [h, mul_zero]
    exact rate_nn _
  exact le_of_eq (div_mul_cancel₀ _ h)

private theorem ratio_le (N c : ℕ) : ratio N c ≤ 2 := by
  by_cases hn : 2 ≤ N-c
  · have hh : 1/2 ≤ rate (N-c) := by
      calc
        (1 : ℝ) / 2 = rate 2 := by norm_num [rate]
        _ ≤ _ := rate_mono hn
    have hu : rate c ≤ 1 := by
      by_cases hc : c = 0
      · simp [hc, rate]
      have hp : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
      unfold rate
      apply (div_le_iff₀ hp).mpr
      linarith
    exact (div_le_iff₀ (by linarith : 0 < rate (N-c))).mpr (by linarith)
  rcases (show N-c = 0 ∨ N-c = 1 by omega) with h | h <;> norm_num [ratio, h, rate]

private theorem ratio_pair {N a b : ℕ} (hab : a + b ≤ N) :
    ratio N a * ratio N b ≤ 1 := by
  unfold ratio
  rw [div_mul_div_comm]
  rcases (mul_nonneg (rate_nn (N-a)) (rate_nn (N-b))).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact zero_le_one
  apply (div_le_iff₀ h).mpr
  rw [one_mul, mul_comm (rate a)]
  exact mul_le_mul (rate_mono (by omega)) (rate_mono (by omega)) (rate_nn _) (rate_nn _)

private theorem lift_nn (N c : ℕ) : 0 ≤ liftWt N c := Real.sqrt_nonneg _

private theorem lift_sq (N c : ℕ) : liftWt N c ^ 2 = 2 * ratio N c :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (ratio_nn _ _))

private theorem lift_le (N c : ℕ) : liftWt N c ≤ 2 := by
  nlinarith only [lift_sq N c, ratio_le N c, sq_nonneg (liftWt N c - 2)]

private theorem lift_pair {N a b : ℕ} (h : a + b ≤ N) :
    liftWt N a * liftWt N b ≤ 2 := by
  have hh : (liftWt N a * liftWt N b) ^ 2 ≤ 4 := by
    rw [mul_pow, lift_sq, lift_sq]
    calc
      _ = 4 * (ratio N a * ratio N b) := by ring
      _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left (ratio_pair h) (by norm_num)
      _ = _ := by ring
  nlinarith only [hh, sq_nonneg (liftWt N a * liftWt N b - 2)]

set_option maxHeartbeats 550000 in
private theorem edge_ratio (N c : ℕ) :
    w0 N c * w2 N c = ratio N c * (w1 N c)^2 := by
  unfold w0 w1 w2 ratio rate
  rw [Nat.cast_choose_two ℝ c, Nat.cast_choose_two ℝ (N-c)]
  by_cases hc : c = 0
  · simp [hc]
  by_cases hd : 2 ≤ N-c
  · have h1 : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    have h2 : (2 : ℝ) ≤ ((N-c : ℕ) : ℝ) := by exact_mod_cast hd
    have h3 : ((N-c : ℕ) : ℝ) ≠ 0 := by linarith
    have h4 : ((N-c : ℕ) : ℝ) - 1 ≠ 0 := by linarith
    field_simp <;> ring
  rcases (show N-c = 0 ∨ N-c = 1 by omega) with h | h <;> simp [h]

/-! ## The local expansion at a vertex -/

private def hits (s : Finset ℕ) (x : Paint) (b : Bool) : ℕ :=
  ∑ i ∈ s, if x i = b then 1 else 0

private def factor (i j : ℕ) (a : ℝ) (x : Paint) : ℝ :=
  if x i = x j then a else 1

private theorem hits_total (s : Finset ℕ) (x : Paint) (b : Bool) :
    hits s x b + hits s x (!b) = s.card := by
  unfold hits
  rw [← sum_add_distrib, card_eq_sum_ones]
  apply sum_congr rfl
  intro i _
  cases b <;> cases hx : x i <;> simp

private theorem hits_same {x y : Paint} {s : Finset ℕ} (h : ∀ i ∈ s, x i = y i)
    (b : Bool) : hits s x b = hits s y b := by
  exact sum_congr rfl fun i hi => by rw [h i hi]

private theorem two_names {s : Finset ℕ} (hs : s.card = 2) {i j : ℕ}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) : s = {i,j} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset hi (singleton_subset_iff.mpr hj)
  · exact le_of_eq (hs.trans (card_pair_eq_two_iff.mpr hne).symm)

private theorem four_names {s : Finset ℕ} (hs : s.card = 4) {i j : ℕ}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    ∃ k l, s = {i,j,k,l} ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  have hc : ((s.erase i).erase j).card = 2 := by
    rw [card_erase_of_mem hj', card_erase_of_mem hi, hs]
  obtain ⟨k,l,hkl,he⟩ := card_eq_two.mp hc
  have hk : k ∈ (s.erase i).erase j := by rw [he]; simp
  have hl : l ∈ (s.erase i).erase j := by rw [he]; simp
  simp only [mem_erase] at hk hl
  refine ⟨k,l,?_,hkl,hk.2.1.symm,hl.2.1.symm,hk.1.symm,hl.1.symm⟩
  rw [← he, insert_erase hj', insert_erase hi]

/-- The budget B is the capacity already removed from this vertex.
With four ends the weight is only required on balanced colorings. -/
private structure Fit (N B : ℕ) (s : Finset ℕ) (W : Paint → ℝ) : Prop where
  dep : ∀ x y : Paint, (∀ i ∈ s, x i = y i) → W x = W y
  small : s.card ≤ 3 → W = (fun _ => 1) ∨
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ c ≤ B, W = factor i j (liftWt N c)
  four : s.card = 4 → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2 ∧ ∀ x, hits s x true = 2 → W x = factor i j a x

section Local

variable {N B : ℕ} {s : Finset ℕ} {W : Paint → ℝ}

private theorem Fit.empty (N B : ℕ) : Fit N B ∅ (fun _ => 1) := by
  exact ⟨fun _ _ _ => rfl, fun _ => Or.inl rfl, by simp⟩

private theorem Fit.single (h : Fit N B s W) (i : ℕ) (hi : i ∉ s) :
    Fit N (B+1) (insert i s) W := by
  refine ⟨fun x y e => h.dep x y (fun _ hk => e _ (mem_insert_of_mem hk)), ?_, ?_⟩
  · intro hc
    rw [card_insert_of_notMem hi] at hc
    rcases h.small (by omega) with one | ⟨a,ha,b,hb,ne,c,hc',eq⟩
    · exact Or.inl one
    · exact Or.inr ⟨a,mem_insert_of_mem ha,b,mem_insert_of_mem hb,ne,c,by omega,eq⟩
  · intro hc
    rw [card_insert_of_notMem hi] at hc
    rcases h.small (by omega) with one | ⟨a,ha,b,hb,ne,c,_,eq⟩
    · obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < s.card by omega)
      refine ⟨a,mem_insert_of_mem ha,b,mem_insert_of_mem hb,ne,1,by norm_num,
        by norm_num,fun x _ => ?_⟩
      simp [one, factor]
    · exact ⟨a,mem_insert_of_mem ha,b,mem_insert_of_mem hb,ne,liftWt N c,
        lift_nn _ _,lift_le _ _,fun _ _ => congrFun eq _⟩

private theorem paired_colors (i j a b : ℕ) (hi : i ∉ ({a,b} : Finset ℕ))
    (hj : j ∉ ({a,b} : Finset ℕ)) (hne : i ≠ j) (hab : a ≠ b)
    (x : Paint) (hx : hits {i,j,a,b} x true = 2) : x a = x b ↔ x i = x j := by
  have fi : i ∉ insert j ({a,b} : Finset ℕ) := fun h => (mem_insert.mp h).elim hne hi
  unfold hits at hx
  rw [sum_insert fi, sum_insert hj, sum_insert (by simpa using hab : a ∉ ({b} : Finset ℕ)),
      sum_singleton] at hx
  cases hi' : x i <;> cases hj' : x j <;> cases ha : x a <;> cases hb : x b <;>
    simp [hi', hj', ha, hb] at hx ⊢

private theorem Fit.double (h : Fit N B s W) (c i j : ℕ) (hcap : B+c ≤ N)
    (hi : i ∉ s) (hj : j ∉ s) (hne : i ≠ j) :
    Fit N (B+c) (insert i (insert j s))
      (fun x => factor i j (liftWt N c) x * W x) := by
  have hi' : i ∉ insert j s := by simp [hne, hi]
  have mi : i ∈ insert i (insert j s) := mem_insert_self _ _
  have mj : j ∈ insert i (insert j s) := mem_insert_of_mem (mem_insert_self _ _)
  refine ⟨?_,?_,?_⟩
  · intro x y e
    have d := h.dep x y fun k hk => e k (mem_insert_of_mem (mem_insert_of_mem hk))
    simp only [factor, e i mi, e j mj, d]
  · intro hs
    rw [card_insert_of_notMem hi', card_insert_of_notMem hj] at hs
    rcases h.small (by omega) with one | ⟨a,ha,b,hb,ne,_⟩
    · refine Or.inr ⟨i,mi,j,mj,hne,c,by omega,?_⟩
      funext x
      simp only [one, mul_one]
    · have hc : 1 < s.card := one_lt_card.mpr ⟨a,ha,b,hb,ne⟩
      omega
  · intro hs
    rw [card_insert_of_notMem hi', card_insert_of_notMem hj] at hs
    rcases h.small (by omega) with one | ⟨a,ha,b,hb,ne,k,hk,eq⟩
    · refine ⟨i,mi,j,mj,hne,liftWt N c,lift_nn _ _,lift_le _ _,fun x _ => ?_⟩
      simp only [one, mul_one]
    · refine ⟨i,mi,j,mj,hne,liftWt N c * liftWt N k,mul_nonneg (lift_nn _ _) (lift_nn _ _),
        lift_pair (by omega),fun x hx => ?_⟩
      have es := two_names (show s.card = 2 by omega) ha hb ne
      rw [es] at hi hj hx
      have same := paired_colors i j a b hi hj hne ne x hx
      rw [eq]
      simp only [factor, same]
      split_ifs <;> simp

private def gate (s : Finset ℕ) (d : ℕ) (x : Paint) : ℝ :=
  if d + hits s x true = 2 ∧ d + hits s x false = 2 then 1 else 0

private theorem two_gates (i j : ℕ) (hne : i ≠ j) (a : ℝ) :
    Wind {i,j} (fun x => factor i j a x * gate {i,j} 1 x) := by
  have e : (fun x => factor i j a x * gate {i,j} 1 x) = bar i j (fun _ => 1) := by
    funext x
    have hn : i ∉ ({j} : Finset ℕ) := by simp [hne]
    simp only [gate, hits, factor, bar, sum_insert hn, sum_singleton]
    cases hi : x i <;> cases hj : x j <;> norm_num
  rw [e]
  exact Wind.bond i j (by simp) (by simp) hne (Wind.weight _ _ zero_le_one)

private theorem two_bonds (i j k l : ℕ) (hi : i ∈ s) (hj : j ∈ s)
    (hk : k ∈ s) (hl : l ∈ s) (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (r : ℝ) (hr : 0 ≤ r) : Wind s (bar i j (bar k l (fun _ => r))) :=
  Wind.bond i j hi hj hij (Wind.bond k l
    (mem_erase.mpr ⟨hjk.symm,mem_erase.mpr ⟨hik.symm,hk⟩⟩)
    (mem_erase.mpr ⟨hjl.symm,mem_erase.mpr ⟨hil.symm,hl⟩⟩)
    hkl (Wind.weight _ r hr))

set_option maxHeartbeats 1200000 in
private theorem four_gates (i j k l : ℕ) (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 2) :
    Wind {i,j,k,l} (fun x => factor i j a x * gate {i,j,k,l} 0 x) := by
  have hi : i ∈ ({i,j,k,l} : Finset ℕ) := by simp
  have hj : j ∈ ({i,j,k,l} : Finset ℕ) := by simp
  have hk : k ∈ ({i,j,k,l} : Finset ℕ) := by simp
  have hl : l ∈ ({i,j,k,l} : Finset ℕ) := by simp
  have p := two_bonds i j k l hi hj hk hl hij hkl hik hil hjk hjl (1-a/2) (by linarith)
  have q := two_bonds i k j l hi hk hj hl hik hjl hij hil hjk.symm hkl (a/2) (by linarith)
  have r := two_bonds i l j k hi hl hj hk hil hjk hij hik hjl.symm hkl.symm (a/2) (by linarith)
  have e : (fun x => factor i j a x * gate {i,j,k,l} 0 x) =
      (fun x => bar i j (bar k l (fun _ => 1-a/2)) x +
        (bar i k (bar j l (fun _ => a/2)) x + bar i l (bar j k (fun _ => a/2)) x)) := by
    funext x
    have fi : i ∉ ({j,k,l} : Finset ℕ) := by simp [hij, hik, hil]
    have fj : j ∉ ({k,l} : Finset ℕ) := by simp [hjk, hjl]
    have fk : k ∉ ({l} : Finset ℕ) := by simp [hkl]
    simp only [factor, bar, gate, hits, sum_insert fi, sum_insert fj, sum_insert fk, sum_singleton]
    cases hi' : x i <;> cases hj' : x j <;> cases hk' : x k <;> cases hl' : x l <;>
      norm_num <;> ring
  rw [e]
  exact Wind.plus p (Wind.plus q r)

private theorem Fit.expand (h : Fit N B s W) (d : ℕ) :
    Wind s (fun x => W x * gate s d x) := by
  by_cases hs : d + d + s.card = 4
  · have cases' : (s.card = 0 ∧ d = 2) ∨ (s.card = 2 ∧ d = 1) ∨
        (s.card = 4 ∧ d = 0) := by omega
    rcases cases' with ⟨hc,rfl⟩ | ⟨hc,rfl⟩ | ⟨hc,rfl⟩
    · have e := card_eq_zero.mp hc
      subst s
      have eq : (fun x => W x * gate ∅ 2 x) = (fun _ => 1) := by
        rcases h.small (by simp) with h | ⟨i,hi,_⟩
        · simp [h, gate, hits]
        · simp at hi
      rw [eq]
      exact Wind.weight _ _ zero_le_one
    · rcases h.small (by omega) with one | ⟨i,hi,j,hj,hne,c,_,hw⟩
      · obtain ⟨i,j,hne,e⟩ := card_eq_two.mp hc
        rw [e, one]
        simpa only [factor, ite_self] using two_gates i j hne 1
      · rw [two_names hc hi hj hne, hw]
        exact two_gates i j hne _
    · obtain ⟨i,hi,j,hj,hne,a,ha,hb,hw⟩ := h.four hc
      obtain ⟨k,l,e,hkl,hik,hil,hjk,hjl⟩ := four_names hc hi hj hne
      have eq : (fun x => W x * gate s 0 x) = (fun x => factor i j a x * gate s 0 x) := by
        funext x
        by_cases hx : hits s x true = 2
        · rw [hw x hx]
        · simp [gate, hx]
      rw [eq, e]
      exact four_gates _ _ _ _ hne hkl hik hil hjk hjl a ha hb
  · have eq : (fun x => W x * gate s d x) = (fun _ => 0) := by
      funext x
      have ht : hits s x true + hits s x false = s.card := hits_total s x true
      have bad : ¬(d + hits s x true = 2 ∧ d + hits s x false = 2) := by omega
      simp only [gate, if_neg bad, mul_zero]
    rw [eq]
    exact Wind.weight _ _ le_rfl

end Local

/-! ## A boundary with exposed ends

The state d counts selections already made. In particular exceeding
the demand of two gives zero without any truncated subtraction. -/

private abbrev Mass (V : Type) := (V → ℕ) → ℝ

private def pile {V : Type} [DecidableEq V] (v : V) (c : ℕ) : V → ℕ :=
  fun w => if w = v then c else 0

private abbrev pt {V : Type} [DecidableEq V] (v : V) : V → ℕ := pile v 1

private def finish {V : Type} (d : V → ℕ) : ℝ :=
  if ∀ v, d v = 2 then 1 else 0

-- Evaluate before introducing a finite vertex type, so that both
-- evaluations use the same decision procedure as the definition.
private theorem finish_yes {V : Type} (d : V → ℕ) (h : ∀ v, d v = 2) :
    finish d = 1 := by
  unfold finish
  exact if_pos h

private theorem finish_no {V : Type} (d : V → ℕ) (h : ¬ ∀ v, d v = 2) :
    finish d = 0 := by
  unfold finish
  exact if_neg h

private structure Board (V : Type) where
  ends : V → Finset ℕ
  wt : V → Paint → ℝ

section Boundary

variable {V : Type} [Fintype V] [DecidableEq V]

private def Board.names (P : Board V) := univ.biUnion P.ends

private def Board.apart (P : Board V) : Prop :=
  ∀ v w, v ≠ w → Disjoint (P.ends v) (P.ends w)

private def Board.OK (P : Board V) (N : ℕ) (B : V → ℕ) : Prop :=
  P.apart ∧ ∀ v, Fit N (B v) (P.ends v) (P.wt v)

private def Board.pin (P : Board V) (v : V) (i : ℕ) : Board V :=
  ⟨fun w => if w = v then insert i (P.ends w) else P.ends w, P.wt⟩

private def Board.twins (P : Board V) (v : V) (i j : ℕ) (a : ℝ) : Board V :=
  ⟨((P.pin v j).pin v i).ends,
    fun w x => (if w = v then factor i j a x else 1) * P.wt w x⟩

private def Board.used (P : Board V) (σ : V → Bool) (x : Paint) : V → ℕ :=
  fun v => hits (P.ends v) x (σ v)

private def pic (σ : V → Bool) (P : Board V) (Z : Mass V) (d e : V → ℕ)
    (x : Paint) : ℝ :=
  (∏ v, P.wt v x) * (Z (d + P.used σ x) * Z (e + P.used (fun v => !(σ v)) x))

private theorem fresh_name (s : Finset ℕ) : ∃ i : ℕ, i ∉ s := by
  obtain ⟨n,hn⟩ := exists_nat_subset_range s
  exact ⟨n, fun h => (lt_irrefl n) (mem_range.mp (hn h))⟩

variable {P : Board V} {N : ℕ} {B : V → ℕ}

private theorem Board.in_names (P : Board V) (v : V) {i : ℕ} (hi : i ∈ P.ends v) :
    i ∈ P.names := mem_biUnion.mpr ⟨v,mem_univ _,hi⟩

private theorem Board.names_pin (P : Board V) (v : V) (i : ℕ) :
    (P.pin v i).names = insert i P.names := by
  ext k
  constructor
  · intro hk
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp hk
    by_cases h : w = v
    · have hw' : k ∈ insert i (P.ends w) := by simpa only [Board.pin, if_pos h] using hw
      exact (mem_insert.mp hw').elim (fun e => mem_insert.mpr (Or.inl e))
        (fun he => mem_insert_of_mem (P.in_names w he))
    · have hw' : k ∈ P.ends w := by simpa only [Board.pin, if_neg h] using hw
      exact mem_insert_of_mem (P.in_names w hw')
  · intro hk
    rcases mem_insert.mp hk with he | hk
    · subst k
      exact (P.pin v i).in_names v (by simp [Board.pin])
    · obtain ⟨w,_,hw⟩ := mem_biUnion.mp hk
      refine (P.pin v i).in_names w ?_
      by_cases h : w = v
      · simpa only [Board.pin, if_pos h] using (mem_insert_of_mem (b := i) hw)
      · simpa only [Board.pin, if_neg h] using hw

private theorem Board.names_twins (P : Board V) (v : V) (i j : ℕ) (a : ℝ) :
    (P.twins v i j a).names = insert i (insert j P.names) := by
  change ((P.pin v j).pin v i).names = _
  rw [Board.names_pin, Board.names_pin]

private theorem Board.apart_pin (h : P.apart) (v : V) (i : ℕ) (hi : i ∉ P.names) :
    (P.pin v i).apart := by
  intro a b hab
  apply disjoint_left.mpr
  intro k hka hkb
  have ex (w : V) (hw : k ∈ (P.pin v i).ends w) :
      (w = v ∧ k = i) ∨ k ∈ P.ends w := by
    by_cases hv : w = v
    · have hh : k ∈ insert i (P.ends w) := by simpa only [Board.pin, if_pos hv] using hw
      exact (mem_insert.mp hh).imp_left (fun e => ⟨hv,e⟩)
    · exact Or.inr (by simpa only [Board.pin, if_neg hv] using hw)
  rcases ex a hka with ⟨ha,ea⟩ | ha <;> rcases ex b hkb with ⟨hb,eb⟩ | hb
  · exact hab (ha.trans hb.symm)
  · exact hi (ea ▸ P.in_names b hb)
  · exact hi (eb ▸ P.in_names a ha)
  · exact disjoint_left.mp (h a b hab) ha hb

private theorem Board.OK.pin (h : P.OK N B) (v : V) (i : ℕ) (hi : i ∉ P.names) :
    (P.pin v i).OK N (B + pt v) := by
  refine ⟨Board.apart_pin h.1 v i hi, fun w => ?_⟩
  by_cases hw : w = v
  · subst w
    have hv : i ∉ P.ends v := fun he => hi (P.in_names v he)
    simpa [Board.pin, pt, pile] using (h.2 v).single i hv
  · simpa [Board.pin, pt, pile, hw] using h.2 w

private theorem Board.OK.twins (h : P.OK N B) (v : V) (i j c : ℕ)
    (hi : i ∉ P.names) (hj : j ∉ P.names) (hne : i ≠ j) (hc : B v + c ≤ N) :
    (P.twins v i j (liftWt N c)).OK N (B + pile v c) := by
  have hi' : i ∉ (P.pin v j).names := by rw [Board.names_pin]; simp [hi, hne]
  refine ⟨Board.apart_pin (Board.apart_pin h.1 v j hj) v i hi', fun w => ?_⟩
  by_cases hw : w = v
  · subst w
    have hv : i ∉ P.ends v := fun he => hi (P.in_names v he)
    have hv' : j ∉ P.ends v := fun he => hj (P.in_names v he)
    simpa [Board.twins, Board.pin, pile] using (h.2 v).double c i j hc hv hv' hne
  · simpa [Board.twins, Board.pin, pile, hw] using h.2 w

private theorem Board.OK.same (h : P.OK N B) (σ : V → Bool) (Z : Mass V) (d e : V → ℕ)
    {x y : Paint} (he : ∀ i ∈ P.names, x i = y i) :
    pic σ P Z d e x = pic σ P Z d e y := by
  have hh (v : V) (i) (hi : i ∈ P.ends v) : x i = y i := he i (P.in_names v hi)
  have hu (τ : V → Bool) : P.used τ x = P.used τ y := funext fun v => hits_same (hh v) _
  have hw : (∏ v, P.wt v x) = ∏ v, P.wt v y := prod_congr rfl fun v _ =>
    (h.2 v).dep x y (hh v)
  unfold pic
  rw [hw, hu, hu]

private theorem Board.used_pin (P : Board V) (σ : V → Bool) (v : V) (i : ℕ)
    (hi : i ∉ P.names) (x : Paint) :
    (P.pin v i).used σ x = P.used σ x + if x i = σ v then pt v else 0 := by
  funext w
  by_cases hw : w = v
  · subst w
    have hn : i ∉ P.ends v := fun e => hi (P.in_names v e)
    by_cases he : x i = σ v <;>
      simp [Board.used, Board.pin, hits, sum_insert hn, he, pt, pile, add_comm]
  · by_cases he : x i = σ v <;> simp [Board.used, Board.pin, hw, he, pt, pile]

private theorem pic_pin (P : Board V) (σ : V → Bool) (v : V) (i : ℕ)
    (hi : i ∉ P.names) (Z : Mass V) (d e : V → ℕ) (x : Paint) :
    pic σ (P.pin v i) Z d e x =
      if x i = σ v then pic σ P Z (d + pt v) e x else pic σ P Z d (e + pt v) x := by
  have wt : (P.pin v i).wt = P.wt := rfl
  simp only [pic, Board.used_pin P σ v i hi, Board.used_pin P (fun t => !(σ t)) v i hi, wt]
  by_cases h : x i = σ v
  · have hn : x i ≠ !(σ v) := by rw [h]; cases σ v <;> decide
    simp only [if_pos h, if_neg hn, add_zero]
    rw [add_right_comm d (pt v), add_assoc d]
  · have he : x i = !(σ v) := by
      cases hi' : x i <;> cases hv : σ v <;> simp [hi', hv] at h ⊢
    simp only [if_neg h, if_pos he, add_zero]
    rw [add_right_comm e (pt v), add_assoc e]

private theorem pic_twins (P : Board V) (σ : V → Bool) (v : V) (i j : ℕ)
    (a : ℝ) (Z : Mass V) (d e : V → ℕ) (x : Paint) :
    pic σ (P.twins v i j a) Z d e x =
      factor i j a x * pic σ ((P.pin v j).pin v i) Z d e x := by
  have hw : (∏ w, (P.twins v i j a).wt w x) = factor i j a x * ∏ w, P.wt w x := by
    have hsplit (w : V) : (P.twins v i j a).wt w x =
        (if w = v then factor i j a x else 1) * P.wt w x := by
      by_cases h : w = v <;> simp [Board.twins, h]
    simp_rw [hsplit, prod_mul_distrib]
    simp
  unfold pic
  rw [hw, mul_assoc] <;> rfl

private theorem finish_prod (d : V → ℕ) :
    finish d = ∏ v, if d v = 2 then (1 : ℝ) else 0 := by
  by_cases h : ∀ v, d v = 2
  · rw [finish_yes d h]
    symm
    exact prod_eq_one fun v _ => if_pos (h v)
  · rw [finish_no d h]
    obtain ⟨v,hv⟩ := not_forall.mp h
    symm
    apply prod_eq_zero (mem_univ v)
    exact if_neg hv

set_option maxHeartbeats 620000 in
private theorem Board.OK.base (h : P.OK N B) (σ : V → Bool) (d : V → ℕ) :
    Wind P.names (pic σ P finish d d) := by
  let F (v : V) (x : Paint) := P.wt v x * gate (P.ends v) (d v) x
  have pw (U : Finset V) : Wind (U.biUnion P.ends) (fun x => ∏ v ∈ U, F v x) := by
    induction U using Finset.induction_on with
    | empty =>
      simp only [prod_empty]
      exact Wind.weight _ _ zero_le_one
    | insert v U hv ih =>
      have hd : Disjoint (P.ends v) (U.biUnion P.ends) := by
        apply disjoint_left.mpr
        intro i hi hu
        obtain ⟨w,hw,hw'⟩ := mem_biUnion.mp hu
        have ne : v ≠ w := by rintro rfl; contradiction
        exact disjoint_left.mp (h.1 v w ne) hi hw'
      simp only [biUnion_insert, prod_insert hv]
      exact ((h.2 v).expand (d v)).times ih hd
  have eq : pic σ P finish d d = fun x => ∏ v, F v x := by
    funext x
    unfold pic
    rw [finish_prod, finish_prod, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro v _
    simp only [F, Board.used, Pi.add_apply, gate]
    by_cases h₀ : d v + hits (P.ends v) x false = 2 <;>
      by_cases h₁ : d v + hits (P.ends v) x true = 2 <;>
      rcases Bool.eq_false_or_eq_true (σ v) with hs | hs <;> simp [hs, h₀, h₁]
  rw [eq]
  exact pw univ

end Boundary

/-! ## Network operations -/

private def shift {V : Type} (p : V → ℕ) (a b c : ℝ) (Z : Mass V) : Mass V :=
  fun d => a * Z d + b * Z (d+p) + c * Z (d+p+p)

private def leaf {V : Type} [DecidableEq V] (v : V) (a : ℝ) (Z : Mass V) : Mass V :=
  shift (pt v) 1 a 0 Z

private def link {V : Type} [DecidableEq V] (N : ℕ) (v w : V) (c : ℕ) (Z : Mass V) :
    Mass V := shift (pt v + pt w) (w0 N c) (w1 N c) (w2 N c) Z

private inductive Net {V : Type} [DecidableEq V] (N : ℕ) (σ : V → Bool) :
    ℕ → (V → ℕ) → Mass V → Prop
  | start : Net N σ 0 0 finish
  | free {l : ℕ} {C : V → ℕ} {Z : Mass V} (v : V) (a : ℝ) (ha : 0 ≤ a) (h : Net N σ l C Z) :
      Net N σ (l+1) (C + pt v) (leaf v a Z)
  | edge {l : ℕ} {C : V → ℕ} {Z : Mass V} (v w : V) (c : ℕ) (hne : σ v ≠ σ w) (hc : 0 < c) (h : Net N σ l C Z) :
      Net N σ (l+1) (C + pile v c + pile w c) (link N v w c Z)

section Switch

variable {V : Type} [Fintype V] [DecidableEq V]
  {N : ℕ} {σ : V → Bool} {C B : V → ℕ} {P : Board V} {Z : Mass V}

private def Pairable (N : ℕ) (σ : V → Bool) (C : V → ℕ) (Z : Mass V) : Prop :=
  ∀ (P : Board V) (B : V → ℕ), P.OK N B → (∀ v, B v + C v ≤ N) →
    ∀ d : V → ℕ, Wind P.names (pic σ P Z d d)

private def mixed (σ : V → Bool) (P : Board V) (Z : Mass V) (d p : V → ℕ) : Paint → ℝ :=
  fun x => pic σ P Z (d+p) d x + pic σ P Z d (d+p) x

private def middle (σ : V → Bool) (P : Board V) (Z : Mass V) (d p : V → ℕ)
    (a : ℝ) : Paint → ℝ :=
  fun x => a^2 * mixed σ P Z d (p+p) x + 2 * pic σ P Z (d+p) (d+p) x

private theorem pin_drop (h : P.OK N B) (σ : V → Bool) (v : V) (i : ℕ)
    (hi : i ∉ P.names) (Z : Mass V) (d : V → ℕ) :
    dropEnd i (pic σ (P.pin v i) Z d d) = mixed σ P Z d (pt v) := by
  funext x
  have eq (c) (d e : V → ℕ) : pic σ P Z d e (put x i c) = pic σ P Z d e x :=
    h.same _ _ _ _ fun k hk => if_neg (show k ≠ i by rintro rfl; contradiction)
  simp only [dropEnd, pic_pin _ _ _ _ hi, eq, mixed]
  cases hv : σ v <;> simp [put, add_comm]

private theorem pins (P : Board V) (σ : V → Bool) (v w : V) (i j : ℕ)
    (hi : i ∉ P.names) (hj : j ∉ P.names) (hij : i ≠ j) (hs : σ v ≠ σ w)
    (Z : Mass V) (d e : V → ℕ) (x : Paint) (hx : x i ≠ x j) :
    pic σ ((P.pin v i).pin w j) Z d e x =
      if x i = σ v then pic σ P Z (d+(pt v + pt w)) e x
      else pic σ P Z d (e+(pt v + pt w)) x := by
  have hj' : j ∉ (P.pin v i).names := by rw [Board.names_pin]; simp [hij.symm, hj]
  have corr : x j = σ w ↔ x i = σ v := by
    cases h1 : x i <;> cases h2 : x j <;> cases h3 : σ v <;> cases h4 : σ w <;>
      simp [h1,h2,h3,h4] at hs hx ⊢
  simp only [pic_pin _ _ _ _ hj', pic_pin _ _ _ _ hi, corr]
  split_ifs <;> simp only [add_assoc, add_comm, add_left_comm]

private theorem pins_glue (h : P.OK N B) (v w : V) (i j : ℕ)
    (hi : i ∉ P.names) (hj : j ∉ P.names) (hij : i ≠ j) (hs : σ v ≠ σ w)
    (Z : Mass V) (d : V → ℕ) :
    seam i j (pic σ ((P.pin v i).pin w j) Z d d) = mixed σ P Z d (pt v + pt w) := by
  funext x
  have eq (c b) (d e : V → ℕ) :
      pic σ P Z d e (put (put x i c) j b) = pic σ P Z d e x := by
    refine h.same _ _ _ _ fun k hk => ?_
    have ki : k ≠ i := by rintro rfl; contradiction
    have kj : k ≠ j := by rintro rfl; contradiction
    simp [put,ki,kj]
  have hx (a b : Bool) (ne : a ≠ b) :
      put (put x i a) j b i ≠ put (put x i a) j b j := by simp [put,hij,ne]
  unfold seam mixed
  rw [pins P σ v w i j hi hj hij hs Z d d (put (put x i false) j true)
        (hx false true (by decide)),
      pins P σ v w i j hi hj hij hs Z d d (put (put x i true) j false)
        (hx true false (by decide))]
  simp only [eq]
  cases hv : σ v <;> simp [put,hij,add_comm]

private theorem flip_eq {a b c d : Bool} (h : a ≠ b) (k : c ≠ d) :
    b = d ↔ a = c := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp at h k ⊢

private def twinsTerm (σ : V → Bool) (P : Board V) (Z : Mass V) (d p : V → ℕ)
    (a : ℝ) (b c r : Bool) (x : Paint) : ℝ :=
  if b = c then a^2 * (if b = r then pic σ P Z (d+(p+p)) d x
    else pic σ P Z d (d+(p+p)) x)
  else pic σ P Z (d+p) (d+p) x

set_option maxHeartbeats 1400000 in
private theorem twins_eval (h : P.OK N B) (v w : V) (i j k l : ℕ)
    (hi : i ∉ P.names) (hj : j ∉ P.names) (hk : k ∉ P.names) (hl : l ∉ P.names)
    (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hs : σ v ≠ σ w)
    (Z : Mass V) (d : V → ℕ) (a : ℝ) (x : Paint) (b c : Bool) :
    pic σ ((P.twins v i k a).twins w j l a) Z d d
        (put (put (put (put x i b) j (!b)) k c) l (!c)) =
      twinsTerm σ P Z d (pt v + pt w) a b c (σ v) x := by
  let y := put (put (put (put x i b) j (!b)) k c) l (!c)
  have hyi : y i = b := by simp [y,put,hij,hik,hil]
  have hyj : y j = !b := by simp [y,put,hjk,hjl]
  have hyk : y k = c := by simp [y,put,hkl]
  have hyl : y l = !c := by simp [y,put]
  have ed (s t : V → ℕ) : pic σ P Z s t y = pic σ P Z s t x := by
    refine h.same _ _ _ _ fun m hm => ?_
    have mi : m ≠ i := by rintro rfl; contradiction
    have mj : m ≠ j := by rintro rfl; contradiction
    have mk : m ≠ k := by rintro rfl; contradiction
    have ml : m ≠ l := by rintro rfl; contradiction
    simp [y,put,mi,mj,mk,ml]
  have h₁ : i ∉ (P.pin v k).names := by simp [Board.names_pin,hik,hi]
  have h₂ : l ∉ (P.twins v i k a).names := by
    simp [Board.names_twins,hil.symm,hkl.symm,hl]
  have h₃ : j ∉ ((P.twins v i k a).pin w l).names := by
    simp [Board.names_pin,Board.names_twins,hjl,hij.symm,hjk,hj]
  have nb : b ≠ !b := by cases b <;> decide
  have nc : c ≠ !c := by cases c <;> decide
  change pic σ _ Z d d y = _
  simp only [pic_twins, pic_pin _ _ _ _ h₃, pic_pin _ _ _ _ h₂, pic_pin _ _ _ _ h₁,
    pic_pin _ _ _ _ hk, ed, factor, hyi, hyj, hyk, hyl, twinsTerm, flip_eq nb hs,
    flip_eq nc hs, flip_eq nb nc]
  by_cases hb : b = σ v <;> by_cases hc : c = σ v
  · have eq := hb.trans hc.symm
    simp only [if_pos hb, if_pos hc, if_pos eq, pow_two, mul_assoc, add_assoc,
      add_comm, add_left_comm]
  · have ne : b ≠ c := fun he => hc (he.symm.trans hb)
    simp only [if_pos hb, if_neg hc, if_neg ne, one_mul, add_assoc, add_comm, add_left_comm]
  · have ne : b ≠ c := fun he => hb (he.trans hc)
    simp only [if_neg hb, if_pos hc, if_neg ne, one_mul, add_assoc, add_comm, add_left_comm]
  · have eq : b = c := by cases b <;> cases c <;> cases hv : σ v <;> simp [hv] at hb hc ⊢
    simp only [if_neg hb, if_neg hc, if_pos eq, pow_two, mul_assoc, add_assoc,
      add_comm, add_left_comm]

private theorem twins_glue (h : P.OK N B) (v w : V) (i j k l : ℕ)
    (hi : i ∉ P.names) (hj : j ∉ P.names) (hk : k ∉ P.names) (hl : l ∉ P.names)
    (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hs : σ v ≠ σ w)
    (Z : Mass V) (d : V → ℕ) (a : ℝ) :
    seam i j (seam k l (pic σ ((P.twins v i k a).twins w j l a) Z d d)) =
      middle σ P Z d (pt v + pt w) a := by
  funext x
  have e := twins_eval h v w i j k l hi hj hk hl hij hkl hik hil hjk hjl hs Z d a x
  have e00 := e false false
  have e01 := e false true
  have e10 := e true false
  have e11 := e true true
  simp only [Bool.not_false, Bool.not_true] at e00 e01 e10 e11
  simp only [seam]
  rw [e00, e01, e10, e11]
  cases hv : σ v <;> simp [twinsTerm, middle, mixed] <;> ring

private theorem Pairable.free_mixed (z : Pairable N σ C Z) (h : P.OK N B)
    (v : V) (hc : ∀ u, B u + (C + pt v) u ≤ N) (d : V → ℕ) :
    Wind P.names (mixed σ P Z d (pt v)) := by
  obtain ⟨i,hi⟩ := fresh_name P.names
  have hcap (u : V) : (B + pt v) u + C u ≤ N := by
    have := hc u
    simp only [Pi.add_apply] at this ⊢
    omega
  have m := (z _ _ (h.pin v i hi) hcap d).drop i
  rw [pin_drop h _ _ _ hi, Board.names_pin, erase_insert hi] at m
  exact m

private theorem Pairable.edge_mixed (z : Pairable N σ C Z) (h : P.OK N B)
    (v w : V) (hs : σ v ≠ σ w) (hc : ∀ u, B u + (C + pt v + pt w) u ≤ N)
    (d : V → ℕ) : Wind P.names (mixed σ P Z d (pt v + pt w)) := by
  obtain ⟨i,hi⟩ := fresh_name P.names
  obtain ⟨j,hj'⟩ := fresh_name (insert i P.names)
  have hj : j ∉ P.names := fun h => hj' (mem_insert_of_mem h)
  have hij : i ≠ j := by rintro rfl; exact hj' (mem_insert_self _ _)
  have hcap (u : V) : (B + pt v + pt w) u + C u ≤ N := by
    have := hc u
    simp only [Pi.add_apply] at this ⊢
    omega
  have hok := (h.pin v i hi).pin w j (by rwa [Board.names_pin])
  have m := (z _ _ hok hcap d).glue i j hij
  rw [pins_glue h v w i j hi hj hij hs, Board.names_pin, Board.names_pin] at m
  apply m.enlarge
  intro k hk
  simp only [mem_erase, mem_insert] at hk
  tauto

set_option maxHeartbeats 670000 in
private theorem Pairable.edge_middle (z : Pairable N σ C Z) (h : P.OK N B)
    (v w : V) (c : ℕ) (hs : σ v ≠ σ w)
    (hc : ∀ u, B u + (C + pile v c + pile w c) u ≤ N) (d : V → ℕ) :
    Wind P.names (middle σ P Z d (pt v + pt w) (liftWt N c)) := by
  obtain ⟨i,hi⟩ := fresh_name P.names
  obtain ⟨j,hj'⟩ := fresh_name (insert i P.names)
  obtain ⟨k,hk'⟩ := fresh_name (insert j (insert i P.names))
  obtain ⟨l,hl'⟩ := fresh_name (insert k (insert j (insert i P.names)))
  simp only [mem_insert, not_or] at hj' hk' hl'
  obtain ⟨(ji : j ≠ i),hj⟩ := hj'
  obtain ⟨(kj : k ≠ j),(ki : k ≠ i),hk⟩ := hk'
  obtain ⟨(lk : l ≠ k),(lj : l ≠ j),(li : l ≠ i),hl⟩ := hl'
  have hcap (u : V) : (B + pile v c + pile w c) u + C u ≤ N := by
    have := hc u
    simp only [Pi.add_apply] at this ⊢
    omega
  have hv : B v + c ≤ N := by
    have := hcap v
    have ev : pile v c v = c := by simp [pile]
    simp only [Pi.add_apply, ev] at this
    omega
  have hw : (B + pile v c) w + c ≤ N := by
    have := hcap w
    have ew : pile w c w = c := by simp [pile]
    simp only [Pi.add_apply, ew] at this ⊢
    omega
  have ha := h.twins v i k c hi hk ki.symm hv
  have hb := ha.twins w j l c
    (by simp [Board.names_twins,ji,kj.symm,hj]) (by simp [Board.names_twins,li,lk,hl])
    lj.symm hw
  have m := ((z _ _ hb hcap d).glue k l lk.symm).glue i j ji.symm
  rw [twins_glue h v w i j k l hi hj hk hl ji.symm lk.symm ki.symm li.symm kj.symm
    lj.symm hs, Board.names_twins, Board.names_twins] at m
  apply m.enlarge
  intro t ht
  simp only [mem_erase, mem_insert] at ht
  tauto

private theorem leaf_square (σ : V → Bool) (P : Board V) (Z : Mass V)
    (v : V) (a : ℝ) (d : V → ℕ) :
    pic σ P (leaf v a Z) d d = fun x => pic σ P Z d d x +
      a * mixed σ P Z d (pt v) x + a^2 * pic σ P Z (d+pt v) (d+pt v) x := by
  funext x
  simp only [leaf, shift, mixed, pic, zero_mul, add_zero, add_assoc, add_left_comm, add_comm]
  ring

set_option maxHeartbeats 1200000 in
private theorem shift_square (σ : V → Bool) (P : Board V) (Z : Mass V)
    (p : V → ℕ) (a b c r : ℝ) (h : a*c = r^2/2 * b^2) (d : V → ℕ) :
    pic σ P (shift p a b c Z) d d = fun x =>
      a^2 * pic σ P Z d d x + (a*b) * mixed σ P Z d p x +
      (b^2/2) * middle σ P Z d p r x + (b*c) * mixed σ P Z (d+p) p x +
      c^2 * pic σ P Z (d+p+p) (d+p+p) x := by
  funext x
  calc
    _ = a^2 * pic σ P Z d d x + (a*b) * mixed σ P Z d p x +
        (a*c) * mixed σ P Z d (p+p) x + b^2 * pic σ P Z (d+p) (d+p) x +
        (b*c) * mixed σ P Z (d+p) p x + c^2 * pic σ P Z (d+p+p) (d+p+p) x := by
      simp only [shift, mixed, pic, add_assoc, add_left_comm, add_comm]
      ring
    _ = _ := by rw [h]; unfold middle; ring

set_option maxHeartbeats 800000 in
private theorem Net.pairable {l : ℕ} (h : Net N σ l C Z) : Pairable N σ C Z := by
  induction h with
  | start => exact fun P _ hp _ d => hp.base σ d
  | @free l C Z v a ha _ ih =>
    intro P B hp hc d
    have h' (u : V) : B u + C u ≤ N := by
      have := hc u
      simp only [Pi.add_apply] at this
      omega
    have z := ih P B hp h'
    rw [leaf_square]
    exact Wind.plus (Wind.plus (z d) ((Pairable.free_mixed ih hp v hc d).scale a ha))
      ((z (d+pt v)).scale (a^2) (sq_nonneg a))
  | @edge l C Z v w c hs hc _ ih =>
    intro P B hp bound d
    have h' (u : V) : B u + C u ≤ N := by
      have := bound u
      simp only [Pi.add_apply] at this
      omega
    have h'' (u : V) : B u + (C + pt v + pt w) u ≤ N := by
      have le (t : V) : pt t u ≤ pile t c u := by
        by_cases h : u = t
        · simp [pt,pile,h] <;> omega
        · simp [pt,pile,h]
      have h1 := le v
      have h2 := le w
      have := bound u
      simp only [Pi.add_apply] at this ⊢
      omega
    have eq : w0 N c * w2 N c = (liftWt N c)^2 / 2 * (w1 N c)^2 := by
      rw [edge_ratio, lift_sq]
      ring
    have z := ih P B hp h'
    have m := Pairable.edge_mixed ih hp v w hs h''
    have t := Pairable.edge_middle ih hp v w c hs bound d
    unfold link
    rw [shift_square σ P Z _ _ _ _ _ eq]
    have a := (z d).scale ((w0 N c)^2) (sq_nonneg _)
    have b := (m d).scale _ (mul_nonneg (w0_nn N c) (w1_nn N c))
    have g := t.scale ((w1 N c)^2/2) (by positivity)
    have k := (m (d+(pt v + pt w))).scale _ (mul_nonneg (w1_nn N c) (w2_nn N c))
    exact Wind.plus (Wind.plus (Wind.plus (Wind.plus a b) g) k)
      ((z (d+(pt v+pt w)+(pt v+pt w))).scale ((w2 N c)^2) (sq_nonneg _))

set_option maxHeartbeats 700000 in
/-- Exposing a single end on each side. In the unfavorable product
their colors coincide after the reversal on the second side. -/
private theorem Net.sign {l : ℕ} (h : Net N σ l C Z) (hc : ∀ u, C u ≤ N)
    (v w : V) (hs : σ v ≠ σ w) (hv : C v < N) (hw : C w < N) (d : V → ℕ) :
    Z (d+pt v) * Z (d+pt w) ≤ Z d * Z (d+pt v+pt w) := by
  let P : Board V := ⟨fun _ => ∅,fun _ _ => 1⟩
  have hP : P.OK N 0 := ⟨fun _ _ _ => by simp [P],fun _ => Fit.empty _ _⟩
  have he : P.names = ∅ := by ext i; simp [P,Board.names]
  have h0 : 0 ∉ P.names := by simp [he]
  have h1 : 1 ∉ (P.pin v 0).names := by simp [Board.names_pin, he]
  have hQ := (hP.pin v 0 h0).pin w 1 h1
  have ne : v ≠ w := fun e => hs (congrArg σ e)
  have hb (u : V) : ((0 : V → ℕ) + pt v + pt w) u + C u ≤ N := by
    by_cases a : u = v
    · subst u
      simp [pt, pile, ne] <;> omega
    by_cases b : u = w
    · subst u
      simp [pt, pile, ne.symm] <;> omega
    simpa [pt, pile, a, b] using hc u
  have z := h.pairable _ _ hQ hb d
  let x : Paint := fun _ => σ v
  let y : Paint := fun i => if i = 0 then σ v else σ w
  have sub : ((P.pin v 0).pin w 1).names ⊆ {0,1} := by
    intro i hi
    simp only [Board.names_pin, he, mem_insert, mem_singleton, notMem_empty] at hi ⊢
    tauto
  have hxy := z.compare 0 1 sub x y rfl
  have base (d e : V → ℕ) (u : Paint) : pic σ P Z d e u = Z d * Z e := by
    have empty (τ : V → Bool) : P.used τ u = 0 := by
      funext a
      simp [P, Board.used, hits]
    unfold pic
    rw [empty, empty]
    simp [P]
  simp only [pic_pin _ _ _ _ h1, pic_pin _ _ _ _ h0, base] at hxy
  simpa [x,y,hs,add_assoc,add_left_comm,add_comm,mul_comm] using hxy

end Switch

/-! ## Deleting a group at a terminal -/

section Deletion

variable {V : Type} [DecidableEq V] {N l : ℕ} {σ : V → Bool}
    {C : V → ℕ} {Z : Mass V}

set_option maxHeartbeats 660000 in
private theorem shift_comm (p q : V → ℕ) (a b c r s t : ℝ) (Z : Mass V) :
    shift p a b c (shift q r s t Z) = shift q r s t (shift p a b c Z) := by
  funext d
  simp only [shift, add_assoc, add_comm, add_left_comm]
  ring

private theorem link_rev (N : ℕ) (v w : V) (c : ℕ) (Z : Mass V) :
    link N v w c Z = link N w v c Z := by
  unfold link
  rw [add_comm (pt v)]

private theorem leaf_apply (v : V) (a : ℝ) (Z : Mass V) (d : V → ℕ) :
    leaf v a Z d = Z d + a * Z (d+pt v) := by simp [leaf, shift]

private theorem Net.pos (h : Net N σ l C Z) (d : V → ℕ) : 0 ≤ Z d := by
  induction h generalizing d with
  | start =>
    unfold finish
    split <;> norm_num
  | free v a ha _ ih =>
    rw [leaf_apply]
    exact add_nonneg (ih d) (mul_nonneg ha (ih _))
  | edge v w c _ _ _ ih =>
    unfold link shift
    exact add_nonneg (add_nonneg (mul_nonneg (w0_nn _ _) (ih d))
      (mul_nonneg (w1_nn _ _) (ih _))) (mul_nonneg (w2_nn _ _) (ih _))

private theorem Net.high (h : Net N σ l C Z) (d : V → ℕ) (v : V) (hv : 2 < d v) :
    Z d = 0 := by
  induction h generalizing d with
  | start =>
    exact finish_no d fun he => hv.ne (he v).symm
  | free w a _ _ ih =>
    rw [leaf_apply, ih d hv, ih (d+pt w) (by simp only [Pi.add_apply]; omega)]
    simp
  | edge u w c _ _ _ ih =>
    unfold link shift
    rw [ih d hv, ih (d + (pt u + pt w)) (by simp only [Pi.add_apply]; omega),
      ih (d + (pt u + pt w) + (pt u + pt w)) (by simp only [Pi.add_apply]; omega)]
    simp

private theorem Net.low (h : Net N σ l C Z) (d : V → ℕ) (v : V)
    (hv : d v + C v < 2) : Z d = 0 := by
  induction h generalizing d with
  | start =>
    apply finish_no
    intro he
    have := he v
    omega
  | @free l C Z w a _ _ ih =>
    simp only [Pi.add_apply] at hv
    rw [leaf_apply, ih d (by omega), ih (d+pt w) (by simp only [Pi.add_apply]; omega)]
    simp
  | @edge l C Z u w c _ hc _ ih =>
    simp only [Pi.add_apply] at hv
    have h1 (t : V) : pt t v ≤ pile t c v := by
      by_cases e : v = t <;> simp [pt,pile,e] <;> omega
    have hu := h1 u
    have hw := h1 w
    unfold link shift
    rw [ih d (by omega), ih (d + (pt u + pt w)) (by simp only [Pi.add_apply]; omega)]
    by_cases h2 : 2 ≤ c
    · have h2' (t : V) : pt t v + pt t v ≤ pile t c v := by
        by_cases e : v = t <;> simp [pt,pile,e] <;> omega
      have hu' := h2' u
      have hw' := h2' w
      rw [ih (d + (pt u + pt w) + (pt u + pt w)) (by simp only [Pi.add_apply]; omega)]
      simp
    · simp [w2,Nat.choose_eq_zero_of_lt (show c < 2 by omega)]

set_option maxHeartbeats 1000000 in
private theorem Net.peel (h : Net N σ l C Z) (v : V) :
    0 < C v →
    ∃ k D Y, k < l ∧ Net N σ k D Y ∧
      ((∃ a, 0 ≤ a ∧ C = D + pt v ∧ Z = leaf v a Y) ∨
       (∃ w c, σ v ≠ σ w ∧ 0 < c ∧ C = D + pile v c + pile w c ∧ Z = link N v w c Y)) := by
  induction h with
  | start => intro hv; simp at hv
  | @free l C Z u a ha h ih =>
    intro hv
    by_cases hu : v = u
    · subst u
      exact ⟨l,C,Z,by omega,h,Or.inl ⟨a,ha,rfl,rfl⟩⟩
    have hc : 0 < C v := by simpa [pt,pile,hu] using hv
    obtain ⟨k,D,Y,hk,hy,casesD⟩ := ih hc
    refine ⟨k+1,D + pt u,leaf u a Y,by omega,Net.free u a ha hy,?_⟩
    rcases casesD with ⟨b,hb,e,f⟩ | ⟨w,c,ne,hc',e,f⟩
    · refine Or.inl ⟨b,hb,by rw [e]; ac_rfl,?_⟩
      rw [f]
      unfold leaf
      exact shift_comm _ _ _ _ _ _ _ _ _
    · refine Or.inr ⟨w,c,ne,hc',by rw [e]; ac_rfl,?_⟩
      rw [f]
      unfold leaf link
      exact shift_comm _ _ _ _ _ _ _ _ _
  | @edge l C Z u w c ne hc h ih =>
    intro hv
    by_cases hu : v = u
    · subst u
      exact ⟨l,C,Z,by omega,h,Or.inr ⟨w,c,ne,hc,rfl,rfl⟩⟩
    by_cases hw : v = w
    · subst w
      exact ⟨l,C,Z,by omega,h,Or.inr ⟨u,c,ne.symm,hc,by ac_rfl,link_rev _ _ _ _ _⟩⟩
    have hc' : 0 < C v := by simpa [pile,hu,hw] using hv
    obtain ⟨k,D,Y,hk,hy,casesD⟩ := ih hc'
    refine ⟨k+1,D + pile u c + pile w c,link N u w c Y,by omega,
      Net.edge u w c ne hc hy,?_⟩
    rcases casesD with ⟨b,hb,e,f⟩ | ⟨t,m,ne',hm,e,f⟩
    · refine Or.inl ⟨b,hb,by rw [e]; ac_rfl,?_⟩
      rw [f]
      unfold leaf link
      exact shift_comm _ _ _ _ _ _ _ _ _
    · refine Or.inr ⟨t,m,ne',hm,by rw [e]; ac_rfl,?_⟩
      rw [f]
      unfold link
      exact shift_comm _ _ _ _ _ _ _ _ _

end Deletion

/-! ## Sharp log-concavity

The rate of a union of two groups follows by completing a square.
Peeling a single group makes the off-diagonal estimate exactly the
opposite-side sign at the two ends of the removed edge. -/

set_option maxHeartbeats 550000 in
private theorem rate_pool (m c : ℕ) (x y : ℝ) (hc : 0 < c) (hx : m = 0 → x = 0) :
    rate m * x^2 + 2*x*y + rate c * y^2 ≤ rate (m+c) * (x+y)^2 := by
  by_cases hm : m = 0
  · simp [hx hm, hm]
  have hp : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero hm)
  have hq : (0 : ℝ) < c := by exact_mod_cast hc
  have he : rate (m+c) * (x+y)^2 - (rate m * x^2 + 2*x*y + rate c * y^2) =
      ((c : ℝ)*x - m*y)^2 / ((m : ℝ)*c*(m+c : ℝ)) := by
    simp only [rate, Nat.cast_add]
    field_simp <;> ring
  apply sub_nonneg.mp
  rw [he]
  positivity

private theorem blend (m c : ℕ) (a x b u y v : ℝ) (hc : 0 < c)
    (hx : m = 0 → x = 0) (hp : 2*a*b ≤ rate m * x^2) (hq : u*b ≤ x*y)
    (hr : 2*v*b ≤ rate c * y^2) :
    2*(a+u+v)*b ≤ rate (m+c) * (x+y)^2 := by
  calc
    _ = 2*a*b + 2*(u*b) + 2*v*b := by ring
    _ ≤ rate m * x^2 + 2*(x*y) + rate c * y^2 :=
      add_le_add (add_le_add hp (mul_le_mul_of_nonneg_left hq (by norm_num))) hr
    _ = rate m * x^2 + 2*x*y + rate c * y^2 := by ring
    _ ≤ _ := rate_pool m c x y hc hx

private theorem edge_diag (N c : ℕ) (x y z : ℝ)
    (h : 2*x*z ≤ rate (N-c) * y^2) :
    2*(w2 N c*z)*(w0 N c*x) ≤ rate c * (w1 N c*y)^2 := by
  calc
    _ = w0 N c * w2 N c * (2*x*z) := by ring
    _ ≤ w0 N c * w2 N c * (rate (N-c) * y^2) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg (w0_nn _ _) (w2_nn _ _))
    _ = (ratio N c * rate (N-c)) * (w1 N c*y)^2 := by rw [edge_ratio]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (ratio_cancel _ _) (sq_nonneg _)

section Sharp

variable {V : Type} [Fintype V] [DecidableEq V] {N l : ℕ} {σ : V → Bool}
    {C : V → ℕ} {Z : Mass V}

private def SharpAt (Z : Mass V) (v : V) (m : ℕ) (d : V → ℕ) : Prop :=
  2 * Z d * Z (d+pt v+pt v) ≤ rate m * Z (d+pt v)^2

private theorem SharpAt.mono {m n : ℕ} {v : V} {d : V → ℕ} (h : SharpAt Z v m d)
    (hm : m ≤ n) : SharpAt Z v n d := by
  unfold SharpAt at h ⊢
  exact le_trans h (mul_le_mul_of_nonneg_right (rate_mono hm) (sq_nonneg _))

private theorem sharp_leaf (h : Net N σ l C Z) (v : V) (d : V → ℕ)
    (hd : d v = 0) (a : ℝ) (ih : SharpAt Z v (C v) d) :
    SharpAt (leaf v a Z) v (C v+1) d := by
  have h0 (hm : C v = 0) : Z (d+pt v) = 0 :=
    h.low _ v (by simp [hd,pt,pile,hm])
  have h3 : Z (d+pt v+pt v+pt v) = 0 := h.high _ v (by simp [hd,pt,pile])
  have t := blend (C v) 1 (Z d) (Z (d+pt v)) (Z (d+pt v+pt v))
    (a * Z (d+pt v)) (a * Z (d+pt v+pt v)) 0 (by omega) h0 ih
    (le_of_eq (by ring)) (by simp [rate])
  unfold SharpAt
  simp only [leaf_apply, h3, mul_zero, add_zero]
  simpa only [add_zero] using t

set_option maxHeartbeats 1200000 in
private theorem sharp_edge (h : Net N σ l C Z) (v w : V) (d : V → ℕ)
    (hd : d v = 0) (c : ℕ) (hc : 0 < c) (hs : σ v ≠ σ w)
    (bound : ∀ u, C u ≤ N) (hv : C v < N) (hw : C w < N)
    (ih : SharpAt Z v (C v) d) (jh : SharpAt Z w (N-c) (d+pt v+pt v)) :
    SharpAt (link N v w c Z) v (C v+c) d := by
  let e := d+pt v
  let f := e+pt v
  let g := e+pt w
  let j := f+pt w
  let k := j+pt w
  let p := pt v + pt w
  let a := w0 N c
  let b := w1 N c
  let t := w2 N c
  have ne : v ≠ w := fun eq => hs (congrArg σ eq)
  have h0 (hm : C v = 0) : a * Z e = 0 := by
    rw [h.low e v (by simp [e,hd,pt,pile,hm]), mul_zero]
  have h1 : 2*(a*Z d)*(a*Z f) ≤ rate (C v) * (a*Z e)^2 := by
    change 2 * Z d * Z f ≤ rate (C v) * Z e ^ 2 at ih
    calc
      _ = a^2 * (2 * Z d * Z f) := by ring
      _ ≤ a^2 * (rate (C v) * Z e ^ 2) := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = _ := by ring
  have h2 : b*Z g*(a*Z f) ≤ a*Z e*(b*Z j) := by
    have q : Z f * Z g ≤ Z e * Z j := h.sign bound v w hs hv hw e
    calc
      _ = a*b * (Z f * Z g) := by ring
      _ ≤ a*b * (Z e * Z j) :=
        mul_le_mul_of_nonneg_left q (mul_nonneg (w0_nn _ _) (w1_nn _ _))
      _ = _ := by ring
  have h3 : 2*(t*Z k)*(a*Z f) ≤ rate c * (b*Z j)^2 :=
    edge_diag N c (Z f) (Z j) (Z k) jh
  have pool := blend (C v) c (a*Z d) (a*Z e) (a*Z f) (b*Z g) (b*Z j) (t*Z k)
    hc h0 h1 h2 h3
  have eg : d+p = g := by dsimp only [p,g,e]; ac_rfl
  have ek : d+p+p = k := by dsimp only [p,k,j,f,e]; ac_rfl
  have ej : e+p = j := by dsimp only [p,j,f]; ac_rfl
  have he : Z (e+p+p) = 0 := h.high _ v (by simp [e,p,pt,pile,ne,hd])
  have hf : Z (f+p) = 0 := h.high _ v (by simp [f,e,p,pt,pile,ne,hd])
  have hf' : Z (f+p+p) = 0 := h.high _ v (by simp [f,e,p,pt,pile,ne,hd])
  change 2 * (a*Z d+b*Z (d+p)+t*Z (d+p+p)) * (a*Z f+b*Z (f+p)+t*Z (f+p+p)) ≤
    rate (C v+c) * (a*Z e+b*Z (e+p)+t*Z (e+p+p))^2
  rw [he, hf', hf, ek, eg, ej]
  simpa only [mul_zero,add_zero] using pool

set_option maxHeartbeats 800000 in
private theorem sharp_all (N : ℕ) (σ : V → Bool) (l : ℕ) :
    ∀ (C : V → ℕ) (Z : Mass V), Net N σ l C Z → (∀ u, C u ≤ N) →
    ∀ (v : V) (d : V → ℕ), SharpAt Z v (C v) d := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro C Z h bound v d
    by_cases hd : d v = 0
    · by_cases hz : C v = 0
      · have h0 : Z d = 0 := h.low _ v (by simp [hd,hz])
        unfold SharpAt
        rw [h0, mul_zero, zero_mul]
        exact mul_nonneg (rate_nn _) (sq_nonneg _)
      obtain ⟨k,D,Y,hk,hy,hdc⟩ := h.peel v (Nat.pos_of_ne_zero hz)
      rcases hdc with ⟨a,_,rfl,rfl⟩ | ⟨w,c,hs,hc,rfl,rfl⟩
      · have sub (u) : D u ≤ N := by
          have := bound u
          simp only [Pi.add_apply] at this
          omega
        have cap : (D + pt v) v = D v + 1 := by simp [pt,pile]
        rw [cap]
        exact sharp_leaf hy v d hd a (ih k hk D Y hy sub v d)
      · have ne : v ≠ w := fun eq => hs (congrArg σ eq)
        have sub (u) : D u ≤ N := by
          have := bound u
          simp only [Pi.add_apply] at this
          omega
        have cap : (D + pile v c + pile w c) v = D v + c := by simp [pile,ne]
        have cap' : (D + pile v c + pile w c) w = D w + c := by simp [pile,ne.symm]
        have hv := cap.symm.trans_le (bound v)
        have hw := cap'.symm.trans_le (bound w)
        rw [cap]
        exact sharp_edge hy v w d hd c hc hs sub (by omega) (by omega)
          (ih k hk D Y hy sub v d)
          ((ih k hk D Y hy sub w (d+pt v+pt v)).mono (by omega))
    · have high : Z (d+pt v+pt v) = 0 := h.high _ v (by simp [pt,pile] <;> omega)
      unfold SharpAt
      rw [high,mul_zero]
      exact mul_nonneg (rate_nn _) (sq_nonneg _)

end Sharp

/-! ## Inserting one more matched position

Let t be the old matched count of positions, and let n = N-t-1.
The exterior has capacity n at the two terminals. The two matrices
are indexed by zero or one old selection. Two old selections leave
only a constant diagonal term. -/

private theorem odds_minor (a b u v x y : ℝ) (hs : u*v ≤ a*b)
    (hz : y = 0 → a = 0) (hx : x ≠ 0) (r : ℝ) :
    (r*u)*(r*v) ≤ (r*a*(x/y))*(r*b*(y/x)) := by
  calc
    _ = r^2*(u*v) := by ring
    _ ≤ r^2*(a*b) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by
      by_cases hy : y = 0
      · simp [hz hy]
      field_simp <;> ring

private theorem rate_minor (n : ℕ) (a b u v x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 2*u*v ≤ rate n * x^2) :
    (a*u)*(b*v) ≤ (a*x*(((n-1 : ℕ) : ℝ)/2))*(b*x*(1/(n : ℝ))) := by
  have er : rate n = ((n-1 : ℕ) : ℝ) / n := by
    by_cases hn : 1 ≤ n
    · rw [Nat.cast_sub hn, Nat.cast_one] <;> rfl
    · simp [rate, show n = 0 by omega]
  calc
    _ = a*b/2 * (2*u*v) := by ring
    _ ≤ a*b/2 * (rate n*x^2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [er]; ring

set_option maxHeartbeats 550000 in
private theorem gain_zero {N t n : ℕ} (hn : t+1+n = N) (A : ℝ)
    (ha : n < 2 → A = 0) :
    w0 N (t+1)*A = w0 N t*A + w0 N t*A*(2/((n-1 : ℕ) : ℝ)) := by
  by_cases h : 2 ≤ n
  · have hp : (2 : ℝ) ≤ n := by exact_mod_cast h
    have h0 : (n : ℝ) ≠ 0 := by linarith
    have h1 : (n : ℝ)-1 ≠ 0 := by linarith
    have h2 : (n : ℝ)+1 ≠ 0 := by linarith
    unfold w0
    rw [show N-(t+1) = n by omega, show N-t = n+1 by omega,
      Nat.cast_choose_two ℝ n, Nat.cast_choose_two ℝ (n+1)]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub (show 1 ≤ n by omega),
      add_sub_cancel_right]
    field_simp <;> ring
  simp [ha (by omega)]

set_option maxHeartbeats 550000 in
private theorem gain_one {N t n : ℕ} (hn : t+1+n = N) (D : ℝ)
    (hd : n = 0 → D = 0) :
    w1 N (t+1)*D = (w0 N t+w1 N t)*D + w0 N t*D*(((n-1 : ℕ) : ℝ)/2) +
      w1 N t*D*(1/(n : ℝ)) := by
  by_cases h : n = 0
  · simp [hd h]
  have hp : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero h)
  unfold w0 w1
  rw [show N-(t+1) = n by omega, show N-t = n+1 by omega, Nat.cast_choose_two ℝ (n+1)]
  simp only [Nat.cast_add, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, add_sub_cancel_right]
  field_simp <;> ring

private theorem gain_two {N t n : ℕ} (hn : t+1+n = N) (G : ℝ) :
    w2 N (t+1)*G = (w1 N t+w2 N t)*G + w1 N t*G*((n : ℝ)/1) := by
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold w1 w2
  rw [show N-t = n+1 by omega, Nat.cast_choose_two ℝ (t+1), Nat.cast_choose_two ℝ t]
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp <;> ring

set_option maxHeartbeats 1500000 in
private theorem slot_scalar {N t n : ℕ} (hn : t+1+n = N) (K A D G U V E F : ℝ)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hg : 0 ≤ G) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (he : 0 ≤ E) (hf : 0 ≤ F)
    (za : n < 2 → A = 0) (zd : n = 0 → D = 0)
    (s0 : U*V ≤ A*D) (s1 : E*F ≤ D*G)
    (c0 : 2*U*F ≤ rate n * D^2) (c1 : 2*V*E ≤ rate n * D^2)
    (bound : ∀ x : ℝ, K ≤ w0 N t*A + (w0 N t+w1 N t)*D + (w1 N t+w2 N t)*G +
      (w0 N t*U + w1 N t*E)*Real.exp x + (w0 N t*V + w1 N t*F)*Real.exp (-x)) :
    K ≤ w0 N (t+1)*A + w1 N (t+1)*D + w2 N (t+1)*G := by
  let a := w0 N t
  let b := w1 N t
  let m : ℝ := ((n-1 : ℕ) : ℝ)
  have ap : 0 ≤ a := w0_nn _ _
  have bp : 0 ≤ b := w1_nn _ _
  have mp : 0 ≤ m := by unfold m; positivity
  have am : m = 0 → A = 0 := by
    intro h
    have hn' : n-1 = 0 := by exact_mod_cast (show ((n-1 : ℕ) : ℝ) = 0 from h)
    exact za (by omega)
  have dn (h : (n : ℝ) = 0) : D = 0 := zd (by exact_mod_cast h)
  have t0 := odds_minor A D U V 2 m s0 am (by norm_num) a
  have t1 := odds_minor D G E F 1 n s1 dn one_ne_zero b
  have r0 := rate_minor n a b U F D ap bp c0
  have r1 := rate_minor n a b V E D ap bp c1
  have det := merge_minors (a*A*(2/m)) (a*U) (a*V) (a*D*(m/2))
    (b*D*(1/(n : ℝ))) (b*E) (b*F) (b*G*((n : ℝ)/1))
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) t0 t1 r0 r1
  have mainBound := eliminate_field K
    (a*A + (a+b)*D + (b+w2 N t)*G) (a*U+b*E) (a*V+b*F)
    (a*A*(2/m)+b*D*(1/(n : ℝ))) (a*D*(m/2)+b*G*((n : ℝ)/1))
    (by positivity) (by positivity) (by positivity) (by positivity) det bound
  refine mainBound.trans_eq ?_
  rw [gain_zero hn A za, gain_one hn D zd, gain_two hn G]
  dsimp only [a,b,m]
  ring

section Insertion

variable {V : Type} [Fintype V] [DecidableEq V] {N l : ℕ} {σ : V → Bool}
    {C : V → ℕ} {Z : Mass V}

private theorem tilt_split (v w : V) (Y : Mass V) (x : ℝ) :
    leaf v (Real.exp x) (leaf w (Real.exp (-x)) Y) 0 =
      Y 0 + Y (pt v + pt w) + Y (pt v) * Real.exp x + Y (pt w) * Real.exp (-x) := by
  simp only [leaf_apply,zero_add]
  have hx : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  calc
    _ = Y 0 + (Real.exp x * Real.exp (-x)) * Y (pt v + pt w) +
        Y (pt v) * Real.exp x + Y (pt w) * Real.exp (-x) := by ring
    _ = _ := by rw [hx, one_mul]

set_option maxHeartbeats 650000 in
private theorem tilt_sum (h : Net N σ l C Z) (v w : V) (t : ℕ) (x : ℝ) :
    let p := pt v + pt w
    leaf v (Real.exp x) (leaf w (Real.exp (-x)) (link N v w t Z)) 0 =
      w0 N t * Z 0 + (w0 N t+w1 N t) * Z p + (w1 N t+w2 N t) * Z (p+p) +
      (w0 N t * Z (pt v) + w1 N t * Z (p+pt v)) * Real.exp x +
      (w0 N t * Z (pt w) + w1 N t * Z (p+pt w)) * Real.exp (-x) := by
  intro p
  have high (u : V) (hu : 1 ≤ p u) : Z (pt u+p+p) = 0 := by
    apply h.high _ u
    have e : pt u u = 1 := by simp [pt,pile]
    simp only [Pi.add_apply,e]
    omega
  have hv : 1 ≤ p v := by simp [p,pt,pile] <;> omega
  have hw : 1 ≤ p w := by simp [p,pt,pile] <;> omega
  have hp : Z (p+p+p) = 0 := h.high _ v (by simp only [Pi.add_apply]; omega)
  rw [tilt_split]
  have e (d) : link N v w t Z d =
      w0 N t * Z d + w1 N t * Z (d+p) + w2 N t * Z (d+p+p) := rfl
  rw [e 0, zero_add, e p, e (pt v), e (pt w), high v hv, high w hw, hp,
    add_comm (pt v) p, add_comm (pt w) p]
  ring

set_option maxHeartbeats 720000 in
private theorem Net.insert_bound (h : Net N σ l C Z) (bound : ∀ u, C u ≤ N)
    (v w : V) (hs : σ v ≠ σ w) (t n : ℕ) (hn : t+1+n = N)
    (hv : C v = n) (hw : C w = n) (K : ℝ)
    (tilt : ∀ x, K ≤ leaf v (Real.exp x) (leaf w (Real.exp (-x)) (link N v w t Z)) 0) :
    K ≤ link N v w (t+1) Z 0 := by
  let p := pt v + pt w
  have ne : v ≠ w := fun e => hs (congrArg σ e)
  have za (hn' : n < 2) : Z 0 = 0 := h.low _ v (by simp [hv,hn'])
  have zd (hn' : n = 0) : Z p = 0 := h.low _ v (by simp [p,pt,pile,ne,hv,hn'])
  have sign := h.sign bound v w hs (by omega) (by omega)
  have s0 : Z (pt v) * Z (pt w) ≤ Z 0 * Z p := by
    simpa only [zero_add] using sign 0
  have s1 : Z (p+pt v) * Z (p+pt w) ≤ Z p * Z (p+p) := by
    simpa only [add_assoc p (pt v) (pt w)] using sign p
  have c0 : 2 * Z (pt v) * Z (p+pt w) ≤ rate n * Z p^2 := by
    simpa only [SharpAt,hw,p] using sharp_all N σ l C Z h bound w (pt v)
  have c1 : 2 * Z (pt w) * Z (p+pt v) ≤ rate n * Z p^2 := by
    have hj := sharp_all N σ l C Z h bound v (pt w)
    unfold SharpAt at hj
    rw [hv, add_comm (pt w) (pt v)] at hj
    exact hj
  have eq : link N v w (t+1) Z 0 =
      w0 N (t+1) * Z 0 + w1 N (t+1) * Z p + w2 N (t+1) * Z (p+p) := by
    simp only [link,shift,p,zero_add]
  rw [eq]
  refine slot_scalar hn K (Z 0) (Z p) (Z (p+p)) (Z (pt v)) (Z (pt w))
    (Z (p+pt v)) (Z (p+pt w)) (h.pos _) (h.pos _) (h.pos _) (h.pos _) (h.pos _)
    (h.pos _) (h.pos _) za zd s0 s1 c0 c1 ?_
  exact fun x => (tilt x).trans_eq (tilt_sum h v w t x)

end Insertion

/-! ## Count vectors on the matched groups -/

private def cell (N c k : ℕ) : ℝ :=
  (N.choose 2 : ℝ) * (c.choose k : ℝ) / ((N-c).choose (2-k) : ℝ)

private def tally {I E : Type} [DecidableEq E] (q : I → E) (T : Finset I) : E → ℕ :=
  fun e => #{i ∈ T | q i = e}

private def slots {I V : Type} [DecidableEq V] (r : I → V) (T : Finset I) : V → ℕ :=
  ∑ i ∈ T, pt (r i)

private def flow {E V : Type} [DecidableEq V] (r s : E → V) (U : Finset E)
    (b : E → ℕ) : V → ℕ :=
  ∑ e ∈ U, (pile (r e) (b e) + pile (s e) (b e))

private def vectors {E : Type} [Fintype E] [DecidableEq E] (U : Finset E) :
    Finset (E → Fin 3) :=
  univ.filter fun g => ∀ e, e ∉ U → g e = 0

private def pack {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (N : ℕ) (r s : E → V) (U : Finset E) (b : E → ℕ) : Mass V :=
  fun d => ∑ g ∈ vectors U, (∏ e ∈ U, cell N (b e) (g e).val) *
    finish (d + flow r s U (fun e => (g e).val))

section Matched

variable {I E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]

private theorem slots_apply (r : I → V) (T : Finset I) (v : V) :
    slots r T v = #{i ∈ T | r i = v} := by
  unfold slots
  rw [Finset.sum_apply, card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [pt,pile,eq_comm]

private theorem slots_insert [DecidableEq I] (r : I → V) (T : Finset I) (u : I) (hu : u ∉ T) :
    slots r (insert u T) = pt (r u) + slots r T := sum_insert hu

private theorem flow_insert (r s : E → V) (b : E → ℕ) (U : Finset E) (e : E)
    (he : e ∉ U) :
    flow r s (insert e U) b = (pile (r e) (b e) + pile (s e) (b e)) + flow r s U b :=
  sum_insert he

private theorem flow_tally (r s : E → V) (q : I → E) (T : Finset I) :
    flow r s univ (tally q T) = slots (fun i => r (q i)) T + slots (fun i => s (q i)) T := by
  have eq (f : E → V) :
      (∑ e, pile (f e) (tally q T e)) = slots (fun i => f (q i)) T := by
    funext v
    rw [Finset.sum_apply, slots_apply]
    simp only [pile, tally, ← sum_filter]
    rw [sum_card_fiberwise_eq_card_filter]
    exact congrArg Finset.card (filter_congr fun i _ => by simp [eq_comm])
  unfold flow
  rw [sum_add_distrib, eq, eq]

private theorem mem_vectors (U : Finset E) (g : E → Fin 3) :
    g ∈ vectors U ↔ ∀ e, e ∉ U → g e = 0 := by simp [vectors]

private theorem sum_vectors (U : Finset E) (e : E) (he : e ∉ U) (F : (E → Fin 3) → ℝ) :
    (∑ g ∈ vectors (insert e U), F g) =
      ∑ i : Fin 3, ∑ g ∈ vectors U, F (Function.update g e i) := by
  rw [← sum_product' (univ : Finset (Fin 3)) (vectors U)
    (fun i g => F (Function.update g e i))]
  symm
  refine sum_bij (fun p _ => Function.update p.2 e p.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    rw [mem_vectors]
    intro j hj
    have hne : j ≠ e := fun h => hj (mem_insert.mpr (Or.inl h))
    rw [Function.update_of_ne hne]
    exact (mem_vectors _ _).mp (mem_product.mp hp).2 j (fun h => hj (mem_insert_of_mem h))
  · intro p hp q hq h
    apply Prod.ext
    · simpa using congrFun h e
    · funext j
      by_cases hj : j = e
      · subst j
        exact ((mem_vectors _ _).mp (mem_product.mp hp).2 e he).trans
          ((mem_vectors _ _).mp (mem_product.mp hq).2 e he).symm
      · simpa only [Function.update_of_ne hj] using congrFun h j
  · intro g hg
    refine ⟨(g e,Function.update g e 0),mem_product.mpr ⟨mem_univ _,?_⟩,?_⟩
    · apply (mem_vectors _ _).mpr
      intro j hj
      change Function.update g e 0 j = 0
      by_cases hne : j = e
      · subst j
        simp
      · rw [Function.update_of_ne hne]
        exact (mem_vectors _ _).mp hg j (by simp [hne,hj])
    · funext j
      change Function.update (Function.update g e 0) e (g e) j = g j
      by_cases hne : j = e
      · subst j
        simp
      · simp only [Function.update_of_ne hne]

private theorem pack_congr (N : ℕ) (r s : E → V) (U : Finset E) {b b' : E → ℕ}
    (h : ∀ e ∈ U, b e = b' e) : pack N r s U b = pack N r s U b' := by
  funext d
  unfold pack
  apply sum_congr rfl
  intro g _
  exact congrArg (fun t : ℝ => t * finish (d + flow r s U (fun e => (g e).val)))
    (prod_congr rfl fun e he => by rw [h e he])

private theorem pack_empty (N : ℕ) (r s : E → V) (b : E → ℕ) :
    pack N r s ∅ b = finish := by
  have e : vectors (∅ : Finset E) = {(fun _ => 0)} := by
    ext g
    rw [mem_vectors,mem_singleton]
    constructor
    · intro hg
      exact funext fun i => hg i (notMem_empty _)
    · rintro rfl i _
      rfl
  funext d
  simp [pack, e, flow]

private theorem pile_two (v w : V) :
    pile v 2 + pile w 2 = (pt v + pt w) + (pt v + pt w) := by
  funext u
  simp only [Pi.add_apply,pt,pile]
  split_ifs <;> omega

set_option maxHeartbeats 1200000 in
private theorem pack_insert (N : ℕ) (r s : E → V) (U : Finset E) (b : E → ℕ)
    (e : E) (he : e ∉ U) :
    pack N r s (insert e U) b = link N (r e) (s e) (b e) (pack N r s U b) := by
  funext d
  calc
    _ = ∑ i : Fin 3, cell N (b e) i.val *
        pack N r s U b (d + (pile (r e) i.val + pile (s e) i.val)) := by
      unfold pack
      rw [sum_vectors U e he]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro g _
      have p :
          (∏ j ∈ U, cell N (b j) (Function.update g e i j).val) =
          ∏ j ∈ U, cell N (b j) (g j).val := by
        apply prod_congr rfl
        intro j hj
        have hne : j ≠ e := by rintro rfl; contradiction
        rw [Function.update_of_ne hne]
      have f : flow r s U (fun j => (Function.update g e i j).val) =
          flow r s U (fun j => (g j).val) := by
        unfold flow
        apply sum_congr rfl
        intro j hj
        have hne : j ≠ e := by rintro rfl; contradiction
        dsimp only
        rw [Function.update_of_ne hne]
      rw [prod_insert he, flow_insert _ _ _ _ _ he, Function.update_self, p, f,
        add_assoc d, mul_assoc]
    _ = _ := by
      have h0 (v : V) : pile v 0 = 0 := by funext u; simp [pile]
      have e0 : cell N (b e) 0 = w0 N (b e) := by simp [cell,w0]
      have e1 : cell N (b e) 1 = w1 N (b e) := by simp [cell,w1]
      have e2 : cell N (b e) 2 = w2 N (b e) := by simp [cell,w2]
      rw [Fin.sum_univ_three]
      simp only [show (0 : Fin 3).val = 0 by rfl, show (1 : Fin 3).val = 1 by rfl,
        show (2 : Fin 3).val = 2 by rfl, e0, e1, e2, h0, zero_add, add_zero,
        pile_two, link, shift, pt, add_assoc]

private theorem link_zero (N : ℕ) (hn : 2 ≤ N) (v w : V) (Z : Mass V) :
    link N v w 0 Z = Z := by
  have h0 : (N.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  funext d
  simp [link,shift,w0,w1,w2,h0,Nat.choose_eq_zero_of_lt (show 0 < 2 by omega)]

private theorem pack_zero (N : ℕ) (hn : 2 ≤ N) (r s : E → V) (U : Finset E) :
    pack N r s U (fun _ => 0) = finish := by
  induction U using Finset.induction_on with
  | empty => exact pack_empty _ _ _ _
  | insert e U he ih =>
    rw [pack_insert _ _ _ _ _ _ he, link_zero _ hn, ih]

private theorem pack_net (N : ℕ) (hn : 2 ≤ N) (σ : V → Bool) (r s : E → V)
    (hs : ∀ e, σ (r e) ≠ σ (s e)) (U : Finset E) (b : E → ℕ) :
    ∃ l, Net N σ l (flow r s U b) (pack N r s U b) := by
  induction U using Finset.induction_on with
  | empty =>
    rw [pack_empty]
    simp only [flow, sum_empty]
    exact ⟨0,Net.start⟩
  | insert e U he ih =>
    obtain ⟨l,h⟩ := ih
    rw [pack_insert _ _ _ _ _ _ he, flow_insert _ _ _ _ _ he]
    by_cases hz : b e = 0
    · have h0 (v : V) : pile v 0 = 0 := by funext u; simp [pile]
      simp only [hz, link_zero N hn, h0, zero_add]
      exact ⟨l,h⟩
    · rw [add_comm (pile (r e) _ + pile (s e) _), ← add_assoc]
      exact ⟨l+1,Net.edge _ _ _ (hs e) (Nat.pos_of_ne_zero hz) h⟩

end Matched

/-! ## The independent free positions -/

private def loose {I V : Type} [DecidableEq V] (r : I → V) (z : I → ℝ)
    (U : Finset I) (Z : Mass V) : Mass V :=
  fun d => ∑ A ∈ U.powerset, Real.exp (∑ i ∈ A, z i) * Z (d + slots r A)

section Free

variable {I V : Type} [DecidableEq I] [DecidableEq V]

private theorem loose_empty (r : I → V) (z : I → ℝ) (Z : Mass V) :
    loose r z ∅ Z = Z := by
  funext d
  simp [loose,slots]

private theorem loose_insert (r : I → V) (z : I → ℝ) (U : Finset I) (u : I)
    (hu : u ∉ U) (Z : Mass V) :
    loose r z (insert u U) Z = leaf (r u) (Real.exp (z u)) (loose r z U Z) := by
  funext d
  rw [leaf_apply]
  unfold loose
  rw [sum_powerset_insert hu, mul_sum]
  refine congrArg (fun t : ℝ => loose r z U Z d + t) ?_
  apply sum_congr rfl
  intro A hA
  have hn : u ∉ A := fun h => hu (mem_powerset.mp hA h)
  rw [sum_insert hn, Real.exp_add, slots_insert _ _ _ hn, add_assoc d, mul_assoc]

private theorem loose_congr (r : I → V) {z z' : I → ℝ} (U : Finset I)
    (h : ∀ i ∈ U, z i = z' i) (Z : Mass V) :
    loose r z U Z = loose r z' U Z := by
  funext d
  unfold loose
  apply sum_congr rfl
  intro A hA
  have eq : (∑ i ∈ A, z i) = ∑ i ∈ A, z' i :=
    sum_congr rfl fun i hi => h i (mem_powerset.mp hA hi)
  rw [eq]

private theorem loose_shift (r : I → V) (z : I → ℝ) (U : Finset I) (p : V → ℕ)
    (a b c : ℝ) (Z : Mass V) :
    loose r z U (shift p a b c Z) = shift p a b c (loose r z U Z) := by
  induction U using Finset.induction_on with
  | empty => rw [loose_empty,loose_empty]
  | insert u U hu ih =>
    rw [loose_insert _ _ _ _ hu,loose_insert _ _ _ _ hu,ih]
    unfold leaf
    exact shift_comm _ _ _ _ _ _ _ _ _

private theorem loose_leaf (r : I → V) (z : I → ℝ) (U : Finset I) (v : V) (a : ℝ)
    (Z : Mass V) :
    loose r z U (leaf v a Z) = leaf v a (loose r z U Z) :=
  loose_shift r z U (pt v) 1 a 0 Z

private theorem loose_link (r : I → V) (z : I → ℝ) (U : Finset I) (N : ℕ)
    (v w : V) (c : ℕ) (Z : Mass V) :
    loose r z U (link N v w c Z) = link N v w c (loose r z U Z) :=
  loose_shift r z U (pt v + pt w) (w0 N c) (w1 N c) (w2 N c) Z

private theorem loose_net {N : ℕ} {σ : V → Bool} {C : V → ℕ} {Z : Mass V}
    (r : I → V) (z : I → ℝ) (U : Finset I) (h : ∃ l, Net N σ l C Z) :
    ∃ l, Net N σ l (C + slots r U) (loose r z U Z) := by
  induction U using Finset.induction_on with
  | empty =>
    rw [loose_empty]
    simpa [slots] using h
  | insert u U hu ih =>
    obtain ⟨l,hl⟩ := ih
    rw [loose_insert _ _ _ _ hu,slots_insert _ _ _ hu,add_comm (pt (r u)),← add_assoc]
    exact ⟨l+1, Net.free (r u) _ (Real.exp_pos _).le hl⟩

end Free

private def stage {I E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (N : ℕ) (r s : E → V) (q : I → E) (T U : Finset I) (z : I → ℝ) : Mass V :=
  loose (fun i => r (q i)) z U
    (loose (fun i => s (q i)) (fun i => -z i) U (pack N r s univ (tally q T)))

private def outside {I E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (N : ℕ) (r s : E → V) (q : I → E) (T U : Finset I) (u : I) (z : I → ℝ) : Mass V :=
  loose (fun i => r (q i)) z U
    (loose (fun i => s (q i)) (fun i => -z i) U
      (pack N r s (univ.erase (q u)) (tally q T)))

section Stage

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  [Fintype V] [DecidableEq V]

private theorem pack_out (N : ℕ) (r s : E → V) (e : E) (b : E → ℕ) :
    pack N r s univ b = link N (r e) (s e) (b e) (pack N r s (univ.erase e) b) := by
  have h := pack_insert N r s (univ.erase e) b e (notMem_erase _ _)
  rw [insert_erase (mem_univ _)] at h
  exact h

private theorem stage_before (N : ℕ) (r s : E → V) (q : I → E)
    (T U : Finset I) (u : I) (z : I → ℝ) (hu : u ∉ U) (x : ℝ) :
    stage N r s q T (insert u U) (Function.update z u x) =
      leaf (r (q u)) (Real.exp x) (leaf (s (q u)) (Real.exp (-x))
        (link N (r (q u)) (s (q u)) (tally q T (q u)) (outside N r s q T U u z))) := by
  have he (i) (hi : i ∈ U) : Function.update z u x i = z i :=
    Function.update_of_ne (show i ≠ u by rintro rfl; contradiction) _ _
  have hn (i) (hi : i ∈ U) : -Function.update z u x i = -z i := by rw [he i hi]
  unfold stage outside
  rw [loose_insert _ _ _ _ hu,loose_insert _ _ _ _ hu,Function.update_self,
    loose_congr _ U he,loose_congr _ U hn,loose_leaf,pack_out N r s (q u),
    loose_link,loose_link]

private theorem stage_after (N : ℕ) (r s : E → V) (q : I → E)
    (T U : Finset I) (u : I) (z : I → ℝ) (ht : u ∉ T) :
    stage N r s q (insert u T) U z =
      link N (r (q u)) (s (q u)) (tally q T (q u) + 1) (outside N r s q T U u z) := by
  have eq : tally q (insert u T) (q u) = tally q T (q u) + 1 := by
    have h : u ∉ T.filter (fun i => q i = q u) := fun h => ht (mem_filter.mp h).1
    simp [tally,filter_insert,card_insert_of_notMem h]
  have other (e) (he : e ∈ univ.erase (q u)) :
      tally q (insert u T) e = tally q T e := by
    have hn : q u ≠ e := (mem_erase.mp he).1.symm
    simp [tally,filter_insert,hn]
  unfold stage outside
  rw [pack_out N r s (q u),eq,pack_congr N r s _ other,loose_link,loose_link]

private theorem outside_net (N : ℕ) (hn : 2 ≤ N) (σ : V → Bool) (r s : E → V)
    (hs : ∀ e, σ (r e) ≠ σ (s e)) (q : I → E)
    (T U : Finset I) (u : I) (z : I → ℝ) :
    ∃ l, Net N σ l (flow r s (univ.erase (q u)) (tally q T) +
      slots (fun i => s (q i)) U + slots (fun i => r (q i)) U) (outside N r s q T U u z) :=
  loose_net (fun i => r (q i)) z U (loose_net (fun i => s (q i)) (fun i => -z i) U
    (pack_net N hn σ r s hs (univ.erase (q u)) (tally q T)))

private theorem split_slots (a : I → V) (T U : Finset I) (u : I)
    (ht : u ∉ T) (hu : u ∉ U) (hdis : Disjoint (insert u T) U)
    (hall : insert u T ∪ U = univ) :
    slots a univ = pt (a u) + (slots a T + slots a U) := by
  have hd : Disjoint T U := disjoint_left.mpr fun _ h =>
    disjoint_left.mp hdis (mem_insert_of_mem h)
  have he : insert u (T ∪ U) = (univ : Finset I) := by
    rw [← hall]
    ext i
    simp only [mem_insert,mem_union]
    tauto
  have hnu : u ∉ T ∪ U := by simp [ht,hu]
  rw [← he,slots_insert _ _ _ hnu]
  unfold slots
  rw [sum_union hd]

private theorem outside_capacity (r s : E → V) (q : I → E)
    (T U : Finset I) (u : I) (ht : u ∉ T) (hu : u ∉ U)
    (hd : Disjoint (insert u T) U) (hall : insert u T ∪ U = univ) :
    let a := fun i => r (q i)
    let b := fun i => s (q i)
    let t := tally q T (q u)
    (flow r s (univ.erase (q u)) (tally q T) + slots b U + slots a U) +
      (pile (a u) t + pile (b u) t) + (pt (a u) + pt (b u)) = slots a univ + slots b univ := by
  intro a b t
  have he := flow_insert r s (tally q T) (univ.erase (q u)) (q u) (notMem_erase _ _)
  rw [insert_erase (mem_univ _),flow_tally] at he
  change slots a T + slots b T = (pile (a u) t + pile (b u) t) +
    flow r s (univ.erase (q u)) (tally q T) at he
  rw [split_slots a T U u ht hu hd hall,split_slots b T U u ht hu hd hall]
  calc
    _ = ((pile (a u) t + pile (b u) t) + flow r s (univ.erase (q u)) (tally q T)) +
        (slots a U + slots b U) + (pt (a u) + pt (b u)) := by ac_rfl
    _ = _ := by rw [← he]; ac_rfl

set_option maxHeartbeats 1100000 in
private theorem stage_step (N : ℕ) (hn : 2 ≤ N) (σ : V → Bool) (r s : E → V)
    (hs : ∀ e, σ (r e) ≠ σ (s e)) (q : I → E)
    (cap : ∀ y, (slots (fun i => r (q i)) univ + slots (fun i => s (q i)) univ) y = N)
    (T U : Finset I) (u : I) (ht : u ∉ T) (hd : Disjoint (insert u T) U)
    (hall : insert u T ∪ U = univ) (K : ℝ)
    (bound : ∀ z, K ≤ stage N r s q T (insert u U) z 0) (z : I → ℝ) :
    K ≤ stage N r s q (insert u T) U z 0 := by
  have hu : u ∉ U := disjoint_left.mp hd (mem_insert_self _ _)
  let t := tally q T (q u)
  let v := r (q u)
  let w := s (q u)
  let C := flow r s (univ.erase (q u)) (tally q T) + slots (fun i => s (q i)) U +
    slots (fun i => r (q i)) U
  have he := outside_capacity r s q T U u ht hu hd hall
  have tot (y) : C y + (pile v t y + pile w t y) + (pt v y + pt w y) = N :=
    (congrFun he y).trans (cap y)
  have sub (y) : C y ≤ N := by have := tot y; omega
  have ne : v ≠ w := fun eq => hs (q u) (congrArg σ eq)
  have atv : C v + t + 1 = N := by simpa [pt,pile,ne] using tot v
  have atw : C w + t + 1 = N := by simpa [pt,pile,ne.symm] using tot w
  obtain ⟨l,hl⟩ := outside_net N hn σ r s hs q T U u z
  rw [stage_after N r s q T U u z ht]
  have htC : t+1+C v = N := by omega
  have hwC : C w = C v := by omega
  refine hl.insert_bound sub v w (hs (q u)) t (C v) htC rfl hwC K ?_
  intro x
  have hx := bound (Function.update z u x)
  rw [stage_before N r s q T U u z hu x] at hx
  exact hx

private theorem all_stages (N : ℕ) (hn : 2 ≤ N) (σ : V → Bool) (r s : E → V)
    (hs : ∀ e, σ (r e) ≠ σ (s e)) (q : I → E)
    (cap : ∀ y, (slots (fun i => r (q i)) univ + slots (fun i => s (q i)) univ) y = N)
    (K : ℝ) (base : ∀ z, K ≤ stage N r s q ∅ univ z 0) :
    K ≤ pack N r s univ (tally q univ) 0 := by
  have go (T U : Finset I) (hd : Disjoint T U) (hall : T ∪ U = univ) :
      ∀ z, K ≤ stage N r s q T U z 0 := by
    induction T using Finset.induction_on generalizing U with
    | empty =>
      have hU : U = univ := by simpa using hall
      rw [hU]
      exact base
    | insert u T ht ih =>
      have d : Disjoint T (insert u U) := by
        apply disjoint_left.mpr
        intro i hi h
        rcases mem_insert.mp h with he | hj
        · exact ht (he ▸ hi)
        · exact disjoint_left.mp hd (mem_insert_of_mem hi) hj
      have a : T ∪ insert u U = univ := by
        rw [← hall]
        ext i
        simp only [mem_union,mem_insert]
        tauto
      exact stage_step N hn σ r s hs q cap T U u ht hd hall K (ih _ d a)
  have h := go univ ∅ (by simp) (by simp) (fun _ => 0)
  simpa only [stage,loose_empty] using h

end Stage

/-! ## Initial choices, final counts and enumeration -/

private def rowV {E R : Type} (S : Type) (r : E → R) (e : E) : R ⊕ S :=
  Sum.inl (r e)

private def colV {E S : Type} (R : Type) (s : E → S) (e : E) : R ⊕ S :=
  Sum.inr (s e)

private def side {R S : Type} : R ⊕ S → Bool := Sum.elim (fun _ => false) (fun _ => true)

section Evaluation

variable {I E R S Ω : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] [Fintype Ω]

private theorem initial_finish (r : I → R) (s : I → S) (A B : Finset I) :
    finish (slots (rowV S r) A + slots (colV R s) B) =
      if ((∀ v, #{i ∈ A | r i = v} = 2) ∧ (∀ v, #{i ∈ B | s i = v} = 2))
      then 1 else 0 := by
  have eq : (∀ v, (slots (rowV S r) A + slots (colV R s) B) v = 2) ↔
      ((∀ v, #{i ∈ A | r i = v} = 2) ∧ (∀ v, #{i ∈ B | s i = v} = 2)) := by
    constructor
    · intro h
      constructor
      · intro v
        simpa [slots_apply,rowV,colV] using h (Sum.inl v)
      · intro v
        simpa [slots_apply,rowV,colV] using h (Sum.inr v)
    · rintro ⟨ha,hb⟩ (v | v)
      · simpa [slots_apply,rowV,colV] using ha v
      · simpa [slots_apply,rowV,colV] using hb v
  by_cases h : (∀ v, #{i ∈ A | r i = v} = 2) ∧ (∀ v, #{i ∈ B | s i = v} = 2)
  · rw [finish_yes _ (eq.mpr h), if_pos h]
  · rw [finish_no _ (mt eq.mp h), if_neg h]

private theorem initial_bound (N : ℕ) (hn : 2 ≤ N) (r : E → R) (s : E → S)
    (q : I → E) (hr : ∀ v, #{i | r (q i) = v} = N)
    (hs : ∀ v, #{i | s (q i) = v} = N) (z : I → ℝ) :
    (N.choose 2 : ℝ) ^ (Fintype.card R + Fintype.card S) ≤
      stage N (rowV S r) (colV R s) q ∅ univ z 0 := by
  let a (i : I) := r (q i)
  let b (i : I) := s (q i)
  have h := initial_pair 2 N (by omega) hn a b hr hs z
  refine h.trans_eq ?_
  have empty : tally q ∅ = (fun _ => 0) := by funext e; simp [tally]
  unfold stage
  rw [empty, pack_zero N hn, sum_filter, ← univ_product_univ, sum_product]
  change _ = loose (rowV S a) z univ (loose (colV R b) (fun i => -z i) univ finish) 0
  simp only [loose,powerset_univ,zero_add,mul_sum,sum_neg_distrib]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro B _
  rw [initial_finish]
  by_cases h : (∀ v, #{i ∈ A | a i = v} = 2) ∧ (∀ v, #{i ∈ B | b i = v} = 2)
  · simp only [if_pos h,sub_eq_add_neg,Real.exp_add,mul_one]
  · simp only [if_neg h,mul_zero]

private theorem matched_bound (N : ℕ) (hn : 2 ≤ N) (r : E → R) (s : E → S)
    (q : I → E) (hr : ∀ v, #{i | r (q i) = v} = N)
    (hs : ∀ v, #{i | s (q i) = v} = N) :
    (N.choose 2 : ℝ) ^ (Fintype.card R + Fintype.card S) ≤
      pack N (rowV S r) (colV R s) univ (tally q univ) 0 := by
  refine all_stages N hn side (rowV S r) (colV R s) (fun _ => by change false ≠ true; decide) q ?_ _
    (initial_bound N hn r s q hr hs)
  rintro (v | v)
  · simpa [slots_apply,rowV,colV] using hr v
  · simpa [slots_apply,rowV,colV] using hs v

private theorem flow_margins (r : E → R) (s : E → S) (b : E → ℕ)
    (hb : ∀ v, flow (rowV S r) (colV R s) univ b v = 2) :
    (∀ v, (∑ e : {e // r e = v}, b e.val) = 2) ∧
    (∀ v, (∑ e : {e // s e = v}, b e.val) = 2) := by
  constructor
  · intro v
    let U := univ.filter fun e => r e = v
    have hm (e) : e ∈ U ↔ r e = v := by simp [U]
    rw [← Finset.sum_subtype U hm b]
    have h := hb (Sum.inl v)
    simpa [U,flow,Finset.sum_apply,pile,rowV,colV,sum_filter,eq_comm] using h
  · intro v
    let U := univ.filter fun e => s e = v
    have hm (e) : e ∈ U ↔ s e = v := by simp [U]
    rw [← Finset.sum_subtype U hm b]
    have h := hb (Sum.inr v)
    simpa [U,flow,Finset.sum_apply,pile,rowV,colV,sum_filter,eq_comm] using h

set_option maxHeartbeats 1200000 in
private theorem cover_bound (N : ℕ) (r : E → R) (s : E → S) (b : E → ℕ)
    (g : Ω → E → ℕ)
    (hc : ∀ z : E → ℕ, (∀ v, (∑ e : {e // r e = v}, z e.val) = 2) →
      (∀ v, (∑ e : {e // s e = v}, z e.val) = 2) →
      (∀ e, z e ≤ b e) → ∃ j, ∀ e, g j e = z e) :
    pack N (rowV S r) (colV R s) univ b 0 ≤ ∑ j, ∏ e, cell N (b e) (g j e) := by
  let wt (z : E → ℕ) := ∏ e, cell N (b e) (z e)
  let ok (z : E → Fin 3) (j : Ω) := ∀ e, g j e = (z e).val
  have pos (z) : 0 ≤ wt z := prod_nonneg fun _ _ => by unfold cell; positivity
  have pos' (z j) : 0 ≤ if ok z j then wt (g j) else 0 := by
    split
    · exact pos _
    · exact le_rfl
  unfold pack
  calc
    _ ≤ ∑ z ∈ vectors (univ : Finset E), ∑ j, if ok z j then wt (g j) else 0 := by
      apply sum_le_sum
      intro z _
      let y (e : E) := (z e).val
      let F := flow (rowV S r) (colV R s) univ y
      have nn := sum_nonneg (s := univ) fun j _ => pos' z j
      change wt y * finish (0 + F) ≤ _
      rw [zero_add]
      by_cases hf : ∀ v, F v = 2
      · have hfinish := finish_yes F hf
        rw [hfinish,mul_one]
        by_cases hle : ∀ e, y e ≤ b e
        · obtain ⟨hr,hs⟩ := flow_margins r s y hf
          obtain ⟨j,hj⟩ := hc y hr hs hle
          have he : g j = y := funext hj
          have h₁ := single_le_sum (f := fun i => if ok z i then wt (g i) else 0)
            (fun i _ => pos' z i) (mem_univ j)
          rwa [if_pos (show ok z j from hj),he] at h₁
        · obtain ⟨e,he⟩ := not_forall.mp hle
          have ez : wt y = 0 := by
            unfold wt
            apply prod_eq_zero (mem_univ e)
            simp [cell,Nat.choose_eq_zero_of_lt (lt_of_not_ge he)]
          rw [ez]
          exact nn
      · have hfinish := finish_no F hf
        rw [hfinish,mul_zero]
        exact nn
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      let H := (vectors (univ : Finset E)).filter fun z => ok z j
      have ch : H.card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        have ax : ok x j := (mem_filter.mp hx).2
        have ay : ok y j := (mem_filter.mp hy).2
        exact funext fun e => Fin.ext ((ax e).symm.trans (ay e))
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      change (H.card : ℝ) * wt (g j) ≤ wt (g j)
      exact (mul_le_mul_of_nonneg_right (show (H.card : ℝ) ≤ 1 by exact_mod_cast ch)
        (pos _)).trans_eq (one_mul _)

end Evaluation

private theorem slot_count {E : Type} [Fintype E] [DecidableEq E] (b : E → ℕ) (e : E) :
    #{i : (Σ a : E, Fin (b a)) | i.1 = e} = b e := by
  rw [card_eq_sum_ones, sum_filter, Fintype.sum_sigma, sum_eq_single e]
  · simp
  · intro j _ h
    simp [h]
  · simp

private theorem count_vertex {I E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (q : I → E) (r : E → V) (A : Finset I) (v : V) :
    (∑ e : {e // r e = v}, #{i ∈ A | q i = e.val}) = #{i ∈ A | r (q i) = v} := by
  let B := univ.filter fun e => r e = v
  have hB (e : E) : e ∈ B ↔ r e = v := by simp [B]
  calc
    _ = ∑ e ∈ B, #{i ∈ A | q i = e} := by
      symm
      exact Finset.sum_subtype B hB (fun e => #{i ∈ A | q i = e})
    _ = _ := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact congrArg Finset.card (Finset.filter_congr fun i _ => hB (q i))

set_option maxHeartbeats 1000000 in
private theorem count_bound {E R S Ω : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] [Fintype Ω]
    (N : ℕ) (hn : 2 ≤ N) (b : E → ℕ) (r : E → R) (s : E → S)
    (hr : ∀ v, (∑ e : {e // r e = v}, b e.val) = N)
    (hs : ∀ v, (∑ e : {e // s e = v}, b e.val) = N)
    (g : Ω → E → ℕ)
    (hc : ∀ z : E → ℕ, (∀ v, (∑ e : {e // r e = v}, z e.val) = 2) →
      (∀ v, (∑ e : {e // s e = v}, z e.val) = 2) →
      (∀ e, z e ≤ b e) → ∃ j, ∀ e, g j e = z e) :
    (N.choose 2 : ℚ) ^ (Fintype.card R + Fintype.card S) ≤
      ∑ j, ∏ e, (N.choose 2 : ℚ) * ((b e).choose (g j e) : ℚ) /
        ((N - b e).choose (2 - g j e) : ℚ) := by
  let I := Σ e : E, Fin (b e)
  let q : I → E := fun i => i.1
  have hb (e) : #{i | q i = e} = b e := slot_count b e
  have hrow (v) : #{i | r (q i) = v} = N := by
    rw [← count_vertex q r univ]
    simpa only [hb] using hr v
  have hcol (v) : #{i | s (q i) = v} = N := by
    rw [← count_vertex q s univ]
    simpa only [hb] using hs v
  have closed := matched_bound N hn r s q hrow hcol
  have ht : tally q univ = b := funext hb
  rw [ht] at closed
  have h := closed.trans (cover_bound N r s b g hc)
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_pow, Rat.cast_sum, Rat.cast_prod, Rat.cast_div, Rat.cast_mul,
    Rat.cast_natCast, cell] using h

/-! Incidence conversion. The multiset lemmas in this section are taken
from @edjez's proof of the balanced case, with the member subtypes inlined. -/

section Incidence
variable {E : Type*} {T : Multiset (Multiset E)} {U : Multiset E}

private theorem mem_total {v : Multiset E} (hTU : T.sum = U) (hv : v ∈ T) {e : E}
    (he : e ∈ v) : e ∈ U := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons]
  exact Multiset.mem_add.mpr (Or.inl he)

private theorem exists_block {e : E} (he : e ∈ T.sum) : ∃ v ∈ T, e ∈ v := by
  induction T using Multiset.induction_on with
  | empty => simp at he
  | cons v T ih =>
    rcases Multiset.mem_add.mp (Multiset.sum_cons v T ▸ he) with hv | ht
    · exact ⟨v, Multiset.mem_cons_self _ _, hv⟩
    · obtain ⟨w, hw, hew⟩ := ih ht
      exact ⟨w, Multiset.mem_cons_of_mem hw, hew⟩

private theorem eq_block_of_mem {v w : Multiset E} {e : E} (hTU : T.sum = U)
    (hU : U.Nodup) (hv : v ∈ T) (hw : w ∈ T) (hev : e ∈ v) (hew : e ∈ w) : v = w := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons] at hU
  rcases Multiset.mem_cons.mp hw with rfl | hw
  · rfl
  · exact (Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hU) hev
      (mem_total rfl hw hew)).elim

private theorem block_nodup {v : Multiset E} (hTU : T.sum = U) (hU : U.Nodup) (hv : v ∈ T) :
    v.Nodup := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons] at hU
  exact (Multiset.nodup_add.mp hU).1

private theorem blocks_nodup (hTU : T.sum = U) (hU : U.Nodup)
    (hNonempty : ∀ v ∈ T, v ≠ 0) : T.Nodup := by
  subst U
  induction T using Multiset.induction_on with
  | empty => exact Multiset.nodup_zero
  | cons v T ih =>
    rw [Multiset.sum_cons] at hU
    obtain ⟨_, hT, hDisjoint⟩ := Multiset.nodup_add.mp hU
    refine Multiset.nodup_cons.mpr ⟨?_, ih (fun w hw =>
      hNonempty w (Multiset.mem_cons_of_mem hw)) hT⟩
    intro hv
    obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero
      (hNonempty v (Multiset.mem_cons_self _ _))
    exact Multiset.disjoint_left.mp hDisjoint he (mem_total rfl hv he)

variable [DecidableEq E]

private theorem members_card (m : Multiset E) (hm : m.Nodup) : Fintype.card ({e // e ∈ m}) = m.card :=
  Fintype.card_of_subtype (p := fun e => e ∈ m) ⟨m, hm⟩ fun _ => Iff.rfl

private theorem members_prod {A : Type*} [CommMonoid A] (m : Multiset E) (hm : m.Nodup)
    (f : E → A) : (∏ i : {e // e ∈ m}, f i.val) = (m.map f).prod := by
  rw [Finset.prod_mem_multiset m (fun i => f i.val) f (fun _ => rfl),
    ← Multiset.toFinset_eq hm]
  rfl

private theorem members_sum {A : Type*} [AddCommMonoid A] (m : Multiset E) (hm : m.Nodup)
    (f : E → A) : (∑ i : {e // e ∈ m}, f i.val) = (m.map f).sum := by
  rw [Finset.sum_mem_multiset m (fun i => f i.val) f (fun _ => rfl),
    ← Multiset.toFinset_eq hm]
  rfl

set_option maxHeartbeats 1000000 in
private theorem partition_map (hTU : T.sum = U) (hU : U.Nodup) :
    ∃ q : {e // e ∈ U} → {v // v ∈ T},
      (∀ e, e.val ∈ (q e).val) ∧
      (∀ v, #{e | q e = v} = v.val.card) ∧
      ∀ (v : {v // v ∈ T}) (z : E → ℕ),
        (∑ i : {e // q e = v}, z i.val.val) = (v.val.map z).sum := by
  have has (e : {e // e ∈ U}) : ∃ v ∈ T, e.val ∈ v :=
    exists_block (show e.val ∈ T.sum from hTU.symm ▸ e.property)
  let q (e : {e // e ∈ U}) : {v // v ∈ T} := ⟨(has e).choose, (has e).choose_spec.1⟩
  have mem (e : {e // e ∈ U}) : e.val ∈ (q e).val := (has e).choose_spec.2
  have loc (e : {e // e ∈ U}) (v : {v // v ∈ T}) : e.val ∈ v.val ↔ q e = v := by
    constructor
    · intro he
      exact Subtype.ext (eq_block_of_mem hTU hU (q e).property v.property (mem e) he)
    · rintro rfl
      exact mem e
  let iso (v : {v // v ∈ T}) : {e // q e = v} ≃ {e // e ∈ v.val} :=
    { toFun := fun i => ⟨i.val.val, (loc i.val v).mpr i.property⟩
      invFun := fun i =>
        let edge : {e // e ∈ U} := ⟨i.val, mem_total hTU v.property i.property⟩
        ⟨edge, (loc edge v).mp i.property⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  refine ⟨q, mem, ?_, ?_⟩
  · intro v
    rw [← Fintype.card_subtype (fun e => q e = v)]
    exact (Fintype.card_congr (iso v)).trans (members_card _ (block_nodup hTU hU v.property))
  · intro v z
    rw [← members_sum v.val (block_nodup hTU hU v.property) z]
    exact Fintype.sum_equiv (iso v) _ _ (fun _ => rfl)

end Incidence

set_option maxHeartbeats 1800000 in
/-- The coverage assumption suffices even with repeated enumerator entries. -/
private theorem reduce_network (N : ℕ) (hn : 4 < N)
    (E Ω : Type) [Fintype Ω] (R S : Multiset (Multiset E))
    (b : E → ℕ) (f : Ω → E → ℕ) :
    let margin (z : E → ℕ) (m : ℕ) := ∀ t ∈ R + S, (t.map z).sum = m
    let legal (z : E → ℕ) := margin z 2 ∧ ∀ e ∈ R.sum, z e ≤ b e
    R.sum = S.sum → R.sum.Nodup →
    (∀ r ∈ R, ∀ s ∈ S, Set.Subsingleton {e | e ∈ r ∧ e ∈ s}) → margin b N →
    (∀ t ∈ R + S, t.card ≤ 3) →
    (∀ z, legal z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
    (N.choose 2 : ℚ) ^ (R.card + S.card) ≤
      ∑ i, (R.sum.map fun e => (N.choose 2 : ℚ) *
        ((b e).choose (f i e) : ℚ) / ((N - b e).choose (2 - f i e) : ℚ)).prod := by
  classical
  intro margin legal hRS hnd _ hcap _ cover
  let Edge := {e // e ∈ R.sum}
  let cap (e : Edge) := b e.val
  let g (i : Ω) (e : Edge) := f i e.val
  obtain ⟨r, _, _, rs⟩ := partition_map (T := R) rfl hnd
  obtain ⟨s, _, _, ss⟩ := partition_map (T := S) hRS.symm hnd
  have hr (v) : (∑ e : {e // r e = v}, cap e.val) = N :=
    (rs v b).trans (hcap _ (Multiset.mem_add.mpr (Or.inl v.property)))
  have hs (v) : (∑ e : {e // s e = v}, cap e.val) = N :=
    (ss v b).trans (hcap _ (Multiset.mem_add.mpr (Or.inr v.property)))
  have full (x : Edge → ℕ) (hx : ∀ v, (∑ e : {e // r e = v}, x e.val) = 2)
      (hy : ∀ v, (∑ e : {e // s e = v}, x e.val) = 2)
      (hz : ∀ e, x e ≤ cap e) : ∃ j, ∀ e, g j e = x e := by
    let z (e : E) := if h : e ∈ R.sum then x ⟨e,h⟩ else 0
    have val (e : Edge) : z e.val = x e := by simp [z, e.property]
    have ok : legal z := by
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases Multiset.mem_add.mp ht with hr' | hs'
        · refine (rs ⟨t,hr'⟩ z).symm.trans (Eq.trans ?_ (hx ⟨t,hr'⟩))
          exact Finset.sum_congr rfl fun i _ => val i.val
        · refine (ss ⟨t,hs'⟩ z).symm.trans (Eq.trans ?_ (hy ⟨t,hs'⟩))
          exact Finset.sum_congr rfl fun i _ => val i.val
      · intro e he
        exact (val ⟨e,he⟩).trans_le (hz ⟨e,he⟩)
    obtain ⟨j,hj⟩ := cover z ok
    exact ⟨j, fun e => (hj e.val e.property).trans (val e)⟩
  have nonempty (t : Multiset E) (ht : t ∈ R + S) : t ≠ 0 := by
    intro h
    have hh := hcap t ht
    change (t.map b).sum = N at hh
    simp only [h, Multiset.map_zero, Multiset.sum_zero] at hh
    omega
  have cardR : Fintype.card {v // v ∈ R} = R.card :=
    members_card R (blocks_nodup rfl hnd fun v hv =>
      nonempty v (Multiset.mem_add.mpr (Or.inl hv)))
  have cardS : Fintype.card {v // v ∈ S} = S.card :=
    members_card S (blocks_nodup hRS.symm hnd fun v hv =>
      nonempty v (Multiset.mem_add.mpr (Or.inr hv)))
  have h := count_bound N (by omega) cap r s hr hs g full
  rw [cardR, cardS] at h
  refine h.trans_eq (sum_congr rfl ?_)
  intro i _
  exact members_prod R.sum hnd (fun e => (N.choose 2 : ℚ) *
    ((b e).choose (f i e) : ℚ) / ((N - b e).choose (2 - f i e) : ℚ))

end

end TwoSelection

theorem OMA.solution : OMA.R_mo_198423_R1_H2_R1.H1 := by
  intro N hn E Ω _ R S b f margin legal hRS hnd simple hcap hdeg _ cover
  exact TwoSelection.reduce_network N hn E Ω R S b f hRS hnd simple hcap hdeg cover
