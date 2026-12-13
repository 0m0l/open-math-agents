import OMAStatements.S_mo_127040

open scoped BigOperators
open OMA.S_mo_127040


open Filter Set
open scoped BigOperators Topology

namespace PrimeProgressionDensity

private theorem prime_nth_pos (n : ℕ) : 0 < Nat.nth Nat.Prime n :=
  (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n).pos

private theorem nth_reciprocals_not_summable :
    ¬ Summable (fun n : ℕ => (1 : ℝ) / Nat.nth Nat.Prime n) := by
  let E : ℕ ≃ Nat.Primes :=
    (@Nat.Subtype.orderIsoOfNat (Set.ofPred Nat.Prime)
      Nat.infinite_setOfPred_prime.to_subtype).toEquiv
  intro h
  apply Nat.Primes.not_summable_one_div
  apply (E.summable_iff).mp
  change Summable (fun n : ℕ => (1 : ℝ) / ((E n : Nat.Primes) : ℕ))
  have he (n : ℕ) : ((E n : Nat.Primes) : ℕ) = Nat.nth Nat.Prime n :=
    (Nat.nth_apply_eq_orderIsoOfNat Nat.infinite_setOfPred_prime n).symm
  simpa only [he] using h

private theorem progression_reciprocals_not_summable (a d : ℕ) (hd : 0 < d) :
    ¬ Summable (fun k : ℕ => (1 : ℝ) / Nat.nth Nat.Prime (a + d * k)) := by
  let : NeZero d := ⟨hd.ne'⟩
  let E := Nat.divModEquiv d
  let f := fun k : ℕ => (1 : ℝ) / Nat.nth Nat.Prime (a + d * k)
  intro h
  apply nth_reciprocals_not_summable
  apply (summable_nat_add_iff a).mp
  rw [← E.symm.summable_iff]
  have hs : Summable (fun p : ℕ × Fin d => f p.1) := by
    apply (summable_prod_of_nonneg (by intro p; dsimp [f]; positivity)).2
    refine ⟨fun _ => Summable.of_finite, ?_⟩
    simpa [tsum_fintype, f] using h.mul_left (d : ℝ)
  change Summable (fun p : ℕ × Fin d => (1 : ℝ) / Nat.nth Nat.Prime (E.symm p + a))
  apply hs.of_nonneg_of_le (fun _ => by positivity)
  intro p
  apply one_div_le_one_div_of_le
  · exact_mod_cast prime_nth_pos _
  · exact_mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime
      (show a + d * p.1 ≤ E.symm p + a by
        change a + d * p.1 ≤ (p.1 * d + p.2.val) + a
        rw [Nat.mul_comm d p.1]
        omega)

noncomputable def avoiders (p : ℕ → ℕ) (M : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 M).filter (fun n => ∀ j, ¬ p j ∣ n)

private theorem avoiders_card_le (p : ℕ → ℕ) (hp : ∀ j, Nat.Prime (p j))
    (hi : Function.Injective p) (k M : ℕ) :
    (avoiders p M).card ≤
      (M / (∏ i : Fin k, p i) + 1) * ∏ i : Fin k, (p i - 1) := by
  classical
  let Q := ∏ i : Fin k, p i
  have hQ : 0 < Q := Finset.prod_pos (fun i _ => (hp i).pos)
  let (i : Fin k) : NeZero (p i) := ⟨(hp i).ne_zero⟩
  let F (i : Fin k) := {j : Fin (p i) // j ≠ 0}
  have hc (i : Fin k) : Fintype.card (F i) = p i - 1 := by
    simp [F]
  let A := avoiders p M
  have hm (x : A) : x.val ≤ M :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp x.prop).1).2
  have hnon (x : A) (i : Fin k) : x.val % p i ≠ 0 := by
    intro h
    exact (Finset.mem_filter.mp x.prop).2 i (Nat.dvd_of_mod_eq_zero h)
  let map (x : A) : Fin (M / Q + 1) × (∀ i : Fin k, F i) :=
    (⟨x.val / Q, Nat.lt_succ_of_le (Nat.div_le_div_right (hm x))⟩,
      fun i => ⟨⟨x.val % p i, Nat.mod_lt _ (hp i).pos⟩,
        fun h => hnon x i (congrArg Fin.val h)⟩)
  have hcop : Pairwise (fun i j : Fin k => IsCoprime (p i : ℤ) (p j : ℤ)) := by
    intro i j hij
    apply Nat.isCoprime_iff_coprime.2
    apply (hp i).coprime_iff_not_dvd.2
    intro h
    exact hij (Fin.ext (hi ((Nat.dvd_prime (hp j)).mp h |>.resolve_left (hp i).ne_one)))
  have hsame {x y : ℕ} (hxy : x ≤ y) (hq : x / Q = y / Q)
      (hr : ∀ i : Fin k, x % p i = y % p i) : x = y := by
    have hdiv : (Q : ℤ) ∣ (y : ℤ) - x := by
      simpa [Q] using Fintype.prod_dvd_of_coprime hcop
        (z := (y : ℤ) - x) (fun i => Nat.modEq_iff_dvd.mp (hr i))
    have hd : Q ∣ y - x := by
      exact_mod_cast (show (Q : ℤ) ∣ ((y - x : ℕ) : ℤ) by rwa [Nat.cast_sub hxy])
    have hlt : y - x < Q := by
      have hx := Nat.mod_add_div x Q
      have hy := Nat.mod_add_div y Q
      rw [hq] at hx
      have := Nat.mod_lt y hQ
      omega
    have hzero : y - x = 0 :=
      Nat.eq_zero_of_dvd_of_lt hd hlt
    omega
  have hinj : Function.Injective map := by
    intro x y h
    have hq : x.val / Q = y.val / Q := congrArg (fun z => z.1.val) h
    have hr (i : Fin k) : x.val % p i = y.val % p i :=
      congrArg (fun z => (z.2 i).val.val) h
    apply Subtype.ext
    rcases le_total x.val y.val with hle | hle
    · exact hsame hle hq hr
    · exact (hsame hle hq.symm (fun i => (hr i).symm)).symm
  have hb := Fintype.card_le_of_injective map hinj
  simpa only [A, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_pi, hc, Q] using hb

theorem tendsto_avoiders (a d D : ℕ) (hd : 0 < d) :
    Tendsto (fun X : ℕ => ((avoiders (fun j => Nat.nth Nat.Prime (a + d * j))
      (D * X)).card : ℝ) / X) atTop (𝓝 0) := by
  classical
  let p := fun j => Nat.nth Nat.Prime (a + d * j)
  have hp (j) : Nat.Prime (p j) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hi : Function.Injective p := by
    intro i j h
    have hh := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hh)
  let f := fun j => (1 : ℝ) / p j
  have hfn (j) : 0 ≤ f j := by dsimp [f]; positivity
  have hsum : Tendsto (fun k => ∑ j ∈ Finset.range k, f j) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hfn).mp
      (progression_reciprocals_not_summable a d hd)
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hsum
  refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall (fun X =>
    hc.trans_le (by positivity)), fun ε hε => ?_⟩
  have hε' : 0 < ε / ((D : ℝ) + 1) := div_pos hε (by positivity)
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hexp).2 _ hε').exists
  let Q := ∏ i : Fin k, p i
  let L := ∏ i : Fin k, (p i - 1)
  have hQ : 0 < Q := Finset.prod_pos fun i _ => (hp i).pos
  have hfactor (i : ℕ) : (((p i - 1 : ℕ) : ℝ) / p i) = 1 - f i := by
    have hp0 : (p i : ℝ) ≠ 0 := by exact_mod_cast (hp i).ne_zero
    rw [Nat.cast_sub (hp i).one_le]
    simp only [Nat.cast_one, f]
    field_simp
  have hprod : (L : ℝ) / Q < ε / ((D : ℝ) + 1) := by
    calc
      (L : ℝ) / Q = ∏ i : Fin k, (((p i - 1 : ℕ) : ℝ) / p i) := by
        simp [L, Q, Finset.prod_div_distrib]
      _ = ∏ i : Fin k, (1 - f i) := by simp only [hfactor]
      _ ≤ Real.exp (- ∑ j ∈ Finset.range k, f j) := by
        rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib, Real.exp_sum]
        refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
        · rw [← hfactor]
          positivity
        · exact Real.one_sub_le_exp_neg (f i)
      _ < ε / ((D : ℝ) + 1) := hk
  refine eventually_atTop.2 ⟨Q, fun X hX => ?_⟩
  have hX0 : 0 < X := hQ.trans_le hX
  have hXr : 0 < (X : ℝ) := by exact_mod_cast hX0
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hb : ((avoiders p (D * X)).card : ℝ) ≤
      ((D * X / Q + 1 : ℕ) : ℝ) * L := by
    exact_mod_cast avoiders_card_le p hp hi k (D * X)
  have hdiv : (((D * X / Q + 1 : ℕ) : ℝ) * Q) ≤ ((D : ℝ) + 1) * X := by
    have h : (D * X / Q + 1) * Q ≤ (D + 1) * X := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) hX
    exact_mod_cast h
  have hcard : ((avoiders p (D * X)).card : ℝ) * Q ≤
      (((D : ℝ) + 1) * X) * L := by
    calc
      _ ≤ (((D * X / Q + 1 : ℕ) : ℝ) * L) * Q :=
        mul_le_mul_of_nonneg_right hb hQr.le
      _ = ((((D * X / Q + 1 : ℕ) : ℝ) * Q) * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hdiv (by positivity)
  change ((avoiders p (D * X)).card : ℝ) / X < ε
  apply (div_lt_iff₀ hXr).2
  apply (lt_of_le_of_lt (show ((avoiders p (D * X)).card : ℝ) ≤
      (((D : ℝ) + 1) * X) * L / Q from (le_div_iff₀ hQr).2 hcard))
  calc
    _ = (((D : ℝ) + 1) * (L / Q)) * X := by ring
    _ < ε * X := by
      apply mul_lt_mul_of_pos_right _ hXr
      simpa [mul_comm] using
        (lt_div_iff₀ (show 0 < (D : ℝ) + 1 by positivity)).mp hprod

end PrimeProgressionDensity

namespace OMA.P_mo_127040

private theorem isoRefl (t : Tree) : Iso t t := by
  induction t with
  | node k f ih => exact ⟨Equiv.refl _, ih⟩

private theorem isoSymm {t u : Tree} (h : Iso t u) : Iso u t := by
  induction t generalizing u with
  | node k f ih =>
    cases u with
    | node l g =>
      obtain ⟨e, he⟩ := h
      refine ⟨e.symm, fun i => ?_⟩
      exact ih (e.symm i) (by simpa using he (e.symm i))

private theorem isoTrans {t u v : Tree} (h : Iso t u) (j : Iso u v) : Iso t v := by
  induction t generalizing u v with
  | node k f ih =>
    cases u with
    | node l g =>
      cases v with
      | node m p =>
        obtain ⟨e, he⟩ := h
        obtain ⟨d, hd⟩ := j
        exact ⟨e.trans d, fun i => ih i (he i) (hd (e i))⟩

private theorem isoNodes {t u : Tree} (h : Iso t u) : nodes t = nodes u := by
  induction t generalizing u with
  | node k f ih =>
    cases u with
    | node l g =>
      obtain ⟨e, he⟩ := h
      simp only [nodes]
      congr 1
      calc
        (∑ i, nodes (f i)) = ∑ i, nodes (g (e i)) :=
          Finset.sum_congr rfl (fun i _ => ih i (he i))
        _ = ∑ j, nodes (g j) := Equiv.sum_comp e (fun j => nodes (g j))

private theorem nodesChild {k : ℕ} (f : Fin k → Tree) (i : Fin k) :
    nodes (f i) < nodes (.node k f) := by
  have h : nodes (f i) ≤ ∑ j, nodes (f j) :=
    Finset.single_le_sum (f := fun j => nodes (f j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [nodes]
  omega

private theorem hasNodes {a t : Tree} (h : Has a t) : nodes a ≤ nodes t := by
  induction t with
  | node k f ih =>
    rcases h with h | ⟨i, hi⟩
    · exact (isoNodes h).ge
    · exact (ih i hi).trans (nodesChild f i).le

private theorem hasAtRoot {a t : Tree} (h : nodes t ≤ nodes a) :
    Has a t ↔ Iso t a := by
  cases t with
  | node k f =>
    constructor
    · rintro (hr | ⟨i, hi⟩)
      · exact hr
      · exact False.elim ((not_le_of_gt ((nodesChild f i).trans_le h)) (hasNodes hi))
    · exact Or.inl

private theorem hasIso {a t u : Tree} (h : Iso t u) : Has a t ↔ Has a u := by
  induction t generalizing u with
  | node k f ih =>
    cases u with
    | node l g =>
      obtain ⟨e, he⟩ := h
      have hh : Iso (.node k f) (.node l g) := ⟨e, he⟩
      constructor
      · rintro (ht | ⟨i, hi⟩)
        · exact Or.inl (isoTrans (isoSymm hh) ht)
        · exact Or.inr ⟨e i, (ih i (he i)).mp hi⟩
      · rintro (hu | ⟨j, hj⟩)
        · exact Or.inl (isoTrans hh hu)
        · exact Or.inr ⟨e.symm j, (ih (e.symm j) (he (e.symm j))).mpr (by simpa using hj)⟩

private noncomputable def replace (a b : Tree) : Tree → Tree
  | .node k f =>
    open Classical in
    if nodes a < nodes (.node k f) then .node k (fun i => replace a b (f i))
    else if Iso (.node k f) a then b
    else if Iso (.node k f) b then a
    else .node k f

open Classical in
private theorem replaceSmall (a b t : Tree) (h : nodes t ≤ nodes a) :
    replace a b t = if Iso t a then b else if Iso t b then a else t := by
  cases t
  rw [replace, if_neg (not_lt_of_ge h)]

private theorem replaceLarge (a b : Tree) {k : ℕ} (f : Fin k → Tree)
    (h : nodes a < nodes (.node k f)) :
    replace a b (.node k f) = .node k (fun i => replace a b (f i)) := by
  rw [replace, if_pos h]

private theorem replaceNodes {a b : Tree} (hs : nodes a = nodes b) (t : Tree) :
    nodes (replace a b t) = nodes t := by
  induction t with
  | node k f ih =>
    by_cases h : nodes a < nodes (.node k f)
    · rw [replaceLarge a b f h]
      simp only [nodes, ih]
    · rw [replaceSmall a b _ (Nat.le_of_not_gt h)]
      split_ifs with ha hb
      · exact hs.symm.trans (isoNodes ha).symm
      · exact hs.trans (isoNodes hb).symm
      · rfl

private theorem replaceIso {a b t u : Tree} (h : Iso t u) :
    Iso (replace a b t) (replace a b u) := by
  induction t generalizing u with
  | node k f ih =>
    cases u with
    | node l g =>
      have hsz := isoNodes h
      by_cases hl : nodes a < nodes (.node k f)
      · rw [replaceLarge a b f hl, replaceLarge a b g (hsz ▸ hl)]
        obtain ⟨e, he⟩ := h
        exact ⟨e, fun i => ih i (he i)⟩
      · have hla : Iso (.node k f) a ↔ Iso (.node l g) a :=
          ⟨isoTrans (isoSymm h), isoTrans h⟩
        have hlb : Iso (.node k f) b ↔ Iso (.node l g) b :=
          ⟨isoTrans (isoSymm h), isoTrans h⟩
        rw [replaceSmall a b _ (Nat.le_of_not_gt hl),
          replaceSmall a b _ (hsz ▸ Nat.le_of_not_gt hl)]
        classical
        rw [hla, hlb]
        split_ifs
        · exact isoRefl _
        · exact isoRefl _
        · exact h

private theorem replaceTwice {a b : Tree} (hs : nodes a = nodes b) (t : Tree) :
    Iso (replace a b (replace a b t)) t := by
  induction t with
  | node k f ih =>
    by_cases hl : nodes a < nodes (.node k f)
    · have hl' : nodes a < nodes (.node k (fun i => replace a b (f i))) := by
        simp only [nodes, replaceNodes hs]
        exact hl
      rw [replaceLarge a b f hl, replaceLarge a b _ hl']
      exact ⟨Equiv.refl _, ih⟩
    · rw [replaceSmall a b _ (Nat.le_of_not_gt hl)]
      split_ifs with ha hb
      · rw [replaceSmall a b b hs.ge]
        split_ifs with hba
        · exact isoTrans hba (isoSymm ha)
        · exact isoSymm ha
        · exact (‹¬Iso b b› (isoRefl b)).elim
      · rw [replaceSmall a b a le_rfl, if_pos (isoRefl a)]
        exact isoSymm hb
      · rw [replaceSmall a b _ (Nat.le_of_not_gt hl), if_neg ha, if_neg hb]
        exact isoRefl _

private theorem replaceHas {a b : Tree} (hs : nodes a = nodes b) (t : Tree) :
    Has b (replace a b t) ↔ Has a t := by
  induction t with
  | node k f ih =>
    by_cases hl : nodes a < nodes (.node k f)
    · have h₁ : ¬ Iso (.node k f) a := fun h => (ne_of_gt hl) (isoNodes h)
      have h₂ : ¬ Iso (replace a b (.node k f)) b := by
        intro h
        have he := isoNodes h
        rw [replaceNodes hs, ← hs] at he
        exact (ne_of_gt hl) he
      rw [replaceLarge a b f hl] at h₂ ⊢
      simp only [Has, h₁, h₂, false_or, ih]
    · have hle : nodes (.node k f) ≤ nodes a := Nat.le_of_not_gt hl
      rw [hasAtRoot hle, hasAtRoot (by rw [replaceNodes hs, ← hs]; exact hle),
        replaceSmall a b _ hle]
      split_ifs with ha hb
      · exact iff_of_true (isoRefl _) ha
      · exact iff_of_false (fun hab => ha (isoTrans hb (isoSymm hab))) ha
      · exact iff_of_false hb ha

private noncomputable def replaceQuot (a b : Tree) : UnorderedTree → UnorderedTree :=
  Quot.lift (fun t => Quot.mk Iso (replace a b t)) (fun _ _ h => Quot.sound (replaceIso h))

private noncomputable def hostMap {a b : Tree} (hs : nodes a = nodes b) (n : ℕ) :
    Hosts a n → Hosts b n := fun q =>
  ⟨replaceQuot a b q.1, by
    obtain ⟨t, ht, hn, hp⟩ := q.2
    exact ⟨replace a b t, congrArg (replaceQuot a b) ht,
      (replaceNodes hs t).trans hn, (replaceHas hs t).mpr hp⟩⟩

private noncomputable def hostMapBack {a b : Tree} (hs : nodes a = nodes b) (n : ℕ) :
    Hosts b n → Hosts a n := fun q =>
  ⟨replaceQuot a b q.1, by
    obtain ⟨t, ht, hn, hp⟩ := q.2
    have h := (replaceHas hs (replace a b t)).mp ((hasIso (replaceTwice hs t)).mpr hp)
    exact ⟨replace a b t, congrArg (replaceQuot a b) ht, (replaceNodes hs t).trans hn, h⟩⟩

private theorem replaceQuotTwice {a b : Tree} (hs : nodes a = nodes b) (q : UnorderedTree) :
    replaceQuot a b (replaceQuot a b q) = q := by
  induction q using Quot.ind with
  | mk t => exact Quot.sound (replaceTwice hs t)

private noncomputable def hostsEquiv {a b : Tree} (hs : nodes a = nodes b) (n : ℕ) :
    Hosts a n ≃ Hosts b n :=
  ⟨hostMap hs n, hostMapBack hs n,
    fun q => Subtype.ext (replaceQuotTwice hs q.1),
    fun q => Subtype.ext (replaceQuotTwice hs q.1)⟩

private theorem nodesPos (t : Tree) : 1 ≤ nodes t := by
  cases t
  simp [nodes]

private theorem arityLtNodes (k : ℕ) (f : Fin k → Tree) : k < nodes (.node k f) := by
  have h : (∑ _ : Fin k, (1 : ℕ)) ≤ ∑ i, nodes (f i) :=
    Finset.sum_le_sum (fun i _ => nodesPos (f i))
  simp at h
  simp only [nodes]
  omega

private theorem finiteBound (n : ℕ) : Finite {t : Tree // nodes t ≤ n} := by
  induction n with
  | zero =>
    letI : IsEmpty {t : Tree // nodes t ≤ 0} :=
      ⟨fun t => (Nat.not_succ_le_zero 0) ((nodesPos t.1).trans t.2)⟩
    infer_instance
  | succ n ih =>
    letI := ih
    let C := Σ k : Fin (n+1), Fin k.val → {t : Tree // nodes t ≤ n}
    let encode : {t : Tree // nodes t ≤ n+1} → C
      | ⟨.node k f, h⟩ =>
        ⟨⟨k, (arityLtNodes k f).trans_le h⟩,
          fun i => ⟨f i, by have hi := nodesChild f i; omega⟩⟩
    let decode : C → Tree := fun p => .node p.1.val (fun i => (p.2 i).1)
    have he (t : {t : Tree // nodes t ≤ n+1}) : decode (encode t) = t.1 := by
      rcases t with ⟨⟨k, f⟩, h⟩
      rfl
    exact Finite.of_injective encode (fun x y h =>
      Subtype.ext ((he x).symm.trans ((congrArg decode h).trans (he y))))

private theorem finiteHosts (a : Tree) (n : ℕ) : Finite (Hosts a n) := by
  letI := finiteBound n
  let rawMap : {t : {t : Tree // nodes t ≤ n} // nodes t.1 = n ∧ Has a t.1} →
      Hosts a n := fun t => ⟨Quot.mk Iso t.1.1, t.1.1, rfl, t.2⟩
  apply Finite.of_surjective rawMap
  rintro ⟨q, t, hq, hn, hh⟩
  exact ⟨⟨⟨t, hn.le⟩, hn, hh⟩, Subtype.ext hq⟩

private theorem hasOwn (t : Tree) : Has t t := by
  cases t
  exact Or.inl (isoRefl _)

private theorem hasTrans {a b t : Tree} (hab : Has a b) (hbt : Has b t) : Has a t := by
  induction t with
  | node k f ih =>
    rcases hbt with h | ⟨i, hi⟩
    · exact (hasIso h).mpr hab
    · exact Or.inr ⟨i, ih i hi⟩

private def hasQuot (a : Tree) : UnorderedTree → Prop :=
  Quot.lift (Has a) (fun _ _ h => propext (hasIso h))

private theorem hostsInclusion {a b : Tree} (hab : Has b a) (n : ℕ)
    (w : Tree) (hn : nodes w = n) (hb : Has b w) (ha : ¬ Has a w) :
    Nat.card (Hosts a n) < Nat.card (Hosts b n) := by
  classical
  letI := finiteHosts a n
  letI := finiteHosts b n
  letI := Fintype.ofFinite (Hosts a n)
  letI := Fintype.ofFinite (Hosts b n)
  let includeHost : Hosts a n → Hosts b n := fun q =>
    ⟨q.1, by
      obtain ⟨t, ht, hs, hh⟩ := q.2
      exact ⟨t, ht, hs, hasTrans hab hh⟩⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective includeHost
  · exact fun x y h => Subtype.ext (congrArg (fun q : Hosts b n => q.1) h)
  · intro h
    obtain ⟨⟨q, t, ht, _, hh⟩, he⟩ := h ⟨Quot.mk Iso w, w, rfl, hn, hb⟩
    have hq : q = Quot.mk Iso w := congrArg (fun q : Hosts b n => q.1) he
    have hh' : hasQuot a (Quot.mk Iso t) := hh
    exact ha (Eq.mp (congrArg (hasQuot a) (ht.trans hq)) hh')

private theorem leafNodes : nodes leaf = 1 := by simp [leaf, nodes]

private theorem unaryNodes (t : Tree) : nodes (unary t) = nodes t + 1 := by
  simp [unary, nodes]

private theorem limb18Nodes : nodes limb18 = 6 := by
  rw [limb18, nodes, Fin.sum_univ_three]
  have h₂ : (2 : Fin 3) ≠ 0 := by decide
  norm_num [h₂, leafNodes, unaryNodes]

private theorem limb19Nodes : nodes limb19 = 5 := by
  rw [limb19, unaryNodes, nodes]
  simp [leafNodes]

private def spread (k : ℕ) : Tree :=
  .node (k+2) (Fin.cases limb19 (fun _ => leaf))

private theorem spreadNodes (k : ℕ) : nodes (spread k) = k+7 := by
  simp [spread, nodes, Fin.sum_univ_succ, limb19Nodes, leafNodes]
  omega

private theorem spreadHas (k : ℕ) : Has limb19 (spread k) :=
  Or.inr ⟨0, hasOwn limb19⟩

private theorem spreadAvoids (k : ℕ) : ¬ Has (unary limb19) (spread k) := by
  rintro (h | ⟨i, hi⟩)
  · obtain ⟨e, _⟩ := h
    have he := Fintype.card_congr e
    simp at he
  · have h := hasNodes hi
    rw [unaryNodes, limb19Nodes] at h
    change 6 ≤ nodes (Fin.cases limb19 (fun _ => leaf) i) at h
    refine Fin.cases ?_ (fun j => ?_) i h
    · simp [limb19Nodes]
    · simp [leafNodes]

private theorem strictFrequency (n : ℕ) (hn : 7 ≤ n) :
    Nat.card (Hosts limb18 n) < Nat.card (Hosts limb19 n) := by
  have he : Hosts limb18 n ≃ Hosts (unary limb19) n :=
    hostsEquiv (by rw [limb18Nodes, unaryNodes, limb19Nodes]) n
  rw [Nat.card_congr he]
  have hm : nodes (spread (n-7)) = n := by rw [spreadNodes]; omega
  have hh : Has limb19 (unary limb19) := Or.inr ⟨0, hasOwn limb19⟩
  exact hostsInclusion hh n (spread (n-7)) hm (spreadHas _) (spreadAvoids _)

private theorem leafCode : matula leaf = 1 := by simp [leaf, matula]

private theorem unaryCode (t : Tree) :
    matula (unary t) = Nat.nth Nat.Prime (matula t - 1) := by
  simp [unary, matula]

private theorem limb18Code : matula limb18 = 18 := by
  rw [limb18, matula, Fin.prod_univ_three]
  have h₂ : (2 : Fin 3) ≠ 0 := by decide
  norm_num [h₂, leafCode, unaryCode, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]

private theorem limb19Code : matula limb19 = 19 := by
  have h : matula (.node 3 (fun _ => leaf)) = 8 := by
    rw [matula]
    norm_num [leafCode, Nat.nth_prime_zero_eq_two]
  rw [limb19, unaryCode, h]
  change Nat.nth Nat.Prime 7 = 19
  have hc : Nat.count Nat.Prime 19 = 7 := by decide
  rw [← hc, Nat.nth_count (by decide : Nat.Prime 19)]


private theorem matching_filter_erase (S : Finset ℕ) (a y : ℕ) :
    (S.erase a).filter (· ≤ y) = (S.filter (· ≤ y)).erase a := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_erase]
  tauto

/-- Match both smallest remaining elements and repeat on the residual sets. -/
private theorem matching_of_prefix (C D : Finset ℕ)
    (h : ∀ y : ℕ, (D.filter (· ≤ y)).card ≤ (C.filter (· ≤ y)).card) :
    ∃ m : ℕ → ℕ, Set.InjOn m (↑D : Set ℕ) ∧
      ∀ d ∈ D, m d ∈ C ∧ m d ≤ d := by
  classical
  by_cases hD : D.Nonempty
  · let d := D.min' hD
    have hd : d ∈ D := D.min'_mem hD
    have hDpos : 0 < (D.filter (· ≤ d)).card :=
      Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, le_rfl⟩⟩
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (hDpos.trans_le (h d))
    have hC : C.Nonempty := ⟨z, (Finset.mem_filter.mp hz).1⟩
    let c := C.min' hC
    have hc : c ∈ C := C.min'_mem hC
    have hcd : c ≤ d :=
      (C.min'_le z (Finset.mem_filter.mp hz).1).trans (Finset.mem_filter.mp hz).2
    have ht : ∀ y : ℕ, ((D.erase d).filter (· ≤ y)).card ≤
        ((C.erase c).filter (· ≤ y)).card := by
      intro y
      by_cases hy : d ≤ y
      · have hd' : d ∈ D.filter (· ≤ y) := Finset.mem_filter.mpr ⟨hd, hy⟩
        have hc' : c ∈ C.filter (· ≤ y) := Finset.mem_filter.mpr ⟨hc, hcd.trans hy⟩
        rw [matching_filter_erase, matching_filter_erase,
          Finset.card_erase_of_mem hd', Finset.card_erase_of_mem hc']
        exact Nat.sub_le_sub_right (h y) 1
      · have hz : (D.erase d).filter (· ≤ y) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          have hpy := Finset.mem_filter.mp hp
          exact hy ((D.min'_le p (Finset.mem_erase.mp hpy.1).2).trans hpy.2)
        simp [hz]
    obtain ⟨m, hm, hmc⟩ := matching_of_prefix (C.erase c) (D.erase d) ht
    refine ⟨fun p => if p = d then c else m p, ?_, ?_⟩
    · intro p hp q hq he
      change p ∈ D at hp
      change q ∈ D at hq
      by_cases hp' : p = d
      · by_cases hq' : q = d
        · exact hp'.trans hq'.symm
        · have hqC := (Finset.mem_erase.mp (hmc q (Finset.mem_erase.mpr ⟨hq', hq⟩)).1).1
          simp only [if_pos hp', if_neg hq'] at he
          exact (hqC he.symm).elim
      · by_cases hq' : q = d
        · have hpC := (Finset.mem_erase.mp (hmc p (Finset.mem_erase.mpr ⟨hp', hp⟩)).1).1
          simp only [if_neg hp', if_pos hq'] at he
          exact (hpC he).elim
        · apply hm (Finset.mem_erase.mpr ⟨hp', hp⟩) (Finset.mem_erase.mpr ⟨hq', hq⟩)
          simpa only [if_neg hp', if_neg hq'] using he
    · intro p hp
      by_cases he : p = d
      · subst p
        simpa using And.intro hc hcd
      · have hh := hmc p (Finset.mem_erase.mpr ⟨he, hp⟩)
        simpa only [if_neg he] using And.intro (Finset.mem_erase.mp hh.1).2 hh.2
  · have hD' : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
    subst D
    exact ⟨id, fun _ _ _ _ he => he, by simp⟩
termination_by D.card
decreasing_by exact Finset.card_erase_lt_of_mem hd

private theorem matching_sdiff_prefix (A B : Finset ℕ)
    (h : ∀ y : ℕ, (B.filter (· ≤ y)).card ≤ (A.filter (· ≤ y)).card)
    (y : ℕ) :
    ((B \ A).filter (· ≤ y)).card ≤ ((A \ B).filter (· ≤ y)).card := by
  let I := (A ∩ B).filter (· ≤ y)
  have hIB : I ⊆ B.filter (· ≤ y) := by
    intro p hp
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hp).1).2, (Finset.mem_filter.mp hp).2⟩
  have hIA : I ⊆ A.filter (· ≤ y) := by
    intro p hp
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩
  have hB : (B \ A).filter (· ≤ y) = (B.filter (· ≤ y)) \ I := by
    ext p
    simp only [I, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hA : (A \ B).filter (· ≤ y) = (A.filter (· ≤ y)) \ I := by
    ext p
    simp only [I, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [hA, hB, Finset.card_sdiff_of_subset hIB, Finset.card_sdiff_of_subset hIA]
  exact Nat.sub_le_sub_right (h y) I.card

/-- Replace the prime factors from `B \\ A` by their matched factors from `A \\ B`. -/
theorem matching_substitution (A B : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime)
    (hprefix : ∀ y : ℕ, (B.filter (· ≤ y)).card ≤ (A.filter (· ≤ y)).card) :
    ∃ f : ℕ → ℕ,
      Set.InjOn f {n | n ≠ 0 ∧ ∀ p ∈ A, ¬ p ∣ n} ∧
      (∀ n : ℕ, n ≠ 0 → (∀ p ∈ A, ¬ p ∣ n) →
        f n ≠ 0 ∧ f n ≤ n ∧ ∀ p ∈ B, ¬ p ∣ f n) ∧
      (∀ c ∈ A, ∀ k : ℕ, 0 < k → ∀ n : ℕ, n ≠ 0 →
        (∀ p ∈ A, ¬ p ∣ n) → f n = c ^ k → ∃ d ∈ B \ A, n = d ^ k) := by
  classical
  obtain ⟨m, hm, hmc⟩ := matching_of_prefix (A \ B) (B \ A)
    (matching_sdiff_prefix A B hprefix)
  let g (p : ℕ) : ℕ := if p ∈ B \ A then m p else p
  have hg (p : ℕ) (hp : p ∉ A) (hprime : p.Prime) :
      (g p).Prime ∧ g p ≤ p ∧ g p ∉ B := by
    by_cases h : p ∈ B \ A
    · have hh := Finset.mem_sdiff.mp (hmc p h).1
      simp only [g, if_pos h]
      exact ⟨hA _ hh.1, (hmc p h).2, hh.2⟩
    · have hpB : p ∉ B := fun hB' => h (Finset.mem_sdiff.mpr ⟨hB', hp⟩)
      simp only [g, if_neg h]
      exact ⟨hprime, le_rfl, hpB⟩
  have hgA (p : ℕ) (hp : p ∉ A) (h : g p ∈ A) : p ∈ B \ A := by
    by_contra hf
    exact hp (by simpa only [g, if_neg hf] using h)
  have hginj (p q : ℕ) (hp : p ∉ A) (hq : q ∉ A) (he : g p = g q) : p = q := by
    by_cases hp' : p ∈ B \ A
    · have hgp : g p ∈ A := by
        simpa only [g, if_pos hp'] using (Finset.mem_sdiff.mp (hmc p hp').1).1
      have hq' := hgA q hq (he ▸ hgp)
      exact hm hp' hq' (by simpa only [g, if_pos hp', if_pos hq'] using he)
    · have hq' : q ∉ B \ A := by
        intro hq'
        have hgq : g q ∈ A := by
          simpa only [g, if_pos hq'] using (Finset.mem_sdiff.mp (hmc q hq').1).1
        exact hp' (hgA p hp (he.symm ▸ hgq))
      simpa only [g, if_neg hp', if_neg hq'] using he
  let f (n : ℕ) := (n.primeFactorsList.map g).prod
  have havoid {n p : ℕ} (hn : ∀ q ∈ A, ¬ q ∣ n) (hp : p ∈ n.primeFactorsList) :
      p ∉ A := fun hpA => hn p hpA (Nat.dvd_of_mem_primeFactorsList hp)
  have hfactors (n : ℕ) (hn : ∀ p ∈ A, ¬ p ∣ n) :
      List.Perm (n.primeFactorsList.map g) (f n).primeFactorsList := by
    apply Nat.primeFactorsList_unique rfl
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hg q (havoid hn hq) (Nat.prime_of_mem_primeFactorsList hq)).1
  let r (q : ℕ) := if h : ∃ p, p ∉ A ∧ g p = q then h.choose else 0
  have hr (p : ℕ) (hp : p ∉ A) : r (g p) = p := by
    have he : ∃ q, q ∉ A ∧ g q = g p := ⟨p, hp, rfl⟩
    change (if h : ∃ q, q ∉ A ∧ g q = g p then h.choose else 0) = p
    rw [dif_pos he]
    exact hginj _ _ he.choose_spec.1 hp he.choose_spec.2
  have hrmap (n : ℕ) (hn : ∀ p ∈ A, ¬ p ∣ n) :
      (n.primeFactorsList.map g).map r = n.primeFactorsList := by
    calc
      (n.primeFactorsList.map g).map r = n.primeFactorsList.map id := by
        rw [List.map_map]
        exact List.map_congr_left fun p hp => hr p (havoid hn hp)
      _ = n.primeFactorsList := List.map_id _
  refine ⟨f, ?_, ?_, ?_⟩
  · intro n hn n' hn' he
    have hperm' := (hfactors n' hn'.2).symm
    rw [← he] at hperm'
    have hh := (hfactors n hn.2).trans hperm'
    have hi := hh.map r
    rw [hrmap n hn.2, hrmap n' hn'.2] at hi
    exact Nat.eq_of_perm_primeFactorsList hn.1 hn'.1 hi
  · intro n hn hna
    have hf0 : f n ≠ 0 := by
      intro hz
      change (n.primeFactorsList.map g).prod = 0 at hz
      obtain ⟨q, hq, he⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hz)
      exact (hg q (havoid hna hq) (Nat.prime_of_mem_primeFactorsList hq)).1.ne_zero he
    refine ⟨hf0, ?_, ?_⟩
    · have hh := List.prod_le_prod' (l := n.primeFactorsList) (f := g) (g := id)
        (fun p hp => (hg p (havoid hna hp) (Nat.prime_of_mem_primeFactorsList hp)).2.1)
      simpa only [List.map_id, Nat.prod_primeFactorsList hn] using hh
    · intro p hp hpd
      have hh := (Nat.mem_primeFactorsList_iff_dvd hf0 (hB p hp)).mpr hpd
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ((hfactors n hna).mem_iff.mpr hh)
      exact (hg q (havoid hna hq) (Nat.prime_of_mem_primeFactorsList hq)).2.2 hp
  · intro c hc k hk n hn hna he
    have hperm := hfactors n hna
    rw [he, (hA c hc).primeFactorsList_pow] at hperm
    have hc' : c ∈ List.replicate k c := List.mem_replicate.mpr ⟨hk.ne', rfl⟩
    obtain ⟨d, hd, hdc⟩ := List.mem_map.mp (hperm.mem_iff.mpr hc')
    have hlen : n.primeFactorsList.length = k := by
      simpa only [List.length_map, List.length_replicate] using hperm.length_eq
    have hall : ∀ p ∈ n.primeFactorsList, p = d := by
      intro p hp
      have hgp : g p ∈ List.replicate k c := hperm.mem_iff.mp (List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact hginj p d (havoid hna hp) (havoid hna hd)
        ((List.eq_of_mem_replicate hgp).trans hdc.symm)
    refine ⟨d, hgA d (havoid hna hd) (hdc.symm ▸ hc), ?_⟩
    have hl : n.primeFactorsList = List.replicate k d := by
      simpa only [hlen] using List.eq_replicate_length.mpr hall
    rw [← Nat.prod_primeFactorsList hn, hl, List.prod_replicate]


private theorem powerGap_growth {p q : ℕ} (hpq : p < q) (j : ℕ) :
    (p + j) * p ^ j ≤ q ^ (j + 1) := by
  induction j with
  | zero => simpa using hpq.le
  | succ j ih =>
      have hstep : (p + (j + 1)) * p ≤ (p + j) * q := by
        calc
          (p + (j + 1)) * p ≤ (p + (j + 1)) * p + j := Nat.le_add_right _ _
          _ = (p + j) * (p + 1) := by ring
          _ ≤ (p + j) * q := Nat.mul_le_mul_left _ (by omega)
      calc
        (p + (j + 1)) * p ^ (j + 1) = ((p + (j + 1)) * p) * p ^ j := by
          rw [pow_succ p]
          ring
        _ ≤ ((p + j) * q) * p ^ j := Nat.mul_le_mul_right _ hstep
        _ = ((p + j) * p ^ j) * q := by ring
        _ ≤ q ^ (j + 1) * q := Nat.mul_le_mul_right _ ih
        _ = q ^ (j + 1 + 1) := (pow_succ q (j + 1)).symm

/-- Eventually there are at least `K` exponents with `p^k ≤ B < q^k`. -/
theorem eventual_powerGap {p q : ℕ} (hp : 1 < p) (hpq : p < q) (K : ℕ) :
    ∀ᶠ B : ℕ in Filter.atTop,
      K ≤ ((Finset.range (B + 1)).filter (fun k => 0 < k ∧ p ^ k ≤ B ∧ B < q ^ k)).card := by
  have hq : 1 < q := hp.trans hpq
  filter_upwards [Filter.eventually_ge_atTop (q ^ (p ^ (K + 2) + 1))] with B hB
  have hBpos : 0 < B := (Nat.pow_pos (by omega : 0 < q)).trans_le hB
  have hlog := Nat.le_log_of_pow_le hq hB
  let j := Nat.log q B - 1
  have hj : p ^ (K + 2) ≤ j := by dsimp [j]; omega
  have hlogeq : Nat.log q B = j + 1 := by dsimp [j]; omega
  have hlow : q ^ (j + 1) ≤ B := by
    simpa only [hlogeq] using Nat.pow_log_le_self q hBpos.ne'
  have hu : B < q ^ (j + 2) := by
    simpa only [hlogeq, Nat.succ_eq_add_one, Nat.add_assoc]
      using Nat.lt_pow_succ_log_self hq B
  have hpow : p ^ (j + (K + 2)) ≤ B := by
    calc
      p ^ (j + (K + 2)) = p ^ (K + 2) * p ^ j := by rw [Nat.add_comm, pow_add]
      _ ≤ (p + j) * p ^ j := Nat.mul_le_mul_right _ (by omega)
      _ ≤ q ^ (j + 1) := powerGap_growth hpq j
      _ ≤ B := hlow
  rw [← Finset.card_range K]
  apply Finset.card_le_card_of_injOn (fun i : ℕ => j + 2 + i)
  · intro i hi
    have hiK : i < K := Finset.mem_range.mp hi
    have hpB : p ^ (j + 2 + i) ≤ B :=
      (Nat.pow_le_pow_right (by omega : 0 < p) (by omega)).trans hpow
    have hqB : B < q ^ (j + 2 + i) :=
      hu.trans_le (Nat.pow_le_pow_right (by omega : 0 < q) (by omega))
    have hik : j + 2 + i < p ^ (j + 2 + i) := Nat.lt_pow_self hp
    change j + 2 + i ∈
      (Finset.range (B + 1)).filter (fun k => 0 < k ∧ p ^ k ≤ B ∧ B < q ^ k)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, hpB, hqB⟩
  · intro i _ i' _ he
    change j + 2 + i = j + 2 + i' at he
    omega


private theorem rankPrime_mono (b : Bool) : StrictMono (rankPrime b) :=
  fun _ _ h => Nat.nth_strictMono Nat.infinite_setOfPred_prime
    (Nat.add_lt_add_right h _)

private theorem rankPrime_prime (b : Bool) (i : ℕ) : (rankPrime b i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private theorem rankPrime_odd (i : ℕ) : Odd (rankPrime true i) := by
  apply (rankPrime_prime true i).eq_two_or_odd'.resolve_left
  have h : Nat.nth Nat.Prime 0 < rankPrime true i :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by
      change 0 < i + 1
      omega)
  simpa only [Nat.nth_prime_zero_eq_two] using h.ne'

private theorem rawCode_mono (b : Bool) : StrictMono (rawCode b) := by
  intro i j h
  cases b <;> simp [rawCode] <;> omega

private theorem rawCode_pos (b : Bool) (i : ℕ) : 0 < rawCode b i := by
  cases b <;> simp [rawCode]

private theorem rawCode_odd (i : ℕ) : Odd (rawCode true i) :=
  ⟨i, by simp [rawCode, two_mul]⟩

private theorem rankPrime_gt (b : Bool) (i : ℕ) : rawCode b i < rankPrime b i := by
  induction i with
  | zero => cases b <;> simp [rawCode, rankPrime, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three]
  | succ i ih =>
    have hs : rankPrime b i < rankPrime b i.succ := rankPrime_mono b i.lt_succ_self
    cases b
    · change i + 2 < rankPrime false i.succ
      change i + 1 < rankPrime false i at ih
      omega
    · obtain ⟨k, hk⟩ := rankPrime_odd i
      obtain ⟨l, hl⟩ := rankPrime_odd i.succ
      change 2 * (i + 1) + 1 < rankPrime true i.succ
      change 2 * i + 1 < rankPrime true i at ih
      omega

private theorem codeRank_rawCode (b : Bool) (i : ℕ) : codeRank b (rawCode b i) = i := by
  cases b <;> simp [rawCode, codeRank] <;> omega

private theorem rawCode_codeRank {b : Bool} {n : ℕ}
    (hn : 0 < n) (ho : b = true → Odd n) : rawCode b (codeRank b n) = n := by
  cases b
  · simp [rawCode, codeRank]
    omega
  · obtain ⟨k, hk⟩ := ho rfl
    simp [rawCode, codeRank]
    omega

private theorem reaches_mono {b : Bool} {m n : ℕ} (h : Reaches b m n) : m ≤ n := by
  induction h with
  | seed => exact le_rfl
  | @step i j _ hd ih =>
    have hd' : rankPrime b i ≤ rawCode b j := Nat.le_of_dvd (rawCode_pos b j) hd
    have hl := (rankPrime_gt b i).trans_le hd'
    exact ih.trans ((rawCode_mono b).lt_iff_lt.mp hl).le

private theorem reaches_cases {b : Bool} {m j : ℕ} :
    Reaches b m j ↔ j = m ∨ ∃ i, Reaches b m i ∧ rankPrime b i ∣ rawCode b j := by
  constructor
  · intro h
    cases h with
    | seed => exact Or.inl rfl
    | step hi hd => exact Or.inr ⟨_, hi, hd⟩
  · rintro (rfl | ⟨i, hi, hd⟩)
    · exact .seed
    · exact .step hi hd

open Classical in
private noncomputable def primePrefix (b : Bool) (m B : ℕ) : Finset ℕ :=
  (((Finset.range (Nat.count Nat.Prime (B+1) - if b then 1 else 0)).filter
      (Reaches b m)).image (rankPrime b))

private theorem mem_primePrefix {b : Bool} {m B p : ℕ} :
    p ∈ primePrefix b m B ↔ ∃ i, Reaches b m i ∧ rankPrime b i = p ∧ p ≤ B := by
  classical
  unfold primePrefix
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  have hi (i : ℕ) :
      i < Nat.count Nat.Prime (B+1) - (if b then 1 else 0) ↔ rankPrime b i ≤ B := by
    let d : ℕ := if b then 1 else 0
    have he : i + d < Nat.count Nat.Prime (B+1) ↔ rankPrime b i < B+1 :=
      Nat.lt_nth_iff_count_lt (p := Nat.Prime) Nat.infinite_setOfPred_prime
    change i < Nat.count Nat.Prime (B+1) - d ↔ rankPrime b i ≤ B
    omega
  simp only [hi]
  grind

private theorem card_primePrefix (b : Bool) (m B : ℕ) :
    (primePrefix b m B).card = prefixCount b m (Nat.count Nat.Prime (B+1) - if b then 1 else 0) := by
  classical
  unfold primePrefix prefixCount
  exact Finset.card_image_of_injective _ (rankPrime_mono b).injective

private theorem filter_primePrefix (b : Bool) (m B y : ℕ) :
    (primePrefix b m B).filter (· ≤ y) = primePrefix b m (min B y) := by
  ext p
  simp only [Finset.mem_filter, mem_primePrefix, le_min_iff]
  grind

private theorem primeCutoff_lt (b : Bool) {X : ℕ} (hX : 0 < X) {y : ℕ}
    (hy : y ≤ rawCode b (X-1)) :
    Nat.count Nat.Prime (y+1) - (if b then 1 else 0) < X := by
  have h := rankPrime_gt b (X-1)
  have h' : y+1 ≤ rankPrime b (X-1) := by omega
  have hc := (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mpr h'
  change Nat.count Nat.Prime (y+1) ≤ X-1 + (if b then 1 else 0) at hc
  omega

open Classical in
private noncomputable def forbidden (b : Bool) (m B : ℕ) : Finset ℕ :=
  if b then insert 2 (primePrefix b m B) else primePrefix b m B

private theorem forbidden_prime {b : Bool} {m B p : ℕ} (hp : p ∈ forbidden b m B) :
    p.Prime := by
  cases b <;> simp only [forbidden, Bool.false_eq_true, if_false, if_true, Finset.mem_insert,
    mem_primePrefix] at hp
  · obtain ⟨i, _, rfl, _⟩ := hp
    exact rankPrime_prime _ _
  · rcases hp with rfl | ⟨i, _, rfl, _⟩
    · exact Nat.prime_two
    · exact rankPrime_prime _ _

private theorem two_not_primePrefix (m B : ℕ) : 2 ∉ primePrefix true m B := by
  rintro h
  obtain ⟨i, _, hi, _⟩ := mem_primePrefix.mp h
  obtain ⟨k, hk⟩ := rankPrime_odd i
  omega

private theorem forbidden_domination {b : Bool} {m n B : ℕ}
    (h : ∀ y ≤ B, (primePrefix b n y).card ≤ (primePrefix b m y).card) :
    ∀ y, ((forbidden b n B).filter (· ≤ y)).card ≤
      ((forbidden b m B).filter (· ≤ y)).card := by
  intro y
  have hh := h (min B y) (min_le_left _ _)
  cases b
  · simpa only [forbidden, Bool.false_eq_true, if_false, filter_primePrefix]
  · classical
    simp only [forbidden, if_true, Finset.filter_insert, filter_primePrefix]
    split_ifs
    · simpa only [Finset.card_insert_of_notMem (two_not_primePrefix _ _), add_le_add_iff_right]
    · exact hh

open Classical in
private noncomputable def avoid (b : Bool) (m X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (rawCode b (X-1))).filter
    (fun x => ∀ p ∈ forbidden b m (rawCode b (X-1)), ¬p ∣ x)

private theorem mem_avoid {b : Bool} {m X x : ℕ} :
    x ∈ avoid b m X ↔
      x ∈ Finset.Icc 1 (rawCode b (X-1)) ∧
      ∀ p ∈ forbidden b m (rawCode b (X-1)), ¬p ∣ x := by
  unfold avoid
  exact @Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _

private theorem isSeed_not_multiple (b : Bool) (m : ℕ) :
    ¬∃ i, Reaches b m i ∧ rankPrime b i ∣ rawCode b m := by
  rintro ⟨i, hi, hd⟩
  have h := reaches_mono hi
  have hh := (rankPrime_gt b i).trans_le (Nat.le_of_dvd (rawCode_pos b m) hd)
  exact (not_lt_of_ge ((rawCode_mono b).monotone h)) hh

private theorem rawCode_avoid {b : Bool} {m X i : ℕ} (hX : 0 < X) :
    rawCode b i ∈ avoid b m X ↔ i < X ∧ (i = m ∨ ¬ Reaches b m i) := by
  classical
  simp only [mem_avoid, Finset.mem_Icc]
  have h1 : 1 ≤ rawCode b i := rawCode_pos b i
  have h2 : rawCode b i ≤ rawCode b (X-1) ↔ i < X := by
    rw [(rawCode_mono b).le_iff_le]
    omega
  simp only [h1, h2, true_and]
  refine and_congr_right fun hi => ?_
  have hraw := (rawCode_mono b).monotone (show i ≤ X-1 by omega)
  have hp : (∀ p ∈ primePrefix b m (rawCode b (X-1)), ¬p ∣ rawCode b i) ↔
      ¬ (∃ j, Reaches b m j ∧ rankPrime b j ∣ rawCode b i) := by
    constructor
    · rintro h ⟨j, hj, hd⟩
      exact h _ (mem_primePrefix.mpr ⟨j, hj, rfl,
        (Nat.le_of_dvd (rawCode_pos b i) hd).trans hraw⟩) hd
    · rintro h p hp hd
      obtain ⟨j, hj, rfl, _⟩ := mem_primePrefix.mp hp
      exact h ⟨j, hj, hd⟩
  have hf :
      (∀ p ∈ forbidden b m (rawCode b (X-1)), ¬p ∣ rawCode b i) ↔
        (∀ p ∈ primePrefix b m (rawCode b (X-1)), ¬p ∣ rawCode b i) := by
    cases b
    · rfl
    · have ho : ¬2 ∣ rawCode true i := by
        simp [rawCode, Nat.dvd_iff_mod_eq_zero]
      simp only [forbidden, if_true, Finset.mem_insert, or_imp, forall_and]
      simpa [ho]
  rw [hf, hp, reaches_cases]
  by_cases hj : i = m
  · subst i
    exact iff_of_true (isSeed_not_multiple b m) (Or.inl rfl)
  · simp [hj]

private theorem avoid_odd {m X x : ℕ} (h : x ∈ avoid true m X) : Odd x := by
  have hh := (mem_avoid.mp h).2 2 (by simp [forbidden])
  rw [Nat.odd_iff]
  have hh' := Nat.dvd_iff_mod_eq_zero.not.mp hh
  omega

private theorem card_avoid {b : Bool} {m X : ℕ} (hX : 0 < X) (hm : m < X) :
    (avoid b m X).card + prefixCount b m X = X + 1 := by
  classical
  let s := (Finset.range X).filter (fun i => ¬Reaches b m i)
  have hs : m ∉ s := by simp [s, Reaches.seed]
  have he : (insert m s).image (rawCode b) = avoid b m X := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (rawCode_avoid hX).mpr (by
        simp only [s, Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hi
        rcases hi with rfl | ⟨h, hh⟩
        · exact ⟨hm, Or.inl rfl⟩
        · exact ⟨h, Or.inr hh⟩)
    · intro hx
      have hxpos := (Finset.mem_Icc.mp (mem_avoid.mp hx).1).1
      have heq := rawCode_codeRank (b := b) (n := x) (by omega) (fun hb => by
        subst b
        exact avoid_odd hx)
      have ha : rawCode b (codeRank b x) ∈ avoid b m X := heq.symm ▸ hx
      have hh := (rawCode_avoid hX).mp ha
      exact Finset.mem_image.mpr ⟨codeRank b x, by
        simp only [s, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
        grind, heq⟩
  have hc : (avoid b m X).card = s.card + 1 := by
    rw [← he, Finset.card_image_of_injective _ (rawCode_mono b).injective,
      Finset.card_insert_of_notMem hs]
  have hp : prefixCount b m X + s.card = X := by
    simpa only [prefixCount, s, Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range X) (p := Reaches b m)
  omega

private theorem mem_forbidden_cases {b : Bool} {n B p : ℕ}
    (h : p ∈ forbidden b n B) :
    (b = true ∧ p = 2) ∨ ∃ i, Reaches b n i ∧ rankPrime b i = p ∧ p ≤ B := by
  cases b <;> simpa [forbidden, mem_primePrefix] using h

private theorem generated_mem_forbidden {b : Bool} {m B i : ℕ}
    (h : Reaches b m i) (hi : rankPrime b i ≤ B) :
    rankPrime b i ∈ forbidden b m B := by
  have hh : rankPrime b i ∈ primePrefix b m B := mem_primePrefix.mpr ⟨i, h, rfl, hi⟩
  cases b <;> simp [forbidden, hh]

private theorem bounded_prefix_gap (b : Bool) {m n X : ℕ} (hmn : m < n) (hn : n < X)
    (hprev : ∀ Y < X, prefixCount b n Y ≤ prefixCount b m Y) :
    prefixCount b n X +
      powerGap (rankPrime b m) (rankPrime b n) (rawCode b (X-1)) ≤ prefixCount b m X := by
  classical
  let B := rawCode b (X-1)
  let A := forbidden b m B
  let C := forbidden b n B
  let p := rankPrime b m
  let q := rankPrime b n
  have hX : 0 < X := by omega
  have hp := rankPrime_prime b m
  have hpq : p < q := rankPrime_mono b hmn
  have hdom : ∀ y, (C.filter (· ≤ y)).card ≤ (A.filter (· ≤ y)).card :=
    forbidden_domination (fun y hy => by
      rw [card_primePrefix, card_primePrefix]
      exact hprev _ (primeCutoff_lt b hX hy))
  obtain ⟨f, hfinj, hf, hpow⟩ :=
    matching_substitution A C (fun _ => forbidden_prime) (fun _ => forbidden_prime) hdom
  let F := (avoid b m X).image f
  let E := (Finset.range (B+1)).filter (fun k => 0 < k ∧ p^k ≤ B ∧ B < q^k)
  let W := E.image (fun k => p^k)
  have hF : F ⊆ avoid b n X := by
    intro t ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hzB, hzA⟩ := mem_avoid.mp hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_Icc.mp hzB
    obtain ⟨hf0, hfle, hfC⟩ := hf z (by omega) hzA
    exact mem_avoid.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hfle.trans hz2⟩, hfC⟩
  have hWp : ∀ k ∈ E, p^k ∈ avoid b n X := by
    intro k hk
    obtain ⟨_, hk0, hkp, _⟩ := Finset.mem_filter.mp hk
    refine mem_avoid.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero _ hp.ne_zero), hkp⟩, ?_⟩
    intro d hd hdiv
    have he := (Nat.prime_dvd_prime_iff_eq (forbidden_prime hd) hp).mp
      ((forbidden_prime hd).dvd_of_dvd_pow hdiv)
    rcases mem_forbidden_cases hd with ⟨hb, hd2⟩ | ⟨j, hj, hdj, _⟩
    · have ho : Odd p := by
        subst b
        exact rankPrime_odd _
      obtain ⟨ℓ, hℓ⟩ := ho
      omega
    · have hjn := reaches_mono hj
      have hl : q ≤ rankPrime b j := (rankPrime_mono b).monotone hjn
      omega
  have hW : W ⊆ avoid b n X := by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    exact hWp k hk
  have hdisj : Disjoint F W := by
    rw [Finset.disjoint_left]
    intro t ht hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp ht
    obtain ⟨hzB, hzA⟩ := mem_avoid.mp hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_Icc.mp hzB
    obtain ⟨_, hk0, hkp, hkq⟩ := Finset.mem_filter.mp hk
    have hpB : p ≤ B := (Nat.le_self_pow (by omega : k ≠ 0) p).trans hkp
    have hpA : p ∈ A := generated_mem_forbidden Reaches.seed hpB
    obtain ⟨d, hd, hzd⟩ := hpow p hpA k hk0 z (by omega) hzA heq
    have hdC := (Finset.mem_sdiff.mp hd).1
    have hdq : q ≤ d := by
      rcases mem_forbidden_cases hdC with ⟨hb, rfl⟩ | ⟨j, hj, rfl, _⟩
      · subst b
        exact False.elim ((Finset.mem_sdiff.mp hd).2 (by simp [A, forbidden]))
      · exact (rankPrime_mono b).monotone (reaches_mono hj)
    exact (not_lt_of_ge ((Nat.pow_le_pow_left hdq _).trans (hzd ▸ hz2))) hkq
  have hs := Finset.card_le_card (Finset.union_subset hF hW)
  rw [Finset.card_union_of_disjoint hdisj] at hs
  have hFc : F.card = (avoid b m X).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have hx' := mem_avoid.mp (show x ∈ avoid b m X from hx)
    have hy' := mem_avoid.mp (show y ∈ avoid b m X from hy)
    have hx0 := (Finset.mem_Icc.mp hx'.1).1
    have hy0 := (Finset.mem_Icc.mp hy'.1).1
    exact hfinj ⟨by omega, hx'.2⟩ ⟨by omega, hy'.2⟩ he
  have hWc : W.card = powerGap p q B :=
    Finset.card_image_of_injective _ (pow_right_strictMono₀ hp.one_lt).injective
  rw [hFc, hWc] at hs
  have hm := card_avoid (b := b) hX (hmn.trans hn)
  have hn' := card_avoid (b := b) hX hn
  change prefixCount b n X + powerGap p q B ≤ prefixCount b m X
  omega

private theorem compare_prefixes (b : Bool) {m n : ℕ} (hmn : m < n) (X : ℕ) :
    prefixCount b n X ≤ prefixCount b m X := by
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases hn : n < X
    · exact (Nat.le_add_right _ _).trans (bounded_prefix_gap b hmn hn ih)
    · classical
      have he : (Finset.range X).filter (Reaches b n) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hi₁, hi₂⟩ := Finset.mem_filter.mp hi
        have hh := reaches_mono hi₂
        have hiX := Finset.mem_range.mp hi₁
        omega
      simp [prefixCount, he]

/-- The multiples of the seed prime include a progression of generator ranks. -/
private theorem first_generation (b : Bool) (m j : ℕ) :
    Reaches b m (codeRank b (rankPrime b m) + rankPrime b m * j) := by
  let q := rankPrime b m
  have hq := (rankPrime_prime b m).pos
  have he := rawCode_codeRank (b := b) hq (fun hb => by subst b; exact rankPrime_odd _)
  apply Reaches.step Reaches.seed
  show q ∣ rawCode b (codeRank b q + q*j)
  change rawCode b (codeRank b q) = q at he
  cases b <;> simp only [rawCode, Bool.false_eq_true, if_false, if_true] at he ⊢
  · refine ⟨1+j, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · refine ⟨1+2*j, ?_⟩
    calc
      2 * (codeRank true q + q*j) + 1 = (2 * codeRank true q + 1) + q * (2*j) := by ring
      _ = q * (1+2*j) := by rw [he, Nat.mul_add, Nat.mul_one]

private theorem frequency_one (b : Bool) (m : ℕ) :
    Filter.Tendsto (frequency b m) Filter.atTop (nhds 1) := by
  classical
  let q := rankPrime b m
  let a := codeRank b q + (if b then 1 else 0)
  let p := fun j => Nat.nth Nat.Prime (a + q*j)
  let missing := fun X => (Finset.range X).filter (fun i => ¬Reaches b m i)
  have hcard (X : ℕ) : (missing X).card ≤ (PrimeProgressionDensity.avoiders p (2*X)).card := by
    apply Finset.card_le_card_of_injOn (f := rawCode b)
    · intro i hi
      obtain ⟨hiX, him⟩ := Finset.mem_filter.mp hi
      have hi' := Finset.mem_range.mp hiX
      have hpos := rawCode_pos b i
      change rawCode b i ∈ PrimeProgressionDensity.avoiders p (2*X)
      unfold PrimeProgressionDensity.avoiders
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_Icc.mpr
        constructor
        · omega
        · cases b <;> simp [rawCode] <;> omega
      · intro j hj
        apply him
        apply Reaches.step (first_generation b m j)
        have he : rankPrime b (codeRank b q + q*j) = p j := by
          change Nat.nth Nat.Prime (codeRank b q + q*j + (if b then 1 else 0)) =
            Nat.nth Nat.Prime ((codeRank b q + (if b then 1 else 0)) + q*j)
          congr 1
          omega
        change rankPrime b (codeRank b q + q*j) ∣ rawCode b i
        exact he.symm ▸ hj
    · exact (rawCode_mono b).injective.injOn
  have hupper : Filter.Tendsto
      (fun X : ℕ => ((PrimeProgressionDensity.avoiders p (2*X)).card : ℝ) / X)
      Filter.atTop (nhds 0) :=
    PrimeProgressionDensity.tendsto_avoiders a q 2 (rankPrime_prime b m).pos
  have hzero : Filter.Tendsto (fun X : ℕ => ((missing X).card : ℝ) / X)
      Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    · intro X
      positivity
    · intro X
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcard X)) (by positivity)
  have hlim : Filter.Tendsto (fun X : ℕ => 1 - ((missing X).card : ℝ) / X)
      Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  apply hlim.congr'
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with X hX
  have hc : prefixCount b m X + (missing X).card = X := by
    simpa only [prefixCount, missing, Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range X) (p := Reaches b m)
  have hc' : (prefixCount b m X : ℝ) + ((missing X).card : ℝ) = X := by
    exact_mod_cast hc
  have hX' : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  unfold frequency
  field_simp
  linarith

/-- Equal products of primes give a bijection of child slots. -/
private theorem prime_product_equiv {k l : ℕ} {f : Fin k → ℕ} {g : Fin l → ℕ}
    (hf : ∀ i, (f i).Prime) (hg : ∀ i, (g i).Prime)
    (he : ∏ i, f i = ∏ i, g i) :
    ∃ e : Fin k ≃ Fin l, ∀ i, f i = g (e i) := by
  let v := List.ofFn (f ∘ Tuple.sort f)
  let w := List.ofFn (g ∘ Tuple.sort g)
  have hv : v.prod = ∏ i, g i := by
    rw [show v = List.ofFn (f ∘ Tuple.sort f) from rfl, List.prod_ofFn]
    exact (Equiv.prod_comp (Tuple.sort f) f).trans he
  have hw : w.prod = ∏ i, g i := by
    rw [show w = List.ofFn (g ∘ Tuple.sort g) from rfl, List.prod_ofFn]
    exact Equiv.prod_comp (Tuple.sort g) g
  have hv' := Nat.primeFactorsList_unique hv (by simp [v, List.mem_ofFn, hf])
  have hw' := Nat.primeFactorsList_unique hw (by simp [w, List.mem_ofFn, hg])
  have hE : v = w :=
    List.Perm.eq_of_sortedLE (Tuple.monotone_sort f).sortedLE_ofFn
      (Tuple.monotone_sort g).sortedLE_ofFn (hv'.trans hw'.symm)
  have hkl : k = l := by
    simpa [v, w] using congrArg List.length hE
  subst l
  refine ⟨(Tuple.sort f).symm.trans (Tuple.sort g), fun i => ?_⟩
  let j := (Tuple.sort f).symm i
  have hi := congrArg (fun xs : List ℕ => xs[j.val]?) hE
  simpa [v, w, j, List.getElem?_ofFn, i.isLt] using hi

private theorem treeRaw_pos (b : Bool) (t : Tree) : 0 < treeRaw b t := by
  cases t with
  | node k f =>
    rw [treeRaw]
    exact Finset.prod_pos (fun i _ => (rankPrime_prime b _).pos)

private theorem treeRaw_standard (t : Tree) : treeRaw false t = matula t := by
  induction t with
  | node k f ih => simp [treeRaw, matula, rankPrime, codeRank, ih]

private theorem treeRaw_odd (t : Tree) : Odd (treeRaw true t) := by
  cases t with
  | node k f =>
    rw [treeRaw]
    exact Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
      (fun _ _ => rankPrime_odd _)

private theorem treeRank_raw (b : Bool) (t : Tree) :
    rawCode b (treeRank b t) = treeRaw b t :=
  rawCode_codeRank (treeRaw_pos b t) (fun h => by subst b; exact treeRaw_odd t)

private theorem treeRaw_iso (b : Bool) {t u : Tree} : treeRaw b t = treeRaw b u ↔ Iso t u := by
  induction t generalizing u with
  | node k f ih =>
    cases u with
    | node l g =>
      constructor
      · intro h
        rw [treeRaw, treeRaw] at h
        obtain ⟨e, he⟩ := prime_product_equiv (fun _ => rankPrime_prime b _)
          (fun _ => rankPrime_prime b _) h
        refine ⟨e, fun i => (ih i).mp ?_⟩
        have hi := (rankPrime_mono b).injective (he i)
        exact (treeRank_raw b (f i)).symm.trans
          ((congrArg (rawCode b) hi).trans (treeRank_raw b (g (e i))))
      · rintro ⟨e, he⟩
        simp only [treeRaw]
        calc
          (∏ i, rankPrime b (codeRank b (treeRaw b (f i)))) =
              ∏ i, rankPrime b (codeRank b (treeRaw b (g (e i)))) :=
            Finset.prod_congr rfl (fun i _ => by rw [(ih i).mpr (he i)])
          _ = _ := Equiv.prod_comp e (fun j => rankPrime b (codeRank b (treeRaw b (g j))))

private theorem treeRank_iso (b : Bool) {t u : Tree} :
    treeRank b t = treeRank b u ↔ Iso t u := by
  rw [← treeRaw_iso b, ← treeRank_raw b t, ← treeRank_raw b u]
  exact (rawCode_mono b).injective.eq_iff.symm

/-- Decode each prime factor using a strictly smaller tree rank. -/
private theorem treeRank_surj (b : Bool) : Function.Surjective (treeRank b) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let n := rawCode b i
    let ps := n.primeFactorsList
    have hfactor (j : Fin ps.length) : ∃ k, k < i ∧ rankPrime b k = ps.get j := by
      have hj : ps.get j ∈ ps := List.get_mem _ _
      have hp := Nat.prime_of_mem_primeFactorsList hj
      have hle := Nat.le_of_mem_primeFactorsList hj
      obtain ⟨r, _, hr⟩ := Nat.exists_lt_card_nth_eq hp
      let d : ℕ := if b then 1 else 0
      have hdr : d ≤ r := by
        cases b
        · simp [d]
        · by_contra h
          have hr0 : r = 0 := by simp [d] at h; omega
          have he : ps.get j = 2 := by
            rw [hr0, Nat.nth_prime_zero_eq_two] at hr
            exact hr.symm
          have hd := Nat.dvd_of_mem_primeFactorsList hj
          rw [he] at hd
          simpa [n, rawCode, Nat.dvd_iff_mod_eq_zero] using hd
      let k := r-d
      have hk : rankPrime b k = ps.get j := by
        unfold rankPrime
        rw [show k + (if b then 1 else 0) = r by dsimp [k]; omega]
        exact hr
      have hlt : rawCode b k < rawCode b i :=
        (rankPrime_gt b k).trans_le (hk.symm ▸ hle)
      exact ⟨k, (rawCode_mono b).lt_iff_lt.mp hlt, hk⟩
    choose ks hks hps using hfactor
    choose child hchild using fun j => ih (ks j) (hks j)
    refine ⟨.node ps.length child, ?_⟩
    have he : treeRaw b (.node ps.length child) = n := by
      rw [treeRaw, ← List.prod_ofFn]
      change (List.ofFn (fun j => rankPrime b (treeRank b (child j)))).prod = n
      simp only [hchild, hps, List.ofFn_get]
      exact Nat.prod_primeFactorsList (rawCode_pos b i).ne'
    unfold treeRank
    rw [he]
    exact codeRank_rawCode b i

private theorem child_prime_dvd (b : Bool) (i : ℕ) {k : ℕ} (f : Fin k → Tree) :
    rankPrime b i ∣ treeRaw b (.node k f) ↔ ∃ j, i = treeRank b (f j) := by
  rw [treeRaw, ← List.prod_ofFn]
  rw [(Nat.prime_iff.mp (rankPrime_prime b i)).dvd_prod_iff]
  constructor
  · rintro ⟨p, hp, hd⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨j, (rankPrime_mono b).injective
      ((Nat.prime_dvd_prime_iff_eq (rankPrime_prime b _) (rankPrime_prime b _)).mp hd)⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, dvd_rfl⟩

private theorem reaches_iff_has (b : Bool) (a t : Tree) :
    Reaches b (treeRank b a) (treeRank b t) ↔ Has a t := by
  induction t with
  | node k f ih =>
    rw [reaches_cases, treeRank_raw, treeRank_iso]
    change (_ ∨ _) ↔ (_ ∨ ∃ i, Has a (f i))
    constructor
    · rintro (h | ⟨i, hi, hd⟩)
      · exact Or.inl h
      · obtain ⟨j, rfl⟩ := (child_prime_dvd b i f).mp hd
        exact Or.inr ⟨j, (ih j).mp hi⟩
    · rintro (h | ⟨i, hi⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, (ih i).mpr hi, (child_prime_dvd b _ f).mpr ⟨i, rfl⟩⟩

private theorem rank_reversal :
    treeRank false cherry < treeRank false chainFour ∧
    treeRank true chainFour < treeRank true cherry := by
  have h11 : Nat.nth Nat.Prime 3 = 7 := Nat.nth_prime_three_eq_seven
  simp [treeRank, treeRaw, codeRank, rankPrime, cherry, chainFour, unary, leaf,
    Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, h11]

private theorem compare_eventually (b : Bool) {m n : ℕ} (hmn : m < n) (K : ℕ) :
    ∀ᶠ X in Filter.atTop, prefixCount b n X + K ≤ prefixCount b m X := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (eventual_powerGap (rankPrime_prime b m).one_lt (rankPrime_mono b hmn) K)
  filter_upwards [Filter.eventually_ge_atTop (max T (n+1))] with X hX
  have hn : n < X := lt_of_lt_of_le (Nat.lt_succ_self n) ((le_max_right _ _).trans hX)
  have hx : X ≤ rawCode b (X-1) := by
    cases b <;> simp [rawCode] <;> omega
  have hg : K ≤ powerGap (rankPrime b m) (rankPrime b n) (rawCode b (X-1)) :=
    hT _ (((le_max_left _ _).trans hX).trans hx)
  exact (Nat.add_le_add_left hg _).trans
    (bounded_prefix_gap b hmn hn (fun Y _ => compare_prefixes b hmn Y))

end OMA.P_mo_127040

open OMA.P_mo_127040

theorem OMA.solution : type_of% @OMA.S_mo_127040.main :=
  ⟨fun _ _ n h => ⟨hostsEquiv h n⟩, limb18Code, limb19Code, strictFrequency,
    treeRaw_standard, treeRank_surj, fun b _ _ => treeRank_iso b, reaches_iff_has, frequency_one, fun b _ _ h => compare_prefixes b h,
    fun b _ _ h _ hX => bounded_prefix_gap b h hX (fun Y _ => compare_prefixes b h Y),
    fun b _ _ h => compare_eventually b h, rank_reversal⟩
