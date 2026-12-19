-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2106_03174
import Mathlib

/-!
Reduction of the folklore return-probability conjecture on transient, vertex-transitive,
connected, locally finite graphs to the degree >= 3 cases, split into trees (H1) and
non-trees (H2).

Degrees 0, 1, and 2 are resolved unconditionally:
- d = 0: retProb vanishes for all n >= 1, so the O-bound holds trivially.
- d = 1: alternating along the unique incident edge gives retProb(2k) >= 1, contradicting
  transience.
- d = 2: building a locally non-backtracking map from Z into G injects all balanced
  length-2k sign sequences into closed walks at v, giving retProb(2k) >= C(2k, k) / 4^k >=
  1 / (2k + 1), contradicting transience (Polya recurrence).
-/

namespace OMA.R_arxiv_2106_03174_R1

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Connected → G.IsAcyclic →
    (∀ v, (G.neighborSet v).Finite) → (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
    ∀ v : V, 3 ≤ (G.neighborSet v).ncard → Summable (OMA.S_arxiv_2106_03174.retProb G v) →
      Asymptotics.IsBigO Filter.atTop (OMA.S_arxiv_2106_03174.retProb G v)
        (fun n : ℕ => OMA.S_arxiv_2106_03174.specRad G v ^ n * (n : ℝ) ^ ((-3 : ℝ) / 2))

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Connected → ¬ G.IsAcyclic →
    (∀ v, (G.neighborSet v).Finite) → (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
    ∀ v : V, 3 ≤ (G.neighborSet v).ncard → Summable (OMA.S_arxiv_2106_03174.retProb G v) →
      Asymptotics.IsBigO Filter.atTop (OMA.S_arxiv_2106_03174.retProb G v)
        (fun n : ℕ => OMA.S_arxiv_2106_03174.specRad G v ^ n * (n : ℝ) ^ ((-3 : ℝ) / 2))

section

private lemma deg_eq_const {V : Type} (G : SimpleGraph V)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v x : V) :
    (G.neighborSet x).ncard = (G.neighborSet v).ncard := by
  obtain ⟨φ, hφ⟩ := htrans x v
  have himg : φ '' G.neighborSet x = G.neighborSet v := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [SimpleGraph.mem_neighborSet] at hu ⊢
      rw [← hφ]
      exact φ.map_rel_iff.mpr hu
    · intro hw
      refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
      rw [SimpleGraph.mem_neighborSet] at hw ⊢
      rw [← φ.map_rel_iff, hφ, φ.apply_symm_apply]
      exact hw
  rw [← himg, Set.ncard_image_of_injective _ φ.injective]

private lemma walk_set_finite {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) :
    ∀ (n : ℕ) (u w : V), {p : G.Walk u w | p.length = n}.Finite := by
  intro n
  induction n with
  | zero =>
    intro u w
    refine Set.Subsingleton.finite ?_
    intro p₁ hp₁ p₂ hp₂
    cases p₁ with
    | nil =>
      cases p₂ with
      | nil => rfl
      | cons _ _ => simp at hp₂
    | cons _ _ => simp at hp₁
  | succ n ih =>
    intro u w
    have : Finite (G.neighborSet u) := (hfin u).to_subtype
    have hsub : {p : G.Walk u w | p.length = n + 1} ⊆
        ⋃ z : G.neighborSet u,
          (fun q : G.Walk z.1 w => SimpleGraph.Walk.cons z.2 q) ''
            {q : G.Walk z.1 w | q.length = n} := by
      intro p hp
      cases p with
      | nil => simp at hp
      | cons h q =>
        refine Set.mem_iUnion.mpr ⟨⟨_, h⟩, q, ?_, rfl⟩
        exact Nat.succ.inj hp
    exact (Set.finite_iUnion (fun z : G.neighborSet u => (ih z.1 w).image _)).subset hsub

private lemma case_deg_zero {V : Type} (G : SimpleGraph V) (v : V)
    (hd : (G.neighborSet v).ncard = 0) :
    Asymptotics.IsBigO Filter.atTop (OMA.S_arxiv_2106_03174.retProb G v)
      (fun n : ℕ => OMA.S_arxiv_2106_03174.specRad G v ^ n * (n : ℝ) ^ ((-3 : ℝ) / 2)) := by
  refine Asymptotics.IsBigO.of_bound 0 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hzero : OMA.S_arxiv_2106_03174.retProb G v n = 0 := by
    simp only [OMA.S_arxiv_2106_03174.retProb, hd, Nat.cast_zero]
    rw [zero_pow (by omega : n ≠ 0), div_zero]
  simp [hzero]

private lemma not_summable_deg_one {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (v : V)
    (hd : (G.neighborSet v).ncard = 1) :
    ¬ Summable (OMA.S_arxiv_2106_03174.retProb G v) := by
  intro hsumm
  have hne : (G.neighborSet v).Nonempty :=
    (Set.ncard_pos (hfin v)).mp (by omega)
  obtain ⟨w, hw⟩ := hne
  rw [SimpleGraph.mem_neighborSet] at hw
  have hwalk : ∀ k : ℕ, ∃ p : G.Walk v v, p.length = 2 * k := by
    intro k
    induction k with
    | zero => exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ k ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨SimpleGraph.Walk.cons hw (SimpleGraph.Walk.cons hw.symm p), ?_⟩
      simp [hp]
      omega
  have hge : ∀ k : ℕ, (1 : ℝ) ≤ OMA.S_arxiv_2106_03174.retProb G v (2 * k) := by
    intro k
    obtain ⟨p, hp⟩ := hwalk k
    have hpos : 0 < {q : G.Walk v v | q.length = 2 * k}.ncard :=
      (Set.ncard_pos (walk_set_finite G hfin (2 * k) v v)).mpr ⟨p, hp⟩
    simp only [OMA.S_arxiv_2106_03174.retProb, hd, Nat.cast_one, one_pow, div_one]
    exact_mod_cast hpos
  have htend : Filter.Tendsto (fun k : ℕ => OMA.S_arxiv_2106_03174.retProb G v (2 * k))
      Filter.atTop (nhds 0) :=
    hsumm.tendsto_atTop_zero.comp
      (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hge)
  linarith

private lemma exists_other_neighbor {V : Type} (G : SimpleGraph V)
    (hdeg : ∀ x : V, (G.neighborSet x).ncard = 2)
    (x y : V) :
    ∃ z : V, G.Adj y z ∧ z ≠ x := by
  by_contra h
  push Not at h
  have hsub : G.neighborSet y ⊆ {x} := by
    intro z hz
    rw [Set.mem_singleton_iff]
    exact h z hz
  have hle := Set.ncard_le_ncard hsub (Set.finite_singleton x)
  rw [hdeg y, Set.ncard_singleton] at hle
  omega

private lemma exists_two_neighbors {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (hdeg : ∀ x : V, (G.neighborSet x).ncard = 2) (v : V) :
    ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ a ≠ b := by
  have hne : (G.neighborSet v).Nonempty :=
    (Set.ncard_pos (hfin v)).mp (by rw [hdeg v]; omega)
  obtain ⟨a, ha⟩ := hne
  have hsub : ¬ G.neighborSet v ⊆ {a} := by
    intro hs
    have hle := Set.ncard_le_ncard hs (Set.finite_singleton a)
    rw [hdeg v, Set.ncard_singleton] at hle
    omega
  rw [Set.not_subset] at hsub
  obtain ⟨b, hb, hba⟩ := hsub
  exact ⟨a, b, ha, hb, Ne.symm (Set.mem_singleton_iff.not.mp hba)⟩

private lemma exists_line_cover {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (hdeg : ∀ x : V, (G.neighborSet x).ncard = 2) (v : V) :
    ∃ f : ℤ → V, f 0 = v ∧
      (∀ i : ℤ, G.Adj (f i) (f (i + 1))) ∧
      (∀ i : ℤ, f (i - 1) ≠ f (i + 1)) := by
  obtain ⟨a, b, hva, hvb, hab⟩ := exists_two_neighbors G hfin hdeg v
  let step : V → V → V := fun x y =>
    Classical.choose (exists_other_neighbor G hdeg x y)
  have hstep : ∀ x y, G.Adj y (step x y) ∧ step x y ≠ x := by
    intro x y
    exact Classical.choose_spec (exists_other_neighbor G hdeg x y)
  let ray : V → V → ℕ → V × V := fun x y =>
    Nat.rec (x, y) (fun _ p => (p.2, step p.1 p.2))
  have hray_adj : ∀ x y, G.Adj x y → ∀ n, G.Adj (ray x y n).1 (ray x y n).2 := by
    intro x y hxy n
    induction n with
    | zero => exact hxy
    | succ n _ => exact (hstep _ _).1
  have hray_ne : ∀ x y, ∀ n, (ray x y (n + 1)).2 ≠ (ray x y n).1 := by
    intro x y n
    exact (hstep _ _).2
  let f : ℤ → V := fun i =>
    match i with
    | Int.ofNat 0 => v
    | Int.ofNat (n + 1) => (ray v a n).2
    | Int.negSucc n => (ray v b n).2
  have hf_nat : ∀ n : ℕ, f (Int.ofNat n) = (ray v a n).1 := by
    intro n
    cases n with
    | zero => rfl
    | succ m => rfl
  have hf_neg_succ_add_one : ∀ n : ℕ, f (Int.negSucc n + 1) = (ray v b n).1 := by
    intro n
    cases n with
    | zero => rfl
    | succ m => rfl
  refine ⟨f, rfl, ?_, ?_⟩
  · intro i
    cases i with
    | ofNat n =>
      have h1 : Int.ofNat n + 1 = Int.ofNat (n + 1) := rfl
      rw [h1, hf_nat n]
      exact hray_adj v a hva n
    | negSucc n =>
      rw [hf_neg_succ_add_one n]
      exact (hray_adj v b hvb n).symm
  · intro i
    cases i with
    | ofNat n =>
      cases n with
      | zero =>
        change (ray v b 0).2 ≠ (ray v a 0).2
        exact hab.symm
      | succ m =>
        have h1 : Int.ofNat (m + 1) - 1 = Int.ofNat m := by
          change ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ)
          omega
        have h2 : Int.ofNat (m + 1) + 1 = Int.ofNat (m + 2) := rfl
        rw [h1, h2, hf_nat m]
        exact (hray_ne v a m).symm
    | negSucc n =>
      have h1 : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
      rw [h1, hf_neg_succ_add_one n]
      exact hray_ne v b n

private lemma choose_le_closed_walks_of_line_cover {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (v : V)
    (f : ℤ → V) (hf0 : f 0 = v)
    (hadj : ∀ i : ℤ, G.Adj (f i) (f (i + 1)))
    (hne : ∀ i : ℤ, f (i - 1) ≠ f (i + 1)) (k : ℕ) :
    Nat.choose (2 * k) k ≤ {p : G.Walk v v | p.length = 2 * k}.ncard := by
  let endPos : List Bool → ℤ → ℤ :=
    List.rec (fun z => z) (fun b _ rec z => if b then rec (z + 1) else rec (z - 1))
  have hend_nil : ∀ z, endPos [] z = z := fun _ => rfl
  have hend_cons : ∀ b bs z, endPos (b :: bs) z = if b then endPos bs (z + 1) else endPos bs (z - 1) :=
    fun _ _ _ => rfl
  have hend_formula : ∀ l z, endPos l z = z + (l.count true : ℤ) - (l.count false : ℤ) := by
    intro l
    induction l with
    | nil => intro z; simp [hend_nil]
    | cons b bs ih =>
      intro z
      cases b with
      | true =>
        simp only [hend_cons, ite_true]
        rw [List.count_cons_self, List.count_cons_of_ne (by decide : (true : Bool) ≠ false)]
        rw [ih (z + 1)]
        push_cast
        ring
      | false =>
        simp only [hend_cons, Bool.false_eq_true, ite_false]
        rw [List.count_cons_self, List.count_cons_of_ne (by decide : (false : Bool) ≠ true)]
        rw [ih (z - 1)]
        push_cast
        ring
  let toWalk : ∀ (l : List Bool) (z : ℤ), G.Walk (f z) (f (endPos l z)) :=
    List.rec
      (fun z => SimpleGraph.Walk.nil)
      (fun b _ rec z =>
        match b with
        | true => SimpleGraph.Walk.cons (hadj z) (rec (z + 1))
        | false => SimpleGraph.Walk.cons (by simpa using (hadj (z - 1)).symm) (rec (z - 1)))
  have hlen : ∀ l z, (toWalk l z).length = l.length := by
    intro l
    induction l with
    | nil => intro z; rfl
    | cons b bs ih =>
      intro z
      cases b with
      | true =>
        change (SimpleGraph.Walk.cons (hadj z) (toWalk bs (z + 1))).length = bs.length + 1
        simp [ih (z + 1)]
      | false =>
        change (SimpleGraph.Walk.cons (by simpa using (hadj (z - 1)).symm)
          (toWalk bs (z - 1))).length = bs.length + 1
        simp [ih (z - 1)]
  have hsupp_head : ∀ l z, (toWalk l z).support.head? = some (f z) := by
    intro l z
    cases l with
    | nil => rfl
    | cons b bs =>
      cases b with
      | true => rfl
      | false => rfl
  have hsupp_inj : ∀ l₁ l₂ z, (toWalk l₁ z).support = (toWalk l₂ z).support → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ z hs
      cases l₂ with
      | nil => rfl
      | cons b bs =>
        have hl := congrArg List.length hs
        simp [SimpleGraph.Walk.length_support, hlen] at hl
    | cons b₁ bs₁ ih =>
      intro l₂ z hs
      cases l₂ with
      | nil =>
        have hl := congrArg List.length hs
        simp [SimpleGraph.Walk.length_support, hlen] at hl
      | cons b₂ bs₂ =>
        cases b₁ <;> cases b₂
        · have hs' : (toWalk bs₁ (z - 1)).support = (toWalk bs₂ (z - 1)).support := by
            change f z :: (toWalk bs₁ (z - 1)).support = f z :: (toWalk bs₂ (z - 1)).support at hs
            exact List.cons.inj hs |>.2
          rw [ih bs₂ (z - 1) hs']
        · exfalso
          have hs' : (toWalk bs₁ (z - 1)).support = (toWalk bs₂ (z + 1)).support := by
            change f z :: (toWalk bs₁ (z - 1)).support = f z :: (toWalk bs₂ (z + 1)).support at hs
            exact List.cons.inj hs |>.2
          have hh := congrArg List.head? hs'
          rw [hsupp_head, hsupp_head] at hh
          exact hne z (Option.some.inj hh)
        · exfalso
          have hs' : (toWalk bs₁ (z + 1)).support = (toWalk bs₂ (z - 1)).support := by
            change f z :: (toWalk bs₁ (z + 1)).support = f z :: (toWalk bs₂ (z - 1)).support at hs
            exact List.cons.inj hs |>.2
          have hh := congrArg List.head? hs'
          rw [hsupp_head, hsupp_head] at hh
          exact hne z (Option.some.inj hh).symm
        · have hs' : (toWalk bs₁ (z + 1)).support = (toWalk bs₂ (z + 1)).support := by
            change f z :: (toWalk bs₁ (z + 1)).support = f z :: (toWalk bs₂ (z + 1)).support at hs
            exact List.cons.inj hs |>.2
          rw [ih bs₂ (z + 1) hs']
  let S : Finset (Finset (Fin (2 * k))) := Finset.powersetCard k Finset.univ
  have hScard : S.card = Nat.choose (2 * k) k := by
    simp [S, Finset.card_powersetCard]
  let toList : Finset (Fin (2 * k)) → List Bool := fun s =>
    List.ofFn (fun i : Fin (2 * k) => decide (i ∈ s))
  have htoList_inj : Function.Injective toList := by
    intro s₁ s₂ h
    ext i
    have hi := congrArg (fun l => l[i.1]?) h
    simp [toList, i.2] at hi
    exact hi
  have hcount_ofFn : ∀ (n : ℕ) (p : Fin n → Bool),
      (List.ofFn p).count true = ∑ i : Fin n, if p i = true then 1 else 0 := by
    intro n
    induction n with
    | zero => intro p; simp
    | succ n ih =>
      intro p
      rw [List.ofFn_succ, Fin.sum_univ_succ]
      cases h0 : p 0 <;> simp [ih, add_comm]
  have htoList_count : ∀ s ∈ S, (toList s).count true = k ∧ (toList s).count false = k := by
    intro s hs
    have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
    have htrue : (toList s).count true = k := by
      rw [← hcard]
      dsimp only [toList]
      rw [hcount_ofFn]
      have h1 : (∑ i : Fin (2 * k), if decide (i ∈ s) = true then 1 else 0) =
          (Finset.univ.filter (fun i : Fin (2 * k) => i ∈ s)).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [h1]
      congr 1
      ext i
      simp
    have hsum : (toList s).count true + (toList s).count false = (toList s).length := by
      have hpart : ∀ l : List Bool, l.count true + l.count false = l.length := by
        intro l
        induction l with
        | nil => simp
        | cons b bs ih => cases b <;> simp <;> omega
      exact hpart (toList s)
    have hlen_l : (toList s).length = 2 * k := by simp [toList]
    omega
  let toClosed : Finset (Fin (2 * k)) → G.Walk v v := fun s =>
    @dite _ (endPos (toList s) 0 = 0) (Int.decEq _ _)
      (fun h => (toWalk (toList s) 0).copy hf0 (by rw [h, hf0]))
      (fun _ => SimpleGraph.Walk.nil)
  have hmem : ∀ s ∈ S, toClosed s ∈ {p : G.Walk v v | p.length = 2 * k} := by
    intro s hs
    have ⟨ht, hf⟩ := htoList_count s hs
    have he : endPos (toList s) 0 = 0 := by
      rw [hend_formula, ht, hf]
      ring
    simp only [Set.mem_ofPred_eq, toClosed, dif_pos he, SimpleGraph.Walk.length_copy, hlen,
      toList, List.length_ofFn]
  have hinj : Set.InjOn toClosed (S : Set (Finset (Fin (2 * k)))) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have ⟨ht₁, hf₁⟩ := htoList_count s₁ hs₁
    have ⟨ht₂, hf₂⟩ := htoList_count s₂ hs₂
    have he₁ : endPos (toList s₁) 0 = 0 := by rw [hend_formula, ht₁, hf₁]; ring
    have he₂ : endPos (toList s₂) 0 = 0 := by rw [hend_formula, ht₂, hf₂]; ring
    simp only [toClosed, dif_pos he₁, dif_pos he₂] at heq
    have hsupp := congrArg SimpleGraph.Walk.support heq
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_copy] at hsupp
    exact htoList_inj (hsupp_inj _ _ 0 hsupp)
  have hcard_le : (toClosed '' (S : Set (Finset (Fin (2 * k))))).ncard ≤
      {p : G.Walk v v | p.length = 2 * k}.ncard := by
    refine Set.ncard_le_ncard ?_ (walk_set_finite G hfin (2 * k) v v)
    rintro _ ⟨s, hs, rfl⟩
    exact hmem s hs
  rw [hinj.ncard_image, Set.ncard_coe_finset, hScard] at hcard_le
  exact hcard_le

private lemma not_summable_deg_two {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V)
    (hd : (G.neighborSet v).ncard = 2) :
    ¬ Summable (OMA.S_arxiv_2106_03174.retProb G v) := by
  intro hsumm
  have hdeg : ∀ x : V, (G.neighborSet x).ncard = 2 := by
    intro x
    rw [deg_eq_const G htrans v x, hd]
  obtain ⟨f, hf0, hadj, hne⟩ := exists_line_cover G hfin hdeg v
  have hlb : ∀ k : ℕ, (1 : ℝ) / (2 * k + 1) ≤ OMA.S_arxiv_2106_03174.retProb G v (2 * k) := by
    intro k
    have hch : Nat.choose (2 * k) k ≤ {p : G.Walk v v | p.length = 2 * k}.ncard :=
      choose_le_closed_walks_of_line_cover G hfin v f hf0 hadj hne k
    have hsum : 4 ^ k ≤ (2 * k + 1) * Nat.choose (2 * k) k := by
      have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
      rw [h4, ← Nat.sum_range_choose]
      calc ∑ j ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) j
          ≤ ∑ _j ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) k := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hmid := Nat.choose_le_middle j (2 * k)
            simpa [Nat.mul_div_right k (by norm_num : 0 < 2)] using hmid
        _ = (2 * k + 1) * Nat.choose (2 * k) k := by simp
    have hsumR : (4 : ℝ) ^ k ≤ (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
      exact_mod_cast hsum
    have hchR : (Nat.choose (2 * k) k : ℝ) ≤ ({p : G.Walk v v | p.length = 2 * k}.ncard : ℝ) := by
      exact_mod_cast hch
    have hpos1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hpos4 : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    simp only [OMA.S_arxiv_2106_03174.retProb, hd, Nat.cast_ofNat]
    have h2pow : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by rw [pow_mul]; norm_num
    rw [h2pow, div_le_div_iff₀ hpos1 hpos4, one_mul]
    nlinarith
  have heven : Summable (fun k : ℕ => OMA.S_arxiv_2106_03174.retProb G v (2 * k)) :=
    hsumm.comp_injective (fun _ _ h => by omega)
  have hharm : Summable (fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 1)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hlb heven
  have hharm2 : Summable (fun k : ℕ => (1 / 2 : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hharm
    have h1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    rw [show (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1)) = 1 / (2 * ((k : ℝ) + 1)) by field_simp]
    exact one_div_le_one_div_of_le h1 (by linarith)
  have hharm3 : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) := by
    have := hharm2.mul_left 2
    simpa [mul_assoc] using this
  have hharm4 : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one] using hharm3
  exact Real.not_summable_one_div_natCast hharm4

end

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2106_03174.main := by
  intro h1 h2 V G hconn hfin htrans v hsumm
  rcases lt_or_ge (G.neighborSet v).ncard 3 with hlt | hge
  · interval_cases hd : (G.neighborSet v).ncard
    · exact case_deg_zero G v hd
    · exact absurd hsumm (not_summable_deg_one G hfin v hd)
    · exact absurd hsumm (not_summable_deg_two G hfin htrans v hd)
  · by_cases hacyc : G.IsAcyclic
    · exact h1 V G hconn hacyc hfin htrans v hge hsumm
    · exact h2 V G hconn hacyc hfin htrans v hge hsumm

end OMA.R_arxiv_2106_03174_R1
