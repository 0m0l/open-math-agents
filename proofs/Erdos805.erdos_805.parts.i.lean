import FormalConjectures.ErdosProblems.«805»

/-!
# A threshold formula for Erdős–Hajnal local Ramsey functions

For each n and k the answer uses the first zero of a finite product
sequence, calculated by counting initial nonzero terms. The ingredients
are unions of k-sets, binomial coefficients and the operation D sending
a family F to all k-sets meeting each member of F in at most one point.

Only small families are required. A minimal family generating the same
two-shadow has private pairs, so Bollobás's set-pairs inequality bounds
its size by binom(n-k+2,2). We give a deletion proof of this inequality.
The two families tested are D(F) and D(D(F)). The sizes of their unions
of subfamilies determine the whole sequence by inclusion-exclusion.
For each m, write c_m(U) for the sum over J contained in U of

    (−1)^|J| binom(n−|∪J|, m−|∪J|)

with negative bottom index interpreted as zero. The m-th term of the
sequence is the product of c_m(D(F)) + c_m(D(D(F))) over the indicated
families F. This arithmetic formula may be expensive to evaluate.

We prove the resulting threshold for k = ceil(log n) eventually exceeds
(log n)^3 / (8 log log n), so the original (log n)^2 floor drops out.
The exact criterion leaves the specific cubic-log case of part (ii) open.
-/

open Finset Filter

namespace OMA.Local805

section Pairs
variable {α ι : Type} [DecidableEq α]

def mass (b : ℕ) : ℚ := 1 / ((b + 2).choose 2 : ℚ)

lemma mass_step {b : ℕ} (hb : 0 < b) :
    (b : ℚ) * mass (b - 1) = ((b : ℚ) + 2) * mass b := by
  have h := Nat.choose_mul_succ_eq (b + 1) 2
  rw [show b + 1 + 1 - 2 = b by omega] at h
  have h' : ((b + 1).choose 2 : ℚ) * (b + 2) = ((b + 2).choose 2 : ℚ) * b := by
    exact_mod_cast h
  have h₁ : (0 : ℚ) < (b + 1).choose 2 := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ b+1)
  have h₂ : (0 : ℚ) < (b + 2).choose 2 := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ b+2)
  unfold mass
  rw [show b - 1 + 2 = b + 1 by omega]
  field_simp
  linarith

lemma mass_delete {V P B : Finset α} (hp : P ⊆ V) (hc : #P = 2) (hb : B ⊆ V)
    (hd : Disjoint P B) (h : 0 < #B) :
    (∑ x ∈ V, if x ∉ P then mass #(B.erase x) else 0) = (#V : ℚ) * mass #B := by
  have he : V.filter (· ∉ P) = V \ P := by ext; simp
  rw [← sum_filter, he]
  have ht : B ⊆ V \ P :=
    fun x hx => mem_sdiff.mpr ⟨hb hx, fun h' => disjoint_left.mp hd h' hx⟩
  rw [← sum_sdiff ht]
  have e₁ (x : α) (hx : x ∈ (V \ P) \ B) : mass #(B.erase x) = mass #B := by
    rw [erase_eq_of_notMem (mem_sdiff.mp hx).2]
  have e₂ (x : α) (hx : x ∈ B) : mass #(B.erase x) = mass (#B - 1) := by
    rw [card_erase_of_mem hx]
  rw [sum_congr rfl e₁, sum_congr rfl e₂, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mass_step h, card_sdiff_of_subset ht, Nat.cast_sub (card_le_card ht),
    card_sdiff_of_subset hp, Nat.cast_sub (card_le_card hp), hc]
  norm_num
  ring

lemma pair_bound (V : Finset α) (I : Finset ι) (p b : ι → Finset α)
    (H : ∀ i ∈ I, p i ⊆ V ∧ #(p i) = 2 ∧ b i ⊆ V ∧ Disjoint (p i) (b i))
    (X : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ x ∈ p i, x ∈ b j) :
    ∑ i ∈ I, mass #(b i) ≤ 1 := by
  classical
  induction V using Finset.strongInductionOn generalizing I b with
  | _ V ih =>
    by_cases h : ∀ i ∈ I, 0 < #(b i)
    · by_cases he : I = ∅
      · simp [he]
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr he
      have hv : (0 : ℚ) < #V := by exact_mod_cast (h i hi).trans_le (card_le_card (H i hi).2.2.1)
      apply le_of_mul_le_mul_left _ hv
      rw [mul_one, mul_sum]
      have aux (i) (hi : i ∈ I) := mass_delete (H i hi).1 (H i hi).2.1
        (H i hi).2.2.1 (H i hi).2.2.2 (h i hi)
      rw [← sum_congr rfl aux, sum_comm]
      calc
        _ ≤ ∑ _x ∈ V, (1 : ℚ) := by
          refine sum_le_sum fun x hx => ?_
          rw [← sum_filter]
          apply ih (V.erase x) (erase_ssubset hx) _ (fun i => (b i).erase x)
          · intro i hi
            obtain ⟨hi, hx⟩ := mem_filter.mp hi
            obtain ⟨h₁, h₂, h₃, h₄⟩ := H i hi
            exact ⟨fun y hy => mem_erase.mpr ⟨by rintro rfl; contradiction, h₁ hy⟩,
              h₂, erase_subset_erase _ h₃, h₄.mono_right (erase_subset _ _)⟩
          · intro i hi j hj hne
            obtain ⟨y, hy, hz⟩ := X i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hne
            exact ⟨y, hy, mem_erase.mpr ⟨fun e => (mem_filter.mp hi).2 (e ▸ hy), hz⟩⟩
        _ = _ := by simp
    · push Not at h
      obtain ⟨j, hj, hz⟩ := h
      have he : b j = ∅ := card_eq_zero.mp (by omega)
      have hs : I = {j} := by
        ext i
        rw [mem_singleton]
        refine ⟨fun hi => by_contra fun hne => ?_, by rintro rfl; exact hj⟩
        obtain ⟨x, _, hx⟩ := X i hi j hj hne
        simp [he] at hx
      simp [hs, he, mass]

end Pairs

variable {n k m : ℕ}

abbrev Fam (n : ℕ) := Finset (Finset (Fin n))

def layer (n k : ℕ) : Fam n := powersetCard k univ

def dual (k : ℕ) (F : Fam n) : Fam n :=
  (layer n k).filter fun A => ∀ P ∈ powersetCard 2 A, ∀ B ∈ F, ¬ P ⊆ B

lemma mem_dual {F : Fam n} {A : Finset (Fin n)} :
    A ∈ dual k F ↔ #A = k ∧ ∀ P ∈ powersetCard 2 A, ∀ B ∈ F, ¬ P ⊆ B := by
  simp [dual, layer]

def generates (F U : Fam n) : Prop :=
  ∀ A ∈ U, ∀ P ∈ powersetCard 2 A, ∃ B ∈ F, P ⊆ B

lemma compress (U : Fam n) (hu : U ⊆ layer n k) :
    ∃ F ⊆ U, #F ≤ (n-k+2).choose 2 ∧ generates F U := by
  classical
  have he : (U.powerset.filter fun F => generates F U).Nonempty :=
    ⟨U, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, fun A ha _ hp =>
      ⟨A, ha, (mem_powersetCard.mp hp).1⟩⟩⟩
  obtain ⟨F, hf, hmin⟩ := exists_min_image _ Finset.card he
  obtain ⟨hf, hg⟩ := mem_filter.mp hf
  have hfu := mem_powerset.mp hf
  refine ⟨F, hfu, ?_, hg⟩
  have hp (A) (ha : A ∈ F) :
      ∃ P : Finset (Fin n), #P = 2 ∧ P ⊆ A ∧ ∀ B ∈ F, A ≠ B → ¬ P ⊆ B := by
    have hbad : ¬ generates (F.erase A) U := by
      intro hb
      exact (card_erase_lt_of_mem ha).not_ge (hmin _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans hfu), hb⟩))
    unfold generates at hbad
    push Not at hbad
    obtain ⟨B, hb, P, hP, hnone⟩ := hbad
    obtain ⟨C, hc, hpc⟩ := hg B hb P hP
    have : C = A := by_contra fun e => hnone C (mem_erase.mpr ⟨e, hc⟩) hpc
    exact ⟨P, (mem_powersetCard.mp hP).2, this ▸ hpc,
      fun D hd e => hnone D (mem_erase.mpr ⟨e.symm, hd⟩)⟩
  choose! p hp using hp
  have hb := pair_bound univ F p (fun A => Aᶜ) (fun A ha => ⟨subset_univ _, (hp A ha).1,
    subset_univ _, disjoint_left.mpr (fun x hx h => (mem_compl.mp h) ((hp A ha).2.1 hx))⟩)
    (fun A ha B hb e => by
      obtain ⟨x, hx, hx'⟩ := not_subset.mp ((hp A ha).2.2 B hb e)
      exact ⟨x, hx, mem_compl.mpr hx'⟩)
  have hs (A) (ha : A ∈ F) : mass #Aᶜ = mass (n-k) := by
    rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp (hu (hfu ha))).2]
  rw [sum_congr rfl hs, sum_const, nsmul_eq_mul, mass, ← mul_div_assoc, mul_one] at hb
  have hd : (0 : ℚ) < (n-k+2).choose 2 := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n-k+2)
  rw [div_le_iff₀ hd, one_mul] at hb
  exact_mod_cast hb

def covers (m : ℕ) (F : Fam n) : Prop :=
  ∀ S : Finset (Fin n), #S = m → ∃ B ∈ F, B ⊆ S

lemma small_iff :
    (∃ G : SimpleGraph (Fin n), Erdos805.IsLocallyRamsey G m k) ↔
    ∃ F ⊆ layer n k, #F ≤ (n-k+2).choose 2 ∧ covers m (dual k F) ∧
      covers m (dual k (dual k F)) := by
  classical
  constructor
  · rintro ⟨G, h⟩
    let U := (layer n k).filter fun C : Finset (Fin n) => G.IsClique C
    have hu : U ⊆ layer n k := filter_subset _ _
    obtain ⟨F,hf,hc,hg⟩ := compress U hu
    refine ⟨F, hf.trans hu, hc, ?_, ?_⟩
    · intro S hs
      obtain ⟨I, hi, hik, hin⟩ := (h S hs).2
      obtain ⟨B, hb, hbk⟩ := exists_subset_card_eq hik
      refine ⟨B, mem_dual.mpr ⟨hbk, ?_⟩, hb.trans hi⟩
      intro P hp A ha hpa
      obtain ⟨hpb, h₂⟩ := mem_powersetCard.mp hp
      obtain ⟨x, y, e, rfl⟩ := card_eq_two.mp h₂
      have ha' := (mem_filter.mp (hf ha)).2
      exact hin (hb (hpb (by simp : x ∈ ({x,y} : Finset _))))
        (hb (hpb (by simp : y ∈ ({x,y} : Finset _)))) e
        (ha' (hpa (by simp)) (hpa (by simp)) e)
    · intro S hs
      obtain ⟨C, hc, hck, hcl⟩ := (h S hs).1
      obtain ⟨B, hb, hbk⟩ := exists_subset_card_eq hck
      refine ⟨B, mem_dual.mpr ⟨hbk, ?_⟩, hb.trans hc⟩
      intro P hp A ha hpa
      have hbu : B ∈ U := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hbk⟩,
        hcl.subset hb⟩
      obtain ⟨D, hd, hpd⟩ := hg B hbu P hp
      exact (mem_dual.mp ha).2 P (mem_powersetCard.mpr ⟨hpa,
        (mem_powersetCard.mp hp).2⟩) D hd hpd
  · rintro ⟨F, -, -, hi, hc⟩
    let G : SimpleGraph (Fin n) := {
      Adj x y := x ≠ y ∧ ∀ A ∈ dual k F, x ∈ A → y ∉ A
      symm := by
        constructor
        intro x y h
        exact ⟨h.1.symm, fun A ha hy hx => h.2 A ha hx hy⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
    refine ⟨G, fun S hs => ?_⟩
    obtain ⟨I, hi, his⟩ := hi S hs
    obtain ⟨C, hc, hcs⟩ := hc S hs
    refine ⟨⟨C, hcs, (mem_dual.mp hc).1.ge, ?_⟩,
      I, his, (mem_dual.mp hi).1.ge, ?_⟩
    · intro x hx y hy e
      refine ⟨e, fun A ha hxa hya => (mem_dual.mp hc).2 {x,y}
        (mem_powersetCard.mpr ⟨?_, by simp [e]⟩) A ha ?_⟩
      · exact insert_subset hx (singleton_subset_iff.mpr hy)
      · exact insert_subset hxa (singleton_subset_iff.mpr hya)
    · intro x hx y hy _ he
      exact he.2 I hi hx hy

def term (n m u : ℕ) : ℕ :=
  if u ≤ m then (n-u).choose (m-u) else 0

def coeff (m : ℕ) (F : Fam n) : ℤ :=
  ∑ T ∈ F.powerset, (-1 : ℤ)^#T * term n m #(T.biUnion id)

def contained (F : Fam n) (S : Finset (Fin n)) := F.filter (· ⊆ S)

lemma count_term (m : ℕ) (F T : Fam n) (ht : T ⊆ F) :
    #((layer n m).filter fun S => T ⊆ contained F S) = term n m #(T.biUnion id) := by
  have he : ((layer n m).filter fun S => T ⊆ contained F S) =
      ((layer n m).filter fun S => T.biUnion id ⊆ S) := by
    ext S
    rw [mem_filter, mem_filter]
    unfold contained
    apply and_congr_right
    intro _
    constructor
    · intro h x hx
      obtain ⟨A, ha, hx⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp (h ha)).2 hx
    · intro h A ha
      exact mem_filter.mpr ⟨ht ha, fun x hx => h (mem_biUnion.mpr ⟨A, ha, hx⟩)⟩
  rw [he, term]
  split
  · unfold layer
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by assumption),
      card_univ, Fintype.card_fin]
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro S hs
    obtain ⟨hs, ha⟩ := mem_filter.mp hs
    have := (card_le_card ha).trans_eq (mem_powersetCard.mp hs).2
    contradiction

lemma count_coeff (m : ℕ) (F : Fam n) :
    coeff m F = (#((layer n m).filter fun S => contained F S = ∅) : ℤ) := by
  have e (S : Finset (Fin n)) :
      (if contained F S = ∅ then (1 : ℤ) else 0) =
      ∑ T ∈ F.powerset, if T ⊆ contained F S then (-1 : ℤ)^#T else 0 := by
    rw [← sum_filter, ← sum_powerset_neg_one_pow_card]
    have h : F.powerset.filter (· ⊆ contained F S) = (contained F S).powerset := by
      ext T
      simp only [mem_filter, mem_powerset]
      exact ⟨And.right, fun ht => ⟨ht.trans (filter_subset _ _), ht⟩⟩
    rw [h]
  rw [← sum_boole]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun T ht => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, count_term m F T (mem_powerset.mp ht), mul_comm]

lemma coeff_zero (m : ℕ) (F : Fam n) :
    coeff m F = 0 ↔ covers m F := by
  rw [count_coeff, Nat.cast_eq_zero, card_eq_zero, eq_empty_iff_forall_notMem]
  simp [covers, layer, contained]

def pool (n k : ℕ) : Finset (Fam n) :=
  (layer n k).powerset.filter fun F => #F ≤ (n-k+2).choose 2

def detector (n k m : ℕ) : ℤ :=
  ∏ F ∈ pool n k, (coeff m (dual k F) + coeff m (dual k (dual k F)))

def threshold (n k : ℕ) : ℕ :=
  #((range (n+1)).filter fun t => detector n k t ≠ 0)

theorem detector_zero :
    detector n k m = 0 ↔ ∃ G : SimpleGraph (Fin n), Erdos805.IsLocallyRamsey G m k := by
  rw [detector, prod_eq_zero_iff, small_iff]
  have h (A B : Fam n) : coeff m A + coeff m B = 0 ↔ covers m A ∧ covers m B := by
    rw [← coeff_zero, ← coeff_zero, count_coeff, count_coeff]
    omega
  simp only [h, pool, mem_filter, mem_powerset, and_assoc]

theorem threshold_le_iff :
    threshold n k ≤ m ↔ ∃ G : SimpleGraph (Fin n), Erdos805.IsLocallyRamsey G m k := by
  classical
  have mono {s t : ℕ} (hs : s ≤ t) (hd : detector n k s = 0) : detector n k t = 0 := by
    obtain ⟨G,hg⟩ := detector_zero.mp hd
    apply detector_zero.mpr
    refine ⟨G, fun S he => ?_⟩
    obtain ⟨T, ht, hc⟩ := exists_subset_card_eq (hs.trans_eq he.symm)
    obtain ⟨⟨C, h, h'⟩, I, g, g'⟩ := hg T hc
    exact ⟨⟨C, h.trans ht, h'⟩, I, g.trans ht, g'⟩
  rw [← detector_zero, threshold]
  constructor
  · intro h
    by_contra hd
    have hm : m ≤ n := by
      by_contra! hmn
      apply hd
      refine detector_zero.mpr ⟨⊥, fun S hs => ?_⟩
      have := card_le_univ S
      simp [hs] at this
      omega
    have he : range (m+1) ⊆ (range (n+1)).filter fun t => detector n k t ≠ 0 := by
      intro t ht
      rw [mem_range_succ_iff] at ht
      exact mem_filter.mpr ⟨mem_range_succ_iff.mpr (ht.trans hm), fun e => hd (mono ht e)⟩
    have := card_le_card he
    rw [card_range] at this
    omega
  · intro h
    refine (card_le_card (t := range m) ?_).trans_eq (card_range _)
    intro t ht
    exact mem_range.mpr (lt_of_not_ge fun e => (mem_filter.mp ht).2 (mono e h))

/- ## A quantitative bound on the initial nonzero terms

We refine the extraction argument of Alon and Sudakov (arXiv:0706.4099).
The final disjoint packing argument is adapted from the proof by @senamakel
and its shortened version in the Left To Solve solution of the Alon–Sudakov
variant. Here two successive incidence counts retain all binomial factors.
In particular the factor binom(k,h) cancels, since each independent k-set
can be split in all possible ways.
-/

section Lower

variable {G : SimpleGraph (Fin n)} {h z : ℕ}

noncomputable def common (G : SimpleGraph (Fin n)) (W X : Finset (Fin n)) : Finset (Fin n) :=
  open scoped Classical in
  W.filter fun v => ∀ x ∈ X, x ≠ v ∧ ¬G.Adj x v

lemma extraction (H : Erdos805.IsLocallyRamsey G m k)
    (W : Finset (Fin n)) (hw : m ≤ #W) (hk : k ≤ m) (hh : h ≤ k)
    (hz : 0 < z)
    (he : m.choose k * (z-1).choose (k-h) < (#W-h).choose (k-h)) :
    ∃ X ⊆ W, #X = h ∧ G.IsIndepSet X ∧ z ≤ #(common G W X) := by
  classical
  let T := (powersetCard k W).filter fun I : Finset (Fin n) => G.IsIndepSet I
  have h₁ : (#W).choose m * 1 ≤ #T * (#W-k).choose (m-k) := by
    rw [← card_powersetCard]
    apply card_mul_le_card_mul (fun S I => I ⊆ S)
    · intro S hs
      obtain ⟨hs, e⟩ := mem_powersetCard.mp hs
      obtain ⟨I, hi, hi', hI⟩ := (H S e).2
      obtain ⟨A, ha, hA⟩ := exists_subset_card_eq hi'
      exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨ha.trans (hi.trans hs), hA⟩, hI.mono ha⟩, ha.trans hi⟩⟩
    · intro I hi
      obtain ⟨hi, e⟩ := mem_powersetCard.mp (mem_filter.mp hi).1
      rw [bipartiteBelow, card_filter_powersetCard_subset _ _ _ hi (e.trans_le hk), e]
  have h₂ : (#W).choose k ≤ #T * m.choose k := by
    apply le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : m-k ≤ #W-k))
    rw [← Nat.choose_mul hk, mul_assoc, mul_comm (m.choose k), ← mul_assoc]
    simpa using Nat.mul_le_mul_right (m.choose k) h₁
  by_contra! bad
  have h₃ : #T * k.choose h ≤ (#W).choose h * (z-1).choose (k-h) := by
    rw [← card_powersetCard]
    apply card_mul_le_card_mul (fun I X => X ⊆ I)
    · intro I hi
      obtain ⟨hi, e⟩ := mem_powersetCard.mp (mem_filter.mp hi).1
      rw [← e, ← card_powersetCard]
      exact card_le_card fun X hx => by
        obtain ⟨hX, eX⟩ := mem_powersetCard.mp hx
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hX.trans hi, eX⟩, hX⟩
    · intro X hx
      obtain ⟨hx, e⟩ := mem_powersetCard.mp hx
      by_cases hi : G.IsIndepSet X
      · have hw' : #(common G W X) ≤ z - 1 := by have := bad X hx e hi; omega
        refine le_trans ?_ (Nat.choose_le_choose _ hw')
        rw [← card_powersetCard]
        refine card_le_card_of_injOn (fun I => I \ X) ?_ ?_
        · intro I hI
          obtain ⟨hI, hxi⟩ := mem_filter.mp hI
          obtain ⟨hI, hi⟩ := mem_filter.mp hI
          obtain ⟨hiw, hc⟩ := mem_powersetCard.mp hI
          refine mem_powersetCard.mpr ⟨?_, by rw [card_sdiff_of_subset hxi, hc, e]⟩
          intro v hv
          obtain ⟨hv, hnv⟩ := mem_sdiff.mp hv
          refine mem_filter.mpr ⟨hiw hv, fun x hx => ?_⟩
          have hne : x ≠ v := by rintro rfl; contradiction
          exact ⟨hne, hi (hxi hx) hv hne⟩
        · intro I hI J hJ he
          exact (sdiff_union_of_subset (mem_filter.mp hI).2).symm.trans
            ((congrArg (· ∪ X) he).trans (sdiff_union_of_subset (mem_filter.mp hJ).2))
      · have : bipartiteBelow (fun I X => X ⊆ I) T X = ∅ := by
          refine eq_empty_of_forall_notMem fun I hI => ?_
          obtain ⟨hI, hxi⟩ := mem_filter.mp hI
          exact hi ((mem_filter.mp hI).2.mono hxi)
        rw [this, card_empty]
        exact Nat.zero_le _
  apply he.not_ge
  apply le_of_mul_le_mul_left _ (Nat.choose_pos (by omega : h ≤ #W))
  rw [← Nat.choose_mul hh]
  calc
    _ ≤ #T * m.choose k * k.choose h := Nat.mul_le_mul_right _ h₂
    _ = #T * k.choose h * m.choose k := by ring
    _ ≤ (#W).choose h * (z-1).choose (k-h) * m.choose k := Nat.mul_le_mul_right _ h₃
    _ = _ := by ring

lemma choose_scale (a z l : ℕ) :
    a ^ l * z.choose l ≤ (a*z).choose l := by
  have h (i : ℕ) : a ^ i * z.descFactorial i ≤ (a*z).descFactorial i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
      have hl : a * (z-i) ≤ a*z-i := by
        rw [Nat.mul_sub]
        by_cases ha : a = 0
        · simp [ha]
        · have := Nat.le_mul_of_pos_left i (show 0 < a by omega)
          omega
      exact le_trans (by ring_nf; exact le_rfl) (Nat.mul_le_mul hl ih)
  apply le_of_mul_le_mul_left _ (Nat.factorial_pos l)
  simpa only [Nat.descFactorial_eq_factorial_mul_choose, mul_left_comm, mul_comm, mul_assoc]
    using h l

lemma packing_bound (H : Erdos805.IsLocallyRamsey G m k)
    (hk : 2 ≤ k) (h₀ : k ≤ m) (q r : ℕ) (hq : 0 < q)
    (hb : m.choose k < q ^ (k - k/2))
    (hn : m * (q + 1)^r + m ≤ n) :
    (k-1) * (r * (k/2)) < m := by
  classical
  have big (r : ℕ) (W : Finset (Fin n)) (hw : m * (q + 1)^r ≤ #W) :
      ∃ I ⊆ W, r * (k/2) ≤ #I ∧ G.IsIndepSet I := by
    induction r generalizing W with
    | zero => exact ⟨∅, by simp⟩
    | succ r ih =>
      let z := m * (q+1)^r
      have hm : m ≤ z := Nat.le_mul_of_pos_right _ (by positivity)
      rw [pow_succ, ← mul_assoc] at hw
      change z * (q + 1) ≤ #W at hw
      rw [mul_add, mul_one, mul_comm z] at hw
      have he : m.choose k * (z-1).choose (k-k/2) < (#W-k/2).choose (k-k/2) := by
        calc
          _ < q ^ (k-k/2) * (z-1).choose (k-k/2) :=
            Nat.mul_lt_mul_of_pos_right hb (Nat.choose_pos (by omega))
          _ ≤ q ^ (k-k/2) * z.choose (k-k/2) :=
            Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
          _ ≤ (q*z).choose (k-k/2) := choose_scale _ _ _
          _ ≤ _ := Nat.choose_le_choose _ (by omega)
      obtain ⟨X, hx, ex, ix, hc⟩ := extraction H W (by omega) h₀ (by omega) (by omega) he
      obtain ⟨J, hj, ej, ij⟩ := ih _ hc
      have hd : Disjoint X J := disjoint_left.mpr fun v hv hj' =>
        ((mem_filter.mp (hj hj')).2 v hv).1 rfl
      refine ⟨X ∪ J, union_subset hx (hj.trans (filter_subset _ _)), ?_, ?_⟩
      · rw [card_union_of_disjoint hd, ex, Nat.succ_mul]
        omega
      · push_cast
        have : Std.Symm (¬G.Adj · ·) := ⟨fun _ _ a b => a b.symm⟩
        exact Set.pairwise_union_of_symm.mpr ⟨ix, ij, fun v hv w hw _ =>
          ((mem_filter.mp (hj hw)).2 v hv).2⟩
  have small {U : Finset (Fin n)} {j : ℕ} (hj : j < k)
      (hc : ∀ C ⊆ U, G.IsClique C → #C ≤ j) : #U < m := by
    by_contra! hu
    obtain ⟨S, hs, e⟩ := exists_subset_card_eq hu
    obtain ⟨C, hC, hC', hC''⟩ := (H S e).1
    exact hj.not_ge (hC'.trans (hc C (hC.trans hs) hC''))
  have pack (j : ℕ) (hj : j < k) :
      ∃ U : Finset (Fin n), j * (r * (k/2)) ≤ #U ∧ ∀ C ⊆ U, G.IsClique C → #C ≤ j := by
    induction j with
    | zero => exact ⟨∅, by simp⟩
    | succ j ih =>
      obtain ⟨U, hu, hc⟩ := ih (by omega)
      have := small (by omega) hc
      obtain ⟨I, hi, hi', hi''⟩ := big r Uᶜ (by rw [card_compl, Fintype.card_fin]; omega)
      refine ⟨U ∪ I, ?_, fun C hC hC' => ?_⟩
      · rw [card_union_of_disjoint (le_compl_iff_disjoint_left.mp hi), Nat.succ_mul]
        exact Nat.add_le_add hu hi'
      · have h₁ := hc (C \ I) (by grind) (hC'.subset (by simp))
        have h₂ : #(C ∩ I) ≤ 1 := card_le_one.mpr fun x hx y hy => by
          obtain ⟨hxc, hxi⟩ := mem_inter.mp hx
          obtain ⟨hyc, hyi⟩ := mem_inter.mp hy
          exact by_contra fun e => hi'' hxi hyi e (hC' hxc hyc e)
        grind
  obtain ⟨U, hu, hc⟩ := pack (k-1) (by omega)
  exact hu.trans_lt (small (by omega) hc)

lemma binomial_exp (hk : 0 < k) :
    (m.choose k : ℝ) ≤ ((m : ℝ) / k * Real.exp 1)^k := by
  calc
    _ ≤ (m : ℝ)^k / k.factorial := Nat.choose_le_pow_div k m
    _ = ((m : ℝ)/k)^k * ((k : ℝ)^k / k.factorial) := by
      rw [div_pow]
      field_simp
    _ ≤ ((m : ℝ)/k)^k * Real.exp k :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k) (by positivity)
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul, mul_one]

variable {L l : ℝ} {q r : ℕ}

lemma exp_scale (he : Real.exp l = L) (hl : 6000 ≤ l) : 1000 * l ^ 2 ≤ L := by
  have h := Real.pow_div_factorial_le_exp l (by linarith) 3
  rw [he] at h
  norm_num [Nat.factorial] at h
  nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg l)]

lemma step_cost (hm : (m : ℝ) ≤ L^3 / (8*l)) (hl : 6000 ≤ l) (hp : 100 ≤ L)
    (hk : L ≤ (k : ℝ)) (hq : L^4 / 4 ≤ (q : ℝ) + 1) :
    m.choose k < q ^ (k-k/2) := by
  have hk' : 2 ≤ k := by exact_mod_cast (show (2 : ℝ) ≤ k by linarith)
  have h₁ : (m : ℝ) / k * Real.exp 1 < L^2/4 := by
    have hv : (m : ℝ) < (L^2/16)*k := by
      refine hm.trans_lt ?_
      rw [div_lt_iff₀ (by linarith : 0 < 8*l)]
      have ht := mul_le_mul hk hl (by norm_num) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg L), show 0 < L^3 by positivity]
    have hd : (m : ℝ)/k < L^2/16 := (div_lt_iff₀ (by positivity)).mpr hv
    have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    exact (mul_lt_mul_of_pos_right hd (Real.exp_pos 1)).trans_le
      (by nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg L)])
  have h₂ : (L^2/4)^2 ≤ (q : ℝ) := by
    have : (100 : ℝ)^4 ≤ L^4 := by gcongr
    nlinarith
  have h₃ : 1 ≤ L^2/4 := by nlinarith
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow]
  calc
    _ ≤ _ := binomial_exp (m := m) (show 0 < k by omega)
    _ < (L^2/4)^k := pow_lt_pow_left₀ h₁ (by positivity) (by omega)
    _ ≤ (L^2/4)^(2*(k-k/2)) := pow_le_pow_right₀ h₃ (by omega)
    _ ≤ _ := by rw [pow_mul]; gcongr

lemma room (he : Real.exp l = L) (hn : Real.exp L = n)
    (hl : 6000 ≤ l) (hm : (m : ℝ) ≤ L^3 / (8*l))
    (hq : (q : ℝ) ≤ L^4 / 4)
    (hr : (r : ℝ) ≤ L/(4*l)+2) :
    m * (q+1)^r + m ≤ n := by
  have hL := exp_scale he hl
  have hp : 100 ≤ L := by nlinarith
  have h₁ : (q : ℝ) + 1 ≤ Real.exp (4*l - 1) := by
    rw [Real.exp_sub, show (4 : ℝ)*l = (4 : ℕ)*l by norm_num, Real.exp_nat_mul, he]
    rw [le_div_iff₀ (Real.exp_pos 1)]
    have h : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have : (100 : ℝ)^4 ≤ L^4 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (q : ℝ) + 1 by positivity)]
  have h₂ : 2 * (m : ℝ) ≤ Real.exp (3*l) := by
    rw [show (3 : ℝ)*l = (3 : ℕ)*l by norm_num, Real.exp_nat_mul, he]
    rw [le_div_iff₀ (by linarith : 0 < 8*l)] at hm
    nlinarith [show 0 ≤ (m : ℝ) by positivity]
  have h₃ : 3*l + (r : ℝ)*(4*l-1) ≤ L := by
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hr
      (by linarith : 0 ≤ 4*l-1))) ?_
    field_simp
    nlinarith
  have h₄ : m ≤ m * (q+1)^r := Nat.le_mul_of_pos_right _ (by positivity)
  refine le_trans (show m * (q+1)^r + m ≤ 2*m*(q+1)^r by linarith) ?_
  rw [← Nat.cast_le (α := ℝ), ← hn]
  push_cast
  calc
    _ ≤ Real.exp (3*l) * Real.exp (4*l-1)^r := by gcongr
    _ = Real.exp (3*l + (r : ℝ)*(4*l-1)) := by rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr h₃

lemma gain (hl : 6000 ≤ l) (hp : 100 ≤ L)
    (hk : L ≤ (k : ℝ)) (hr : L/(4*l)+1 ≤ (r : ℝ)) :
    L^3 / (8*l) ≤ ((k-1 : ℕ) : ℝ) * ((r : ℝ) * ((k/2 : ℕ) : ℝ)) := by
  have hk' : 2 ≤ k := by exact_mod_cast (show (2 : ℝ) ≤ k by linarith)
  have h₁ : L-1 ≤ ((k-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    linarith
  have h₂ : (L-1)/2 ≤ ((k/2 : ℕ) : ℝ) := by
    have : (k : ℝ) ≤ 2*((k/2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ 2*(k/2)+1)
    linarith
  calc
    _ ≤ (L-1) * ((L/(4*l)+1) * ((L-1)/2)) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (L-1))]
    _ ≤ _ := by
      have : 0 ≤ L-1 := by linarith
      gcongr

/-- Explicit obstruction at the coefficient 1/8 for sufficiently large n. -/
theorem threshold_growth :
    ∀ᶠ n : ℕ in atTop, (Real.log n)^2 ≤ (Real.log n)^3 / (8 * Real.log (Real.log n)) ∧
      (Real.log n)^3 / (8 * Real.log (Real.log n)) < (threshold n ⌈Real.log n⌉₊ : ℝ) := by
  filter_upwards [(Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 6000,
    eventually_gt_atTop 0] with n hl hn
  change 6000 ≤ Real.log (Real.log n) at hl
  have hn' := Real.exp_log (show (0 : ℝ) < n by positivity)
  have hL : 0 < Real.log n :=
    (Real.log_natCast_nonneg n).lt_of_ne' fun e => by norm_num [e] at hl
  have he := Real.exp_log hL
  generalize Real.log (Real.log n) = l at *
  generalize Real.log n = L at *
  have hL' := exp_scale he hl
  have hp : 100 ≤ L := by nlinarith
  constructor
  · rw [le_div_iff₀ (by linarith : 0 < 8*l)]
    nlinarith [mul_le_mul_of_nonneg_left (show 8*l ≤ L by nlinarith) (sq_nonneg L)]
  by_contra! hm
  let k := ⌈L⌉₊
  let m := threshold n k
  let q := ⌊L^4/4⌋₊
  let r := ⌈L/(4*l)⌉₊ + 1
  change (m : ℝ) ≤ _ at hm
  have hk : L ≤ (k : ℝ) := Nat.le_ceil _
  have hk' : 2 ≤ k := by exact_mod_cast (show (2 : ℝ) ≤ k by linarith)
  have hq₁ : (q : ℝ) ≤ L^4/4 := Nat.floor_le (by positivity)
  have hq₂ : L^4/4 ≤ (q : ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hq : 0 < q := Nat.floor_pos.mpr (by nlinarith [show (100 : ℝ)^4 ≤ L^4 by gcongr])
  have hr₁ : L/(4*l)+1 ≤ (r : ℝ) := by
    unfold r
    push_cast
    exact add_le_add_left (Nat.le_ceil _) _
  have hr₂ : (r : ℝ) ≤ L/(4*l)+2 := by
    unfold r
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ L/(4*l) by positivity)]
  have hroom := room he hn' hl hm hq₁ hr₂
  obtain ⟨G, H⟩ := (threshold_le_iff (n := n) (k := k) (m := m)).mp le_rfl
  have h₀ : k ≤ m := by
    obtain ⟨S, _, hs⟩ := exists_subset_card_eq
      (show m ≤ #(univ : Finset (Fin n)) by rw [card_univ, Fintype.card_fin]; omega)
    obtain ⟨C, hc, hc', _⟩ := (H S hs).1
    exact hc'.trans ((card_le_card hc).trans_eq hs)
  have h := packing_bound H hk' h₀ q r hq (step_cost hm hl hp hk hq₂) hroom
  have hlower := gain hl hp hk hr₁
  exact h.not_ge (by exact_mod_cast hm.trans hlower)

end Lower
end OMA.Local805

open OMA.Local805

noncomputable def OMA.answer : Set (ℕ → ℕ) :=
  {g | ∀ᶠ n : ℕ in atTop, threshold n ⌈Real.log n⌉₊ ≤ g n ∧ g n < n}

theorem OMA.solution : Erdos805.erdos_805.parts.i.answer = OMA.answer →
    type_of% @Erdos805.erdos_805.parts.i := by
  intro h
  rw [h]
  ext g
  constructor
  · rintro ⟨ha, hb⟩
    change ∀ᶠ n : ℕ in atTop, _ at hb ⊢
    filter_upwards [ha, hb] with n hn hg
    exact ⟨threshold_le_iff.mpr hg, hn.2⟩
  · intro hg
    change ∀ᶠ n : ℕ in atTop, threshold n ⌈Real.log n⌉₊ ≤ g n ∧ g n < n at hg
    constructor
    · filter_upwards [hg, threshold_growth] with n h h'
      exact ⟨h'.1.trans (h'.2.le.trans (by exact_mod_cast h.1)), h.2⟩
    · unfold Erdos805.HasRamseyGraphs
      filter_upwards [hg] with n hn
      exact threshold_le_iff.mp hn.1
