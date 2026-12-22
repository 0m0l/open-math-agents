import OMAStatements.S_mo_294676

open Cardinal Ordinal Set Function
open scoped Cardinal Ordinal Classical

namespace OMA.P_mo_294676

open OMA.S_mo_294676

noncomputable section

abbrev Space := ℕ → Bool
abbrev Value := ℕ → ℕ
abbrev SpaceNat := ℕ → ℕ
abbrev Key := ℕ → Space
abbrev Index := (ω₁ : Ordinal.{0}).ToType

def rank (a : Index) : Ordinal.{0} := ((Ordinal.ToType.mk (o := ω₁)).symm a).val

lemma rank_lt (a : Index) : rank a < ω₁ := ((Ordinal.ToType.mk (o := ω₁)).symm a).property

lemma rank_strict : StrictMono rank := fun _ _ h =>
  (Ordinal.ToType.mk (o := ω₁)).symm.strictMono h

lemma omega_limit : Order.IsSuccLimit (ω₁ : Ordinal.{0}) := by
  rw [← Cardinal.ord_aleph]
  exact Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph _)

lemma rank_mk (a : Set.Iio (ω₁ : Ordinal.{0})) : rank (Ordinal.ToType.mk a) = a.val :=
  congrArg Subtype.val ((Ordinal.ToType.mk (o := ω₁)).symm_apply_apply a)

lemma pred_countable (a : Index) : Countable (Set.Iio a) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lt_aleph_one_iff.mp
  have hc : (rank a).card = Cardinal.mk (Set.Iio a) :=
    Ordinal.card_typein (r := (LT.lt : Index → Index → Prop)) a
  rw [← hc]
  apply Cardinal.lt_ord.mp
  rw [Cardinal.ord_aleph]
  exact rank_lt a

lemma index_bound (f : ℕ → Index) : ∃ a : Index, ∀ n, f n < a := by
  have h : (⨆ n, Order.succ (rank (f n))) < ω₁ :=
    Ordinal.iSup_lt_omega_one fun n => omega_limit.isSuccPrelimit.succ_lt (rank_lt (f n))
  let a : Index := Ordinal.ToType.mk ⟨_, h⟩
  refine ⟨a, fun n => rank_strict.lt_iff_lt.mp ?_⟩
  change rank (f n) < rank (Ordinal.ToType.mk ⟨_, h⟩)
  rw [rank_mk]
  exact (Order.lt_succ (rank (f n))).trans_le (Ordinal.le_iSup (fun n => Order.succ (rank (f n))) n)

def EventuallyEq (x y : Space) : Prop := ∃ N, ∀ n ≥ N, x n = y n

def Trigger (g : Key → SpaceNat) (d : Key) (x : Space) (n : ℕ) : Prop :=
  ∃ i ≤ n, ∀ j ∈ Finset.Icc n (g d n), x j = d i j

lemma trigger_congr {g : Key → SpaceNat} {d : Key} {x x' : Space} {n : ℕ}
    (h : ∀ j ≤ g d n, x j = x' j) :
    Trigger g d x n ↔ Trigger g d x' n := by
  constructor
  · rintro ⟨i, hi, hh⟩
    exact ⟨i, hi, fun j hj => (h j (Finset.mem_Icc.mp hj).2).symm.trans (hh j hj)⟩
  · rintro ⟨i, hi, hh⟩
    exact ⟨i, hi, fun j hj => (h j (Finset.mem_Icc.mp hj).2).trans (hh j hj)⟩


/- The Hausdorff gap construction uses a fresh reserve at each countable stage.
   Its use to separate a countable list from a tail follows Sierpiński's argument
   as presented in A W Miller, Special Subsets of the Real Line, section 5.
   The reserve argument also follows the treatment in Topology by Example:
   https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp0149/Gap.html -/

structure GapStep (A B : Index → Set ℕ) (a : Index) (L R : Set ℕ) : Prop where
  leftAlmost : ∀ b < a, (A b \ L).Finite
  rightAlmost : ∀ b < a, (B b \ R).Finite
  rightStrict : ∀ b < a, (R \ B b).Infinite
  rightInfinite : R.Infinite
  separated : Disjoint L R
  reserve : (L ∪ R)ᶜ.Infinite
  witnesses : ∀ n, {b | b < a ∧ L ∩ B b ⊆ Set.Iio n}.Finite

def GapPast (A B : Index → Set ℕ) (a : Index) : Prop :=
  ∀ b < a, GapStep A B b (A b) (B b)

lemma finite_cut {S : Set ℕ} (h : S.Finite) : ∃ n, S ⊆ Set.Iio n := by
  obtain ⟨n, hn⟩ := h.bddAbove
  exact ⟨n+1, fun _ hm => Nat.lt_succ_of_le (hn hm)⟩

lemma split_infinite {S : Set ℕ} (h : S.Infinite) :
    ∃ U V : Set ℕ, U ⊆ S ∧ V ⊆ S ∧ U.Infinite ∧ V.Infinite ∧ Disjoint U V := by
  let f := Nat.nth (· ∈ S)
  have hf := Nat.nth_strictMono h
  let U := Set.range (fun n => f (2*n))
  let V := Set.range (fun n => f (2*n+1))
  refine ⟨U, V, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact Nat.nth_mem_of_infinite h _
  · rintro _ ⟨n, rfl⟩
    exact Nat.nth_mem_of_infinite h _
  · exact Set.infinite_range_of_injective (fun i j hij => by have := hf.injective hij; omega)
  · exact Set.infinite_range_of_injective (fun i j hij => by have := hf.injective hij; omega)
  · rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    have := hf.injective hj
    omega

lemma GapPast.left_le {A B : Index → Set ℕ} {a b c : Index}
    (h : GapPast A B a) (hbc : b ≤ c) (hc : c < a) : (A b \ A c).Finite := by
  rcases hbc.eq_or_lt with rfl | hbc
  · simp
  · exact (h c hc).leftAlmost b hbc

lemma GapPast.right_le {A B : Index → Set ℕ} {a b c : Index}
    (h : GapPast A B a) (hbc : b ≤ c) (hc : c < a) : (B b \ B c).Finite := by
  rcases hbc.eq_or_lt with rfl | hbc
  · simp
  · exact (h c hc).rightAlmost b hbc

lemma GapPast.cross {A B : Index → Set ℕ} {a b c : Index}
    (h : GapPast A B a) (hb : b < a) (hc : c < a) : (A b ∩ B c).Finite := by
  rcases le_total b c with hbc | hcb
  · exact (h.left_le hbc hc).subset fun _ hz =>
      ⟨hz.1, fun hx => Set.disjoint_left.mp (h c hc).separated hx hz.2⟩
  · exact (h.right_le hcb hb).subset fun _ hz =>
      ⟨hz.2, fun hx => Set.disjoint_left.mp (h b hb).separated hz.1 hx⟩

lemma cofinal_predecessors (a : Index) (ha : (Set.Iio a).Nonempty) :
    ∃ γ : ℕ → Index, (∀ n, γ n < a) ∧ Monotone γ ∧ ∀ b < a, ∃ n, b ≤ γ n := by
  letI : Nonempty (Set.Iio a) := ha.to_subtype
  letI : Countable (Set.Iio a) := pred_countable a
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set.Iio a)
  let γ : ℕ → Index := Nat.rec (f 0).val (fun n x => max x (f (n+1)).val)
  have hγ (n : ℕ) : γ n < a := by
    induction n with
    | zero => exact (f 0).property
    | succ n ih => exact max_lt_iff.mpr ⟨ih, (f (n+1)).property⟩
  have hle (n : ℕ) : (f n).val ≤ γ n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right .. 
  refine ⟨γ, hγ, monotone_nat_of_le_succ (fun _ => le_max_left ..), fun b hb => ?_⟩
  obtain ⟨n, hn⟩ := hf ⟨b,hb⟩
  have hnb : (f n).val = b := congrArg Subtype.val hn
  exact ⟨n, hnb ▸ hle n⟩

lemma extend_gap {A B : Index → Set ℕ} {a : Index} (past : GapPast A B a) :
    ∃ P : Set ℕ × Set ℕ, GapStep A B a P.1 P.2 := by
  classical
  by_cases ha : (Set.Iio a).Nonempty
  swap
  · have hno (b : Index) (hb : b < a) : False := ha ⟨b,hb⟩
    obtain ⟨U,V,_,_,hU,hV,hUV⟩ := split_infinite (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
    refine ⟨(∅,U), ⟨fun b hb => (hno b hb).elim, fun b hb => (hno b hb).elim,
      fun b hb => (hno b hb).elim, hU, Set.empty_disjoint _,
      hV.mono ?_, fun n => Set.finite_empty.subset ?_⟩⟩
    · intro m hm
      simpa using fun h => Set.disjoint_left.mp hUV h hm
    · intro b hb
      exact (hno b hb.1).elim
  obtain ⟨γ, hγ, hmono, hcof⟩ := cofinal_predecessors a ha
  let R (j : ℕ) := (A (γ j) ∪ B (γ j))ᶜ
  have hres (j k : ℕ) (hj : j ≤ k) : (R k \ R j).Finite := by
    apply ((past.left_le (hmono hj) (hγ k)).union
      (past.right_le (hmono hj) (hγ k))).subset
    intro m hm
    simp only [R, mem_sdiff, mem_compl_iff, not_not, mem_union] at hm ⊢
    rcases hm.2 with h | h
    · exact Or.inl ⟨h, fun hf => hm.1 (Or.inl hf)⟩
    · exact Or.inr ⟨h, fun hf => hm.1 (Or.inr hf)⟩
  have pickRes (k : ℕ) : ∃ m > k, ∀ j ≤ k, m ∈ R j := by
    let X := ⋃ j ∈ Set.Iic k, R k \ R j
    have hX : X.Finite := (Set.finite_Iic k).biUnion fun j hj => hres j k hj
    obtain ⟨m, hm, hk⟩ := ((past (γ k) (hγ k)).reserve.sdiff hX).exists_gt k
    exact ⟨m, hk, fun j hj => by
      by_contra h
      exact hm.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hm.1, h⟩⟩)⟩
  choose r hr hR using pickRes
  let S := Set.range r
  have hS : S.Infinite := Set.infinite_of_forall_exists_gt fun k => ⟨r k, Set.mem_range_self _, hr k⟩
  have hSR (j : ℕ) : (S \ R j).Finite := by
    apply ((Set.finite_Iio j).image r).subset
    rintro _ ⟨⟨k,rfl⟩, hk⟩
    exact ⟨k, lt_of_not_ge fun h => hk (hR k j h), rfl⟩
  have hSAB (b : Index) (hb : b < a) : (A b ∩ S).Finite ∧ (B b ∩ S).Finite := by
    obtain ⟨j,hj⟩ := hcof b hb
    constructor
    · apply ((past.left_le hj (hγ j)).union (hSR j)).subset
      intro m hm
      by_cases h : m ∈ A (γ j)
      · exact Or.inr ⟨hm.2, fun hf => hf (Or.inl h)⟩
      · exact Or.inl ⟨hm.1,h⟩
    · apply ((past.right_le hj (hγ j)).union (hSR j)).subset
      intro m hm
      by_cases h : m ∈ B (γ j)
      · exact Or.inr ⟨hm.2, fun hf => hf (Or.inr h)⟩
      · exact Or.inl ⟨hm.1,h⟩
  obtain ⟨U,V,hUS,hVS,hU,hV,hUV⟩ := split_infinite hS
  have chooseCut (k : ℕ) : ∃ M ≥ k, ∀ m ∈ A (γ k),
      (m ∈ S ∨ ∃ j < k, m ∈ B (γ j)) → m < M := by
    have hX : (A (γ k) ∩ S ∪ ⋃ j ∈ Set.Iio k, A (γ k) ∩ B (γ j)).Finite :=
      (hSAB _ (hγ k)).1.union ((Set.finite_Iio k).biUnion
        fun j _ => past.cross (hγ k) (hγ j))
    obtain ⟨M,hM⟩ := finite_cut hX
    refine ⟨max M k, le_max_right .., fun m hm h => (hM ?_).trans_le (le_max_left ..)⟩
    rcases h with h | ⟨j,hj,h⟩
    · exact Or.inl ⟨hm,h⟩
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj,hm,h⟩⟩)
  choose M hMk hM using chooseCut
  let k₀ (b : Index) := sInf {k : ℕ | b ≤ γ k}
  have hk₀ (b : Index) (hb : b < a) : b ≤ γ (k₀ b) :=
    Nat.sInf_mem (hcof b hb)
  have hless (b : Index) {j : ℕ} (hj : j < k₀ b) : γ j < b :=
    lt_of_not_ge (Nat.notMem_of_lt_sInf hj)
  let E : Set Index := {b | b < a ∧ ∀ k, b < γ k → A (γ k) ∩ B b ⊆ Set.Iio (M k)}
  have hE (j : ℕ) : (E ∩ Set.Iic (γ j)).Finite := by
    apply (((past (γ j) (hγ j)).witnesses (M j)).insert (γ j)).subset
    intro b hb
    rcases (show b ≤ γ j from hb.2).eq_or_lt with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hb.1.2 j h⟩
  have pickWitness (b : Index) :
      ∃ m, b < a → m ∈ B b ∧ k₀ b < m ∧ m ∉ S ∧ ∀ j < k₀ b, m ∉ B (γ j) := by
    by_cases hb : b < a
    swap
    · exact ⟨0, fun h => (hb h).elim⟩
    have hInf : ((B b \ ⋃ j ∈ Set.Iio (k₀ b), B (γ j)) \ S).Infinite := by
      rcases hk : k₀ b with _ | k
      · apply (((past b hb).rightInfinite).sdiff (hSAB b hb).2).mono
        intro m hm
        refine ⟨⟨hm.1, by simp⟩, fun hs => hm.2 ⟨hm.1,hs⟩⟩
      · have hkb : γ k < b := hless b (by omega)
        have hfin : (⋃ j ∈ Set.Iio (k+1), B (γ j) \ B (γ k)).Finite :=
          (Set.finite_Iio _).biUnion fun j hj =>
            past.right_le (hmono (Nat.lt_succ_iff.mp hj)) (hγ k)
        apply ((((past b hb).rightStrict _ hkb).sdiff hfin).sdiff (hSAB b hb).2).mono
        intro m hm
        refine ⟨⟨hm.1.1.1, ?_⟩, fun hs => hm.2 ⟨hm.1.1.1,hs⟩⟩
        intro hmem
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hmem
        obtain ⟨hj,hmem⟩ := Set.mem_iUnion.mp hj
        exact hm.1.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj,hmem,hm.1.1.2⟩⟩)
    obtain ⟨m, hm, hkm⟩ := hInf.exists_gt (k₀ b)
    exact ⟨m, fun _ => ⟨hm.1.1,hkm,hm.2,fun j hj hh =>
      hm.1.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj,hh⟩⟩)⟩⟩
  choose w hw using pickWitness
  let L : Set ℕ := (⋃ k, A (γ k) \ Set.Iio (M k)) ∪ w '' E
  have hLS : Disjoint L S := by
    rw [Set.disjoint_left]
    rintro m (hm | ⟨b,hb,rfl⟩) hs
    · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hm
      exact hk.2 (hM k m hk.1 (Or.inl hs))
    · exact (hw b hb.1).2.2.1 hs
  have hLB (j : ℕ) : (L ∩ B (γ j)).Finite := by
    apply (((Set.finite_Iic j).biUnion fun k _ => past.cross (hγ k) (hγ j)).union
      ((hE j).image w)).subset
    rintro m ⟨hm | ⟨b,hb,rfl⟩, hj⟩
    · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hm
      by_cases hkj : k ≤ j
      · exact Or.inl (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkj,hk.1,hj⟩⟩)
      · exact (hk.2 (hM k m hk.1 (Or.inr ⟨j,lt_of_not_ge hkj,hj⟩))).elim
    · by_cases hjk : k₀ b ≤ j
      · exact Or.inr ⟨b, ⟨hb, (hk₀ b hb.1).trans (hmono hjk)⟩, rfl⟩
      · exact ((hw b hb.1).2.2.2 j (lt_of_not_ge hjk) hj).elim
  let D := (⋃ k, B (γ k)) \ (L ∪ S)
  let Q := D ∪ U
  refine ⟨(L,Q), ⟨?_,?_,?_,hU.mono Set.subset_union_right,?_,?_,?_⟩⟩
  · intro b hb
    obtain ⟨k,hk⟩ := hcof b hb
    apply ((past.left_le hk (hγ k)).union (Set.finite_Iio (M k))).subset
    intro m hm
    by_cases hh : m ∈ A (γ k)
    · exact Or.inr (by
        by_contra h
        exact hm.2 (Or.inl (Set.mem_iUnion.mpr ⟨k,hh,h⟩)))
    · exact Or.inl ⟨hm.1,hh⟩
  · intro b hb
    obtain ⟨k,hk⟩ := hcof b hb
    apply (((past.right_le hk (hγ k)).union (hLB k)).union (hSAB b hb).2).subset
    intro m hm
    by_cases hh : m ∈ B (γ k)
    · by_cases hl : m ∈ L
      · exact Or.inl (Or.inr ⟨hl,hh⟩)
      · by_cases hs : m ∈ S
        · exact Or.inr ⟨hm.1,hs⟩
        · exact (hm.2 (Or.inl ⟨Set.mem_iUnion.mpr ⟨k,hh⟩, fun he => he.elim hl hs⟩)).elim
    · exact Or.inl (Or.inl ⟨hm.1,hh⟩)
  · intro b hb
    exact (hU.sdiff (hSAB b hb).2).mono fun _ hm =>
      ⟨Or.inr hm.1, fun hh => hm.2 ⟨hh,hUS hm.1⟩⟩
  · rw [Set.disjoint_left]
    intro m hm hq
    rcases hq with h | h
    · exact h.2 (Or.inl hm)
    · exact Set.disjoint_left.mp hLS hm (hUS h)
  · apply hV.mono
    intro m hm hh
    rcases hh with hl | hd | hu
    · exact Set.disjoint_left.mp hLS hl (hVS hm)
    · exact hd.2 (Or.inr (hVS hm))
    · exact Set.disjoint_left.mp hUV hu hm
  · intro n
    apply (((Set.finite_Iio n).biUnion fun k _ =>
      (past (γ k) (hγ k)).witnesses n).union (hE n)).subset
    intro b hb
    by_cases h : b ∈ E
    · have hw' := hw b hb.1
      have hlt : w b < n := hb.2 ⟨Or.inr ⟨b,h,rfl⟩,hw'.1⟩
      exact Or.inr ⟨h, (hk₀ b hb.1).trans (hmono (by omega))⟩
    · have he : ∃ k, b < γ k ∧ ¬ A (γ k) ∩ B b ⊆ Set.Iio (M k) := by
        by_contra! h'
        exact h ⟨hb.1,h'⟩
      obtain ⟨k,hbk,hk⟩ := he
      obtain ⟨m,hm,hml⟩ := Set.not_subset.mp hk
      have hmL : m ∈ L := Or.inl (Set.mem_iUnion.mpr ⟨k,hm.1,hml⟩)
      have hmn : m < n := hb.2 ⟨hmL,hm.2⟩
      have hkn : k < n := by
        exact (hMk k).trans_lt ((le_of_not_gt hml).trans_lt hmn)
      refine Or.inl (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkn,hbk,?_⟩⟩)
      intro y hy
      by_cases hyM : y < M k
      · exact hyM.trans_le (le_of_not_gt hml) |>.trans hmn
      · exact hb.2 ⟨Or.inl (Set.mem_iUnion.mpr ⟨k,hy.1,hyM⟩),hy.2⟩

lemma GapStep.transfer {A B A' B' : Index → Set ℕ} {a : Index} {L R : Set ℕ}
    (h : GapStep A B a L R) (hA : ∀ b < a, A b = A' b) (hB : ∀ b < a, B b = B' b) :
    GapStep A' B' a L R where
  leftAlmost b hb := hA b hb ▸ h.leftAlmost b hb
  rightAlmost b hb := hB b hb ▸ h.rightAlmost b hb
  rightStrict b hb := hB b hb ▸ h.rightStrict b hb
  rightInfinite := h.rightInfinite
  separated := h.separated
  reserve := h.reserve
  witnesses n := (h.witnesses n).subset fun b hb => ⟨hb.1, hB b hb.1 ▸ hb.2⟩

def makeGap (a : Index) (f : ∀ b : Index, b < a → Set ℕ × Set ℕ) : Set ℕ × Set ℕ :=
  let A (b : Index) := if h : b < a then (f b h).1 else ∅
  let B (b : Index) := if h : b < a then (f b h).2 else ∅
  if h : GapPast A B a then Classical.choose (extend_gap h) else (∅,∅)

def gapPair : Index → Set ℕ × Set ℕ :=
  (wellFounded_lt : WellFounded ((· < ·) : Index → Index → Prop)).fix makeGap

def gapLeft (a : Index) : Set ℕ := (gapPair a).1
def gapRight (a : Index) : Set ℕ := (gapPair a).2

lemma gap_step (a : Index) : GapStep gapLeft gapRight a (gapLeft a) (gapRight a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    let A (b : Index) := if b < a then gapLeft b else ∅
    let B (b : Index) := if b < a then gapRight b else ∅
    have ha (b : Index) (hb : b < a) : A b = gapLeft b := if_pos hb
    have hb (b : Index) (hb : b < a) : B b = gapRight b := if_pos hb
    have hp : GapPast A B a := by
      intro b hab
      rw [ha b hab, hb b hab]
      exact (ih b hab).transfer (fun c hc => (ha c (hc.trans hab)).symm)
        (fun c hc => (hb c (hc.trans hab)).symm)
    have hpair : gapPair a = Classical.choose (extend_gap hp) := by
      have hfix : gapPair a = makeGap a (fun b _ => gapPair b) :=
        WellFounded.fix_eq _ _ _
      rw [hfix]
      change (if h : GapPast A B a then Classical.choose (extend_gap h) else (∅,∅)) = _
      rw [dif_pos hp]
    have hn := (Classical.choose_spec (extend_gap hp)).transfer ha hb
    rw [← hpair] at hn
    exact hn

lemma index_uncountable : ¬ Countable Index := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType, ← Cardinal.ord_aleph,
    Cardinal.card_ord]
  exact not_le_of_gt Cardinal.aleph0_lt_aleph_one

lemma gap_not_separated (D : Set ℕ) :
    ¬ ∀ a, (gapLeft a \ D).Finite ∧ (D ∩ gapRight a).Finite := by
  classical
  intro hall
  choose n hn using fun a => finite_cut (hall a).2
  have hlarge : ∃ N : ℕ, ¬ (n ⁻¹' {N}).Countable := by
    by_contra! h
    exact index_uncountable (Set.countable_univ_iff.mp
      ((Set.countable_iUnion h).mono fun a _ => Set.mem_iUnion.mpr ⟨n a,rfl⟩))
  obtain ⟨N,hN⟩ := hlarge
  have hi : (n ⁻¹' {N}).Infinite := fun h => hN h.countable
  let f : ℕ ↪ (n ⁻¹' {N}) := hi.natEmbedding _
  let e (i : ℕ) : Index := (f i).val
  have he : Injective e := Subtype.val_injective.comp f.injective
  obtain ⟨a,ha⟩ := index_bound e
  obtain ⟨M,hM⟩ := finite_cut (hall a).1
  apply (Set.infinite_range_of_injective he)
    (((gap_step a).witnesses (max N M)).subset ?_)
  rintro _ ⟨i,rfl⟩
  refine ⟨ha i, ?_⟩
  intro m hm
  by_cases h : m ∈ D
  · have hcut := hn (e i) ⟨h,hm.2⟩
    change m < n (e i) at hcut
    have heq : n (e i) = N := (f i).property
    exact (heq ▸ hcut).trans_le (le_max_left ..)
  · have hcut : m < M := hM ⟨hm.1,h⟩
    exact hcut.trans_le (le_max_right ..)

def gapCode (a : Index) : Space := fun n => decide (n ∈ gapLeft a)

lemma gap_left_le {a b : Index} (h : a ≤ b) : (gapLeft a \ gapLeft b).Finite := by
  rcases h.eq_or_lt with rfl | h
  · simp
  · exact (gap_step b).leftAlmost a h

lemma gap_right_le {a b : Index} (h : a ≤ b) : (gapRight a \ gapRight b).Finite := by
  rcases h.eq_or_lt with rfl | h
  · simp
  · exact (gap_step b).rightAlmost a h

lemma gap_cross (a b : Index) : (gapLeft a ∩ gapRight b).Finite := by
  rcases le_total a b with h | h
  · exact (gap_left_le h).subset fun _ hm =>
      ⟨hm.1, fun ht => Set.disjoint_left.mp (gap_step b).separated ht hm.2⟩
  · exact (gap_right_le h).subset fun _ hm =>
      ⟨hm.2, fun ht => Set.disjoint_left.mp (gap_step a).separated hm.1 ht⟩

lemma tests_for_list (d : Key) :
    ∃ (b : Index) (g : SpaceNat),
      ∀ a ≥ b, ∀ x, EventuallyEq x (gapCode a) →
        ∃ N, ∀ n ≥ N, ¬ (∃ i ≤ n, ∀ j ∈ Finset.Icc n (g n), x j = d i j) := by
  classical
  let D (i : ℕ) := {m | d i m = true}
  have hw (i : ℕ) : ∃ a, (gapLeft a \ D i).Infinite ∨ (D i ∩ gapRight a).Infinite := by
    by_contra! h
    exact gap_not_separated (D i) h
  choose a ha using hw
  obtain ⟨b,hb⟩ := index_bound a
  have pick (i n : ℕ) : ∃ m ≥ n,
      (m ∈ gapLeft b ∧ d i m = false) ∨ (m ∈ gapRight b ∧ d i m = true) := by
    rcases ha i with h | h
    · obtain ⟨m,hm,hn⟩ := (h.sdiff (gap_left_le (hb i).le)).exists_gt n
      refine ⟨m,hn.le,Or.inl ⟨?_,?_⟩⟩
      · by_contra hm'
        exact hm.2 ⟨hm.1.1,hm'⟩
      · exact Bool.eq_false_of_not_eq_true hm.1.2
    · obtain ⟨m,hm,hn⟩ := (h.sdiff (gap_right_le (hb i).le)).exists_gt n
      refine ⟨m,hn.le,Or.inr ⟨?_,hm.1.1⟩⟩
      by_contra hm'
      exact hm.2 ⟨hm.1.2,hm'⟩
  choose m hmn hkind using pick
  let g (n : ℕ) := (Finset.range (n+1)).sup (fun i => m i n)
  refine ⟨b,g,fun a hab x h => ?_⟩
  obtain ⟨K,hK⟩ := finite_cut ((gap_left_le hab).union (gap_cross a b))
  obtain ⟨M,hM⟩ := h
  refine ⟨max K M, fun n hn ⟨i,hi,hh⟩ => ?_⟩
  have hmem : m i n ∈ Finset.Icc n (g n) := Finset.mem_Icc.mpr
    ⟨hmn i n, Finset.le_sup (f := fun i => m i n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩
  have hcut : ¬ m i n ∈ (gapLeft b \ gapLeft a) ∪ (gapLeft a ∩ gapRight b) :=
    fun h => (not_lt_of_ge ((le_max_left K M).trans (hn.trans (hmn i n)))) (hK h)
  have he := hh _ hmem
  rw [hM _ ((le_max_right K M).trans (hn.trans (hmn i n)))] at he
  rcases hkind i n with ⟨hl,hd⟩ | ⟨hr,hd⟩
  · have hla : m i n ∈ gapLeft a := by
      by_contra h'
      exact hcut (Or.inl ⟨hl,h'⟩)
    simp [gapCode,hla,hd] at he
  · have hla : m i n ∉ gapLeft a := fun h' => hcut (Or.inr ⟨h',hr⟩)
    simp [gapCode,hla,hd] at he

lemma exists_test_family :
    ∃ (s : Index → Space) (g : Key → SpaceNat) (start : Key → Index),
      ∀ d a, start d ≤ a → ∀ x, EventuallyEq x (s a) →
        ∃ N, ∀ n ≥ N, ¬ Trigger g d x n := by
  classical
  choose b g h using tests_for_list
  exact ⟨gapCode, g, b, h⟩

/- Cylinders and finite constraints. Smaller conditions extend more commitments. -/

def cylinder (k : ℕ) (x : Space) : Set Space := {y | ∀ j < k, y j = x j}

lemma self_mem (k : ℕ) (x : Space) : x ∈ cylinder k x := fun _ _ => rfl

lemma cylinder_narrow {k l : ℕ} {x y : Space} (h : k ≤ l) (hy : y ∈ cylinder k x) :
    cylinder l y ⊆ cylinder k x := fun _ hz j hj =>
  (hz j (hj.trans_le h)).trans (hy j hj)

abbrev Payload := Finset (Key × Value)
abbrev Condition := Set Space × Payloadᵒᵈ

def payload (p : Condition) : Payload := p.2

def restrictKeys (F : Payload) (t : Set Key) : Payload :=
  F.filter fun z => z.1 ∈ t

def values (F : Payload) (d : Key) (n : ℕ) : Finset ℕ :=
  (F.filter fun z => z.1 = d).image fun z => z.2 n

lemma mem_values {F : Payload} {d : Key} {n v : ℕ} :
    v ∈ values F d n ↔ ∃ y : Value, (d, y) ∈ F ∧ y n = v := by
  classical
  constructor
  · intro h
    obtain ⟨⟨e, y⟩, hz, hv⟩ := Finset.mem_image.mp h
    obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
    change e = d at he
    subst e
    exact ⟨y, hz, hv⟩
  · rintro ⟨y, hy, rfl⟩
    exact Finset.mem_image.mpr ⟨(d, y), Finset.mem_filter.mpr ⟨hy, rfl⟩, rfl⟩

lemma values_mono {F G : Payload} (h : F ⊆ G) (d : Key) (n : ℕ) :
    values F d n ⊆ values G d n := by
  intro v hv
  obtain ⟨y, hy, rfl⟩ := mem_values.mp hv
  exact mem_values.mpr ⟨y, h hy, rfl⟩

lemma values_card (F : Payload) (d : Key) (n : ℕ) : (values F d n).card ≤ F.card :=
  Finset.card_image_le.trans (Finset.card_filter_le ..)

def validAt (g : Key → SpaceNat) (x : Space) (F : Payload) : Prop :=
  ∀ d n, Trigger g d x n → (values F d n).card ≤ n + 1

def Stage (g : Key → SpaceNat) (t : Set Key) : Set Condition :=
  {p | (∃ k x, p.1 = cylinder k x) ∧
    (∀ z ∈ payload p, z.1 ∈ t) ∧
    ∀ x ∈ p.1, validAt g x (payload p)}

lemma stage_mono (g : Key → SpaceNat) {t u : Set Key} (h : t ⊆ u) :
    Stage g t ⊆ Stage g u := fun _ hp =>
  ⟨hp.1, fun z hz => h (hp.2.1 z hz), hp.2.2⟩

lemma valid_neighborhood {g : Key → SpaceNat} {x : Space} {F : Payload}
    (h : validAt g x F) :
    ∃ k : ℕ, ∀ y ∈ cylinder k x, validAt g y F := by
  classical
  let M := (F ×ˢ Finset.range F.card).sup fun z => g z.1.1 z.2
  refine ⟨M + 1, fun y hy d n hn => ?_⟩
  by_cases hbig : F.card ≤ n + 1
  · exact (values_card F d n).trans hbig
  by_cases hex : ∃ z ∈ F, z.1 = d
  · obtain ⟨z, hz, rfl⟩ := hex
    have hn' : n ∈ Finset.range F.card := Finset.mem_range.mpr (by omega)
    have hh : (z,n) ∈ F ×ˢ Finset.range F.card := Finset.mem_product.mpr ⟨hz,hn'⟩
    have hb : g z.1 n ≤ M := Finset.le_sup (f := fun z : (Key × Value) × ℕ => g z.1.1 z.2) hh
    have hxy (j : ℕ) (hj : j ≤ g z.1 n) : x j = y j :=
      (hy j (Nat.lt_succ_of_le (hj.trans hb))).symm
    exact h z.1 n ((trigger_congr hxy).mpr hn)
  · have hv : values F d n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨z, hz, _⟩ := mem_values.mp hv
      exact hex ⟨(d, z), hz, rfl⟩
    simp [hv]

lemma stage_project {g : Key → SpaceNat} {u : Set Key}
    (p : Condition) (hp : p ∈ Stage g u) (t : Set Key) :
    ((p.1, restrictKeys (payload p) t) : Condition) ∈ Stage g t := by
  refine ⟨hp.1, ?_, ?_⟩
  · intro z hz
    exact (Finset.mem_filter.mp hz).2
  · intro x hx d n hn
    apply (Finset.card_le_card (values_mono (Finset.filter_subset _ _) d n)).trans
    exact hp.2.2 x hx d n hn

lemma stage_mix {g : Key → SpaceNat} {t u : Set Key} (htu : t ⊆ u)
    {p q : Condition} (hp : p ∈ Stage g u) (hq : q ∈ Stage g t)
    (hle : q ≤ ((p.1, restrictKeys (payload p) t) : Condition)) :
    CoincideBelow (Stage g u) q p := by
  classical
  let r : Condition := (q.1, OrderDual.toDual (payload p ∪ payload q))
  refine ⟨r, ⟨hq.1, ?_, ?_⟩,
    ⟨Subset.rfl, Finset.subset_union_right⟩,
    ⟨hle.1, Finset.subset_union_left⟩⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact hp.2.1 z h
    · exact htu (hq.2.1 z h)
  · intro x hx d n hn
    by_cases hd : d ∈ t
    · have hv : values (payload r) d n ⊆ values (payload q) d n := by
        intro v hv
        obtain ⟨y, hy, rfl⟩ := mem_values.mp hv
        rcases Finset.mem_union.mp hy with hp' | hq'
        · exact mem_values.mpr ⟨y, hle.2 (Finset.mem_filter.mpr ⟨hp', hd⟩), rfl⟩
        · exact mem_values.mpr ⟨y, hq', rfl⟩
      exact (Finset.card_le_card hv).trans (hq.2.2 x hx d n hn)
    · have hv : values (payload r) d n ⊆ values (payload p) d n := by
        intro v hv
        obtain ⟨y, hy, rfl⟩ := mem_values.mp hv
        rcases Finset.mem_union.mp hy with hp' | hq'
        · exact mem_values.mpr ⟨y, hp', rfl⟩
        · exact (hd (hq.2.1 _ hq')).elim
      exact (Finset.card_le_card hv).trans (hp.2.2 x (hle.1 hx) d n hn)

lemma stage_complete {g : Key → SpaceNat} {t u : Set Key} (htu : t ⊆ u) :
    CompleteSubposet (Stage g t) (Stage g u) := by
  refine ⟨stage_mono g htu, ?_, ?_⟩
  · rintro p hp q hq ⟨r, hr, hrp, hrq⟩
    refine ⟨(r.1, restrictKeys (payload r) t), stage_project r hr t, ?_, ?_⟩
    · exact ⟨hrp.1, fun z hz => by
        change z ∈ restrictKeys (payload r) t
        exact Finset.mem_filter.mpr ⟨hrp.2 hz, hp.2.1 z hz⟩⟩
    · exact ⟨hrq.1, fun z hz => by
        change z ∈ restrictKeys (payload r) t
        exact Finset.mem_filter.mpr ⟨hrq.2 hz, hq.2.1 z hz⟩⟩
  · intro A hA _ hmax p hp
    obtain ⟨q, hq, r, hr, hrp, hrq⟩ :=
      hmax (p.1, restrictKeys (payload p) t) (stage_project p hp t)
    obtain ⟨w, hw, hwr, hwp⟩ := stage_mix htu hp hr hrp
    exact ⟨q, hq, w, hw, hwp, hwr.trans hrq⟩

/- Finite tables supply a countable cover for each stage. -/

abbrev Prefix := Σ k : ℕ, Fin k → Bool
abbrev Row := Σ k : ℕ, Fin k → Finset ℕ
abbrev Table := Σ k : ℕ, Finset ((Fin k → Bool) × Row)

def patch (x : Space) (l : Prefix) : Space :=
  fun n => if h : n < l.1 then l.2 ⟨n, h⟩ else x n

lemma patch_eventual (x : Space) (l : Prefix) : EventuallyEq (patch x l) x :=
  ⟨l.1, fun n hn => dif_neg (not_lt_of_ge hn)⟩

def keyPrefix (k : ℕ) (d : Key) : Fin k → Bool :=
  fun i => d (Nat.unpair i).1 (Nat.unpair i).2

lemma keyPrefix_separates (F : Finset Key) :
    ∃ k, Set.InjOn (keyPrefix k) (↑F : Set Key) := by
  classical
  have hw (d e : Key) (h : d ≠ e) : ∃ i j : ℕ, d i j ≠ e i j := by
    by_contra! hh
    exact h (funext fun i => funext fun j => hh i j)
  let bound (z : Key × Key) : ℕ :=
    if h : z.1 ≠ z.2 then Nat.pair (Classical.choose (hw _ _ h))
      (Classical.choose (Classical.choose_spec (hw _ _ h))) else 0
  let k := (F ×ˢ F).sup bound + 1
  refine ⟨k, fun d hd e he hh => ?_⟩
  by_contra hne
  have hb : bound (d, e) < k := Nat.lt_succ_of_le
    (Finset.le_sup (Finset.mem_product.mpr ⟨hd, he⟩))
  have hval := congrFun hh ⟨bound (d, e), hb⟩
  simp only [keyPrefix, bound, dif_pos hne, Nat.unpair_pair] at hval
  exact (Classical.choose_spec (Classical.choose_spec (hw _ _ hne))) hval

def Row.at (r : Row) (n : ℕ) : Finset ℕ :=
  if h : n < r.1 then r.2 ⟨n, h⟩ else ∅

def Table.get (c : Table) (d : Key) : Row :=
  if h : ∃ r, (keyPrefix c.1 d, r) ∈ c.2 then Classical.choose h
  else ⟨0, Fin.elim0⟩

lemma table_approx (F : Finset Key) (f : Key → Row)
    (hf : ∀ d ∈ F, ∀ n, ((f d).at n).card ≤ n + 1) :
    ∃ c : Table, (∀ d ∈ F, c.get d = f d) ∧
      ∀ d n, ((c.get d).at n).card ≤ n + 1 := by
  classical
  obtain ⟨k, hk⟩ := keyPrefix_separates F
  let c : Table := ⟨k, F.image fun d => (keyPrefix k d, f d)⟩
  have hrow (d : Key) (h : ∃ r, (keyPrefix c.1 d, r) ∈ c.2) :
      ∃ e ∈ F, keyPrefix k e = keyPrefix k d ∧ f e = Classical.choose h := by
    obtain ⟨e, he, hh⟩ := Finset.mem_image.mp (Classical.choose_spec h)
    exact ⟨e, he, congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  refine ⟨c, ?_, ?_⟩
  · intro d hd
    have h : ∃ r, (keyPrefix c.1 d, r) ∈ c.2 :=
      ⟨f d, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
    unfold Table.get
    rw [dif_pos h]
    obtain ⟨e, he, hkeys, hroweq⟩ := hrow d h
    rw [hk he hd hkeys] at hroweq
    exact hroweq.symm
  · intro d n
    unfold Table.get
    split
    · rename_i h
      obtain ⟨e, he, _, hroweq⟩ := hrow d h
      rw [← hroweq]
      exact hf e he n
    · simp [Row.at]

def classSet (g : Key → SpaceNat) (t : Set Key) (x : Space) (c : Table) :
    Set Condition :=
  {p | p ∈ Stage g t ∧ x ∈ p.1 ∧
    (∀ d n, ((c.get d).at n).card ≤ n+1) ∧
    ∀ z ∈ payload p, ∀ n, Trigger g z.1 x n → z.2 n ∈ (c.get z.1).at n}

lemma class_centered {g : Key → SpaceNat} {t : Set Key} {x : Space} {c : Table}
    (F : Finset Condition) (hF : (↑F : Set Condition) ⊆ classSet g t x c) :
    ∃ q ∈ Stage g t, ∀ p ∈ F, q ≤ p := by
  classical
  let G : Payload := F.biUnion payload
  have hv : validAt g x G := by
    intro d n hn
    by_cases h : F.Nonempty
    · obtain ⟨p, hp⟩ := h
      apply (Finset.card_le_card ?_).trans ((hF hp).2.2.1 d n)
      intro v hv
      obtain ⟨y, hy, rfl⟩ := mem_values.mp hv
      obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
      exact (hF hq).2.2.2 (d, y) hy n hn
    · have hnil : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      simp [G, hnil, values]
  obtain ⟨k, hk⟩ := valid_neighborhood hv
  have hcones (p : Condition) (hp : p ∈ F) : ∃ j, cylinder j x ⊆ p.1 := by
    obtain ⟨j, y, hy⟩ := (hF hp).1.1
    rw [hy]
    exact ⟨j, cylinder_narrow le_rfl (hy ▸ (hF hp).2.1)⟩
  let j (p : Condition) := if h : p ∈ F then Classical.choose (hcones p h) else 0
  let m := max k (F.sup j)
  let q : Condition := (cylinder m x, G)
  refine ⟨q, ⟨⟨m, x, rfl⟩, ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨p, hp, hz⟩ := Finset.mem_biUnion.mp hz
    exact (hF hp).1.2.1 z hz
  · intro y hy
    exact hk y (cylinder_narrow (le_max_left ..) (self_mem k x) hy)
  · intro p hp
    refine ⟨?_, fun _ hz => Finset.mem_biUnion.mpr ⟨p, hp, hz⟩⟩
    have hj : j p ≤ m := (Finset.le_sup hp).trans (le_max_right ..)
    have hsub : cylinder (j p) x ⊆ p.1 := by
      unfold j
      rw [dif_pos hp]
      exact Classical.choose_spec (hcones p hp)
    exact (cylinder_narrow hj (self_mem (j p) x)).trans hsub

lemma stage_sigma {g : Key → SpaceNat} {t : Set Key} (s : Space)
    (hs : ∀ d ∈ t, ∀ x, EventuallyEq x s → ∃ N, ∀ n ≥ N, ¬ Trigger g d x n) :
    SigmaCentered (Stage g t) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Prefix × Table)
  let C : ℕ → Set Condition := fun n => classSet g t (patch s (e n).1) (e n).2
  refine ⟨C, fun _ _ hp => hp.1, ?_, fun _ F hF => class_centered F hF⟩
  intro p hp
  obtain ⟨k, z, hz⟩ := hp.1
  let l : Prefix := ⟨k, fun i => z i⟩
  let x := patch s l
  have hx : x ∈ p.1 := by
    rw [hz]
    intro j hj
    exact dif_pos hj
  let T := (payload p).image Prod.fst
  have hT : ∀ d ∈ T, ∃ N, ∀ n ≥ N, ¬ Trigger g d x n := by
    intro d hd
    obtain ⟨z, hzp, rfl⟩ := Finset.mem_image.mp hd
    exact hs _ (hp.2.1 z hzp) x (patch_eventual s l)
  let cutoff (d : Key) : ℕ :=
    if h : d ∈ T then Classical.choose (hT d h) else 0
  let row (d : Key) : Row := ⟨cutoff d, fun i => if Trigger g d x i then values (payload p) d i else ∅⟩
  have hrow : ∀ d ∈ T, ∀ n, ((row d).at n).card ≤ n + 1 := by
    intro d hd n
    unfold Row.at
    dsimp only [row]
    split
    · split
      · exact hp.2.2 x hx d n (by assumption)
      · simp
    · simp
  obtain ⟨c, hc, hsize⟩ := table_approx T row hrow
  obtain ⟨n, hn⟩ := he (l, c)
  apply Set.mem_iUnion.mpr
  refine ⟨n, ?_⟩
  change p ∈ classSet g t (patch s (e n).1) (e n).2
  rw [hn]
  refine ⟨hp, hx, hsize, ?_⟩
  intro dz hdz j hj
  have hd : dz.1 ∈ T := Finset.mem_image.mpr ⟨dz, hdz, rfl⟩
  have hcj : j < cutoff dz.1 := by
    by_contra! hh
    have hh' := Classical.choose_spec (hT dz.1 hd)
    exact hh' j (by simpa [cutoff, hd] using hh) hj
  rw [hc _ hd]
  change dz.2 j ∈ (if h : j < cutoff dz.1 then (if Trigger g dz.1 x j then values (payload p) dz.1 j else ∅) else ∅)
  rw [dif_pos hcj, if_pos hj]
  exact mem_values.mpr ⟨dz.2, by simpa using hdz, rfl⟩

/- Compactness assigns a base point to each centered class of the union. -/

lemma isClosed_cylinder (k : ℕ) (y : Space) : IsClosed (cylinder k y) := by
  have he : cylinder k y = ⋂ j : Fin k, {x | x j = y j} := by
    ext x
    simp only [cylinder, Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i,hi⟩⟩
  rw [he]
  exact isClosed_iInter fun j => isClosed_eq (continuous_apply _) continuous_const

lemma isOpen_trigger (g : Key → SpaceNat) (d : Key) (n : ℕ) :
    IsOpen {x | Trigger g d x n} := by
  have he : {x | Trigger g d x n} =
      ⋃ i : Fin (n + 1), ⋂ j : Finset.Icc n (g d n), {x | x j = d i j} := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨i, hi, hh⟩
      exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, fun j => hh j j.property⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, Nat.le_of_lt_succ i.isLt, fun j hj => hi ⟨j, hj⟩⟩
  rw [he]
  exact isOpen_iUnion fun i => isOpen_iInter_of_finite fun j =>
    show IsOpen ((fun x : Space => x j) ⁻¹' {d i j}) from
      (continuous_apply (j : ℕ)).isOpen_preimage _ (isOpen_discrete _)

lemma isClosed_valid (g : Key → SpaceNat) (F : Payload) :
    IsClosed {x | validAt g x F} := by
  let I := {p : Key × ℕ // ¬ (values F p.1 p.2).card ≤ p.2 + 1}
  have he : {x | validAt g x F} =
      ⋂ i : I, {x | Trigger g i.val.1 x i.val.2}ᶜ := by
    ext x
    simp only [mem_setOf_eq, mem_iInter, mem_compl_iff]
    constructor
    · intro h i hi
      exact i.property (h _ _ hi)
    · intro h d n hn
      by_contra hc
      exact h ⟨(d,n), hc⟩ hn
  rw [he]
  exact isClosed_iInter fun i => (isOpen_trigger g i.val.1 i.val.2).isClosed_compl

lemma centered_base_point {g : Key → SpaceNat} {A : Set Condition}
    (hC : ∀ F : Finset Condition, (↑F : Set Condition) ⊆ A →
      ∃ q ∈ Stage g Set.univ, ∀ p ∈ F, q ≤ p) :
    ∃ x : Space, ∀ F : Finset Condition, (↑F : Set Condition) ⊆ A →
      validAt g x (F.biUnion payload) := by
  classical
  let I := {F : Finset Condition // (↑F : Set Condition) ⊆ A}
  let t (i : I) : Set Space := {x | validAt g x (i.val.biUnion payload)}
  letI : Nonempty I := ⟨⟨∅, by simp⟩⟩
  have ht (i : I) : IsClosed (t i) := isClosed_valid g _
  have hdir : Directed (· ⊇ ·) t := by
    intro i j
    let k : I := ⟨i.val ∪ j.val, fun _ hx =>
      (Finset.mem_union.mp hx).elim (@i.property _) (@j.property _)⟩
    have hmono (F : I) (hF : F.val ⊆ k.val) : t k ⊆ t F := by
      intro x hx d n hn
      apply (Finset.card_le_card (values_mono ?_ d n)).trans (hx d n hn)
      intro z hz
      obtain ⟨p, hp, hz⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_biUnion.mpr ⟨p, hF hp, hz⟩
    exact ⟨k, hmono i Finset.subset_union_left, hmono j Finset.subset_union_right⟩
  have hne (i : I) : (t i).Nonempty := by
    obtain ⟨q, hq, hle⟩ := hC i.val i.property
    obtain ⟨k, x, hx⟩ := hq.1
    refine ⟨x, fun d n hn => (Finset.card_le_card (values_mono ?_ d n)).trans
      (hq.2.2 x (hx.symm ▸ self_mem k x) d n hn)⟩
    intro z hz
    obtain ⟨p, hp, hz⟩ := Finset.mem_biUnion.mp hz
    exact (hle p hp).2 hz
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t hdir hne (fun i => (ht i).isCompact) ht
  exact ⟨x, fun F hF => Set.mem_iInter.mp hx ⟨F, hF⟩⟩

lemma stage_univ_not_sigma (g : Key → SpaceNat) : ¬ SigmaCentered (Stage g Set.univ) := by
  classical
  rintro ⟨C, hC, hcover, hcenter⟩
  choose x hx using fun n => centered_base_point (hcenter n)
  let d : Key := x
  have hmiss (n : ℕ) : ∃ v : ℕ, ∀ p ∈ C n, ∀ y : Value,
      (d, y) ∈ payload p → y n ≠ v := by
    by_contra! h
    choose p hp y hy hval using h
    let F := (Finset.range (n + 2)).image p
    have hF : (↑F : Set Condition) ⊆ C n := by
      intro q hq
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
      exact hp v
    have ht : Trigger g d (x n) n := ⟨n, le_rfl, fun _ _ => rfl⟩
    have hsize := hx n F hF d n ht
    have hsub : Finset.range (n + 2) ⊆ values (F.biUnion payload) d n := by
      intro v hv
      exact mem_values.mpr ⟨y v, Finset.mem_biUnion.mpr
        ⟨p v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, hy v⟩, hval v⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega
  choose y hy using hmiss
  let p : Condition := (cylinder 0 (fun _ => false), (({(d, y)} : Payload) : Payloadᵒᵈ))
  have hp : p ∈ Stage g Set.univ := by
    refine ⟨⟨0, _, rfl⟩, fun _ _ => Set.mem_univ _, fun z hz e n hn => ?_⟩
    exact (values_card (payload p) e n).trans (by simp [p, payload])
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcover hp)
  exact hy n p hn y (show (d,y) ∈ ({(d,y)} : Payload) from Finset.mem_singleton_self _) rfl

def active (start : Key → Index) (γ : Set.Iio (ω₁ : Ordinal.{0})) : Set Key :=
  {d | rank (start d) < γ.val}

lemma stages_continuous (g : Key → SpaceNat) (start : Key → Index)
    (γ : Set.Iio (ω₁ : Ordinal.{0})) (hγ : Order.IsSuccLimit γ.val) :
    Stage g (active start γ) =
      ⋃ α : {α : Set.Iio (ω₁ : Ordinal.{0}) // α < γ}, Stage g (active start α.val) := by
  classical
  ext p
  constructor
  · intro hp
    let b := (payload p).sup fun z => rank (start z.1)
    have hb : b < γ.val :=
      (Finset.sup_lt_iff hγ.bot_lt).mpr (fun z hz => hp.2.1 z hz)
    have hbg : Order.succ b < γ.val := hγ.isSuccPrelimit.succ_lt hb
    let α : Set.Iio (ω₁ : Ordinal.{0}) := ⟨Order.succ b, hbg.trans γ.property⟩
    exact Set.mem_iUnion.mpr ⟨⟨α, hbg⟩, hp.1,
      fun z hz => (Finset.le_sup hz).trans_lt (Order.lt_succ b), hp.2.2⟩
  · rintro hp
    obtain ⟨α, hp⟩ := Set.mem_iUnion.mp hp
    apply stage_mono g (t := active start α.val) _ hp
    intro d hd
    exact (show rank (start d) < α.val.val from hd).trans
      (show α.val.val < γ.val from α.property)

lemma stages_union (g : Key → SpaceNat) (start : Key → Index) :
    (⋃ γ : Set.Iio (ω₁ : Ordinal.{0}), Stage g (active start γ)) = Stage g Set.univ := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨γ, hp⟩ := Set.mem_iUnion.mp hp
    exact stage_mono g (Set.subset_univ _) hp
  · intro hp
    let b := (payload p).sup fun z => rank (start z.1)
    have hlim := omega_limit
    have hb : b < (ω₁ : Ordinal.{0}) :=
      (Finset.sup_lt_iff hlim.bot_lt).mpr (fun z _ => rank_lt (start z.1))
    exact Set.mem_iUnion.mpr ⟨⟨Order.succ b, hlim.isSuccPrelimit.succ_lt hb⟩, hp.1,
      fun z hz => (Finset.le_sup hz).trans_lt (Order.lt_succ b), hp.2.2⟩

theorem not_preserved_of_tests (s : Index → Space) (g : Key → SpaceNat) (start : Key → Index)
    (htest : ∀ d a, start d ≤ a → ∀ x, EventuallyEq x (s a) →
        ∃ N, ∀ n ≥ N, ¬ Trigger g d x n) : ¬ PreservedAt ω₁ := by
  intro H
  have hσ := H Condition (fun γ => Stage g (active start γ))
    (fun γ => stage_sigma (s (Ordinal.ToType.mk γ))
      (fun d hd => htest d _ (rank_strict.le_iff_le.mp (by
        rw [rank_mk]
        exact le_of_lt hd))))
    (fun α β h => stage_complete (fun d hd =>
      (show rank (start d) < α.val from hd).trans (show α.val < β.val from h)))
    (stages_continuous g start)
  rw [stages_union] at hσ
  exact stage_univ_not_sigma g hσ

theorem not_preserved_omega_one : ¬ PreservedAt ω₁ := by
  obtain ⟨s, g, start, ht⟩ := exists_test_family
  exact not_preserved_of_tests s g start ht

theorem not_preserved_in_general :
    ¬ (∀ δ : Ordinal.{0}, Order.IsSuccLimit δ → ℵ₀ < δ.cof →
      δ < (Order.succ (Cardinal.continuum : Cardinal.{0})).ord → PreservedAt δ) := by
  intro h
  apply not_preserved_omega_one
  apply h ω₁ omega_limit
  · rw [Cardinal.cof_omega_one]
    exact Cardinal.aleph0_lt_aleph_one
  · rw [← Cardinal.ord_aleph, Cardinal.ord_lt_ord]
    exact Cardinal.aleph_one_le_continuum.trans_lt (Order.lt_succ _)

end

end OMA.P_mo_294676

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294676.main) :=
  fun h => OMA.P_mo_294676.not_preserved_in_general h.1
