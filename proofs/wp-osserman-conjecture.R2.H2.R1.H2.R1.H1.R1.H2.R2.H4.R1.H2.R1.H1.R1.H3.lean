import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open Opposite
open scoped Simplicial BigOperators

noncomputable section

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H1_R1_H3

def removeParity {m : ℕ} (s : Finset (Fin m)) (p : ℕ) : Finset (Fin m) :=
  s.filter fun v => (v.val + (s.sort (· ≤ ·)).idxOf v) % 2 = p

def face {d m : ℕ} (s : Finset (Fin (m + 1))) (h : s.card = d + 1) :
    ⦋d⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom (s.orderEmbOfFin h).toOrderHom

def faceValue {X : SSet.{0}} {d m : ℕ} (c : X _⦋d⦌ → ZMod 2)
    (s : Finset (Fin (m + 1))) (x : X _⦋m⦌) : ZMod 2 :=
  if h : s.card = d + 1 then c (X.map (face s h).op x) else 0

/-- The parity-split face formula for the cup of index r + s - m. -/
def cupValue {X : SSet.{0}} {r s m : ℕ} (a : X _⦋r⦌ → ZMod 2)
    (b : X _⦋s⦌ → ZMod 2) (x : X _⦋m⦌) : ZMod 2 :=
  if m ≤ r + s then
    ∑ u ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard (m + m - (r + s)),
      faceValue a (Finset.univ \ removeParity u 0) x *
        faceValue b (Finset.univ \ removeParity u 1) x
  else 0

/-- The bar simplicial set of the additive group of order two, written as
vertex labels modulo common translation with the first label fixed at zero. -/
def bar : SSet.{0} where
  obj Δ := {v : Fin (Δ.unop.len + 1) → ZMod 2 // v 0 = 0}
  map f := ↾fun v => ⟨fun i =>
    v.val (f.unop.toOrderHom i) - v.val (f.unop.toOrderHom 0), sub_self _⟩
  map_id A := by
    ext v i
    change v.val i - v.val 0 = v.val i
    rw [v.property, sub_zero]
  map_comp f g := by
    ext v i
    dsimp
    abel

def generator (d : ℕ) : bar _⦋d⦌ :=
  ⟨fun j => (j.val : ZMod 2), by simp⟩

lemma generator_succ_ne (d : ℕ) (i : Fin d) :
    (generator d).val i.castSucc ≠ (generator d).val i.succ := by
  change (i.val : ZMod 2) ≠ ((i.val + 1 : ℕ) : ZMod 2)
  simp

lemma eq_generator_of_adjacent (d : ℕ) (v : bar _⦋d⦌)
    (h : ∀ i : Fin d, v.val i.castSucc ≠ v.val i.succ) : v = generator d := by
  apply Subtype.ext
  funext j
  induction j using Fin.induction with
  | zero => exact v.property
  | succ i hi =>
    have hne := h i
    have hg := generator_succ_ne d i
    change v.val i.castSucc = (generator d).val i.castSucc at hi
    rw [hi] at hne
    exact (show ∀ x y z : ZMod 2, x ≠ y → x ≠ z → y = z by decide) _ _ _ hne hg

lemma bar_degenerate_iff_adjacent (d : ℕ) (v : bar _⦋d + 1⦌) :
    v ∈ bar.degenerate (d + 1) ↔ ∃ i : Fin (d + 1), v.val i.castSucc = v.val i.succ := by
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
  constructor
  · rintro ⟨i, u, rfl⟩
    refine ⟨i, ?_⟩
    change u.val (i.predAbove i.castSucc) - _ = u.val (i.predAbove i.succ) - _
    rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
  · rintro ⟨i, hi⟩
    refine ⟨i, bar.δ i.castSucc v, ?_⟩
    apply Subtype.ext
    funext j
    change (v.val (i.castSucc.succAbove (i.predAbove j)) - _) -
      (v.val (i.castSucc.succAbove (i.predAbove 0)) - _) = v.val j
    rw [sub_sub_sub_cancel_right]
    have h0 : v.val (i.castSucc.succAbove (i.predAbove 0)) = 0 := by
      by_cases hz : (0 : Fin (d + 2)) = i.castSucc
      · have hz' := congrArg (fun j => i.castSucc.succAbove (i.predAbove j)) hz
        rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self] at hz'
        rw [hz', ← hi]
        exact (congrArg v.val hz.symm).trans v.property
      · rw [Fin.succAbove_predAbove hz]
        exact v.property
    rw [h0, sub_zero]
    by_cases h₁ : j = i.castSucc
    · subst j
      rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self, hi]
    · rw [Fin.succAbove_predAbove h₁]

lemma generator_nondegenerate (d : ℕ) : generator d ∈ bar.nonDegenerate d := by
  cases d with
  | zero => simp
  | succ d =>
    by_contra h
    obtain ⟨i, hi⟩ := (bar_degenerate_iff_adjacent d _).1
      ((SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).2 h)
    exact generator_succ_ne _ i hi

lemma eq_generator_of_nondegenerate {d : ℕ} {v : bar _⦋d⦌} (h : v ∈ bar.nonDegenerate d) :
    v = generator d := by
  apply eq_generator_of_adjacent
  cases d with
  | zero => intro i; exact Fin.elim0 i
  | succ d =>
    intro i hi
    exact (SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).1
      ((bar_degenerate_iff_adjacent d v).2 ⟨i, hi⟩) h

def barValues (d : ℕ) (x : bar _⦋d⦌) : ZMod 2 := by
  classical
  exact if x = generator d then 1 else 0

lemma add_self_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
  have e : (1 + 1 : ZMod 2) = 0 := by decide
  rw [← one_smul (ZMod 2) x, ← add_smul, e, zero_smul]

def skipTwo {d : ℕ} (a b : Fin (d + 3)) (i : Fin (d + 1)) : Fin (d + 3) :=
  ⟨if i.val < a.val then i.val else if i.val + 1 < b.val then i.val + 1 else i.val + 2,
    by
      split
      all_goals (try split)
      all_goals omega⟩

lemma skipTwo_strictMono {d : ℕ} (a b : Fin (d + 3)) : StrictMono (skipTwo a b) := by
  intro i j hij
  change i.val < j.val at hij
  change (skipTwo a b i).val < (skipTwo a b j).val
  unfold skipTwo
  dsimp only
  split
  all_goals (try split)
  all_goals (try split)
  all_goals (try split)
  all_goals omega

lemma skipTwo_range {d : ℕ} (a b : Fin (d + 3)) (hab : a < b) :
    Set.range (skipTwo a b) = ↑(Finset.univ \ {a, b} : Finset (Fin (d + 3))) := by
  ext j
  change a.val < b.val at hab
  simp only [Set.mem_range, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨i, rfl⟩
    simp only [Fin.ext_iff, skipTwo]
    split
    all_goals (try split)
    all_goals omega
  · rintro ⟨ha, hb⟩
    have ha' : j.val ≠ a.val := fun h => ha (Fin.ext h)
    have hb' : j.val ≠ b.val := fun h => hb (Fin.ext h)
    let i : Fin (d + 1) := ⟨if j.val < a.val then j.val else if j.val < b.val then
        j.val - 1 else j.val - 2, by
      split
      all_goals (try split)
      all_goals omega⟩
    refine ⟨i, Fin.ext ?_⟩
    dsimp [i, skipTwo]
    split
    all_goals (try split)
    all_goals (try split)
    all_goals (try split)
    all_goals omega

lemma face_pair_order {d : ℕ} {a b : Fin (d + 3)} (hab : a < b)
    (h : (Finset.univ \ {a, b} : Finset (Fin (d + 3))).card = d + 1) :
    (Finset.univ \ {a, b} : Finset (Fin (d + 3))).orderEmbOfFin h =
      OrderEmbedding.ofStrictMono (skipTwo a b) (skipTwo_strictMono a b) := by
  apply DFunLike.ext
  intro i
  symm
  exact congrFun (Finset.orderEmbOfFin_unique h
    (fun j => by
      have he : skipTwo a b j ∈ Set.range (skipTwo a b) := ⟨j, rfl⟩
      rwa [skipTwo_range a b hab] at he) (skipTwo_strictMono a b)) i

lemma generator_face_pair_iff {d : ℕ} {a b : Fin (d + 3)} (hab : a < b)
    (h : (Finset.univ \ {a, b} : Finset (Fin (d + 3))).card = d + 1) :
    bar.map (face (Finset.univ \ {a, b}) h).op (generator (d + 2)) = generator d ↔
      a.val + 1 = b.val ∨ a = 0 ∧ b = Fin.last (d + 2) := by
  have hmap (i : Fin (d + 1)) :
      (bar.map (face (Finset.univ \ {a, b}) h).op (generator (d + 2))).val i =
        ((skipTwo a b i).val : ZMod 2) - ((skipTwo a b 0).val : ZMod 2) := by
    let e := (Finset.univ \ {a, b} : Finset (Fin (d + 3))).orderEmbOfFin h
    change ((e i).val : ZMod 2) - ((e 0).val : ZMod 2) = _
    dsimp only [e]
    rw [face_pair_order hab h]
    rfl
  have comp (i j : Fin (d + 1)) (he :
      bar.map (face (Finset.univ \ {a, b}) h).op (generator (d + 2)) = generator d) :
      ((skipTwo a b i).val : ZMod 2) - (i.val : ZMod 2) =
        ((skipTwo a b j).val : ZMod 2) - (j.val : ZMod 2) := by
    have hi := hmap i
    have hj := hmap j
    rw [he] at hi hj
    change (i.val : ZMod 2) = _ at hi
    change (j.val : ZMod 2) = _ at hj
    rw [hi, hj]
    abel
  change a.val < b.val at hab
  constructor
  · intro he
    by_cases hn : a.val + 1 = b.val
    · exact Or.inl hn
    · have hh : a.val + 1 < b.val := by omega
      right
      let i : Fin (d + 1) := ⟨a.val, by have := b.isLt; omega⟩
      have hi : (skipTwo a b i).val = i.val + 1 := by simp [skipTwo, i, hh]
      have az : a.val = 0 := by
        by_contra ha
        have h0 : (skipTwo a b 0).val = 0 := by
          have : 0 < a.val := by omega
          simp [skipTwo, this]
        have eq := comp i 0 he
        rw [hi, h0, Nat.cast_add, Nat.cast_one] at eq
        change (_ + 1 : ZMod 2) - _ = 0 - 0 at eq
        simp at eq
      refine ⟨Fin.ext az, ?_⟩
      by_contra hb
      have hb' : b.val ≠ d + 2 := fun h => hb (Fin.ext h)
      let j : Fin (d + 1) := ⟨b.val - 1, by have := b.isLt; omega⟩
      have hj : (skipTwo a b j).val = j.val + 2 := by
        have hlow : ¬ j.val < a.val := by dsimp [j]; omega
        have hhigh : ¬ j.val + 1 < b.val := by dsimp [j]; omega
        simp [skipTwo, hlow, hhigh]
      have eq := comp i j he
      rw [hi, hj, Nat.cast_add, Nat.cast_add, Nat.cast_one] at eq
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2] at eq
  · rintro (hgap | ⟨ha, hb⟩)
    · apply Subtype.ext
      funext i
      rw [hmap]
      have hcast (j : Fin (d + 1)) : ((skipTwo a b j).val : ZMod 2) = (j.val : ZMod 2) := by
        change ((if j.val < a.val then j.val else
          if j.val + 1 < b.val then j.val + 1 else j.val + 2 : ℕ) : ZMod 2) = _
        split
        · rfl
        · rw [if_neg (by omega), Nat.cast_add]
          have h2 : (2 : ZMod 2) = 0 := by decide
          rw [Nat.cast_ofNat, h2, add_zero]
      rw [hcast, hcast]
      change (i.val : ZMod 2) - 0 = (i.val : ZMod 2)
      rw [sub_zero]
    · subst a
      subst b
      apply Subtype.ext
      funext i
      rw [hmap]
      have hskip (j : Fin (d + 1)) : (skipTwo 0 (Fin.last (d + 2)) j).val = j.val + 1 := by
        have : j.val + 1 < d + 2 := by omega
        simp [skipTwo, this]
      simp only [hskip, Nat.cast_add, Nat.cast_one]
      change (i.val : ZMod 2) + 1 - (0 + 1) = (i.val : ZMod 2)
      simp

def GoodPair {m : ℕ} (u : Finset (Fin (m + 1))) : Prop :=
  ∃ a b : Fin (m + 1), a < b ∧ u = {a, b} ∧
    (a.val + 1 = b.val ∨ a = 0 ∧ b = Fin.last m)

open scoped Classical in
lemma faceValue_generator {d : ℕ} (u : Finset (Fin (d + 3))) :
    faceValue (barValues d) (Finset.univ \ u) (generator (d + 2)) =
      if GoodPair (m := d + 2) u then 1 else 0 := by
  classical
  have hcard : (Finset.univ \ u).card = d + 1 ↔ u.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hu := Finset.card_le_univ u
    rw [Fintype.card_fin] at hu
    omega
  unfold faceValue
  split
  next h =>
    obtain ⟨a, b, hab, hu⟩ := Finset.card_eq_two.1 (hcard.1 h)
    wlog hlt : a < b generalizing a b
    · have hlt' := lt_of_le_of_ne (le_of_not_gt hlt) hab.symm
      exact this b a hab.symm (by simpa [Finset.pair_comm] using hu) hlt'
    subst u
    have hgood : GoodPair (m := d + 2) {a, b} ↔
        a.val + 1 = b.val ∨ a = 0 ∧ b = Fin.last (d + 2) := by
      constructor
      · rintro ⟨c, e, hce, hpair, hgood⟩
        have hc : c = a ∨ c = b := by
          have : c ∈ ({a, b} : Finset (Fin (d + 3))) := by rw [hpair]; simp
          simpa using this
        have he : e = a ∨ e = b := by
          have : e ∈ ({a, b} : Finset (Fin (d + 3))) := by rw [hpair]; simp
          simpa using this
        rcases hc with rfl | rfl <;> rcases he with rfl | rfl
        · exact (lt_irrefl _ hce).elim
        · exact hgood
        · exact (lt_asymm hlt hce).elim
        · exact (lt_irrefl _ hce).elim
      · exact fun h => ⟨a, b, hlt, rfl, h⟩
    unfold barValues
    rw [generator_face_pair_iff hlt, hgood]
  next h =>
    apply (if_neg _).symm
    rintro ⟨a, b, hab, rfl, _⟩
    exact h (hcard.2 (Finset.card_eq_two.2 ⟨a, b, hab.ne, rfl⟩))

def reflect {m : ℕ} (u : Finset (Fin m)) : Finset (Fin m) :=
  u.image Fin.rev

lemma reflect_card {m : ℕ} (u : Finset (Fin m)) : (reflect u).card = u.card :=
  Finset.card_image_of_injective _ Fin.rev_involutive.injective

lemma reflect_reflect {m : ℕ} (u : Finset (Fin m)) : reflect (reflect u) = u := by
  simp [reflect, Finset.image_image, Function.comp_def]

lemma mem_reflect {m : ℕ} (u : Finset (Fin m)) (i : Fin m) :
    i ∈ reflect u ↔ i.rev ∈ u := by
  simp only [reflect, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using hj
  · intro h
    exact ⟨i.rev, h, Fin.rev_rev _⟩

lemma reflect_goodPair {m : ℕ} (u : Finset (Fin (m + 1))) :
    GoodPair (reflect u) ↔ GoodPair u := by
  have h (u : Finset (Fin (m + 1))) : GoodPair u → GoodPair (reflect u) := by
    rintro ⟨a, b, hab, rfl, hpair⟩
    refine ⟨b.rev, a.rev, Fin.rev_lt_rev.2 hab, by simp [reflect, Finset.pair_comm], ?_⟩
    rcases hpair with h | ⟨rfl, rfl⟩
    · left
      simp only [Fin.val_rev]
      omega
    · right
      simp
  exact ⟨fun hu => reflect_reflect u ▸ h _ hu, h u⟩

lemma reflect_embed {m k : ℕ} (u : Finset (Fin m)) (h : u.card = k) :
    (reflect u).orderEmbOfFin ((reflect_card u).trans h) =
      OrderEmbedding.ofStrictMono (fun i => (u.orderEmbOfFin h i.rev).rev) (by
        intro i j hij
        exact Fin.rev_lt_rev.2 ((u.orderEmbOfFin h).strictMono (Fin.rev_lt_rev.2 hij))) := by
  apply DFunLike.ext
  intro i
  symm
  exact congrFun (Finset.orderEmbOfFin_unique ((reflect_card u).trans h)
    (f := fun j => (u.orderEmbOfFin h j.rev).rev)
    (fun j => (mem_reflect _ _).2 (by simp [u.orderEmbOfFin_mem h j.rev]))
    (fun _ _ hj => Fin.rev_lt_rev.2 ((u.orderEmbOfFin h).strictMono (Fin.rev_lt_rev.2 hj)))) i

lemma reflect_rank {m k : ℕ} (u : Finset (Fin m)) (h : u.card = k)
    (i : Fin m) (hi : i ∈ u) :
    ((reflect u).sort (· ≤ ·)).idxOf i.rev + (u.sort (· ≤ ·)).idxOf i + 1 = k := by
  let j := (u.orderIsoOfFin h).symm ⟨i, hi⟩
  have hj : u.orderEmbOfFin h j = i :=
    congrArg Subtype.val ((u.orderIsoOfFin h).apply_symm_apply _)
  have hr : i.rev ∈ reflect u := (mem_reflect _ _).2 (by simpa using hi)
  have hj' : (reflect u).orderEmbOfFin ((reflect_card u).trans h) j.rev = i.rev := by
    rw [reflect_embed]
    change (u.orderEmbOfFin h j.rev.rev).rev = i.rev
    rw [Fin.rev_rev, hj]
  have e : ((reflect u).orderIsoOfFin ((reflect_card u).trans h)).symm ⟨i.rev, hr⟩ =
      j.rev := by
    apply ((reflect u).orderIsoOfFin ((reflect_card u).trans h)).injective
    simpa only [OrderIso.apply_symm_apply] using (Subtype.ext hj').symm
  have e₀ : j.val = (u.sort (· ≤ ·)).idxOf i := Finset.orderIsoOfFin_symm_apply _ _ _
  have e₁ := congrArg Fin.val e
  rw [Finset.orderIsoOfFin_symm_apply, Fin.val_rev, e₀] at e₁
  have jlt := j.isLt
  change j.val < k at jlt
  rw [e₀] at jlt
  change ((reflect u).sort (· ≤ ·)).idxOf i.rev =
    k - ((u.sort (· ≤ ·)).idxOf i + 1) at e₁
  omega

lemma reflect_removeParity {m : ℕ} (u : Finset (Fin (m + 1))) (h : u.card = 4)
    (p : ℕ) (hp : p < 2) :
    removeParity (reflect u) p = reflect (removeParity u ((p + m + 3) % 2)) := by
  ext i
  rw [mem_reflect]
  unfold removeParity
  simp only [Finset.mem_filter, mem_reflect]
  constructor <;> rintro ⟨hi, he⟩ <;> refine ⟨hi, ?_⟩
  all_goals
    have hk := reflect_rank u h i.rev hi
    rw [Fin.rev_rev] at hk
    have hv : i.rev.val + i.val = m := by simp [Fin.val_rev]; omega
    omega

def GoodFour {m : ℕ} (u : Finset (Fin (m + 1))) : Prop :=
  GoodPair (removeParity u 0) ∧ GoodPair (removeParity u 1)

def fixedGood {m : ℕ} : Finset (Finset (Fin (m + 1))) := by
  classical
  exact ((Finset.univ : Finset (Fin (m + 1))).powersetCard 4).filter
    fun u => GoodFour u ∧ reflect u = u

lemma goodFour_reflect {m : ℕ} (u : Finset (Fin (m + 1))) (h : u.card = 4) :
    GoodFour (reflect u) ↔ GoodFour u := by
  unfold GoodFour
  rw [reflect_removeParity u h 0 (by decide), reflect_removeParity u h 1 (by decide),
    reflect_goodPair, reflect_goodPair]
  by_cases hm : m % 2 = 0
  · have h0 : (0 + m + 3) % 2 = 1 := by omega
    have h1 : (1 + m + 3) % 2 = 0 := by omega
    simp only [h0, h1, and_comm]
  · have h0 : (0 + m + 3) % 2 = 0 := by omega
    have h1 : (1 + m + 3) % 2 = 1 := by omega
    simp only [h0, h1]

lemma cup_bar_eq_fixed_card (d : ℕ) (hd : 2 ≤ d) :
    cupValue (barValues d) (barValues d) (generator (d + 2)) =
      ((fixedGood (m := d + 2)).card : ZMod 2) := by
  classical
  let S := (Finset.univ : Finset (Fin (d + 3))).powersetCard 4
  let T := S.filter (fun u => GoodFour u)
  let U := T.filter (fun u => reflect u = u)
  let V := T.filter (fun u => reflect u ≠ u)
  have h_T : ∑ u ∈ S, (if GoodFour u then (1 : ZMod 2) else 0) =
      ∑ _ ∈ T, (1 : ZMod 2) := by
    symm
    exact Finset.sum_filter (s := S) GoodFour (fun _ => (1 : ZMod 2))
  have h_V : ∑ _ ∈ V, (1 : ZMod 2) = 0 := by
    apply Finset.sum_involution (fun u _ => reflect u)
    · intro u _
      exact add_self_zero (1 : ZMod 2)
    · intro u hu _
      exact (Finset.mem_filter.1 hu).2
    · intro u hu
      have ht := (Finset.mem_filter.1 hu).1
      have hgood := (Finset.mem_filter.1 ht).2
      have hcard := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 ht).1).2
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, (goodFour_reflect u hcard).2 hgood⟩, ?_⟩
      · exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (reflect_card u).trans hcard⟩
      · simpa only [reflect_reflect] using Ne.symm (Finset.mem_filter.1 hu).2
    · intro u _
      exact reflect_reflect u
  have h_sum : ∑ _ ∈ T, (1 : ZMod 2) = ∑ _ ∈ U, (1 : ZMod 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := T) (p := fun u => reflect u = u)]
    change _ + ∑ _ ∈ V, (1 : ZMod 2) = _
    rw [h_V, add_zero]
  have h_U : U = fixedGood (m := d + 2) := by
    ext u
    simp [S, U, T, fixedGood, and_assoc]
  unfold cupValue
  rw [if_pos (show d + 2 ≤ d + d by omega),
    show d + 2 + (d + 2) - (d + d) = 4 by omega]
  simp_rw [faceValue_generator]
  change ∑ u ∈ S, _ = _
  have hcard : ∑ _ ∈ U, (1 : ZMod 2) = (U.card : ZMod 2) := by
    simp [Finset.sum_const]
  rw [← h_U, ← hcard, ← h_sum, ← h_T]
  apply Finset.sum_congr rfl
  intro u _
  by_cases ha : GoodPair (removeParity u 0) <;> by_cases hb : GoodPair (removeParity u 1) <;>
    simp [GoodFour, ha, hb]

abbrev index4 {m : ℕ} (u : Finset (Fin (m + 1))) (h : u.card = 4) :=
  u.orderEmbOfFin h

def color4 {m : ℕ} (u : Finset (Fin (m + 1))) (h : u.card = 4) (i : Fin 4) : ℕ :=
  ((index4 u h i).val + i.val) % 2

lemma index4_filter {m : ℕ} (u : Finset (Fin (m + 1))) (h : u.card = 4)
    (i : Fin 4) (p : ℕ) :
    index4 u h i ∈ removeParity u p ↔ color4 u h i = p := by
  have e := Finset.orderIsoOfFin_symm_apply u h ⟨index4 u h i, u.orderEmbOfFin_mem h i⟩
  change ((u.orderIsoOfFin h).symm ((u.orderIsoOfFin h) i)).val =
    (u.sort (· ≤ ·)).idxOf (index4 u h i) at e
  rw [OrderIso.symm_apply_apply] at e
  rw [removeParity, Finset.mem_filter, ← e, and_iff_right (u.orderEmbOfFin_mem h i)]
  rfl

lemma index4_mirror {m : ℕ} (u : Finset (Fin (m + 1))) (h : u.card = 4)
    (hf : reflect u = u) (i : Fin 4) :
    index4 u h i.rev = (index4 u h i).rev := by
  have er := congrArg (fun e : Fin 4 ↪o Fin (m + 1) => e i.rev) (reflect_embed u h)
  change index4 (reflect u) ((reflect_card u).trans h) i.rev =
    (index4 u h i.rev.rev).rev at er
  rw [Fin.rev_rev] at er
  have eq (v : Finset (Fin (m + 1))) (hv : v.card = 4) (ev : v = u) :
      index4 v hv i.rev = index4 u h i.rev := by subst v; rfl
  exact (eq (reflect u) _ hf).symm.trans er

lemma color4_mirror {m : ℕ} (u : Finset (Fin (m + 1))) (h : u.card = 4)
    (hf : reflect u = u) (i : Fin 4) :
    color4 u h i.rev = (m + 3 - ((index4 u h i).val + i.val)) % 2 := by
  unfold color4
  rw [index4_mirror u h hf]
  simp only [Fin.val_rev]
  congr 1
  have hi := i.isLt
  have hv := (index4 u h i).isLt
  omega

lemma goodPair_pair {m : ℕ} {a b : Fin (m + 1)} (hab : a < b) :
    GoodPair {a,b} ↔ a.val + 1 = b.val ∨ a = 0 ∧ b = Fin.last m := by
  constructor
  · rintro ⟨c, e, hce, hpair, hgood⟩
    have hc : c = a ∨ c = b := by
      have : c ∈ ({a, b} : Finset (Fin (m + 1))) := by rw [hpair]; simp
      simpa using this
    have he : e = a ∨ e = b := by
      have : e ∈ ({a, b} : Finset (Fin (m + 1))) := by rw [hpair]; simp
      simpa using this
    rcases hc with rfl | rfl <;> rcases he with rfl | rfl
    · exact (lt_irrefl _ hce).elim
    · exact hgood
    · exact (lt_asymm hab hce).elim
    · exact (lt_irrefl _ hce).elim
  · exact fun h => ⟨a, b, hab, rfl, h⟩

lemma parity_of_colors {m : ℕ} (u : Finset (Fin (m + 1))) (h : u.card = 4)
    (hf : reflect u = u) (i : Fin 4) :
    color4 u h i.rev = (color4 u h i + m + 3) % 2 := by
  have hh := color4_mirror u h hf i
  unfold color4 at hh ⊢
  rw [hh]
  have hi := i.isLt
  have hv := (index4 u h i).isLt
  omega

lemma parity_pair_sets {m : ℕ} (u : Finset (Fin (m + 1))) (h : u.card = 4) (p : ℕ)
    (i j : Fin 4) (hp : ∀ k : Fin 4, color4 u h k = p ↔ k = i ∨ k = j) :
    removeParity u p = {index4 u h i, index4 u h j} := by
  ext x
  by_cases hx : x ∈ u
  · have hr : x ∈ Set.range (index4 u h) := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨k, rfl⟩ := hr
    simp only [index4_filter, hp, Finset.mem_insert, Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq]
  · have hni : x ≠ index4 u h i := fun e => hx (e.symm ▸ u.orderEmbOfFin_mem h i)
    have hnj : x ≠ index4 u h j := fun e => hx (e.symm ▸ u.orderEmbOfFin_mem h j)
    simp [removeParity, hx, hni, hnj]

lemma reverse_color_even {m : ℕ} (u : Finset (Fin (m + 1))) (h : u.card = 4)
    (hf : reflect u = u) (hm : m % 2 = 0) (i : Fin 4) :
    color4 u h i.rev + color4 u h i = 1 := by
  rw [parity_of_colors u h hf]
  have hi : color4 u h i < 2 := Nat.mod_lt _ (by decide)
  omega

lemma reverse_color_odd {m : ℕ} (u : Finset (Fin (m + 1))) (h : u.card = 4)
    (hf : reflect u = u) (hm : m % 2 = 1) (i : Fin 4) :
    color4 u h i.rev = color4 u h i := by
  rw [parity_of_colors u h hf]
  have hi : color4 u h i < 2 := Nat.mod_lt _ (by decide)
  omega

lemma goodFour_flip_labels {m : ℕ} (u : Finset (Fin (m + 1))) (p q : ℕ)
    (hp : p < 2) (hq : q < 2) (hne : p ≠ q) :
    GoodFour u ↔ GoodPair (removeParity u p) ∧ GoodPair (removeParity u q) := by
  have hpq : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by omega
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact and_comm

lemma goodFour_even {m : ℕ} (u : Finset (Fin (m + 1))) (h : u.card = 4)
    (hf : reflect u = u) (hm : m % 2 = 0) :
    GoodFour u ↔ (index4 u h 0).val + 1 = (index4 u h 1).val := by
  let a := index4 u h 0
  let b := index4 u h 1
  let c := index4 u h 2
  let e := index4 u h 3
  have hab : a < b := (index4 u h).strictMono (by decide)
  have hbc : b < c := (index4 u h).strictMono (by decide)
  have hce : c < e := (index4 u h).strictMono (by decide)
  have hac : a < c := hab.trans hbc
  have hbe : b < e := hbc.trans hce
  have h₀ := reverse_color_even u h hf hm 0
  have h₁ := reverse_color_even u h hf hm 1
  change color4 u h 3 + color4 u h 0 = 1 at h₀
  change color4 u h 2 + color4 u h 1 = 1 at h₁
  have hrev₀ : e = a.rev := index4_mirror u h hf 0
  have hrev₁ : c = b.rev := index4_mirror u h hf 1
  have bne : b ≠ 0 := Fin.ne_zero_of_lt hab
  have cne : c ≠ Fin.last m := Fin.ne_last_of_lt hce
  change GoodFour u ↔ a.val + 1 = b.val
  by_cases hs : color4 u h 0 = color4 u h 1
  · have e₀ : removeParity u (color4 u h 0) = {a,b} := by
      apply parity_pair_sets
      intro k
      fin_cases k <;> simp <;> omega
    have e₁ : removeParity u (color4 u h 3) = {c,e} := by
      apply parity_pair_sets
      intro k
      fin_cases k <;> simp <;> omega
    have hp : color4 u h 0 < 2 := Nat.mod_lt _ (by decide)
    have hq : color4 u h 3 < 2 := Nat.mod_lt _ (by decide)
    rw [goodFour_flip_labels u (color4 u h 0) (color4 u h 3) hp hq (by omega), e₀, e₁,
      goodPair_pair hab, goodPair_pair hce]
    have hleft : b ≠ Fin.last m := Fin.ne_last_of_lt hbc
    have hright : c ≠ 0 := Fin.ne_zero_of_lt hbc
    simp only [hleft, hright, and_false, false_and, or_false]
    rw [hrev₀, hrev₁]
    have ha := a.isLt
    have hb := b.isLt
    simp only [Fin.val_rev]
    omega
  · have e₀ : removeParity u (color4 u h 0) = {a,c} := by
      apply parity_pair_sets
      intro k
      fin_cases k <;> simp <;> omega
    have e₁ : removeParity u (color4 u h 3) = {b,e} := by
      apply parity_pair_sets
      intro k
      fin_cases k <;> simp <;> omega
    have hp : color4 u h 0 < 2 := Nat.mod_lt _ (by decide)
    have hq : color4 u h 3 < 2 := Nat.mod_lt _ (by decide)
    rw [goodFour_flip_labels u (color4 u h 0) (color4 u h 3) hp hq (by omega), e₀, e₁,
      goodPair_pair hac, goodPair_pair hbe]
    change a.val < b.val at hab
    change b.val < c.val at hbc
    have hn : a.val + 1 ≠ b.val := by
      unfold color4 at hs
      change (a.val + 0) % 2 ≠ (b.val + 1) % 2 at hs
      omega
    simp only [cne, and_false, or_false, hn, iff_false]
    exact fun h => (show a.val + 1 ≠ c.val by omega) h.1

lemma goodFour_odd {m : ℕ} (u : Finset (Fin (m + 1))) (h : u.card = 4)
    (hf : reflect u = u) (hm : m % 2 = 1) :
    GoodFour u ↔ index4 u h 0 = 0 ∧ (index4 u h 1).val = m / 2 ∧ m / 2 % 2 = 0 := by
  let a := index4 u h 0
  let b := index4 u h 1
  let c := index4 u h 2
  let e := index4 u h 3
  have hab : a < b := (index4 u h).strictMono (by decide)
  have hbc : b < c := (index4 u h).strictMono (by decide)
  have hce : c < e := (index4 u h).strictMono (by decide)
  have hae : a < e := hab.trans (hbc.trans hce)
  have h₀ := reverse_color_odd u h hf hm 0
  have h₁ := reverse_color_odd u h hf hm 1
  change color4 u h 3 = color4 u h 0 at h₀
  change color4 u h 2 = color4 u h 1 at h₁
  have hrev₀ : e = a.rev := index4_mirror u h hf 0
  have hrev₁ : c = b.rev := index4_mirror u h hf 1
  have hc : c.val = m - b.val := by rw [hrev₁]; simp [Fin.val_rev]
  have bne : b ≠ 0 := Fin.ne_zero_of_lt hab
  have cne : c ≠ Fin.last m := Fin.ne_last_of_lt hce
  change GoodFour u ↔ a = 0 ∧ b.val = m / 2 ∧ m / 2 % 2 = 0
  by_cases hs : color4 u h 0 = color4 u h 1
  · have hbad : ∀ i : Fin 4, color4 u h i = color4 u h 0 := by
      intro i
      fin_cases i <;> simp_all
    have hm₀ : color4 u h 0 < 2 := Nat.mod_lt _ (by decide)
    let q := 1 - color4 u h 0
    have hq : q < 2 := by dsimp [q]; omega
    have hne : color4 u h 0 ≠ q := by dsimp [q]; omega
    have e₀ : removeParity u q = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro x hx
      have hu : x ∈ u := (Finset.mem_filter.1 hx).1
      have hr : x ∈ Set.range (index4 u h) := by rwa [Finset.range_orderEmbOfFin]
      obtain ⟨i, rfl⟩ := hr
      exact hne ((hbad i).symm.trans ((index4_filter _ _ _ _).1 hx))
    rw [goodFour_flip_labels u _ _ hm₀ hq hne, e₀]
    constructor
    · rintro ⟨_, x, y, _, hxy, _⟩
      have hmem : x ∈ ({x,y} : Finset (Fin (m + 1))) := by simp
      rw [← hxy] at hmem
      exact (Finset.notMem_empty _ hmem).elim
    · rintro ⟨ha, hb, hp⟩
      exfalso
      unfold color4 at hs
      change (a.val + 0) % 2 = (b.val + 1) % 2 at hs
      rw [ha, hb] at hs
      simp at hs
      omega
  · have e₀ : removeParity u (color4 u h 0) = {a,e} := by
      apply parity_pair_sets
      intro k
      fin_cases k <;> simp_all [Ne.symm hs]
    have e₁ : removeParity u (color4 u h 1) = {b,c} := by
      apply parity_pair_sets
      intro k
      fin_cases k <;> simp_all
    rw [goodFour_flip_labels u (color4 u h 0) (color4 u h 1)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hs]
    change GoodPair (removeParity u (color4 u h 0)) ∧
      GoodPair (removeParity u (color4 u h 1)) ↔ _
    rw [e₀, e₁, goodPair_pair hae, goodPair_pair hbc]
    change a.val < b.val at hab
    change b.val < c.val at hbc
    change c.val < e.val at hce
    have e_ne : a.val + 1 ≠ e.val := by omega
    have e_ne' : a.val + 1 ≠ a.rev.val := by rwa [← hrev₀]
    rw [hrev₀]
    unfold color4 at hs
    change (a.val + 0) % 2 ≠ (b.val + 1) % 2 at hs
    simp only [e_ne', false_or, bne, false_and, or_false]
    constructor
    · rintro ⟨⟨ha, _⟩, hbc'⟩
      have hb : b.val = m / 2 := by omega
      refine ⟨ha, hb, ?_⟩
      rw [ha, hb] at hs
      simp at hs
      omega
    · rintro ⟨ha, hb, _⟩
      exact ⟨⟨ha, by rw [ha, Fin.rev_zero]⟩, by omega⟩

lemma mem_fixedGood {m : ℕ} (u : Finset (Fin (m + 1))) :
    u ∈ fixedGood ↔ u.card = 4 ∧ GoodFour u ∧ reflect u = u := by
  classical
  simp only [fixedGood, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]

def symmetricFour {m : ℕ} (a b : Fin (m + 1)) : Finset (Fin (m + 1)) :=
  {a,b,b.rev,a.rev}

lemma reflect_symmetricFour {m : ℕ} (a b : Fin (m + 1)) :
    reflect (symmetricFour a b) = symmetricFour a b := by
  ext x
  simp only [mem_reflect, symmetricFour, Finset.mem_insert, Finset.mem_singleton, Fin.rev_eq_iff, Fin.rev_rev]
  tauto

lemma fixed_eq_symmetricFour {m : ℕ} (u : Finset (Fin (m + 1))) (h : u.card = 4)
    (hfix : reflect u = u) : u = symmetricFour (index4 u h 0) (index4 u h 1) := by
  have hc := index4_mirror u h hfix 1
  have he := index4_mirror u h hfix 0
  change index4 u h 2 = _ at hc
  change index4 u h 3 = _ at he
  ext x
  have er := Finset.range_orderEmbOfFin u h
  change x ∈ u ↔ _
  rw [← Finset.mem_coe, ← er, Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [symmetricFour, hc, he]
  · simp only [symmetricFour, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, hc⟩
    · exact ⟨3, he⟩

def fourVector {m : ℕ} (a b : Fin (m + 1)) : Fin 4 → Fin (m + 1) :=
  ![a,b,b.rev,a.rev]

lemma fourVector_strictMono {m : ℕ} {a b : Fin (m + 1)} (hab : a < b) (hb : b < b.rev) :
    StrictMono (fourVector a b) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have he := Fin.rev_lt_rev.2 hab
  fin_cases i
  · exact hab
  · exact hb
  · exact he

lemma symmetricFour_is_image {m : ℕ} (a b : Fin (m + 1)) :
    symmetricFour a b = Finset.univ.image (fourVector a b) := by
  ext x
  simp only [symmetricFour, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [fourVector]

lemma symmetricFour_card {m : ℕ} {a b : Fin (m + 1)} (hab : a < b) (hb : b < b.rev) :
    (symmetricFour a b).card = 4 := by
  rw [symmetricFour_is_image, Finset.card_image_of_injective _ (fourVector_strictMono hab hb).injective,
    Finset.card_univ, Fintype.card_fin]

lemma index4_symmetricFour {m : ℕ} {a b : Fin (m + 1)} (hab : a < b) (hb : b < b.rev)
    (i : Fin 4) :
    index4 (symmetricFour a b) (symmetricFour_card hab hb) i = fourVector a b i := by
  symm
  exact congrFun (Finset.orderEmbOfFin_unique (symmetricFour_card hab hb)
    (fun j => by rw [symmetricFour_is_image]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
    (fourVector_strictMono hab hb)) i

def evenFixed {m : ℕ} (i : Fin (m / 2 - 1)) : Finset (Fin (m + 1)) :=
  symmetricFour ⟨i.val, by have := i.isLt; omega⟩ ⟨i.val + 1, by have := i.isLt; omega⟩

lemma evenFixed_mem {m : ℕ} (hm : m % 2 = 0) (i : Fin (m / 2 - 1)) :
    evenFixed i ∈ fixedGood := by
  let a : Fin (m + 1) := ⟨i.val, by have := i.isLt; omega⟩
  let b : Fin (m + 1) := ⟨i.val + 1, by have := i.isLt; omega⟩
  have hab : a < b := by change i.val < i.val + 1; omega
  have hb : b < b.rev := by
    change i.val + 1 < b.rev.val
    rw [Fin.val_rev]
    change _ < m + 1 - (i.val + 1 + 1)
    have := i.isLt
    omega
  have hf := reflect_symmetricFour a b
  refine (mem_fixedGood _).2 ⟨symmetricFour_card hab hb, ?_, hf⟩
  apply (goodFour_even _ (symmetricFour_card hab hb) hf hm).2
  rw [index4_symmetricFour hab hb 0, index4_symmetricFour hab hb 1]
  rfl

lemma evenFixed_inj {m : ℕ} (hm : m % 2 = 0) : Function.Injective (@evenFixed m) := by
  intro i j he
  have hi := ((mem_fixedGood _).1 (evenFixed_mem hm i)).1
  have hj := ((mem_fixedGood _).1 (evenFixed_mem hm j)).1
  have aux (u v : Finset (Fin (m + 1))) (h₁ : u.card = 4) (h₂ : v.card = 4)
      (h : u = v) : index4 u h₁ 0 = index4 v h₂ 0 := by subst v; rfl
  have hd := aux _ _ hi hj he
  apply Fin.ext
  have hv (i : Fin (m / 2 - 1)) (h : (evenFixed i).card = 4) :
      (index4 (evenFixed i) h 0).val = i.val := by
    let a : Fin (m + 1) := ⟨i.val, by have := i.isLt; omega⟩
    let b : Fin (m + 1) := ⟨i.val + 1, by have := i.isLt; omega⟩
    have hab : a < b := by change i.val < i.val + 1; omega
    have hb : b < b.rev := by
      change i.val + 1 < b.rev.val
      rw [Fin.val_rev]
      change _ < m + 1 - (i.val + 1 + 1)
      have := i.isLt
      omega
    change (index4 (symmetricFour a b) (symmetricFour_card hab hb) 0).val = _
    rw [index4_symmetricFour hab hb]
    rfl
  exact (hv i hi).symm.trans ((congrArg Fin.val hd).trans (hv j hj))

lemma fixedGood_card_even {m : ℕ} (hm : m % 2 = 0) :
    (fixedGood (m := m)).card = m / 2 - 1 := by
  classical
  let e : Fin (m / 2 - 1) → fixedGood (m := m) :=
    fun i => ⟨evenFixed i, evenFixed_mem hm i⟩
  have hi : Function.Injective e := fun _ _ h => evenFixed_inj hm (congrArg Subtype.val h)
  have hs : Function.Surjective e := by
    rintro ⟨u, hu⟩
    obtain ⟨h, hg, hf⟩ := (mem_fixedGood _).1 hu
    let a := index4 u h 0
    let b := index4 u h 1
    have hb : a.val + 1 = b.val := (goodFour_even _ h hf hm).1 hg
    have hbc : b < (index4 u h 2) := (index4 u h).strictMono (by decide)
    have hm' : index4 u h 2 = b.rev := index4_mirror u h hf 1
    have hbr : b < b.rev := hm' ▸ hbc
    change b.val < b.rev.val at hbr
    rw [Fin.val_rev] at hbr
    have hl : a.val < m / 2 - 1 := by omega
    refine ⟨⟨a.val, hl⟩, Subtype.ext ?_⟩
    have he := fixed_eq_symmetricFour u h hf
    change u = symmetricFour a b at he
    change symmetricFour a (⟨a.val + 1, by have := b.isLt; omega⟩ : Fin (m + 1)) = u
    have hb' : (⟨a.val + 1, by have := b.isLt; omega⟩ : Fin (m + 1)) = b := Fin.ext hb
    rw [hb', ← he]
  have hcard := Fintype.card_congr (Equiv.ofBijective e ⟨hi, hs⟩)
  simpa only [Fintype.card_fin, Fintype.card_coe] using hcard.symm

lemma fixedGood_card_odd {m : ℕ} (hm : m % 2 = 1) (hm' : 4 ≤ m) :
    (fixedGood (m := m)).card = if m / 2 % 2 = 0 then 1 else 0 := by
  let b : Fin (m + 1) := ⟨m / 2, by omega⟩
  let U := symmetricFour (0 : Fin (m + 1)) b
  have hbr : b < b.rev := by
    change m / 2 < b.rev.val
    rw [Fin.val_rev]
    change m / 2 < m + 1 - (m / 2 + 1)
    omega
  have hab : (0 : Fin (m + 1)) < b := by change 0 < m / 2; omega
  by_cases hp : m / 2 % 2 = 0
  · rw [if_pos hp]
    have hU : U ∈ fixedGood := by
      have hr := reflect_symmetricFour (0 : Fin (m + 1)) b
      refine (mem_fixedGood _).2 ⟨symmetricFour_card hab hbr, ?_, hr⟩
      rw [goodFour_odd _ (symmetricFour_card hab hbr) hr hm,
        index4_symmetricFour hab hbr 0, index4_symmetricFour hab hbr 1]
      exact ⟨rfl, rfl, hp⟩
    apply Finset.card_eq_one.2
    refine ⟨U, ?_⟩
    ext u
    rw [Finset.mem_singleton]
    constructor
    · intro hu
      obtain ⟨h, hg, hf⟩ := (mem_fixedGood _).1 hu
      obtain ⟨ha, hb, _⟩ := (goodFour_odd u h hf hm).1 hg
      rw [fixed_eq_symmetricFour u h hf, ha, show index4 u h 1 = b from Fin.ext hb]
    · rintro rfl
      exact hU
  · rw [if_neg hp, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.2
    intro u hu
    obtain ⟨h, hg, hf⟩ := (mem_fixedGood _).1 hu
    exact hp ((goodFour_odd u h hf hm).1 hg).2.2

lemma bar_square_coefficient (d : ℕ) (hd : 3 ≤ d) :
    cupValue (barValues d) (barValues d) (generator (d + 2)) =
      ((d.choose 2 : ℕ) : ZMod 2) := by
  rw [cup_bar_eq_fixed_card d (by omega)]
  have hp : d.choose 2 % 2 = (d / 2) % 2 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simpa [Nat.ModEq] using
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := d) (k := 2) (p := 2))
  have hc : (fixedGood (m := d + 2)).card % 2 = d.choose 2 % 2 := by
    rw [hp]
    by_cases h : (d + 2) % 2 = 0
    · rw [fixedGood_card_even h]
      omega
    · rw [fixedGood_card_odd (by omega) (by omega)]
      split <;> omega
  exact (ZMod.natCast_mod _ 2).symm.trans ((congrArg (fun z : ℕ => (z : ZMod 2)) hc).trans
    (ZMod.natCast_mod _ 2))

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H1_R1.H3 := by
  intro d hd
  exact OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H2_R1_H1_R1_H3.bar_square_coefficient d hd
