import OMAStatements.S_mo_255435
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

open OMA.S_mo_255435
open Set Cardinal Ordinal

namespace OMA.P_mo_255435

abbrev A := Iio (ω₁ : Ordinal.{0})

theorem countBelow (a : A) : (Iio a).Countable := by
  apply (countable_iff_lt_aleph_one _).2
  have h : (Iio a) ≃ Iio a.val :=
    ⟨fun x => ⟨x.val.val, x.property⟩,
      fun x => ⟨⟨x.val, (show x.val < a.val from x.property).trans a.property⟩, x.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Cardinal.mk_congr h, Cardinal.mk_Iio_ordinal]
  rw [Cardinal.lt_aleph_one_iff]
  calc
    Cardinal.lift.{1} a.val.card ≤ Cardinal.lift.{1} (ℵ₀ : Cardinal.{0}) :=
      Cardinal.lift_le.2 (Cardinal.lt_aleph_one_iff.1 (Cardinal.lt_omega_iff_card_lt.1 a.property))
    _ = ℵ₀ := Cardinal.lift_aleph0

def Diff (a : A) (f g : A → ℚ) : Set A := {x | x < a ∧ f x ≠ g x}

def Small (a : A) (f : A → ℚ) : Prop :=
  ∀ q : ℚ, {x | x < a ∧ f x ≤ q}.Finite

theorem glue (a : A) (f : A → A → ℚ)
    (hs : ∀ b < a, Small b (f b))
    (hc : ∀ b < a, ∀ c < b, (Diff c (f b) (f c)).Finite) :
    ∃ g, Small a g ∧ ∀ b < a, (Diff b g (f b)).Finite := by
  classical
  by_cases h : Nonempty (Iio a)
  · letI : Countable (Iio a) := countBelow a
    letI : Nonempty (Iio a) := h
    obtain ⟨s, surj⟩ := exists_surjective_nat (Iio a)
    let e : ∀ x : A, x < a → ∃ n, x ≤ (s n).val := fun x hx => by
      obtain ⟨n, hn⟩ := surj ⟨x, hx⟩
      exact ⟨n, (congrArg Subtype.val hn).ge⟩
    let j (x : A) (hx : x < a) := Nat.find (e x hx)
    let g (x : A) := if hx : x < a then max (j x hx : ℚ) (f (s (j x hx)).val x) else 0
    refine ⟨g, ?_, ?_⟩
    · intro q
      obtain ⟨k, hk⟩ := exists_nat_ge q
      refine ((finite_Iic (a := k)).biUnion (t := fun i =>
        {x | x < (s i).val ∧ f (s i).val x ≤ q} ∪ {(s i).val})
        (fun i _ => (hs _ (s i).property q).union (finite_singleton _))).subset ?_
      rintro x ⟨hx, hq⟩
      change g x ≤ q at hq
      simp only [g, dif_pos hx, max_le_iff] at hq
      refine mem_iUnion.2 ⟨j x hx, mem_iUnion.2 ⟨?_, ?_⟩⟩
      · exact_mod_cast hq.1.trans hk
      · rcases (Nat.find_spec (e x hx)).lt_or_eq with hl | he
        · exact Or.inl ⟨hl, hq.2⟩
        · exact Or.inr he
    · intro b hb
      obtain ⟨k, hk⟩ := surj ⟨b, hb⟩
      have comp (i : ℕ) : (Diff (min b (s i).val) (f (s i).val) (f b)).Finite := by
        rcases lt_trichotomy (s i).val b with hl | he | hg
        · rw [min_eq_right hl.le]
          simpa only [Diff, ne_comm] using hc b hb _ hl
        · simp [he, Diff]
        · rw [min_eq_left hg.le]
          exact hc _ (s i).property _ hg
      refine ((finite_Iic (a := k)).biUnion (t := fun i =>
        (Diff (min b (s i).val) (f (s i).val) (f b) ∪
          {x | x < (s i).val ∧ f (s i).val x ≤ (i : ℚ)}) ∪ {(s i).val})
        (fun i _ => ((comp i).union (hs _ (s i).property i)).union (finite_singleton _))).subset ?_
      rintro x ⟨hx, hd⟩
      have ha := hx.trans hb
      change g x ≠ f b x at hd
      simp only [g, dif_pos ha] at hd
      refine mem_iUnion.2 ⟨j x ha, mem_iUnion.2 ⟨Nat.find_min' (e x ha)
        (hx.le.trans (congrArg Subtype.val hk).ge), ?_⟩⟩
      rcases (Nat.find_spec (e x ha)).lt_or_eq with hl | he
      · by_cases hv : f (s (j x ha)).val x ≤ (j x ha : ℚ)
        · exact Or.inl (Or.inr ⟨hl, hv⟩)
        · rw [max_eq_right (le_of_not_ge hv)] at hd
          exact Or.inl (Or.inl ⟨lt_min hx hl, hd⟩)
      · exact Or.inr he
  · have H : ∀ x : A, ¬ x < a := fun x hx => h ⟨⟨x, hx⟩⟩
    exact ⟨fun _ => 0, fun q => finite_empty.subset (fun x hx => (H x hx.1).elim),
      fun b hb => (H b hb).elim⟩

noncomputable def step (a : A) (f : ∀ b : A, b < a → A → ℚ) : A → ℚ := by
  classical
  let F (b : A) := if h : b < a then f b h else fun _ => 0
  exact if h : ∃ g, Small a g ∧ ∀ b < a, (Diff b g (F b)).Finite then h.choose else fun _ => 0

noncomputable def family : A → A → ℚ := wellFounded_lt.fix step

theorem family_spec (a : A) :
    Small a (family a) ∧ ∀ b < a, (Diff b (family a) (family b)).Finite := by
  classical
  refine (wellFounded_lt : WellFounded ((· < ·) : A → A → Prop)).induction
    (C := fun a => Small a (family a) ∧ ∀ b < a, (Diff b (family a) (family b)).Finite) a ?_
  intro a ih
  have h := glue a family (fun b hb => (ih b hb).1) (fun b hb => (ih b hb).2)
  have eq : family a = step a (fun b _ => family b) := WellFounded.fix_eq _ _ _
  let F (b : A) := if hb : b < a then family b else fun _ => 0
  have same (b : A) (hb : b < a) : F b = family b := dif_pos hb
  have ex : ∃ g, Small a g ∧ ∀ b < a, (Diff b g (F b)).Finite := by
    obtain ⟨g, hg, hd⟩ := h
    exact ⟨g, hg, fun b hb => by simpa only [same b hb] using hd b hb⟩
  have hs := ex.choose_spec
  have eq' : step a (fun b _ => family b) = ex.choose := by
    change (if h : ∃ g, Small a g ∧ ∀ b < a, (Diff b g (F b)).Finite
      then h.choose else fun _ => 0) = _
    rw [dif_pos ex]
  rw [eq, eq']
  exact ⟨hs.1, fun b hb => by simpa only [same b hb] using hs.2 b hb⟩

theorem node_eq (s t : Node) (hh : s.height = t.height) (hv : s.val = t.val) : s = t := by
  cases s
  cases t
  cases hh
  cases hv
  rfl

theorem small_above (s : Node) (h : (Diff s.height s.val (family s.height)).Finite) :
    Small s.height s.val := fun q =>
  (h.union ((family_spec s.height).1 q)).subset fun x ⟨hx, hq⟩ => by
    by_cases he : s.val x = family s.height x
    · exact Or.inr ⟨hx, he ▸ hq⟩
    · exact Or.inl ⟨hx, he⟩

end OMA.P_mo_255435

open OMA.P_mo_255435

theorem OMA.solution : type_of% @OMA.S_mo_255435.main := by
  classical
  let T : Set Node := {t | (Diff t.height t.val (family t.height)).Finite}
  refine ⟨T, ?_, ?_, ?_⟩
  · intro s t ht ⟨hst, he⟩
    change (Diff s.height s.val (family s.height)).Finite
    change (Diff t.height t.val (family t.height)).Finite at ht
    have hd : (Diff s.height (family t.height) (family s.height)).Finite := by
      rcases hst.lt_or_eq with hl | hl
      · exact (family_spec t.height).2 _ hl
      · simp [hl, Diff]
    refine (ht.union hd).subset fun x ⟨hx, hn⟩ => ?_
    by_cases hv : t.val x = family t.height x
    · exact Or.inr ⟨hx, fun hh => hn ((he x hx).trans (hv.trans hh))⟩
    · exact Or.inl ⟨hx.trans_le hst, hv⟩
  · intro a
    let t : Node := ⟨a, fun x => if x < a then family a x else 0,
      fun x hx => if_neg (not_lt_of_ge hx)⟩
    refine ⟨⟨t, ?_, rfl⟩, ?_⟩
    · change (Diff a t.val (family a)).Finite
      exact finite_empty.subset fun x ⟨hx, hn⟩ => (hn (if_pos hx)).elim
    · let L : Set Node := {t ∈ T | t.height = a}
      letI : Countable (Iio a) := countBelow a
      let enc (s : L) : Iio a →₀ ℚ := Finsupp.ofSupportFinite
        (fun x => s.val.val x.val - family a x.val) (by
          have h : (Diff a s.val.val (family a)).Finite := by
            have hs := s.property.1
            change (Diff s.val.height s.val.val (family s.val.height)).Finite at hs
            rwa [s.property.2] at hs
          exact (h.preimage Subtype.val_injective.injOn).subset fun x hx =>
            ⟨x.property, sub_ne_zero.mp hx⟩)
      refine Function.Injective.countable (f := enc) ?_
      intro s u he
      apply Subtype.ext
      have hh := s.property.2.trans u.property.2.symm
      have hv : s.val.val = u.val.val := by
        funext x
        by_cases hx : x < a
        · have H := congrArg (fun z : Iio a →₀ ℚ => z ⟨x, hx⟩) he
          change s.val.val x - family a x = u.val.val x - family a x at H
          linarith
        · rw [s.val.zero_of_ge x (s.property.2.trans_le (le_of_not_gt hx)),
              u.val.zero_of_ge x (u.property.2.trans_le (le_of_not_gt hx))]
      exact node_eq _ _ hh hv
  · rintro ⟨b, hb, chain⟩
    let next (x : A) : A := ⟨Order.succ x.val, (isSuccLimit_omega 1).succ_lt x.property⟩
    have hn (x : A) : x < next x := Order.lt_succ x.val
    let g (x : A) := (b (next x)).val x
    have agree (a x : A) (hx : x < a) : g x = (b a).val x := by
      have hle : next x ≤ a := Order.succ_le_of_lt (show x.val < a.val from hx)
      exact (chain _ _ hle).2 x (by rw [(hb (next x)).2]; exact hn x)
    have fin (q : ℚ) : {x | g x = q}.Finite := by
      by_contra! hi
      let e := hi.natEmbedding _
      let a : A := ⟨⨆ n, (next (e n).val).val, iSup_lt_omega_one fun n => (next (e n).val).property⟩
      have ha (n : ℕ) : (e n).val < a := (hn _).trans_le (Ordinal.le_iSup (fun n => (next (e n).val).val) n)
      have hs := small_above (b a) (hb a).1 q
      refine (infinite_range_of_injective (Subtype.val_injective.comp e.injective)).not_finite (hs.subset ?_)
      rintro x ⟨n, rfl⟩
      exact ⟨(hb a).2.symm ▸ ha n, ((agree a _ (ha n)).symm.trans (e n).property).le⟩
    have H : (univ : Set A).Countable :=
      countable_iUnion (fun q : ℚ => (fin q).countable) |>.mono fun x _ =>
        mem_iUnion.2 ⟨g x, rfl⟩
    have hh := (countable_iff_lt_aleph_one _).1 H
    rw [Cardinal.mk_univ, Cardinal.mk_Iio_ordinal, Ordinal.card_omega] at hh
    simpa using hh
