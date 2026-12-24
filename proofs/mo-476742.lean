import OMAStatements.S_mo_476742
import Mathlib.SetTheory.Ordinal.Principal

namespace OMA.S_mo_476742.Helper

open Ordinal Order

variable {α β γ ξ : Ordinal.{0}} {f g : Ordinal.{0} → SignSeq}

private lemma seq_ext {s t : SignSeq} (hl : s.len = t.len)
    (hv : ∀ i (h : i < s.len) (k : i < t.len), s.val i h = t.val i k) : s = t := by
  cases s with
  | mk a v =>
    cases t with
    | mk b w =>
      change a = b at hl
      subst b
      exact congrArg (SignSeq.mk a) (funext fun i => funext fun h => hv i h h)

private lemma fixed {s : SignSeq} (h : s.len ≤ α) : trunc α s = s :=
  seq_ext (min_eq_right h) (fun _ _ _ => rfl)

private lemma eps_add (h : omega0 ^ α = α) : IsPrincipal (· + ·) α := by
  simpa only [h] using isPrincipal_add_omega0_opow α

private lemma eps_mul (h : omega0 ^ α = α) : IsPrincipal (· * ·) α := by
  simpa only [h] using isPrincipal_mul_omega0_opow_opow α

private lemma eps_pos (h : omega0 ^ α = α) : 0 < α :=
  (opow_pos α omega0_pos).trans_eq h

private lemma eps_one (h : omega0 ^ α = α) : 1 < α := by
  have ha : 1 ≤ α := Order.one_le_iff_ne_zero.mpr (eps_pos h).ne'
  exact one_lt_omega0.trans_le (calc
    omega0 = omega0 ^ (1 : Ordinal.{0}) := (opow_one _).symm
    _ ≤ omega0 ^ α := opow_le_opow_right omega0_pos ha
    _ = α := h)

private lemma eps_pow (h : omega0 ^ α = α) (hb : β < α) : omega0 ^ β < α :=
  ((opow_lt_opow_iff_right one_lt_omega0).mpr hb).trans_eq h

private lemma eps_lim (h : omega0 ^ α = α) : IsSuccLimit α := by
  have hl := isSuccLimit_opow_left isSuccLimit_omega0 (eps_pos h).ne'
  rwa [h] at hl

private lemma drop_right {s : SignSeq} (t : SignSeq) (hs : α ≤ s.len) :
    trunc α (append s t) = trunc α s := by
  have ht : α ≤ (append s t).len := hs.trans le_self_add
  refine seq_ext ((min_eq_left ht).trans (min_eq_left hs).symm) ?_
  intro i hi hj
  have hi' : i < s.len := lt_of_lt_of_le hj (min_le_right _ _)
  simp only [trunc, append, dif_pos hi']

private lemma keep_left {s t : SignSeq} (h : omega0 ^ α = α)
    (hs : s.len < α) (ht : α ≤ t.len) :
    trunc α (append s t) = append s (trunc α t) := by
  have ha : α ≤ (append s t).len := ht.trans le_add_self
  refine seq_ext ?_ ?_
  · change min α (append s t).len = s.len + min α t.len
    rw [min_eq_left ha, min_eq_left ht, (eps_add h).add_eq_right hs]
  intro i hi hj
  have hi' : i < α := lt_of_lt_of_le hi (min_le_left _ _)
  have hk := (Ordinal.sub_le_self i s.len).trans_lt hi'
  have hu := hk.trans_le ht
  have hv : i - s.len < (trunc α t).len := lt_min hk hu
  change (append s t).val i (lt_of_lt_of_le hi (min_le_right _ _)) = _
  by_cases hi₀ : i < s.len
  · simp only [append, dif_pos hi₀]
  · simp only [append, dif_neg hi₀, dif_pos hu, dif_pos hv]
    rfl

private lemma c_zero (f : Ordinal.{0} → SignSeq) : cumLen f 0 = 0 := by
  unfold cumLen
  rw [limitRecOn_zero]

private lemma c_next (f : Ordinal.{0} → SignSeq) (i : Ordinal.{0}) :
    cumLen f (i + 1) = cumLen f i + (f i).len := by
  unfold cumLen
  rw [limitRecOn_add_one]

private lemma c_lim (f : Ordinal.{0} → SignSeq) (hl : IsSuccLimit γ) :
    cumLen f γ = ⨆ i : Set.Iio γ, cumLen f i.val := by
  unfold cumLen
  rw [limitRecOn_limit _ _ _ _ hl]

private lemma c_mono (f : Ordinal.{0} → SignSeq) : Monotone (cumLen f) := by
  intro i j hij
  induction j using Ordinal.limitRecOn with
  | zero =>
    rw [nonpos_iff_eq_zero.mp hij]
  | add_one j ih =>
    rcases hij.eq_or_lt with he | hl
    · rw [he]
    · rw [c_next]
      exact (ih (lt_add_one_iff.mp hl)).trans le_self_add
  | limit j hj _ =>
    rcases hij.eq_or_lt with he | hl
    · rw [he]
    · rw [c_lim f hj]
      exact Ordinal.le_iSup (fun k : Set.Iio j => cumLen f k.val) ⟨i, hl⟩

private lemma c_bound (f : Ordinal.{0} → SignSeq) (b o : Ordinal.{0})
    (hf : ∀ i < o, (f i).len ≤ b) : cumLen f o ≤ b * o := by
  induction o using Ordinal.limitRecOn with
  | zero => simp [c_zero]
  | add_one i ih =>
    rw [c_next, mul_add_one]
    exact add_le_add (ih fun j hj => hf j (hj.trans (lt_add_one i))) (hf i (lt_add_one i))
  | limit i hi ih =>
    rw [c_lim f hi]
    exact Ordinal.iSup_le fun ⟨j, hj⟩ =>
      (ih j hj fun k hk => hf k (hk.trans hj)).trans (mul_le_mul_right hj.le b)

private lemma c_eq (h : ∀ i < γ, f i = g i) : cumLen f γ = cumLen g γ := by
  induction γ using Ordinal.limitRecOn with
  | zero => rw [c_zero, c_zero]
  | add_one i ih =>
    rw [c_next, c_next, h i (lt_add_one i), ih fun j hj => h j (hj.trans (lt_add_one i))]
  | limit i hi ih =>
    rw [c_lim f hi, c_lim g hi]
    exact congrArg iSup (funext fun j : Set.Iio i => ih j.val j.property
      fun k hk => h k (hk.trans j.property))

private lemma idx_eq (hl : cumLen f β ≤ ξ) (hu : ξ < cumLen f (succ β)) :
    blockIdx f ξ = β := by
  refine IsLeast.csInf_eq ⟨hu, ?_⟩
  intro i hi
  exact le_of_not_gt fun h => ((c_mono f (succ_le_of_lt h)).trans hl).not_gt hi

private lemma locate (h : ξ < cumLen f γ) :
    ∃ i < γ, cumLen f i ≤ ξ ∧ ξ < cumLen f (succ i) := by
  induction γ using Ordinal.limitRecOn with
  | zero =>
    rw [c_zero] at h
    exact (not_lt_of_ge zero_le h).elim
  | add_one i ih =>
    rcases lt_or_ge ξ (cumLen f i) with hi | hi
    · obtain ⟨j, hj, hj'⟩ := ih hi
      exact ⟨j, hj.trans (lt_add_one i), hj'⟩
    · exact ⟨i, lt_add_one i, hi, h⟩
  | limit i hi ih =>
    rw [c_lim f hi, Ordinal.lt_iSup_iff] at h
    obtain ⟨⟨j, hj⟩, hj'⟩ := h
    obtain ⟨k, hk, hk'⟩ := ih j hj hj'
    exact ⟨k, hk.trans hj, hk'⟩

private noncomputable def readAt (s : SignSeq) (i : Ordinal.{0}) : Bool :=
  if h : i < s.len then s.val i h else false

private lemma concat_eq (h : ∀ i < γ, f i = g i) :
    concatFamily γ f = concatFamily γ g := by
  refine seq_ext (c_eq h) ?_
  intro i hi _
  obtain ⟨j, hj, hl, hu⟩ := locate (f := f) (γ := γ) hi
  have he : cumLen f j = cumLen g j := c_eq fun k hk => h k (hk.trans hj)
  have he' : cumLen f (succ j) = cumLen g (succ j) :=
    c_eq fun k hk => h k (lt_of_lt_of_le hk (succ_le_of_lt hj))
  have hf := idx_eq hl hu
  rw [he] at hl
  rw [he'] at hu
  change readAt (f (blockIdx f i)) (i - cumLen f (blockIdx f i)) =
    readAt (g (blockIdx g i)) (i - cumLen g (blockIdx g i))
  rw [hf, idx_eq hl hu, he, h j hj]

private lemma concat_next (f : Ordinal.{0} → SignSeq) (j : Ordinal.{0}) :
    concatFamily (succ j) f = append (concatFamily j f) (f j) := by
  refine seq_ext (c_next f j) ?_
  intro i hi _
  by_cases h : i < (concatFamily j f).len
  · simp only [append, dif_pos h]
    rfl
  · have he := idx_eq (f := f) (β := j) (ξ := i) (le_of_not_gt h) hi
    simp only [append, dif_neg h]
    change readAt (f (blockIdx f i)) (i - cumLen f (blockIdx f i)) =
      readAt (f j) (i - cumLen f j)
    rw [he]

private lemma same_prefix (hγ : α ≤ cumLen f γ) (hβ : α ≤ cumLen f β) :
    trunc α (concatFamily γ f) = trunc α (concatFamily β f) :=
  seq_ext ((min_eq_left hγ).trans (min_eq_left hβ).symm) (fun _ _ _ => rfl)

private lemma p_next (s : SignSeq) (i : Ordinal.{0}) :
    posCount s (i + 1) =
      if h : i < s.len then (if s.val i h then posCount s i + 1 else posCount s i)
      else posCount s i := by
  unfold posCount
  rw [limitRecOn_add_one]

private lemma p_lim (s : SignSeq) (h : IsSuccLimit γ) :
    posCount s γ = ⨆ i : Set.Iio γ, posCount s i.val := by
  unfold posCount
  rw [limitRecOn_limit _ _ _ _ h]

private lemma p_le (s : SignSeq) (i : Ordinal.{0}) : posCount s i ≤ i := by
  induction i using Ordinal.limitRecOn with
  | zero => simp [posCount]
  | add_one j ih =>
    rw [p_next]
    split_ifs
    · exact add_le_add_left ih 1
    · exact ih.trans le_self_add
    · exact ih.trans le_self_add
  | limit j hj ih =>
    rw [p_lim s hj]
    exact Ordinal.iSup_le fun k => (ih k.val k.property).trans k.property.le

private lemma p_trunc (s : SignSeq) (ha : α ≤ s.len) (hi : ξ ≤ α) :
    posCount (trunc α s) ξ = posCount s ξ := by
  induction ξ using Ordinal.limitRecOn with
  | zero => simp [posCount]
  | add_one j ih =>
    have hj : j < α := (lt_add_one j).trans_le hi
    have hk : j < (trunc α s).len := lt_min hj (hj.trans_le ha)
    rw [p_next, p_next, dif_pos hk, dif_pos (hj.trans_le ha), ih hj.le]
    rfl
  | limit j hj ih =>
    rw [p_lim _ hj, p_lim _ hj]
    exact congrArg iSup (funext fun k : Set.Iio j =>
      ih k.val k.property (k.property.le.trans hi))

private noncomputable def block (b : Bool) (s : SignSeq) (i : Ordinal.{0}) : SignSeq :=
  constSignSeq (omega0 ^ (posCount s i + 1))
    (if h : i < s.len then (if b then s.val i h else !(s.val i h)) else b)

private lemma body_lower (b : Bool) (s : SignSeq) (i : Ordinal.{0}) :
    i ≤ cumLen (block b s) i := by
  have hm : StrictMono (cumLen (block b s)) := by
    intro j k hj
    refine lt_of_lt_of_le ?_ (c_mono _ (add_one_le_of_lt hj))
    rw [c_next]
    exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  exact hm.le_apply

private lemma body_small (h : omega0 ^ α = α) (b : Bool) (s : SignSeq) (hi : ξ < α) :
    cumLen (block b s) ξ < α := by
  refine lt_of_le_of_lt (c_bound _ (omega0 ^ ξ) ξ ?_) (eps_mul h (eps_pow h hi) hi)
  intro j hj
  change omega0 ^ (posCount s j + 1) ≤ omega0 ^ ξ
  exact opow_le_opow_right omega0_pos (add_one_le_of_lt ((p_le s j).trans_lt hj))

private lemma body_trunc (h : omega0 ^ α = α) (b : Bool) (s : SignSeq) (hs : α ≤ s.len) :
    trunc α (omegaBody b s) = omegaBody b (trunc α s) := by
  have he : cumLen (block b s) α = α := by
    refine le_antisymm ?_ (body_lower b s α)
    rw [c_lim _ (eps_lim h)]
    exact Ordinal.iSup_le fun j => (body_small h b s j.property).le
  have hl : (trunc α s).len = α := min_eq_left hs
  change trunc α (concatFamily s.len (block b s)) =
    concatFamily (trunc α s).len (block b (trunc α s))
  rw [hl, same_prefix (hs.trans (body_lower b s s.len)) he.ge,
    fixed (s := concatFamily α (block b s)) he.le]
  apply concat_eq
  intro i hi
  have ht : i < (trunc α s).len := hi.trans_eq hl.symm
  unfold block
  rw [p_trunc s hs hi.le, dif_pos ht, dif_pos (hi.trans_le hs)]
  rfl

private lemma short_term (h : omega0 ^ α = α) (b : Bool) (t s : SignSeq)
    (ht : t.len ≤ omega0) (hs : s.len < α) : (termSignSeq b t s).len < α := by
  have hw : omega0 < α := by
    simpa only [opow_one] using eps_pow h (eps_one h)
  have hr : (realTail s t).len ≤ omega0 ^ posCount s s.len * t.len := by
    simp only [realTail, concatFamily]
    apply c_bound
    intro i _
    exact le_rfl
  have hp := eps_pow h ((p_le s s.len).trans_lt hs)
  exact eps_add h (eps_add h (eps_one h) (body_small h b s hs))
    (hr.trans_lt (eps_mul h hp (ht.trans_lt hw)))

private lemma append_zero (s t : SignSeq) (ht : t.len = 0) : append s t = s := by
  refine seq_ext (show s.len + t.len = s.len by rw [ht, add_zero]) ?_
  intro i _ hi
  simp only [append, dif_pos hi]

private lemma long_term (h : omega0 ^ α = α) (b : Bool) (t s : SignSeq) (hs : α ≤ s.len) :
    α ≤ (termSignSeq b t s).len ∧
      trunc α (termSignSeq b t s) = termSignSeq b emptySignSeq (trunc α s) := by
  have hb : α ≤ (omegaBody b s).len := hs.trans (body_lower b s s.len)
  have ha : α ≤ (append (constSignSeq 1 b) (omegaBody b s)).len :=
    hb.trans le_add_self
  refine ⟨ha.trans le_self_add, ?_⟩
  have he : (realTail (trunc α s) emptySignSeq).len = 0 := by
    simp only [realTail, concatFamily, emptySignSeq, c_zero]
  unfold termSignSeq
  rw [drop_right _ ha, keep_left (s := constSignSeq 1 b) h (eps_one h) hb, body_trunc h b s hs, append_zero _ _ he]

end OMA.S_mo_476742.Helper

open OMA.S_mo_476742 OMA.S_mo_476742.Helper

theorem OMA.solution : type_of% @OMA.S_mo_476742.main := by
  intro α h
  constructor
  · intro b t s ht
    refine ⟨fun hs => ?_, long_term h b t s⟩
    have hl := short_term h b t s ht hs
    exact ⟨hl, fixed hl.le⟩
  intro γ b t s ht
  let f := fun i => termSignSeq (b i) (t i) (s i)
  refine ⟨fun hx => fixed hx, fun hx => ?_⟩
  obtain ⟨j, hj, hl, hu⟩ := locate (f := f) (γ := γ) (ξ := α) hx
  refine ⟨j, ⟨hj, hl, hu, ?_, ?_⟩, ?_⟩
  · intro he
    exact (same_prefix (f := f) (γ := γ) (β := j) hx.le he.ge).trans
      (fixed (s := concatFamily j f) he.le)
  · intro hj'
    have hs : α ≤ (s j).len := by
      apply le_of_not_gt
      intro hk
      have hf : (f j).len < α := short_term h (b j) (t j) (s j) (ht j hj) hk
      have hlt : cumLen f (j + 1) < α := by
        rw [c_next]
        exact eps_add h hj' hf
      exact hlt.asymm hu
    obtain ⟨ha, he⟩ := long_term h (b j) (t j) (s j) hs
    refine ⟨hs, ?_⟩
    calc
      trunc α (concatFamily γ f) = trunc α (concatFamily (Order.succ j) f) :=
        same_prefix hx.le hu.le
      _ = append (concatFamily j f) (trunc α (f j)) := by
        rw [concat_next]
        exact keep_left h hj' ha
      _ = _ := congrArg (append (concatFamily j f)) he
  · intro k hk
    exact (idx_eq (f := f) (β := k) hk.2.1 hk.2.2.1).symm.trans (idx_eq hl hu)
