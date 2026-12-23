import OMAStatements.S_mo_317707
import Mathlib

open OMA.S_mo_317707 Finset
namespace OMA_Helpers

lemma collapse (v : Fin 5) (L : Set Face) (hv : ({v} : Face) ∈ L)
    (hne : ∀ a ∈ L, a.Nonempty)
    (pair : ∀ a : Face, a.Nonempty → v ∉ a → (a ∈ L ↔ insert v a ∈ L)) :
    Collapses L {{v}} := by
  induction L using (show WellFounded ((· < ·) : Set Face → Set Face → Prop) from wellFounded_lt).induction with
  | h L ih =>
    let S := {a ∈ L | v ∉ a}
    have erase (b : Face) (hb : b ∈ L) (h : b ≠ {v}) : b.erase v ∈ S := by
      have ne : (b.erase v).Nonempty := by
        by_cases he : v ∈ b
        · apply nonempty_iff_ne_empty.mpr
          intro e
          exact h (by rw [← insert_erase he, e]; rfl)
        · rw [erase_eq_of_notMem he]
          exact hne b hb
      refine ⟨(pair _ ne (notMem_erase _ _)).mpr ?_, notMem_erase _ _⟩
      by_cases he : v ∈ b
      · rwa [insert_erase he]
      · rw [erase_eq_of_notMem he]
        exact (pair b (hne b hb) he).mp hb
    by_cases hs : S.Nonempty
    · obtain ⟨a, ⟨ha, han⟩, hm⟩ := (Set.toFinite S).exists_maximal hs
      have han' := hne a ha
      have hab := (pair a han' han).mp ha
      refine Collapses.step L _ a v ha han hab ?_ ?_
      · intro b hb hsub
        have hn : b ≠ {v} := by
          rintro rfl
          obtain ⟨i, hi⟩ := han'
          exact han ((mem_singleton.mp (hsub hi)) ▸ hi)
        have eq : a = b.erase v := by
          have le : a ⊆ b.erase v := by
            intro i hi
            exact mem_erase.mpr ⟨by rintro rfl; contradiction, hsub hi⟩
          exact Subset.antisymm le (hm (erase b hb hn) le)
        rw [eq]
        by_cases he : v ∈ b
        · exact Or.inr (insert_erase he).symm
        · exact Or.inl (erase_eq_of_notMem he).symm
      · apply ih
        · exact ⟨fun _ h => h.1, fun h => (h ha).2.1 rfl⟩
        · refine ⟨hv, fun e => han (e ▸ mem_singleton_self v), ?_⟩
          intro e
          have := congrArg (fun b : Face => b.erase v) e
          simp [han] at this
          exact han'.ne_empty this.symm
        · exact fun b h => hne b h.1
        · intro b hb hn
          have e : insert v b = insert v a ↔ b = a := by
            constructor
            · intro he
              simpa [hn, han] using congrArg (fun c : Face => c.erase v) he
            · exact fun he => by rw [he]
          have e₁ : b ≠ insert v a := fun h => hn (h.symm ▸ mem_insert_self _ _)
          have e₂ : insert v b ≠ a := fun h => han (h ▸ mem_insert_self _ _)
          simp only [Set.mem_ofPred_eq, pair b hb hn, e, e₁, e₂, ne_eq, not_false_eq_true,
            and_true, true_and]
    · have eq : L = {{v}} := by
        ext b
        exact ⟨fun hb => Set.mem_singleton_iff.mpr (by
          by_contra h
          exact hs ⟨_, erase b hb h⟩), fun h => (Set.mem_singleton_iff.mp h).symm ▸ hv⟩
      rw [eq]
      exact Collapses.refl _

lemma peak_pos {n : ℕ} [NeZero n] (x : Fin n → ℝ) (hx : ∑ i, x i = 1) :
    0 < peak x := by
  by_contra! h
  have hh : ∑ i, x i ≤ 0 :=
    sum_nonpos fun i hi => (le_sup' x hi).trans h
  linarith

lemma peak_cont {n : ℕ} [NeZero n] : Continuous (peak (n := n)) :=
  Continuous.finset_sup'_apply (f := fun i (x : Fin n → ℝ) => x i)
    univ_nonempty (fun i _ => continuous_apply i)

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_317707.main := by
  constructor
  · intro v
    exact collapse v _ (singleton_nonempty _) (fun _ h => h)
      (fun a ha _ => iff_of_true ha (insert_nonempty _ _))
  intro K t _ _
  let A := fun p : Directions K => peak p.val.1
  let B := fun p : Directions K => peak p.val.2
  have ha (p : Directions K) : 0 < A p := peak_pos _ p.property.2.2.1
  have hb (p : Directions K) : 0 < B p := peak_pos _ p.property.2.2.2.1
  have hp (p : Directions K) := add_pos (ha p) (hb p)
  let r := fun p => B p / (A p + B p)
  have eq (p : Directions K) (s : ℝ) :
      r p = s ↔ s * A p = (1 - s) * B p := by
    unfold r
    rw [div_eq_iff (hp p).ne']
    constructor <;> intro h <;> linarith
  have valid (p : Directions K) : 0 < r p ∧ r p < 1 ∧
      r p * A p = (1 - r p) * B p :=
    ⟨div_pos (hb p) (hp p), (div_lt_one (hp p)).mpr (by linarith [ha p]),
      (eq p _).mp rfl⟩
  have ca : Continuous A := peak_cont.comp continuous_subtype_val.fst
  have cb : Continuous B := peak_cont.comp continuous_subtype_val.snd
  have cr : Continuous r := cb.div (ca.add cb) (fun p => (hp p).ne')
  refine ⟨{
    toFun := fun q => ⟨(q.val.1, r q.val.1), valid _⟩
    invFun := fun q => ⟨(q.val.1, t), rfl⟩
    left_inv := fun q => Subtype.ext (Prod.ext rfl q.property.symm)
    right_inv := fun q => Subtype.ext (Prod.ext rfl ((eq _ _).mpr q.property.2.2))
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun q => rfl⟩
  · exact (continuous_subtype_val.fst.prodMk
      (cr.comp continuous_subtype_val.fst)).subtype_mk _
  · exact (continuous_subtype_val.fst.prodMk continuous_const).subtype_mk _
