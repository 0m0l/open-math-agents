-- Credit: @longvvy
import OMAReductions.R_arxiv_2003_09162_R3

namespace OMA.P_arxiv_2003_09162_R3_H1

open Finset OMA.S_arxiv_2003_09162

private lemma int_cases_of_abs {x : ℤ} (h1 : 0 < |x|) (h2 : |x| < 3) :
    x = 1 ∨ x = -1 ∨ x = 2 ∨ x = -2 := by
  have hlt := abs_lt.mp h2
  have hne : x ≠ 0 := abs_pos.mp h1
  omega

section Helpers

variable {V E : Type} (tail head : E → V)

private def bal [Fintype E] [DecidableEq V] (f : E → ℤ) (v : V) : ℤ :=
  (∑ e ∈ univ.filter (fun e => head e = v), f e) -
  (∑ e ∈ univ.filter (fun e => tail e = v), f e)

private lemma sum_filter_eq [Fintype V] [Fintype E] [DecidableEq V] (g : E → V) (f : E → ℤ) :
    ∑ v : V, ∑ e ∈ univ.filter (fun e => g e = v), f e = ∑ e : E, f e := by
  have h1 : ∀ v : V, (∑ e ∈ univ.filter (fun e => g e = v), f e) =
      ∑ e : E, if g e = v then f e else 0 := fun v => Finset.sum_filter _ _
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp

private lemma sum_bal_eq_zero [Fintype V] [Fintype E] [DecidableEq V] (f : E → ℤ) :
    ∑ v : V, bal tail head f v = 0 := by
  simp only [bal, Finset.sum_sub_distrib, sum_filter_eq, sub_self]

private lemma sum_bal_subset [Fintype E] [DecidableEq V] (f : E → ℤ) (R : Finset V) :
    ∑ v ∈ R, bal tail head f v =
      ∑ e : E, ((if head e ∈ R then f e else 0) - (if tail e ∈ R then f e else 0)) := by
  simp only [bal, Finset.sum_sub_distrib]
  have haux : ∀ g : E → V, (∑ v ∈ R, ∑ e ∈ univ.filter (fun e => g e = v), f e) =
      ∑ e : E, if g e ∈ R then f e else 0 := fun g => by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hg : g e ∈ R
    · rw [if_pos hg, Finset.sum_eq_single (g e)]
      · simp
      · intro v _ hv; exact if_neg (Ne.symm hv)
      · intro h; exact (h hg).elim
    · rw [if_neg hg]
      refine Finset.sum_eq_zero fun v hv => if_neg ?_
      intro h; exact hg (h ▸ hv)
  rw [haux head, haux tail]

private lemma sum_potential_eq [Fintype V] [Fintype E] [DecidableEq V]
    (g : E → ZMod 3) (c : V → ZMod 3) :
    (∑ e : E, g e * (c (tail e) - c (head e))) =
      ∑ v : V, c v * ((∑ e ∈ univ.filter (fun e => tail e = v), g e) -
        (∑ e ∈ univ.filter (fun e => head e = v), g e)) := by
  have haux : ∀ p : E → V, (∑ e : E, g e * c (p e)) =
      ∑ v : V, c v * (∑ e ∈ univ.filter (fun e => p e = v), g e) := fun p => by
    have h1 : ∀ v : V, c v * (∑ e ∈ univ.filter (fun e => p e = v), g e) =
        ∑ e : E, if p e = v then g e * c v else 0 := fun v => by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp
  have hsub : (∑ e : E, g e * (c (tail e) - c (head e))) =
      (∑ e : E, g e * c (tail e)) - (∑ e : E, g e * c (head e)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsub, haux tail, haux head, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => by ring

private def Valid [Fintype E] [DecidableEq V] (f : E → ℤ) : Prop :=
  (∀ e, 0 < |f e| ∧ |f e| < 3) ∧ (∀ v, (3 : ℤ) ∣ bal tail head f v)

private def Phi [Fintype V] [Fintype E] [DecidableEq V] (f : E → ℤ) : ℕ :=
  ∑ v : V, (bal tail head f v).natAbs

private def AugEdge (f : E → ℤ) (e : E) (u v : V) : Prop :=
  (tail e = u ∧ head e = v ∧ f e < 0) ∨ (head e = u ∧ tail e = v ∧ 0 < f e)

private def augStep (f : E → ℤ) (u v : V) : Prop :=
  ∃ e : E, AugEdge tail head f e u v

private inductive IsAugPath (f : E → ℤ) : V → V → List E → Prop
  | nil (u : V) : IsAugPath f u u []
  | cons {u v w : V} {e : E} {es : List E} :
      AugEdge tail head f e u v → IsAugPath f v w es → IsAugPath f u w (e :: es)

private lemma augPath_append {f : E → ℤ} {u v w : V} {es₁ es₂ : List E}
    (h₁ : IsAugPath tail head f u v es₁) (h₂ : IsAugPath tail head f v w es₂) :
    IsAugPath tail head f u w (es₁ ++ es₂) := by
  induction h₁ with
  | nil _ => simpa using h₂
  | cons he _ ih => exact .cons he (ih h₂)

private lemma exists_augPath_of_reflTransGen {f : E → ℤ} {u w : V}
    (h : Relation.ReflTransGen (augStep tail head f) u w) :
    ∃ es : List E, IsAugPath tail head f u w es := by
  induction h with
  | refl => exact ⟨[], .nil u⟩
  | tail _ hstep ih =>
    rcases ih with ⟨es, hes⟩
    rcases hstep with ⟨e, he⟩
    exact ⟨es ++ [e], augPath_append tail head hes (.cons he (.nil _))⟩

private lemma augPath_split_at_mem {f : E → ℤ} {u w : V} {e : E} {es : List E}
    (hp : IsAugPath tail head f u w es) (he : e ∈ es) :
    ∃ (a b : V) (es₁ es₂ : List E),
      es = es₁ ++ e :: es₂ ∧
      IsAugPath tail head f u a es₁ ∧
      AugEdge tail head f e a b ∧
      IsAugPath tail head f b w es₂ := by
  induction hp with
  | nil _ => simp at he
  | @cons u' v' w' e' es' hedge hrest ih =>
    rcases List.mem_cons.mp he with rfl | hmem
    · exact ⟨u', v', [], es', rfl, .nil u', hedge, hrest⟩
    · rcases ih hmem with ⟨a, b, es₁, es₂, rfl, h1, h2, h3⟩
      exact ⟨a, b, e' :: es₁, es₂, rfl, .cons hedge h1, h2, h3⟩

private lemma augEdge_src_unique {f : E → ℤ} {e : E} {a₁ b₁ a₂ b₂ : V}
    (h1 : AugEdge tail head f e a₁ b₁) (h2 : AugEdge tail head f e a₂ b₂) :
    a₁ = a₂ := by
  rcases h1 with ⟨ht1, _, hneg1⟩ | ⟨hh1, _, hpos1⟩ <;>
  rcases h2 with ⟨ht2, _, hneg2⟩ | ⟨hh2, _, hpos2⟩
  · exact ht1.symm.trans ht2
  · omega
  · omega
  · exact hh1.symm.trans hh2

private lemma exists_nodup_augPath [DecidableEq E] {f : E → ℤ} {s t : V} {es : List E}
    (hp : IsAugPath tail head f s t es) :
    ∃ es' : List E, es'.Nodup ∧ IsAugPath tail head f s t es' ∧ ∀ x ∈ es', x ∈ es := by
  induction hn : es.length using Nat.strong_induction_on generalizing s es with
  | h n ih =>
    cases hp with
    | nil => exact ⟨[], List.nodup_nil, .nil _, by simp⟩
    | @cons _ v _ e rest hedge hrest =>
      by_cases hmem : e ∈ rest
      · rcases augPath_split_at_mem tail head hrest hmem with ⟨a, b, es₁, es₂, hreq, _, hedge2, h2⟩
        have hsa : s = a := augEdge_src_unique tail head hedge hedge2
        subst hsa
        have hlen : (e :: es₂).length < n := by
          rw [← hn, hreq]; simp
        rcases ih (e :: es₂).length hlen (.cons hedge2 h2) rfl with ⟨es', hnd, hp', hsub⟩
        refine ⟨es', hnd, hp', fun x hx => ?_⟩
        have hx' := hsub x hx
        rcases List.mem_cons.mp hx' with rfl | hx2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem e (hreq ▸ List.mem_append_right _ (List.mem_cons_of_mem e hx2))
      · have hlen : rest.length < n := by rw [← hn]; simp
        rcases ih rest.length hlen hrest rfl with ⟨rest', hnd, hp', hsub⟩
        have he' : e ∉ rest' := fun h => hmem (hsub e h)
        refine ⟨e :: rest', List.nodup_cons.mpr ⟨he', hnd⟩, .cons hedge hp', fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem e (hsub x hxr)

private def flipEdge [DecidableEq E] (f : E → ℤ) (e : E) : E → ℤ :=
  fun e' => if e' = e then (if f e < 0 then f e + 3 else f e - 3) else f e'

private lemma flipEdge_valid_range [DecidableEq E] {f : E → ℤ}
    (hr : ∀ e', 0 < |f e'| ∧ |f e'| < 3) (e : E) :
    ∀ e', 0 < |flipEdge f e e'| ∧ |flipEdge f e e'| < 3 := by
  intro e'
  unfold flipEdge
  by_cases h : e' = e
  · subst h
    simp only [↓reduceIte]
    have hcases := int_cases_of_abs (hr e').1 (hr e').2
    rcases hcases with hv | hv | hv | hv <;> simp [hv]
  · simp only [if_neg h]
    exact hr e'

private lemma bal_flipEdge [Fintype E] [DecidableEq V] [DecidableEq E] {f : E → ℤ} {e : E} {u v : V}
    (hedge : AugEdge tail head f e u v) (x : V) :
    bal tail head (flipEdge f e) x =
      bal tail head f x - (if x = u then 3 else 0) + (if x = v then 3 else 0) := by
  have haux : ∀ (p : E → V) (δ : ℤ),
      (∑ e' ∈ univ.filter (fun e' => p e' = x), if e' = e then f e + δ else f e') =
        (∑ e' ∈ univ.filter (fun e' => p e' = x), f e') + (if p e = x then δ else 0) := by
    intro p δ
    have hsplit : ∀ e' : E, (if e' = e then f e + δ else f e') =
        f e' + (if e' = e then δ else 0) := fun e' => by split_ifs <;> simp_all
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    by_cases hpe : p e = x
    · rw [if_pos hpe, Finset.sum_eq_single e]
      · simp
      · intro e' _ hne; exact if_neg hne
      · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpe⟩)).elim
    · rw [if_neg hpe]
      refine Finset.sum_eq_zero fun e' he' => if_neg ?_
      intro h; exact hpe (h ▸ (Finset.mem_filter.mp he').2)
  have hux : (u = x) ↔ (x = u) := eq_comm
  have hvx : (v = x) ↔ (x = v) := eq_comm
  rcases hedge with ⟨ht, hh, hneg⟩ | ⟨hh, ht, hpos⟩
  · have hfe : ∀ e', flipEdge f e e' = if e' = e then f e + 3 else f e' := fun e' => by
      simp [flipEdge, hneg]
    simp only [bal, hfe, haux head 3, haux tail 3, ht, hh, hux, hvx]
    split_ifs <;> ring
  · have hnneg : ¬ f e < 0 := by omega
    have hfe : ∀ e', flipEdge f e e' = if e' = e then f e + (-3) else f e' := fun e' => by
      simp only [flipEdge, hnneg, ↓reduceIte]
      split_ifs <;> ring
    simp only [bal, hfe, haux head (-3), haux tail (-3), ht, hh, hux, hvx]
    split_ifs <;> ring

private lemma augPath_flipEdge_of_not_mem [DecidableEq E] {f : E → ℤ} {e : E} {v w : V} {rest : List E}
    (hnotmem : e ∉ rest) (hrest : IsAugPath tail head f v w rest) :
    IsAugPath tail head (flipEdge f e) v w rest := by
  induction hrest with
  | nil z => exact .nil z
  | @cons a b c e' es' hedge' hrest' ih' =>
    have hne : e' ≠ e := fun h => hnotmem (h ▸ List.mem_cons_self)
    have hfe' : flipEdge f e e' = f e' := by simp [flipEdge, hne]
    have hedge₁ : AugEdge tail head (flipEdge f e) e' a b := by
      rcases hedge' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, h2, hfe'.symm ▸ h3⟩
      · exact Or.inr ⟨h1, h2, hfe'.symm ▸ h3⟩
    exact .cons hedge₁ (ih' (fun h => hnotmem (List.mem_cons_of_mem e' h)))

private lemma augment_along_nodup_path [Fintype E] [DecidableEq V] [DecidableEq E]
    {f : E → ℤ} {u w : V} {es : List E}
    (hr : ∀ e', 0 < |f e'| ∧ |f e'| < 3)
    (hnd : es.Nodup) (hp : IsAugPath tail head f u w es) :
    ∃ f' : E → ℤ, (∀ e', 0 < |f' e'| ∧ |f' e'| < 3) ∧
      ∀ x : V, bal tail head f' x =
        bal tail head f x - (if x = u then 3 else 0) + (if x = w then 3 else 0) := by
  induction es generalizing f u with
  | nil =>
    cases hp with
    | nil =>
      refine ⟨f, hr, fun x => ?_⟩
      split_ifs <;> ring
  | cons e rest ih =>
    cases hp with
    | @cons _ v _ _ _ hedge hrest =>
      rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_rest⟩
      let f₁ := flipEdge f e
      have hr₁ : ∀ e', 0 < |f₁ e'| ∧ |f₁ e'| < 3 := flipEdge_valid_range hr e
      have hrest₁ : IsAugPath tail head f₁ v w rest :=
        augPath_flipEdge_of_not_mem tail head hnotmem hrest
      rcases ih hr₁ hnd_rest hrest₁ with ⟨f', hr', hbal'⟩
      refine ⟨f', hr', fun x => ?_⟩
      rw [hbal' x, bal_flipEdge tail head hedge x]
      split_ifs <;> ring

end Helpers

end OMA.P_arxiv_2003_09162_R3_H1

open Finset OMA.S_arxiv_2003_09162 OMA.P_arxiv_2003_09162_R3_H1 in
theorem OMA.solution : OMA.R_arxiv_2003_09162_R3.H1 := by
  intro V E _ _ _ tail head
  classical
  constructor
  · rintro ⟨z, hrange, hcons⟩
    let o : E → Bool := fun e => decide ((z e : ZMod 3) = 1)
    refine ⟨o, fun c => ?_⟩
    have hval : ∀ e : E, (if o e then (1 : ZMod 3) else -1) = (z e : ZMod 3) := by
      intro e
      have hcases := int_cases_of_abs (hrange e).1 (hrange e).2
      rcases hcases with h | h | h | h <;> simp [o, h] <;> decide
    simp_rw [hval]
    rw [sum_potential_eq tail head (fun e => (z e : ZMod 3)) c]
    refine Finset.sum_eq_zero fun v _ => ?_
    have hcv := hcons v
    have hcast : ((∑ e ∈ univ.filter (fun e => tail e = v), z e : ℤ) : ZMod 3) =
        ((∑ e ∈ univ.filter (fun e => head e = v), z e : ℤ) : ZMod 3) := by
      rw [hcv]
    push_cast at hcast
    rw [hcast, sub_self, mul_zero]
  · rintro ⟨o, ho⟩
    let f₀ : E → ℤ := fun e => if o e then 1 else -1
    have hf₀_valid : Valid tail head f₀ := by
      refine ⟨fun e => ?_, fun v => ?_⟩
      · cases hoe : o e <;> simp [f₀, hoe]
      · let pv : V → ZMod 3 := Pi.single v (1 : ZMod 3)
        have hv := ho pv
        rw [sum_potential_eq tail head (fun e => if o e then (1 : ZMod 3) else -1) pv] at hv
        have hsum : (∑ w : V, pv w *
            ((∑ e ∈ univ.filter (fun e => tail e = w), if o e then (1 : ZMod 3) else -1) -
             (∑ e ∈ univ.filter (fun e => head e = w), if o e then (1 : ZMod 3) else -1))) =
            (∑ e ∈ univ.filter (fun e => tail e = v), if o e then (1 : ZMod 3) else -1) -
            (∑ e ∈ univ.filter (fun e => head e = v), if o e then (1 : ZMod 3) else -1) := by
          rw [Finset.sum_eq_single v]
          · simp [pv]
          · intro w _ hne; simp [pv, Pi.single_eq_of_ne hne]
          · intro h; exact (h (Finset.mem_univ v)).elim
        rw [hsum] at hv
        have hcast : (bal tail head f₀ v : ZMod 3) = 0 := by
          have h1 : ∀ e : E, (f₀ e : ZMod 3) = if o e then (1 : ZMod 3) else -1 := fun e => by
            cases hoe : o e <;> simp [f₀, hoe]
          simp only [bal]
          push_cast
          simp_rw [h1]
          have : -((∑ e ∈ univ.filter (fun e => tail e = v), if o e then (1 : ZMod 3) else -1) -
              (∑ e ∈ univ.filter (fun e => head e = v), if o e then (1 : ZMod 3) else -1)) =
              (∑ e ∈ univ.filter (fun e => head e = v), if o e then (1 : ZMod 3) else -1) -
              (∑ e ∈ univ.filter (fun e => tail e = v), if o e then (1 : ZMod 3) else -1) := by ring
          rw [← this, hv, neg_zero]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (bal tail head f₀ v) 3).mp hcast
    have hex : ∃ m : ℕ, ∃ f : E → ℤ, Valid tail head f ∧ Phi tail head f = m :=
      ⟨Phi tail head f₀, f₀, hf₀_valid, rfl⟩
    let m := Nat.find hex
    rcases Nat.find_spec hex with ⟨f, hf_valid, hPhi_eq⟩
    have hmin : ∀ f' : E → ℤ, Valid tail head f' → m ≤ Phi tail head f' := fun f' hv' =>
      Nat.find_min' hex ⟨f', hv', rfl⟩
    have hall_zero : ∀ v : V, bal tail head f v = 0 := by
      by_contra hne
      push Not at hne
      have hex_pos : ∃ s : V, 0 < bal tail head f s := by
        by_contra hnp
        push Not at hnp
        have hzero : ∑ v : V, bal tail head f v = 0 := sum_bal_eq_zero tail head f
        have hle_zero : ∀ v ∈ (univ : Finset V), bal tail head f v ≤ 0 := fun v _ => hnp v
        have hnonneg : ∀ v ∈ (univ : Finset V), 0 ≤ -bal tail head f v := fun v hv => by linarith [hle_zero v hv]
        have hneg_sum : ∑ v ∈ (univ : Finset V), -bal tail head f v = 0 := by
          rw [Finset.sum_neg_distrib, hzero, neg_zero]
        rcases hne with ⟨v₀, hv₀⟩
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hneg_sum v₀ (Finset.mem_univ v₀)
        omega
      rcases hex_pos with ⟨s, hs_pos⟩
      have hs_ge : 3 ≤ bal tail head f s := by
        rcases hf_valid.2 s with ⟨k, hk⟩
        omega
      let R : Finset V := univ.filter (fun w => Relation.ReflTransGen (augStep tail head f) s w)
      have hsR : s ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ s, .refl⟩
      by_cases hneg : ∃ t ∈ R, bal tail head f t < 0
      · rcases hneg with ⟨t, htR, ht_neg⟩
        have ht_le : bal tail head f t ≤ -3 := by
          rcases hf_valid.2 t with ⟨k, hk⟩
          omega
        have hst : s ≠ t := by intro h; subst h; omega
        have hreach : Relation.ReflTransGen (augStep tail head f) s t := (Finset.mem_filter.mp htR).2
        rcases exists_augPath_of_reflTransGen tail head hreach with ⟨es0, hes0⟩
        rcases exists_nodup_augPath tail head hes0 with ⟨es, hnd, hes, _⟩
        rcases augment_along_nodup_path tail head hf_valid.1 hnd hes with ⟨f', hr', hbal'⟩
        have hv' : Valid tail head f' := by
          refine ⟨hr', fun x => ?_⟩
          rw [hbal' x]
          rcases hf_valid.2 x with ⟨k, hk⟩
          rw [hk]
          by_cases hxs : x = s <;> by_cases hxt : x = t
          · subst hxs; exact (hst hxt).elim
          · subst hxs; refine ⟨k - 1, ?_⟩; simp [hst]; ring
          · subst hxt; refine ⟨k + 1, ?_⟩; simp [Ne.symm hst]; ring
          · refine ⟨k, ?_⟩; simp [hxs, hxt]
        have hPhi_lt : Phi tail head f' < Phi tail head f := by
          have hterm : ∀ x : V, (bal tail head f' x).natAbs ≤ (bal tail head f x).natAbs := by
            intro x
            rw [hbal' x]
            by_cases hxs : x = s
            · subst hxs; simp [hst]; omega
            · by_cases hxt : x = t
              · subst hxt; simp [Ne.symm hst]; omega
              · simp [hxs, hxt]
          have hstrict : (bal tail head f' s).natAbs < (bal tail head f s).natAbs := by
            rw [hbal' s]; simp [hst]; omega
          exact Finset.sum_lt_sum (fun x _ => hterm x) ⟨s, Finset.mem_univ s, hstrict⟩
        have hle := hmin f' hv'
        omega
      · push Not at hneg
        have hsum_ge : 3 ≤ ∑ v ∈ R, bal tail head f v := by
          have h1 := Finset.single_le_sum (f := bal tail head f) (fun v hv => hneg v hv) hsR
          omega
        have hsum_le : ∑ v ∈ R, bal tail head f v ≤ 0 := by
          rw [sum_bal_subset tail head f R]
          refine Finset.sum_nonpos fun e _ => ?_
          by_cases hh : head e ∈ R <;> by_cases ht : tail e ∈ R
          · simp [hh, ht]
          · simp only [if_pos hh, if_neg ht, sub_zero]
            by_contra hpos
            push Not at hpos
            have hstep : augStep tail head f (head e) (tail e) := ⟨e, Or.inr ⟨rfl, rfl, hpos⟩⟩
            have hreach : Relation.ReflTransGen (augStep tail head f) s (tail e) :=
              Relation.ReflTransGen.tail (Finset.mem_filter.mp hh).2 hstep
            exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)
          · simp only [if_neg hh, if_pos ht, zero_sub, neg_nonpos]
            by_contra hlt
            push Not at hlt
            have hstep : augStep tail head f (tail e) (head e) := ⟨e, Or.inl ⟨rfl, rfl, hlt⟩⟩
            have hreach : Relation.ReflTransGen (augStep tail head f) s (head e) :=
              Relation.ReflTransGen.tail (Finset.mem_filter.mp ht).2 hstep
            exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)
          · simp [hh, ht]
        omega
    refine ⟨f, hf_valid.1, fun v => ?_⟩
    have hv := hall_zero v
    unfold bal at hv
    omega
