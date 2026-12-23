import OMAStatements.S_mo_476742
import Mathlib.SetTheory.Ordinal.Principal

open OMA.S_mo_476742 Ordinal Order

namespace OMA.P_mo_476742

theorem lt1 (x : Ordinal.{0}) : x < x + 1 := Order.lt_add_one_iff.2 le_rfl

theorem ss_ext {a b : SignSeq} (hl : a.len = b.len)
    (hv : ∀ ξ (h1 : ξ < a.len) (h2 : ξ < b.len), a.val ξ h1 = b.val ξ h2) : a = b := by
  cases a with
  | mk la va =>
    cases b with
    | mk lb vb =>
      simp only at hl
      subst hl
      congr
      funext ξ h
      exact hv ξ h h

theorem val_congr2 {a b : SignSeq} (e : a = b) {x y : Ordinal.{0}} (exy : x = y)
    (h1 : x < a.len) (h2 : y < b.len) : a.val x h1 = b.val y h2 := by
  subst e; subst exy; rfl

theorem trunc_of_le {α : Ordinal.{0}} {s : SignSeq} (h : s.len ≤ α) : trunc α s = s :=
  ss_ext (by simp [trunc, min_eq_right h]) (fun _ _ _ => rfl)

theorem append_val_left (a b : SignSeq) (ξ : Ordinal.{0}) (h : ξ < (append a b).len)
    (h' : ξ < a.len) : (append a b).val ξ h = a.val ξ h' := by
  show (if h : ξ < a.len then a.val ξ h
    else if h' : ξ - a.len < b.len then b.val (ξ - a.len) h' else false) = _
  rw [dif_pos h']

theorem append_val_right (a b : SignSeq) (ξ : Ordinal.{0}) (h : ξ < (append a b).len)
    (h' : ¬ ξ < a.len) (h'' : ξ - a.len < b.len) :
    (append a b).val ξ h = b.val (ξ - a.len) h'' := by
  show (if h : ξ < a.len then a.val ξ h
    else if h' : ξ - a.len < b.len then b.val (ξ - a.len) h' else false) = _
  rw [dif_neg h', dif_pos h'']

theorem cumLen_zero (f : Ordinal.{0} → SignSeq) : cumLen f 0 = 0 := by
  simp [cumLen]

theorem cumLen_add_one (f : Ordinal.{0} → SignSeq) (o : Ordinal.{0}) :
    cumLen f (o + 1) = cumLen f o + (f o).len := by
  simp only [cumLen, limitRecOn_add_one]

theorem cumLen_limit (f : Ordinal.{0} → SignSeq) {o : Ordinal.{0}} (h : IsSuccLimit o) :
    cumLen f o = ⨆ ι : Set.Iio o, cumLen f ι.1 := by
  unfold cumLen
  rw [limitRecOn_limit _ _ _ _ h]

theorem cumLen_mono (f : Ordinal.{0} → SignSeq) {a b : Ordinal.{0}} (hab : a ≤ b) :
    cumLen f a ≤ cumLen f b := by
  induction b using Ordinal.limitRecOn with
  | zero => rw [nonpos_iff_eq_zero.1 hab]
  | add_one b ih =>
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    · rw [cumLen_add_one]
      exact (ih (Order.lt_add_one_iff.1 h)).trans le_self_add
  | limit b hb ih =>
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    · rw [cumLen_limit f hb]
      exact Ordinal.le_iSup (fun ι : Set.Iio b => cumLen f ι.1) ⟨a, h⟩

theorem cumLen_le_mul (f : Ordinal.{0} → SignSeq) (B : Ordinal.{0}) (o : Ordinal.{0})
    (hB : ∀ ι < o, (f ι).len ≤ B) : cumLen f o ≤ B * o := by
  induction o using Ordinal.limitRecOn with
  | zero => simp [cumLen_zero]
  | add_one o ih =>
    rw [cumLen_add_one, ← Order.succ_eq_add_one, Ordinal.mul_succ]
    exact add_le_add (ih fun ι h => hB ι (h.trans (lt1 o))) (hB o (lt1 o))
  | limit o ho ih =>
    rw [cumLen_limit f ho]
    exact Ordinal.iSup_le fun ι =>
      (ih ι.1 ι.2 fun j hj => hB j (hj.trans ι.2)).trans (mul_le_mul_right ι.2.le B)

theorem le_cumLen (f : Ordinal.{0} → SignSeq) (o : Ordinal.{0})
    (h1 : ∀ ι < o, 1 ≤ (f ι).len) : o ≤ cumLen f o := by
  induction o using Ordinal.limitRecOn with
  | zero => exact zero_le
  | add_one o ih =>
    rw [cumLen_add_one]
    exact add_le_add (ih fun ι h => h1 ι (h.trans (lt1 o))) (h1 o (lt1 o))
  | limit o ho ih =>
    rw [cumLen_limit f ho]
    refine le_of_forall_lt fun c hc => ?_
    have hc1 : c + 1 < o := by rw [← Order.succ_eq_add_one]; exact ho.succ_lt hc
    have := ih (c + 1) hc1 (fun j hj => h1 j (hj.trans hc1))
    exact ((lt1 c).trans_le this).trans_le
      (Ordinal.le_iSup (fun ι : Set.Iio o => cumLen f ι.1) ⟨c + 1, hc1⟩)

theorem exists_block (f : Ordinal.{0} → SignSeq) {γ ξ : Ordinal.{0}} (h : ξ < cumLen f γ) :
    ∃ j < γ, cumLen f j ≤ ξ ∧ ξ < cumLen f (j + 1) := by
  have hS : γ ∈ {ι : Ordinal.{0} | ξ < cumLen f ι} := h
  have hm : sInf {ι : Ordinal.{0} | ξ < cumLen f ι} ∈ {ι : Ordinal.{0} | ξ < cumLen f ι} :=
    csInf_mem ⟨γ, hS⟩
  have hmγ : sInf {ι : Ordinal.{0} | ξ < cumLen f ι} ≤ γ := csInf_le' hS
  have hmin : ∀ ι < sInf {ι : Ordinal.{0} | ξ < cumLen f ι}, cumLen f ι ≤ ξ :=
    fun ι hι => by
      have := notMem_of_lt_csInf' hι
      exact not_lt.1 this
  generalize sInf {ι : Ordinal.{0} | ξ < cumLen f ι} = m at hm hmγ hmin
  have hm' : ξ < cumLen f m := hm
  rcases zero_or_succ_or_isSuccLimit m with h0 | ⟨j, hj⟩ | hl
  · rw [h0, cumLen_zero] at hm'
    exact absurd hm' (not_lt.2 zero_le)
  · rw [Order.succ_eq_add_one] at hj
    subst hj
    exact ⟨j, (lt1 j).trans_le hmγ, hmin j (lt1 j), hm'⟩
  · rw [cumLen_limit f hl, Ordinal.lt_iSup_iff] at hm'
    obtain ⟨ι, hι⟩ := hm'
    exact absurd hι (not_lt.2 (hmin ι.1 ι.2))

theorem blockIdx_eq (f : Ordinal.{0} → SignSeq) {ξ j : Ordinal.{0}} (h1 : cumLen f j ≤ ξ)
    (h2 : ξ < cumLen f (j + 1)) : blockIdx f ξ = j := by
  have hj : j ∈ {ι : Ordinal.{0} | ξ < cumLen f (Order.succ ι)} := by
    show ξ < cumLen f (Order.succ j); rw [Order.succ_eq_add_one]; exact h2
  unfold blockIdx
  apply le_antisymm (csInf_le' hj)
  apply le_csInf ⟨j, hj⟩
  intro b hb
  have hb' : ξ < cumLen f (Order.succ b) := hb
  by_contra hlt
  push Not at hlt
  have : cumLen f (Order.succ b) ≤ cumLen f j := cumLen_mono f (Order.succ_le_of_lt hlt)
  exact lt_irrefl _ ((hb'.trans_le this).trans_le h1)

theorem concat_val_of_block (γ : Ordinal.{0}) (f : Ordinal.{0} → SignSeq) {ξ j : Ordinal.{0}}
    (h1 : cumLen f j ≤ ξ) (h2 : ξ < cumLen f (j + 1)) (h : ξ < (concatFamily γ f).len)
    (h' : ξ - cumLen f j < (f j).len) :
    (concatFamily γ f).val ξ h = (f j).val (ξ - cumLen f j) h' := by
  have hb := blockIdx_eq f h1 h2
  have key : ∀ k, k = j → (if h' : ξ - cumLen f k < (f k).len then (f k).val (ξ - cumLen f k) h'
      else false) = (f j).val (ξ - cumLen f j) h' := by
    intro k hk; subst hk; rw [dif_pos h']
  exact key _ hb

theorem cumLen_congr (f g : Ordinal.{0} → SignSeq) (o : Ordinal.{0})
    (hfg : ∀ ι < o, f ι = g ι) : ∀ ι ≤ o, cumLen f ι = cumLen g ι := by
  intro ι hι
  induction ι using Ordinal.limitRecOn with
  | zero => simp [cumLen_zero]
  | add_one ι ih =>
    have h : ι < o := (lt1 ι).trans_le hι
    rw [cumLen_add_one, cumLen_add_one, ih h.le, hfg ι h]
  | limit ι hl ih =>
    rw [cumLen_limit f hl, cumLen_limit g hl]
    congr 1
    funext j
    exact ih j.1 j.2 (j.2.le.trans hι)

theorem in_block (f : Ordinal.{0} → SignSeq) {ξ j : Ordinal.{0}} (h1 : cumLen f j ≤ ξ)
    (h2 : ξ < cumLen f (j + 1)) : ξ - cumLen f j < (f j).len :=
  (add_lt_add_iff_left (cumLen f j)).1
    (by rw [Ordinal.add_sub_cancel_of_le h1, ← cumLen_add_one]; exact h2)

theorem concat_val_congr (f g : Ordinal.{0} → SignSeq) (o γ₁ γ₂ ζ : Ordinal.{0})
    (hfg : ∀ ι < o, f ι = g ι) (hζ : ζ < cumLen g o) (h1 : ζ < (concatFamily γ₁ f).len)
    (h2 : ζ < (concatFamily γ₂ g).len) :
    (concatFamily γ₁ f).val ζ h1 = (concatFamily γ₂ g).val ζ h2 := by
  obtain ⟨j, hj, hj1, hj2⟩ := exists_block g hζ
  have hc := cumLen_congr f g o hfg
  have e1 : cumLen f j = cumLen g j := hc j hj.le
  have e2 : cumLen f (j + 1) = cumLen g (j + 1) := hc (j + 1) (Order.add_one_le_of_lt hj)
  have hfj := hfg j hj
  have hj1' : cumLen f j ≤ ζ := by rw [e1]; exact hj1
  have hj2' : ζ < cumLen f (j + 1) := by rw [e2]; exact hj2
  rw [concat_val_of_block γ₁ f hj1' hj2' h1 (in_block f hj1' hj2'),
    concat_val_of_block γ₂ g hj1 hj2 h2 (in_block g hj1 hj2)]
  exact val_congr2 hfj (by rw [e1]) _ _

theorem posCount_zero (s : SignSeq) : posCount s 0 = 0 := by
  simp [posCount]

theorem posCount_add_one (s : SignSeq) (ζ : Ordinal.{0}) : posCount s (ζ + 1) =
    if h : ζ < s.len then (if s.val ζ h then posCount s ζ + 1 else posCount s ζ)
    else posCount s ζ := by
  simp only [posCount, limitRecOn_add_one]

theorem posCount_limit (s : SignSeq) {o : Ordinal.{0}} (h : IsSuccLimit o) :
    posCount s o = ⨆ ζ : Set.Iio o, posCount s ζ.1 := by
  unfold posCount
  rw [limitRecOn_limit _ _ _ _ h]

theorem posCount_le (s : SignSeq) (η : Ordinal.{0}) : posCount s η ≤ η := by
  induction η using Ordinal.limitRecOn with
  | zero => simp [posCount_zero]
  | add_one ζ ih =>
    rw [posCount_add_one]
    split_ifs
    · exact add_le_add ih le_rfl
    · exact ih.trans (lt1 ζ).le
    · exact ih.trans (lt1 ζ).le
  | limit o ho ih =>
    rw [posCount_limit s ho]
    exact Ordinal.iSup_le fun ζ => (ih ζ.1 ζ.2).trans ζ.2.le

theorem posCount_trunc (α : Ordinal.{0}) (s : SignSeq) (η : Ordinal.{0}) (hη : η ≤ α) :
    posCount (trunc α s) η = posCount s η := by
  induction η using Ordinal.limitRecOn with
  | zero => simp [posCount_zero]
  | add_one ζ ih =>
    have hζ : ζ < α := (lt1 ζ).trans_le hη
    rw [posCount_add_one, posCount_add_one, ih hζ.le]
    by_cases hs : ζ < s.len
    · have ht : ζ < (trunc α s).len := lt_min hζ hs
      rw [dif_pos ht, dif_pos hs]
      rfl
    · have ht : ¬ ζ < (trunc α s).len := fun h => hs (lt_of_lt_of_le h (min_le_right _ _))
      rw [dif_neg ht, dif_neg hs]
  | limit o ho ih =>
    rw [posCount_limit _ ho, posCount_limit _ ho]
    congr 1
    funext ζ
    exact ih ζ.1 ζ.2 (ζ.2.le.trans hη)

noncomputable def FB (sgn : Bool) (s : SignSeq) : Ordinal.{0} → SignSeq := fun η =>
  constSignSeq (Ordinal.omega0 ^ (posCount s η + 1))
    (if h : η < s.len then (if sgn then s.val η h else !(s.val η h)) else sgn)

noncomputable def FT (s tail : SignSeq) : Ordinal.{0} → SignSeq := fun k =>
  constSignSeq (Ordinal.omega0 ^ posCount s s.len)
    (if h : k < tail.len then tail.val k h else true)

theorem termSignSeq_len (sgn : Bool) (tail s : SignSeq) : (termSignSeq sgn tail s).len =
    1 + cumLen (FB sgn s) s.len + cumLen (FT s tail) tail.len := rfl

theorem FB_trunc (sgn : Bool) (α : Ordinal.{0}) (s : SignSeq) (η : Ordinal.{0}) (hη : η < α) :
    FB sgn s η = FB sgn (trunc α s) η := by
  simp only [FB]
  rw [posCount_trunc α s η hη.le]
  by_cases hs : η < s.len
  · have ht : η < (trunc α s).len := lt_min hη hs
    rw [dif_pos ht, dif_pos hs]
    rfl
  · have ht : ¬ η < (trunc α s).len := fun h => hs (lt_of_lt_of_le h (min_le_right _ _))
    rw [dif_neg ht, dif_neg hs]

theorem eps_facts {α : Ordinal.{0}} (hα : Ordinal.omega0 ^ α = α) :
    IsPrincipal (· + ·) α ∧ IsPrincipal (· * ·) α ∧ 1 < α ∧ IsSuccLimit α := by
  have hadd : IsPrincipal (· + ·) α := by rw [← hα]; exact isPrincipal_add_omega0_opow α
  have hmul : IsPrincipal (· * ·) α := by
    have := isPrincipal_mul_omega0_opow_opow α
    rwa [hα, hα] at this
  have h1 : 1 < α := by
    by_contra h
    push Not at h
    rcases Order.le_one_iff.1 h with h0 | h0
    · rw [h0, opow_zero] at hα; exact one_ne_zero hα
    · rw [h0, opow_one] at hα; exact one_lt_omega0.ne' hα
  exact ⟨hadd, hmul, h1, isSuccLimit_of_isPrincipal_add h1 hadd⟩

theorem part1 (α : Ordinal.{0}) (hα : Ordinal.omega0 ^ α = α) (sgn : Bool) (tail s : SignSeq)
    (htail : tail.len ≤ Ordinal.omega0) :
    (s.len < α →
      (termSignSeq sgn tail s).len < α ∧
      trunc α (termSignSeq sgn tail s) = termSignSeq sgn tail s) ∧
    (α ≤ s.len →
      α ≤ (termSignSeq sgn tail s).len ∧
      trunc α (termSignSeq sgn tail s) = termSignSeq sgn emptySignSeq (trunc α s)) := by
  obtain ⟨hadd, hmul, h1, hlim⟩ := eps_facts hα
  have hωα : Ordinal.omega0 < α := by
    have : Ordinal.omega0 ^ (1 : Ordinal.{0}) < Ordinal.omega0 ^ α :=
      (opow_lt_opow_iff_right one_lt_omega0).2 h1
    rwa [opow_one, hα] at this
  have FB_pos : ∀ (s' : SignSeq) (η : Ordinal.{0}), 1 ≤ (FB sgn s' η).len := fun s' η =>
    Order.one_le_iff_ne_zero.2 (opow_pos _ omega0_pos).ne'
  have bodyBound : ∀ (s' : SignSeq) (o : Ordinal.{0}), o < α → cumLen (FB sgn s') o < α := by
    intro s' o ho
    have hB : Ordinal.omega0 ^ (o + 1) < α := by
      have ho1 : o + 1 < α := by rw [← Order.succ_eq_add_one]; exact hlim.succ_lt ho
      have := (opow_lt_opow_iff_right one_lt_omega0).2 ho1
      rwa [hα] at this
    refine lt_of_le_of_lt (cumLen_le_mul _ (Ordinal.omega0 ^ (o + 1)) o fun η hη => ?_)
      (hmul hB ho)
    exact opow_le_opow_right omega0_pos (add_le_add ((posCount_le s' η).trans hη.le) le_rfl)
  constructor
  · intro hs
    have hb := bodyBound s s.len hs
    have ht : cumLen (FT s tail) tail.len < α := by
      have hB : Ordinal.omega0 ^ posCount s s.len < α := by
        have := (opow_lt_opow_iff_right one_lt_omega0).2 ((posCount_le s s.len).trans_lt hs)
        rwa [hα] at this
      exact lt_of_le_of_lt (cumLen_le_mul _ _ tail.len fun _ _ => le_rfl)
        (hmul hB (htail.trans_lt hωα))
    have hlen : (termSignSeq sgn tail s).len < α := by
      rw [termSignSeq_len]; exact hadd (hadd h1 hb) ht
    exact ⟨hlen, trunc_of_le hlen.le⟩
  · intro hs
    have hge : α ≤ cumLen (FB sgn s) s.len := hs.trans (le_cumLen _ _ fun ι _ => FB_pos s ι)
    have hge1 : α ≤ 1 + cumLen (FB sgn s) s.len := hge.trans le_add_self
    have hT : α ≤ (termSignSeq sgn tail s).len := by
      rw [termSignSeq_len]; exact hge1.trans le_self_add
    refine ⟨hT, ?_⟩
    have htl : (trunc α s).len = α := min_eq_left hs
    have hbody' : cumLen (FB sgn (trunc α s)) α = α := by
      apply le_antisymm
      · rw [cumLen_limit _ hlim]
        exact Ordinal.iSup_le fun ι => (bodyBound _ ι.1 ι.2).le
      · exact le_cumLen _ _ fun ι _ => FB_pos _ ι
    have hfg : ∀ ι < α, FB sgn s ι = FB sgn (trunc α s) ι := fun ι hι => FB_trunc sgn α s ι hι
    apply ss_ext
    · rw [show (trunc α (termSignSeq sgn tail s)).len = min α (termSignSeq sgn tail s).len from rfl,
        min_eq_left hT, termSignSeq_len, htl, hbody', show emptySignSeq.len = 0 from rfl,
        cumLen_zero, add_zero, hadd.add_eq_right h1]
    · intro ξ hξ1 hξ2
      have hξα : ξ < α := lt_of_lt_of_le hξ1 (min_le_left _ _)
      have hTξ : ξ < (termSignSeq sgn tail s).len := lt_of_lt_of_le hξ1 (min_le_right _ _)
      have hlt : ξ < (append (constSignSeq 1 sgn) (omegaBody sgn s)).len := hξα.trans_le hge1
      have hlt' : ξ < (append (constSignSeq 1 sgn) (omegaBody sgn (trunc α s))).len := by
        show ξ < 1 + cumLen (FB sgn (trunc α s)) (trunc α s).len
        rw [htl, hbody', hadd.add_eq_right h1]; exact hξα
      have e1 : (termSignSeq sgn tail s).val ξ hTξ =
          (append (constSignSeq 1 sgn) (omegaBody sgn s)).val ξ hlt :=
        append_val_left (append (constSignSeq 1 sgn) (omegaBody sgn s)) (realTail s tail) ξ hTξ hlt
      have e2 : (termSignSeq sgn emptySignSeq (trunc α s)).val ξ hξ2 =
          (append (constSignSeq 1 sgn) (omegaBody sgn (trunc α s))).val ξ hlt' :=
        append_val_left (append (constSignSeq 1 sgn) (omegaBody sgn (trunc α s)))
          (realTail (trunc α s) emptySignSeq) ξ hξ2 hlt'
      refine (e1.trans ?_).trans e2.symm
      by_cases h0 : ξ < 1
      · rw [append_val_left _ _ ξ hlt h0, append_val_left _ _ ξ hlt' h0]
      · have hsub : ξ - 1 < α := lt_of_le_of_lt (Ordinal.sub_le_self _ _) hξα
        have hb1 : ξ - (constSignSeq 1 sgn).len < (omegaBody sgn s).len :=
          lt_of_lt_of_le hsub hge
        have hb2 : ξ - (constSignSeq 1 sgn).len < (omegaBody sgn (trunc α s)).len := by
          show ξ - 1 < cumLen (FB sgn (trunc α s)) (trunc α s).len
          rw [htl, hbody']; exact hsub
        rw [append_val_right _ _ ξ hlt h0 hb1, append_val_right _ _ ξ hlt' h0 hb2]
        exact concat_val_congr (FB sgn s) (FB sgn (trunc α s)) α s.len (trunc α s).len (ξ - 1)
          hfg (by rw [hbody']; exact hsub) _ _

end OMA.P_mo_476742

open OMA.P_mo_476742
theorem OMA.solution : type_of% @OMA.S_mo_476742.main := by
  intro α hα
  obtain ⟨hadd, _, _, _⟩ := eps_facts hα
  refine ⟨fun sgn tail s htail => part1 α hα sgn tail s htail, ?_⟩
  intro γ sgn tail s htail terms X
  refine ⟨fun h => trunc_of_le h, fun hX => ?_⟩
  obtain ⟨β, hβγ, hβ1, hβ2⟩ := exists_block terms (show α < cumLen terms γ from hX)
  have hβ2' : α < cumLen terms (Order.succ β) := by rw [Order.succ_eq_add_one]; exact hβ2
  refine ⟨β, ⟨hβγ, hβ1, hβ2', ?_, ?_⟩, ?_⟩
  · intro heq
    apply ss_ext
    · show min α X.len = cumLen terms β
      rw [min_eq_left hX.le, heq]
    · intro ξ _ _
      rfl
  · intro hlt
    have hp := part1 α hα (sgn β) (tail β) (s β) (htail β hβγ)
    have hsβ : α ≤ (s β).len := by
      by_contra hcon
      push Not at hcon
      have h4 := (hp.1 hcon).1
      have h3 : cumLen terms (β + 1) < α := by
        rw [cumLen_add_one]; exact hadd hlt h4
      exact lt_asymm h3 hβ2
    obtain ⟨hTα, hTeq⟩ := hp.2 hsβ
    refine ⟨hsβ, ?_⟩
    have hT'len : (termSignSeq (sgn β) emptySignSeq (trunc α (s β))).len = α := by
      rw [← hTeq]; exact min_eq_left hTα
    apply ss_ext
    · show min α X.len = cumLen terms β + (termSignSeq (sgn β) emptySignSeq (trunc α (s β))).len
      rw [min_eq_left hX.le, hT'len, hadd.add_eq_right hlt]
    · intro ξ hξ1 hξ2
      have hξα : ξ < α := lt_of_lt_of_le hξ1 (min_le_left _ _)
      by_cases hc : ξ < (concatFamily β terms).len
      · rw [append_val_left _ _ ξ hξ2 hc]
        rfl
      · have hle : cumLen terms β ≤ ξ := not_lt.1 hc
        have hlt2 : ξ - (concatFamily β terms).len <
            (termSignSeq (sgn β) emptySignSeq (trunc α (s β))).len := by
          rw [hT'len]; exact lt_of_le_of_lt (Ordinal.sub_le_self _ _) hξα
        rw [append_val_right _ _ ξ hξ2 hc hlt2]
        have hin := in_block terms hle (hξα.trans hβ2)
        have := concat_val_of_block γ terms hle (hξα.trans hβ2)
          (lt_of_lt_of_le hξ1 (min_le_right _ _)) hin
        refine Eq.trans this ?_
        have hin2 : ξ - cumLen terms β < (trunc α (termSignSeq (sgn β) (tail β) (s β))).len :=
          lt_min (lt_of_le_of_lt (Ordinal.sub_le_self _ _) hξα) hin
        exact val_congr2 hTeq rfl hin2 hlt2
  · rintro β' ⟨_, hβ'1, hβ'2, -, -⟩
    rw [Order.succ_eq_add_one] at hβ'2
    rcases lt_trichotomy β' β with h | h | h
    · exfalso
      have := cumLen_mono terms (Order.add_one_le_of_lt h)
      exact absurd (hβ'2.trans_le this) (not_lt.2 hβ1)
    · exact h
    · exfalso
      have := cumLen_mono terms (Order.add_one_le_of_lt h)
      exact absurd (hβ2.trans_le this) (not_lt.2 hβ'1)
