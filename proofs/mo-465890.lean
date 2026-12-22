import OMAStatements.S_mo_465890
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_465890.Pf

open OMA.S_mo_465890

def Kc {A : Type*} [PartialOrder A] (w : A → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ ∀ x y, 0 < w x → 0 < w y → x ≤ y ∨ y ≤ x

theorem top_chain {P : Type*} [PartialOrder P] (S : Finset (DerivedPoset P)) (hS : S.Nonempty)
    (hcmp : ∀ c ∈ S, ∀ c' ∈ S, c ≤ c' ∨ c' ≤ c) : ∃ t ∈ S, ∀ c ∈ S, c ≤ t := by
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image S (fun c => c.1.card) hS
  refine ⟨t, ht, fun c hc => ?_⟩
  rcases hcmp c hc t ht with h | h
  · exact h
  · have h1 : t.1 ⊆ c.1 := h
    have h2 : t.1 = c.1 := Finset.eq_of_subset_of_card_le h1 (hmax c hc)
    have : t = c := Subtype.ext h2
    rw [this]

section

variable {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableLE P]

noncomputable def bary (v : DerivedPoset P → ℝ) (y : P) : ℝ :=
  ∑ c : DerivedPoset P, v c * (if y ∈ c.1 then 1 / (c.1.card : ℝ) else 0)

theorem card_pos' (c : DerivedPoset P) : (0 : ℝ) < (c.1.card : ℝ) := by
  have := c.2.1.card_pos; exact_mod_cast this

theorem bary_sum (v : DerivedPoset P → ℝ) : ∑ y, bary v y = ∑ c, v c := by
  unfold bary
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.mul_sum, Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  have := card_pos' c
  field_simp

theorem bary_ge (v : DerivedPoset P → ℝ) (hv : ∀ c, 0 ≤ v c) (c : DerivedPoset P) (y : P)
    (hy : y ∈ c.1) : v c / (c.1.card : ℝ) ≤ bary v y := by
  unfold bary
  have h := Finset.single_le_sum (f := fun c : DerivedPoset P =>
    v c * (if y ∈ c.1 then 1 / (c.1.card : ℝ) else 0))
    (fun c' _ => by
      have := hv c'
      split_ifs
      · have := card_pos' c'; positivity
      · simp) (Finset.mem_univ c)
  simp only [if_pos hy] at h
  rw [div_eq_mul_one_div]; exact h

theorem bary_nonneg (v : DerivedPoset P → ℝ) (hv : ∀ c, 0 ≤ v c) (y : P) : 0 ≤ bary v y := by
  unfold bary
  apply Finset.sum_nonneg
  intro c _
  have := hv c
  split_ifs
  · have := card_pos' c; positivity
  · simp

theorem bary_pos (v : DerivedPoset P → ℝ) (hv : ∀ c, 0 ≤ v c) (y : P) :
    0 < bary v y ↔ ∃ c, 0 < v c ∧ y ∈ c.1 := by
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    have : bary v y = 0 := by
      unfold bary
      apply Finset.sum_eq_zero
      intro c _
      by_cases hy : y ∈ c.1
      · have hc0 : v c = 0 := le_antisymm (not_lt.1 (fun h4 => absurd hy (hn c h4))) (hv c)
        rw [hc0, zero_mul]
      · simp [hy]
    linarith
  · rintro ⟨c, hc, hy⟩
    have := bary_ge v hv c y hy
    have := card_pos' c
    have : 0 < v c / (c.1.card : ℝ) := by positivity
    linarith

theorem bary_add_single (v : DerivedPoset P → ℝ) (C : DerivedPoset P) (t : ℝ) (y : P) :
    bary (fun c => v c + if c = C then t else 0) y =
      bary v y + if y ∈ C.1 then t / (C.1.card : ℝ) else 0 := by
  unfold bary
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  congr 1
  split_ifs <;> ring

theorem bary_zero : bary (P := P) (fun _ => 0) = fun _ => 0 := by
  funext y; simp [bary]

end

end OMA.S_mo_465890.Pf
namespace OMA.S_mo_465890.Pf

open OMA.S_mo_465890

section

variable {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableLE P]

noncomputable def suppF (w : P → ℝ) : Finset P := Finset.univ.filter (fun x => 0 < w x)

theorem mem_suppF (w : P → ℝ) (x : P) : x ∈ suppF w ↔ 0 < w x := by simp [suppF]

noncomputable def topD (w : P → ℝ) (hw : Kc w) (hne : (suppF w).Nonempty) : DerivedPoset P :=
  ⟨suppF w, hne, fun x hx y hy => hw.2 x y ((mem_suppF w x).1 hx) ((mem_suppF w y).1 hy)⟩

noncomputable def lowW (w : P → ℝ) (hne : (suppF w).Nonempty) (y : P) : ℝ :=
  w y + if y ∈ suppF w then -((suppF w).inf' hne w) else 0

theorem m_pos (w : P → ℝ) (hne : (suppF w).Nonempty) : 0 < (suppF w).inf' hne w := by
  obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_inf' hne w
  rw [he]; exact (mem_suppF w y).1 hy

theorem lowW_K (w : P → ℝ) (hw : Kc w) (hne : (suppF w).Nonempty) :
    Kc (lowW w hne) ∧ (suppF (lowW w hne)).card < (suppF w).card := by
  have hsub : ∀ x, 0 < lowW w hne x → x ∈ suppF w := by
    intro x hx
    by_contra hn
    unfold lowW at hx; rw [if_neg hn] at hx
    exact hn ((mem_suppF w x).2 (by linarith))
  refine ⟨⟨fun x => ?_, fun x y hx hy => hw.2 x y ((mem_suppF w x).1 (hsub x hx))
    ((mem_suppF w y).1 (hsub y hy))⟩, ?_⟩
  · unfold lowW
    split_ifs with h
    · have := Finset.inf'_le w h; linarith
    · simpa using hw.1 x
  · apply Finset.card_lt_card
    obtain ⟨y0, hy0, he⟩ := Finset.exists_mem_eq_inf' hne w
    rw [Finset.ssubset_iff_of_subset (fun x hx => hsub x ((mem_suppF _ x).1 hx))]
    refine ⟨y0, hy0, ?_⟩
    rw [mem_suppF]; unfold lowW; rw [if_pos hy0, ← he]; simp

theorem supp_empty_zero (w : P → ℝ) (hw : Kc w) (h : ¬ (suppF w).Nonempty) : w = fun _ => 0 := by
  funext x
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have : x ∉ suppF w := by rw [h]; simp
  rw [mem_suppF] at this
  exact le_antisymm (not_lt.1 this) (hw.1 x)

theorem bary_surj : ∀ (n : ℕ) (w : P → ℝ), Kc w → (suppF w).card ≤ n →
    ∃ v : DerivedPoset P → ℝ, Kc v ∧ bary v = w := by
  intro n
  induction n with
  | zero =>
    intro w hw hc
    have : ¬ (suppF w).Nonempty := by
      rw [Finset.not_nonempty_iff_eq_empty]; exact Finset.card_eq_zero.1 (by omega)
    refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun x _ h => absurd h (lt_irrefl 0)⟩, ?_⟩
    rw [bary_zero, supp_empty_zero w hw this]
  | succ n ih =>
    intro w hw hc
    by_cases hne : (suppF w).Nonempty
    · obtain ⟨hK, hlt⟩ := lowW_K w hw hne
      obtain ⟨v', hv', hb⟩ := ih (lowW w hne) hK (by omega)
      set Cd := topD w hw hne
      set m := (suppF w).inf' hne w
      have hm := m_pos w hne
      have hCc := card_pos' Cd
      refine ⟨fun c => v' c + if c = Cd then m * (Cd.1.card : ℝ) else 0, ⟨?_, ?_⟩, ?_⟩
      · intro c
        have := hv'.1 c
        show 0 ≤ v' c + _
        split_ifs
        · positivity
        · simpa using this
      · have hle : ∀ c, 0 < v' c → c ≤ Cd := by
          intro c hc y hy
          have h1 := (bary_pos v' hv'.1 y).2 ⟨c, hc, hy⟩
          rw [hb] at h1
          by_contra hn
          have hn' : y ∉ suppF w := hn
          unfold lowW at h1; rw [if_neg hn'] at h1
          exact hn' ((mem_suppF w y).2 (by linarith))
        have hpos : ∀ c, 0 < v' c + (if c = Cd then m * (Cd.1.card : ℝ) else 0) →
            c = Cd ∨ 0 < v' c := by
          intro c hc
          by_cases h : c = Cd
          · exact Or.inl h
          · rw [if_neg h] at hc; exact Or.inr (by linarith)
        intro x y hx hy
        rcases hpos x hx with h1 | h1 <;> rcases hpos y hy with h2 | h2
        · left; rw [h1, h2]
        · right; rw [h1]; exact hle y h2
        · left; rw [h2]; exact hle x h1
        · exact hv'.2 x y h1 h2
      · funext y
        rw [bary_add_single, hb]
        unfold lowW
        have : y ∈ Cd.1 ↔ y ∈ suppF w := Iff.rfl
        by_cases hy : y ∈ suppF w
        · rw [if_pos hy, if_pos (show y ∈ Cd.1 from hy), mul_div_assoc, div_self hCc.ne', mul_one]
          show w y + -m + m = w y
          ring
        · rw [if_neg hy, if_neg (show y ∉ Cd.1 from hy)]; ring
    · refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun x _ h => absurd h (lt_irrefl 0)⟩, ?_⟩
      rw [bary_zero, supp_empty_zero w hw hne]

end

end OMA.S_mo_465890.Pf
namespace OMA.S_mo_465890.Pf

open OMA.S_mo_465890

section

variable {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableLE P]

theorem top_val (w : P → ℝ) (hw : Kc w) (hne : (suppF w).Nonempty) (v : DerivedPoset P → ℝ)
    (hv : Kc v) (hb : bary v = w) :
    v (topD w hw hne) = (suppF w).inf' hne w * ((topD w hw hne).1.card : ℝ) := by
  set Cd := topD w hw hne with hCd
  set m := (suppF w).inf' hne w with hm
  have hCc := card_pos' Cd
  have hsubC : ∀ c, 0 < v c → c ≤ Cd := by
    intro c hc y hy
    show y ∈ suppF w
    rw [mem_suppF, ← hb]; exact (bary_pos v hv.1 y).2 ⟨c, hc, hy⟩
  set S := Finset.univ.filter (fun c : DerivedPoset P => 0 < v c) with hSdef
  have memS : ∀ c, c ∈ S ↔ 0 < v c := by intro c; simp [S]
  have hcmp : ∀ c ∈ S, ∀ c' ∈ S, c ≤ c' ∨ c' ≤ c := by
    intro c hc c' hc'; exact hv.2 c c' ((memS c).1 hc) ((memS c').1 hc')
  have hS : S.Nonempty := by
    obtain ⟨y0, hy0⟩ := hne
    have h0 : 0 < bary v y0 := by rw [hb]; exact (mem_suppF w y0).1 hy0
    obtain ⟨c, hc, _⟩ := (bary_pos v hv.1 y0).1 h0
    exact ⟨c, (memS c).2 hc⟩
  obtain ⟨t, ht, htop⟩ := top_chain S hS hcmp
  have htC : t = Cd := by
    apply le_antisymm (hsubC t ((memS t).1 ht))
    intro y hy
    have h0 : 0 < bary v y := by rw [hb]; exact (mem_suppF w y).1 hy
    obtain ⟨c, hc, hyc⟩ := (bary_pos v hv.1 y).1 h0
    exact htop c ((memS c).2 hc) hyc
  have h1 : v Cd / (Cd.1.card : ℝ) ≤ m := by
    apply Finset.le_inf'
    intro y hy
    have := bary_ge v hv.1 Cd y hy
    rw [hb] at this; exact this
  have hwit : ∃ y ∈ Cd.1, ∀ c, c ≠ Cd → 0 < v c → y ∉ c.1 := by
    by_cases hS' : (S.erase Cd).Nonempty
    · have hcmp' : ∀ c ∈ S.erase Cd, ∀ c' ∈ S.erase Cd, c ≤ c' ∨ c' ≤ c :=
        fun c hc c' hc' => hcmp c (Finset.mem_of_mem_erase hc) c' (Finset.mem_of_mem_erase hc')
      obtain ⟨t2, ht2, htop2⟩ := top_chain (S.erase Cd) hS' hcmp'
      have ht2le : t2.1 ⊆ Cd.1 := hsubC t2 ((memS t2).1 (Finset.mem_of_mem_erase ht2))
      have ht2ne : t2 ≠ Cd := Finset.ne_of_mem_erase ht2
      have hss : t2.1 ⊂ Cd.1 :=
        Finset.ssubset_iff_subset_ne.2 ⟨ht2le, fun h => ht2ne (Subtype.ext h)⟩
      obtain ⟨y, hyC, hyt⟩ := Finset.exists_of_ssubset hss
      exact ⟨y, hyC, fun c hc hpos hy =>
        hyt (htop2 c (Finset.mem_erase.2 ⟨hc, (memS c).2 hpos⟩) hy)⟩
    · obtain ⟨y, hy⟩ := Cd.2.1
      exact ⟨y, hy, fun c hc hpos _ => hS' ⟨c, Finset.mem_erase.2 ⟨hc, (memS c).2 hpos⟩⟩⟩
  obtain ⟨y, hyC, hy⟩ := hwit
  have h2 : bary v y = v Cd / (Cd.1.card : ℝ) := by
    unfold bary
    rw [Finset.sum_eq_single Cd]
    · rw [if_pos hyC]; ring
    · intro c _ hc
      by_cases hpos : 0 < v c
      · rw [if_neg (hy c hc hpos)]; ring
      · have : v c = 0 := le_antisymm (not_lt.1 hpos) (hv.1 c)
        rw [this, zero_mul]
    · intro h; exact absurd (Finset.mem_univ Cd) h
  have h3 : m ≤ bary v y := by rw [hb]; exact Finset.inf'_le w hyC
  rw [h2] at h3
  have h4 : v Cd / (Cd.1.card : ℝ) = m := le_antisymm h1 h3
  rw [← h4]; field_simp

theorem lowV (w : P → ℝ) (hw : Kc w) (hne : (suppF w).Nonempty) (v : DerivedPoset P → ℝ)
    (hv : Kc v) (hb : bary v = w) :
    Kc (fun c => v c + if c = topD w hw hne then
      -((suppF w).inf' hne w * ((topD w hw hne).1.card : ℝ)) else 0) ∧
    bary (fun c => v c + if c = topD w hw hne then
      -((suppF w).inf' hne w * ((topD w hw hne).1.card : ℝ)) else 0) = lowW w hne := by
  have ht := top_val w hw hne v hv hb
  have hCc := card_pos' (topD w hw hne)
  have hpos : ∀ c, 0 < v c + (if c = topD w hw hne then
      -((suppF w).inf' hne w * ((topD w hw hne).1.card : ℝ)) else 0) → 0 < v c := by
    intro c hc
    by_cases h : c = topD w hw hne
    · rw [if_pos h, h, ht] at hc; simp at hc
    · rw [if_neg h] at hc; simpa using hc
  refine ⟨⟨fun c => ?_, fun x y hx hy => hv.2 x y (hpos x hx) (hpos y hy)⟩, ?_⟩
  · show 0 ≤ v c + _
    by_cases h : c = topD w hw hne
    · rw [if_pos h, h, ht]; simp
    · rw [if_neg h]; simpa using hv.1 c
  · funext y
    rw [bary_add_single, hb]
    unfold lowW
    by_cases hy : y ∈ suppF w
    · rw [if_pos hy, if_pos (show y ∈ (topD w hw hne).1 from hy)]
      field_simp
    · rw [if_neg hy, if_neg (show y ∉ (topD w hw hne).1 from hy)]

theorem zero_of_bary_zero (v : DerivedPoset P → ℝ) (hv : Kc v) (w : P → ℝ) (hw : Kc w)
    (hne : ¬ (suppF w).Nonempty) (hb : bary v = w) : v = fun _ => 0 := by
  have hw0 := supp_empty_zero w hw hne
  funext c
  by_contra hc
  have hc' : 0 < v c := lt_of_le_of_ne (hv.1 c) (Ne.symm hc)
  obtain ⟨y, hy⟩ := c.2.1
  have := (bary_pos v hv.1 y).2 ⟨c, hc', hy⟩
  rw [hb, hw0] at this
  exact lt_irrefl 0 this

theorem bary_inj : ∀ (n : ℕ) (w : P → ℝ), Kc w → (suppF w).card ≤ n →
    ∀ v v' : DerivedPoset P → ℝ, Kc v → Kc v' → bary v = w → bary v' = w → v = v' := by
  intro n
  induction n with
  | zero =>
    intro w hw hc v v' hv hv' hb hb'
    have hne : ¬ (suppF w).Nonempty := by
      rw [Finset.not_nonempty_iff_eq_empty]; exact Finset.card_eq_zero.1 (by omega)
    rw [zero_of_bary_zero v hv w hw hne hb, zero_of_bary_zero v' hv' w hw hne hb']
  | succ n ih =>
    intro w hw hc v v' hv hv' hb hb'
    by_cases hne : (suppF w).Nonempty
    · obtain ⟨hK, hlt⟩ := lowW_K w hw hne
      obtain ⟨hu, hbu⟩ := lowV w hw hne v hv hb
      obtain ⟨hu', hbu'⟩ := lowV w hw hne v' hv' hb'
      have := ih (lowW w hne) hK (by omega) _ _ hu hu' hbu hbu'
      funext c
      have h := congrFun this c
      linarith
    · rw [zero_of_bary_zero v hv w hw hne hb, zero_of_bary_zero v' hv' w hw hne hb']

end

end OMA.S_mo_465890.Pf
namespace OMA.S_mo_465890.Pf

open OMA.S_mo_465890

theorem chain_max {A : Type*} [PartialOrder A] (s : Finset A) (hs : s.Nonempty)
    (hc : ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x) : ∃ m ∈ s, ∀ x ∈ s, x ≤ m := by
  obtain ⟨m, hm1, hm2⟩ := s.exists_maximal hs
  exact ⟨m, hm1, fun x hx => (hc x hx m hm1).elim id (fun h => hm2 hx h)⟩

theorem mem_geo {A : Type*} [Fintype A] [PartialOrder A] (v : A → ℝ) :
    v ∈ GeoReal A ↔ Kc v ∧ ∑ x, v x = 1 := by
  unfold GeoReal Kc
  simp only [Set.mem_setOf_eq]
  tauto

theorem geo_max {A : Type*} [Fintype A] [PartialOrder A] (v : GeoReal A) :
    ∃ m, 0 < v.1 m ∧ ∀ x, 0 < v.1 x → x ≤ m := by
  classical
  have hv := v.2
  rw [mem_geo] at hv
  have hne : (Finset.univ.filter (fun x => 0 < v.1 x)).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    have : ∀ x, v.1 x = 0 := by
      intro x
      have : x ∉ Finset.univ.filter (fun x => 0 < v.1 x) := by rw [hn]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
      exact le_antisymm this (hv.1.1 x)
    have h2 := hv.2
    simp [this] at h2
  obtain ⟨m, hm, hmax⟩ := chain_max _ hne (fun x hx y hy => hv.1.2 x y
    (by simpa using hx) (by simpa using hy))
  exact ⟨m, by simpa using hm, fun x hx => hmax x (by simpa using hx)⟩

theorem geo_compact (A : Type*) [Fintype A] [PartialOrder A] : IsCompact (GeoReal A) := by
  have hsub : GeoReal A ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro v hv x _
    obtain ⟨h0, h1, _⟩ := hv
    refine ⟨h0 x, ?_⟩
    rw [← h1]
    exact Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ x)
  have heq : GeoReal A = (⋂ x, {v : A → ℝ | 0 ≤ v x}) ∩ {v | ∑ x, v x = 1} ∩
      ⋂ x, ⋂ y, ({_v : A → ℝ | x ≤ y ∨ y ≤ x} ∪ ({v | v x ≤ 0} ∪ {v | v y ≤ 0})) := by
    ext v
    simp only [GeoReal, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union]
    have key : ∀ x y, (0 < v x → 0 < v y → (x ≤ y ∨ y ≤ x)) ↔
        ((x ≤ y ∨ y ≤ x) ∨ (v x ≤ 0 ∨ v y ≤ 0)) := by
      intro x y; rw [← not_lt, ← not_lt (a := 0)]; tauto
    simp only [key]
    tauto
  have hcl : IsClosed (GeoReal A) := by
    rw [heq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter (fun x => isClosed_le continuous_const (continuous_apply x))
    · exact isClosed_eq (continuous_finset_sum _ (fun x _ => continuous_apply x)) continuous_const
    · refine isClosed_iInter (fun x => isClosed_iInter (fun y => ?_))
      exact isClosed_const.union ((isClosed_le (continuous_apply x) continuous_const).union
        (isClosed_le (continuous_apply y) continuous_const))
  exact (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset hcl hsub

section

variable {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableLE P]

theorem bary_geo (v : GeoReal (DerivedPoset P)) : bary v.1 ∈ GeoReal P := by
  have hv := (mem_geo v.1).1 v.2
  rw [mem_geo]
  refine ⟨⟨bary_nonneg v.1 hv.1.1, fun x y hx hy => ?_⟩, by rw [bary_sum]; exact hv.2⟩
  obtain ⟨c, hc, hxc⟩ := (bary_pos v.1 hv.1.1 x).1 hx
  obtain ⟨c', hc', hyc⟩ := (bary_pos v.1 hv.1.1 y).1 hy
  rcases hv.1.2 c c' hc hc' with h | h
  · exact c'.2.2 x (h hxc) y hyc
  · exact c.2.2 x hxc y (h hyc)

noncomputable def baryMap (v : GeoReal (DerivedPoset P)) : GeoReal P := ⟨bary v.1, bary_geo v⟩

theorem baryMap_cont : Continuous (baryMap (P := P)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro y
  unfold bary
  exact continuous_finset_sum _ (fun c _ =>
    ((continuous_apply c).comp continuous_subtype_val).mul continuous_const)

theorem baryMap_bij : Function.Bijective (baryMap (P := P)) := by
  constructor
  · intro v1 v2 h
    have h' : bary v1.1 = bary v2.1 := congrArg Subtype.val h
    have hv1 := (mem_geo v1.1).1 v1.2
    have hv2 := (mem_geo v2.1).1 v2.2
    exact Subtype.ext (bary_inj _ (bary v1.1) ((mem_geo _).1 (bary_geo v1)).1 le_rfl v1.1 v2.1
      hv1.1 hv2.1 rfl h'.symm)
  · intro w
    have hw := (mem_geo w.1).1 w.2
    obtain ⟨v, hv, hb⟩ := bary_surj _ w.1 hw.1 le_rfl
    have hs : ∑ c, v c = 1 := by rw [← bary_sum, hb]; exact hw.2
    exact ⟨⟨v, (mem_geo v).2 ⟨hv, hs⟩⟩, Subtype.ext hb⟩

noncomputable def baryHomeo : GeoReal (DerivedPoset P) ≃ₜ GeoReal P :=
  haveI : CompactSpace (GeoReal (DerivedPoset P)) :=
    isCompact_iff_compactSpace.mp (geo_compact _)
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ baryMap_bij) baryMap_cont

theorem baryHomeo_apply (v : GeoReal (DerivedPoset P)) : (baryHomeo v).1 = bary v.1 := rfl

theorem part1 : (∃ π : DerivedPoset P → P, IsBarycentricMap π) ∧
    ∀ π : DerivedPoset P → P, IsBarycentricMap π → IsSubdivisionMap π := by
  constructor
  · have : ∀ c : DerivedPoset P, ∃ m ∈ c.1, ∀ x ∈ c.1, x ≤ m :=
      fun c => chain_max c.1 c.2.1 c.2.2
    choose π hπ1 hπ2 using this
    exact ⟨π, fun c => ⟨hπ1 c, hπ2 c⟩⟩
  · intro π hπ
    refine ⟨fun c c' hcc' => (hπ c').2 _ (hcc' (hπ c).1), baryHomeo, ?_⟩
    intro q v
    have hv := (mem_geo v.1).1 v.2
    rw [baryHomeo_apply]
    constructor
    · intro h y hy
      obtain ⟨c, hc, hyc⟩ := (bary_pos v.1 hv.1.1 y).1 hy
      exact ((hπ c).2 y hyc).trans (h c hc)
    · intro h c hc
      exact h _ ((bary_pos v.1 hv.1.1 _).2 ⟨c, hc, (hπ c).1⟩)

end

end OMA.S_mo_465890.Pf
namespace OMA.S_mo_465890.Pf

open OMA.S_mo_465890

section

variable {A : Type*} [Fintype A] [PartialOrder A] (s : A → Prop) [DecidablePred s]

def extZ (v : {a // s a} → ℝ) (x : A) : ℝ := if h : s x then v ⟨x, h⟩ else 0

theorem sum_sub (g : A → ℝ) (hg : ∀ x, g x ≠ 0 → s x) :
    ∑ x' : {a // s a}, g x'.1 = ∑ x, g x := by
  rw [← Finset.sum_subtype (Finset.univ.filter s) (by simp) g]
  exact Finset.sum_filter_of_ne (fun x _ h => hg x h)

theorem extZ_geo (v : GeoReal {a // s a}) : extZ s v.1 ∈ GeoReal A := by
  have hv := (mem_geo v.1).1 v.2
  rw [mem_geo]
  refine ⟨⟨fun x => ?_, fun x y hx hy => ?_⟩, ?_⟩
  · unfold extZ; split_ifs
    · exact hv.1.1 _
    · exact le_rfl
  · unfold extZ at hx hy
    split_ifs at hx hy with h1 h2
    · exact hv.1.2 ⟨x, h1⟩ ⟨y, h2⟩ hx hy
    · exact absurd hy (lt_irrefl 0)
    · exact absurd hx (lt_irrefl 0)
    · exact absurd hx (lt_irrefl 0)
  · rw [← sum_sub s (extZ s v.1)]
    · rw [← hv.2]
      apply Finset.sum_congr rfl
      intro x _
      simp [extZ, x.2]
    · intro x hx
      by_contra hn
      exact hx (by simp [extZ, hn])

theorem res_geo (v : GeoReal A) (hv : ∀ x, 0 < v.1 x → s x) :
    (fun x' : {a // s a} => v.1 x'.1) ∈ GeoReal {a // s a} := by
  have hv' := (mem_geo v.1).1 v.2
  rw [mem_geo]
  refine ⟨⟨fun x => hv'.1.1 _, fun x y hx hy => hv'.1.2 x.1 y.1 hx hy⟩, ?_⟩
  rw [sum_sub s v.1]
  · exact hv'.2
  · intro x hx
    exact hv x (lt_of_le_of_ne (hv'.1.1 x) (Ne.symm hx))

noncomputable def extE : GeoReal {a // s a} ≃ₜ {v : GeoReal A // ∀ x, 0 < v.1 x → s x} where
  toFun v := ⟨⟨extZ s v.1, extZ_geo s v⟩, fun x hx => by
    by_contra hn
    simp [extZ, hn] at hx⟩
  invFun v := ⟨fun x' => v.1.1 x'.1, res_geo s v.1 v.2⟩
  left_inv v := by
    apply Subtype.ext
    funext x'
    simp [extZ, x'.2]
  right_inv v := by
    apply Subtype.ext; apply Subtype.ext
    funext x
    simp only [extZ]
    split_ifs with h
    · rfl
    · have h0 := ((mem_geo v.1.1).1 v.1.2).1.1 x
      have : ¬ 0 < v.1.1 x := fun hp => h (v.2 x hp)
      linarith [not_lt.1 this]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    unfold extZ
    by_cases h : s x
    · simp only [dif_pos h]
      exact (continuous_apply _).comp continuous_subtype_val
    · simp only [dif_neg h]
      exact continuous_const
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)

end

section

variable {P Q : Type*} [Fintype P] [PartialOrder P] [Fintype Q] [PartialOrder Q]

noncomputable def resH (s : P → Prop) [DecidablePred s] (t : Q → Prop) [DecidablePred t]
    (h : GeoReal P ≃ₜ GeoReal Q)
    (hst : ∀ v : GeoReal P, (∀ x, 0 < v.1 x → s x) ↔ (∀ y, 0 < (h v).1 y → t y)) :
    GeoReal {a // s a} ≃ₜ GeoReal {b // t b} :=
  (extE s).trans ((h.subtype hst).trans (extE t).symm)

theorem resH_apply (s : P → Prop) [DecidablePred s] (t : Q → Prop) [DecidablePred t]
    (h : GeoReal P ≃ₜ GeoReal Q)
    (hst : ∀ v : GeoReal P, (∀ x, 0 < v.1 x → s x) ↔ (∀ y, 0 < (h v).1 y → t y))
    (v : GeoReal {a // s a}) (y : {b // t b}) :
    (resH s t h hst v).1 y = (h ⟨extZ s v.1, extZ_geo s v⟩).1 y.1 := rfl

theorem pullback_sub (f : P → Q) (U : Set Q) [DecidablePred (· ∈ U)]
    (h : GeoReal P ≃ₜ GeoReal Q) (hsd : IsSubdivisionHomeo f h)
    (hst : ∀ v : GeoReal P, (∀ x, 0 < v.1 x → f x ∈ U) ↔ (∀ y, 0 < (h v).1 y → y ∈ U)) :
    ∃ h' : GeoReal {a : P // f a ∈ U} ≃ₜ GeoReal {b : Q // b ∈ U},
      IsSubdivisionHomeo (PullbackMap f U) h' := by
  refine ⟨resH (fun a => f a ∈ U) (fun b => b ∈ U) h hst, ?_⟩
  intro q v'
  set v : GeoReal P := ⟨extZ (fun a => f a ∈ U) v'.1, extZ_geo _ v'⟩ with hvdef
  have hvs : ∀ x, 0 < v.1 x → f x ∈ U := by
    intro x hx
    by_contra hn
    simp [v, extZ, hn] at hx
  have e1 : (∀ x' : {a : P // f a ∈ U}, 0 < v'.1 x' → PullbackMap f U x' ≤ q) ↔
      (∀ x, 0 < v.1 x → f x ≤ q.1) := by
    constructor
    · intro hh x hx
      have hs := hvs x hx
      have : v.1 x = v'.1 ⟨x, hs⟩ := by simp [v, extZ, hs]
      rw [this] at hx
      exact hh ⟨x, hs⟩ hx
    · intro hh x' hx'
      have : v.1 x'.1 = v'.1 x' := by simp [v, extZ, x'.2]
      exact hh x'.1 (by rw [this]; exact hx')
  rw [e1, hsd q.1 v]
  constructor
  · intro hh y' hy'
    rw [resH_apply] at hy'
    exact hh y'.1 hy'
  · intro hh y hy
    have hyU := (hst v).1 hvs y hy
    exact hh ⟨y, hyU⟩ (by rw [resH_apply]; exact hy)

theorem part2 (f : P → Q) (U : Set Q) [DecidablePred (· ∈ U)] :
    IsSubdivisionMap f → IsOrderIdeal U → IsSubdivisionMap (PullbackMap f U) := by
  rintro ⟨hmono, h, hsd⟩ hU
  refine ⟨fun x y hxy => hmono hxy, ?_⟩
  apply pullback_sub f U h hsd
  intro v
  constructor
  · intro hv
    obtain ⟨m, hm, hmax⟩ := geo_max v
    have h1 := (hsd (f m) v).1 (fun x hx => hmono (hmax x hx))
    exact fun y hy => hU (h1 y hy) (hv m hm)
  · intro hv
    obtain ⟨m, hm, hmax⟩ := geo_max (h v)
    have h1 := (hsd m v).2 hmax
    exact fun x hx => hU (h1 x hx) (hv m hm)

theorem part3a (f : P → Q) (U : Set Q) [DecidablePred (· ∈ U)] (hmono : Monotone f) :
    ∀ h : GeoReal P ≃ₜ GeoReal Q,
      IsSubdivisionHomeo f h → RespectsSubcomplex f U h →
      IsSubdivisionMap (PullbackMap f U) := by
  intro h hsd hr
  exact ⟨fun x y hxy => hmono hxy, pullback_sub f U h hsd hr⟩

end

section

variable {A B : Type*} [Fintype A] [PartialOrder A] [Fintype B] [PartialOrder B]

theorem comp_geo (e : A ≃o B) (v : GeoReal B) : (fun x => v.1 (e x)) ∈ GeoReal A := by
  have hv := (mem_geo v.1).1 v.2
  rw [mem_geo]
  refine ⟨⟨fun x => hv.1.1 _, fun x y hx hy => ?_⟩, ?_⟩
  · rcases hv.1.2 _ _ hx hy with h | h
    · left; exact e.le_iff_le.1 h
    · right; exact e.le_iff_le.1 h
  · rw [← hv.2]; exact Equiv.sum_comp e.toEquiv v.1

noncomputable def isoHomeo (e : A ≃o B) : GeoReal A ≃ₜ GeoReal B where
  toFun v := ⟨fun y => v.1 (e.symm y), comp_geo e.symm v⟩
  invFun w := ⟨fun x => w.1 (e x), comp_geo e w⟩
  left_inv v := by apply Subtype.ext; funext x; simp
  right_inv w := by apply Subtype.ext; funext y; simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro y
    exact (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro y
    exact (continuous_apply _).comp continuous_subtype_val

end

theorem part3b {P Q : Type*} [Fintype P] [PartialOrder P] [Fintype Q] [PartialOrder Q]
    (f : P → Q) (U : Set Q) [DecidablePred (· ∈ U)] :
    (∃ e : {a : P // f a ∈ U} ≃o {b : Q // b ∈ U}, ∀ x, e x = PullbackMap f U x) →
      IsSubdivisionMap (PullbackMap f U) := by
  rintro ⟨e, he⟩
  refine ⟨fun x y hxy => by rw [← he, ← he]; exact e.monotone hxy, isoHomeo e, ?_⟩
  intro q v
  constructor
  · intro hh y hy
    have := hh (e.symm y) hy
    rw [← he, OrderIso.apply_symm_apply] at this
    exact this
  · intro hh x hx
    rw [← he]
    apply hh (e x)
    show 0 < v.1 (e.symm (e x))
    rw [OrderIso.symm_apply_apply]; exact hx

end OMA.S_mo_465890.Pf
namespace OMA.S_mo_465890.Pf

open OMA.S_mo_465890

theorem delta_geo {A : Type*} [Fintype A] [PartialOrder A] [DecidableEq A] (a : A) :
    (fun x => if x = a then (1 : ℝ) else 0) ∈ GeoReal A := by
  rw [mem_geo]
  refine ⟨⟨fun x => by show (0:ℝ) ≤ if x = a then 1 else 0; split_ifs <;> norm_num, fun x y hx hy => ?_⟩, by simp⟩
  have h1 : x = a := by by_contra h; simp [h] at hx
  have h2 : y = a := by by_contra h; simp [h] at hy
  left; rw [h1, h2]

abbrev Q2 := {s : Finset (Fin 2) // s.Nonempty}

def top2 : Q2 := ⟨Finset.univ, Finset.univ_nonempty⟩
def b02 : Q2 := ⟨{0}, Finset.singleton_nonempty 0⟩

theorem b02_le : b02 ≤ top2 := by
  show ({0} : Finset (Fin 2)) ⊆ Finset.univ
  exact Finset.subset_univ _

theorem b02_ne : b02 ≠ top2 := by
  intro h
  have : ({0} : Finset (Fin 2)) = Finset.univ := congrArg Subtype.val h
  have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by rw [this]; exact Finset.mem_univ _
  simp at h1

def c1 : DerivedPoset Q2 :=
  ⟨{top2}, Finset.singleton_nonempty _, by
    intro x hx y hy
    rw [Finset.mem_singleton] at hx hy
    left; rw [hx, hy]⟩

def c2 : DerivedPoset Q2 :=
  ⟨{b02, top2}, ⟨top2, by simp⟩, by
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · left; exact le_rfl
    · left; exact b02_le
    · right; exact b02_le
    · left; exact le_rfl⟩

theorem c1_ne_c2 : c1 ≠ c2 := by
  intro h
  have : ({top2} : Finset Q2) = {b02, top2} := congrArg Subtype.val h
  have h1 : b02 ∈ ({top2} : Finset Q2) := by rw [this]; simp
  rw [Finset.mem_singleton] at h1
  exact b02_ne h1

theorem part4 :
    ∃ π : DerivedPoset {s : Finset (Fin 2) // s.Nonempty} → {s : Finset (Fin 2) // s.Nonempty},
      IsBarycentricMap π ∧
      IsSubdivisionMap π ∧
      ¬ IsOrderIdeal ({q : {s : Finset (Fin 2) // s.Nonempty} | q.1 = Finset.univ}) ∧
      ¬ IsSubdivisionMap
          (PullbackMap π {q : {s : Finset (Fin 2) // s.Nonempty} | q.1 = Finset.univ}) := by
  obtain ⟨π, hπ⟩ := (part1 (P := Q2)).1
  refine ⟨π, hπ, (part1 (P := Q2)).2 π hπ, ?_, ?_⟩
  · intro hI
    have h := hI (x := b02) (y := top2) b02_le rfl
    exact b02_ne (Subtype.ext h)
  · rintro ⟨_, h, _⟩
    have hp1 : π c1 ∈ ({q : Q2 | q.1 = Finset.univ} : Set Q2) := by
      have := (hπ c1).1
      have h2 : π c1 = top2 := Finset.mem_singleton.1 this
      rw [h2]; rfl
    have hp2 : π c2 ∈ ({q : Q2 | q.1 = Finset.univ} : Set Q2) := by
      have := (hπ c2).2 top2 (by simp [c2])
      have h3 : Finset.univ ⊆ (π c2).1 := this
      exact Finset.univ_subset_iff.1 h3
    set a1 : {a : DerivedPoset Q2 // π a ∈ ({q : Q2 | q.1 = Finset.univ} : Set Q2)} := ⟨c1, hp1⟩
    set a2 : {a : DerivedPoset Q2 // π a ∈ ({q : Q2 | q.1 = Finset.univ} : Set Q2)} := ⟨c2, hp2⟩
    have hne : a1 ≠ a2 := fun h' => c1_ne_c2 (congrArg Subtype.val h')
    have hsub : ∀ v w : GeoReal {b : Q2 // b ∈ ({q : Q2 | q.1 = Finset.univ} : Set Q2)}, v = w := by
      have hss : ∀ t t' : {b : Q2 // b ∈ ({q : Q2 | q.1 = Finset.univ} : Set Q2)}, t = t' := by
        intro t t'
        apply Subtype.ext; apply Subtype.ext
        rw [t.2, t'.2]
      haveI : Subsingleton {b : Q2 // b ∈ ({q : Q2 | q.1 = Finset.univ} : Set Q2)} := ⟨hss⟩
      intro v w
      apply Subtype.ext
      funext t
      have hv := v.2.2.1
      have hw := w.2.2.1
      rw [Fintype.sum_subsingleton _ t] at hv hw
      rw [hv, hw]
    have heq := h.injective (hsub (h ⟨_, delta_geo a1⟩) (h ⟨_, delta_geo a2⟩))
    have := congrFun (congrArg Subtype.val heq) a1
    simp only [if_neg hne] at this
    norm_num at this

theorem sol : type_of% @OMA.S_mo_465890.main := by
  refine ⟨fun P _ _ _ _ => part1, fun P Q _ _ _ _ _ _ f U _ => part2 f U,
    fun P Q _ _ _ _ _ _ f U _ hmono => ⟨part3a f U hmono, part3b f U⟩, part4⟩

end OMA.S_mo_465890.Pf

theorem OMA.solution : type_of% @OMA.S_mo_465890.main := OMA.S_mo_465890.Pf.sol
