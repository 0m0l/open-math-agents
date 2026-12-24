import OMAStatements.S_mo_137214
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_137214.main := by
  intro V _ _ K hK f hfe a b hab v hv hfv huniq carrier F A B L
  classical
  have hcar : ∀ x : V → ℝ, x ∈ carrier ↔ (∀ u, 0 ≤ x u) ∧ (∑ u, x u = 1) ∧ ∃ σ ∈ K, ∀ u, 0 < x u → u ∈ σ := fun _ => Iff.rfl
  have hF : ∀ x, F x = ∑ u, x u * f u := fun _ => rfl
  have hFc : Continuous F := by
    show Continuous (fun x : V → ℝ => ∑ u, x u * f u)
    fun_prop
  have hsub : ∀ (c : ℝ) (x : V → ℝ), (∑ u, x u = 1) → ∑ u, x u * (f u - c) = F x - c := by
    intro c x h
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h, one_mul, hF]
  have hsupp : ∀ (x : V → ℝ), (∀ u, 0 ≤ x u) → ∀ σ : Finset V,
      ((∀ u, 0 < x u → u ∈ σ) ↔ ∀ u, u ∉ σ → x u = 0) := by
    intro x hx σ
    constructor
    · intro h u hu
      exact le_antisymm (not_lt.1 fun hc => hu (h u hc)) (hx u)
    · intro h u hu
      by_contra hc
      rw [h u hc] at hu
      exact lt_irrefl _ hu
  have hzc : ∀ σ : Finset V, IsClosed {x : V → ℝ | ∀ u, u ∉ σ → x u = 0} := by
    intro σ
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_eq (continuous_apply u) continuous_const
  have hcc : IsCompact carrier := by
    have h1 : carrier = stdSimplex ℝ V ∩ ⋃ σ ∈ K, {x : V → ℝ | ∀ u, u ∉ σ → x u = 0} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop, stdSimplex, hcar]
      constructor
      · rintro ⟨h0, h1, σ, hσ, h2⟩
        exact ⟨⟨h0, h1⟩, σ, hσ, (hsupp x h0 σ).1 h2⟩
      · rintro ⟨⟨h0, h1⟩, σ, hσ, h2⟩
        exact ⟨h0, h1, σ, hσ, (hsupp x h0 σ).2 h2⟩
    rw [h1]
    exact (isCompact_stdSimplex ℝ V).inter_right
      ((Set.toFinite (K : Set (Finset V))).isClosed_biUnion fun σ _ => hzc σ)
  have hAc : IsCompact A := hcc.inter_right (isClosed_eq hFc continuous_const)
  have hLc : IsCompact L := by
    have h1 : L = carrier ∩ ({y : V → ℝ | y v = 0} ∩ ({y : V → ℝ | ∀ u, ¬ f u < b → y u = 0} ∩
        ⋃ σ ∈ {σ : Finset V | insert v σ ∈ K}, {x : V → ℝ | ∀ u, u ∉ σ → x u = 0})) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
      constructor
      · rintro ⟨hc, h0, h2, σ, hσ, h3⟩
        refine ⟨hc, h0, ?_, σ, hσ, (hsupp y hc.1 σ).1 h3⟩
        intro u hu
        exact le_antisymm (not_lt.1 fun h => hu (h2 u h)) (hc.1 u)
      · rintro ⟨hc, h0, h2, σ, hσ, h3⟩
        refine ⟨hc, h0, ?_, σ, hσ, (hsupp y hc.1 σ).2 h3⟩
        intro u hu
        by_contra h
        rw [h2 u h] at hu
        exact lt_irrefl _ hu
    rw [h1]
    refine hcc.inter_right (IsClosed.inter (isClosed_eq (continuous_apply v) continuous_const) (IsClosed.inter ?_ ?_))
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_eq (continuous_apply u) continuous_const
    · exact (Set.toFinite _).isClosed_biUnion fun σ _ => hzc σ
  have hLF : ∀ y ∈ L, F y < a := by
    rintro y ⟨⟨h0, h1, _⟩, hyv, hlow, _⟩
    have : ∑ u, y u * (f u - a) < ∑ u : V, (0:ℝ) := by
      have hle : ∀ u, 0 < y u → f u - a < 0 := by
        intro u hu
        have hne : u ≠ v := by rintro rfl; rw [hyv] at hu; exact lt_irrefl _ hu
        rcases huniq u hne with h | h
        · linarith
        · exact absurd (hlow u hu) (not_lt.2 h.le)
      apply Finset.sum_lt_sum
      · intro u _
        rcases (h0 u).lt_or_eq with h | h
        · exact (mul_neg_of_pos_of_neg h (hle u h)).le
        · rw [← h, zero_mul]
      · by_contra hc
        push Not at hc
        have : ∑ u, y u = 0 := Finset.sum_eq_zero fun u _ => by
          rcases (h0 u).lt_or_eq with h | h
          · exact absurd (hc u (Finset.mem_univ _)) (not_le.2 (mul_neg_of_pos_of_neg h (hle u h)))
          · exact h.symm
        linarith
    rw [hsub a y h1, Finset.sum_const_zero] at this
    linarith
  let t0 : (V → ℝ) → ℝ := fun y => (a - F y) / (b - F y)
  have ht0 : ∀ y ∈ L, 0 < t0 y ∧ t0 y < 1 := by
    intro y hy
    have h1 := hLF y hy
    refine ⟨div_pos (by linarith) (by linarith), ?_⟩
    show (a - F y) / (b - F y) < 1
    rw [div_lt_one (by linarith)]; linarith
  have ht1 : ∀ y ∈ L, (b - a) / (b - F y) = 1 - t0 y := by
    intro y hy
    have h1 := hLF y hy
    have : b - F y ≠ 0 := by linarith
    simp only [t0]
    field_simp
    ring
  let δ : V → ℝ := fun u => if u = v then 1 else 0
  have hδs : ∑ u, δ u = 1 := by simp [δ]
  have hδF : F δ = b := by simp [hF, δ, hfv]
  let cmb : ℝ → (V → ℝ) → (V → ℝ) := fun t y u => t * δ u + (1 - t) * y u
  have hcs : ∀ t y, (∑ u, y u = 1) → ∑ u, cmb t y u = 1 := by
    intro t y h
    simp only [cmb, Finset.sum_add_distrib, ← Finset.mul_sum, h, hδs]
    ring
  have hcF : ∀ t y, F (cmb t y) = t * b + (1 - t) * F y := by
    intro t y
    rw [← hδF]
    simp only [hF, cmb, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hccar : ∀ t y, 0 ≤ t → t ≤ 1 → y ∈ L → cmb t y ∈ carrier := by
    intro t y h0 h1 hy
    obtain ⟨⟨hy0, hys, _⟩, _, _, σ, hσ, hs⟩ := hy
    refine ⟨fun u => ?_, hcs t y hys, insert v σ, hσ, fun u hu => ?_⟩
    · have : 0 ≤ δ u := by simp only [δ]; split_ifs <;> norm_num
      exact add_nonneg (mul_nonneg h0 this) (mul_nonneg (by linarith) (hy0 u))
    · rcases eq_or_ne u v with h | h
      · rw [h]; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        apply hs
        refine lt_of_le_of_ne (hy0 u) fun hc => ?_
        simp [cmb, δ, h, ← hc] at hu
  have hattA : ∀ y : L, cmb (t0 y.1) y.1 ∈ A := by
    intro y
    refine ⟨hccar _ _ (ht0 _ y.2).1.le (ht0 _ y.2).2.le y.2, ?_⟩
    rw [hcF, ← ht1 _ y.2]
    have h1 := hLF y.1 y.2
    have : b - F y.1 ≠ 0 := by linarith
    rw [ht1 _ y.2]
    simp only [t0]
    field_simp
    ring
  have ht0c : Continuous fun y : L => t0 y.1 := by
    refine Continuous.div (continuous_const.sub (hFc.comp continuous_subtype_val))
      (continuous_const.sub (hFc.comp continuous_subtype_val)) fun y => ?_
    have := hLF y.1 y.2
    show b - F y.1 ≠ 0
    linarith
  let att : L → A := fun y => ⟨cmb (t0 y.1) y.1, hattA y⟩
  have hattc : Continuous att := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun u => ?_
    exact (ht0c.mul continuous_const).add ((continuous_const.sub ht0c).mul ((continuous_apply u).comp continuous_subtype_val))
  refine ⟨att, hattc, ?_, ?_⟩
  · intro y u
    show t0 y.1 * δ u + (1 - t0 y.1) * y.1 u = _
    rw [ht1 _ y.2]
  intro I r
  have hδB : δ ∈ B := by
    refine ⟨⟨fun u => ?_, hδs, {v}, hv, fun u hu => ?_⟩, by rw [hδF]; exact hab.le, hδF.le⟩
    · simp only [δ]; split_ifs <;> norm_num
    · by_cases h : u = v
      · simp [h]
      · simp [δ, h] at hu
  have hAB : ∀ x ∈ A, x ∈ B := fun x hx => ⟨hx.1, hx.2.ge, hx.2.le.trans hab.le⟩
  have hcB : ∀ (y : L) (s : I), cmb s.1 (att y).1 ∈ B := by
    intro y s
    have hs0 := s.2.1
    have hs1 := s.2.2
    have h1 := ht0 _ y.2
    have e : cmb s.1 (att y).1 = cmb (s.1 + (1 - s.1) * t0 y.1) y.1 := by
      funext u; simp only [cmb, att]; ring
    have hF' : F (cmb s.1 (att y).1) = s.1 * b + (1 - s.1) * a := by
      rw [hcF, (att y).2.2]
    refine ⟨?_, ?_, ?_⟩
    · rw [e]
      refine hccar _ _ ?_ ?_ y.2
      · exact add_nonneg hs0 (mul_nonneg (by linarith) h1.1.le)
      · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 h1.2.le)]
    · rw [hF']; nlinarith [mul_nonneg hs0 (sub_nonneg.2 hab.le)]
    · rw [hF']; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hab.le)]
  let h0 : (A ⊕ (Unit ⊕ (L × I))) → B :=
    Sum.elim (fun x => ⟨x.1, hAB _ x.2⟩)
      (Sum.elim (fun _ => ⟨δ, hδB⟩) (fun p => ⟨cmb p.2.1 (att p.1).1, hcB p.1 p.2⟩))
  have h0r : ∀ p q, r p q → h0 p = h0 q := by
    rintro p q (⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩)
    · apply Subtype.ext; funext u; show (1:ℝ) * δ u + (1 - 1) * _ = δ u; ring
    · apply Subtype.ext; funext u; show (0:ℝ) * δ u + (1 - 0) * (att y).1 u = (att y).1 u; ring
  have h0c : Continuous h0 := by
    refine Continuous.sumElim (Continuous.subtype_mk continuous_subtype_val _)
      (Continuous.sumElim continuous_const (Continuous.subtype_mk ?_ _))
    refine continuous_pi fun u => ?_
    have hs : Continuous fun p : L × I => (p.2.1 : ℝ) := continuous_subtype_val.comp continuous_snd
    have ha : Continuous fun p : L × I => (att p.1).1 u :=
      (continuous_apply u).comp (continuous_subtype_val.comp (hattc.comp continuous_fst))
    exact (hs.mul continuous_const).add ((continuous_const.sub hs).mul ha)
  let h : Quot r → B := Quot.lift h0 h0r
  have hhc : Continuous h := continuous_quot_lift h0r h0c
  have hapex : ∀ y : L, ∀ s : I, s.1 = 1 → Quot.mk r (Sum.inr (Sum.inr (y, s))) = Quot.mk r (Sum.inr (Sum.inl ())) := by
    intro y s hs
    have : s = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext hs
    exact Quot.sound (Or.inl ⟨y, by rw [this], rfl⟩)
  have hAS : ∀ (x : A) (y : L) (s : I), x.1 = cmb s.1 (att y).1 →
      Quot.mk r (Sum.inl x) = Quot.mk r (Sum.inr (Sum.inr (y, s))) := by
    intro x y s e
    have hx := congrArg F e
    rw [x.2.2, hcF, (att y).2.2] at hx
    have hs : s.1 = 0 := by
      have : s.1 * (b - a) = 0 := by linear_combination -hx
      exact (mul_eq_zero.1 this).resolve_right (by linarith)
    have hs' : s = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hs
    have : x = att y := by
      apply Subtype.ext; rw [e, hs]; funext u; simp [cmb]
    rw [this, hs']
    refine (Quot.sound (r := r) ?_).symm
    exact Or.inr ⟨y, rfl, rfl⟩
  have hAd : ∀ x : A, x.1 ≠ δ := by
    intro x e
    have := congrArg F e
    rw [x.2.2, hδF] at this
    linarith
  have hco : ∀ (y : L) (s : I) (u : V), u ≠ v → cmb s.1 (att y).1 u = (1 - s.1) * (1 - t0 y.1) * y.1 u := by
    intro y s u hu
    simp only [cmb, att, δ, if_neg hu]; ring
  have hdS : ∀ (y : L) (s : I), δ = cmb s.1 (att y).1 → s.1 = 1 := by
    intro y s e
    have := congrArg F e
    rw [hδF, hcF, (att y).2.2] at this
    have : (1 - s.1) * (b - a) = 0 := by linear_combination this
    have := (mul_eq_zero.1 this).resolve_right (by linarith)
    linarith
  have hinj : Function.Injective h := by
    intro z1 z2
    induction z1 using Quot.ind with | mk p => ?_
    induction z2 using Quot.ind with | mk q => ?_
    intro e
    have e' : (h0 p).1 = (h0 q).1 := congrArg Subtype.val e
    rcases p with x | ⟨⟩ | ⟨y, s⟩ <;> rcases q with x' | ⟨⟩ | ⟨y', s'⟩
    · have : x = x' := Subtype.ext e'
      rw [this]
    · exact absurd e' (hAd x)
    · exact hAS x y' s' e'
    · exact absurd e'.symm (hAd x')
    · rfl
    · exact (hapex y' s' (hdS y' s' e')).symm
    · exact (hAS x' y s e'.symm).symm
    · exact hapex y s (hdS y s e'.symm)
    · change cmb s.1 (att y).1 = cmb s'.1 (att y').1 at e'
      have hsum : ∀ (y : L), ∑ u, y.1 u = 1 := fun y => y.2.1.2.1
      have hc : ∀ u, (1 - s.1) * (1 - t0 y.1) * y.1 u = (1 - s'.1) * (1 - t0 y'.1) * y'.1 u := by
        intro u
        rcases eq_or_ne u v with hu | hu
        · rw [hu, y.2.2.1, y'.2.2.1]; simp
        · rw [← hco y s u hu, ← hco y' s' u hu, e']
      have hcc' : (1 - s.1) * (1 - t0 y.1) = (1 - s'.1) * (1 - t0 y'.1) := by
        have := Finset.sum_congr rfl (fun u (_ : u ∈ Finset.univ) => hc u)
        rwa [← Finset.mul_sum, ← Finset.mul_sum, hsum, hsum, mul_one, mul_one] at this
      have h1 := (ht0 _ y.2).2
      have h2 := (ht0 _ y'.2).2
      by_cases hz : (1 - s.1) * (1 - t0 y.1) = 0
      · have a1 := (mul_eq_zero.1 hz).resolve_right (by linarith)
        have a2 := (mul_eq_zero.1 (hcc' ▸ hz)).resolve_right (by linarith)
        rw [hapex y s (by linarith), hapex y' s' (by linarith)]
      · have hy : y = y' := by
          apply Subtype.ext; funext u
          have := hc u
          rw [← hcc'] at this
          exact mul_left_cancel₀ hz this
        subst hy
        have := mul_right_cancel₀ (show (1 - t0 y.1) ≠ 0 by linarith) hcc'
        have : s = s' := Subtype.ext (by linarith)
        rw [this]
  -- retraction
  let D : (V → ℝ) → ℝ := fun w => ∑ u, if b < f u then w u * (f u - a) else 0
  let N : (V → ℝ) → ℝ := fun w => ∑ u, if b < f u then 0 else w u * (a - f u)
  let s : (V → ℝ) → ℝ := fun w => max 0 (N w) / D w
  let n : (V → ℝ) → V → ℝ := fun w u => if b < f u then w u * s w else w u
  let Z : (V → ℝ) → ℝ := fun w => ∑ u, n w u
  have hDN : ∀ w ∈ B, D w - N w = F w - a := by
    intro w hw
    rw [← hsub a w hw.1.2.1]
    simp only [D, N, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  have hD0t : ∀ w ∈ B, ∀ u, 0 ≤ (if b < f u then w u * (f u - a) else 0) := by
    intro w hw u
    split_ifs with hu
    · exact mul_nonneg (hw.1.1 u) (by linarith)
    · exact le_rfl
  have hD0 : ∀ w ∈ B, 0 ≤ D w := fun w hw => Finset.sum_nonneg fun u _ => hD0t w hw u
  have hDz : ∀ w ∈ B, D w = 0 → ∀ u, b < f u → w u = 0 := by
    intro w hw hd u hu
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hD0t w hw u)).1 hd u (Finset.mem_univ _)
    rw [if_pos hu] at this
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  have hs01 : ∀ w ∈ B, 0 ≤ s w ∧ s w ≤ 1 := by
    intro w hw
    have h1 := hD0 w hw
    have h2 := hDN w hw
    have h3 := hw.2.1
    refine ⟨div_nonneg (le_max_left _ _) h1, div_le_one_of_le₀ (max_le h1 (by linarith)) h1⟩
  have hn0 : ∀ w ∈ B, ∀ u, 0 ≤ n w u := by
    intro w hw u
    simp only [n]; split_ifs
    · exact mul_nonneg (hw.1.1 u) (hs01 w hw).1
    · exact hw.1.1 u
  have hnle : ∀ w ∈ B, ∀ u, n w u ≤ w u := by
    intro w hw u
    simp only [n]; split_ifs
    · exact mul_le_of_le_one_right (hw.1.1 u) (hs01 w hw).2
    · exact le_rfl
  have hZ : ∀ w ∈ B, 0 < Z w := by
    intro w hw
    refine lt_of_le_of_ne (Finset.sum_nonneg fun u _ => hn0 w hw u) fun hz => ?_
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hn0 w hw u)).1 hz.symm
    have hlow : ∀ u, ¬ b < f u → w u = 0 := by
      intro u hu
      have := hz' u (Finset.mem_univ _)
      simpa only [n, if_neg hu] using this
    have ht : ∀ u, 0 ≤ w u * (f u - b) := by
      intro u
      by_cases hu : b < f u
      · exact mul_nonneg (hw.1.1 u) (by linarith)
      · rw [hlow u hu, zero_mul]
    have h1 : ∑ u, w u * (f u - b) = 0 :=
      le_antisymm (by rw [hsub b w hw.1.2.1]; linarith [hw.2.2]) (Finset.sum_nonneg fun u _ => ht u)
    have h2 : ∑ u, w u = 0 := Finset.sum_eq_zero fun u _ => by
      by_cases hu : b < f u
      · have := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => ht u)).1 h1 u (Finset.mem_univ _)
        exact (mul_eq_zero.1 this).resolve_right (by linarith)
      · exact hlow u hu
    rw [hw.1.2.1] at h2
    exact one_ne_zero h2
  let ρ : (V → ℝ) → V → ℝ := fun w u => n w u / Z w
  have hnF : ∀ w ∈ B, ∑ u, n w u * (f u - a) = s w * D w - N w := by
    intro w _
    simp only [D, N, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [n]; split_ifs <;> ring
  have hρF : ∀ w ∈ B, ∀ c, F (ρ w) - c = (∑ u, n w u * (f u - c)) / Z w := by
    intro w hw c
    have h1 : ∑ u, ρ w u = 1 := by
      simp only [ρ, ← Finset.sum_div]
      exact div_self (hZ w hw).ne'
    rw [← hsub c (ρ w) h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [ρ]; ring
  have hρB : ∀ w ∈ B, ρ w ∈ B := by
    intro w hw
    obtain ⟨σ, hσ, hsp⟩ := hw.1.2.2
    refine ⟨⟨fun u => div_nonneg (hn0 w hw u) (hZ w hw).le, ?_, σ, hσ, fun u hu => ?_⟩, ?_, ?_⟩
    · simp only [ρ, ← Finset.sum_div]
      exact div_self (hZ w hw).ne'
    · apply hsp
      refine lt_of_lt_of_le ?_ (hnle w hw u)
      refine lt_of_le_of_ne (hn0 w hw u) fun hc => ?_
      simp [ρ, ← hc] at hu
    · have : 0 ≤ F (ρ w) - a := by
        rw [hρF w hw, hnF w hw]
        refine div_nonneg ?_ (hZ w hw).le
        by_cases hd : D w = 0
        · have := hDN w hw
          have := hw.2.1
          rw [hd, mul_zero]; linarith
        · simp only [s]
          rw [div_mul_cancel₀ _ hd]
          linarith [le_max_right 0 (N w)]
      linarith
    · have : F (ρ w) - b ≤ 0 := by
        rw [hρF w hw]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (hZ w hw).le
        refine le_trans (Finset.sum_le_sum (g := fun u => w u * (f u - b)) fun u _ => ?_)
          (by rw [hsub b w hw.1.2.1]; linarith [hw.2.2])
        by_cases hu : b < f u
        · exact mul_le_mul_of_nonneg_right (hnle w hw u) (by linarith)
        · simp only [n, if_neg hu]; exact le_rfl
      linarith
  have hρfix : ∀ w ∈ B, (∀ u, n w u = w u) → ρ w = w := by
    intro w hw e
    have : Z w = 1 := by
      simp only [Z, e]; exact hw.1.2.1
    funext u
    simp only [ρ, this, div_one, e]
  have hfixA : ∀ w ∈ A, ρ w = w := by
    intro w hw
    have hwB := hAB w hw
    refine hρfix w hwB fun u => ?_
    simp only [n]; split_ifs with hu
    · by_cases hd : D w = 0
      · rw [hDz w hwB hd u hu, zero_mul]
      · have h1 := hDN w hwB
        rw [hw.2, sub_self, sub_eq_zero] at h1
        have : s w = 1 := by
          simp only [s, ← h1, max_eq_right (hD0 w hwB), div_self hd]
        rw [this, mul_one]
    · rfl
  have hfixL : ∀ w ∈ B, (∀ u, b < f u → w u = 0) → ρ w = w := by
    intro w hw e
    refine hρfix w hw fun u => ?_
    simp only [n]; split_ifs with hu
    · rw [e u hu, zero_mul]
    · rfl
  have hfixh : ∀ z, ρ (h z).1 = (h z).1 := by
    intro z
    induction z using Quot.ind with | mk p => ?_
    rcases p with x | ⟨⟩ | ⟨y, t⟩
    · exact hfixA _ x.2
    · refine hfixL _ hδB fun u hu => ?_
      have : u ≠ v := by rintro rfl; rw [hfv] at hu; exact lt_irrefl _ hu
      show δ u = 0
      simp [δ, this]
    · refine hfixL _ (hcB y t) fun u hu => ?_
      have : u ≠ v := by rintro rfl; rw [hfv] at hu; exact lt_irrefl _ hu
      show cmb t.1 (att y).1 u = 0
      rw [hco y t u this]
      have : y.1 u = 0 :=
        le_antisymm (not_lt.1 fun hc => absurd (y.2.2.2.1 u hc) (not_lt.2 hu.le)) (y.2.1.1 u)
      rw [this, mul_zero]
  have hsurj : ∀ x : B, ∃ z, (h z).1 = ρ x.1 := by
    intro x
    have hw := hρB x.1 x.2
    by_cases hFa : F (ρ x.1) = a
    · exact ⟨Quot.mk r (Sum.inl ⟨ρ x.1, hw.1, hFa⟩), rfl⟩
    have hhigh : ∀ u, b < f u → ρ x.1 u = 0 := by
      intro u hu
      have hs0 : s x.1 = 0 := by
        by_cases hd : D x.1 = 0
        · simp only [s, hd, div_zero]
        have : N x.1 < 0 := by
          by_contra hc
          apply hFa
          have : F (ρ x.1) - a = 0 := by
            rw [hρF _ x.2, hnF _ x.2]
            simp only [s]
            rw [div_mul_cancel₀ _ hd, max_eq_right (not_lt.1 hc), sub_self, zero_div]
          linarith
        simp only [s, max_eq_left this.le, zero_div]
      simp only [ρ, n, if_pos hu, hs0, mul_zero, zero_div]
    generalize ρ x.1 = w at hw hFa hhigh ⊢
    have hFw : a < F w := lt_of_le_of_ne hw.2.1 (Ne.symm hFa)
    have hsplit : ∀ u, u ≠ v → w v = 1 → w u = 0 := by
      intro u hu h1
      have h2 := Finset.sum_erase_add Finset.univ w (Finset.mem_univ v)
      rw [hw.1.2.1, h1] at h2
      have h3 : ∑ u ∈ Finset.univ.erase v, w u = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hw.1.1 u)).1 h3 u (by simp [hu])
    have hv1 : w v ≤ 1 := by
      rw [← hw.1.2.1]
      exact Finset.single_le_sum (fun u _ => hw.1.1 u) (Finset.mem_univ v)
    by_cases h1 : w v = 1
    · refine ⟨Quot.mk r (Sum.inr (Sum.inl ())), ?_⟩
      show δ = w
      funext u
      by_cases hu : u = v
      · simp [δ, hu, h1]
      · simp [δ, hu, hsplit u hu h1]
    have htl : w v < 1 := lt_of_le_of_ne hv1 h1
    have htp : 0 < w v := by
      refine lt_of_le_of_ne (hw.1.1 v) fun hc => ?_
      have : ∑ u, w u * (f u - a) ≤ 0 := by
        refine Finset.sum_nonpos fun u _ => ?_
        by_cases hu : u = v
        · rw [hu, ← hc, zero_mul]
        rcases huniq u hu with h | h
        · exact mul_nonpos_of_nonneg_of_nonpos (hw.1.1 u) (by linarith)
        · rw [hhigh u (lt_of_le_of_ne h.le h.ne), zero_mul]
      rw [hsub a w hw.1.2.1] at this
      linarith
    have hne : 1 - w v ≠ 0 := by linarith
    let y : V → ℝ := fun u => if u = v then 0 else w u / (1 - w v)
    have e : cmb (w v) y = w := by
      funext u
      by_cases hu : u = v
      · simp [cmb, δ, y, hu]
      · simp only [cmb, δ, y, if_neg hu]
        field_simp
        ring
    have hyL : y ∈ L := by
      obtain ⟨σ, hσ, hsp⟩ := hw.1.2.2
      have hy0 : ∀ u, 0 ≤ y u := by
        intro u; simp only [y]; split_ifs
        · exact le_rfl
        · exact div_nonneg (hw.1.1 u) (by linarith)
      have hpos : ∀ u, 0 < y u → u ≠ v ∧ 0 < w u := by
        intro u hu
        by_cases h : u = v
        · simp [y, h] at hu
        refine ⟨h, lt_of_le_of_ne (hw.1.1 u) fun hc => ?_⟩
        simp [y, h, ← hc] at hu
      have hys : ∑ u, y u = 1 := by
        have : ∀ u, y u = (w u - w v * δ u) / (1 - w v) := by
          intro u
          by_cases hu : u = v
          · simp [y, δ, hu]
          · simp [y, δ, hu]
        simp only [this, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hw.1.2.1, hδs, mul_one]
        exact div_self hne
      refine ⟨⟨hy0, hys, σ, hσ, fun u hu => hsp u (hpos u hu).2⟩, by simp [y], fun u hu => ?_, σ, ?_,
        fun u hu => hsp u (hpos u hu).2⟩
      · obtain ⟨h2, h3⟩ := hpos u hu
        rcases huniq u h2 with h | h
        · exact h.trans hab
        · rw [hhigh u (lt_of_le_of_ne h.le h.ne)] at h3
          exact absurd h3 (lt_irrefl _)
      · rw [Finset.insert_eq_of_mem (hsp v htp)]; exact hσ
    have h2 := ht0 y hyL
    have h3 := hLF y hyL
    have hle : t0 y ≤ w v := by
      show (a - F y) / (b - F y) ≤ w v
      rw [div_le_iff₀ (by linarith)]
      have := hcF (w v) y
      rw [e] at this
      nlinarith
    have hd : 0 < 1 - t0 y := by linarith
    let t : I := ⟨(w v - t0 y) / (1 - t0 y), div_nonneg (by linarith) hd.le,
      (div_le_one hd).2 (by linarith)⟩
    refine ⟨Quot.mk r (Sum.inr (Sum.inr (⟨y, hyL⟩, t))), ?_⟩
    show cmb t.1 (att ⟨y, hyL⟩).1 = w
    have e2 : cmb t.1 (att ⟨y, hyL⟩).1 = cmb (t.1 + (1 - t.1) * t0 y) y := by
      funext u; simp only [cmb, att]; ring
    have e3 : t.1 + (1 - t.1) * t0 y = w v := by
      have : t.1 * (1 - t0 y) = w v - t0 y := div_mul_cancel₀ _ hd.ne'
      linear_combination this
    rw [e2, e3, e]
  choose g hg using hsurj
  have : CompactSpace A := isCompact_iff_compactSpace.1 hAc
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  have hemb : Topology.IsClosedEmbedding h := hhc.isClosedEmbedding hinj
  have hBc : ∀ u, Continuous fun x : B => x.1 u := fun u => (continuous_apply u).comp continuous_subtype_val
  have hDc : Continuous fun x : B => D x.1 := by
    refine continuous_finset_sum _ fun u _ => ?_
    by_cases hu : b < f u
    · simp only [if_pos hu]; exact (hBc u).mul continuous_const
    · simp only [if_neg hu]; exact continuous_const
  have hNc : Continuous fun x : B => N x.1 := by
    refine continuous_finset_sum _ fun u _ => ?_
    by_cases hu : b < f u
    · simp only [if_pos hu]; exact continuous_const
    · simp only [if_neg hu]; exact (hBc u).mul continuous_const
  have hnc : ∀ u, Continuous fun x : B => n x.1 u := by
    intro u
    by_cases hu : b < f u
    swap
    · simp only [n, if_neg hu]; exact hBc u
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hd : D x.1 = 0
    · have h1 : n x.1 u = 0 := by
        simp only [n, if_pos hu, hDz x.1 x.2 hd u hu, zero_mul]
      unfold ContinuousAt
      show Filter.Tendsto (fun z : B => n z.1 u) (nhds x) (nhds (n x.1 u))
      rw [h1]
      refine squeeze_zero (fun z => hn0 z.1 z.2 u) (fun z => hnle z.1 z.2 u) ?_
      have := (hBc u).tendsto x
      rwa [hDz x.1 x.2 hd u hu] at this
    · simp only [n, if_pos hu]
      exact (hBc u).continuousAt.mul
        (((continuous_const.max hNc).continuousAt).div hDc.continuousAt hd)
  have hρc : Continuous fun x : B => ρ x.1 := by
    refine continuous_pi fun u => ?_
    exact (hnc u).div (continuous_finset_sum _ fun u _ => hnc u) fun x => (hZ x.1 x.2).ne'
  have hgc : Continuous g := by
    rw [hemb.isInducing.continuous_iff]
    have : h ∘ g = fun x : B => (⟨ρ x.1, hρB x.1 x.2⟩ : B) := by
      funext x; exact Subtype.ext (hg x)
    rw [this]
    exact hρc.subtype_mk _
  have hHB : ∀ p : B × I, (fun u => (1 - p.2.1) * p.1.1 u + p.2.1 * ρ p.1.1 u) ∈ B := by
    rintro ⟨x, t⟩
    have hw := hρB x.1 x.2
    have t0' := t.2.1
    have t1' := t.2.2
    obtain ⟨σ, hσ, hsp⟩ := x.2.1.2.2
    have hFl : F (fun u => (1 - t.1) * x.1 u + t.1 * ρ x.1 u) = (1 - t.1) * F x.1 + t.1 * F (ρ x.1) := by
      simp only [hF, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    refine ⟨⟨fun u => add_nonneg (mul_nonneg (by linarith) (x.2.1.1 u)) (mul_nonneg t0' (hw.1.1 u)), ?_, σ, hσ, fun u hu => ?_⟩, ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, x.2.1.2.1, hw.1.2.1]; ring
    · apply hsp
      refine lt_of_le_of_ne (x.2.1.1 u) fun hc => ?_
      have : n x.1 u = 0 := le_antisymm (hc ▸ hnle x.1 x.2 u) (hn0 x.1 x.2 u)
      simp [ρ, this, ← hc] at hu
    · rw [hFl]
      nlinarith [mul_nonneg (sub_nonneg.2 t1') (sub_nonneg.2 x.2.2.1), mul_nonneg t0' (sub_nonneg.2 hw.2.1)]
    · rw [hFl]
      nlinarith [mul_nonneg (sub_nonneg.2 t1') (sub_nonneg.2 x.2.2.2), mul_nonneg t0' (sub_nonneg.2 hw.2.2)]
  refine ⟨g, h, fun p => ⟨_, hHB p⟩, hgc, hhc, ?_, ?_, ?_, ?_, ?_⟩
  · refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    have ht : Continuous fun p : B × I => (p.2.1 : ℝ) := continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub ht).mul ((hBc u).comp continuous_fst)).add
      (ht.mul (((continuous_apply u).comp hρc).comp continuous_fst))
  · intro z
    apply hinj
    apply Subtype.ext
    rw [hg, hfixh]
  · intro x
    apply Subtype.ext; funext u
    show (1 - 0) * x.1 u + 0 * ρ x.1 u = x.1 u
    ring
  · intro x
    apply Subtype.ext; funext u
    show (1 - 1) * x.1 u + 1 * ρ x.1 u = (h (g x)).1 u
    rw [hg]; ring
  · intro x hxA
    have e : h (Quot.mk r (Sum.inl ⟨x.1, hxA⟩)) = x := Subtype.ext rfl
    refine ⟨?_, e, fun t => ?_⟩
    · apply hinj
      rw [e]
      apply Subtype.ext
      rw [hg, hfixA _ hxA]
    · apply Subtype.ext; funext u
      show (1 - t.1) * x.1 u + t.1 * ρ x.1 u = x.1 u
      rw [hfixA _ hxA]; ring
