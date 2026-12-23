import FormalConjectures.ErdosProblems.«75»

/-! Erdős Problem 75: the three-coordinate Specker graph and its finite independence bound.
The near-linear bound for the Specker graph was noted by Przemek Chojecki in the problem forum.
-/

open Cardinal Filter

namespace OMA

structure Triple (A : Type) [LT A] where
  a : A
  b : A
  c : A
  ab : a < b
  bc : b < c

def Forward {A : Type} [LT A] (x y : Triple A) : Prop :=
  x.b < y.a ∧ y.a < x.c ∧ x.c < y.b

def graph (A : Type) [LinearOrder A] : SimpleGraph (Triple A) where
  Adj x y := Forward x y ∨ Forward y x
  symm := ⟨by intro x y h; exact h.symm⟩
  loopless := ⟨by
    intro x h
    exact h.elim (fun h => (not_lt_of_ge x.ab.le) h.1) (fun h => (not_lt_of_ge x.ab.le) h.1)⟩

abbrev O := (Ordinal.omega (1 : Ordinal.{0})).ToType

lemma omega_bound (g : ℕ → O) : ∃ x : O, ∀ n, g n ≤ x := by
  let f : ℕ → Ordinal := fun n => (Ordinal.ToType.toOrd (g n)).val
  let z : Set.Iio (Ordinal.omega (1 : Ordinal.{0})) :=
    ⟨⨆ n, f n, Ordinal.iSup_lt_omega_one (fun n => (Ordinal.ToType.toOrd (g n)).property)⟩
  refine ⟨Ordinal.ToType.mk z, fun n => ?_⟩
  have h : Ordinal.ToType.toOrd (g n) ≤ z := Ordinal.le_iSup f n
  simpa using Ordinal.ToType.mk.monotone h

lemma color_fiber (f : O → ℕ) : ∃ k, ∀ x, ∃ y, x < y ∧ f y = k := by
  classical
  by_contra! h
  choose g hg using h
  obtain ⟨x, hx⟩ := omega_bound g
  let v := Ordinal.ToType.toOrd x
  let w : Set.Iio (Ordinal.omega (1 : Ordinal.{0})) :=
    ⟨Order.succ v.val, (Cardinal.isSuccLimit_omega 1).succ_lt_iff.mpr
      (show v.val < _ from v.property)⟩
  have hv : v < w := Order.lt_succ v.val
  let z := Ordinal.ToType.mk w
  have hz : x < z := by simpa [v, z] using Ordinal.ToType.mk.strictMono hv
  exact hg (f z) z ((hx (f z)).trans_lt hz) rfl

def colorAt {A : Type} [LinearOrder A] (f : Triple A → ℕ) (a b c : A) : ℕ :=
  if h : a < b then if h' : b < c then f ⟨a, b, c, h, h'⟩ else 0 else 0

lemma countable_bad (f : Triple O → ℕ) : ∃ x y, (graph O).Adj x y ∧ f x = f y := by
  classical
  have h₁ : ∀ a b, ∃ k, ∀ t, ∃ c, t < c ∧ colorAt f a b c = k :=
    fun a b => color_fiber (colorAt f a b)
  choose p hp using h₁
  have h₂ : ∀ a, ∃ k, ∀ t, ∃ b, t < b ∧ p a b = k := fun a => color_fiber (p a)
  choose q hq using h₂
  obtain ⟨k, hk⟩ := color_fiber q
  obtain ⟨base⟩ : Nonempty O := Ordinal.nonempty_toType_iff.mpr (Ordinal.omega_pos 1).ne'
  obtain ⟨a, _, ha⟩ := hk base
  obtain ⟨b, hab, hb⟩ := hq a a
  obtain ⟨d, hbd, hd⟩ := hk b
  obtain ⟨c, hdc, hc⟩ := hp a b d
  obtain ⟨e, hce, he⟩ := hq d c
  obtain ⟨z, hez, hz⟩ := hp d e e
  have hbc := hbd.trans hdc
  have hde := hdc.trans hce
  simp [colorAt, hab, hbc] at hc
  simp [colorAt, hde, hez] at hz
  exact ⟨⟨a, b, c, hab, hbc⟩, ⟨d, e, z, hde, hez⟩, Or.inl ⟨hbd, hdc, hce⟩,
    hc.trans (hb.trans (ha.trans (hd.symm.trans (he.symm.trans hz.symm))))⟩

lemma card_bounds : (graph O).chromaticCardinal = ℵ_ 1 ∧ #(Triple O) = ℵ_ 1 := by
  have ho : #O = ℵ_ 1 := by simp [O]
  have hv : #(Triple O) ≤ ℵ_ 1 := by
    have h : #(Triple O) ≤ #(O × O × O) :=
      Cardinal.mk_le_of_injective (f := fun x : Triple O => (x.a, x.b, x.c)) (by
        intro ⟨a, b, c, hab, hbc⟩ ⟨a', b', c', hab', hbc'⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rfl)
    simpa [Cardinal.mk_prod, ho, Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1)] using h
  let G := graph O
  let S : Set Cardinal := {κ | ∃ (C : Type) (_ : #C = κ), Nonempty (G.Coloring C)}
  have hm : #(Triple O) ∈ S := ⟨Triple O, rfl, ⟨G.selfColoring⟩⟩
  have hl : ℵ_ 1 ≤ G.chromaticCardinal := by
    change ℵ_ 1 ≤ sInf S
    refine le_csInf ⟨_, hm⟩ ?_
    rintro κ ⟨C, rfl, ⟨col⟩⟩
    by_contra! h
    have hC : #C ≤ #ℕ := by simpa using (Cardinal.lt_aleph_one_iff.mp h)
    obtain ⟨emb⟩ := (Cardinal.le_def C ℕ).mp hC
    obtain ⟨x, y, hxy, he⟩ := countable_bad (fun v => emb (col v))
    exact (col.valid hxy) (emb.injective he)
  have hu : G.chromaticCardinal ≤ #(Triple O) := by
    change sInf S ≤ _
    exact csInf_le (OrderBot.bddBelow S) hm
  exact ⟨(hu.trans hv).antisymm hl, hv.antisymm (hl.trans hu)⟩

lemma split {A : Type} [LinearOrder A] (t : Finset A) (m : ℕ)
    (hm : m < t.card) (ht : t.card ≤ 2*m) :
    ∃ p : A, (t.filter (· < p)).card ≤ m ∧ (t.filter (p ≤ ·)).card ≤ m := by
  classical
  let e := t.orderIsoOfFin rfl
  let j : Fin t.card := ⟨m, hm⟩
  let p := (e j).val
  refine ⟨p, ?_, ?_⟩
  · let f : (t.filter (· < p)) → Fin m := fun x =>
      let i := e.symm ⟨x.val, (Finset.mem_filter.mp x.property).1⟩
      ⟨i.val, by
        change i < j
        apply e.lt_iff_lt.mp
        dsimp [i]
        rw [OrderIso.apply_symm_apply]
        exact (Finset.mem_filter.mp x.property).2⟩
    have hf : Function.Injective f := by
      intro x y h
      have h' := congrArg Fin.val h
      apply Subtype.ext
      exact congrArg (fun v : (↥t) => v.val) (e.symm.injective (Fin.ext h'))
    simpa using Fintype.card_le_of_injective f hf
  · have lower (x : t.filter (p ≤ ·)) :
        m ≤ (e.symm ⟨x.val, (Finset.mem_filter.mp x.property).1⟩).val := by
      change j ≤ _
      apply e.le_iff_le.mp
      rw [OrderIso.apply_symm_apply]
      exact (Finset.mem_filter.mp x.property).2
    let f : (t.filter (p ≤ ·)) → Fin m := fun x =>
      let i := e.symm ⟨x.val, (Finset.mem_filter.mp x.property).1⟩
      ⟨i.val - m, by have := i.isLt; omega⟩
    have hf : Function.Injective f := by
      intro x y h
      have h' := congrArg Fin.val h
      change (e.symm ⟨x.val, _⟩).val - m = (e.symm ⟨y.val, _⟩).val - m at h'
      have he := lower x
      have he' := lower y
      have hh : (e.symm ⟨x.val, (Finset.mem_filter.mp x.property).1⟩).val =
          (e.symm ⟨y.val, (Finset.mem_filter.mp y.property).1⟩).val := by omega
      apply Subtype.ext
      exact congrArg (fun v : (↥t) => v.val) (e.symm.injective (Fin.ext hh))
    simpa using Fintype.card_le_of_injective f hf

lemma finite_bound {A : Type} [LinearOrder A] (k : ℕ) (s : Finset (Triple A)) (t : Finset A)
    (hs : ∀ x ∈ s, x.b ∈ t) (ht : t.card ≤ 2^k) :
    ∃ I : Finset (Triple A), I ⊆ s ∧ (graph A).IsIndepSet (I : Set (Triple A)) ∧
      s.card ≤ (2*k+1)*I.card := by
  classical
  induction k generalizing s t with
  | zero =>
    refine ⟨s, Finset.Subset.refl _, ?_, by simp⟩
    intro x hx y hy _ h
    have hxy : x.b = y.b := Finset.card_le_one.mp (by simpa using ht) _ (hs _ hx) _ (hs _ hy)
    change Forward x y ∨ Forward y x at h
    rcases h with h | h
    · exact (h.1.trans (h.2.1.trans h.2.2)).ne hxy
    · exact (h.1.trans (h.2.1.trans h.2.2)).ne hxy.symm
  | succ k ih =>
    by_cases hsmall : t.card ≤ 2^k
    · obtain ⟨I, hI, hIi, hIc⟩ := ih s t hs hsmall
      exact ⟨I, hI, hIi, hIc.trans (Nat.mul_le_mul_right _ (by omega))⟩
    obtain ⟨p, hpL, hpR⟩ := split t (2^k) (by omega)
      (by simpa [pow_succ, Nat.mul_comm] using ht)
    -- L and R lie wholly on opposite sides; U and W are the two ways to cross the cut.
    let L := s.filter (fun x => x.c < p)
    let R := s.filter (fun x => p ≤ x.a)
    let U := s.filter (fun x => x.b < p ∧ p ≤ x.c)
    let W := s.filter (fun x => x.a < p ∧ p ≤ x.b)
    obtain ⟨IL, hIL, hiL, hcL⟩ := ih L (t.filter (· < p)) (by
      intro x hx
      obtain ⟨hx, hxp⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hs _ hx, x.bc.trans hxp⟩) hpL
    obtain ⟨IR, hIR, hiR, hcR⟩ := ih R (t.filter (p ≤ ·)) (by
      intro x hx
      obtain ⟨hx, hxp⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hs _ hx, hxp.trans x.ab.le⟩) hpR
    have hc : ∀ x ∈ IL, x.c < p := fun x hx => (Finset.mem_filter.mp (hIL hx)).2
    have ha : ∀ x ∈ IR, p ≤ x.a := fun x hx => (Finset.mem_filter.mp (hIR hx)).2
    have hcross : ∀ x ∈ IL, ∀ y ∈ IR, ¬ (graph A).Adj x y := by
      intro x hx y hy h
      have hgap := (hc x hx).trans_le (ha y hy)
      change Forward x y ∨ Forward y x at h
      rcases h with h | h
      · exact hgap.not_gt h.2.1
      · exact (x.ab.trans (x.bc.trans (hgap.trans y.ab))).not_gt h.1
    let J := IL ∪ IR
    have hJ : (graph A).IsIndepSet (J : Set (Triple A)) := by
      intro x hx y hy hne h
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · exact hiL hx hy hne h
      · exact hcross _ hx _ hy h
      · exact hcross _ hy _ hx ((graph A).adj_symm h)
      · exact hiR hx hy hne h
    have hjc : J.card = IL.card + IR.card := by
      apply Finset.card_union_of_disjoint
      exact Finset.disjoint_left.mpr fun x hx hy =>
        (x.ab.trans (x.bc.trans (hc x hx))).not_ge (ha x hy)
    have hU : (graph A).IsIndepSet (U : Set (Triple A)) := by
      intro x hx y hy _ h
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      change Forward x y ∨ Forward y x at h
      rcases h with h | h
      · exact (hy'.1.trans_le hx'.2).not_ge h.2.2.le
      · exact (hx'.1.trans_le hy'.2).not_ge h.2.2.le
    have hW : (graph A).IsIndepSet (W : Set (Triple A)) := by
      intro x hx y hy _ h
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      change Forward x y ∨ Forward y x at h
      rcases h with h | h
      · exact (hy'.1.trans_le hx'.2).not_ge h.1.le
      · exact (hx'.1.trans_le hy'.2).not_ge h.1.le
    have hcover : s ⊆ L ∪ R ∪ U ∪ W := by
      intro x hx
      simp only [L, R, U, W, Finset.mem_union, Finset.mem_filter, hx, true_and]
      by_cases hb : x.b < p
      · by_cases h : x.c < p
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inr ⟨hb, le_of_not_gt h⟩)
      · by_cases h : p ≤ x.a
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr ⟨lt_of_not_ge h, le_of_not_gt hb⟩
    have hsum : s.card ≤ L.card + R.card + U.card + W.card :=
      (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    have hJs : J ⊆ s := Finset.union_subset
      (hIL.trans (Finset.filter_subset _ _)) (hIR.trans (Finset.filter_subset _ _))
    have finish (I : Finset (Triple A)) (his : I ⊆ s) (hii : (graph A).IsIndepSet (I : Set (Triple A)))
        (hij : J.card ≤ I.card) (hiu : U.card ≤ I.card) (hiw : W.card ≤ I.card) :
        ∃ I : Finset (Triple A), I ⊆ s ∧ (graph A).IsIndepSet (I : Set (Triple A)) ∧
          s.card ≤ (2*(k+1)+1)*I.card := by
      refine ⟨I, his, hii, ?_⟩
      calc
        s.card ≤ L.card + R.card + U.card + W.card := hsum
        _ ≤ (2*k+1)*J.card + U.card + W.card := by rw [hjc, Nat.mul_add]; omega
        _ ≤ (2*k+1)*I.card + I.card + I.card :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hij) hiu) hiw
        _ = _ := by ring
    by_cases hj : J.card ≤ U.card
    · by_cases huw : U.card ≤ W.card
      · exact finish W (Finset.filter_subset _ _) hW (hj.trans huw) huw le_rfl
      · exact finish U (Finset.filter_subset _ _) hU hj le_rfl (by omega)
    · by_cases hjw : J.card ≤ W.card
      · exact finish W (Finset.filter_subset _ _) hW hjw (by omega) le_rfl
      · exact finish J hJs hJ le_rfl (by omega) (by omega)

lemma eventually_dyadic (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ (2 * (Nat.log 2 n : ℝ) + 3) < (n : ℝ)^ε := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall := (isLittleO_log_rpow_atTop hε).bound (show 0 < Real.log 2 / 4 by positivity)
  have hlarge : ∀ᶠ x : ℝ in atTop, 6 < x ^ ε :=
    (tendsto_rpow_atTop hε).eventually_gt_atTop 6
  have hncast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hncast.eventually hsmall, hncast.eventually hlarge, eventually_gt_atTop (0 : ℕ)]
    with n hn hn' hpos
  have hp : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hpos.ne'
  have hlog := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hlog
  change ‖Real.log (n : ℝ)‖ ≤ (Real.log 2 / 4) * ‖(n : ℝ)^ε‖ at hn
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg n), Real.norm_of_nonneg (by positivity)] at hn
  have hf : (Nat.log 2 n : ℝ) ≤ (n : ℝ)^ε / 4 := by
    apply (mul_le_mul_iff_left₀ hl).mp
    calc
      _ ≤ Real.log (n : ℝ) := hlog
      _ ≤ _ := hn.trans_eq (by ring)
  exact ⟨hpos, by linarith⟩

end OMA

theorem OMA.solution : type_of% @Erdos75.erdos_75 := by
  classical
  refine ⟨Triple O, graph O, card_bounds.1, card_bounds.2, ?_⟩
  intro ε hε
  filter_upwards [eventually_dyadic ε hε] with n hn H hH
  have hfin : H.verts.Finite := Set.finite_of_ncard_pos (hH ▸ hn.1)
  let s := hfin.toFinset
  have hs : s.card = n := (Set.ncard_eq_toFinset_card _ hfin).symm.trans hH
  obtain ⟨I, hI, hInd, hcard⟩ := finite_bound (Nat.log 2 n + 1) s (s.image Triple.b)
    (fun x hx => Finset.mem_image_of_mem _ hx)
    (Finset.card_image_le.trans (hs ▸ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le))
  refine ⟨I, fun x hx => hfin.mem_toFinset.mp (hI hx), hInd, ?_⟩
  rw [hs] at hcard
  have hbound : (n : ℝ) ≤ (2 * (Nat.log 2 n : ℝ) + 3) * (I.card : ℝ) := by
    have h' : n ≤ (2 * Nat.log 2 n + 3) * I.card := by
      convert hcard using 1
      ring
    exact_mod_cast h'
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn.1
  have hm : (2 * (Nat.log 2 n : ℝ) + 3) * (n : ℝ)^(1-ε) < (n : ℝ) := calc
    _ < (n : ℝ)^ε * (n : ℝ)^(1-ε) := mul_lt_mul_of_pos_right hn.2 (Real.rpow_pos_of_pos hpos _)
    _ = _ := by rw [← Real.rpow_add hpos, show ε + (1 - ε) = 1 by ring, Real.rpow_one]
  by_contra! h
  exact hm.not_ge (hbound.trans (mul_le_mul_of_nonneg_left h (by positivity)))