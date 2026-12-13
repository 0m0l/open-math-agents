import OMAStatements.S_mo_508003

-- Problem: Are two continuum-sized structures that are 'the same at all sub-continuum levels' necessarily isomorphic? (Counterexample in ZFC)
-- Upstream: formal-conjectures statements/mo-508003.lean:0 (declaration OMA.S_mo_508003.main)
-- Credit: @ACabrejas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Mo508003

open FirstOrder Language

inductive LRel : ℕ → Type
  | le : LRel 2
  deriving DecidableEq

def L : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations := LRel

abbrev Node := List Bool
abbrev Branch := ℕ → Bool
abbrev MType := Node ⊕ Branch

def zeroBranch : Branch := fun _ => false
def oneBranch : Branch := fun _ => true

abbrev NType := { x : MType // x ≠ Sum.inr zeroBranch }

def leM : MType → MType → Prop
  | Sum.inl s, Sum.inl t => s <+: t
  | Sum.inl s, Sum.inr b => ∀ i (hi : i < s.length), s[i] = b i
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr b₁, Sum.inr b₂ => b₁ = b₂

instance instStructureM : L.Structure MType where
  funMap {_} f := Empty.elim f
  RelMap {n} r v := match n, r with
    | 2, LRel.le => leM (v 0) (v 1)

instance instStructureN : L.Structure NType where
  funMap {_} f := Empty.elim f
  RelMap {n} r v := match n, r with
    | 2, LRel.le => leM (v 0).1 (v 1).1

private lemma exists_strict_above_iff_M (x : MType) :
    (∃ y : MType, leM x y ∧ x ≠ y) ↔ ∃ s : Node, x = Sum.inl s := by
  cases x with
  | inl s =>
    refine ⟨fun _ => ⟨s, rfl⟩, fun _ => ?_⟩
    refine ⟨Sum.inl (s ++ [false]), List.prefix_append s [false], ?_⟩
    intro h
    have hlen := congrArg (fun z => match z with | Sum.inl u => u.length | Sum.inr _ => 0) h
    simp at hlen
  | inr b =>
    refine ⟨?_, fun ⟨s, hs⟩ => absurd hs (by simp)⟩
    rintro ⟨y, hy, hne⟩
    cases y with
    | inl t => exact False.elim hy
    | inr b' => exact False.elim (hne (congrArg Sum.inr hy))

private lemma exists_strict_above_iff_N (x : NType) :
    (∃ y : NType, leM x.1 y.1 ∧ x ≠ y) ↔ ∃ s : Node, x.1 = Sum.inl s := by
  rcases x with ⟨x, hx⟩
  cases x with
  | inl s =>
    refine ⟨fun _ => ⟨s, rfl⟩, fun _ => ?_⟩
    refine ⟨⟨Sum.inl (s ++ [false]), by simp⟩, List.prefix_append s [false], ?_⟩
    intro h
    have hlen := congrArg (fun z : NType => match z.1 with | Sum.inl u => u.length | Sum.inr _ => 0) h
    simp at hlen
  | inr b =>
    refine ⟨?_, fun ⟨s, hs⟩ => absurd hs (by simp)⟩
    rintro ⟨⟨y, hy'⟩, hy, hne⟩
    cases y with
    | inl t => exact False.elim hy
    | inr b' =>
      have : b = b' := hy
      subst this
      exact False.elim (hne rfl)

private lemma card_M_eq : Cardinal.mk MType = Cardinal.mk (ℕ → Bool) := by
  apply le_antisymm
  · let enc : MType → Branch := fun x => match x with
      | Sum.inl s => fun i => if i = 0 then false else decide (i ≤ Encodable.encode s)
      | Sum.inr b => fun i => match i with | 0 => true | k + 1 => b k
    refine Cardinal.mk_le_of_injective (f := enc) ?_
    intro x y hxy
    cases x <;> cases y
    · rename_i s t
      have hs : Encodable.encode t ≤ Encodable.encode s := by
        have h1 := congrFun hxy (Encodable.encode s + 1)
        simp [enc] at h1
        exact h1
      have ht : Encodable.encode s ≤ Encodable.encode t := by
        have h1 := congrFun hxy (Encodable.encode t + 1)
        simp [enc] at h1
        exact h1
      exact congrArg Sum.inl (Encodable.encode_injective (le_antisymm ht hs))
    · have h0 := congrFun hxy 0
      simp [enc] at h0
    · have h0 := congrFun hxy 0
      simp [enc] at h0
    · congr 1
      funext k
      have hk := congrFun hxy (k + 1)
      simpa [enc] using hk
  · exact Cardinal.mk_le_of_injective (f := Sum.inr) fun _ _ h => Sum.inr.inj h

private lemma card_N_eq : Cardinal.mk NType = Cardinal.mk (ℕ → Bool) := by
  classical
  rw [← card_M_eq]
  apply le_antisymm
  · exact Cardinal.mk_le_of_injective Subtype.val_injective
  · let g : MType → NType := fun x => match x with
      | Sum.inl s => ⟨Sum.inl (false :: s), by simp⟩
      | Sum.inr b => if h : b = zeroBranch then ⟨Sum.inl [], by simp⟩ else ⟨Sum.inr b, by simp [h]⟩
    refine Cardinal.mk_le_of_injective (f := g) ?_
    intro x y hxy
    cases x <;> cases y
    · simp [g] at hxy
      exact congrArg Sum.inl hxy
    · rename_i s b
      by_cases hb : b = zeroBranch <;> simp [g, hb] at hxy
    · rename_i b s
      by_cases hb : b = zeroBranch <;> simp [g, hb] at hxy
    · rename_i b₁ b₂
      by_cases h1 : b₁ = zeroBranch <;> by_cases h2 : b₂ = zeroBranch <;> simp [g, h1, h2] at hxy
      · rw [h1, h2]
      · exact congrArg Sum.inr hxy

private lemma aleph0_lt_card_branch : Cardinal.aleph0 < Cardinal.mk Branch := by
  classical
  have he : Set ℕ ≃ Branch :=
    { toFun := fun s n => decide (n ∈ s)
      invFun := fun f => { n | f n = true }
      left_inv := fun s => by ext n; simp
      right_inv := fun f => by funext n; cases h : f n <;> simp [h] }
  rw [← Cardinal.mk_nat, ← Cardinal.mk_congr he, Cardinal.mk_set]
  exact Cardinal.cantor (Cardinal.mk ℕ)

private lemma not_equiv_M_N : ¬ Nonempty (L.Equiv MType NType) := by
  rintro ⟨f⟩
  have hrel : ∀ x y : MType, leM x y ↔ leM (f x).1 (f y).1 := fun x y =>
    (f.map_rel (r := LRel.le) ![x, y]).symm
  have hrel_symm : ∀ x y : NType, leM x.1 y.1 ↔ leM (f.symm x) (f.symm y) := fun x y =>
    (f.symm.map_rel (r := LRel.le) ![x, y]).symm
  have h_inl : ∀ s : Node, ∃ t : Node, (f (Sum.inl s)).1 = Sum.inl t := by
    intro s
    have hs : ∃ y : MType, leM (Sum.inl s) y ∧ Sum.inl s ≠ y := (exists_strict_above_iff_M (Sum.inl s)).2 ⟨s, rfl⟩
    obtain ⟨y, hy1, hy2⟩ := hs
    have hy' : ∃ y' : NType, leM (f (Sum.inl s)).1 y'.1 ∧ f (Sum.inl s) ≠ y' :=
      ⟨f y, (hrel _ _).1 hy1, fun h => hy2 (f.injective h)⟩
    exact (exists_strict_above_iff_N (f (Sum.inl s))).1 hy'
  have h_inl_symm : ∀ (s : Node) (hs : Sum.inl s ≠ Sum.inr zeroBranch),
      ∃ t : Node, f.symm ⟨Sum.inl s, hs⟩ = Sum.inl t := by
    intro s hs
    have hns : ∃ y : NType, leM (Sum.inl s) y.1 ∧ (⟨Sum.inl s, hs⟩ : NType) ≠ y :=
      (exists_strict_above_iff_N ⟨Sum.inl s, hs⟩).2 ⟨s, rfl⟩
    obtain ⟨y, hy1, hy2⟩ := hns
    have hy' : ∃ y' : MType, leM (f.symm ⟨Sum.inl s, hs⟩) y' ∧ f.symm ⟨Sum.inl s, hs⟩ ≠ y' :=
      ⟨f.symm y, (hrel_symm _ _).1 hy1, fun h => hy2 (f.symm.injective h)⟩
    exact (exists_strict_above_iff_M _).1 hy'
  have h_inr : ∀ b : Branch, ∃ b' : Branch, (f (Sum.inr b)).1 = Sum.inr b' := by
    intro b
    cases h : (f (Sum.inr b)).1 with
    | inl t =>
      have hs : Sum.inl t ≠ Sum.inr zeroBranch := by simp
      obtain ⟨s, hs'⟩ := h_inl_symm t hs
      have h1 : f.symm (f (Sum.inr b)) = f.symm ⟨Sum.inl t, hs⟩ := by
        congr 1
        exact Subtype.ext h
      rw [f.symm_apply_apply, hs'] at h1
      exact absurd h1 (by simp)
    | inr b' => exact ⟨b', rfl⟩
  have h_len : ∀ n : ℕ,
      (∀ s t : Node, (f (Sum.inl s)).1 = Sum.inl t → s.length ≤ n → s.length = t.length) ∧
      (∀ s t : Node, (f (Sum.inl s)).1 = Sum.inl t → t.length ≤ n → s.length = t.length) := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro s t hst hs0
        have hs : s = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hs0)
        subst hs
        have hnil : leM (Sum.inl []) (f.symm ⟨Sum.inl [], by simp⟩) := by
          obtain ⟨u, hu⟩ := h_inl_symm [] (by simp)
          rw [hu]
          exact List.nil_prefix
        have hnil' : leM (f (Sum.inl [])).1 (Sum.inl []) := by
          have := (hrel (Sum.inl []) (f.symm ⟨Sum.inl [], by simp⟩)).1 hnil
          simpa using this
        rw [hst] at hnil'
        have ht : t = [] := List.eq_nil_of_prefix_nil hnil'
        simp [ht]
      · intro s t hst ht0
        have ht : t = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp ht0)
        subst ht
        have hnil : leM (Sum.inl []) (f (Sum.inl [])).1 := by
          obtain ⟨u, hu⟩ := h_inl []
          rw [hu]
          exact List.nil_prefix
        have hnil' : leM (f.symm ⟨Sum.inl [], by simp⟩) (Sum.inl []) := by
          have := (hrel_symm ⟨Sum.inl [], by simp⟩ (f (Sum.inl []))).1 hnil
          simpa [f.symm_apply_apply] using this
        have hst' : f.symm ⟨Sum.inl [], by simp⟩ = Sum.inl s := by
          rw [← f.symm_apply_apply (Sum.inl s)]
          congr 1
          exact Subtype.ext hst.symm
        rw [hst'] at hnil'
        have hs : s = [] := List.eq_nil_of_prefix_nil hnil'
        simp [hs]
    | succ n ih =>
      constructor
      · intro s t hst hsn
        rcases Nat.eq_or_lt_of_le hsn with hsn_eq | hsn_lt
        · let s' := s.take n
          have hs'_len : s'.length = n := by simp [s', hsn_eq]
          have hs'_pref : s' <+: s := List.take_prefix n s
          have hs'_ne : s' ≠ s := by
            intro h
            have := congrArg List.length h
            rw [hs'_len, hsn_eq] at this
            exact Nat.ne_of_lt (Nat.lt_succ_self n) this
          obtain ⟨t', ht'⟩ := h_inl s'
          have ht'_len : t'.length = n := by
            rw [← ih.1 s' t' ht' (le_of_eq hs'_len), hs'_len]
          have ht'_pref : t' <+: t := by
            have := (hrel (Sum.inl s') (Sum.inl s)).1 hs'_pref
            rw [ht', hst] at this
            exact this
          have ht'_ne : t' ≠ t := by
            intro h
            apply hs'_ne
            apply Sum.inl.inj
            apply f.injective
            apply Subtype.ext
            rw [ht', hst, h]
          have ht_gt : n < t.length := by
            have hle := ht'_pref.length_le
            rw [ht'_len] at hle
            rcases Nat.eq_or_lt_of_le hle with h | h
            · exact False.elim (ht'_ne (ht'_pref.eq_of_length (by omega)))
            · exact h
          by_contra hne_len
          have ht_ge : n + 2 ≤ t.length := by
            have : t.length ≠ n + 1 := by
              intro h
              apply hne_len
              rw [hsn_eq, h]
            omega
          let v := t.take (n + 1)
          have hv_len : v.length = n + 1 := by simp [v]; omega
          have hv_pref : v <+: t := List.take_prefix (n + 1) t
          obtain ⟨u, hu⟩ := h_inl_symm v (by simp)
          have hu_pref : u <+: s := by
            have h1 : leM (Sum.inl v) (Sum.inl t) := hv_pref
            have h2 := (hrel_symm ⟨Sum.inl v, by simp⟩ (f (Sum.inl s))).1 (by
              have : (f (Sum.inl s)).1 = Sum.inl t := hst
              rw [this]; exact h1)
            rw [hu, f.symm_apply_apply] at h2
            exact h2
          have hu_ne : u ≠ s := by
            intro h
            have : (f (Sum.inl u)).1 = Sum.inl v := by
              have h1 := congrArg (fun z => (f z).1) hu
              rw [f.apply_symm_apply] at h1
              exact h1.symm
            rw [h, hst] at this
            have hv_eq := congrArg (fun z => match z with | Sum.inl w => w.length | Sum.inr _ => 0) this
            simp [hv_len] at hv_eq
            omega
          have hu_len : u.length ≤ n := by
            have hle := hu_pref.length_le
            rw [hsn_eq] at hle
            rcases Nat.eq_or_lt_of_le hle with h | h
            · exact False.elim (hu_ne (hu_pref.eq_of_length (by omega)))
            · exact Nat.lt_succ_iff.mp h
          have hu_pref_s' : u <+: s' := by
            have := hu_pref.take n
            rw [List.take_of_length_le hu_len] at this
            exact this
          have hv_pref_t' : v <+: t' := by
            have h1 := (hrel (Sum.inl u) (Sum.inl s')).1 hu_pref_s'
            have hu_img : (f (Sum.inl u)).1 = Sum.inl v := by
              have h2 := congrArg (fun z => (f z).1) hu
              rw [f.apply_symm_apply] at h2
              exact h2.symm
            rw [hu_img, ht'] at h1
            exact h1
          have := hv_pref_t'.length_le
          rw [hv_len, ht'_len] at this
          omega
        · exact ih.1 s t hst (Nat.lt_succ_iff.mp hsn_lt)
      · intro s t hst htn
        rcases Nat.eq_or_lt_of_le htn with htn_eq | htn_lt
        · let t' := t.take n
          have ht'_len : t'.length = n := by simp [t', htn_eq]
          have ht'_pref : t' <+: t := List.take_prefix n t
          have ht'_ne : t' ≠ t := by
            intro h
            have := congrArg List.length h
            rw [ht'_len, htn_eq] at this
            exact Nat.ne_of_lt (Nat.lt_succ_self n) this
          obtain ⟨s', hs'⟩ := h_inl_symm t' (by simp)
          have hs'_img : (f (Sum.inl s')).1 = Sum.inl t' := by
            have h1 := congrArg (fun z => (f z).1) hs'
            rw [f.apply_symm_apply] at h1
            exact h1.symm
          have hs'_len : s'.length = n := by
            rw [ih.2 s' t' hs'_img (le_of_eq ht'_len), ht'_len]
          have hs'_pref : s' <+: s := by
            have h1 : leM (Sum.inl t') (Sum.inl t) := ht'_pref
            have h2 := (hrel_symm ⟨Sum.inl t', by simp⟩ (f (Sum.inl s))).1 (by
              have : (f (Sum.inl s)).1 = Sum.inl t := hst
              rw [this]; exact h1)
            rw [hs', f.symm_apply_apply] at h2
            exact h2
          have hs'_ne : s' ≠ s := by
            intro h
            apply ht'_ne
            have h1 := congrArg (fun z => (f z).1) (congrArg Sum.inl h)
            rw [hs'_img, hst] at h1
            exact Sum.inl.inj h1
          have hs_gt : n < s.length := by
            have hle := hs'_pref.length_le
            rw [hs'_len] at hle
            rcases Nat.eq_or_lt_of_le hle with h | h
            · exact False.elim (hs'_ne (hs'_pref.eq_of_length (by omega)))
            · exact h
          by_contra hne_len
          have hs_ge : n + 2 ≤ s.length := by
            have : s.length ≠ n + 1 := by
              intro h
              apply hne_len
              rw [htn_eq, h]
            omega
          let u := s.take (n + 1)
          have hu_len : u.length = n + 1 := by simp [u]; omega
          have hu_pref : u <+: s := List.take_prefix (n + 1) s
          obtain ⟨v, hv⟩ := h_inl u
          have hv_pref : v <+: t := by
            have := (hrel (Sum.inl u) (Sum.inl s)).1 hu_pref
            rw [hv, hst] at this
            exact this
          have hv_ne : v ≠ t := by
            intro h
            have h1 : Sum.inl u = Sum.inl s := f.injective (Subtype.ext (by rw [hv, hst, h]))
            have h2 := congrArg (fun z => match z with | Sum.inl w => w.length | Sum.inr _ => 0) h1
            simp [hu_len] at h2
            omega
          have hv_len : v.length ≤ n := by
            have hle := hv_pref.length_le
            rw [htn_eq] at hle
            rcases Nat.eq_or_lt_of_le hle with h | h
            · exact False.elim (hv_ne (hv_pref.eq_of_length (by omega)))
            · exact Nat.lt_succ_iff.mp h
          have hv_pref_t' : v <+: t' := by
            have := hv_pref.take n
            rw [List.take_of_length_le hv_len] at this
            exact this
          have hu_pref_s' : u <+: s' := by
            have h1 : leM (Sum.inl v) (Sum.inl t') := hv_pref_t'
            have h2 := (hrel_symm ⟨Sum.inl v, by simp⟩ ⟨Sum.inl t', by simp⟩).1 h1
            have hf_v : f.symm ⟨Sum.inl v, by simp⟩ = Sum.inl u := by
              rw [← f.symm_apply_apply (Sum.inl u)]
              congr 1
              exact Subtype.ext hv.symm
            rw [hf_v, hs'] at h2
            exact h2
          have := hu_pref_s'.length_le
          rw [hu_len, hs'_len] at this
          omega
        · exact ih.2 s t hst (Nat.lt_succ_iff.mp htn_lt)
  let zeroPrefix : ℕ → Node := fun n => List.replicate n false
  have h_sn : ∀ n : ℕ, { s : Node // f.symm ⟨Sum.inl (zeroPrefix n), by simp⟩ = Sum.inl s ∧ s.length = n } := by
    intro n
    have hex := h_inl_symm (zeroPrefix n) (by simp)
    refine ⟨Classical.choose hex, Classical.choose_spec hex, ?_⟩
    have h1 := Classical.choose_spec hex
    have h2 : (f (Sum.inl (Classical.choose hex))).1 = Sum.inl (zeroPrefix n) := by
      have := congrArg (fun z => (f z).1) h1
      rw [f.apply_symm_apply] at this
      exact this.symm
    have hlen := (h_len n).2 (Classical.choose hex) (zeroPrefix n) h2 (by simp [zeroPrefix])
    simpa [zeroPrefix] using hlen
  let b : Branch := fun n => (h_sn (n + 1)).1[n]'(by rw [(h_sn (n + 1)).2.2]; exact Nat.lt_succ_self n)
  have hb_pref : ∀ n : ℕ, leM (Sum.inl (h_sn n).1) (Sum.inr b) := by
    intro n i hi
    rw [(h_sn n).2.2] at hi
    have h_le : leM (Sum.inl (h_sn (i + 1)).1) (Sum.inl (h_sn n).1) := by
      have h_zp : zeroPrefix (i + 1) <+: zeroPrefix n := by
        rw [List.prefix_iff_eq_take]
        simp [zeroPrefix, Nat.succ_le_of_lt hi]
      have h_s := (hrel_symm ⟨Sum.inl (zeroPrefix (i + 1)), by simp⟩ ⟨Sum.inl (zeroPrefix n), by simp⟩).1 h_zp
      rw [(h_sn (i + 1)).2.1, (h_sn n).2.1] at h_s
      exact h_s
    have hget := h_le.getElem (by rw [(h_sn (i + 1)).2.2]; exact Nat.lt_succ_self i)
    exact hget.symm
  obtain ⟨b', hb'⟩ := h_inr b
  have hb'_false : ∀ n : ℕ, b' n = false := by
    intro n
    have h1 : leM (f (Sum.inl (h_sn (n + 1)).1)).1 (f (Sum.inr b)).1 := (hrel _ _).1 (hb_pref (n + 1))
    have h2 : (f (Sum.inl (h_sn (n + 1)).1)).1 = Sum.inl (zeroPrefix (n + 1)) := by
      have := congrArg (fun z => (f z).1) (h_sn (n + 1)).2.1
      rw [f.apply_symm_apply] at this
      exact this.symm
    rw [h2, hb'] at h1
    have h3 := h1 n (by simp [zeroPrefix])
    simpa [zeroPrefix] using h3.symm
  have hb'_eq : b' = zeroBranch := funext hb'_false
  have hne := (f (Sum.inr b)).2
  rw [hb', hb'_eq] at hne
  exact hne rfl

def diffFinite (b₁ b₂ : Branch) : Prop :=
  { i : ℕ | b₁ i ≠ b₂ i }.Finite

private lemma diffFinite_symm {b₁ b₂ : Branch} (h : diffFinite b₁ b₂) : diffFinite b₂ b₁ := by
  unfold diffFinite at h ⊢
  have : { i : ℕ | b₂ i ≠ b₁ i } = { i : ℕ | b₁ i ≠ b₂ i } := by
    ext i
    exact ne_comm
  rwa [this]

private lemma countable_diffFinite (b₁ : Branch) : { b₂ : Branch | diffFinite b₁ b₂ }.Countable := by
  have hsub : { b₂ : Branch | diffFinite b₁ b₂ } ⊆
      Set.range (fun F : Finset ℕ => fun i => if i ∈ F then !b₁ i else b₁ i) := by
    intro b₂ hb₂
    refine ⟨hb₂.toFinset, ?_⟩
    funext i
    by_cases hi : b₁ i ≠ b₂ i
    · have : i ∈ hb₂.toFinset := hb₂.mem_toFinset.2 hi
      simp [this]
      cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all
    · have hni : i ∉ hb₂.toFinset := by
        rw [hb₂.mem_toFinset]
        exact hi
      simp [hni]
      exact not_ne_iff.mp hi
  exact (Set.countable_range _).mono hsub

def images (m : MType) : Set NType :=
  match m with
  | Sum.inl _ => { y : NType | ∃ s : Node, y.1 = Sum.inl s }
  | Sum.inr b => { y : NType | ∃ b' : Branch, y.1 = Sum.inr b' ∧ (diffFinite b b' ∨ b' = oneBranch) }

def preimages (n : NType) : Set MType :=
  match n.1 with
  | Sum.inl _ => Set.range Sum.inl
  | Sum.inr b' => { x : MType | ∃ b : Branch, x = Sum.inr b ∧ (diffFinite b' b ∨ b = zeroBranch) }

private lemma images_countable (m : MType) : (images m).Countable := by
  cases m with
  | inl s =>
    have hsub : images (Sum.inl s) ⊆ Set.range (fun t : Node => (⟨Sum.inl t, by simp⟩ : NType)) := by
      rintro ⟨y, hy⟩ ⟨t, ht⟩
      exact ⟨t, Subtype.ext ht.symm⟩
    exact (Set.countable_range _).mono hsub
  | inr b =>
    have hc : ({ b' : Branch | diffFinite b b' ∨ b' = oneBranch } : Set Branch).Countable :=
      (countable_diffFinite b).union (Set.countable_singleton oneBranch)
    have himg : (Sum.inr '' { b' : Branch | diffFinite b b' ∨ b' = oneBranch } : Set MType).Countable :=
      hc.image Sum.inr
    have hpre : (Subtype.val ⁻¹' (Sum.inr '' { b' : Branch | diffFinite b b' ∨ b' = oneBranch }) : Set NType).Countable :=
      himg.preimage Subtype.val_injective
    refine hpre.mono ?_
    rintro ⟨y, hy⟩ ⟨b', hb', hcond⟩
    exact ⟨b', hcond, hb'.symm⟩

private lemma preimages_countable (n : NType) : (preimages n).Countable := by
  rcases n with ⟨x, hx⟩
  cases x with
  | inl s => exact Set.countable_range Sum.inl
  | inr b' =>
    have hc : ({ b : Branch | diffFinite b' b ∨ b = zeroBranch } : Set Branch).Countable :=
      (countable_diffFinite b').union (Set.countable_singleton zeroBranch)
    have himg : (Sum.inr '' { b : Branch | diffFinite b' b ∨ b = zeroBranch } : Set MType).Countable :=
      hc.image Sum.inr
    refine himg.mono ?_
    rintro y ⟨b, rfl, hcond⟩
    exact ⟨b, hcond, rfl⟩

def flipZeroToOne : Node → Node
  | [] => []
  | false :: t => true :: flipZeroToOne t
  | true :: t => false :: t

def flipOneToZero : Node → Node
  | [] => []
  | true :: t => false :: flipOneToZero t
  | false :: t => true :: t

private lemma flipOneToZero_flipZeroToOne (s : Node) : flipOneToZero (flipZeroToOne s) = s := by
  induction s with
  | nil => rfl
  | cons c t ih => cases c <;> simp [flipZeroToOne, flipOneToZero, ih]

private lemma flipZeroToOne_flipOneToZero (s : Node) : flipZeroToOne (flipOneToZero s) = s := by
  induction s with
  | nil => rfl
  | cons c t ih => cases c <;> simp [flipZeroToOne, flipOneToZero, ih]

private lemma flipZeroToOne_length (s : Node) : (flipZeroToOne s).length = s.length := by
  induction s with
  | nil => rfl
  | cons c t ih => cases c <;> simp [flipZeroToOne, ih]

private lemma flipOneToZero_length (s : Node) : (flipOneToZero s).length = s.length := by
  induction s with
  | nil => rfl
  | cons c t ih => cases c <;> simp [flipOneToZero, ih]

private lemma flipZeroToOne_prefix {s₁ s₂ : Node} (h : s₁ <+: s₂) :
    flipZeroToOne s₁ <+: flipZeroToOne s₂ := by
  induction s₁ generalizing s₂ with
  | nil => exact List.nil_prefix
  | cons c t ih =>
    cases s₂ with
    | nil => simp at h
    | cons c' t' =>
      obtain ⟨rfl, ht⟩ := List.cons_prefix_cons.mp h
      cases c <;> simp [flipZeroToOne, ht, ih]

private lemma flipOneToZero_prefix {s₁ s₂ : Node} (h : s₁ <+: s₂) :
    flipOneToZero s₁ <+: flipOneToZero s₂ := by
  induction s₁ generalizing s₂ with
  | nil => exact List.nil_prefix
  | cons c t ih =>
    cases s₂ with
    | nil => simp at h
    | cons c' t' =>
      obtain ⟨rfl, ht⟩ := List.cons_prefix_cons.mp h
      cases c <;> simp [flipOneToZero, ht, ih]

def flipPathToZero (bStar : Branch) (d : ℕ) : Node → Node
  | [] => []
  | x :: t => if x = bStar d then false :: flipPathToZero bStar (d + 1) t else true :: t

def flipZeroToPath (bStar : Branch) (d : ℕ) : Node → Node
  | [] => []
  | x :: t => if x = false then bStar d :: flipZeroToPath bStar (d + 1) t else (!bStar d) :: t

private lemma flipZeroToPath_flipPathToZero (bStar : Branch) (d : ℕ) (s : Node) :
    flipZeroToPath bStar d (flipPathToZero bStar d s) = s := by
  induction s generalizing d with
  | nil => rfl
  | cons x t ih =>
    by_cases hx : x = bStar d
    · simp [flipPathToZero, flipZeroToPath, hx, ih]
    · have hnb : (!bStar d) = x := by
        cases h1 : bStar d <;> cases h2 : x <;> simp_all
      simp [flipPathToZero, flipZeroToPath, hx, hnb]

private lemma flipPathToZero_flipZeroToPath (bStar : Branch) (d : ℕ) (s : Node) :
    flipPathToZero bStar d (flipZeroToPath bStar d s) = s := by
  induction s generalizing d with
  | nil => rfl
  | cons x t ih =>
    by_cases hx : x = false
    · simp [flipZeroToPath, flipPathToZero, hx, ih]
    · simp [flipZeroToPath, flipPathToZero, hx]

private lemma flipPathToZero_length (bStar : Branch) (d : ℕ) (s : Node) :
    (flipPathToZero bStar d s).length = s.length := by
  induction s generalizing d with
  | nil => rfl
  | cons x t ih =>
    by_cases hx : x = bStar d <;> simp [flipPathToZero, hx, ih]

private lemma flipZeroToPath_length (bStar : Branch) (d : ℕ) (s : Node) :
    (flipZeroToPath bStar d s).length = s.length := by
  induction s generalizing d with
  | nil => rfl
  | cons x t ih =>
    by_cases hx : x = false <;> simp [flipZeroToPath, hx, ih]

private lemma flipPathToZero_prefix (bStar : Branch) {d : ℕ} {s₁ s₂ : Node} (h : s₁ <+: s₂) :
    flipPathToZero bStar d s₁ <+: flipPathToZero bStar d s₂ := by
  induction s₁ generalizing d s₂ with
  | nil => exact List.nil_prefix
  | cons x t ih =>
    cases s₂ with
    | nil => simp at h
    | cons x' t' =>
      obtain ⟨rfl, ht⟩ := List.cons_prefix_cons.mp h
      by_cases hx : x = bStar d <;> simp [flipPathToZero, hx, ht, ih]

private lemma flipZeroToPath_prefix (bStar : Branch) {d : ℕ} {s₁ s₂ : Node} (h : s₁ <+: s₂) :
    flipZeroToPath bStar d s₁ <+: flipZeroToPath bStar d s₂ := by
  induction s₁ generalizing d s₂ with
  | nil => exact List.nil_prefix
  | cons x t ih =>
    cases s₂ with
    | nil => simp at h
    | cons x' t' =>
      obtain ⟨rfl, ht⟩ := List.cons_prefix_cons.mp h
      by_cases hx : x = false <;> simp [flipZeroToPath, hx, ht, ih]

def alphaNode (bStar : Branch) : Node → Node
  | [] => []
  | false :: t => true :: flipZeroToOne t
  | true :: t => false :: flipPathToZero bStar 1 t

def alphaNodeInv (bStar : Branch) : Node → Node
  | [] => []
  | true :: t => false :: flipOneToZero t
  | false :: t => true :: flipZeroToPath bStar 1 t

private lemma alphaNodeInv_alphaNode (bStar : Branch) (s : Node) :
    alphaNodeInv bStar (alphaNode bStar s) = s := by
  cases s with
  | nil => rfl
  | cons c t =>
    cases c
    · simp [alphaNode, alphaNodeInv, flipOneToZero_flipZeroToOne]
    · simp [alphaNode, alphaNodeInv, flipZeroToPath_flipPathToZero]

private lemma alphaNode_alphaNodeInv (bStar : Branch) (s : Node) :
    alphaNode bStar (alphaNodeInv bStar s) = s := by
  cases s with
  | nil => rfl
  | cons c t =>
    cases c
    · simp [alphaNode, alphaNodeInv, flipPathToZero_flipZeroToPath]
    · simp [alphaNode, alphaNodeInv, flipZeroToOne_flipOneToZero]

private lemma alphaNode_length (bStar : Branch) (s : Node) :
    (alphaNode bStar s).length = s.length := by
  cases s with
  | nil => rfl
  | cons c t => cases c <;> simp [alphaNode, flipZeroToOne_length, flipPathToZero_length]

private lemma alphaNodeInv_length (bStar : Branch) (s : Node) :
    (alphaNodeInv bStar s).length = s.length := by
  cases s with
  | nil => rfl
  | cons c t => cases c <;> simp [alphaNodeInv, flipOneToZero_length, flipZeroToPath_length]

private lemma alphaNode_prefix {bStar : Branch} {s₁ s₂ : Node} (h : s₁ <+: s₂) :
    alphaNode bStar s₁ <+: alphaNode bStar s₂ := by
  cases s₁ with
  | nil => exact List.nil_prefix
  | cons c t =>
    cases s₂ with
    | nil => simp at h
    | cons c' t' =>
      obtain ⟨rfl, ht⟩ := List.cons_prefix_cons.mp h
      cases c <;> simp [alphaNode, flipZeroToOne_prefix ht, flipPathToZero_prefix bStar ht]

private lemma alphaNodeInv_prefix {bStar : Branch} {s₁ s₂ : Node} (h : s₁ <+: s₂) :
    alphaNodeInv bStar s₁ <+: alphaNodeInv bStar s₂ := by
  cases s₁ with
  | nil => exact List.nil_prefix
  | cons c t =>
    cases s₂ with
    | nil => simp at h
    | cons c' t' =>
      obtain ⟨rfl, ht⟩ := List.cons_prefix_cons.mp h
      cases c <;> simp [alphaNodeInv, flipZeroToPath_prefix bStar ht, flipOneToZero_prefix ht]

def alphaBranch (bStar : Branch) (b : Branch) (n : ℕ) : Bool :=
  (alphaNode bStar (List.ofFn (fun i : Fin (n + 1) => b i)))[n]'(by
    rw [alphaNode_length]; simp)

def alphaBranchInv (bStar : Branch) (b : Branch) (n : ℕ) : Bool :=
  (alphaNodeInv bStar (List.ofFn (fun i : Fin (n + 1) => b i)))[n]'(by
    rw [alphaNodeInv_length]; simp)

private lemma ofFn_prefix (b : Branch) {k m : ℕ} (h : k ≤ m) :
    List.ofFn (fun i : Fin k => b i.1) <+: List.ofFn (fun i : Fin m => b i.1) := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem
  · simp [h]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, List.getElem_take]

private lemma ofFn_alphaBranch (bStar : Branch) (b : Branch) (m : ℕ) :
    List.ofFn (fun i : Fin m => alphaBranch bStar b i.1) =
      alphaNode bStar (List.ofFn (fun i : Fin m => b i.1)) := by
  apply List.ext_getElem
  · simp [alphaNode_length]
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn, alphaBranch]
    have hap := alphaNode_prefix (bStar := bStar) (ofFn_prefix b (Nat.succ_le_of_lt hi1))
    have hget := hap.getElem (i := i) (by rw [alphaNode_length]; simp)
    exact hget

private lemma ofFn_alphaBranchInv (bStar : Branch) (b : Branch) (m : ℕ) :
    List.ofFn (fun i : Fin m => alphaBranchInv bStar b i.1) =
      alphaNodeInv bStar (List.ofFn (fun i : Fin m => b i.1)) := by
  apply List.ext_getElem
  · simp [alphaNodeInv_length]
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn, alphaBranchInv]
    have hap := alphaNodeInv_prefix (bStar := bStar) (ofFn_prefix b (Nat.succ_le_of_lt hi1))
    have hget := hap.getElem (i := i) (by rw [alphaNodeInv_length]; simp)
    exact hget

private lemma alphaBranchInv_alphaBranch (bStar : Branch) (b : Branch) :
    alphaBranchInv bStar (alphaBranch bStar b) = b := by
  funext n
  have h1 : List.ofFn (fun i : Fin (n + 1) => alphaBranchInv bStar (alphaBranch bStar b) i.1) =
      List.ofFn (fun i : Fin (n + 1) => b i.1) := by
    rw [ofFn_alphaBranchInv, ofFn_alphaBranch, alphaNodeInv_alphaNode]
  have h2 := congrArg (fun l : Node => l.getD n false) h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp : n < (List.ofFn (fun i : Fin (n + 1) => alphaBranchInv bStar (alphaBranch bStar b) i.1)).length),
    List.getElem?_eq_getElem (by simp : n < (List.ofFn (fun i : Fin (n + 1) => b i.1)).length),
    Option.getD_some, List.getElem_ofFn] at h2
  exact h2

private lemma alphaBranch_alphaBranchInv (bStar : Branch) (b : Branch) :
    alphaBranch bStar (alphaBranchInv bStar b) = b := by
  funext n
  have h1 : List.ofFn (fun i : Fin (n + 1) => alphaBranch bStar (alphaBranchInv bStar b) i.1) =
      List.ofFn (fun i : Fin (n + 1) => b i.1) := by
    rw [ofFn_alphaBranch, ofFn_alphaBranchInv, alphaNode_alphaNodeInv]
  have h2 := congrArg (fun l : Node => l.getD n false) h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp : n < (List.ofFn (fun i : Fin (n + 1) => alphaBranch bStar (alphaBranchInv bStar b) i.1)).length),
    List.getElem?_eq_getElem (by simp : n < (List.ofFn (fun i : Fin (n + 1) => b i.1)).length),
    Option.getD_some, List.getElem_ofFn] at h2
  exact h2

private lemma alphaBranch_zero (bStar : Branch) :
    alphaBranch bStar zeroBranch = oneBranch := by
  funext n
  have hflip : ∀ k : ℕ, flipZeroToOne (List.replicate k false) = List.replicate k true := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, flipZeroToOne, ih]
  have hof : List.ofFn (fun i : Fin (n + 1) => zeroBranch i.1) = List.replicate (n + 1) false := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_replicate, zeroBranch]
  simp only [alphaBranch, hof, List.replicate_succ, alphaNode, hflip]
  simp [oneBranch, ← List.replicate_succ]

private lemma alphaBranch_bStar (bStar : Branch) (hb0 : bStar 0 = true) :
    alphaBranch bStar bStar = zeroBranch := by
  funext n
  have hflip : ∀ d k : ℕ, flipPathToZero bStar d (List.ofFn (fun i : Fin k => bStar (d + i.1))) =
      List.replicate k false := by
    intro d k
    induction k generalizing d with
    | zero => rfl
    | succ k ih =>
      simp only [List.ofFn_succ, Fin.val_zero, Nat.add_zero, flipPathToZero, ite_true]
      rw [List.replicate_succ]
      congr 1
      convert ih (d + 1) using 2
      ext i
      simp [Nat.add_assoc, Nat.add_comm 1]
  have hof : List.ofFn (fun i : Fin (n + 1) => bStar i.1) =
      true :: List.ofFn (fun i : Fin n => bStar (1 + i.1)) := by
    rw [List.ofFn_succ]
    simp [hb0, Nat.add_comm 1]
  simp only [alphaBranch, hof, alphaNode, hflip]
  simp [zeroBranch, ← List.replicate_succ]

private lemma leM_alpha_iff (bStar : Branch) (s : Node) (b : Branch) :
    leM (Sum.inl s) (Sum.inr b) ↔ leM (Sum.inl (alphaNode bStar s)) (Sum.inr (alphaBranch bStar b)) := by
  constructor
  · intro h i hi
    rw [alphaNode_length] at hi
    have hof : s = List.ofFn (fun j : Fin s.length => b j.1) := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp [h k hk1]
    have h1 := congrArg (alphaNode bStar) hof
    rw [← ofFn_alphaBranch] at h1
    have h2 := congrArg (fun l : Node => l.getD i false) h1
    have hlen1 : i < (alphaNode bStar s).length := by rw [alphaNode_length]; exact hi
    have hlen2 : i < (List.ofFn (fun j : Fin s.length => alphaBranch bStar b j.1)).length := by simp [hi]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
      Option.getD_some, List.getElem_ofFn] at h2
    exact h2
  · intro h i hi
    have hof : alphaNode bStar s = alphaNode bStar (List.ofFn (fun j : Fin s.length => b j.1)) := by
      rw [← ofFn_alphaBranch]
      apply List.ext_getElem
      · simp [alphaNode_length]
      · intro k hk1 hk2
        rw [alphaNode_length] at hk1
        simp [h k (by rw [alphaNode_length]; exact hk1)]
    have h1 := congrArg (alphaNodeInv bStar) hof
    rw [alphaNodeInv_alphaNode, alphaNodeInv_alphaNode] at h1
    have h2 := congrArg (fun l : Node => l.getD i false) h1
    have hlen2 : i < (List.ofFn (fun j : Fin s.length => b j.1)).length := by simp [hi]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlen2,
      Option.getD_some, List.getElem_ofFn] at h2
    exact h2

private lemma flipZeroToOne_diff_of_true (k : ℕ) (s : Node) (hk : k < s.length) (hkt : s[k] = true) :
    ∀ i, k < i → (hi : i < s.length) → (flipZeroToOne s)[i]'(by rw [flipZeroToOne_length]; exact hi) = s[i] := by
  induction k generalizing s with
  | zero =>
    cases s with
    | nil => simp at hk
    | cons c t =>
      simp at hkt
      subst hkt
      intro i hi1 hi2
      cases i with
      | zero => omega
      | succ j => simp [flipZeroToOne]
  | succ k ih =>
    cases s with
    | nil => simp at hk
    | cons c t =>
      cases c
      · intro i hi1 hi2
        cases i with
        | zero => omega
        | succ j =>
          simp only [flipZeroToOne, List.getElem_cons_succ]
          exact ih t (Nat.lt_of_succ_lt_succ hk) hkt j (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)
      · intro i hi1 hi2
        cases i with
        | zero => omega
        | succ j => simp [flipZeroToOne]

private lemma flipPathToZero_diff_of_ne (bStar : Branch) (d k : ℕ) (s : Node)
    (hk : k < s.length) (hkn : s[k] ≠ bStar (d + k)) :
    ∀ i, k < i → (hi : i < s.length) →
      (flipPathToZero bStar d s)[i]'(by rw [flipPathToZero_length]; exact hi) = s[i] := by
  induction k generalizing d s with
  | zero =>
    cases s with
    | nil => simp at hk
    | cons x t =>
      simp at hkn
      intro i hi1 hi2
      cases i with
      | zero => omega
      | succ j => simp [flipPathToZero, hkn]
  | succ k ih =>
    cases s with
    | nil => simp at hk
    | cons x t =>
      by_cases hx : x = bStar d
      · intro i hi1 hi2
        cases i with
        | zero => omega
        | succ j =>
          simp only [flipPathToZero, hx, ite_true, List.getElem_cons_succ]
          refine ih (d + 1) t (Nat.lt_of_succ_lt_succ hk) ?_ j (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)
          simpa [Nat.add_assoc, Nat.add_comm 1] using hkn
      · intro i hi1 hi2
        cases i with
        | zero => omega
        | succ j => simp [flipPathToZero, hx]

private lemma alphaBranch_diffFinite (bStar : Branch) (hb0 : bStar 0 = true)
    (b : Branch) (hbz : b ≠ zeroBranch) (hbs : b ≠ bStar) :
    diffFinite b (alphaBranch bStar b) := by
  cases hb_zero : b 0 with
  | false =>
    have hex : ∃ k : ℕ, 0 < k ∧ b k = true := by
      by_contra h
      push Not at h
      apply hbz
      funext i
      cases i with
      | zero => exact hb_zero
      | succ j =>
        cases hbj : b (j + 1)
        · rfl
        · exact absurd hbj (h (j + 1) (Nat.succ_pos j))
    obtain ⟨k, hkpos, hkb⟩ := hex
    refine (Finset.finite_toSet (Finset.range (k + 1))).subset ?_
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hik
    have hki : k < i := by omega
    have hof : List.ofFn (fun j : Fin (i + 1) => b j.1) =
        false :: List.ofFn (fun j : Fin i => b (j.1 + 1)) := by
      rw [List.ofFn_succ]
      simp [hb_zero]
    rcases i with _ | i'
    · omega
    · have hkb' : (List.ofFn (fun j : Fin (i' + 1) => b (j.1 + 1)))[k - 1]'(by simp; omega) = true := by
        simp only [List.getElem_ofFn]
        rw [show (k - 1) + 1 = k by omega]
        exact hkb
      have hfl := flipZeroToOne_diff_of_true (k - 1) (List.ofFn (fun j : Fin (i' + 1) => b (j.1 + 1)))
        (by simp; omega) hkb' i' (by omega) (by simp)
      have heq : alphaBranch bStar b (i' + 1) = b (i' + 1) := by
        simp only [alphaBranch, hof, alphaNode, List.getElem_cons_succ]
        rw [hfl, List.getElem_ofFn]
      exact hi heq.symm
  | true =>
    have hex : ∃ k : ℕ, 0 < k ∧ b k ≠ bStar k := by
      by_contra h
      push Not at h
      apply hbs
      funext i
      cases i with
      | zero => rw [hb_zero, hb0]
      | succ j => exact h (j + 1) (Nat.succ_pos j)
    obtain ⟨k, hkpos, hkb⟩ := hex
    refine (Finset.finite_toSet (Finset.range (k + 1))).subset ?_
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hik
    have hki : k < i := by omega
    have hof : List.ofFn (fun j : Fin (i + 1) => b j.1) =
        true :: List.ofFn (fun j : Fin i => b (j.1 + 1)) := by
      rw [List.ofFn_succ]
      simp [hb_zero]
    rcases i with _ | i'
    · omega
    · have hkb' : (List.ofFn (fun j : Fin (i' + 1) => b (j.1 + 1)))[k - 1]'(by simp; omega) ≠ bStar (1 + (k - 1)) := by
        simp only [List.getElem_ofFn]
        rw [show (k - 1) + 1 = k by omega, show 1 + (k - 1) = k by omega]
        exact hkb
      have hfl := flipPathToZero_diff_of_ne bStar 1 (k - 1) (List.ofFn (fun j : Fin (i' + 1) => b (j.1 + 1)))
        (by simp; omega) hkb' i' (by omega) (by simp)
      have heq : alphaBranch bStar b (i' + 1) = b (i' + 1) := by
        simp only [alphaBranch, hof, alphaNode, List.getElem_cons_succ]
        rw [hfl, List.getElem_ofFn]
      exact hi heq.symm

def swapNode (s : Node) (b₁ b₂ : Branch) (t : Node) : Node :=
  if s <+: t then
    List.ofFn (fun i : Fin t.length =>
      if i.1 < s.length then t[i]
      else if b₁ i.1 = b₂ i.1 then t[i] else !t[i])
  else t

def swapBranch (s : Node) (b₁ b₂ : Branch) (b : Branch) : Branch :=
  if ∀ i (hi : i < s.length), s[i] = b i then
    fun i => if i < s.length then b i else if b₁ i = b₂ i then b i else !b i
  else b

private lemma swapNode_of_pos {s t : Node} (b₁ b₂ : Branch) (h : s <+: t) :
    swapNode s b₁ b₂ t = List.ofFn (fun i : Fin t.length =>
      if i.1 < s.length then t[i]
      else if b₁ i.1 = b₂ i.1 then t[i] else !t[i]) := if_pos h

private lemma swapNode_of_neg {s t : Node} (b₁ b₂ : Branch) (h : ¬ s <+: t) :
    swapNode s b₁ b₂ t = t := if_neg h

private lemma swapBranch_of_pos {s : Node} (b₁ b₂ b : Branch) (h : ∀ i (hi : i < s.length), s[i] = b i) :
    swapBranch s b₁ b₂ b = fun i => if i < s.length then b i else if b₁ i = b₂ i then b i else !b i := if_pos h

private lemma swapBranch_of_neg {s : Node} (b₁ b₂ b : Branch) (h : ¬ ∀ i (hi : i < s.length), s[i] = b i) :
    swapBranch s b₁ b₂ b = b := if_neg h

private lemma swapNode_length (s : Node) (b₁ b₂ : Branch) (t : Node) :
    (swapNode s b₁ b₂ t).length = t.length := by
  by_cases h : s <+: t <;> simp [swapNode, h]

private lemma swapNode_prefix_self {s : Node} (b₁ b₂ : Branch) {t : Node} :
    s <+: swapNode s b₁ b₂ t ↔ s <+: t := by
  by_cases h : s <+: t
  · simp only [swapNode, h, ite_true, iff_true]
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem
    · simp [h.length_le]
    · intro i hi1 hi2
      simp only [List.getElem_take, List.getElem_ofFn]
      simp [hi1, h.getElem hi1]
  · simp [swapNode, h]

private lemma swapNode_invol (s : Node) (b₁ b₂ : Branch) (t : Node) :
    swapNode s b₁ b₂ (swapNode s b₁ b₂ t) = t := by
  by_cases h : s <+: t
  · have h' : s <+: swapNode s b₁ b₂ t := (swapNode_prefix_self b₁ b₂).2 h
    rw [swapNode_of_pos b₁ b₂ h']
    apply List.ext_getElem
    · simp [swapNode_length]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]
      simp only [swapNode_of_pos b₁ b₂ h]
      by_cases hi : i < s.length
      · simp [hi]
      · by_cases hbb : b₁ i = b₂ i <;> simp [hi, hbb]
  · have h' : ¬ (s <+: swapNode s b₁ b₂ t) := by rw [swapNode_prefix_self]; exact h
    rw [swapNode_of_neg b₁ b₂ h', swapNode_of_neg b₁ b₂ h]

private lemma swapBranch_ext_self {s : Node} (b₁ b₂ : Branch) {b : Branch} :
    (∀ i (hi : i < s.length), s[i] = swapBranch s b₁ b₂ b i) ↔ (∀ i (hi : i < s.length), s[i] = b i) := by
  by_cases h : ∀ i (hi : i < s.length), s[i] = b i
  · rw [swapBranch_of_pos b₁ b₂ b h]
    exact ⟨fun _ => h, fun _ i hi => by simp [hi, h i hi]⟩
  · rw [swapBranch_of_neg b₁ b₂ b h]

private lemma swapBranch_invol (s : Node) (b₁ b₂ : Branch) (b : Branch) :
    swapBranch s b₁ b₂ (swapBranch s b₁ b₂ b) = b := by
  by_cases h : ∀ i (hi : i < s.length), s[i] = b i
  · have h' : ∀ i (hi : i < s.length), s[i] = swapBranch s b₁ b₂ b i :=
      (swapBranch_ext_self b₁ b₂).2 h
    funext i
    rw [swapBranch_of_pos b₁ b₂ _ h', swapBranch_of_pos b₁ b₂ b h]
    by_cases hi : i < s.length
    · simp [hi]
    · by_cases hbb : b₁ i = b₂ i <;> simp [hi, hbb]
  · have h' : ¬ ∀ i (hi : i < s.length), s[i] = swapBranch s b₁ b₂ b i := by
      rw [swapBranch_ext_self]; exact h
    rw [swapBranch_of_neg b₁ b₂ _ h', swapBranch_of_neg b₁ b₂ b h]

private lemma swapBranch_apply_left (s : Node) (b₁ b₂ : Branch)
    (h₁ : leM (Sum.inl s) (Sum.inr b₁)) (h₂ : leM (Sum.inl s) (Sum.inr b₂)) :
    swapBranch s b₁ b₂ b₁ = b₂ := by
  funext i
  rw [swapBranch_of_pos b₁ b₂ b₁ h₁]
  dsimp only
  by_cases hi : i < s.length
  · rw [if_pos hi]
    exact (h₁ i hi).symm.trans (h₂ i hi)
  · rw [if_neg hi]
    by_cases hbb : b₁ i = b₂ i
    · rw [if_pos hbb, hbb]
    · rw [if_neg hbb]
      cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all

def swapM (s : Node) (b₁ b₂ : Branch) (x : MType) : MType :=
  match x with
  | Sum.inl t => Sum.inl (swapNode s b₁ b₂ t)
  | Sum.inr b => Sum.inr (swapBranch s b₁ b₂ b)

private lemma swapM_invol (s : Node) (b₁ b₂ : Branch) (x : MType) :
    swapM s b₁ b₂ (swapM s b₁ b₂ x) = x := by
  cases x <;> simp [swapM, swapNode_invol, swapBranch_invol]

private lemma swapM_leM {s : Node} {b₁ b₂ : Branch} {x y : MType} :
    leM x y → leM (swapM s b₁ b₂ x) (swapM s b₁ b₂ y) := by
  cases x with
  | inl t₁ =>
    cases y with
    | inl t₂ =>
      intro hpref
      simp only [swapM, leM] at hpref ⊢
      rw [List.prefix_iff_eq_take]
      apply List.ext_getElem
      · simp [swapNode_length, hpref.length_le]
      · intro i hi1 hi2
        rw [swapNode_length] at hi1
        simp only [List.getElem_take]
        by_cases hs1 : s <+: t₁
        · have hs2 : s <+: t₂ := hs1.trans hpref
          simp only [swapNode_of_pos b₁ b₂ hs1, swapNode_of_pos b₁ b₂ hs2, List.getElem_ofFn]
          have hget := hpref.getElem hi1
          by_cases his : i < s.length
          · simp [his, hget]
          · by_cases hbb : b₁ i = b₂ i <;> simp [his, hbb, hget]
        · by_cases hs2 : s <+: t₂
          · have hlt : t₁.length < s.length := by
              by_contra hle
              apply hs1
              rw [List.prefix_iff_eq_take]
              apply List.ext_getElem
              · simp [Nat.not_lt.mp hle]
              · intro j hj1 hj2
                simp only [List.getElem_take]
                rw [hs2.getElem hj1, ← hpref.getElem (lt_of_lt_of_le hj1 (Nat.not_lt.mp hle))]
            simp only [swapNode_of_neg b₁ b₂ hs1, swapNode_of_pos b₁ b₂ hs2, List.getElem_ofFn]
            have his : i < s.length := lt_trans hi1 hlt
            simp [his, hpref.getElem hi1]
          · simp [swapNode_of_neg b₁ b₂ hs1, swapNode_of_neg b₁ b₂ hs2, hpref.getElem hi1]
    | inr b =>
      intro hb
      simp only [swapM, leM] at hb ⊢
      intro i hi
      rw [swapNode_length] at hi
      by_cases hs1 : s <+: t₁
      · have hs_b : ∀ j (hj : j < s.length), s[j] = b j := fun j hj => by
          rw [hs1.getElem hj, hb j (lt_of_lt_of_le hj hs1.length_le)]
        simp only [swapNode_of_pos b₁ b₂ hs1, swapBranch_of_pos b₁ b₂ b hs_b, List.getElem_ofFn]
        by_cases his : i < s.length
        · simp [his, hb i hi]
        · by_cases hbb : b₁ i = b₂ i <;> simp [his, hbb, hb i hi]
      · by_cases hs_b : ∀ j (hj : j < s.length), s[j] = b j
        · have hlt : t₁.length < s.length := by
            by_contra hle
            apply hs1
            rw [List.prefix_iff_eq_take]
            apply List.ext_getElem
            · simp [Nat.not_lt.mp hle]
            · intro j hj1 hj2
              simp only [List.getElem_take]
              rw [hs_b j hj1, hb j (lt_of_lt_of_le hj1 (Nat.not_lt.mp hle))]
          simp only [swapNode_of_neg b₁ b₂ hs1, swapBranch_of_pos b₁ b₂ b hs_b]
          have his : i < s.length := lt_trans hi hlt
          simp [his, hb i hi]
        · simp [swapNode_of_neg b₁ b₂ hs1, swapBranch_of_neg b₁ b₂ b hs_b, hb i hi]
  | inr b =>
    cases y with
    | inl t => intro h; exact False.elim h
    | inr b' =>
      intro h
      have : b = b' := h
      subst this
      rfl

def swapEquivM (s : Node) (b₁ b₂ : Branch) : L.Equiv MType MType where
  toFun := swapM s b₁ b₂
  invFun := swapM s b₁ b₂
  left_inv := swapM_invol s b₁ b₂
  right_inv := swapM_invol s b₁ b₂
  map_fun' {n} f := Empty.elim f
  map_rel' {n} r v := match n, r with
    | 2, LRel.le => by
      change leM (swapM s b₁ b₂ (v 0)) (swapM s b₁ b₂ (v 1)) ↔ leM (v 0) (v 1)
      exact ⟨fun h => by
          have h' := swapM_leM (s := s) (b₁ := b₁) (b₂ := b₂) h
          simpa [swapM_invol] using h',
        fun h => swapM_leM h⟩

def swapEquivN (s : Node) (b₁ b₂ : Branch)
    (hs : ¬ ∀ i (hi : i < s.length), s[i] = zeroBranch i) : L.Equiv NType NType where
  toFun x := ⟨swapM s b₁ b₂ x.1, by
    intro h
    have h0 : swapM s b₁ b₂ (Sum.inr zeroBranch) = Sum.inr zeroBranch := by
      simp [swapM, swapBranch_of_neg b₁ b₂ zeroBranch hs]
    have h1 := congrArg (swapM s b₁ b₂) h
    rw [swapM_invol, h0] at h1
    exact x.2 h1⟩
  invFun x := ⟨swapM s b₁ b₂ x.1, by
    intro h
    have h0 : swapM s b₁ b₂ (Sum.inr zeroBranch) = Sum.inr zeroBranch := by
      simp [swapM, swapBranch_of_neg b₁ b₂ zeroBranch hs]
    have h1 := congrArg (swapM s b₁ b₂) h
    rw [swapM_invol, h0] at h1
    exact x.2 h1⟩
  left_inv x := Subtype.ext (swapM_invol s b₁ b₂ x.1)
  right_inv x := Subtype.ext (swapM_invol s b₁ b₂ x.1)
  map_fun' {n} f := Empty.elim f
  map_rel' {n} r v := match n, r with
    | 2, LRel.le => by
      change leM (swapM s b₁ b₂ (v 0).1) (swapM s b₁ b₂ (v 1).1) ↔ leM (v 0).1 (v 1).1
      exact ⟨fun h => by
          have h' := swapM_leM (s := s) (b₁ := b₁) (b₂ := b₂) h
          simpa [swapM_invol] using h',
        fun h => swapM_leM h⟩

private lemma exists_bStar (A : Set MType) (hA : Cardinal.mk A < Cardinal.mk (ℕ → Bool)) :
    let D : Set Branch := Set.range (fun s : Node => fun i => if h : i < s.length then s[i] else decide (i = s.length))
    ∃ bStar : Branch, bStar 0 = true ∧ Sum.inr bStar ∉ A ∧ bStar ∉ D := by
  intro D
  by_contra h
  push Not at h
  have hsub : { b : Branch | b 0 = true } ⊆ { b : Branch | Sum.inr b ∈ A } ∪ D := by
    intro b hb0
    by_cases hA_mem : Sum.inr b ∈ A
    · exact Or.inl hA_mem
    · exact Or.inr (h b hb0 hA_mem)
  have h1 : Cardinal.mk (ℕ → Bool) ≤ Cardinal.mk { b : Branch | b 0 = true } := by
    refine Cardinal.mk_le_of_injective (f := fun b => ⟨fun i => match i with | 0 => true | k + 1 => b k, rfl⟩) ?_
    intro b₁ b₂ hbb
    funext k
    have := congrArg (fun z => z.1 (k + 1)) hbb
    simpa using this
  have h2 : Cardinal.mk { b : Branch | Sum.inr b ∈ A } ≤ Cardinal.mk A := by
    refine Cardinal.mk_le_of_injective (f := fun b => ⟨Sum.inr b.1, b.2⟩) ?_
    intro b₁ b₂ hbb
    exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val hbb))
  have hD_cnt : D.Countable := Set.countable_range _
  have h3 : Cardinal.mk D ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.2 hD_cnt
  have h_lt1 : Cardinal.mk { b : Branch | Sum.inr b ∈ A } < Cardinal.mk (ℕ → Bool) :=
    lt_of_le_of_lt h2 hA
  have h_lt2 : Cardinal.mk D < Cardinal.mk (ℕ → Bool) :=
    lt_of_le_of_lt h3 aleph0_lt_card_branch
  have h_sum := Cardinal.add_lt_of_lt (le_of_lt aleph0_lt_card_branch) h_lt1 h_lt2
  have h_union := le_trans (Cardinal.mk_le_mk_of_subset hsub) (Cardinal.mk_union_le _ _)
  exact not_lt_of_ge (le_trans h1 h_union) h_sum

private lemma inr_mem_X_of_mem {X : Set Branch} {b : Branch}
    (h : (Sum.inr b : MType) ∈ Set.range Sum.inl ∪ (Sum.inr '' X)) : b ∈ X := by
  rcases h with ⟨t, ht⟩ | ⟨b', hb', hbeq⟩
  · exact absurd ht (by simp)
  · cases Sum.inr.inj hbeq
    exact hb'

section
open Classical
private noncomputable def nodeBound (b₁ : Branch) : MType → ℕ
  | Sum.inl t => t.length + 1
  | Sum.inr b =>
    if h : b = b₁ then 0
    else
      let hex : ∃ k, b k ≠ b₁ k := by
        by_contra h'
        push Not at h'
        exact h (funext h')
      Classical.choose hex + 1

private lemma nodeBound_inl (b₁ : Branch) (t : Node) : nodeBound b₁ (Sum.inl t) = t.length + 1 := rfl

private lemma nodeBound_inr {b₁ b : Branch} (hne : b ≠ b₁) :
    ∃ k < nodeBound b₁ (Sum.inr b), b k ≠ b₁ k := by
  have hex : ∃ k, b k ≠ b₁ k := by
    by_contra h'
    push Not at h'
    exact hne (funext h')
  refine ⟨Classical.choose hex, ?_, Classical.choose_spec hex⟩
  simp only [nodeBound, dif_neg hne]
  exact Nat.lt_succ_self _
end

end OMA.Mo508003

theorem OMA.solution : type_of% @OMA.S_mo_508003.main := by
  open OMA.Mo508003 FirstOrder Language in
  refine ⟨L, MType, NType, instStructureM, instStructureN, ?_, ?_, card_M_eq, card_N_eq, ?_, not_equiv_M_N⟩
  · have : IsEmpty (Σ n : ℕ, L.Functions n) := ⟨fun ⟨_, f⟩ => Empty.elim f⟩
    infer_instance
  · have he : (Σ n : ℕ, L.Relations n) ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨2, LRel.le⟩
        left_inv := fun ⟨n, r⟩ => by cases r; rfl
        right_inv := fun _ => rfl }
    exact he.injective.countable
  · refine ⟨images, preimages, images_countable, preimages_countable, ?_⟩
    intro A B hA _hB
    let D : Set Branch := Set.range (fun s : Node => fun i => if h : i < s.length then s[i] else decide (i = s.length))
    obtain ⟨bStar, hbStar0, hbStarA, hbStarD⟩ := exists_bStar A hA
    let A_branches : Set Branch := { b : Branch | Sum.inr b ∈ A }
    let B_branches : Set Branch := { b : Branch | ∃ h : Sum.inr b ≠ Sum.inr zeroBranch, ⟨Sum.inr b, h⟩ ∈ B }
    let X : Set Branch := A_branches ∪ (alphaBranchInv bStar '' B_branches) ∪ D
    let Y : Set Branch := alphaBranch bStar '' X
    have hD_dense : ∀ s : Node, ∃ b ∈ D, leM (Sum.inl s) (Sum.inr b) := by
      intro s
      refine ⟨fun i => if h : i < s.length then s[i] else decide (i = s.length), ⟨s, rfl⟩, ?_⟩
      intro i hi
      simp [hi]
    have hbStar_not_X : bStar ∉ X := by
      rintro ((h1 | ⟨b', hb', h2⟩) | h3)
      · exact hbStarA h1
      · have h_ab : alphaBranch bStar (alphaBranchInv bStar b') = b' := alphaBranch_alphaBranchInv bStar b'
        rw [h2, alphaBranch_bStar bStar hbStar0] at h_ab
        rcases hb' with ⟨hne, _⟩
        exact hne (congrArg Sum.inr h_ab.symm)
      · exact hbStarD h3
    have hzero_not_Y : zeroBranch ∉ Y := by
      rintro ⟨b, hbX, h_eq⟩
      have hb_eq : b = bStar := by
        have := congrArg (alphaBranchInv bStar) h_eq
        rw [alphaBranchInv_alphaBranch, ← alphaBranch_bStar bStar hbStar0, alphaBranchInv_alphaBranch] at this
        exact this
      rw [hb_eq] at hbX
      exact hbStar_not_X hbX
    let S_set : Set MType := Set.range Sum.inl ∪ (Sum.inr '' X)
    let T_set : Set NType := { y : NType | y.1 ∈ Set.range Sum.inl ∪ (Sum.inr '' Y) }
    let S_sub : L.Substructure MType :=
      { carrier := S_set
        fun_mem := fun f => Empty.elim f }
    let T_sub : L.Substructure NType :=
      { carrier := T_set
        fun_mem := fun f => Empty.elim f }
    have hS_elem : S_sub.IsElementary := by
      refine Substructure.isElementary_of_exists S_sub ?_
      intro n φ x a hφ
      by_cases ha : a ∈ S_set
      · exact ⟨⟨a, ha⟩, hφ⟩
      · cases a with
        | inl t => exact False.elim (ha (Or.inl ⟨t, rfl⟩))
        | inr b₁ =>
          have hb₁_not_X : b₁ ∉ X := fun h => ha (Or.inr ⟨b₁, h, rfl⟩)
          let len_j : Fin n → ℕ := fun j => nodeBound b₁ (x j).1
          let m : ℕ := Finset.univ.sup len_j
          let s : Node := List.ofFn (fun i : Fin m => b₁ i.1)
          have hs_b₁ : leM (Sum.inl s) (Sum.inr b₁) := by
            intro i hi
            simp [s] at hi
            simp [s]
          obtain ⟨b₂, hb₂D, hs_b₂⟩ := hD_dense s
          have hb₂X : b₂ ∈ X := Or.inr hb₂D
          let σ : L.Equiv MType MType := swapEquivM s b₁ b₂
          have hσ_fix : ∀ j : Fin n, σ (x j).1 = (x j).1 := by
            intro j
            change swapM s b₁ b₂ (x j).1 = (x j).1
            cases hxj : (x j).1 with
            | inl t_j =>
              have hle : len_j j ≤ m := Finset.le_sup (Finset.mem_univ j)
              dsimp only [len_j] at hle
              rw [hxj, nodeBound_inl] at hle
              have hlt : t_j.length < s.length := by simp [s]; omega
              have hnp : ¬ (s <+: t_j) := fun hp => absurd hp.length_le (not_le_of_gt hlt)
              simp only [swapM, swapNode_of_neg b₁ b₂ hnp]
            | inr b_j =>
              have hne : b_j ≠ b₁ := fun heq => hb₁_not_X (heq ▸ inr_mem_X_of_mem (hxj ▸ (x j).2))
              obtain ⟨k, hk_lt, hk_spec⟩ := nodeBound_inr hne
              have hle : len_j j ≤ m := Finset.le_sup (Finset.mem_univ j)
              dsimp only [len_j] at hle
              rw [hxj] at hle
              have hkm : k < s.length := by simp [s]; omega
              have hnex : ¬ ∀ i (hi : i < s.length), s[i] = b_j i := by
                intro hall
                have := hall k hkm
                simp [s] at this
                exact hk_spec this.symm
              simp only [swapM, swapBranch_of_neg b₁ b₂ b_j hnex]
          have hσ_a : σ (Sum.inr b₁) = Sum.inr b₂ := by
            change swapM s b₁ b₂ (Sum.inr b₁) = Sum.inr b₂
            simp only [swapM, swapBranch_apply_left s b₁ b₂ hs_b₁ hs_b₂]
          have h_elem := σ.toElementaryEmbedding.map_boundedFormula φ default (Fin.snoc (Subtype.val ∘ x) (Sum.inr b₁))
          have h_emb : (⇑σ.toElementaryEmbedding : MType → MType) = ⇑σ := rfl
          have h_vec : σ ∘ Fin.snoc (Subtype.val ∘ x) (Sum.inr b₁) = Fin.snoc (Subtype.val ∘ x) (Sum.inr b₂) := by
            funext i
            cases i using Fin.lastCases with
            | last => simp [hσ_a]
            | cast j => simp [hσ_fix j]
          rw [h_emb, h_vec] at h_elem
          have hφ' : φ.Realize (@default (Empty → MType) Unique.instInhabited) (Fin.snoc (Subtype.val ∘ x) (Sum.inr b₂)) := by
            have h1 : φ.Realize (⇑σ ∘ default) (Fin.snoc (Subtype.val ∘ x) (Sum.inr b₂)) := h_elem.2 (by
              convert hφ)
            convert h1
          exact ⟨⟨Sum.inr b₂, Or.inr ⟨b₂, hb₂X, rfl⟩⟩, hφ'⟩
    have hT_elem : T_sub.IsElementary := by
      refine Substructure.isElementary_of_exists T_sub ?_
      intro n φ x a hφ
      by_cases ha : a ∈ T_set
      · exact ⟨⟨a, ha⟩, hφ⟩
      · rcases a with ⟨a_val, ha_nz⟩
        cases a_val with
        | inl t => exact False.elim (ha (Or.inl ⟨t, rfl⟩))
        | inr b₁ =>
          have hb₁_nz : b₁ ≠ zeroBranch := fun h => ha_nz (congrArg Sum.inr h)
          have hb₁_not_Y : b₁ ∉ Y := fun h => ha (Or.inr ⟨b₁, h, rfl⟩)
          have hex_zero : ∃ k_z, b₁ k_z ≠ zeroBranch k_z := by
            by_contra h; push Not at h; exact hb₁_nz (funext h)
          let k_z := Classical.choose hex_zero
          have hk_z : b₁ k_z ≠ zeroBranch k_z := Classical.choose_spec hex_zero
          let len_j : Fin n → ℕ := fun j => nodeBound b₁ (x j).1.1
          let m : ℕ := max (k_z + 1) (Finset.univ.sup len_j)
          let s : Node := List.ofFn (fun i : Fin m => b₁ i.1)
          have hs_b₁ : leM (Sum.inl s) (Sum.inr b₁) := by
            intro i hi; simp [s] at hi; simp [s]
          have hs_nz : ¬ ∀ i (hi : i < s.length), s[i] = zeroBranch i := by
            intro hall
            have hkm : k_z < s.length := by simp [s, m]
            have := hall k_z hkm
            simp [s] at this
            exact hk_z this
          obtain ⟨b_pre, hb_pre_D, hs_b_pre⟩ := hD_dense (alphaNodeInv bStar s)
          let b₂ := alphaBranch bStar b_pre
          have hb₂Y : b₂ ∈ Y := ⟨b_pre, Or.inr hb_pre_D, rfl⟩
          have hs_b₂ : leM (Sum.inl s) (Sum.inr b₂) := by
            have := (leM_alpha_iff bStar (alphaNodeInv bStar s) b_pre).1 hs_b_pre
            rwa [alphaNode_alphaNodeInv] at this
          have hb₂_nz : (Sum.inr b₂ : MType) ≠ Sum.inr zeroBranch := by
            intro h
            exact hzero_not_Y (Sum.inr.inj h ▸ hb₂Y)
          let τ : L.Equiv NType NType := swapEquivN s b₁ b₂ hs_nz
          have hτ_fix : ∀ j : Fin n, τ (x j).1 = (x j).1 := by
            intro j
            apply Subtype.ext
            change swapM s b₁ b₂ (x j).1.1 = (x j).1.1
            cases hxj : (x j).1.1 with
            | inl t_j =>
              have hle : len_j j ≤ Finset.univ.sup len_j := Finset.le_sup (Finset.mem_univ j)
              dsimp only [len_j] at hle
              rw [hxj, nodeBound_inl] at hle
              have hlt : t_j.length < s.length := by
                simp only [s, m, List.length_ofFn]
                exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans hle (le_max_right _ _))
              have hnp : ¬ (s <+: t_j) := fun hp => absurd hp.length_le (not_le_of_gt hlt)
              simp only [swapM, swapNode_of_neg b₁ b₂ hnp]
            | inr b_j =>
              have hne : b_j ≠ b₁ := fun heq => hb₁_not_Y (heq ▸ inr_mem_X_of_mem (hxj ▸ (x j).2))
              obtain ⟨k, hk_lt, hk_spec⟩ := nodeBound_inr hne
              have hle : len_j j ≤ Finset.univ.sup len_j := Finset.le_sup (Finset.mem_univ j)
              dsimp only [len_j] at hle
              rw [hxj] at hle
              have hkm : k < s.length := by
                simp only [s, m, List.length_ofFn]
                exact lt_of_lt_of_le hk_lt (le_trans hle (le_max_right _ _))
              have hnex : ¬ ∀ i (hi : i < s.length), s[i] = b_j i := by
                intro hall
                have := hall k hkm
                simp [s] at this
                exact hk_spec this.symm
              simp only [swapM, swapBranch_of_neg b₁ b₂ b_j hnex]
          have hτ_a : τ ⟨Sum.inr b₁, ha_nz⟩ = ⟨Sum.inr b₂, hb₂_nz⟩ := by
            apply Subtype.ext
            change swapM s b₁ b₂ (Sum.inr b₁) = Sum.inr b₂
            simp only [swapM, swapBranch_apply_left s b₁ b₂ hs_b₁ hs_b₂]
          have h_elem := τ.toElementaryEmbedding.map_boundedFormula φ default (Fin.snoc (Subtype.val ∘ x) ⟨Sum.inr b₁, ha_nz⟩)
          have h_emb : (⇑τ.toElementaryEmbedding : NType → NType) = ⇑τ := rfl
          have h_vec : τ ∘ Fin.snoc (Subtype.val ∘ x) ⟨Sum.inr b₁, ha_nz⟩ = Fin.snoc (Subtype.val ∘ x) ⟨Sum.inr b₂, hb₂_nz⟩ := by
            funext i
            cases i using Fin.lastCases with
            | last => simp [hτ_a]
            | cast j => simp [hτ_fix j]
          rw [h_emb, h_vec] at h_elem
          have hφ' : φ.Realize (@default (Empty → NType) Unique.instInhabited) (Fin.snoc (Subtype.val ∘ x) ⟨Sum.inr b₂, hb₂_nz⟩) := by
            have h1 : φ.Realize (⇑τ ∘ default) (Fin.snoc (Subtype.val ∘ x) ⟨Sum.inr b₂, hb₂_nz⟩) := h_elem.2 (by
              convert hφ)
            convert h1
          exact ⟨⟨⟨Sum.inr b₂, hb₂_nz⟩, Or.inr ⟨b₂, hb₂Y, rfl⟩⟩, hφ'⟩
    let S_elem : L.ElementarySubstructure MType := ⟨S_sub, hS_elem⟩
    let T_elem : L.ElementarySubstructure NType := ⟨T_sub, hT_elem⟩
    refine ⟨S_elem, T_elem, ?_, ?_, ?_⟩
    · intro x hx
      cases x with
      | inl s => exact Or.inl ⟨s, rfl⟩
      | inr b => exact Or.inr ⟨b, Or.inl (Or.inl hx), rfl⟩
    · rintro ⟨y, hy⟩ hyB
      cases y with
      | inl s => exact Or.inl ⟨s, rfl⟩
      | inr b' =>
        have hb'_B : b' ∈ B_branches := ⟨hy, hyB⟩
        exact Or.inr ⟨b', ⟨alphaBranchInv bStar b', Or.inl (Or.inr ⟨b', hb'_B, rfl⟩), alphaBranch_alphaBranchInv bStar b'⟩, rfl⟩
    · let toFunAux : (x : MType) → x ∈ S_set → T_elem := fun x hx =>
        match x with
        | Sum.inl s => ⟨⟨Sum.inl (alphaNode bStar s), by simp⟩, Or.inl ⟨alphaNode bStar s, rfl⟩⟩
        | Sum.inr b =>
          have hbX : b ∈ X := inr_mem_X_of_mem hx
          have hbnz : (Sum.inr (alphaBranch bStar b) : MType) ≠ Sum.inr zeroBranch :=
            fun h => hzero_not_Y (Sum.inr.inj h ▸ ⟨b, hbX, rfl⟩)
          ⟨⟨Sum.inr (alphaBranch bStar b), hbnz⟩, Or.inr ⟨alphaBranch bStar b, ⟨b, hbX, rfl⟩, rfl⟩⟩
      let invFunAux : (y : MType) → y ∈ Set.range Sum.inl ∪ (Sum.inr '' Y) → S_elem := fun y hy =>
        match y with
        | Sum.inl t => ⟨Sum.inl (alphaNodeInv bStar t), Or.inl ⟨alphaNodeInv bStar t, rfl⟩⟩
        | Sum.inr b' =>
          have hb'Y : b' ∈ Y := inr_mem_X_of_mem hy
          have hinvX : alphaBranchInv bStar b' ∈ X := by
            rcases hb'Y with ⟨b, hbX, rfl⟩
            rwa [alphaBranchInv_alphaBranch]
          ⟨Sum.inr (alphaBranchInv bStar b'), Or.inr ⟨alphaBranchInv bStar b', hinvX, rfl⟩⟩
      let toFun : S_elem → T_elem := fun x => toFunAux x.1 x.2
      let invFun : T_elem → S_elem := fun y => invFunAux y.1.1 y.2
      let e : L.Equiv S_elem T_elem :=
        { toFun := toFun
          invFun := invFun
          left_inv := fun ⟨x, hx⟩ => by
            cases x with
            | inl s => simp [toFun, invFun, toFunAux, invFunAux, alphaNodeInv_alphaNode]
            | inr b => simp [toFun, invFun, toFunAux, invFunAux, alphaBranchInv_alphaBranch]
          right_inv := fun ⟨⟨y, hy'⟩, hy⟩ => by
            cases y with
            | inl t => simp [toFun, invFun, toFunAux, invFunAux, alphaNode_alphaNodeInv]
            | inr b' => simp [toFun, invFun, toFunAux, invFunAux, alphaBranch_alphaBranchInv]
          map_fun' {n} f := Empty.elim f
          map_rel' {n} r v := match n, r with
            | 2, LRel.le => by
              change leM (toFun (v 0)).1.1 (toFun (v 1)).1.1 ↔ leM (v 0).1 (v 1).1
              rcases v 0 with ⟨x₀, hx₀⟩
              rcases v 1 with ⟨x₁, hx₁⟩
              cases x₀ with
              | inl s₀ =>
                cases x₁ with
                | inl s₁ =>
                  simp only [toFun, toFunAux, leM]
                  exact ⟨fun h => by simpa [alphaNodeInv_alphaNode] using alphaNodeInv_prefix (bStar := bStar) h,
                    alphaNode_prefix⟩
                | inr b₁ =>
                  simp only [toFun, toFunAux]
                  exact (leM_alpha_iff bStar s₀ b₁).symm
              | inr b₀ =>
                cases x₁ with
                | inl s₁ => simp only [toFun, toFunAux, leM]
                | inr b₁ =>
                  simp only [toFun, toFunAux, leM]
                  exact ⟨fun h => by
                    have := congrArg (alphaBranchInv bStar) h
                    simpa [alphaBranchInv_alphaBranch] using this, congrArg (alphaBranch bStar)⟩ }
      refine ⟨e, ?_, ?_⟩
      · intro m
        rcases m with ⟨m_val, hm⟩
        cases m_val with
        | inl s => exact ⟨alphaNode bStar s, rfl⟩
        | inr b =>
          refine ⟨alphaBranch bStar b, rfl, ?_⟩
          by_cases hbz : b = zeroBranch
          · right; rw [hbz, alphaBranch_zero]
          · left
            have hbs : b ≠ bStar := fun h => hbStar_not_X (h ▸ inr_mem_X_of_mem hm)
            exact alphaBranch_diffFinite bStar hbStar0 b hbz hbs
      · intro n
        rcases n with ⟨⟨n_val, hn_nz⟩, hn⟩
        cases n_val with
        | inl t => exact ⟨alphaNodeInv bStar t, rfl⟩
        | inr b' =>
          refine ⟨alphaBranchInv bStar b', rfl, ?_⟩
          by_cases hb'one : b' = oneBranch
          · right
            have h0 : alphaBranch bStar zeroBranch = oneBranch := alphaBranch_zero bStar
            have h1 := congrArg (alphaBranchInv bStar) h0
            rw [alphaBranchInv_alphaBranch] at h1
            rw [hb'one, ← h1]
          · left
            let b := alphaBranchInv bStar b'
            have hbz : b ≠ zeroBranch := by
              intro h
              have h1 := congrArg (alphaBranch bStar) h
              rw [alphaBranch_alphaBranchInv, alphaBranch_zero] at h1
              exact hb'one h1
            have hbs : b ≠ bStar := by
              intro h
              have h1 := congrArg (alphaBranch bStar) h
              rw [alphaBranch_alphaBranchInv, alphaBranch_bStar bStar hbStar0] at h1
              exact hn_nz (congrArg Sum.inr h1)
            have hdiff := alphaBranch_diffFinite bStar hbStar0 b hbz hbs
            rw [show alphaBranch bStar b = b' from alphaBranch_alphaBranchInv bStar b'] at hdiff
            exact diffFinite_symm hdiff
