import OMAStatements.S_mo_302393
import Mathlib

namespace OMA.Pf_mo_302393

open OMA.S_mo_302393

/-- The preference order given by a rank function: higher rank is better. -/
def ofRank {O : Type} (r : O → ℕ) : Pref O :=
  ⟨fun x y => r y < r x, by
    refine ⟨fun a b h => by omega, fun a b c h => ?_⟩
    rcases lt_or_ge (r c) (r a) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by omega)⟩

lemma ofRank_apply {O : Type} (r : O → ℕ) (x y : O) : (ofRank r).1 x y ↔ r y < r x := Iff.rfl

/-- A rank function taking prescribed values at three distinct options and `0` elsewhere. -/
noncomputable def rk {O : Type} (a b c : O) (i j k : ℕ) : O → ℕ :=
  fun x => by classical exact if x = a then i else if x = b then j else if x = c then k else 0

lemma rk_a {O : Type} (a b c : O) (i j k : ℕ) : rk a b c i j k a = i := by
  simp [rk]

lemma rk_b {O : Type} {a b c : O} (hab : a ≠ b) (i j k : ℕ) : rk a b c i j k b = j := by
  simp [rk, hab.symm]

lemma rk_c {O : Type} {a b c : O} (hac : a ≠ c) (hbc : b ≠ c) (i j k : ℕ) :
    rk a b c i j k c = k := by
  simp [rk, hac.symm, hbc.symm]

lemma pref_asymm {O : Type} (R : Pref O) {a b : O} (h : R.1 a b) : ¬ R.1 b a := R.2.1 a b h

lemma pref_trans {O : Type} (R : Pref O) {a b c : O} (h1 : R.1 a b) (h2 : R.1 b c) : R.1 a c := by
  rcases R.2.2 a b c h1 with h | h
  · exact h
  · exact absurd h (pref_asymm R h2)

/-- `C` is decisive for `a` over `b`. -/
def Dec {V O : Type} (σ : (V → Pref O) → Pref O) (C : Set V) (a b : O) : Prop :=
  ∀ f : V → Pref O, (∀ v ∈ C, (f v).1 a b) → (σ f).1 a b

/-- `C` is almost decisive for `a` over `b`: it wins when everybody else has the opposite strict
preference. -/
def Alm {V O : Type} (σ : (V → Pref O) → Pref O) (C : Set V) (a b : O) : Prop :=
  ∀ f : V → Pref O, (∀ v ∈ C, (f v).1 a b) → (∀ v, v ∉ C → (f v).1 b a) → (σ f).1 a b

lemma dec_alm {V O : Type} {σ : (V → Pref O) → Pref O} {C : Set V} {a b : O}
    (h : Dec σ C a b) : Alm σ C a b := fun f h1 _ => h f h1

/-- One situation with the pattern (`C` prefers `a`, the others prefer `b`) in which society
prefers `a` makes `C` almost decisive. -/
lemma alm_of_one {V O : Type} {σ : (V → Pref O) → Pref O} (hI : IIA σ) {C : Set V} {a b : O}
    (g : V → Pref O) (h1 : ∀ v ∈ C, (g v).1 a b) (h2 : ∀ v, v ∉ C → (g v).1 b a)
    (h3 : (σ g).1 a b) : Alm σ C a b := by
  intro f hf1 hf2
  have hag : ∀ v, AgreeOn a b (g v) (f v) := by
    intro v
    by_cases hv : v ∈ C
    · have e1 := h1 v hv
      have e2 := hf1 v hv
      exact ⟨⟨fun _ => e2, fun _ => e1⟩,
        ⟨fun h => absurd h (pref_asymm _ e1), fun h => absurd h (pref_asymm _ e2)⟩⟩
    · have e1 := h2 v hv
      have e2 := hf2 v hv
      exact ⟨⟨fun h => absurd h (pref_asymm _ e1), fun h => absurd h (pref_asymm _ e2)⟩,
        ⟨fun _ => e2, fun _ => e1⟩⟩
  exact (hI a b g f hag).1.1 h3

/-- Field expansion, first form: almost decisive for `a` over `b` gives decisive for `a` over any
third option `c`. -/
lemma alm_dec_right {V O : Type} {σ : (V → Pref O) → Pref O} (hU : Unanimity σ) (hI : IIA σ)
    {C : Set V} {a b c : O} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : Alm σ C a b) : Dec σ C a c := by
  classical
  intro f hf
  -- inside `C`: a > b > c; outside: b on top, a against c as in `f`
  let g : V → Pref O := fun v =>
    ofRank (rk a b c (if (f v).1 a c then 4 else 2) (if v ∈ C then 3 else 5)
      (if (f v).1 c a then 4 else 2))
  have gab : ∀ v ∈ C, (g v).1 a b := by
    intro v hv
    have := hf v hv
    simp only [g, ofRank_apply, rk_a, rk_b hab]
    simp [hv, this]
  have gba : ∀ v, v ∉ C → (g v).1 b a := by
    intro v hv
    simp only [g, ofRank_apply, rk_a, rk_b hab]
    simp only [hv, if_false]
    split_ifs <;> omega
  have gbc : ∀ v, (g v).1 b c := by
    intro v
    simp only [g, ofRank_apply, rk_c hac hbc, rk_b hab]
    by_cases hv : v ∈ C
    · have h1 := hf v hv
      have h2 := pref_asymm _ h1
      simp [hv, h2]
    · simp only [hv, if_false]
      split_ifs <;> omega
  have hag : ∀ v, AgreeOn a c (g v) (f v) := by
    intro v
    simp only [AgreeOn, g, ofRank_apply, rk_a, rk_c hac hbc]
    by_cases h1 : (f v).1 a c
    · have h2 := pref_asymm _ h1
      simp [h1, h2]
    · by_cases h2 : (f v).1 c a
      · simp [h1, h2]
      · simp [h1, h2]
  have s1 : (σ g).1 a b := h g gab gba
  have s2 : (σ g).1 b c := hU b c g gbc
  exact (hI a c g f hag).1.1 (pref_trans _ s1 s2)

/-- Field expansion, second form: almost decisive for `a` over `b` gives decisive for any third
option `c` over `b`. -/
lemma alm_dec_left {V O : Type} {σ : (V → Pref O) → Pref O} (hU : Unanimity σ) (hI : IIA σ)
    {C : Set V} {a b c : O} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : Alm σ C a b) : Dec σ C c b := by
  classical
  intro f hf
  -- inside `C`: c > a > b; outside: a at the bottom, c against b as in `f`
  let g : V → Pref O := fun v =>
    ofRank (rk a b c (if v ∈ C then 3 else 1) (if (f v).1 b c then 4 else 2)
      (if (f v).1 c b then 4 else 2))
  have gab : ∀ v ∈ C, (g v).1 a b := by
    intro v hv
    have h1 := hf v hv
    have h2 := pref_asymm _ h1
    simp only [g, ofRank_apply, rk_a, rk_b hab]
    simp [hv, h2]
  have gba : ∀ v, v ∉ C → (g v).1 b a := by
    intro v hv
    simp only [g, ofRank_apply, rk_a, rk_b hab]
    simp only [hv, if_false]
    split_ifs <;> omega
  have gca : ∀ v, (g v).1 c a := by
    intro v
    simp only [g, ofRank_apply, rk_c hac hbc, rk_a]
    by_cases hv : v ∈ C
    · have h1 := hf v hv
      simp [hv, h1]
    · simp only [hv, if_false]
      split_ifs <;> omega
  have hag : ∀ v, AgreeOn c b (g v) (f v) := by
    intro v
    simp only [AgreeOn, g, ofRank_apply, rk_b hab, rk_c hac hbc]
    by_cases h1 : (f v).1 c b
    · have h2 := pref_asymm _ h1
      simp [h1, h2]
    · by_cases h2 : (f v).1 b c
      · simp [h1, h2]
      · simp [h1, h2]
  have s1 : (σ g).1 a b := h g gab gba
  have s2 : (σ g).1 c a := hU c a g gca
  exact (hI c b g f hag).1.1 (pref_trans _ s2 s1)

/-- Decisiveness spreads from one pair of distinct options to every pair of distinct options. -/
lemma dec_spread {V O : Type} {σ : (V → Pref O) → Pref O} (hU : Unanimity σ) (hI : IIA σ)
    {C : Set V} {a b : O} (hab : a ≠ b) (ht : ∃ t : O, t ≠ a ∧ t ≠ b)
    (h : Dec σ C a b) {x y : O} (hxy : x ≠ y) : Dec σ C x y := by
  by_cases hya : y = a
  · subst hya
    obtain ⟨t, hta, htb⟩ := ht
    have h1 : Dec σ C t b := alm_dec_left hU hI hab hta.symm htb.symm (dec_alm h)
    have h2 : Dec σ C t y := alm_dec_right hU hI htb hta hab.symm (dec_alm h1)
    by_cases hxt : x = t
    · subst hxt; exact h2
    · exact alm_dec_left hU hI hta (Ne.symm hxt) (Ne.symm hxy) (dec_alm h2)
  · have h1 : Dec σ C a y := by
      by_cases hyb : y = b
      · subst hyb; exact h
      · exact alm_dec_right hU hI hab (Ne.symm hya) (Ne.symm hyb) (dec_alm h)
    by_cases hxa : x = a
    · subst hxa; exact h1
    · exact alm_dec_left hU hI (Ne.symm hya) (Ne.symm hxa) (Ne.symm hxy) (dec_alm h1)

/-- The empty coalition is not decisive. -/
lemma not_dec_empty {V O : Type} {σ : (V → Pref O) → Pref O} (hU : Unanimity σ)
    {a b c : O} (hab : a ≠ b) (h : Dec σ (∅ : Set V) a b) : False := by
  let g : V → Pref O := fun _ => ofRank (rk a b c 1 2 0)
  have h1 : (σ g).1 a b := h g (fun v hv => absurd hv (Set.notMem_empty v))
  have h2 : (σ g).1 b a := hU b a g (fun v => by
    simp only [g, ofRank_apply, rk_a, rk_b hab]; omega)
  exact pref_asymm _ h1 h2

/-- Every coalition or its complement is decisive. -/
lemma dec_or_compl {V O : Type} {σ : (V → Pref O) → Pref O} (hU : Unanimity σ) (hI : IIA σ)
    {a b c : O} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (C : Set V) :
    Dec σ C a b ∨ Dec σ Cᶜ a b := by
  classical
  -- inside `C`: a > c > b; outside: c > b > a
  let g : V → Pref O := fun v =>
    ofRank (rk a b c (if v ∈ C then 3 else 1) (if v ∈ C then 1 else 2) (if v ∈ C then 2 else 3))
  have gcb : ∀ v, (g v).1 c b := by
    intro v
    simp only [g, ofRank_apply, rk_c hac hbc, rk_b hab]
    split_ifs <;> omega
  have s : (σ g).1 c b := hU c b g gcb
  have ht : ∃ t : O, t ≠ a ∧ t ≠ b := ⟨c, hac.symm, hbc.symm⟩
  rcases (σ g).2.2 c b a s with h | h
  · -- society prefers c to a, and exactly the complement of `C` does
    right
    have hA : Alm σ Cᶜ c a := by
      refine alm_of_one hI g ?_ ?_ h
      · intro v hv
        have hv' : v ∉ C := hv
        simp only [g, ofRank_apply, rk_c hac hbc, rk_a]
        simp [hv']
      · intro v hv
        have hv' : v ∈ C := by
          by_contra hn; exact hv hn
        simp only [g, ofRank_apply, rk_c hac hbc, rk_a]
        simp [hv']
    have hD : Dec σ Cᶜ c b := alm_dec_right hU hI hac.symm hbc.symm hab hA
    exact dec_spread hU hI hbc.symm ⟨a, hac, hab⟩ hD hab
  · -- society prefers a to b, and exactly `C` does
    left
    have hA : Alm σ C a b := by
      refine alm_of_one hI g ?_ ?_ h
      · intro v hv
        simp only [g, ofRank_apply, rk_a, rk_b hab]
        simp [hv]
      · intro v hv
        simp only [g, ofRank_apply, rk_a, rk_b hab]
        simp [hv]
    have hD : Dec σ C a c := alm_dec_right hU hI hab hac hbc hA
    exact dec_spread hU hI hac ⟨b, hab.symm, hbc⟩ hD hab

/-- The intersection of two decisive coalitions is decisive. -/
lemma dec_inter {V O : Type} {σ : (V → Pref O) → Pref O} (hU : Unanimity σ) (hI : IIA σ)
    {a b c : O} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {C₁ C₂ : Set V}
    (h₁ : Dec σ C₁ a b) (h₂ : Dec σ C₂ a b) : Dec σ (C₁ ∩ C₂) a b := by
  classical
  have ht : ∃ t : O, t ≠ a ∧ t ≠ b := ⟨c, hac.symm, hbc.symm⟩
  have h₂' : Dec σ C₂ b c := dec_spread hU hI hab ht h₂ hbc
  -- both: a > b > c; only C₁: c > a > b; only C₂: b > c > a; neither: c > b > a
  let g : V → Pref O := fun v =>
    ofRank (rk a b c (if v ∈ C₁ then (if v ∈ C₂ then 3 else 2) else 1)
      (if v ∈ C₁ then (if v ∈ C₂ then 2 else 1) else (if v ∈ C₂ then 3 else 2))
      (if v ∈ C₁ then (if v ∈ C₂ then 1 else 3) else (if v ∈ C₂ then 2 else 3)))
  have gab : ∀ v ∈ C₁, (g v).1 a b := by
    intro v hv
    simp only [g, ofRank_apply, rk_a, rk_b hab]
    simp only [hv, if_true]
    split_ifs <;> omega
  have gbc : ∀ v ∈ C₂, (g v).1 b c := by
    intro v hv
    simp only [g, ofRank_apply, rk_c hac hbc, rk_b hab]
    simp only [hv, if_true]
    split_ifs <;> omega
  have s : (σ g).1 a c := pref_trans _ (h₁ g gab) (h₂' g gbc)
  have hA : Alm σ (C₁ ∩ C₂) a c := by
    refine alm_of_one hI g ?_ ?_ s
    · intro v hv
      simp only [g, ofRank_apply, rk_a, rk_c hac hbc]
      simp [hv.1, hv.2]
    · intro v hv
      simp only [g, ofRank_apply, rk_a, rk_c hac hbc]
      by_cases h1 : v ∈ C₁
      · have h2 : v ∉ C₂ := fun h2 => hv ⟨h1, h2⟩
        simp [h1, h2]
      · simp only [h1, if_false]
        split_ifs <;> omega
  have hD : Dec σ (C₁ ∩ C₂) a b := alm_dec_right hU hI hac hab hbc.symm hA
  exact hD

/-- The decisive coalitions of a social welfare function satisfying unanimity and independence
form an ultrafilter (given at least three options). -/
lemma exists_ultrafilter {V O : Type} {σ : (V → Pref O) → Pref O} (hU : Unanimity σ) (hI : IIA σ)
    {a b c : O} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ U : Ultrafilter V, ∀ C : Set V, C ∈ U ↔ Dec σ C a b := by
  let F : Filter V :=
    { sets := {C | Dec σ C a b}
      univ_sets := fun f hf => hU a b f (fun v => hf v (Set.mem_univ v))
      sets_of_superset := fun {x y} hx hxy f hf => hx f (fun v hv => hf v (hxy hv))
      inter_sets := fun {x y} hx hy => dec_inter hU hI hab hac hbc hx hy }
  have hF : ∀ C : Set V, C ∈ F ↔ Dec σ C a b := fun C => Iff.rfl
  refine ⟨Ultrafilter.ofComplNotMemIff F ?_, ?_⟩
  · intro s
    rw [hF, hF]
    constructor
    · intro h
      rcases dec_or_compl hU hI hab hac hbc s with h1 | h1
      · exact h1
      · exact absurd h1 h
    · intro h h'
      have h0 := dec_inter hU hI hab hac hbc h h'
      rw [Set.inter_compl_self] at h0
      exact not_dec_empty (c := c) hU hab h0
  · intro C
    exact hF C

/-- Arrow, in ultrafilter form: without a dictator the ultrafilter of decisive coalitions is not
principal. -/
lemma forward {V O : Type} {a b c : O} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (σ : (V → Pref O) → Pref O) (hU : Unanimity σ) (hI : IIA σ) (hD : ¬ ∃ v, Dictator σ v) :
    ∃ U : Ultrafilter V, ∀ v : V, U ≠ pure v := by
  obtain ⟨U, hUd⟩ := exists_ultrafilter hU hI hab hac hbc
  refine ⟨U, fun v hv => hD ⟨v, ?_⟩⟩
  have hmem : ({v} : Set V) ∈ U := by
    rw [hv]
    exact Ultrafilter.mem_pure.2 rfl
  have hdec : Dec σ {v} a b := (hUd _).1 hmem
  intro f x y hxy
  have hne : x ≠ y := by
    rintro rfl
    exact pref_asymm _ hxy hxy
  have hd : Dec σ {v} x y := dec_spread hU hI hab ⟨c, hac.symm, hbc.symm⟩ hdec hne
  exact hd f (fun w hw => by
    have hwv : w = v := hw
    rw [hwv]; exact hxy)

/-- The social welfare function of an ultrafilter: society prefers `a` to `b` when the set of
voters preferring `a` to `b` is in the ultrafilter. -/
def ultraSWF {V O : Type} (U : Ultrafilter V) : (V → Pref O) → Pref O := fun f =>
  ⟨fun x y => {v | (f v).1 x y} ∈ U, by
    refine ⟨fun x y h h' => ?_, fun x y z h => ?_⟩
    · have hi := Filter.inter_mem h h'
      have he : {v | (f v).1 x y} ∩ {v | (f v).1 y x} = ∅ := by
        ext v
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        exact pref_asymm _ h1 h2
      rw [he] at hi
      exact Ultrafilter.empty_notMem hi
    · have hsub : {v | (f v).1 x y} ⊆ {v | (f v).1 x z} ∪ {v | (f v).1 z y} := by
        intro v hv
        exact (f v).2.2 x y z hv
      exact Ultrafilter.union_mem_iff.1 (Filter.mem_of_superset h hsub)⟩

lemma ultraSWF_apply {V O : Type} (U : Ultrafilter V) (f : V → Pref O) (x y : O) :
    (ultraSWF U f).1 x y ↔ {v | (f v).1 x y} ∈ U := Iff.rfl

/-- A non-principal ultrafilter gives a social welfare function with (A2), (A3), (A4). -/
lemma backward {V O : Type} {a b : O} (c : O) (hab : a ≠ b)
    (U : Ultrafilter V) (hU : ∀ v : V, U ≠ pure v) :
    ∃ σ : (V → Pref O) → Pref O, Unanimity σ ∧ IIA σ ∧ ¬ ∃ v, Dictator σ v := by
  classical
  refine ⟨ultraSWF U, ?_, ?_, ?_⟩
  · intro x y f hf
    rw [ultraSWF_apply]
    have : {v | (f v).1 x y} = Set.univ := by
      ext v; simp [hf v]
    rw [this]
    exact Filter.univ_mem
  · intro x y f g hfg
    have e1 : {v | (f v).1 x y} = {v | (g v).1 x y} := by
      ext v; exact (hfg v).1
    have e2 : {v | (f v).1 y x} = {v | (g v).1 y x} := by
      ext v; exact (hfg v).2
    refine ⟨?_, ?_⟩
    · rw [ultraSWF_apply, ultraSWF_apply, e1]
    · rw [ultraSWF_apply, ultraSWF_apply, e2]
  · rintro ⟨v₀, hd⟩
    -- voter v₀ prefers a to b, everybody else prefers b to a
    let g : V → Pref O := fun v => ofRank (rk a b c (if v = v₀ then 2 else 0) 1 0)
    have h1 : (g v₀).1 a b := by
      simp only [g, ofRank_apply, rk_a, rk_b hab]
      simp
    have h2 := hd g a b h1
    rw [ultraSWF_apply] at h2
    have h3 : {v | (g v).1 a b} = {v₀} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, g, ofRank_apply, rk_a, rk_b hab]
      by_cases hv : v = v₀
      · simp [hv]
      · simp [hv]
    rw [h3] at h2
    obtain ⟨x, hx, hxU⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton v₀) h2
    have hx' : x = v₀ := hx
    rw [hx'] at hxU
    exact hU v₀ hxU

end OMA.Pf_mo_302393

theorem OMA.solution : type_of% @OMA.S_mo_302393.main := by
  intro V O h
  obtain ⟨a, b, c, hab, hac, hbc⟩ := h
  constructor
  · rintro ⟨σ, hU, hI, hD⟩
    exact OMA.Pf_mo_302393.forward hab hac hbc σ hU hI hD
  · rintro ⟨U, hU⟩
    exact OMA.Pf_mo_302393.backward c hab U hU
