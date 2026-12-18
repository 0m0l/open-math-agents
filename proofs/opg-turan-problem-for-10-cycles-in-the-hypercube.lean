import OMAStatements.S_opg_turan_problem_for_10_cycles_in_the_hypercube

/-!
The construction follows Grebennikov and Marciano (arXiv:2402.19409v4).
Within one edge layer, binary independent sets give a positive-density induced
subgraph and exclude six-cycles. Common-prefix parity (Axenovich and Martin,
arXiv:1605.06572) then excludes induced monochromatic ten-cycles. The proof
checks the relevant flip patterns on at most five varying coordinates.
-/


namespace OMA.Cube10

abbrev Five := Fin 5
abbrev Ten := Fin 10

def q29 (a : Five) : ℕ := 2 * a.val

def q69 (p : Five → Five) (a : Five) : ℕ := 2 * (p a).val + 1

def cuts (p : Five → Five) (a : Five) (lo hi : ℕ) : Bool :=
  (decide (lo ≤ q29 a ∧ q29 a < hi)) !=
    (decide (lo ≤ q69 p a ∧ q69 p a < hi))

def q118 (p : Five → Five) (lo hi : ℕ) : ℕ :=
  ((Finset.univ : Finset Five).filter (fun a => cuts p a lo hi)).card

def q106 (p : Five → Five) (a : Five) : ℕ × ℕ :=
  (min (q29 a) (q69 p a), max (q29 a) (q69 p a))

def q122 (p : Five → Five) (a b : Five) : Bool :=
  cuts p b (q106 p a).1 (q106 p a).2

def q117 (p : Five → Five) : Prop :=
  ∀ (i j : Ten), i < j → q118 p i j = 1 → j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = 9)

instance (p : Five → Five) : Decidable (q117 p) :=
  inferInstanceAs (Decidable (∀ (i j : Ten), i < j → q118 p i j = 1 →
    j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = 9)))

def q52 (p rank : Five → Five) (a : Five) : ℕ :=
  ((Finset.univ : Finset Five).filter (fun b => rank b < rank a ∧ q122 p a b)).card

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem q48 :
    ∀ p : Five → Five, Function.Injective p → q117 p →
      ∀ rank : Five → Five, Function.Injective rank →
        ¬ (∀ a : Five, q52 p rank a % 2 = 0) := by
  decide +kernel

def flip (t : Ten → Bool) (i : Ten) : Bool :=
  t i != t (i + 1)

def q65 (t : Ten → Bool) : Prop :=
  ∀ i : Ten, flip t i = true → t i = decide (i.val % 2 = 1)

instance (t : Ten → Bool) : Decidable (q65 t) :=
  inferInstanceAs (Decidable (∀ i : Ten, flip t i = true → t i = decide (i.val % 2 = 1)))

set_option maxHeartbeats 1000000 in
theorem q43 :
    ∀ t : Ten → Bool, q65 t →
      ∀ i : Ten, flip t i = true → ∃ j : Ten, flip t j = true ∧ i.val % 2 ≠ j.val % 2 := by
  decide +kernel

def q8 (a : Five) : Ten := ⟨q29 a, by have := a.isLt; simp [q29]; omega⟩

def q10 (a : Five) : Ten := ⟨2 * a.val + 1, by have := a.isLt; omega⟩

def q70 (a b : Five) (i : Ten) : Bool :=
  (decide (q29 a < i.val)) != (decide (2 * b.val + 1 < i.val))

theorem q20 :
    ∀ t : Ten → Bool, (∀ i, flip t i = false) → ∀ i, t i = t 0 := by
  decide +kernel

theorem q93 :
    ∀ a b : Five, ∀ i : Ten, flip (q70 a b) i = decide (i = q8 a ∨ i = q10 b) := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem q97 :
    ∀ a b : Five, ∀ i j : Ten, i ≤ j →
      (q70 a b i != q70 a b j) = cuts (fun _ => b) a i j := by
  decide +kernel

theorem q121 (t : Ten → Bool) (p : Five → Five) (a : Five)
    (h : ∀ i, flip t i = true ↔ i = q8 a ∨ i = q10 (p a))
    (i j : Ten) (hij : i ≤ j) :
    (t i != t j) = cuts p a i j := by
  let c := q70 a (p a)
  have hsame (k : Ten) : flip t k = flip c k := by
    apply Bool.eq_iff_iff.mpr
    simpa [c, q93] using h k
  have hx : ∀ k, flip (fun k => t k != c k) k = false := by
    intro k
    exact (by decide : ∀ x y z w : Bool, (x != y) = (z != w) →
      ((x != z) != (y != w)) = false) _ _ _ _ (hsame k)
  have heq : (t i != c i) = (t j != c j) :=
    (q20 _ hx i).trans (q20 _ hx j).symm
  have hdiff : (t i != t j) = (c i != c j) :=
    (by decide : ∀ x y z w : Bool, (x != z) = (y != w) → (x != y) = (z != w))
      _ _ _ _ heq
  exact hdiff.trans (q97 a (p a) i j hij)


end OMA.Cube10

namespace OMA.Cube10

def changed {n : ℕ} (s t : Finset (Fin n)) : Finset (Fin n) :=
  (s \ t) ∪ (t \ s)

def prefixColor {n : ℕ} (s : Finset (Fin n)) (a : Fin n) : ℕ :=
  (s.filter (· < a)).card % 2

def q4 {n : ℕ} (s : Ten → Finset (Fin n)) (d : Ten → Fin n) : Prop :=
  ∀ i : Ten, if i.val % 2 = 0 then s (i + 1) = insert (d i) (s i) ∧ d i ∉ s i
    else s i = insert (d i) (s (i + 1)) ∧ d i ∉ s (i + 1)

private def trace {n : ℕ} (s : Ten → Finset (Fin n)) (a : Fin n) (i : Ten) : Bool :=
  decide (a ∈ s i)

private lemma q14 {n : ℕ} {s : Ten → Finset (Fin n)} {d : Ten → Fin n}
    (hs : q4 s d) (a : Fin n) (i : Ten) :
    flip (trace s a) i = true ↔ d i = a := by
  have hi := hs i
  split at hi <;> obtain ⟨he, hn⟩ := hi
  · by_cases e : d i = a
    · subst a
      simp [flip, trace, he, hn]
    · simp [flip, trace, he, e, Ne.symm e]
  · by_cases e : d i = a
    · subst a
      simp [flip, trace, he, hn]
    · simp [flip, trace, he, e, Ne.symm e]

private lemma q74 {n : ℕ} {s : Ten → Finset (Fin n)} {d : Ten → Fin n}
    (hs : q4 s d) (a : Fin n) : q65 (trace s a) := by
  intro i hi
  obtain rfl := (q14 hs a i).mp hi
  have step := hs i
  by_cases he : i.val % 2 = 0
  · obtain ⟨_, hn⟩ := if_pos he ▸ step
    simp [trace, hn, he]
  · obtain ⟨hv, _⟩ := if_neg he ▸ step
    have ho : i.val % 2 = 1 := by omega
    simp [trace, hv, ho]

private lemma q50 (i : Ten) :
    (∃ a : Five, i = q8 a ∧ i.val % 2 = 0) ∨
    (∃ a : Five, i = q10 a ∧ i.val % 2 = 1) := by
  have hi := i.isLt
  let a : Five := ⟨i.val / 2, by omega⟩
  by_cases h : i.val % 2 = 0
  · refine Or.inl ⟨a, Fin.ext ?_, h⟩
    simp [q8, q29, a]
    omega
  · refine Or.inr ⟨a, Fin.ext ?_, by omega⟩
    simp [q10, a]
    omega

private lemma q123 : Function.Injective q8 := by
  intro a b e
  have h := congrArg Fin.val e
  simp [q8, q29] at h
  exact Fin.ext h

private lemma q124 : Function.Injective q10 := by
  intro a b e
  have h := congrArg Fin.val e
  simp [q10] at h
  exact Fin.ext h

private def active {n : ℕ} (d : Ten → Fin n) : Finset (Fin n) :=
  Finset.univ.image (d ∘ q8)

private lemma q51 {n : ℕ} {s : Ten → Finset (Fin n)} {d : Ten → Fin n}
    (hs : q4 s d) :
    active d = Finset.univ.image (d ∘ q10) := by
  ext a
  simp only [active, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨b, hb⟩
    have hf := (q14 hs a (q8 b)).mpr hb
    obtain ⟨j, hj, hpar⟩ := q43 _ (q74 hs a) _ hf
    have hd := (q14 hs a j).mp hj
    have hb' : (q8 b).val % 2 = 0 := by simp [q8, q29]
    rcases q50 j with ⟨c, hc, hc0⟩ | ⟨c, hc, _⟩
    · exact (hpar (hb'.trans hc0.symm)).elim
    · exact ⟨c, hc ▸ hd⟩
  · rintro ⟨b, hb⟩
    have hf := (q14 hs a (q10 b)).mpr hb
    obtain ⟨j, hj, hpar⟩ := q43 _ (q74 hs a) _ hf
    have hd := (q14 hs a j).mp hj
    have hb' : (q10 b).val % 2 = 1 := by simp [q10]
    rcases q50 j with ⟨c, hc, _⟩ | ⟨c, hc, hc1⟩
    · exact ⟨c, hc ▸ hd⟩
    · exact (hpar (hb'.trans hc1.symm)).elim

private lemma q30 {n : ℕ} {s : Ten → Finset (Fin n)} {d : Ten → Fin n}
    (hs : q4 s d) (i : Ten) : d i ∈ active d := by
  rcases q50 i with ⟨a, rfl, _⟩ | ⟨a, rfl, _⟩
  · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  · rw [q51 hs]
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩

private lemma q54 {n : ℕ} {s : Ten → Finset (Fin n)} {d : Ten → Fin n}
    (hs : q4 s d) {a : Fin n} (ha : a ∉ active d) (i j : Ten) :
    trace s a i = trace s a j := by
  have hh (k : Ten) : flip (trace s a) k = false := by
    apply Bool.eq_false_iff.mpr
    intro hk
    apply ha
    rw [← (q14 hs a k).mp hk]
    exact q30 hs k
  exact (q20 _ hh i).trans (q20 _ hh j).symm

private lemma q108 (m k : ℕ) (hm : m ≤ 4) (hk : k ≤ m) :
    ¬ (5 ≤ m.choose k ∧ 5 ≤ m.choose (k + 1)) := by
  have hk4 : k ≤ 4 := hk.trans hm
  interval_cases m <;> interval_cases k <;> decide

private lemma q116 {n k : ℕ} {s : Ten → Finset (Fin n)} {d : Ten → Fin n}
    (hs : q4 s d) (hsize : ∀ i, (s i).card = k + i.val % 2)
    (hinj : Function.Injective s) : (active d).card = 5 := by
  let D := active d
  let common := s 0 \ D
  let p (i : Ten) := s i ∩ D
  have hcommon (i : Ten) : s i = p i ∪ common := by
    ext a
    by_cases ha : a ∈ D
    · simp [p, common, ha]
    · have h := q54 hs ha i 0
      simp [trace] at h
      simpa [p, common, ha] using h
  have hdisjoint (i : Ten) : Disjoint (p i) common := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).2
  have hcard (i : Ten) : (s i).card = (p i).card + common.card := by
    conv_lhs => rw [hcommon i]
    exact Finset.card_union_of_disjoint (hdisjoint i)
  let l := (p 0).card
  have hp (i : Ten) : (p i).card = l + i.val % 2 := by
    have h0 := (hcard 0).symm.trans (hsize 0)
    have hh := (hcard i).symm.trans (hsize i)
    change l + common.card = k + 0 % 2 at h0
    omega
  have hpinj : Function.Injective p := by
    intro i j h
    apply hinj
    rw [hcommon i, hcommon j, h]
  have hproj (i : Ten) : p i ⊆ D := Finset.inter_subset_right
  have hcount (m : ℕ) (f : Five → Ten) (hfi : Function.Injective f)
      (hf : ∀ a, (p (f a)).card = m) : 5 ≤ D.card.choose m := by
    calc
      5 = (Finset.univ.image (p ∘ f)).card := by
        rw [Finset.card_image_of_injective _ (hpinj.comp hfi), Finset.card_univ, Fintype.card_fin]
      _ ≤ (D.powersetCard m).card := Finset.card_le_card (by
        rintro t ht
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_powersetCard.mpr ⟨hproj (f a), hf a⟩)
      _ = D.card.choose m := Finset.card_powersetCard _ _
  have hE := hcount l q8 q123 (fun a => by simpa [q8, q29] using hp (q8 a))
  have hO := hcount (l + 1) q10 q124 (fun a => by simpa [q10] using hp (q10 a))
  have hm : D.card ≤ 5 := by
    simpa [D, active] using
      (Finset.card_image_le (s := (Finset.univ : Finset Five)) (f := d ∘ q8))
  have hl : l ≤ D.card := Finset.card_le_card (hproj 0)
  by_contra hh
  exact q108 D.card l (by change D.card ≠ 5 at hh; omega) hl ⟨hE, hO⟩


private lemma q92 {n : ℕ} (s t : Finset (Fin n)) (a : Fin n) :
    a ∈ changed s t ↔ (decide (a ∈ s) != decide (a ∈ t)) = true := by
  by_cases hs : a ∈ s <;> by_cases ht : a ∈ t <;> simp [changed, hs, ht]

private lemma q102 {n : ℕ} (s t : Finset (Fin n)) (a : Fin n) :
    changed (s.filter (· < a)) (t.filter (· < a)) =
      (changed s t).filter (· < a) := by
  ext x
  simp only [changed, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
  tauto

lemma q67 {n : ℕ} (P Q : Finset (Fin n)) (h : P.card % 2 = Q.card % 2) :
    (changed P Q).card % 2 = 0 := by
  have hd : Disjoint (P \ Q) (Q \ P) := by
    simp only [Finset.disjoint_left, Finset.mem_sdiff]
    tauto
  have hP := Finset.card_le_card (Finset.inter_subset_left : P ∩ Q ⊆ P)
  have hQ := Finset.card_le_card (Finset.inter_subset_right : P ∩ Q ⊆ Q)
  rw [changed, Finset.card_union_of_disjoint hd, Finset.card_sdiff, Finset.card_sdiff,
    Finset.inter_comm Q P]
  omega

set_option maxHeartbeats 400000 in
/-- Common-prefix parity cannot be constant on the edges of an induced ten-cycle
in two consecutive layers of the Boolean lattice. -/
theorem q32 {n k : ℕ} (s : Ten → Finset (Fin n))
    (d : Ten → Fin n) (hs : q4 s d)
    (hsize : ∀ i, (s i).card = k + i.val % 2) (hinj : Function.Injective s)
    (hchord : ∀ (i j : Ten), i < j → (changed (s i) (s j)).card = 1 →
      j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = 9))
    (c : ℕ) (hmono : ∀ i, prefixColor (s i) (d i) = c) : False := by
  classical
  let D := active d
  let labels (a : Five) := d (q8 a)
  have hD : D.card = 5 := q116 hs hsize hinj
  have hlabel : Function.Injective labels := by
    have h : (Finset.univ.image labels).card = (Finset.univ : Finset Five).card := by
      simpa [D, active, labels, Function.comp_def] using hD
    intro a b he
    exact Finset.card_image_iff.mp h (Finset.mem_univ a) (Finset.mem_univ b) he
  have hodd : Function.Injective (d ∘ q10) := by
    have h : (Finset.univ.image (d ∘ q10)).card = (Finset.univ : Finset Five).card := by
      rw [← q51 hs]
      simpa [D] using hD
    intro a b he
    exact Finset.card_image_iff.mp h (Finset.mem_univ a) (Finset.mem_univ b) he
  have hmem (a : Five) : labels a ∈ D := q30 hs (q8 a)
  have hchoose (a : Five) : ∃ b : Five, d (q10 b) = labels a := by
    have ht := hmem a
    change labels a ∈ active d at ht
    rw [q51 hs] at ht
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp ht
    exact ⟨b, hb⟩
  choose p hp using hchoose
  have hpinj : Function.Injective p := by
    intro a b he
    apply hlabel
    rw [← hp a, ← hp b, he]
  let R := (D.orderIsoOfFin hD).symm
  let rank (a : Five) : Five := R ⟨labels a, hmem a⟩
  have hrank : Function.Injective rank := by
    intro a b h
    exact hlabel (congrArg Subtype.val (R.injective h))
  have hrank_lt (a b : Five) : rank a < rank b ↔ labels a < labels b := R.lt_iff_lt
  have hstep (a : Five) (i : Ten) :
      flip (trace s (labels a)) i = true ↔ i = q8 a ∨ i = q10 (p a) := by
    rw [q14 hs]
    constructor
    · intro he
      rcases q50 i with ⟨b, rfl, _⟩ | ⟨b, rfl, _⟩
      · exact Or.inl (congrArg q8 (hlabel he))
      · exact Or.inr (congrArg q10 (hodd (he.trans (hp a).symm)))
    · rintro (rfl | rfl)
      · rfl
      · exact hp a
  have hcuts (a : Five) (i j : Ten) (hij : i ≤ j) :
      labels a ∈ changed (s i) (s j) ↔ cuts p a i j = true := by
    rw [q92]
    exact Eq.congr_left (q121 _ p a (hstep a) i j hij)
  have hchanged (i j : Ten) (hij : i ≤ j) :
      changed (s i) (s j) = ((Finset.univ : Finset Five).filter
        (fun a => cuts p a i j)).image labels := by
    ext x
    constructor
    · intro hx
      have hxD : x ∈ D := by
        by_contra h
        have hc := q54 hs h i j
        have hx' := (q92 _ _ _).mp hx
        change (trace s x i != trace s x j) = true at hx'
        rw [hc] at hx'
        simp at hx'
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxD
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hcuts a i j hij).mp hx⟩, rfl⟩
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact (hcuts a i j hij).mpr (Finset.mem_filter.mp ha).2
  have hnochord : q117 p := by
    intro i j hij hdist
    apply hchord i j hij
    rw [hchanged _ _ hij.le, Finset.card_image_of_injective _ hlabel]
    exact hdist
  apply q48 p hpinj hnochord rank hrank
  intro a
  let lo := min (q8 a) (q10 (p a))
  let hi := max (q8 a) (q10 (p a))
  have hle : lo ≤ hi := le_trans (min_le_left _ _) (le_max_left _ _)
  have hEnds : d lo = labels a ∧ d hi = labels a ∧
      lo.val = (q106 p a).1 ∧ hi.val = (q106 p a).2 := by
    by_cases e : q8 a ≤ q10 (p a)
    · have e' : q29 a ≤ q69 p a := e
      rw [show lo = q8 a from min_eq_left e, show hi = q10 (p a) from max_eq_right e]
      exact ⟨rfl, hp a, (min_eq_left e').symm, (max_eq_right e').symm⟩
    · have e0 : q10 (p a) ≤ q8 a := le_of_not_ge e
      have e' : q69 p a ≤ q29 a := e0
      rw [show lo = q10 (p a) from min_eq_right e0, show hi = q8 a from max_eq_left e0]
      exact ⟨hp a, rfl, (min_eq_right e').symm, (max_eq_left e').symm⟩
  obtain ⟨hlo, hhi, hloVal, hhiVal⟩ := hEnds
  have hPar : prefixColor (s lo) (labels a) = prefixColor (s hi) (labels a) := by
    calc
      _ = c := by simpa only [hlo] using hmono lo
      _ = _ := by simpa only [hhi] using (hmono hi).symm
  have hEven := q67 _ _ hPar
  rw [q102, hchanged _ _ hle, Finset.filter_image,
    Finset.card_image_of_injective _ hlabel] at hEven
  have hfilter :
      ((Finset.univ : Finset Five).filter (fun b => rank b < rank a ∧ q122 p a b)) =
        ((Finset.univ.filter (fun b => cuts p b lo hi)).filter (fun b => labels b < labels a)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hrank_lt, hloVal, hhiVal]
    exact and_comm
  simpa only [q52, hfilter] using hEven


end OMA.Cube10

namespace OMA.Cube10

def q28 {V : Type*} (m : ℕ) [NeZero m] (R : V → V → Prop) : Prop :=
  ∃ s : Fin m → V, Function.Injective s ∧ ∀ i, R (s i) (s (i + 1))

private def window (m : ℕ) (a : Ten) (u : Fin m) : Ten :=
  a + Fin.ofNat 10 u.val

private def q36 (i j : Ten) {m : ℕ} [NeZero m] (f : Fin m → Ten) : Prop :=
  Function.Injective f ∧ ∀ u,
    f (u + 1) = f u + 1 ∨ (f u = i ∧ f (u + 1) = j) ∨ (f u = j ∧ f (u + 1) = i)

private instance (i j : Ten) {m : ℕ} [NeZero m] (f : Fin m → Ten) : Decidable (q36 i j f) :=
  inferInstanceAs (Decidable (Function.Injective f ∧ ∀ u,
    f (u + 1) = f u + 1 ∨ (f u = i ∧ f (u + 1) = j) ∨ (f u = j ∧ f (u + 1) = i)))

private theorem q113 :
    ∀ i j : Ten, i < j → i.val % 2 ≠ j.val % 2 →
      ¬ (j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = 9)) →
      q36 i j (window 4 i) ∨ q36 i j (window 6 i) ∨ q36 i j (window 4 j) := by
  decide +kernel

theorem q38 {n : ℕ} (s t : Finset (Fin n)) : changed s t = changed t s := by
  simp only [changed, Finset.union_comm]

theorem q17 {n : ℕ} (s : Finset (Fin n)) {a : Fin n} (ha : a ∉ s) :
    changed s (insert a s) = {a} := by
  ext b
  simp only [changed, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hba : b = a
  · subst b
    simp [ha]
  · simp [hba]

theorem q91 {n k : ℕ} (s : Ten → Finset (Fin n))
    (d : Ten → Fin n) (hs : q4 s d)
    (hsize : ∀ i, (s i).card = k + i.val % 2) (hinj : Function.Injective s)
    (R : Finset (Fin n) → Finset (Fin n) → Prop)
    (hsub : ∀ i j, (changed (s i) (s j)).card = 1 → R (s i) (s j))
    (h4 : ¬ q28 4 R) (h6 : ¬ q28 6 R) :
    ∀ (i j : Ten), i < j → (changed (s i) (s j)).card = 1 →
      j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = 9) := by
  have hstep (u : Ten) : R (s u) (s (u + 1)) := by
    apply hsub
    have h := hs u
    split at h <;> obtain ⟨he, hn⟩ := h
    · rw [he, q17 _ hn, Finset.card_singleton]
    · rw [he, q38, q17 _ hn, Finset.card_singleton]
  intro i j hij hcard
  by_contra hj
  have hpar : i.val % 2 ≠ j.val % 2 := by
    intro h
    have hh : (s i).card = (s j).card := by rw [hsize, hsize, h]
    have := q67 _ _ (congrArg (· % 2) hh)
    rw [hcard] at this
    contradiction
  have hsqueeze {m : ℕ} [NeZero m] {f : Fin m → Ten} (h : q36 i j f) :
      q28 m R := by
    refine ⟨s ∘ f, hinj.comp h.1, ?_⟩
    intro a
    change R (s (f a)) (s (f (a + 1)))
    rcases h.2 a with he | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [he]
      exact hstep _
    · rw [ha, hb]
      exact hsub _ _ hcard
    · rw [ha, hb]
      exact hsub _ _ (by rwa [q38])
  rcases q113 i j hij hpar hj with h | h | h
  · exact h4 (hsqueeze h)
  · exact h6 (hsqueeze h)
  · exact h4 (hsqueeze h)

theorem q103 {n k : ℕ} (s : Ten → Finset (Fin n)) (d : Ten → Fin n)
    (hs : q4 s d)
    (hsize : ∀ i, (s i).card = k + i.val % 2) (hinj : Function.Injective s)
    (R : Finset (Fin n) → Finset (Fin n) → Prop)
    (hsub : ∀ i j, (changed (s i) (s j)).card = 1 → R (s i) (s j))
    (h4 : ¬ q28 4 R) (h6 : ¬ q28 6 R)
    (c : ℕ) (hmono : ∀ i, prefixColor (s i) (d i) = c) : False :=
  q32 s d hs hsize hinj (q91 s d hs hsize hinj R hsub h4 h6) c hmono


end OMA.Cube10

namespace OMA.Cube10

theorem q79 {n : ℕ} (s : Finset (Fin n)) (a : Fin n) :
    prefixColor (insert a s) a = prefixColor s a := by
  simp [prefixColor, Finset.filter_insert]

theorem q19 {n : ℕ} {s t : Finset (Fin n)}
    (hcard : t.card = s.card + 1) (hchanged : (changed s t).card = 1) :
    ∃ a : Fin n, a ∉ s ∧ t = insert a s := by
  have hd : Disjoint (s \ t) (t \ s) := by
    simp only [Finset.disjoint_left, Finset.mem_sdiff]
    tauto
  have hs := Finset.card_le_card (Finset.inter_subset_left : s ∩ t ⊆ s)
  have ht := Finset.card_le_card (Finset.inter_subset_right : s ∩ t ⊆ t)
  rw [changed, Finset.card_union_of_disjoint hd, Finset.card_sdiff, Finset.card_sdiff,
    Finset.inter_comm t s] at hchanged
  have hz : (s \ t).card = 0 := by rw [Finset.card_sdiff, Finset.inter_comm t s]; omega
  have hst : s ⊆ t := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hz)
  have hh : (t \ s).card = 1 := by rw [Finset.card_sdiff]; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hh
  have ha' : a ∈ t \ s := by rw [ha]; exact Finset.mem_singleton_self a
  refine ⟨a, (Finset.mem_sdiff.mp ha').2, ?_⟩
  rw [← Finset.sdiff_union_of_subset hst, ha, Finset.singleton_union]

/-- Rotate a cycle whose edges join levels k and k+1 to begin at level k. -/
theorem q96 {m n k : ℕ} {R : Finset (Fin n) → Finset (Fin n) → Prop}
    (hc : q28 (m + 2) R)
    (hsize : ∀ s t, R s t →
      (s.card = k ∧ t.card = k + 1) ∨ (s.card = k + 1 ∧ t.card = k)) :
    ∃ s : Fin (m + 2) → Finset (Fin n), Function.Injective s ∧
      (∀ i, R (s i) (s (i + 1))) ∧ ∀ i, (s i).card = k + i.val % 2 := by
  obtain ⟨v, hv, hR⟩ := hc
  have run (a : Fin (m + 2)) (ha : (v a).card = k) :
      ∃ s : Fin (m + 2) → Finset (Fin n), Function.Injective s ∧
        (∀ i, R (s i) (s (i + 1))) ∧ ∀ i, (s i).card = k + i.val % 2 := by
    let s (i : Fin (m + 2)) := v (a + i)
    have hS (i : Fin (m + 2)) : R (s i) (s (i + 1)) := by
      simpa only [s, add_assoc] using hR (a + i)
    have h0 : (s 0).card = k := by simpa [s] using ha
    refine ⟨s, fun i j h => add_left_cancel (hv h), hS, ?_⟩
    intro i
    induction i using Fin.induction with
    | zero => simpa using h0
    | succ i ih =>
      have hi := hsize _ _ (hS i.castSucc)
      have hsucc : i.castSucc + 1 = i.succ := by
        apply Fin.ext
        rw [Fin.val_add]
        change (i.val + 1) % (m + 2) = i.val + 1
        exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
      rw [hsucc] at hi
      simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
      rcases hi with ⟨hl, hh⟩ | ⟨hl, hh⟩ <;> omega
  rcases hsize _ _ (hR 0) with ⟨h, _⟩ | ⟨_, h⟩
  · exact run 0 h
  · exact run (0 + 1) h

theorem direction_at {n k : ℕ} (s : Ten → Finset (Fin n))
    (hsize : ∀ i, (s i).card = k + i.val % 2)
    (hadj : ∀ i, (changed (s i) (s (i + 1))).card = 1) :
    ∃ d : Ten → Fin n, q4 s d := by
  have hex (i : Ten) : ∃ a : Fin n, if i.val % 2 = 0 then
      s (i + 1) = insert a (s i) ∧ a ∉ s i
    else s i = insert a (s (i + 1)) ∧ a ∉ s (i + 1) := by
    have hpar : (i + 1).val % 2 = (i.val + 1) % 2 := by
      rw [Fin.val_add]
      change (i.val + 1) % 10 % 2 = (i.val + 1) % 2
      omega
    by_cases hi : i.val % 2 = 0
    · obtain ⟨a, ha, hs⟩ := q19
        (by rw [hsize, hsize, hpar]; omega) (hadj i)
      exact ⟨a, if_pos hi ▸ ⟨hs, ha⟩⟩
    · obtain ⟨a, ha, hs⟩ := q19 (s := s (i + 1)) (t := s i)
        (by rw [hsize, hsize, hpar]; omega) (by rw [q38]; exact hadj i)
      exact ⟨a, if_neg hi ▸ ⟨hs, ha⟩⟩
  choose d hd using hex
  exact ⟨d, hd⟩

private lemma q39 {n k : ℕ} {A C B : Finset (Fin n)}
    (ha : A.card = k) (hc : C.card = k) (hb : B.card = k + 1)
    (hA : A ⊆ B) (hC : C ⊆ B) (hne : A ≠ C) : A ∪ C = B := by
  have hlt : A ⊂ A ∪ C := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
    intro he
    have hCA : C ⊆ A := he ▸ Finset.subset_union_right
    apply hne
    exact (Finset.eq_of_subset_of_card_le hCA (by rw [ha, hc])).symm
  have hltCard := Finset.card_lt_card hlt
  apply Finset.eq_of_subset_of_card_le (Finset.union_subset hA hC)
  omega

private lemma q15 {n k : ℕ} {A B : Finset (Fin n)}
    (hA : A.card = k) (hB : B.card = k + 1) (hsub : A ⊆ B) :
    ∃ a : Fin n, a ∉ A ∧ B = insert a A := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (B \ A).card = 1 by
    rw [Finset.card_sdiff_of_subset hsub, hA, hB]; omega)
  have ha' : a ∈ B \ A := by rw [ha]; exact Finset.mem_singleton_self a
  refine ⟨a, (Finset.mem_sdiff.mp ha').2, ?_⟩
  rw [← Finset.sdiff_union_of_subset hsub, ha, Finset.singleton_union]

theorem q90 {n k : ℕ} {A₀ A₁ B₀ B₁ : Finset (Fin n)}
    (hA₀ : A₀.card = k) (hA₁ : A₁.card = k)
    (hB₀ : B₀.card = k + 1) (hB₁ : B₁.card = k + 1)
    (hA₀B₀ : A₀ ⊆ B₀) (hA₁B₀ : A₁ ⊆ B₀)
    (hA₀B₁ : A₀ ⊆ B₁) (hA₁B₁ : A₁ ⊆ B₁)
    (hneA : A₀ ≠ A₁) (hneB : B₀ ≠ B₁) : False := by
  exact hneB ((q39 hA₀ hA₁ hB₀ hA₀B₀ hA₁B₀ hneA).symm.trans
    (q39 hA₀ hA₁ hB₁ hA₀B₁ hA₁B₁ hneA))

theorem q88 {n k : ℕ} (A B : Fin 3 → Finset (Fin n))
    (ha : Function.Injective A) (hb : Function.Injective B)
    (hA : ∀ i, (A i).card = k) (hB : ∀ i, (B i).card = k + 1)
    (hsub : ∀ i, A i ⊆ B i ∧ A (i + 1) ⊆ B i) :
    ∃ (I : Finset (Fin n)) (i j l : Fin n),
      I.card + 1 = k ∧ i ∉ I ∧ j ∉ I ∧ l ∉ I ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      A 0 = insert i I ∧ A 1 = insert j I ∧ A 2 = insert l I ∧
      B 0 = insert i (insert j I) ∧ B 1 = insert j (insert l I) ∧
      B 2 = insert i (insert l I) := by
  have hu (i : Fin 3) : A i ∪ A (i + 1) = B i :=
    q39 (hA _) (hA _) (hB _) (hsub i).1 (hsub i).2
      (fun h => (by decide : ∀ j : Fin 3, j ≠ j + 1) i (ha h))
  have h01 : A 0 ∪ A 1 = B 0 := hu 0
  have h12 : A 1 ∪ A 2 = B 1 := hu 1
  have h20 : A 2 ∪ A 0 = B 2 := hu 2
  let I := A 0 ∩ A 1
  have hI0 : I ⊆ A 0 := Finset.inter_subset_left
  have hI1 : I ⊆ A 1 := Finset.inter_subset_right
  have hIC : I.card + 1 = k := by
    have hh := Finset.card_union_add_card_inter (A 0) (A 1)
    rw [h01, hA 0, hA 1, hB] at hh
    exact (by change (A 0 ∩ A 1).card + 1 = k; omega)
  obtain ⟨i, hi, hai⟩ := q15 rfl (by rw [hA, hIC]) hI0
  obtain ⟨j, hj, haj⟩ := q15 rfl (by rw [hA, hIC]) hI1
  have hij : i ≠ j := by
    intro e
    have eq : A 0 = A 1 := by rw [hai, haj, e]
    exact (by decide : (0 : Fin 3) ≠ 1) (ha eq)
  have hI2 : I ⊆ A 2 := by
    intro x hx
    by_contra hn
    have hdiff (Z : Finset (Fin n)) (hZ2 : (Z ∪ A 2).card = k + 1)
        (hxZ : x ∈ Z) : Z \ A 2 = {x} := by
      have hD := Finset.card_sdiff_add_card Z (A 2)
      rw [hA 2, hZ2] at hD
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (show (Z \ A 2).card = 1 by omega)
      have hxy : x ∈ Z \ A 2 := Finset.mem_sdiff.mpr ⟨hxZ, hn⟩
      rw [hy, Finset.mem_singleton] at hxy
      subst y
      exact hy
    have hd0 := hdiff (A 0) (by rw [Finset.union_comm, h20, hB]) (hI0 hx)
    have hd1 := hdiff (A 1) (by rw [h12, hB]) (hI1 hx)
    have take (Z : Finset (Fin n)) (a : Fin n) (hZa : Z = insert a I)
        (ha : a ∉ I) (hd : Z \ A 2 = {x}) : a ∈ A 2 := by
      by_contra hh
      have hz : a ∈ Z \ A 2 := Finset.mem_sdiff.mpr ⟨by simp [hZa], hh⟩
      rw [hd, Finset.mem_singleton] at hz
      exact ha (hz ▸ hx)
    have his := take _ _ hai hi hd0
    have hjs := take _ _ haj hj hd1
    have hsame : B 1 = B 2 := by
      rw [← h12, ← h20, hai, haj]
      ext a
      by_cases hi' : a = i
      · subst a
        simp [his]
      · by_cases hj' : a = j
        · subst a
          simp [hjs]
        · simp only [Finset.mem_union, Finset.mem_insert, hi', hj', false_or]
          exact or_comm
    exact (by decide : (1 : Fin 3) ≠ 2) (hb hsame)
  obtain ⟨l, hl, hal⟩ := q15 rfl (by rw [hA, hIC]) hI2
  have hil : i ≠ l := by
    intro e
    have eq : A 0 = A 2 := by rw [hai, hal, e]
    exact (by decide : (0 : Fin 3) ≠ 2) (ha eq)
  have hjl : j ≠ l := by
    intro e
    have eq : A 1 = A 2 := by rw [haj, hal, e]
    exact (by decide : (1 : Fin 3) ≠ 2) (ha eq)
  refine ⟨I, i, j, l, hIC, hi, hj, hl, hij, hil, hjl, hai, haj, hal, ?_, ?_, ?_⟩
  · rw [← h01, hai, haj]
    ext a
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  · rw [← h12, haj, hal]
    ext a
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  · rw [← h20, hai, hal]
    ext a
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto


end OMA.Cube10

open scoped BigOperators

namespace C10Binary

abbrev Vec (r : ℕ) := Fin r → ZMod 2

def q3 {n r : ℕ} (f : Fin n → Vec r) (T : Finset (Fin n)) : Prop :=
  LinearIndependent (ZMod 2) (fun i : T => f i)

def q6 {n r : ℕ} (a : Vec r) (f : Fin n → Vec r) (S : Finset (Fin n)) : Prop :=
  LinearIndependent (ZMod 2) (fun j : Option S => j.elim a (fun i => f i))

private abbrev q11 {r : ℕ} {ι : Type} (f : ι → Vec r) :=
  {v : Vec r // v ∉ Submodule.span (ZMod 2) (Set.range f)}

private theorem q27 {r : ℕ} {ι : Type} [Fintype ι]
    {f : ι → Vec r} (hf : LinearIndependent (ZMod 2) f) :
    Nat.card (q11 f) = 2 ^ r - 2 ^ Fintype.card ι := by
  classical
  let spanF := Submodule.span (ZMod 2) (Set.range f)
  have h : Nat.card spanF = 2 ^ Fintype.card ι := by
    calc
      Nat.card spanF = Nat.card (ι → ZMod 2) :=
        Nat.card_congr (Module.Basis.span hf).equivFun.toEquiv
      _ = _ := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
  have h' : Nat.card (Vec r) = 2 ^ r := by simp [Vec]
  change ((spanF : Set (Vec r))ᶜ : Set (Vec r)).ncard = _
  rw [Set.ncard_compl, ← Nat.card_coe_set_eq]
  change Nat.card (Vec r) - Nat.card spanF = _
  rw [h, h']

private theorem q87 {r : ℕ} {ι : Type} [Fintype ι]
    {f : ι → Vec r} (hf : LinearIndependent (ZMod 2) f) (hc : Fintype.card ι = r) :
    Submodule.span (ZMod 2) (Set.range f) = ⊤ := by
  have h := q27 hf
  rw [hc, Nat.sub_self] at h
  apply top_unique
  intro v _
  by_contra hv
  let : Nonempty (q11 f) := ⟨⟨v, hv⟩⟩
  exact (Nat.ne_of_gt (Nat.card_pos (α := q11 f))) h

theorem q99 {n r : ℕ} {f : Fin n → Vec r} {T : Finset (Fin n)}
    (hT : T.card = r) (h : q3 f T) :
    Submodule.span (ZMod 2) (Set.range (fun i : T => f i)) = ⊤ :=
  q87 h (by simpa using hT)

theorem goodLower_span {n r : ℕ} {a : Vec r} {f : Fin n → Vec r} {S : Finset (Fin n)}
    (hS : S.card + 1 = r) (h : q6 a f S) :
    Submodule.span (ZMod 2) (Set.range (fun j : Option S => j.elim a (fun i => f i))) = ⊤ :=
  q87 h (by simpa using hS)

private noncomputable def q1 (r k : ℕ) : ℕ :=
  Nat.card {f : Fin k → Vec r // LinearIndependent (ZMod 2) f}

private theorem q62 (r : ℕ) : q1 r 0 = 1 := by
  simp only [q1, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun _ _ => Subtype.ext (funext fun i => i.elim0)⟩,
    ⟨⟨Fin.elim0, linearIndependent_empty_type⟩⟩⟩

private theorem q63 (r k : ℕ) :
    q1 r (k + 1) = q1 r k * (2 ^ r - 2 ^ k) := by
  classical
  let : Fintype {f : Fin k → Vec r // LinearIndependent (ZMod 2) f} := Fintype.ofFinite _
  unfold q1
  rw [Nat.card_congr (equiv_linearIndependent (K := ZMod 2) (V := Vec r) k), Nat.card_sigma]
  have fiber (f : {f : Fin k → Vec r // LinearIndependent (ZMod 2) f}) :
      Nat.card ((Submodule.span (ZMod 2) (Set.range f.val))ᶜ : Set (Vec r)) =
        2 ^ r - 2 ^ k := by
    calc
      Nat.card ((Submodule.span (ZMod 2) (Set.range f.val))ᶜ : Set (Vec r)) =
          Nat.card (q11 f.val) := Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
      _ = 2 ^ r - 2 ^ k := by simpa only [Fintype.card_fin] using q27 f.property
  simp only [fiber, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.card_eq_fintype_card]

-- A finite union bound expressed using the exact recurrence for independent tuples.
private theorem q58 (r k : ℕ) (hk : k ≤ r) :
    (2 ^ r) ^ k * (2 ^ r - 2 ^ k) ≤ (2 ^ r) * q1 r k := by
  induction k with
  | zero => simp [q62]
  | succ k ih =>
    have hOld := ih (Nat.le_of_succ_le hk)
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    have hmono : 2 ^ (k + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hk
    let a := 2 ^ k
    let d := 2 ^ r - 2 ^ (k + 1)
    have hN : 2 ^ r = d + a + a := by dsimp [d, a]; omega
    have hD : 2 ^ r - 2 ^ k = d + a := by
      change 2 ^ r - a = _
      rw [hN]
      exact Nat.add_sub_cancel (d + a) a
    have hstd : 2 ^ r * (2 ^ r - 2 ^ (k + 1)) ≤ (2 ^ r - 2 ^ k) * (2 ^ r - 2 ^ k) := by
      calc
        2 ^ r * (2 ^ r - 2 ^ (k + 1)) = (d + a + a) * d := by
          change 2 ^ r * d = _
          rw [hN]
        _ ≤ (d + a) * (d + a) := by
          have he : (d + a) * (d + a) = (d + a + a) * d + a * a := by ring
          rw [he]
          exact Nat.le_add_right _ _
        _ = _ := by rw [hD]
    rw [q63]
    calc
      (2 ^ r) ^ (k + 1) * (2 ^ r - 2 ^ (k + 1)) =
          (2 ^ r) ^ k * (2 ^ r * (2 ^ r - 2 ^ (k + 1))) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ (2 ^ r) ^ k * ((2 ^ r - 2 ^ k) * (2 ^ r - 2 ^ k)) := Nat.mul_le_mul_left _ hstd
      _ = ((2 ^ r) ^ k * (2 ^ r - 2 ^ k)) * (2 ^ r - 2 ^ k) := by rw [Nat.mul_assoc]
      _ ≤ ((2 ^ r) * q1 r k) * (2 ^ r - 2 ^ k) := Nat.mul_le_mul_right _ hOld
      _ = _ := by rw [Nat.mul_assoc]

private theorem q64 (k : ℕ) :
    (2 ^ (k + 1)) ^ k ≤ 2 * q1 (k + 1) k := by
  have h := q58 (k + 1) k (Nat.le_succ k)
  have he : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
  have hs : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by omega
  rw [hs] at h
  have hmul : 2 ^ (k + 1) * q1 (k + 1) k =
      (2 * q1 (k + 1) k) * 2 ^ k := by
    conv_lhs => rw [he]
    ac_rfl
  rw [hmul] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide))

private abbrev Inner (ι : Type) (r : ℕ) := (ι → Vec r) × (Vec r × Vec r)

private def q35 {ι : Type} {r : ℕ} (p : Inner ι r) : Prop :=
  LinearIndependent (ZMod 2) p.1 ∧
    p.2.1 ∉ Submodule.span (ZMod 2) (Set.range p.1) ∧
    p.2.2 ∉ Submodule.span (ZMod 2) (Set.range p.1)

private def q100 {ι : Type} {r : ℕ} :
    {p : Inner ι r // q35 p} ≃
      Σ f : {f : ι → Vec r // LinearIndependent (ZMod 2) f},
        q11 f.val × q11 f.val where
  toFun p := ⟨⟨p.val.1, p.property.1⟩, ⟨p.val.2.1, p.property.2.1⟩,
    ⟨p.val.2.2, p.property.2.2⟩⟩
  invFun p := ⟨⟨p.1.val, p.2.1.val, p.2.2.val⟩, p.1.property, p.2.1.property, p.2.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem q105 (ι : Type) [Fintype ι] (r : ℕ) :
    Nat.card {p : Inner ι r // q35 p} =
      q1 r (Fintype.card ι) * (2 ^ r - 2 ^ Fintype.card ι) ^ 2 := by
  classical
  let : Fintype {f : ι → Vec r // LinearIndependent (ZMod 2) f} := Fintype.ofFinite _
  let e := Fintype.equivFin ι
  have hcard : Nat.card {f : ι → Vec r // LinearIndependent (ZMod 2) f} =
      q1 r (Fintype.card ι) := by
    unfold q1
    refine Nat.card_congr (((e.arrowCongr (Equiv.refl (Vec r))).subtypeEquiv) ?_)
    intro f
    exact (linearIndependent_equiv e.symm).symm
  rw [Nat.card_congr q100, Nat.card_sigma]
  have fiber (f : {f : ι → Vec r // LinearIndependent (ZMod 2) f}) :
      Nat.card (q11 f.val × q11 f.val) = (2 ^ r - 2 ^ Fintype.card ι) ^ 2 := by
    rw [Nat.card_prod, q27 f.property, pow_two]
  simp only [fiber, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card (α := {f : ι → Vec r // LinearIndependent (ZMod 2) f}), hcard]

private theorem q98 (ι : Type) [Fintype ι] :
    Nat.card (Inner ι (Fintype.card ι + 1)) ≤
      8 * Nat.card {p : Inner ι (Fintype.card ι + 1) // q35 p} := by
  let k := Fintype.card ι
  change Nat.card (Inner ι (k + 1)) ≤ _
  rw [q105]
  change Nat.card (Inner ι (k + 1)) ≤ 8 * (q1 (k + 1) k * (2 ^ (k + 1) - 2 ^ k) ^ 2)
  have hvec : Nat.card (Vec (k + 1)) = 2 ^ (k + 1) := by simp [Vec]
  have hι : Nat.card ι = k := Nat.card_eq_fintype_card
  have hfun : Nat.card (ι → Vec (k + 1)) = (2 ^ (k + 1)) ^ k := by
    rw [Nat.card_fun, hvec, hι]
  have hdouble : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
  have hhalf : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by omega
  simp only [Inner, Nat.card_prod, hfun, hvec, hhalf]
  calc
    (2 ^ (k + 1)) ^ k * (2 ^ (k + 1) * 2 ^ (k + 1)) =
        (2 ^ (k + 1)) ^ k * (4 * (2 ^ k) ^ 2) := by
      have he : 2 ^ (k + 1) * 2 ^ (k + 1) = 4 * (2 ^ k) ^ 2 := by rw [hdouble]; ring
      rw [he]
    _ ≤ (2 * q1 (k + 1) k) * (4 * (2 ^ k) ^ 2) :=
      Nat.mul_le_mul_right _ (q64 k)
    _ = _ := by ring

private abbrev Rest {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :=
  {i : Fin n // i ∉ insert j S}

private def q82 {n r : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) :
    (Vec r × (Fin n → Vec r)) ≃ Inner S r × (Rest S j → Vec r) where
  toFun q := ((fun i => q.2 i, q.1, q.2 j), fun i => q.2 i)
  invFun w := (w.1.2.1, fun i =>
    if hi : i ∈ S then w.1.1 ⟨i, hi⟩
    else if hij : i = j then w.1.2.2
    else w.2 ⟨i, by simp [hij, hi]⟩)
  left_inv q := by
    apply Prod.ext
    · rfl
    · funext i
      dsimp
      split_ifs with hi hij
      · rfl
      · subst i
        rfl
      · rfl
  right_inv := by
    rintro ⟨⟨g, a, b⟩, h⟩
    apply Prod.ext
    · apply Prod.ext
      · funext i
        simp [i.property]
      · apply Prod.ext
        · rfl
        · simp [hj]
    · funext i
      have hout := Finset.mem_insert.not.mp i.property
      have hn : i.val ∉ S := fun hi => hout (Or.inr hi)
      have hj' : i.val ≠ j := fun hi => hout (Or.inl hi)
      simp [hn, hj']

private theorem q85 {n r : ℕ} {f : Fin n → Vec r}
    {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) :
    q3 f (insert j S) ↔ q3 f S ∧
      f j ∉ Submodule.span (ZMod 2) (Set.range (fun i : S => f i)) := by
  change LinearIndepOn (ZMod 2) f (↑(insert j S) : Set (Fin n)) ↔ _
  have he : Set.range (fun i : S => f i) = f '' (S : Set (Fin n)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [Finset.coe_insert, linearIndepOn_insert hj, he]
  rfl

private theorem q104 {n r : ℕ} {a : Vec r} {f : Fin n → Vec r}
    {S : Finset (Fin n)} : q6 a f S ↔ q3 f S ∧
      a ∉ Submodule.span (ZMod 2) (Set.range (fun i : S => f i)) := by
  unfold q6 q3
  rw [linearIndependent_option]
  rfl

open Classical in
/-- In the binary labeling, both bases of any given layer edge occur on at least
an eighth of all choices of the anchor and coordinate vectors. -/
theorem q111 {n r : ℕ} (S : Finset (Fin n)) (j : Fin n)
    (hS : S.card + 1 = r) (hj : j ∉ S) :
    Fintype.card (Vec r × (Fin n → Vec r)) ≤
      8 * (Finset.univ.filter (fun q : Vec r × (Fin n → Vec r) =>
        q6 q.1 q.2 S ∧ q3 q.2 (insert j S))).card := by
  let P (q : Vec r × (Fin n → Vec r)) := q6 q.1 q.2 S ∧ q3 q.2 (insert j S)
  let e := q82 (r := r) hj
  have e' : {q // P q} ≃ {p : Inner S r // q35 p} × (Rest S j → Vec r) := by
    refine (e.subtypeEquiv (q := fun p => q35 p.1) ?_).trans Equiv.prodSubtypeFstEquivSubtypeProd
    rintro ⟨a, f⟩
    change (q6 a f S ∧ q3 f (insert j S)) ↔ q35 ((fun i : S => f i), a, f j)
    rw [q104, q85 hj]
    constructor
    · rintro ⟨⟨hf, ha⟩, _, hj⟩
      exact ⟨hf, ha, hj⟩
    · rintro ⟨hf, ha, hj⟩
      exact ⟨⟨hf, ha⟩, hf, hj⟩
  have hfilter : Nat.card {q // P q} = (Finset.univ.filter P).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (by simp)
  have hinner : Nat.card (Inner S r) ≤ 8 * Nat.card {p : Inner S r // q35 p} := by
    have hr : Fintype.card S + 1 = r := by simpa using hS
    rw [← hr]
    exact q98 S
  change Fintype.card (Vec r × (Fin n → Vec r)) ≤ 8 * (Finset.univ.filter P).card
  rw [← Nat.card_eq_fintype_card, ← hfilter, Nat.card_congr e, Nat.card_congr e']
  simpa only [Nat.card_prod, Nat.mul_assoc] using
    Nat.mul_le_mul_right (Nat.card (Rest S j → Vec r)) hinner

end C10Binary

namespace C10Binary

private lemma q33 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (W : Submodule (ZMod 2) V) (x y z : V)
    (hspan : W ⊔ Submodule.span (ZMod 2) ({x, y} : Set V) = ⊤)
    (hz : z ∉ W) (hzx : z - x ∉ W) (hzy : z - y ∉ W) :
    z - (x + y) ∈ W := by
  have hcovered : z ∈ W ⊔ Submodule.span (ZMod 2) ({x, y} : Set V) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hcovered
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hu
  have binary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases binary c with rfl | rfl <;> rcases binary d with rfl | rfl
  · exact False.elim (hz (by simpa using hw))
  · exact False.elim (hzy (by simpa using hw))
  · exact False.elim (hzx (by simpa using hw))
  · simpa using hw

private abbrev q7 {n r : ℕ} (f : Fin n → Vec r) (S : Finset (Fin n)) :=
  Submodule.span (ZMod 2) (f '' (S : Set (Fin n)))

private lemma q61 {n r : ℕ} (f : Fin n → Vec r) (S : Finset (Fin n)) :
    Set.range (fun i : S => f i) = f '' (S : Set (Fin n)) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.property, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

private lemma q77 {n r : ℕ} {f : Fin n → Vec r} {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ S) (h : q3 f (insert i S)) : f i ∉ q7 f S := by
  change LinearIndepOn (ZMod 2) f (↑(insert i S) : Set (Fin n)) at h
  rw [Finset.coe_insert] at h
  exact h.notMem_span_of_insert hi

private lemma q49 {n r : ℕ} {a : Vec r} {f : Fin n → Vec r} {S : Finset (Fin n)}
    (h : q6 a f S) : a ∉ q7 f S := by
  unfold q7
  rw [← q61]
  exact ((linearIndependent_option (K := ZMod 2)
    (v := fun i : Option S => i.elim a (fun j => f j))).mp h).2

private lemma q9 {n r : ℕ} {a : Vec r} {f : Fin n → Vec r}
    {I : Finset (Fin n)} {i : Fin n} (h : a ∉ q7 f (insert i I)) :
    a ∉ q7 f I ∧ a - f i ∉ q7 f I := by
  have lift : q7 f I ≤ q7 f (insert i I) :=
    Submodule.span_mono (Set.image_mono fun _ hx => Finset.mem_insert_of_mem hx)
  have hi : f i ∈ q7 f (insert i I) :=
    Submodule.subset_span ⟨i, Finset.mem_insert_self _ _, rfl⟩
  exact ⟨fun ha => h (lift ha), fun ha => h (by simpa using add_mem (lift ha) hi)⟩

/-- A binary independent-set layer contains no middle-layer six-cycle pattern.
The two unused dimensions have just three nonzero binary classes. -/
theorem q73 {n r : ℕ} {a : Vec r} {f : Fin n → Vec r}
    {I : Finset (Fin n)} {i j k : Fin n}
    (hcard : I.card + 2 = r) (hi : i ∉ I) (hj : j ∉ I) (hk : k ∉ I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (uij : q3 f (insert i (insert j I)))
    (uik : q3 f (insert i (insert k I)))
    (ujk : q3 f (insert j (insert k I)))
    (li : q6 a f (insert i I))
    (lj : q6 a f (insert j I))
    (lk : q6 a f (insert k I)) : False := by
  classical
  have hii : i ∉ insert j I := by simp [hij, hi]
  have hki : k ∉ insert i I := by simp [Ne.symm hik, hk]
  have hkj : k ∉ insert j I := by simp [Ne.symm hjk, hk]
  have hpairCard : (insert i (insert j I)).card = r := by
    rw [Finset.card_insert_of_notMem hii, Finset.card_insert_of_notMem hj]
    exact hcard
  have hfull := q99 hpairCard uij
  rw [q61] at hfull
  have hspan : q7 f I ⊔ Submodule.span (ZMod 2) ({f i, f j} : Set (Vec r)) = ⊤ := by
    simpa only [q7, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert,
      sup_assoc, sup_left_comm, sup_comm] using hfull
  have uik' : q3 f (insert k (insert i I)) := by
    rwa [Finset.insert_comm]
  have ujk' : q3 f (insert k (insert j I)) := by
    rwa [Finset.insert_comm]
  have ⟨ha, hai⟩ := q9 (q49 li)
  have ⟨_, haj⟩ := q9 (q49 lj)
  have ⟨_, hak⟩ := q9 (q49 lk)
  have ⟨hfk, hfki⟩ := q9 (q77 hki uik')
  have ⟨_, hfkj⟩ := q9 (q77 hkj ujk')
  have addClass := q33 (q7 f I) (f i) (f j) a hspan ha hai haj
  have thirdClass := q33 (q7 f I) (f i) (f j) (f k) hspan hfk hfki hfkj
  exact hak (by simpa only [sub_sub_sub_cancel_right] using sub_mem addClass thirdClass)

end C10Binary

namespace C10Binary

def q5 {n : ℕ} (u : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => u i = true

def vertex {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

theorem q75 {n : ℕ} (u : Fin n → Bool) (i : Fin n) :
    i ∈ q5 u ↔ u i = true := by
  simp [q5]

@[simp] theorem support_vertex {n : ℕ} (S : Finset (Fin n)) : q5 (vertex S) = S := by
  ext i
  simp [q75, vertex]

@[simp] theorem vertex_support {n : ℕ} (u : Fin n → Bool) : vertex (q5 u) = u := by
  funext i
  cases hi : u i <;> simp [vertex, q75, hi]

theorem support_injective {n : ℕ} : Function.Injective (@q5 n) := by
  intro u v h
  simpa using congrArg vertex h

theorem q95 {n : ℕ} (u v : Fin n → Bool) :
    OMA.Cube10.changed (q5 u) (q5 v) =
      Finset.univ.filter (fun i : Fin n => u i ≠ v i) := by
  ext i
  cases hu : u i <;> cases hv : v i <;> simp [OMA.Cube10.changed, q75, hu, hv]

theorem q17 {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) :
    OMA.Cube10.changed S (insert j S) = {j} := by
  ext i
  by_cases hi : i = j
  · subst i
    simp [OMA.Cube10.changed, hj]
  · simp [OMA.Cube10.changed, hi]

abbrev q2 (n k : ℕ) := Vec (k + 1) × (Fin n → Vec (k + 1))

abbrev LayerEdgeIndex (n k : ℕ) :=
  {p : Finset (Fin n) × Fin n // p.1.card = k ∧ p.2 ∉ p.1}

def q71 {n k : ℕ} (q : q2 n k) (S T : Finset (Fin n)) : Prop :=
  S.card = k ∧ T.card = k + 1 ∧ q6 q.1 q.2 S ∧ q3 q.2 T ∧
    (OMA.Cube10.changed S T).card = 1

theorem q94 {n k : ℕ} (q : q2 n k) {S : Finset (Fin n)}
    {j : Fin n} (hS : S.card = k) (hj : j ∉ S) (hl : q6 q.1 q.2 S)
    (hu : q3 q.2 (insert j S)) : q71 q S (insert j S) := by
  refine ⟨hS, ?_, hl, hu, ?_⟩
  · rw [Finset.card_insert_of_notMem hj, hS]
  · simp [q17 hj]

end C10Binary

namespace C10Binary

abbrev CubeEdgeIndex (n : ℕ) :=
  {p : Finset (Fin n) × Fin n // p.2 ∉ p.1}

namespace CubeEdgeIndex

def lower {n : ℕ} (e : CubeEdgeIndex n) : Finset (Fin n) := e.1.1
def axis {n : ℕ} (e : CubeEdgeIndex n) : Fin n := e.1.2
def upper {n : ℕ} (e : CubeEdgeIndex n) : Finset (Fin n) := insert e.axis e.lower

theorem axis_notMem {n : ℕ} (e : CubeEdgeIndex n) : e.axis ∉ e.lower := e.2

theorem upper_card {n : ℕ} (e : CubeEdgeIndex n) : e.upper.card = e.lower.card + 1 :=
  Finset.card_insert_of_notMem e.axis_notMem

end CubeEdgeIndex

def q44 {n : ℕ} (keep : CubeEdgeIndex n → Prop) : SimpleGraph (Fin n → Bool) where
  Adj u v := ∃ e, keep e ∧
    ((q5 u = e.lower ∧ q5 v = e.upper) ∨
      (q5 v = e.lower ∧ q5 u = e.upper))
  symm := ⟨fun _ _ ⟨e, he, hor⟩ => ⟨e, he, hor.symm⟩⟩
  loopless := ⟨fun u h => by
    obtain ⟨e, _, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := h
    all_goals
      have hEq := congrArg Finset.card (h₁.symm.trans h₂)
      rw [e.upper_card] at hEq
      omega⟩

def q23 (n : ℕ) : SimpleGraph (Fin n → Bool) :=
  q44 (fun _ : CubeEdgeIndex n => True)

private theorem q42 {n : ℕ} {S T : Finset (Fin n)} {j : Fin n}
    (h : OMA.Cube10.changed S T = {j}) (hjT : j ∈ T) :
    T = insert j S := by
  ext i
  by_cases hi : i = j
  · subst i
    simp [hjT]
  · have hn : i ∉ OMA.Cube10.changed S T := by simp [h, hi]
    simp only [OMA.Cube10.changed, Finset.mem_union, Finset.mem_sdiff] at hn
    simp only [Finset.mem_insert, hi, false_or]
    tauto

theorem q80 {n : ℕ} (u v : Fin n → Bool) :
    (q23 n).Adj u v ↔ (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card = 1 := by
  rw [← q95]
  constructor
  · rintro ⟨e, _, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · simp only [hu, hv, CubeEdgeIndex.upper, q17 e.axis_notMem,
        Finset.card_singleton]
    · have hc : OMA.Cube10.changed e.upper e.lower = OMA.Cube10.changed e.lower e.upper := by
        simp [OMA.Cube10.changed, Finset.union_comm]
      rw [hu, hv, hc]
      simp only [CubeEdgeIndex.upper, q17 e.axis_notMem,
        Finset.card_singleton]
  · intro h
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h
    have hjin : j ∈ OMA.Cube10.changed (q5 u) (q5 v) := by simp [hj]
    rcases (show (j ∈ q5 u ∧ j ∉ q5 v) ∨ (j ∈ q5 v ∧ j ∉ q5 u) from
      by simpa [OMA.Cube10.changed] using hjin) with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · have hs : OMA.Cube10.changed (q5 v) (q5 u) = {j} := by
        rwa [OMA.Cube10.changed, Finset.union_comm, ← OMA.Cube10.changed]
      exact ⟨⟨(q5 v, j), hv⟩, trivial, Or.inr ⟨rfl, q42 hs hu⟩⟩
    · exact ⟨⟨(q5 u, j), hu⟩, trivial, Or.inl ⟨rfl, q42 hj hv⟩⟩

theorem q60 {n : ℕ} (keep : CubeEdgeIndex n → Prop) :
    q44 keep ≤ q23 n := by
  rintro u v ⟨e, _, h⟩
  exact ⟨e, trivial, h⟩

private def q31 {n : ℕ} (e : CubeEdgeIndex n) : Sym2 (Fin n → Bool) :=
  s(vertex e.lower, vertex e.upper)

private lemma q76 {n : ℕ} {S : Finset (Fin n)} {v : Fin n → Bool} :
    vertex S = v ↔ S = q5 v := by
  constructor
  · intro h
    simpa using congrArg q5 h
  · intro h
    rw [h, vertex_support]

private lemma q46 {n : ℕ} : Function.Injective (@q31 n) := by
  intro e f he
  simp only [q31, Sym2.eq_iff, q76, support_vertex] at he
  rcases he with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · have hj : e.axis ∈ f.upper := by
      rw [← hu]
      exact Finset.mem_insert_self _ _
    have ha : e.axis = f.axis :=
      (Finset.mem_insert.mp hj).resolve_right (by rw [← hl]; exact e.axis_notMem)
    exact Subtype.ext (Prod.ext hl ha)
  · have h₁ := congrArg Finset.card hl
    have h₂ := congrArg Finset.card hu
    rw [f.upper_card] at h₁
    rw [e.upper_card] at h₂
    omega

open Classical in
theorem q22 {n : ℕ} (keep : CubeEdgeIndex n → Prop) :
    (q44 keep).edgeSet.ncard =
      ((Finset.univ : Finset (CubeEdgeIndex n)).filter keep).card := by
  have hImage : (↑(((Finset.univ : Finset (CubeEdgeIndex n)).filter keep).image q31) :
      Set (Sym2 (Fin n → Bool))) = (q44 keep).edgeSet := by
    ext z
    induction z using Sym2.inductionOn with
    | hf u v =>
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_edgeSet, q31, Sym2.eq_iff, q76, q44]
      simp only [eq_comm]
  rw [← hImage, Set.ncard_coe_finset, Finset.card_image_of_injective _ q46]

def q16 {n : ℕ} (S : Finset (Fin n)) : Fin 2 :=
  ⟨S.card % 2, Nat.mod_lt _ (by decide)⟩

def q89 {n : ℕ} (S : Finset (Fin n)) (j : Fin n) : Fin 2 :=
  ⟨OMA.Cube10.prefixColor S j, Nat.mod_lt _ (by decide)⟩

abbrev q18 (n : ℕ) := ∀ k : ℕ, q2 n k × Fin 2

def q78 {n : ℕ} (parity : Fin 2) (select : q18 n) (e : CubeEdgeIndex n) : Prop :=
  let q := select e.lower.card
  q16 e.lower = parity ∧ q6 q.1.1 q.1.2 e.lower ∧ q3 q.1.2 e.upper ∧
    q89 e.lower e.axis = q.2

def q13 {n : ℕ} (parity : Fin 2) (select : q18 n) :
    SimpleGraph (Fin n → Bool) :=
  q44 (q78 parity select)

theorem q81 {n : ℕ} (parity : Fin 2) (select : q18 n) (u v : Fin n → Bool) :
    (q13 parity select).Adj u v ↔ ∃ (S : Finset (Fin n)) (j : Fin n),
      j ∉ S ∧ S.card % 2 = parity.val ∧
      q6 (select S.card).1.1 (select S.card).1.2 S ∧
      q3 (select S.card).1.2 (insert j S) ∧
      OMA.Cube10.prefixColor S j = (select S.card).2.val ∧
      ((q5 u = S ∧ q5 v = insert j S) ∨ (q5 v = S ∧ q5 u = insert j S)) := by
  constructor
  · rintro ⟨e, ⟨hp, hl, hu, hc⟩, h⟩
    exact ⟨e.lower, e.axis, e.axis_notMem, congrArg Fin.val hp, hl, hu, congrArg Fin.val hc, h⟩
  · rintro ⟨S, j, hj, hp, hl, hu, hc, h⟩
    exact ⟨⟨(S, j), hj⟩, ⟨Fin.ext hp, hl, hu, Fin.ext hc⟩, h⟩

end C10Binary

namespace C10Binary

open OMA.Cube10

def q12 {n k : ℕ} (q : q2 n k) (s t : Finset (Fin n)) : Prop :=
  q71 q s t ∨ q71 q t s

theorem q40 {n k : ℕ} (q : q2 n k)
    (s t : Finset (Fin n)) (h : q12 q s t) :
    (s.card = k ∧ t.card = k + 1) ∨ (s.card = k + 1 ∧ t.card = k) := by
  rcases h with h | h
  · exact Or.inl ⟨h.1, h.2.1⟩
  · exact Or.inr ⟨h.2.1, h.1⟩

private lemma q107 {n k : ℕ} {q : q2 n k} {s t : Finset (Fin n)}
    (h : q71 q s t) : s ⊆ t ∧ q6 q.1 q.2 s ∧ q3 q.2 t := by
  obtain ⟨hS, hT, hl, hu, hadj⟩ := h
  have hc : t.card = s.card + 1 := by rw [hT, hS]
  obtain ⟨i, _, he⟩ := q19 hc hadj
  exact ⟨he ▸ Finset.subset_insert _ _, hl, hu⟩

private lemma q53 {m n k : ℕ} {q : q2 n k}
    (hc : q28 (m + 2) (q12 q)) :
    ∃ s : Fin (m + 2) → Finset (Fin n), Function.Injective s ∧
      (∀ i, (s i).card = k + i.val % 2) ∧
      ∀ i, if i.val % 2 = 0
        then s i ⊆ s (i + 1) ∧ q6 q.1 q.2 (s i) ∧ q3 q.2 (s (i + 1))
        else s (i + 1) ⊆ s i ∧ q6 q.1 q.2 (s (i + 1)) ∧ q3 q.2 (s i) := by
  obtain ⟨s, hinj, hs, hcard⟩ := q96 hc (q40 q)
  refine ⟨s, hinj, hcard, ?_⟩
  intro i
  have hi := hcard i
  by_cases h : i.val % 2 = 0
  · rw [if_pos h]
    rcases hs i with h' | h'
    · exact q107 h'
    · have hbig := h'.2.1
      omega
  · rw [if_neg h]
    rcases hs i with h' | h'
    · have hsmall := h'.1
      omega
    · exact q107 h'

theorem q84 {n k : ℕ} (q : q2 n k) :
    ¬ q28 4 (q12 q) := by
  intro h
  obtain ⟨s, hinj, hs, hstep⟩ := q53 (m := 2) h
  have h0 : s 0 ⊆ s 1 := (hstep 0).1
  have h1 : s 2 ⊆ s 1 := (hstep 1).1
  have h2 : s 2 ⊆ s 3 := (hstep 2).1
  have h3 : s 0 ⊆ s 3 := (hstep 3).1
  exact q90 (hs 0) (hs 2) (hs 1) (hs 3)
    h0 h1 h3 h2
    (fun h => (by decide : (0 : Fin 4) ≠ 2) (hinj h))
    (fun h => (by decide : (1 : Fin 4) ≠ 3) (hinj h))

private def q47 (i : Fin 3) : Fin 6 := ⟨2 * i.val, by have := i.isLt; omega⟩

private def sixOdd (i : Fin 3) : Fin 6 := ⟨2 * i.val + 1, by have := i.isLt; omega⟩

private lemma q109 : ∀ i : Fin 3, q47 i + 1 = sixOdd i := by decide +kernel

private lemma q114 : ∀ i : Fin 3, sixOdd i + 1 = q47 (i + 1) := by decide +kernel

private lemma q115 : Function.Injective q47 := by decide +kernel

private lemma q119 : Function.Injective sixOdd := by decide +kernel

theorem q83 {n k : ℕ} (q : q2 n k) :
    ¬ q28 6 (q12 q) := by
  intro h
  obtain ⟨s, hinj, hs, hstep⟩ := q53 (m := 4) h
  let A (i : Fin 3) := s (q47 i)
  let B (i : Fin 3) := s (sixOdd i)
  have hAsize (i : Fin 3) : (A i).card = k := by simpa [A, q47] using hs (q47 i)
  have hBsize (i : Fin 3) : (B i).card = k + 1 := by simpa [B, sixOdd] using hs (sixOdd i)
  have hsub1 (i : Fin 3) : A i ⊆ B i ∧ q6 q.1 q.2 (A i) ∧ q3 q.2 (B i) := by
    have e : (q47 i).val % 2 = 0 := by simp [q47]
    have hi := hstep (q47 i)
    rw [if_pos e, q109 i] at hi
    exact hi
  have hsub2 (i : Fin 3) : A (i + 1) ⊆ B i := by
    have e : (sixOdd i).val % 2 ≠ 0 := by simp [sixOdd]
    have hi := hstep (sixOdd i)
    rw [if_neg e, q114] at hi
    exact hi.1
  obtain ⟨I, a, b, c, hI, ha, hb, hc, hab, hac, hbc, hA0, hA1, hA2, hB0, hB1, hB2⟩ :=
    q88 A B (hinj.comp q115) (hinj.comp q119) hAsize hBsize
      (fun i => ⟨(hsub1 i).1, hsub2 i⟩)
  apply q73 (a := q.1) (f := q.2) (I := I) (i := a) (j := b) (k := c)
    (by omega) ha hb hc hab hac hbc
  · simpa only [hB0] using (hsub1 0).2.2
  · simpa only [hB2] using (hsub1 2).2.2
  · simpa only [hB1] using (hsub1 1).2.2
  · simpa only [hA0] using (hsub1 0).2.1
  · simpa only [hA1] using (hsub1 1).2.1
  · simpa only [hA2] using (hsub1 2).2.1


end C10Binary

namespace C10Binary

open OMA.Cube10

private def q68 {n k : ℕ} (q : q2 n k) (c : ℕ)
    (s t : Finset (Fin n)) : Prop :=
  ∃ j : Fin n,
    (q71 q s t ∧ t = insert j s ∧ j ∉ s ∧ prefixColor s j = c) ∨
    (q71 q t s ∧ s = insert j t ∧ j ∉ t ∧ prefixColor t j = c)

private theorem q57 {n k : ℕ} (q : q2 n k) (c : ℕ) :
    ¬ q28 10 (q68 q c) := by
  intro h
  have hSizes (s t : Finset (Fin n)) (h : q68 q c s t) :
      (s.card = k ∧ t.card = k + 1) ∨ (s.card = k + 1 ∧ t.card = k) := by
    obtain ⟨j, h | h⟩ := h
    · exact Or.inl ⟨h.1.1, h.1.2.1⟩
    · exact Or.inr ⟨h.1.2.1, h.1.1⟩
  obtain ⟨s, hinj, hstep, hs⟩ := q96 (m := 8) h hSizes
  have hchoose (i : Ten) : ∃ j : Fin n,
      (if i.val % 2 = 0 then s (i + 1) = insert j (s i) ∧ j ∉ s i
        else s i = insert j (s (i + 1)) ∧ j ∉ s (i + 1)) ∧
      prefixColor (s i) j = c := by
    have hcard := hs i
    obtain ⟨j, he | he⟩ := hstep i
    · have h : i.val % 2 = 0 := by have := he.1.1; omega
      exact ⟨j, if_pos h ▸ ⟨he.2.1, he.2.2.1⟩, he.2.2.2⟩
    · have h : i.val % 2 ≠ 0 := by have := he.1.2.1; omega
      refine ⟨j, if_neg h ▸ ⟨he.2.1, he.2.2.1⟩, ?_⟩
      rw [he.2.1, q79]
      exact he.2.2.2
  choose d hd hm using hchoose
  have hV (i : Ten) : ((s i).card = k ∧ q6 q.1 q.2 (s i)) ∨
      ((s i).card = k + 1 ∧ q3 q.2 (s i)) := by
    obtain ⟨j, he | he⟩ := hstep i
    · exact Or.inl ⟨he.1.1, he.1.2.2.1⟩
    · exact Or.inr ⟨he.1.2.1, he.1.2.2.2.1⟩
  have hSub (i j : Ten) (hDiff : (changed (s i) (s j)).card = 1) :
      q12 q (s i) (s j) := by
    have opposite : (s i).card ≠ (s j).card := by
      intro he
      have hEven := q67 _ _ (congrArg (· % 2) he)
      rw [hDiff] at hEven
      contradiction
    rcases hV i with hi | hi <;> rcases hV j with hj | hj
    · exact (opposite (hi.1.trans hj.1.symm)).elim
    · exact Or.inl ⟨hi.1, hj.1, hi.2, hj.2, hDiff⟩
    · exact Or.inr ⟨hj.1, hi.1, hj.2, hi.2, by rw [q38]; exact hDiff⟩
    · exact (opposite (hi.1.trans hj.1.symm)).elim
  exact q103 s d hd hs hinj _ hSub (q84 q) (q83 q) c hm

private def q21 (b : Fin 2) (w : ℕ) : ℕ :=
  if w % 2 = b.val then w else w - 1

private lemma q24 (b : Fin 2) {w : ℕ} (h : w % 2 = b.val) :
    q21 b w = w := if_pos h

private lemma q55 (b : Fin 2) {w : ℕ} (h : w % 2 = b.val) :
    q21 b (w + 1) = w := by
  have hn : (w + 1) % 2 ≠ b.val := by omega
  change (if (w + 1) % 2 = b.val then w + 1 else (w + 1) - 1) = w
  rw [if_neg hn, Nat.add_sub_cancel]

private lemma q101 {V : Type*} (f : Ten → V)
    (h : ∀ i, f i = f (i + 1)) (i : Ten) : f i = f 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have he : i.castSucc + 1 = i.succ := by
      apply Fin.ext
      rw [Fin.val_add]
      change (i.val + 1) % 10 = i.val + 1
      exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
    rw [← he, ← h i.castSucc]
    exact ih

theorem q56 {n : ℕ} (b : Fin 2) (select : q18 n) :
    ¬ q28 10 (q13 b select).Adj := by
  rintro ⟨v, hv, hE⟩
  let s (i : Ten) := q5 (v i)
  let layer (i : Ten) := q21 b (s i).card
  have hlayer_step (i : Ten) : layer i = layer (i + 1) := by
    obtain ⟨S, j, hj, hpar, _, _, _, he⟩ := (q81 b select _ _).mp (hE i)
    have hc : (insert j S).card = S.card + 1 := Finset.card_insert_of_notMem hj
    rcases he with he | he
    · change q21 b (q5 (v i)).card = q21 b (q5 (v (i + 1))).card
      rw [he.1, he.2, hc, q24 b hpar, q55 b hpar]
    · change q21 b (q5 (v i)).card = q21 b (q5 (v (i + 1))).card
      rw [he.1, he.2, hc, q24 b hpar, q55 b hpar]
  let k := layer 0
  have hk (i : Ten) : layer i = k := q101 layer hlayer_step i
  apply q57 (select k).1 (select k).2.val
  refine ⟨s, support_injective.comp hv, ?_⟩
  intro i
  obtain ⟨S, j, hj, hpar, hLow, hUp, hColor, he⟩ := (q81 b select _ _).mp (hE i)
  have hS : S.card = k := by
    rcases he with h | h
    · have hi := hk i
      change q21 b (q5 (v i)).card = k at hi
      rw [h.1, q24 b hpar] at hi
      exact hi
    · have hi := hk (i + 1)
      change q21 b (q5 (v (i + 1))).card = k at hi
      rw [h.1, q24 b hpar] at hi
      exact hi
  have hLow' : q6 (select k).1.1 (select k).1.2 S := hS ▸ hLow
  have hUp' : q3 (select k).1.2 (insert j S) := hS ▸ hUp
  have hColor' : prefixColor S j = (select k).2.val := hS ▸ hColor
  have hGood := q94 (select k).1 hS hj hLow' hUp'
  refine ⟨j, ?_⟩
  obtain h | h := he
  · left
    simp only [s]
    rw [h.1, h.2]
    exact ⟨hGood, rfl, hj, hColor'⟩
  · right
    simp only [s]
    rw [h.1, h.2]
    exact ⟨hGood, rfl, hj, hColor'⟩


end C10Binary

open scoped BigOperators

namespace C10Binary

open Classical

private def q34 (n k : ℕ) : Finset (CubeEdgeIndex n) :=
  Finset.univ.filter (fun e => e.lower.card = k)

private def q25 {n k : ℕ} (q : q2 n k) (e : CubeEdgeIndex n) : Prop :=
  q6 q.1 q.2 e.lower ∧ q3 q.2 e.upper

private noncomputable def q41 {n k : ℕ} (q : q2 n k × Fin 2) :
    Finset (CubeEdgeIndex n) :=
  ((q34 n k).filter (q25 q.1)).filter (fun e => q89 e.lower e.axis = q.2)

private lemma q72 {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) :
    (∑ x ∈ s, (t.filter (P x)).card) = ∑ y ∈ t, (s.filter (fun x => P x y)).card := by
  calc
    _ = ∑ x ∈ s, ∑ y ∈ t, if P x y then (1 : ℕ) else 0 := by simp
    _ = ∑ y ∈ t, ∑ x ∈ s, if P x y then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by simp

private theorem q66 (n k : ℕ) :
    ∃ q : q2 n k, (q34 n k).card ≤ 8 * ((q34 n k).filter (q25 q)).card := by
  let E := q34 n k
  let U := (Finset.univ : Finset (q2 n k))
  let num (q : q2 n k) := (E.filter (q25 q)).card
  obtain ⟨q, _, hq⟩ := U.exists_max_image num Finset.univ_nonempty
  have hedge (e : CubeEdgeIndex n) (he : e ∈ E) :
      U.card ≤ 8 * (U.filter (fun q => q25 q e)).card := by
    have hsize : e.lower.card = k := (Finset.mem_filter.mp he).2
    have hc := q111 e.lower e.axis (congrArg (· + 1) hsize) e.axis_notMem
    refine hc.trans (Nat.mul_le_mul_left 8 (Finset.card_le_card ?_))
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
  have h := calc
    E.card * U.card = ∑ _e ∈ E, U.card := by simp
    _ ≤ ∑ e ∈ E, 8 * (U.filter (fun q => q25 q e)).card := Finset.sum_le_sum hedge
    _ = 8 * ∑ e ∈ E, (U.filter (fun q => q25 q e)).card := (Finset.mul_sum ..).symm
    _ = 8 * ∑ r ∈ U, num r := by rw [q72 E U (fun e q => q25 q e)]
    _ ≤ 8 * ∑ r ∈ U, num q :=
      Nat.mul_le_mul_left 8 (Finset.sum_le_sum fun r hr => hq r hr)
    _ = (8 * num q) * U.card := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ac_rfl
  refine ⟨q, ?_⟩
  have hpos : 0 < U.card := Finset.card_pos.mpr Finset.univ_nonempty
  exact Nat.le_of_mul_le_mul_right h hpos

private theorem q110 {α : Type*} (s : Finset α) (color : α → Fin 2) :
    ∃ b : Fin 2, s.card ≤ 2 * (s.filter (fun e => color e = b)).card := by
  have hcompl : (s.filter (fun e => ¬ color e = 0)) = s.filter (fun e => color e = 1) := by
    ext x
    have hbit : ¬ color x = 0 ↔ color x = 1 := by
      simp only [Fin.ext_iff]
      have hx := (color x).isLt
      change ¬(color x).val = 0 ↔ (color x).val = 1
      omega
    simp only [Finset.mem_filter, hbit]
  have hcards := s.card_filter_add_card_filter_not (fun e => color e = 0)
  rw [hcompl] at hcards
  by_cases h : (s.filter (fun e => color e = 0)).card ≤ (s.filter (fun e => color e = 1)).card
  · exact ⟨1, by omega⟩
  · exact ⟨0, by omega⟩

private theorem q59 (n k : ℕ) :
    ∃ q : q2 n k × Fin 2, (q34 n k).card ≤ 16 * (q41 q).card := by
  obtain ⟨q, hq⟩ := q66 n k
  obtain ⟨c, hc⟩ := q110 ((q34 n k).filter (q25 q)) (fun e => q89 e.lower e.axis)
  refine ⟨(q, c), hq.trans ?_⟩
  simpa only [q41, ← Nat.mul_assoc, show 8 * 2 = 16 by decide] using Nat.mul_le_mul_left 8 hc

private lemma q120 {n : ℕ} (p : Fin 2) {k : ℕ} (hk : k % 2 = p.val) :
    (((Finset.univ : Finset (CubeEdgeIndex n)).filter (fun e => q16 e.lower = p)).filter
      (fun e => e.lower.card = k)) = q34 n k := by
  ext e
  by_cases he : e.lower.card = k
  · have hp : q16 e.lower = p := Fin.ext (by simpa only [q16, he] using hk)
    simp [q34, he, hp]
  · simp [q34, he]

private lemma q112 {n : ℕ} (p : Fin 2) (select : q18 n)
    {k : ℕ} (hk : k % 2 = p.val) :
    (((Finset.univ : Finset (CubeEdgeIndex n)).filter (q78 p select)).filter
      (fun e => e.lower.card = k)) = q41 (select k) := by
  ext e
  by_cases he : e.lower.card = k
  · subst k
    have hp : q16 e.lower = p := Fin.ext hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, q78, hp, and_true,
      q41, q34, q25]
    tauto
  · simp [q41, q34, he]

private lemma q86 {n : ℕ} (p : Fin 2) {k : ℕ} (hk : k % 2 ≠ p.val) :
    (((Finset.univ : Finset (CubeEdgeIndex n)).filter (fun e => q16 e.lower = p)).filter
      (fun e => e.lower.card = k)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨h, hc⟩ := Finset.mem_filter.mp he
  have hp := congrArg Fin.val (Finset.mem_filter.mp h).2
  exact hk (by simpa only [q16, hc] using hp)

theorem q37 (n : ℕ) :
    ∃ (p : Fin 2) (select : q18 n),
      (q23 n).edgeSet.ncard ≤ 32 * (q13 p select).edgeSet.ncard := by
  choose select hselect using q59 n
  let U := (Finset.univ : Finset (CubeEdgeIndex n))
  obtain ⟨p, hp⟩ := q110 U (fun e => q16 e.lower)
  let A := U.filter (fun e => q16 e.lower = p)
  let B := U.filter (q78 p select)
  have hrange (e : CubeEdgeIndex n) : e.lower.card ∈ Finset.range (n + 1) := by
    have he : e.lower.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ e.lower
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le he)
  have hAB : A.card ≤ 16 * B.card := by
    have hA := Finset.card_eq_sum_card_fiberwise (s := A) (f := fun e => e.lower.card)
      (fun e _ => hrange e)
    have hB := Finset.card_eq_sum_card_fiberwise (s := B) (f := fun e => e.lower.card)
      (fun e _ => hrange e)
    rw [hA, hB, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k % 2 = p.val
    · simpa only [A, B, U, q120 p hk, q112 p select hk] using hselect k
    · simp only [A, U, q86 p hk, Finset.card_empty, Nat.zero_le]
  refine ⟨p, select, ?_⟩
  have hCube : (q23 n).edgeSet.ncard = U.card := by
    simp [q23, q22, U]
  have hRetained : (q13 p select).edgeSet.ncard = B.card :=
    q22 (q78 p select)
  rw [hCube, hRetained]
  exact hp.trans (by simpa only [← Nat.mul_assoc, show 2 * 16 = 32 by decide] using
    Nat.mul_le_mul_left 2 hAB)

theorem q45 {n : ℕ} (hn : 0 < n) : 0 < (q23 n).edgeSet.ncard := by
  rw [q23, q22]
  simp only [Finset.filter_true]
  exact Finset.card_pos.mpr ⟨⟨(∅, ⟨0, hn⟩), Finset.notMem_empty _⟩, Finset.mem_univ _⟩

end C10Binary

namespace C10Binary

private theorem q26 (n : ℕ) :
    q23 n = OMA.S_opg_turan_problem_for_10_cycles_in_the_hypercube.hypercubeGraph n := by
  ext u v
  exact q80 u v

end C10Binary

open OMA.S_opg_turan_problem_for_10_cycles_in_the_hypercube in
open C10Binary in
theorem OMA.disproof :
    ¬ (type_of% @OMA.S_opg_turan_problem_for_10_cycles_in_the_hypercube.main) := by
  intro h
  obtain ⟨N, hN⟩ := h (1 / 64) (by norm_num)
  let n := N + 1
  obtain ⟨b, select, hdense⟩ := q37 n
  have hSub : q13 b select ≤ hypercubeGraph n := by
    rw [← q26]
    exact q60 _
  have hFree : ¬ ContainsC10 (q13 b select) := q56 b select
  have hbound := hN n (by omega) (q13 b select) hSub hFree
  rw [← q26] at hbound
  have hpos : 0 < ((q23 n).edgeSet.ncard : ℝ) := by
    exact_mod_cast (q45 (n := n) (by omega))
  have hdense' :
      ((q23 n).edgeSet.ncard : ℝ) ≤ 32 * ((q13 b select).edgeSet.ncard : ℝ) := by
    exact_mod_cast hdense
  linarith
