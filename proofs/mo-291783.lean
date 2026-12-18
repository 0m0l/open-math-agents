import OMAStatements.S_mo_291783

open Set

namespace OMA.LimitingHalves

abbrev E := ℝ × ℝ × ℝ

def p : E := (0, 0, 0)
abbrev den (n : ℕ) : ℝ := 2 * (n : ℝ) + 1

def arm (s : ℝ) (n : ℕ) : Set E :=
  ((fun y : ℝ => (s / den n, y, 0)) '' Icc 0 (den n)) ∪
  ((fun z : ℝ => (s / den n, den n, z)) '' Icc 0 1)

def roof (s : ℝ) : Set E :=
  (fun q : ℝ × ℝ => (s * q.1, q.2, 1)) '' (Ioi 0 ×ˢ (univ : Set ℝ))

def wing (s : ℝ) : Set E := roof s ∪ ⋃ n, arm s n

def ground : Set E := insert p (wing 1) ∪ insert p (wing (-1))

abbrev X := ↥ground

def coord (x : X) : E := x.val

def U : Set X := {x | 0 < (coord x).2.2}

lemma den_pos (n : ℕ) : 0 < den n := by unfold den; positivity

lemma roof_point (s a b : ℝ) (ha : 0 < a) : (s * a, b, 1) ∈ roof s :=
  ⟨(a, b), ⟨ha, mem_univ _⟩, rfl⟩

lemma arm_connected (s : ℝ) (n : ℕ) : IsConnected (arm s n) := by
  apply IsConnected.union
  · exact ⟨(s / den n, den n, 0), ⟨den n, ⟨(den_pos n).le, le_rfl⟩, rfl⟩,
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  · exact (isConnected_Icc (den_pos n).le).image _ (by fun_prop)
  · exact (isConnected_Icc zero_le_one).image _ (by fun_prop)

lemma roof_connected (s : ℝ) : IsConnected (roof s) := by
  exact ((isConnected_Ioi : IsConnected (Ioi (0 : ℝ))).prod
    (isConnected_univ : IsConnected (univ : Set ℝ))).image _ (by fun_prop)

lemma roof_arm (s : ℝ) (n : ℕ) : (s / den n, den n, 1) ∈ roof s ∩ arm s n := by
  constructor
  · simpa only [div_eq_mul_inv] using roof_point s (den n)⁻¹ (den n) (inv_pos.mpr (den_pos n))
  · exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

lemma wing_connected (s : ℝ) : IsConnected (wing s) := by
  refine ⟨⟨(s * 1, 0, 1), Or.inl (roof_point s 1 0 zero_lt_one)⟩,
    isPreconnected_of_forall (s * 1, 0, 1) ?_⟩
  intro y hy
  rcases hy with hy | hy
  · exact ⟨roof s, fun _ h => Or.inl h, roof_point s 1 0 zero_lt_one, hy,
      (roof_connected s).isPreconnected⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    exact ⟨roof s ∪ arm s n, union_subset (fun _ h => Or.inl h)
      (fun _ h => Or.inr (mem_iUnion.mpr ⟨n, h⟩)), Or.inl (roof_point s 1 0 zero_lt_one),
      Or.inr hn, ((roof_connected s).union ⟨_, roof_arm s n⟩ (arm_connected s n)).isPreconnected⟩

lemma p_closure (s : ℝ) : p ∈ closure (wing s) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (|s| / ε)
  refine ⟨(s / den n, 0, 0), Or.inr (mem_iUnion.mpr ⟨n,
    Or.inl ⟨0, ⟨le_rfl, (den_pos n).le⟩, rfl⟩⟩), ?_⟩
  have h : |s| / den n < ε := by
    apply (div_lt_iff₀ (den_pos n)).2
    have hn' := (div_lt_iff₀ hε).1 hn
    have hm : (n : ℝ) ≤ den n := by unfold den; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact hn'.trans_le (by rw [mul_comm (n : ℝ) ε]; exact mul_le_mul_of_nonneg_left hm hε.le)
  simpa [p, Prod.dist_eq, Real.dist_eq, abs_div, abs_of_pos (den_pos n), abs_neg, hε] using h

lemma ground_connected : IsConnected ground := by
  have hs (s : ℝ) : IsConnected (insert p (wing s)) := by
    apply (wing_connected s).subset_closure (subset_insert _ _)
    exact insert_subset (p_closure s) subset_closure
  exact (hs 1).union ⟨p, mem_insert _ _, mem_insert _ _⟩ (hs (-1))

instance : ConnectedSpace X := isConnected_iff_connectedSpace.mp ground_connected

lemma coord_continuous : Continuous coord := continuous_subtype_val

lemma U_open : IsOpen U := isOpen_lt continuous_const coord_continuous.snd.snd

lemma ground_cases (x : X) : coord x = p ∨
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ coord x ∈ wing s := by
  have h : coord x ∈ ground := x.property
  rcases h with h | h
  · rcases mem_insert_iff.mp h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨1, Or.inl rfl, h⟩
  · rcases mem_insert_iff.mp h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨-1, Or.inr rfl, h⟩

lemma wing_cases {s : ℝ} (hs : s ≠ 0) {q : E} (hq : q ∈ wing s) :
    q.1 ≠ 0 ∧ (q.2.2 = 1 ∨ ∃ n, q.1 = s / den n ∧ (q.2.2 = 0 ∨ q.2.1 = den n)) := by
  rcases hq with h | h
  · obtain ⟨a, ha, rfl⟩ := h
    exact ⟨mul_ne_zero hs (ne_of_gt ha.1), Or.inl rfl⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.mp h
    rcases hn with h | h
    · obtain ⟨a, ha, rfl⟩ := h
      exact ⟨div_ne_zero hs (den_pos n).ne', Or.inr ⟨n, rfl, Or.inl rfl⟩⟩
    · obtain ⟨a, ha, rfl⟩ := h
      exact ⟨div_ne_zero hs (den_pos n).ne', Or.inr ⟨n, rfl, Or.inr rfl⟩⟩

lemma sign_ne_zero {s : ℝ} (hs : s = 1 ∨ s = -1) : s ≠ 0 := by
  rcases hs with rfl | rfl <;> norm_num

lemma closure_nonzero {x : X} (hx : x ∈ closure U) : (coord x).1 ≠ 0 := by
  let D : Set X := {x | 1 ≤ (coord x).2.1 ∨ 1 ≤ (coord x).2.2}
  have hD : IsClosed D := (isClosed_le continuous_const coord_continuous.snd.fst).union
    (isClosed_le continuous_const coord_continuous.snd.snd)
  have hUD : U ⊆ D := by
    intro y hy
    change 0 < (coord y).2.2 at hy
    rcases ground_cases y with h | ⟨s, hs, hw⟩
    · rw [h] at hy
      exact (lt_irrefl (0 : ℝ) hy).elim
    · rcases (wing_cases (sign_ne_zero hs) hw).2 with hz | ⟨n, hn, hz | hy'⟩
      · exact Or.inr (le_of_eq hz.symm)
      · rw [hz] at hy
        exact (lt_irrefl _ hy).elim
      · apply Or.inl
        rw [hy']
        unfold den
        linarith [Nat.cast_nonneg (α := ℝ) n]
  have hxD := closure_minimal hUD hD hx
  rcases ground_cases x with h | ⟨s, hs, hw⟩
  · exfalso
    change 1 ≤ (coord x).2.1 ∨ 1 ≤ (coord x).2.2 at hxD
    rw [h] at hxD
    norm_num [p] at hxD
  · exact (wing_cases (sign_ne_zero hs) hw).1

lemma outside_coord {x : X} (hx : x ∉ U) :
    (coord x).1 = 0 ∨ ∃ n : ℕ, (coord x).1 = 1 / den n ∨ (coord x).1 = -1 / den n := by
  rcases ground_cases x with h | ⟨s, hs, hw⟩
  · exact Or.inl (congrArg Prod.fst h)
  · rcases (wing_cases (sign_ne_zero hs) hw).2 with hz | ⟨n, hn, _⟩
    · exact (hx (show 0 < (coord x).2.2 by rw [hz]; exact zero_lt_one)).elim
    · rcases hs with rfl | rfl
      · exact Or.inr ⟨n, Or.inl hn⟩
      · exact Or.inr ⟨n, Or.inr hn⟩

open OMA.S_mo_291783

lemma slice_nonzero (q : ℝ × X) (hq : q ∈ layers U) : (coord q.2).1 + q.1 / 2 ≠ 0 := by
  rcases hq with ⟨h0, hx⟩ | ⟨⟨n, hn⟩, hx⟩
  · simpa [h0] using closure_nonzero hx
  · rw [hn, ← one_div]
    have hd : 0 < (n : ℝ) + 1 := by positivity
    rcases outside_coord hx with hx | ⟨m, hx | hx⟩
    · rw [hx]; positivity
    · rw [hx]
      have hm := den_pos m
      positivity
    · rw [hx]
      intro he
      have hm := den_pos m
      field_simp [hm.ne', hd.ne'] at he
      have hc : 2 * (m : ℝ) + 1 = 2 * (n : ℝ) + 2 := by linarith
      have hn' : 2 * m + 1 = 2 * n + 2 := by exact_mod_cast hc
      omega

lemma counterexample (h : ∀ A : Set (layers U), IsClopen A →
    (A ∩ base U).Nonempty → base U ⊆ A) : False := by
  let f : layers U → ℝ := fun y => (coord y.val.2).1 + y.val.1 / 2
  have ht : Continuous (fun y : layers U => y.val) := continuous_subtype_val
  have hf : Continuous f := (coord_continuous.fst.comp ht.snd).add (ht.fst.div_const 2)
  let A : Set (layers U) := {y | 0 < f y}
  have hc : IsClopen A := by
    refine ⟨?_, isOpen_lt continuous_const hf⟩
    have he : A = {y | 0 ≤ f y} := by
      ext y
      exact lt_iff_le_and_ne.trans (and_iff_left (Ne.symm (slice_nonzero y.val y.property)))
    rw [he]
    exact isClosed_le continuous_const hf
  have in_ground (s : ℝ) (hs : s = 1 ∨ s = -1) : (s, 0, 1) ∈ ground := by
    have hw : (s, 0, 1) ∈ wing s := Or.inl (by simpa only [mul_one] using roof_point s 1 0 zero_lt_one)
    rcases hs with rfl | rfl
    · exact Or.inl (mem_insert_of_mem _ hw)
    · exact Or.inr (mem_insert_of_mem _ hw)
  let plus : X := ⟨(1, 0, 1), in_ground 1 (Or.inl rfl)⟩
  let minus : X := ⟨(-1, 0, 1), in_ground (-1) (Or.inr rfl)⟩
  have hp : plus ∈ closure U := by
    apply subset_closure
    change (0 : ℝ) < 1
    exact zero_lt_one
  have hm : minus ∈ closure U := by
    apply subset_closure
    change (0 : ℝ) < 1
    exact zero_lt_one
  let yp : layers U := ⟨(0, plus), Or.inl ⟨rfl, hp⟩⟩
  let ym : layers U := ⟨(0, minus), Or.inl ⟨rfl, hm⟩⟩
  have hpa : yp ∈ A := by change 0 < (1 : ℝ) + 0 / 2; norm_num
  have hma : ym ∈ A := h A hc ⟨yp, hpa, rfl⟩ (show ym ∈ base U from rfl)
  change 0 < (-1 : ℝ) + 0 / 2 at hma
  norm_num at hma

end OMA.LimitingHalves

theorem OMA.solution : type_of% @OMA.S_mo_291783.main := by
  intro h
  exact OMA.LimitingHalves.counterexample (h _ _ OMA.LimitingHalves.U_open)
