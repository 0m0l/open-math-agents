import OMAStatements.S_mo_406391

open OMA.S_mo_406391
open RulerCompass Filter
namespace RandomConstruction
noncomputable section
open scoped Classical

def nextD (D : Diagram) (a : Point × Point) := D ∪ draw a

lemma marked_mono {D E : Diagram} (h : D ⊆ E) : marked D ⊆ marked E := by
  rintro x (hx | ⟨c,hc,d,hd,hcd,hx⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨c,h hc,d,h hd,hcd,hx⟩

lemma choices_ne (D : Diagram) : (choices D).Nonempty :=
  ⟨((0,0),(0,1)), Or.inl (by simp), Or.inl (by simp), by simp⟩

lemma hit_step (p : Point) (D : Diagram) (n : ℕ) (h : (choices D).Finite) :
    hit p (n+1) D =
      (∑ a ∈ h.toFinset, hit p n (nextD D a)) / (h.toFinset.card : ℝ) := by
  rw [hit, finsum_mem_eq_finite_toFinset_sum _ h, Set.ncard_eq_toFinset_card _ h]
  rfl

lemma hit_infinite (p : Point) (D : Diagram) (n : ℕ) (h : ¬(choices D).Finite) :
    hit p (n+1) D = 0 := by
  rw [hit, Set.Infinite.ncard h]
  simp

lemma card_pos {D : Diagram} (h : (choices D).Finite) : 0 < (h.toFinset.card : ℝ) := by
  obtain ⟨a,ha⟩ := choices_ne D
  exact_mod_cast Finset.card_pos.mpr ⟨a,h.mem_toFinset.mpr ha⟩

lemma hit_le (p : Point) (n : ℕ) (D : Diagram) : hit p n D ≤ 1 := by
  induction n generalizing D with
  | zero => rw [hit]; split <;> simp
  | succ n ih =>
    by_cases h : (choices D).Finite
    · rw [hit_step p D n h, div_le_iff₀ (card_pos h)]
      simpa using (Finset.sum_le_sum (s := h.toFinset)
        (fun a _ => ih (nextD D a)))
    · rw [hit_infinite _ _ _ h]; norm_num

def Miss (p : Point) (D : Diagram) : Prop :=
  ∃ c : ℝ, c < 1 ∧ ∀ᶠ n in atTop, hit p n D ≤ c

lemma miss_before {p D a} (ha : a ∈ choices D) (hm : Miss p (nextD D a)) :
    Miss p D := by
  obtain ⟨c,hc,h⟩ := hm
  by_cases hf : (choices D).Finite
  · have hp := card_pos hf
    refine ⟨1 - (1-c) / hf.toFinset.card, sub_lt_self _ (div_pos (by linarith) hp), ?_⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    refine eventually_atTop.2 ⟨N+1, ?_⟩
    rintro (_ | n) hn
    · omega
    rw [hit_step p D n hf, div_le_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    have he := Finset.single_le_sum
      (f := fun b => 1 - hit p n (nextD D b))
      (fun b _ => sub_nonneg.mpr (hit_le p n (nextD D b))) (hf.mem_toFinset.mpr ha)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at he
    linarith [hN n (by omega)]
  · refine ⟨0,zero_lt_one,eventually_atTop.2 ⟨1,?_⟩⟩
    rintro (_ | n) hn
    · omega
    exact (hit_infinite _ _ _ hf).le

inductive Reach : Diagram → Prop
| start : Reach ∅
| step {D a} : Reach D → a ∈ choices D → Reach (nextD D a)

lemma miss_start {D} (h : Reach D) (p : Point) (hm : Miss p D) : Miss p ∅ := by
  induction h with
  | start => exact hm
  | step _ ha ih => exact ih (miss_before ha hm)

lemma reach_full {D} (h : Reach D) : ∃ n, D ⊆ full n := by
  induction h with
  | start => exact ⟨0, Set.empty_subset _⟩
  | @step D a _ ha ih =>
    obtain ⟨n,hn⟩ := ih
    have hc : a ∈ choices (full n) :=
      ⟨marked_mono hn ha.1, marked_mono hn ha.2.1,ha.2.2⟩
    refine ⟨n+1, ?_⟩
    rw [full]
    exact Set.union_subset_union hn (Set.subset_biUnion_of_mem hc)

def axis (n : ℕ) : Point := (0,n)

lemma extend_axis (n : ℕ) (D : Diagram) :
    axis (n+2) ∈ marked (nextD D (axis n, axis (n+1))) := by
  refine Or.inr ⟨line (axis n) (axis (n+1)), Or.inr (by simp [draw]),
    circle (axis (n+1)) (axis n), Or.inr (by simp [draw]), ?_, ?_, ?_⟩
  · intro e
    have hx : axis (n+1) ∈ line (axis n) (axis (n+1)) := by simp [axis,line]
    rw [e] at hx
    norm_num [axis,circle,sqDist] at hx
  · simp [axis,line]
  · simp [axis,circle,sqDist] <;> ring

lemma axis_reach (n : ℕ) : ∃ D, Reach D ∧ ∀ i ≤ n+1, axis i ∈ marked D := by
  induction n with
  | zero =>
    refine ⟨∅, .start, fun i hi => Or.inl ?_⟩
    interval_cases i <;> simp [axis]
  | succ n ih =>
    obtain ⟨D,hD,h⟩ := ih
    refine ⟨_, .step (a := (axis n, axis (n+1))) hD
      ⟨h n (by omega),h (n+1) le_rfl,by simp [axis]⟩, fun i hi => ?_⟩
    by_cases he : i = n+2
    · subst i; exact extend_axis n D
    · exact marked_mono Set.subset_union_left (h i (by omega))

lemma refute {D : Diagram} (h : Reach D) {k : ℕ} (hm : Miss (axis k) D) :
    ¬ (type_of% @OMA.S_mo_406391.main) := by
  intro H
  obtain ⟨E,hE,hk⟩ := axis_reach k
  obtain ⟨n,hn⟩ := reach_full hE
  obtain ⟨c,hc,he⟩ := miss_start h _ hm
  have ht := H (axis k) (Set.mem_iUnion.mpr ⟨n,marked_mono hn (hk k (by omega))⟩)
  obtain ⟨i,hi,hi'⟩ := (he.and (ht.eventually (lt_mem_nhds hc))).exists
  exact (not_lt.mpr hi) hi'

-- A finite-horizon stopped-process bound. The auxiliary state can remember
-- history (for example the number of steps with excessive incidence loss).
def tail (e : ℕ → ℝ) (t : ℕ) := ∑' j, e (j+t)

lemma tail_step {e : ℕ → ℝ} (he : Summable e) (t : ℕ) :
    tail e t = e t + tail e (t+1) := by
  unfold tail
  rw [((summable_nat_add_iff t).2 he).tsum_eq_zero_add]
  simp [Nat.add_assoc, Nat.add_comm 1]

structure Barrier (p : Point) (e : ℕ → ℝ) (α : Type) where
  valid : ℕ → Diagram → α → Prop
  cost : ℕ → Diagram → α → ℝ
  update : ℕ → Diagram → α → Point × Point → α
  nonneg : ∀ t D x, valid t D x → 0 ≤ cost t D x
  safe : ∀ t D x, valid t D x → cost t D x < 1 → p ∉ marked D
  closed : ∀ t D x, valid t D x → cost t D x < 1 →
    ∀ a ∈ choices D, valid (t+1) (nextD D a) (update t D x a)
  drift : ∀ t D x, valid t D x → cost t D x < 1 → ∀ h : (choices D).Finite,
    (∑ a ∈ h.toFinset, cost (t+1) (nextD D a) (update t D x a)) ≤
      (cost t D x + e t) * h.toFinset.card

lemma controlled {p e α} (B : Barrier p e α) (he : Summable e) (hn : ∀ i, 0 ≤ e i)
    (n t : ℕ) (D : Diagram) (x : α) (hv : B.valid t D x) :
    hit p n D ≤ B.cost t D x + tail e t := by
  have ht : ∀ i, 0 ≤ tail e i := fun i => tsum_nonneg (fun j => hn (j+i))
  induction n generalizing t D x with
  | zero =>
    by_cases h : B.cost t D x < 1
    · rw [hit, if_neg (B.safe _ _ _ hv h)]
      exact add_nonneg (B.nonneg _ _ _ hv) (ht _)
    exact (hit_le ..).trans ((le_of_not_gt h).trans (le_add_of_nonneg_right (ht _)))
  | succ n ih =>
    by_cases h : B.cost t D x < 1
    · by_cases hf : (choices D).Finite
      · rw [hit_step _ _ _ hf, div_le_iff₀ (card_pos hf)]
        have H := Finset.sum_le_sum (s := hf.toFinset) (fun a ha =>
          ih (t+1) _ _ (B.closed t D x hv h a (hf.mem_toFinset.mp ha)))
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at H
        rw [tail_step he t]
        linarith [B.drift t D x hv h hf]
      rw [hit_infinite _ _ _ hf]
      exact add_nonneg (B.nonneg _ _ _ hv) (ht _)
    exact (hit_le ..).trans ((le_of_not_gt h).trans (le_add_of_nonneg_right (ht _)))

lemma barrier_refutes {e : ℕ → ℝ} (he : Summable e) (hn : ∀ i, 0 ≤ e i)
    (seed : ∀ᶠ t in atTop, ∃ (k : ℕ) (D : Diagram) (B : Barrier (axis k) e ℕ),
      Reach D ∧ B.valid t D 0 ∧ B.cost t D 0 = 0) :
    ¬ (type_of% @OMA.S_mo_406391.main) := by
  have hlim : Tendsto (tail e) atTop (nhds 0) := tendsto_sum_nat_add e
  obtain ⟨t,⟨k,D,B,hD,hv,hc⟩,ht⟩ := (seed.and
    (hlim.eventually (gt_mem_nhds zero_lt_one))).exists
  exact refute hD (k := k) ⟨_,show B.cost t D 0 + tail e t < 1 by simpa [hc] using ht,
    Eventually.of_forall fun n => controlled B he hn n t D 0 hv⟩

def IsStroke (c : Curve) : Prop :=
  (∃ a b, a ≠ b ∧ c = line a b) ∨ (∃ a b, c = circle a b)

lemma stroke_draw {a : Point × Point} (ha : a.1 ≠ a.2) {c : Curve}
    (hc : c ∈ draw a) : IsStroke c := by
  simp only [draw, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl
  · exact Or.inl ⟨_,_,ha,rfl⟩
  · exact Or.inr ⟨_,_,rfl⟩
  · exact Or.inr ⟨_,_,rfl⟩

lemma Reach.strokes {D} (hD : Reach D) : ∀ c ∈ D, IsStroke c := by
  induction hD with
  | start => simp
  | step _ ha ih => exact fun c hc => hc.elim (ih c) (stroke_draw ha.2.2)

lemma Reach.finiteD {D} (hD : Reach D) : D.Finite := by
  induction hD with
  | start => exact Set.finite_empty
  | step _ _ ih => exact ih.union (by unfold draw; exact ((Set.finite_singleton _).insert _).insert _)

lemma line_param {p q z : Point} (hpq : p ≠ q) (hz : z ∈ line p q) :
    ∃ t : ℝ, z.1 = p.1 + t * (q.1 - p.1) ∧ z.2 = p.2 + t * (q.2 - p.2) := by
  change (z.1 - p.1) * (q.2 - p.2) = (z.2 - p.2) * (q.1 - p.1) at hz
  by_cases h : q.1 - p.1 = 0
  · have hy : q.2 - p.2 ≠ 0 := fun he => hpq (Prod.ext (sub_eq_zero.mp h).symm
      (sub_eq_zero.mp he).symm)
    rw [h,mul_zero] at hz
    refine ⟨(z.2 - p.2)/(q.2-p.2), ?_, ?_⟩
    · rw [h,mul_zero,add_zero]; exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hy)
    · rw [div_mul_cancel₀ _ hy]; ring
  · refine ⟨(z.1 - p.1)/(q.1-p.1), ?_, ?_⟩
    · rw [div_mul_cancel₀ _ h]; ring
    · field_simp
      linear_combination -hz

lemma line_of_affine {p q : Point} (hpq : p ≠ q) {A B C : ℝ}
    (h : A ≠ 0 ∨ B ≠ 0)
    (hp : A*p.1 + B*p.2 = C) (hq : A*q.1 + B*q.2 = C) :
    {z : Point | A*z.1 + B*z.2 = C} = line p q := by
  ext z
  change A*z.1 + B*z.2 = C ↔ z ∈ line p q
  constructor
  · intro hz
    change (z.1 - p.1) * (q.2 - p.2) = (z.2 - p.2) * (q.1 - p.1)
    rcases h with h | h
    · apply mul_left_cancel₀ h
      linear_combination (q.2-p.2) * (hz - hp) - (z.2-p.2) * (hq - hp)
    · apply mul_left_cancel₀ h
      linear_combination (z.1-p.1) * (hq - hp) - (q.1-p.1) * (hz - hp)
  · intro hz
    obtain ⟨t,hx,hy⟩ := line_param hpq hz
    rw [hx,hy]
    linear_combination (1-t) * hp + t * hq

lemma line_unique {a b p q : Point} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ line a b) (hq : q ∈ line a b) : line a b = line p q := by
  let A := b.2 - a.2
  let B := a.1 - b.1
  have h : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! hn
    exact hab (Prod.ext (sub_eq_zero.mp hn.2) (sub_eq_zero.mp hn.1).symm)
  have aux : ∀ z ∈ line a b, A*z.1 + B*z.2 = A*a.1+B*a.2 := by
    intro z hz
    simp only [line,Set.mem_ofPred_eq] at hz
    unfold A B
    linear_combination hz
  exact (line_of_affine hab h rfl (aux b (by simp [line,mul_comm]))).symm.trans
    (line_of_affine hpq h (aux p hp) (aux q hq))

lemma circle_collinear {p q z a b : Point} (hpq : p ≠ q)
    (hp : p ∈ circle a b) (hq : q ∈ circle a b) (hz : z ∈ circle a b)
    (hl : z ∈ line p q) : z = p ∨ z = q := by
  obtain ⟨t,hx,hy⟩ := line_param hpq hl
  simp only [circle,Set.mem_ofPred_eq,sqDist] at hp hq hz
  rw [hx,hy] at hz
  have he : (t*(t-1)) * ((q.1-p.1)^2 + (q.2-p.2)^2) = 0 := by
    linear_combination hz - (1-t)*hp - t*hq
  have hne : (q.1-p.1)^2 + (q.2-p.2)^2 ≠ 0 := by
    intro h
    have h1 : q.1-p.1 = 0 := by nlinarith [sq_nonneg (q.2-p.2)]
    have h2 : q.2-p.2 = 0 := by nlinarith [sq_nonneg (q.1-p.1)]
    exact hpq (Prod.ext (sub_eq_zero.mp h1).symm (sub_eq_zero.mp h2).symm)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hne) with ht | ht
  · exact Or.inl (Prod.ext (by simpa [ht] using hx) (by simpa [ht] using hy))
  · have ht' := sub_eq_zero.mp ht
    rw [ht'] at hx hy
    exact Or.inr (Prod.ext (by linarith) (by linarith))

lemma common_chord {a b c d p q z : Point} (hne : circle a b ≠ circle c d)
    (hpq : p ≠ q) (hp : p ∈ circle a b ∩ circle c d)
    (hq : q ∈ circle a b ∩ circle c d) (hz : z ∈ circle a b ∩ circle c d) :
    z ∈ line p q := by
  let A := 2*(c.1-a.1)
  let B := 2*(c.2-a.2)
  let C := sqDist b a - sqDist d c - a.1^2 - a.2^2 + c.1^2 + c.2^2
  have h : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! hn
    unfold A B at hn
    have he : a = c := Prod.ext (by linarith) (by linarith)
    subst c
    have hm : sqDist b a = sqDist d a := Eq.trans (Eq.symm hp.1) hp.2
    exact hne (by simp [circle,hm])
  have aux : ∀ x ∈ circle a b ∩ circle c d, A*x.1 + B*x.2 = C := by
    rintro x ⟨hx,hy⟩
    simp only [circle,Set.mem_ofPred_eq,sqDist] at hx hy
    unfold A B C sqDist
    linear_combination hx - hy
  rw [← line_of_affine hpq h (aux p hp) (aux q hq)]
  exact aux z hz

def SizeLE {α : Type} (s : Set α) (n : ℕ) := s.Finite ∧ s.ncard ≤ n

lemma SizeLE.sub {α : Type} {s t : Set α} {n : ℕ} (h : SizeLE t n)
    (hs : s ⊆ t) : SizeLE s n :=
  ⟨h.1.subset hs, (Set.ncard_le_ncard hs h.1).trans h.2⟩

lemma SizeLE.weaken {α : Type} {s : Set α} {m n : ℕ} (h : SizeLE s n)
    (hn : n ≤ m) : SizeLE s m := ⟨h.1,h.2.trans hn⟩

lemma SizeLE.union {α : Type} {s t : Set α} {m n : ℕ} (h : SizeLE s m)
    (k : SizeLE t n) : SizeLE (s ∪ t) (m+n) :=
  ⟨h.1.union k.1, (Set.ncard_union_le _ _).trans (Nat.add_le_add h.2 k.2)⟩

lemma SizeLE.biUnion {α β : Type} {s : Set α} {m n : ℕ} (h : SizeLE s m)
    (f : α → Set β) (k : ∀ a ∈ s, SizeLE (f a) n) : SizeLE (⋃ a ∈ s, f a) (m*n) := by
  refine ⟨h.1.biUnion (fun i hi => (k i hi).1), (h.1.ncard_biUnion_le f).trans ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ h.1]
  have hle := Finset.sum_le_sum (s := h.1.toFinset)
    (fun i hi => (k i (h.1.mem_toFinset.mp hi)).2)
  rw [Finset.sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card _ h.1] at hle
  exact hle.trans (Nat.mul_le_mul_right _ h.2)

lemma size_pair (p q : Point) : SizeLE {p,q} 2 := by
  refine ⟨(Set.finite_singleton _).insert _, ?_⟩
  simpa using Set.ncard_insert_le p ({q} : Set Point)

lemma size_two {s : Set Point} (h : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → s ⊆ {p,q}) :
    SizeLE s 2 := by
  by_cases hn : s.Nonempty
  · obtain ⟨p,hp⟩ := hn
    by_cases hq : ∃ q ∈ s, p ≠ q
    · obtain ⟨q,hq,hne⟩ := hq
      exact (size_pair p q).sub (h p hp q hq hne)
    · push Not at hq
      exact (size_pair p p).sub (fun z hz => Or.inl (hq z hz).symm)
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]; simp [SizeLE]

lemma stroke_inter {c d : Curve} (hc : IsStroke c) (hd : IsStroke d) (hne : c ≠ d) :
    SizeLE (c ∩ d) 2 := by
  apply size_two
  intro p hp q hq hpq z hz
  rcases hc with ⟨a,b,hab,rfl⟩ | ⟨a,b,rfl⟩ <;>
    rcases hd with ⟨u,v,huv,rfl⟩ | ⟨u,v,rfl⟩
  · exact (hne ((line_unique hab hpq hp.1 hq.1).trans
      (line_unique huv hpq hp.2 hq.2).symm)).elim
  · exact circle_collinear hpq hp.2 hq.2 hz.2 ((line_unique hab hpq hp.1 hq.1) ▸ hz.1)
  · exact circle_collinear hpq hp.1 hq.1 hz.1 ((line_unique huv hpq hp.2 hq.2) ▸ hz.2)
  · exact circle_collinear hpq hp.1 hq.1 hz.1 (common_chord hne hpq hp hq hz)

def crossingPts (c : Curve) (D : Diagram) : Set Point :=
  ⋃ d ∈ D, if c = d then ∅ else c ∩ d

lemma mem_crossingPts {p : Point} {c d : Curve} {D : Diagram} (hd : d ∈ D) (hne : c ≠ d)
    (hp : p ∈ c) (hq : p ∈ d) : p ∈ crossingPts c D := by
  exact Set.mem_biUnion hd (by rw [if_neg hne]; exact ⟨hp,hq⟩)

lemma Reach.crossings {D} (hD : Reach D) {c} (hc : IsStroke c) :
    SizeLE (crossingPts c D) (D.ncard * 2) := by
  apply SizeLE.biUnion (show SizeLE D D.ncard from ⟨hD.finiteD, le_rfl⟩)
  intro d hd
  split
  · simp [SizeLE]
  · exact stroke_inter hc (hD.strokes d hd) (by assumption)

lemma Reach.marked_bound {D} (hD : Reach D) :
    SizeLE (marked D) (2 + 2 * D.ncard^2) := by
  have h : SizeLE D D.ncard := ⟨hD.finiteD, le_rfl⟩
  have hh := h.biUnion (fun c => crossingPts c D) (fun c hc => hD.crossings (hD.strokes c hc))
  apply (((size_pair (0,0) (0,1)).union hh).weaken (show 2+D.ncard*(D.ncard*2) ≤
    2+2*D.ncard^2 by exact le_of_eq (by ring))).sub
  rintro p (hp | ⟨c,hc,d,hd,hne,hp,hq⟩)
  · exact Or.inl hp
  · exact Or.inr (Set.mem_biUnion hc (mem_crossingPts hd hne hp hq))

lemma Reach.on_stroke {D} (hD : Reach D) {c} (hc : IsStroke c) :
    SizeLE (marked D ∩ c) (2 + 2*D.ncard) := by
  rw [mul_comm 2]
  apply ((size_pair (0,0) (0,1)).union (hD.crossings hc)).sub
  rintro p ⟨hp | ⟨d,hd,f,hf,hne,hp,hq⟩,hz⟩
  · exact Or.inl hp
  · by_cases he : c = d
    · subst c; exact Or.inr (mem_crossingPts hf hne hp hq)
    · exact Or.inr (mem_crossingPts hd he hz hp)

lemma Reach.on_line {D} (hD : Reach D) {p q : Point} (hpq : p ≠ q) :
    SizeLE (marked D ∩ line p q) (2 + 2*D.ncard) :=
  hD.on_stroke (Or.inl ⟨p,q,hpq,rfl⟩)

lemma draw_size (a : Point × Point) : SizeLE (draw a) 3 := by
  unfold draw
  refine ⟨((Set.finite_singleton _).insert _).insert _, ?_⟩
  refine (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (Set.ncard_insert_le _ _).trans ?_
  simp

lemma Reach.new_bound {D} (hD : Reach D) {a} (ha : a ∈ choices D) :
    SizeLE (marked (nextD D a) \ marked D) (6*D.ncard + 18) := by
  have hE : Reach (nextD D a) := .step hD ha
  have hh := (draw_size a).biUnion (fun c => crossingPts c (nextD D a))
    (fun c hc => hE.crossings (stroke_draw ha.2.2 hc))
  have he : (nextD D a).ncard ≤ D.ncard + 3 :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (draw_size a).2 _)
  apply (hh.weaken (show 3*((nextD D a).ncard*2) ≤ 6*D.ncard+18 by omega)).sub
  rintro p ⟨hp | ⟨c,hc,d,hd,hne,hp,hq⟩,hz⟩
  · exact (hz (Or.inl hp)).elim
  · rcases hc with hc | hc
    · rcases hd with hd | hd
      · exact (hz (Or.inr ⟨c,hc,d,hd,hne,hp,hq⟩)).elim
      · exact Set.mem_biUnion hd (mem_crossingPts (Or.inl hc) hne.symm hq hp)
    · exact Set.mem_biUnion hc (mem_crossingPts hd hne hp hq)

lemma Reach.finite_choices {D} (hD : Reach D) : (choices D).Finite :=
  (hD.marked_bound.1.prod hD.marked_bound.1).subset (fun _ ha => ⟨ha.1,ha.2.1⟩)

-- Coaxial starting configurations.
def rail : Curve := {p | p.1 = 0}
def ringAt (a r : ℝ) : Curve := {p | p.1^2 + (p.2-a)^2 = r}
def RailCurve (c : Curve) : Prop := c = rail ∨ ∃ a r, c = ringAt a r
def Coaxial (D : Diagram) : Prop := ∀ c ∈ D, RailCurve c

lemma rail_line {i j : ℕ} (h : i ≠ j) : line (axis i) (axis j) = rail := by
  have hj : (j : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.symm)
  ext p
  simp [axis, line, rail, hj]

lemma rail_circle (i j : ℕ) :
    circle (axis i) (axis j) = ringAt i ((j - (i : ℝ))^2) := by
  ext p
  simp [axis, circle, sqDist, ringAt]

lemma rail_cut (a r : ℝ) : (rail ∩ ringAt a r).Finite := by
  rcases (rail ∩ ringAt a r).eq_empty_or_nonempty with h | ⟨p,hp,hp'⟩
  · rw [h]; exact Set.finite_empty
  refine ((Set.finite_singleton ((0, 2*a-p.2) : Point)).insert p).subset ?_
  rintro q ⟨hq,hq'⟩
  change p.1 = 0 at hp
  change q.1 = 0 at hq
  change p.1^2 + (p.2-a)^2 = r at hp'
  change q.1^2 + (q.2-a)^2 = r at hq'
  rw [hp] at hp'
  rw [hq] at hq'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (show (q.2-a)^2 = (p.2-a)^2 by linarith) with he | he
  · exact Or.inl (Prod.ext (hq.trans hp.symm) (by linarith))
  · exact Or.inr (Set.mem_singleton_iff.mpr (Prod.ext hq (by dsimp; linarith)))

lemma rings_cut (a b r s : ℝ) (h : ringAt a r ≠ ringAt b s) :
    (ringAt a r ∩ ringAt b s).Finite := by
  rcases (ringAt a r ∩ ringAt b s).eq_empty_or_nonempty with e | ⟨p,hp,hp'⟩
  · rw [e]; exact Set.finite_empty
  refine ((Set.finite_singleton ((-p.1,p.2) : Point)).insert p).subset ?_
  rintro q ⟨hq,hq'⟩
  simp only [ringAt, Set.mem_ofPred_eq] at hp hp' hq hq'
  have hab : a ≠ b := by
    intro e
    subst b
    exact h (congrArg (ringAt a) (hp.symm.trans hp'))
  have hy : q.2 = p.2 := sub_eq_zero.mp <|
    (mul_eq_zero.mp (show (a-b)*(q.2-p.2) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr hab)
  rw [hy] at hq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show q.1^2 = p.1^2 by linarith) with he | he
  · exact Or.inl (Prod.ext he hy)
  · exact Or.inr (Set.mem_singleton_iff.mpr (Prod.ext he hy))

lemma coaxial_finite {D} (hf : Set.Finite D) (h : Coaxial D) : (marked D).Finite := by
  have aux : ∀ c ∈ D, ∀ d ∈ D, (if c = d then (∅ : Curve) else c ∩ d).Finite := by
    intro c hc d hd
    split
    · exact Set.finite_empty
    rename_i hne
    rcases h c hc with rfl | ⟨a,r,rfl⟩ <;> rcases h d hd with rfl | ⟨b,s,rfl⟩
    · exact (hne rfl).elim
    · exact rail_cut b s
    · rw [Set.inter_comm]; exact rail_cut a r
    · exact rings_cut a b r s hne
  refine Set.Finite.union ((Set.finite_singleton _).insert _) ?_
  refine (hf.biUnion (fun c hc => hf.biUnion (aux c hc))).subset ?_
  rintro x ⟨c,hc,d,hd,hne,hx⟩
  exact Set.mem_biUnion hc (Set.mem_biUnion hd (by rw [if_neg hne]; exact hx))

structure SeedOk (n : ℕ) (D : Diagram) : Prop where
  reach : Reach D
  finite : D.Finite
  size : D.ncard ≤ 3*n
  coaxial : Coaxial D

lemma SeedOk.step {n D i j} (h : SeedOk n D) (hi : axis i ∈ marked D)
    (hj : axis j ∈ marked D) (hne : i ≠ j) :
    SeedOk (n+1) (nextD D (axis i, axis j)) ∧ rail ∈ nextD D (axis i, axis j) := by
  have hdraw : draw (axis i, axis j) =
      {rail, circle (axis i) (axis j), circle (axis j) (axis i)} := by
    simp only [draw, rail_line hne]
  refine ⟨⟨.step h.reach ⟨hi,hj,by simp [axis,hne]⟩, h.finite.union ?_, ?_, ?_⟩,
    Or.inr (by rw [hdraw]; simp)⟩
  · rw [hdraw]
    exact ((Set.finite_singleton _).insert _).insert _
  · refine (Set.ncard_union_le D _).trans ?_
    rw [hdraw]
    have hz := Set.ncard_insert_le rail
      {circle (axis i) (axis j), circle (axis j) (axis i)}
    have hw := Set.ncard_insert_le (circle (axis i) (axis j))
      {circle (axis j) (axis i)}
    rw [Set.ncard_singleton] at hw
    have := h.size
    omega
  · rintro c (hc | hc)
    · exact h.coaxial c hc
    rw [hdraw] at hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨_,_,rail_circle i j⟩
    · exact Or.inr ⟨_,_,rail_circle j i⟩

lemma seed_rail (n : ℕ) :
    ∃ D, SeedOk n D ∧ (0 < n → rail ∈ D) ∧ ∀ i ≤ n+1, axis i ∈ marked D := by
  induction n with
  | zero =>
    refine ⟨∅, ⟨.start, Set.finite_empty, by simp, by simp [Coaxial]⟩,
      by simp, fun i hi => Or.inl ?_⟩
    interval_cases i <;> simp [axis]
  | succ n ih =>
    obtain ⟨D,hD,_,h⟩ := ih
    obtain ⟨hE,hrail⟩ := hD.step (h n (by omega)) (h (n+1) le_rfl) (by omega)
    refine ⟨_,hE,fun _ => hrail,fun i hi => ?_⟩
    by_cases he : i = n+2
    · subst i; exact extend_axis n D
    · exact marked_mono Set.subset_union_left (h i (by omega))

lemma seed_circles (m : ℕ) (hm : 0 < m) (n : ℕ) (hn : n ≤ 2*m) :
    ∃ D, SeedOk (4*m+n) D ∧ rail ∈ D ∧ (∀ i ≤ 4*m+1, axis i ∈ marked D) ∧
      ∀ i < n, ringAt i ((2*(m : ℝ))^2) ∈ D := by
  induction n with
  | zero =>
    obtain ⟨D,hD,hr,h⟩ := seed_rail (4*m)
    exact ⟨D,hD,hr (by omega),h,by simp⟩
  | succ n ih =>
    obtain ⟨D,hD,_,h,hc⟩ := ih (by omega)
    obtain ⟨hE,hr⟩ := hD.step (h n (by omega)) (h (n+2*m) (by omega)) (by omega)
    refine ⟨_,hE,hr,fun i hi => marked_mono Set.subset_union_left (h i hi),fun i hi => ?_⟩
    by_cases he : i = n
    · subst i
      apply Or.inr
      have hw : circle (axis n) (axis (n+2*m)) = ringAt n ((2*(m : ℝ))^2) := by
        rw [rail_circle]
        push_cast
        ring_nf
      rw [← hw]
      simp [draw]
    exact Or.inl (hc i (by omega))

def seedSpot (r a b : ℝ) : Point :=
  (Real.sqrt (r^2 - ((b-a)/2)^2), (a+b)/2)

lemma seedSpot_spec {r a b : ℝ} (ha : a < b) (hb : b-a ≤ r) :
    ringAt a (r^2) ≠ ringAt b (r^2) ∧
    seedSpot r a b ∈ ringAt a (r^2) ∧ seedSpot r a b ∈ ringAt b (r^2) := by
  have hx : 0 ≤ r^2 - ((b-a)/2)^2 := by
    nlinarith [show 0 ≤ (r-(b-a)/2)*(r+(b-a)/2) from
      mul_nonneg (by linarith) (by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have he : (r,a) ∈ ringAt a (r^2) := by simp [ringAt]
    rw [h] at he
    change r^2 + (a-b)^2 = r^2 at he
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ha.ne)]
  · simp only [seedSpot,ringAt,Set.mem_ofPred_eq,Real.sq_sqrt hx]
    ring
  · simp only [seedSpot,ringAt,Set.mem_ofPred_eq,Real.sq_sqrt hx]
    ring

lemma seedSpot_inj {r a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hb : b-a ≤ r) (hd : d-c ≤ r) (h : seedSpot r a b = seedSpot r c d) :
    a = c ∧ b = d := by
  have hy := congrArg Prod.snd h
  have ha := (seedSpot_spec hab hb).2.1
  have hc := (seedSpot_spec hcd hd).2.1
  rw [h] at ha
  simp only [seedSpot,ringAt,Set.mem_ofPred_eq] at hy ha hc
  have he : ((c+d)/2-a)^2 = ((c+d)/2-c)^2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h' | h'
  · constructor <;> linarith
  · exfalso; linarith

lemma seed_exists (m : ℕ) (hm : 0 < m) :
    ∃ D : Diagram, Reach D ∧ D.Finite ∧ D.ncard ≤ 18*m ∧ rail ∈ D ∧
      Coaxial D ∧ (marked D).Finite ∧ m^2 ≤ (marked D).ncard := by
  obtain ⟨D,hD,hr,_,hc⟩ := seed_circles m hm (2*m) le_rfl
  have hf := coaxial_finite hD.finite hD.coaxial
  refine ⟨D,hD.reach,hD.finite,by have := hD.size; omega,hr,hD.coaxial,hf,?_⟩
  let f : Fin m × Fin m → Point := fun u =>
    seedSpot (2*m) (u.1.val : ℝ) ((m + u.2.val : ℕ) : ℝ)
  have bounds (u : Fin m × Fin m) :
      (u.1.val : ℝ) < ((m + u.2.val : ℕ) : ℝ) ∧
      ((m + u.2.val : ℕ) : ℝ) - u.1.val ≤ 2*(m : ℝ) := by
    constructor
    · exact_mod_cast (show u.1.val < m + u.2.val by omega)
    · rw [sub_le_iff_le_add]
      exact_mod_cast (show m + u.2.val ≤ 2*m + u.1.val by omega)
  have hi : Function.Injective f := by
    intro u v huv
    obtain ⟨ha,hb⟩ := seedSpot_inj (bounds u).1 (bounds v).1 (bounds u).2 (bounds v).2 huv
    have he : m + u.2.val = m + v.2.val := by exact_mod_cast hb
    exact Prod.ext (Fin.ext (by exact_mod_cast ha)) (Fin.ext (Nat.add_left_cancel he))
  have hs : Set.range f ⊆ marked D := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨hne,hp,hq⟩ := seedSpot_spec (bounds u).1 (bounds u).2
    exact Or.inr ⟨_,hc u.1.val (by omega),_,hc (m + u.2.val) (by omega),hne,hp,hq⟩
  have hcard := Set.ncard_le_ncard hs hf
  rw [Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card] at hcard
  simpa [pow_two] using hcard

def radial (p : Point) (D : Diagram) :=
  {a ∈ choices D | p ∈ line a.1 a.2 ∧ line a.1 a.2 ≠ rail}

lemma seed_avoid {D : Diagram} (hf : (marked D).Finite) :
    ∃ k, axis k ∉ marked D ∧ radial (axis k) D = ∅ := by
  let B := {a ∈ choices D | line a.1 a.2 ≠ rail}
  have hb : B.Finite := (hf.prod hf).subset (fun _ ha => ⟨ha.1.1, ha.1.2.1⟩)
  have hi : Function.Injective axis := by
    intro i j h
    simpa [axis] using h
  have hsub (a : Point × Point) (ha : a ∈ B) :
      (axis ⁻¹' line a.1 a.2).Subsingleton := by
    intro i hix j hjx
    by_contra he
    exact ha.2 ((line_unique ha.1.2.2 (hi.ne he) hix hjx).trans (rail_line he))
  obtain ⟨k,hk⟩ := ((hf.preimage hi.injOn).union
    (hb.biUnion (fun a ha => (hsub a ha).finite))).exists_notMem
  refine ⟨k, fun h => hk (Or.inl h), Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro a ⟨ha,hp,hn⟩
  exact hk (Or.inr (Set.mem_biUnion (show a ∈ B from ⟨ha,hn⟩) hp))

lemma SizeLE.prod {α β : Type} {s : Set α} {t : Set β} {m n : ℕ}
    (hs : SizeLE s m) (ht : SizeLE t n) : SizeLE (s ×ˢ t) (m*n) := by
  refine ⟨hs.1.prod ht.1, ?_⟩
  rw [Set.ncard_prod]
  exact Nat.mul_le_mul hs.2 ht.2

lemma Reach.repeat_bound {D : Diagram} (h : Reach D) :
    {a ∈ choices D | line a.1 a.2 ∈ D}.ncard ≤ D.ncard * (2+2*D.ncard)^2 := by
  have hs : SizeLE D D.ncard := ⟨h.finiteD,le_rfl⟩
  have hu := hs.biUnion (fun c => (marked D ∩ c) ×ˢ (marked D ∩ c)) (fun c hc =>
    (h.on_stroke (h.strokes c hc)).prod (h.on_stroke (h.strokes c hc)))
  rw [pow_two]
  refine (hu.sub ?_).2
  rintro a ⟨ha,hl⟩
  exact Set.mem_biUnion hl ⟨⟨ha.1,by simp [line]⟩, ⟨ha.2.1,by simp [line,mul_comm]⟩⟩

lemma Reach.choices_card {D : Diagram} (h : Reach D) :
    (choices D).ncard = (marked D).ncard * ((marked D).ncard - 1) := by
  let f : Point → Point × Point := fun x => (x,x)
  have hi : Function.Injective f := fun x y e => (show (f x).1 = (f y).1 from congrArg Prod.fst e)
  have hs : f '' marked D ⊆ marked D ×ˢ marked D := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨hp,hp⟩
  have he : choices D = (marked D ×ˢ marked D) \ f '' marked D := by
    ext a
    constructor
    · rintro ⟨hx,hy,hne⟩
      refine ⟨⟨hx,hy⟩,?_⟩
      rintro ⟨p,_,rfl⟩
      exact hne rfl
    · rintro ⟨⟨hx,hy⟩,hn⟩
      exact ⟨hx,hy,fun e => hn ⟨a.1,hx,Prod.ext rfl e⟩⟩
  rw [he,Set.ncard_sdiff hs (h.marked_bound.1.image f),Set.ncard_prod,
      Set.ncard_image_of_injective _ hi,Nat.mul_sub,Nat.mul_one]

lemma SizeLE.single {α : Type} (x : α) : SizeLE {x} 1 :=
  ⟨Set.finite_singleton x, by simp⟩

lemma Reach.through_bound {D : Diagram} (h : Reach D) (p : Point) :
    {a ∈ choices D | p ∈ line a.1 a.2}.ncard ≤ (marked D).ncard * (3+2*D.ncard) := by
  let N := (marked D).ncard
  have hs : SizeLE (marked D) N := ⟨h.marked_bound.1,le_rfl⟩
  have hx : SizeLE (marked D \ {p}) N := hs.sub Set.sdiff_subset
  have hu := hx.biUnion (fun x => {x} ×ˢ (marked D ∩ line x p)) (fun x hx =>
    (SizeLE.single x).prod (h.on_line (show x ≠ p from hx.2)))
  have hb := ((SizeLE.single p).prod hs).union hu
  have he : 1*N + N*(1*(2+2*D.ncard)) = N*(3+2*D.ncard) := by ring
  rw [he] at hb
  refine (hb.sub ?_).2
  rintro a ⟨ha,hp⟩
  by_cases heq : a.1 = p
  · exact Or.inl ⟨heq,ha.2.1⟩
  have hl : line a.1 a.2 = line a.1 p :=
    line_unique ha.2.2 heq (by simp [line]) hp
  exact Or.inr (Set.mem_biUnion (show a.1 ∈ marked D \ {p} from ⟨ha.1,heq⟩)
    ⟨rfl,ha.2.1,by rw [← hl]; simp [line,mul_comm]⟩)

def parallel (a b p q : Point) : Prop :=
  (q.1-p.1)*(b.2-a.2) = (q.2-p.2)*(b.1-a.1)

lemma inter_of_not_parallel {a b p q : Point} (h : ¬parallel a b p q) :
    (line a b ∩ line p q).Nonempty := by
  let d := (q.1-p.1)*(b.2-a.2) - (q.2-p.2)*(b.1-a.1)
  let u := (p.2-a.2)*(b.1-a.1) - (p.1-a.1)*(b.2-a.2)
  let t := u/d
  have hh : d ≠ 0 := sub_ne_zero.mpr h
  have ht : t*d = u := div_mul_cancel₀ _ hh
  refine ⟨(p.1+t*(q.1-p.1),p.2+t*(q.2-p.2)), ?_, ?_⟩
  · simp only [line,Set.mem_ofPred_eq]
    unfold d u at ht
    linear_combination ht
  · simp only [line,Set.mem_ofPred_eq]
    ring

lemma Reach.parallel_bound {D : Diagram} (h : Reach D) {p q : Point} (hpq : p ≠ q) :
    {a ∈ choices D | parallel p q a.1 a.2}.ncard ≤
      (marked D).ncard * (2+2*D.ncard) := by
  let f : Point → Point := fun x => (x.1 + (q.1-p.1), x.2 + (q.2-p.2))
  have hn (x : Point) : x ≠ f x := by
    intro he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    simp only [f] at hx hy
    exact hpq (Prod.ext (by linarith) (by linarith))
  have hs : SizeLE (marked D) (marked D).ncard := ⟨h.marked_bound.1,le_rfl⟩
  have hu := hs.biUnion (fun x => {x} ×ˢ (marked D ∩ line x (f x))) (fun x _ =>
    (SizeLE.single x).prod (h.on_line (hn x)))
  rw [one_mul] at hu
  refine (hu.sub ?_).2
  rintro a ⟨ha,hp⟩
  refine Set.mem_biUnion ha.1 ⟨rfl,ha.2.1,?_⟩
  simpa only [line,parallel,Set.mem_ofPred_eq,f,add_sub_cancel_left] using hp

lemma parallel_symm {a b p q : Point} (h : parallel a b p q) : parallel p q a b := by
  unfold parallel at *
  linear_combination -h

def lineCount (D : Diagram) :=
  {c ∈ D | ∃ p q : Point, p ≠ q ∧ c = line p q}.ncard

lemma lineCount_mono {D E : Diagram} (he : Reach E) (h : D ⊆ E) :
    lineCount D ≤ lineCount E :=
  Set.ncard_le_ncard (fun _ hc => ⟨h hc.1,hc.2⟩) (he.finiteD.sep _)

def slow (D : Diagram) (t : ℕ) (a : Point × Point) : Prop :=
  lineCount (nextD D a) ≤ lineCount D ∨
  4 * lineCount D ≥ 2*t ∧ 4 * (marked (nextD D a)).ncard < 4 * (marked D).ncard + t

def up (t : ℕ) (D : Diagram) (x : ℕ) (a : Point × Point) :=
  x + if slow D t a then 1 else 0

structure Valid (m t : ℕ) (D : Diagram) (x : ℕ) : Prop where
  stage : m ≤ t
  reach : Reach D
  base : rail ∈ D
  size : D.ncard ≤ 18*t
  seed : m^2 ≤ (marked D).ncard
  lines : t ≤ m + x + lineCount D
  points : t^2 ≤ 16 * ((marked D).ncard + t*x)

lemma Valid.step {m t D x a} (h : Valid m t D x) (hm : 1 ≤ m)
    (hx : 32*x < t) (ha : a ∈ choices D) : Valid m (t+1) (nextD D a) (up t D x a) := by
  have he := Reach.step h.reach ha
  have hs : (marked D).ncard ≤ (marked (nextD D a)).ncard :=
    Set.ncard_le_ncard (marked_mono Set.subset_union_left) he.marked_bound.1
  have hsize : (nextD D a).ncard ≤ D.ncard + 3 :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (draw_size a).2 _)
  have hl := lineCount_mono he (show D ⊆ nextD D a from Set.subset_union_left)
  have hp := h.points
  have ht := h.stage
  have hc := h.lines
  have hd := h.size
  refine ⟨by omega, he, Or.inl h.base, by omega, h.seed.trans hs, ?_, ?_⟩
  · unfold up
    split
    · omega
    · rename_i hn; unfold slow at hn; omega
  · unfold up
    split
    · nlinarith
    · rename_i hn
      by_cases ht2 : t+1 ≤ 4*m
      · nlinarith [h.seed, Nat.pow_le_pow_left ht2 2]
      have hu := le_of_not_gt ((not_and.mp (not_or.mp hn).2) (by omega))
      nlinarith

def markedFlag (p : Point) (D : Diagram) : ℝ := if p ∈ marked D then 1 else 0

def pairs (p : Point) (D : Diagram) : ℝ :=
  if p ∈ marked D then 0 else (radial p D).ncard

def potential (p : Point) (t : ℕ) (D : Diagram) (x : ℕ) : ℝ :=
  markedFlag p D + 32 * x / (t : ℝ) + 2048 * pairs p D / (t : ℝ)^3

lemma pairs_nn (p D) : 0 ≤ pairs p D := by unfold pairs; split <;> positivity
lemma flag_nn (p D) : 0 ≤ markedFlag p D := by unfold markedFlag; split <;> norm_num
lemma potential_nn (p t D x) : 0 ≤ potential p t D x := by
  have h1 := pairs_nn p D
  have h2 := flag_nn p D
  unfold potential
  positivity

lemma active {p t D x} (ht : 0 < t) (hc : potential p t D x < 1) :
    p ∉ marked D ∧ 32*x < t := by
  have h1 : 0 ≤ 2048 * pairs p D / (t : ℝ)^3 := by
    have := pairs_nn p D
    positivity
  have h2 : 0 ≤ 32 * (x : ℝ) / t := by positivity
  unfold potential at hc
  constructor
  · intro h
    rw [markedFlag, if_pos h] at hc
    linarith
  · have hh : 32 * (x : ℝ) / t < 1 := by linarith [flag_nn p D]
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < t), one_mul] at hh
    exact_mod_cast hh

lemma Valid.many {m t D x} (h : Valid m t D x) (hx : 32*x < t) :
    t^2 ≤ 32 * (marked D).ncard := by
  nlinarith [h.points, Nat.mul_le_mul_left t hx.le]

def err (t : ℕ) := (10:ℝ)^80 * (1 / (t : ℝ) ^ ((11:ℝ)/10))
lemma err_sum : Summable err :=
  (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 11/10)).mul_left _
lemma err_nn (t) : 0 ≤ err t := by unfold err; positivity

lemma get_scale (t : ℕ) (ht : 100^10 ≤ t) :
    ∃ s : ℕ, 100 ≤ s ∧ s^10 ≤ t ∧ t ≤ (2*s)^10 := by
  have H : ∃ i : ℕ, t < (i+1)^10 :=
    ⟨t,lt_of_lt_of_le (Nat.lt_succ_self t) (Nat.le_self_pow (by decide) _)⟩
  let s := Nat.find H
  have hu : t < (s+1)^10 := Nat.find_spec H
  have hs : 100 ≤ s := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left (show s+1 ≤ 100 by omega) 10).trans ht)) hu
  refine ⟨s,hs,?_,hu.le.trans (Nat.pow_le_pow_left (by omega) _)⟩
  have ha := Nat.find_min H (show s-1 < Nat.find H from Nat.sub_lt (by omega) (by decide))
  rwa [Nat.sub_add_cancel (show 1 ≤ s by omega),not_lt] at ha

lemma err_large {s t : ℕ} (hs : 100 ≤ s) (ht : t ≤ (2*s)^10) (hl : s^10 ≤ t) :
    (10:ℝ)^70 / (s:ℝ)^11 ≤ err t := by
  have h : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t from lt_of_lt_of_le (by positivity) hl)
  have hpow : (t:ℝ) ^ ((11:ℝ)/10) ≤ (2*(s:ℝ))^11 := by
    calc
      _ ≤ ((2*(s:ℝ))^10) ^ ((11:ℝ)/10) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast ht) (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num
  unfold err
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans
    (by ring_nf; gcongr; norm_num)

lemma spow {s : ℕ} (hs : 0 < s) (a b : ℕ) (h : a ≤ b) : s^a ≤ s^b :=
  Nat.pow_le_pow_right hs h

lemma scale_sizes {s t m D x} (h : Valid m t D x) (hs : 100 ≤ s)
    (hu : t ≤ (2*s)^10) : D.ncard ≤ 20000*s^10 ∧ (marked D).ncard ≤ 10^9*s^20 := by
  have hd := h.size.trans (Nat.mul_le_mul_left 18 hu)
  have hd' : D.ncard ≤ 20000*s^10 := hd.trans (by ring_nf; gcongr; norm_num)
  refine ⟨hd',h.reach.marked_bound.2.trans ?_⟩
  calc
    _ ≤ 2 + 2*(20000*s^10)^2 := by gcongr
    _ ≤ _ := by linarith [spow (show 0 < s by omega) 0 20 (by decide)]

lemma denom_bound {t m D x} (h : Valid m t D x) (hx : 32*x < t) (ht : 10 ≤ t) :
    t^4 ≤ 2048 * (choices D).ncard := by
  rw [h.reach.choices_card]
  have hm := h.many hx
  have hn : 2 ≤ (marked D).ncard := by nlinarith
  have he : (marked D).ncard ≤ 2 * ((marked D).ncard - 1) := by omega
  have ha := Nat.mul_le_mul hm (hm.trans (Nat.mul_le_mul_left 32 he))
  linarith

lemma rich_cap {s d n : ℕ} (hs : 0 < s) (hd : d ≤ 20000*s^10) (hn : n ≤ 10^9*s^20) :
    ((2*(s^8)^2*n + n^2)*(2+2*d)^2)/(3*(s^8)^3) ≤ 10^30*s^36 := by
  apply Nat.div_le_of_le_mul
  have hb : 2+2*d ≤ 50000*s^10 := by linarith [spow hs 0 10 (by decide)]
  calc
    _ ≤ (2*(s^8)^2*(10^9*s^20) + (10^9*s^20)^2)*(50000*s^10)^2 := by gcongr
    _ ≤ _ := by linarith [Nat.zero_le (s^60),spow hs 56 60 (by decide)]

lemma circle_cap {s n : ℕ} (hs : 0 < s) (hn : n ≤ 10^9*s^20) :
    (3*(s^7)^2*n+3*(s^7)^3*n+n^2)/((s^7)^2) ≤ 10^20*s^27 := by
  apply Nat.div_le_of_le_mul
  calc
    _ ≤ 3*(s^7)^2*(10^9*s^20)+3*(s^7)^3*(10^9*s^20)+(10^9*s^20)^2 := by gcongr
    _ ≤ _ := by linarith [Nat.zero_le (s^41),spow hs 34 41 (by decide),spow hs 40 41 (by decide)]

lemma cubic_drop {t M R : ℝ} (ht : 2 ≤ t) (hM : t^4 ≤ 2048*M)
    (hr : 0 ≤ R) :
    R + 2048 * (M*R) / (t+1)^3 ≤ 2048*R/t^3 * M := by
  have ht0 : 0 < t := by linarith
  have ha : 1 + 2048*M/(t+1)^3 ≤ 2048*M/t^3 := by
    have h1 : (t+1)^3 ≤ t * ((t+1)^3-t^3) := by
      nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ t^2 by nlinarith) ht0.le]
    have h2 : t^3 * (t+1)^3 ≤ 2048*M * ((t+1)^3-t^3) := by
      calc
        _ ≤ t^3 * (t * ((t+1)^3-t^3)) := by gcongr
        _ = t^4 * ((t+1)^3-t^3) := by ring
        _ ≤ _ := by gcongr; exact sub_nonneg.mpr (by gcongr; linarith)
    field_simp
    linarith
  calc
    _ = (1 + 2048*M/(t+1)^3)*R := by ring
    _ ≤ (2048*M/t^3)*R := mul_le_mul_of_nonneg_right ha hr
    _ = _ := by ring

lemma absorb {s t M e : ℝ} (hs : 1 ≤ s) (ht : s^10 ≤ t)
    (hM : t^4 ≤ 2048*M) (he : 10^70/s^11 ≤ e) :
    10^40*s^29 + 32*(10^40*s^39)/(t+1) + 2048*(10^50*s^59)/(t+1)^3 ≤ e*M := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hm : 0 ≤ M := by nlinarith [show 0 ≤ t^4 by positivity]
  have h1 : s^10 ≤ t+1 := by linarith
  have h2 : s^40 ≤ 2048*M := by
    rw [show 40 = 10*4 by decide,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) ht _).trans hM
  calc
    _ ≤ 10^40*s^29 + 32*(10^40*s^39)/(s^10) + 2048*(10^50*s^59)/(s^10)^3 := by gcongr
    _ ≤ 10^70/s^11 * M := by
      field_simp
      linarith
    _ ≤ _ := by gcongr

lemma combine_drift {s t M X R B U V e : ℝ} (hs : 1 ≤ s) (ht : s^10 ≤ t)
    (ht' : 2 ≤ t) (hM : t^4 ≤ 2048*M) (he : 10^70/s^11 ≤ e)
    (hx : 0 ≤ X) (hr : 0 ≤ R)
    (hb : B ≤ R + 10^40*s^29) (hu : U ≤ M*X + 10^40*s^39)
    (hv : V ≤ M*R + 10^50*s^59) :
    B + 32*U/(t+1) + 2048*V/(t+1)^3 ≤ (32*X/t + 2048*R/t^3 + e)*M := by
  have ht0 : 0 < t := by linarith
  have hm : 0 ≤ M := by nlinarith [show 0 ≤ t^4 by positivity]
  have ha : 32*(M*X)/(t+1) ≤ 32*X/t*M := by
    rw [div_mul_eq_mul_div]
    rw [show 32*(M*X) = 32*X*M by ring]
    gcongr; linarith
  calc
    _ ≤ R + 10^40*s^29 + 32*(M*X + 10^40*s^39)/(t+1) +
        2048*(M*R + 10^50*s^59)/(t+1)^3 := by gcongr
    _ ≤ _ := by
      simp only [mul_add,add_div]
      linarith only [ha,cubic_drop ht' hM hr,absorb hs ht hM he]
end
end RandomConstruction
noncomputable section
namespace PlaneST
open Finset
open scoped Classical
abbrev Pt := ℝ × ℝ
abbrev Edge := Pt × Pt × Pt
def height (l : Pt) (x : ℝ) := l.1 * x + l.2
abbrev onLine (p l : Pt) := p.2 = height l p.1
def ends (e : Edge) : Finset Pt := {e.2.1,e.2.2}
abbrev inside (e : Edge) (x : ℝ) := e.2.1.1 < x ∧ x < e.2.2.1
structure Valid (P : Finset Pt) (e : Edge) : Prop where
  left : e.2.1 ∈ P
  right : e.2.2 ∈ P
  startOn : onLine e.2.1 e.1
  endOn : onLine e.2.2 e.1
  inc : e.2.1.1 < e.2.2.1
  gap : ∀ p ∈ P, onLine p e.1 → ¬inside e p.1
abbrev Cross (e f : Edge) : Prop :=
  e.1 ≠ f.1 ∧ ∃ x, inside e x ∧ inside f x ∧ height e.1 x = height f.1 x
def crosses (E : Finset Edge) := (E ×ˢ E).filter fun ef => Cross ef.1 ef.2
variable {P : Finset Pt} {E : Finset Edge} {e f : Edge}
lemma Valid.ends_sub (h : Valid P e) : ends e ⊆ P := by
  simp [ends,Finset.insert_subset_iff,h.left,h.right]
lemma Valid.ends_size (h : Valid P e) : (ends e).card = 2 := by
  have hne : e.2.1 ≠ e.2.2 := fun eq => h.inc.ne (congrArg Prod.fst eq)
  simp [ends,hne]
lemma affine_unique {l m : Pt} {x y : ℝ} (h : x ≠ y)
    (hx : height l x = height m x) (hy : height l y = height m y) : l = m := by
  unfold height at *
  have eq : l.1 = m.1 := sub_eq_zero.mp <|
    (mul_eq_zero.mp (show (l.1 - m.1) * (x-y) = 0 by linarith)).resolve_right (sub_ne_zero.mpr h)
  exact Prod.ext eq (by rw [eq] at hx; linarith)
lemma Cross.disjoint (h : Cross e f) (he : Valid P e) (hf : Valid P f) :
    Disjoint (ends e) (ends f) := by
  obtain ⟨hne,x,ix,jx,hx⟩ := h
  apply disjoint_left.mpr
  intro p hp hp'
  have aux : ∀ g, Valid P g → p ∈ ends g → inside g x → onLine p g.1 ∧ p.1 ≠ x := by
    intro g hg hg' ig
    simp only [ends,mem_insert,mem_singleton] at hg'
    rcases hg' with rfl | rfl
    · exact ⟨hg.startOn,ig.1.ne⟩
    · exact ⟨hg.endOn,ig.2.ne'⟩
  obtain ⟨a,b⟩ := aux e he hp ix
  have c := (aux f hf hp' jx).1
  exact hne (affine_unique b (a.symm.trans c) hx)

lemma preserve {x y : ℝ} (hne : ¬ Cross e f)
    (h₁ : e.2.1.1 ≤ x) (h₂ : f.2.1.1 ≤ x) (h₃ : y ≤ e.2.2.1) (h₄ : y ≤ f.2.2.1)
    (hxy : x < y) (hx : height e.1 x < height f.1 x) : height e.1 y ≤ height f.1 y := by
  by_contra! hy
  let d := fun t => height e.1 t - height f.1 t
  have hc : Continuous d := by unfold d height; fun_prop
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hxy.le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (d x) (d y) from ⟨(sub_neg.mpr hx).le,(sub_pos.mpr hy).le⟩)
  have hxt : x < t := lt_of_le_of_ne ht.1 (by intro h; subst t; exact (sub_neg.mpr hx).ne ht')
  have hty : t < y := lt_of_le_of_ne ht.2 (by intro h; subst t; exact (sub_pos.mpr hy).ne' ht')
  exact hne ⟨by intro h; rw [h] at hx; exact lt_irrefl _ hx,t,
    ⟨h₁.trans_lt hxt,hty.trans_le h₃⟩,⟨h₂.trans_lt hxt,hty.trans_le h₄⟩,sub_eq_zero.mp ht'⟩

abbrev Above (e f : Edge) := e.2.1 = f.2.1 ∧ e.1.1 < f.1.1
abbrev InWedge (e f : Edge) (p : Pt) :=
  e.2.1.1 < p.1 ∧ height e.1 p.1 ≤ p.2 ∧ p.2 ≤ height f.1 p.1

structure Charge (P : Finset Pt) (E : Finset Edge) (e f : Edge) (p : Pt) : Prop where
  lo : e ∈ E
  hi : f ∈ E
  above : Above e f
  adjacent : ∀ g ∈ E, Above e g → f.1.1 ≤ g.1.1
  mem : p ∈ P
  within : InWedge e f p
  first : ∀ r ∈ P, InWedge e f r → p.1 ≤ r.1
  beforeL : p.1 ≤ e.2.2.1
  beforeR : p.1 ≤ f.2.2.1

lemma diverge (he : Valid P e) (hf : Valid P f) (ha : Above e f)
    {x : ℝ} (hx : e.2.1.1 < x) : height e.1 x < height f.1 x := by
  have hs := he.startOn
  unfold onLine at hs
  rw [ha.1] at hs hx
  have h := hf.startOn
  unfold onLine at h
  unfold height at *
  nlinarith [mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hx)]

lemma charge_exists (hv : ∀ g ∈ E, Valid P g) (he : e ∈ E) (h : ∃ g ∈ E, Above e g) :
    ∃ f p, Charge P E e f p := by
  obtain ⟨f,hf,hadj⟩ := exists_min_image (E.filter (Above e)) (fun g => g.1.1)
    (by simpa [Finset.Nonempty] using h)
  obtain ⟨hf',ha⟩ := mem_filter.mp hf
  have ve := hv e he
  have vf := hv f hf'
  have a : InWedge e f e.2.2 := ⟨ve.inc,ve.endOn.ge,ve.endOn.le.trans
    (diverge ve vf ha ve.inc).le⟩
  have b' : e.2.1.1 < f.2.2.1 := by rw [ha.1]; exact vf.inc
  have b : InWedge e f f.2.2 := ⟨b',(diverge ve vf ha b').le.trans vf.endOn.ge,vf.endOn.le⟩
  obtain ⟨p,hp,hm⟩ := exists_min_image (P.filter (InWedge e f)) Prod.fst
    ⟨_,mem_filter.mpr ⟨ve.right,a⟩⟩
  exact ⟨f,p,he,hf',ha,fun g hg ag => hadj g (mem_filter.mpr ⟨hg,ag⟩),
    (mem_filter.mp hp).1,(mem_filter.mp hp).2,fun r hr wr => hm r (mem_filter.mpr ⟨hr,wr⟩),
    hm _ (mem_filter.mpr ⟨ve.right,a⟩),hm _ (mem_filter.mpr ⟨vf.right,b⟩)⟩

def side (e : Edge) (p : Pt) : Bool := decide (height e.1 p.1 = p.2)

lemma charge_equal_start {g k : Edge} {p : Pt}
    (hv : ∀ a ∈ E, Valid P a) (hn : ∀ a ∈ E, ∀ b ∈ E, ¬Cross a b)
    (c : Charge P E e f p) (d : Charge P E g k p)
    (hs : side e p = side g p) (hle : e.2.1.1 ≤ g.2.1.1) : e.2.1 = g.2.1 := by
  have ve := hv e c.lo
  have vf := hv f c.hi
  have vg := hv g d.lo
  have vk := hv k d.hi
  have same : height e.1 p.1 = p.2 ↔ height g.1 p.1 = p.2 := by simpa [side] using hs
  have x := d.within.1
  have l := c.within.2.1
  have r := c.within.2.2
  have l' := d.within.2.1
  have r' := d.within.2.2
  by_cases a : g.2.1.2 < height e.1 g.2.1.1
  · have ax : height k.1 g.2.1.1 < height e.1 g.2.1.1 := by
      rw [d.above.1] at a ⊢
      exact vk.startOn.ge.trans_lt a
    have t := preserve (hn k d.hi e c.lo) (le_of_eq (congrArg Prod.fst d.above.1.symm))
      hle d.beforeR c.beforeL x ax
    exact False.elim ((diverge vg vk d.above x).ne
      ((same.mp (l.antisymm (r'.trans t))).trans (r'.antisymm (t.trans l))))
  by_cases b : height f.1 g.2.1.1 < g.2.1.2
  · have ax : height f.1 g.2.1.1 < height g.1 g.2.1.1 := b.trans_le vg.startOn.le
    have t := preserve (hn f c.hi g d.lo) (by rw [← c.above.1]; exact hle)
      le_rfl c.beforeR d.beforeL x ax
    exact False.elim ((diverge ve vf c.above c.within.1).ne
      ((same.mpr (l'.antisymm (r.trans t))).trans (r.antisymm (t.trans l'))))
  have eq : e.2.1.1 = g.2.1.1 := hle.eq_or_lt.resolve_right fun h =>
    x.not_ge (c.first _ vg.left ⟨h,le_of_not_gt a,le_of_not_gt b⟩)
  have u : height e.1 g.2.1.1 = e.2.1.2 := by rw [← eq]; exact ve.startOn.symm
  have v : height f.1 g.2.1.1 = e.2.1.2 := by rw [← eq,c.above.1]; exact vf.startOn.symm
  exact Prod.ext eq (by linarith)

lemma same_pt {a b l : Pt} (ha : onLine a l) (hb : onLine b l) (hx : a.1 = b.1) : a = b :=
  Prod.ext hx (ha.trans ((congrArg (height l) hx).trans hb.symm))

lemma overlap (ve : Valid P e) (vf : Valid P f) (hl : e.1 = f.1)
    {x : ℝ} (a : inside e x) (b : inside f x) : e = f := by
  have hs := ve.startOn
  have ht := ve.endOn
  rw [hl] at hs ht
  have ix : e.2.1.1 = f.2.1.1 := by
    rcases lt_trichotomy e.2.1.1 f.2.1.1 with h|h|h
    · exact False.elim (ve.gap _ vf.left (hl.symm ▸ vf.startOn) ⟨h,b.1.trans a.2⟩)
    · exact h
    · exact False.elim (vf.gap _ ve.left hs ⟨h,a.1.trans b.2⟩)
  have iy : e.2.2.1 = f.2.2.1 := by
    rcases lt_trichotomy e.2.2.1 f.2.2.1 with h|h|h
    · exact False.elim (vf.gap _ ve.right ht ⟨b.1.trans a.2,h⟩)
    · exact h
    · exact False.elim (ve.gap _ vf.right (hl.symm ▸ vf.endOn) ⟨a.1.trans b.2,h⟩)
  exact Prod.ext hl (Prod.ext (same_pt hs vf.startOn ix) (same_pt ht vf.endOn iy))

lemma same_edge (ve : Valid P e) (vf : Valid P f) (hs : e.2.1 = f.2.1)
    (ha : e.1.1 = f.1.1) : e = f := by
  have h := ve.startOn
  have k := vf.startOn
  unfold onLine height at h k
  rw [hs,ha] at h
  have hl : e.1 = f.1 := Prod.ext ha (by linarith)
  obtain ⟨x,hx,hy⟩ := exists_between (lt_min ve.inc (show e.2.1.1 < f.2.2.1 by rw [hs]; exact vf.inc))
  exact overlap ve vf hl ⟨hx,(lt_min_iff.mp hy).1⟩ ⟨by rw [← hs]; exact hx,(lt_min_iff.mp hy).2⟩

lemma charge_order {g k : Edge} {p : Pt}
    (hv : ∀ a ∈ E, Valid P a) (c : Charge P E e f p) (d : Charge P E g k p)
    (hs : side e p = side g p) (h : e.2.1 = g.2.1) : g.1.1 ≤ e.1.1 := by
  by_contra! ht
  have hle := c.adjacent g d.lo ⟨h,ht⟩
  have hfg : height f.1 p.1 ≤ height g.1 p.1 := by
    rcases hle.eq_or_lt with eq|lt
    · rw [same_edge (hv f c.hi) (hv g d.lo) (c.above.1.symm.trans h) eq]
    · apply (diverge (hv f c.hi) (hv g d.lo) ⟨c.above.1.symm.trans h,lt⟩ _).le
      rw [← c.above.1]; exact c.within.1
  have eq : height g.1 p.1 = p.2 := d.within.2.1.antisymm (c.within.2.2.trans hfg)
  have same : height e.1 p.1 = p.2 ↔ height g.1 p.1 = p.2 := by simpa [side] using hs
  exact (diverge (hv e c.lo) (hv g d.lo) ⟨h,ht⟩ c.within.1).ne ((same.mpr eq).trans eq.symm)

lemma relation_bound {α β : Type} (A : Finset α) (B : Finset β) (R : α → β → Prop)
    (h : ∀ a ∈ A, ∃ b ∈ B, R a b)
    (hu : ∀ a ∈ A, ∀ a' ∈ A, ∀ b, R a b → R a' b → a = a') :
    A.card ≤ B.card := by
  choose g hg hR using h
  apply Finset.card_le_card_of_injective (f := fun a : A => (⟨g a.1 a.2,hg a.1 a.2⟩ : B))
  intro a a' heq
  have k : g a.1 a.2 = g a'.1 a'.2 := congrArg Subtype.val heq
  exact Subtype.ext (hu _ a.2 _ a'.2 _ (hR _ a.2) (k.symm ▸ hR _ a'.2))

lemma planar (hv : ∀ a ∈ E, Valid P a) (hn : ∀ a ∈ E, ∀ b ∈ E, ¬Cross a b) :
    E.card ≤ 3 * P.card := by
  let A := fun e : Edge => ∃ f ∈ E, Above e f
  have h1 : (E.filter A).card ≤ (P ×ˢ (univ : Finset Bool)).card := by
    apply relation_bound _ _ (fun e pb => side e pb.1 = pb.2 ∧ ∃ f, Charge P E e f pb.1)
    · intro a ha
      obtain ⟨f,p,c⟩ := charge_exists hv (mem_filter.mp ha).1 (mem_filter.mp ha).2
      exact ⟨(p,side a p),mem_product.mpr ⟨c.mem,mem_univ _⟩,rfl,f,c⟩
    · rintro a ha b hb ⟨p,s⟩ ⟨hs,f,c⟩ ⟨hs',k,d⟩
      have he := hs.trans hs'.symm
      have h : a.2.1 = b.2.1 := by
        rcases le_total a.2.1.1 b.2.1.1 with h|h
        · exact charge_equal_start hv hn c d he h
        · exact (charge_equal_start hv hn d c he.symm h).symm
      exact same_edge (hv _ c.lo) (hv _ d.lo) h
        ((charge_order hv d c he.symm h.symm).antisymm (charge_order hv c d he h))
  have h2 : (E.filter (fun e => ¬A e)).card ≤ P.card := by
    apply card_le_card_of_injOn (fun a : Edge => a.2.1)
    · intro a ha
      exact (hv a (mem_filter.mp ha).1).left
    · intro a ha b hb h
      obtain ⟨ia,na⟩ := mem_filter.mp ha
      obtain ⟨ib,nb⟩ := mem_filter.mp hb
      exact same_edge (hv _ ia) (hv _ ib) h (le_antisymm
        (le_of_not_gt fun h' => nb ⟨a,ia,h.symm,h'⟩)
        (le_of_not_gt fun h' => na ⟨b,ib,h,h'⟩))
  simp only [card_product,card_univ,Fintype.card_bool] at h1
  have h := card_filter_add_card_filter_not (s := E) A
  omega

lemma planar_with_crossings (hv : ∀ a ∈ E, Valid P a) :
    E.card ≤ 3 * P.card + (crosses E).card := by
  let A := fun e => ∃ f ∈ E, Cross e f
  have h : (E.filter A).card ≤ (crosses E).card := by
    apply card_le_card_of_surjOn Prod.fst
    intro e he
    obtain ⟨he,f,hf,hc⟩ := mem_filter.mp he
    exact ⟨(e,f),mem_filter.mpr ⟨mem_product.mpr ⟨he,hf⟩,hc⟩,rfl⟩
  have h' : (E.filter (fun e => ¬A e)).card ≤ 3 * P.card := by
    apply planar (fun e he => hv e (mem_filter.mp he).1)
    intro e he f hf hc
    exact (mem_filter.mp he).2 ⟨f,(mem_filter.mp hf).1,hc⟩
  have t := card_filter_add_card_filter_not (s := E) A
  omega
end PlaneST
end

noncomputable section
namespace PlaneST
open Finset
open scoped Classical
variable {P S : Finset Pt} {E : Finset Edge}
lemma selection (h : S ⊆ P) {q : ℕ} (hq : 0 < q) :
    q ^ S.card * (∑ T ∈ P.powerset, if Disjoint S T then (q-1)^T.card else 0)
    = q ^ P.card := by
  let g := fun p : Pt => if p ∈ S then 0 else q-1
  have aux : (∑ T ∈ P.powerset, if Disjoint S T then (q-1)^T.card else 0) =
      ∏ p ∈ P, (g p + 1) := by
    rw [prod_add_one]
    apply sum_congr rfl
    intro T _
    by_cases hd : Disjoint S T
    · rw [if_pos hd,← prod_const]
      exact prod_congr rfl fun p hp => (if_neg (hd.notMem_of_mem_right_finset hp)).symm
    · rw [if_neg hd]
      rw [disjoint_left] at hd
      push Not at hd
      obtain ⟨p,hp,hp'⟩ := hd
      exact (prod_eq_zero hp' (show g p = 0 by simp [g,hp])).symm
  rw [aux,← prod_sdiff h]
  have a : (∏ p ∈ P \ S, (g p + 1)) = q^(P \ S).card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro p hp
    simp [g,(mem_sdiff.mp hp).2,Nat.sub_add_cancel hq]
  have b : (∏ p ∈ S, (g p + 1)) = 1 := prod_eq_one (fun p hp => by simp [g,hp])
  rw [a,b,mul_one,← pow_add,add_comm,card_sdiff_add_card_eq_card h]

def sample {α : Type} (A : Finset α) (v : α → Finset Pt) (T : Finset Pt) :=
  A.filter (fun a => Disjoint (v a) T)
def weighted (P : Finset Pt) (q : ℕ) (f : Finset Pt → ℕ) :=
  ∑ T ∈ P.powerset, (q-1)^T.card * f T

lemma moment {α : Type} {A : Finset α} {v : α → Finset Pt}
    {k : ℕ} (h : ∀ a ∈ A, v a ⊆ P ∧ (v a).card = k) {q : ℕ} (hq : 0 < q) :
    q^k * weighted P q (fun T => (sample A v T).card) = q^P.card * A.card := by
  have aux : ∀ T, (q-1)^(T : Finset Pt).card * (sample A v T).card =
      ∑ a ∈ A, if Disjoint (v a) T then (q-1)^T.card else 0 := by
    intro T
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    rfl
  unfold weighted
  simp_rw [aux]
  rw [sum_comm,mul_sum]
  calc
    _ = ∑ _a ∈ A, q^P.card := by
      apply sum_congr rfl
      intro a ha
      rw [← (h a ha).2]
      exact selection (h a ha).1 hq
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

def endpoints4 (z : Edge × Edge) := ends z.1 ∪ ends z.2
lemma crossing_bound (hv : ∀ e ∈ E, Valid P e) {q : ℕ} (hq : 0 < q) :
    q^2 * E.card ≤ 3*q^3 * P.card + (crosses E).card := by
  let v := fun p : Pt => ({p} : Finset Pt)
  let V := fun T => (sample P v T).card
  let A := fun T => (sample E ends T).card
  let X := fun T => (sample (crosses E) endpoints4 T).card
  have bound : ∀ T, A T ≤ 3 * V T + X T := by
    intro T
    have aux : ∀ e ∈ sample E ends T, Valid (sample P v T) e := by
      intro e he
      obtain ⟨he,hd⟩ := mem_filter.mp he
      have h := hv e he
      refine ⟨mem_filter.mpr ⟨h.left,?_⟩,mem_filter.mpr ⟨h.right,?_⟩,h.startOn,h.endOn,h.inc,
        fun p hp => h.gap p (mem_filter.mp hp).1⟩
      · exact Disjoint.mono_left (show v e.2.1 ⊆ ends e by simp [v,ends]) hd
      · exact Disjoint.mono_left (show v e.2.2 ⊆ ends e by simp [v,ends]) hd
    have eq : crosses (sample E ends T) = sample (crosses E) endpoints4 T := by
      ext z
      simp only [sample,crosses,mem_filter,mem_product,endpoints4,disjoint_union_left]
      tauto
    have h := planar_with_crossings aux
    rw [eq] at h
    exact h
  have hV : q^1 * weighted P q V = q^P.card * P.card := by
    exact moment (P := P) (A := P) (v := v) (k := 1) (fun p hp => by simp [v,hp]) hq
  have hA : q^2 * weighted P q A = q^P.card * E.card :=
    moment (P := P) (A := E) (v := ends) (fun e he => ⟨(hv e he).ends_sub,(hv e he).ends_size⟩) hq
  have hX : q^4 * weighted P q X = q^P.card * (crosses E).card := by
    apply moment (v := endpoints4) _ hq
    intro z hz
    obtain ⟨hm,hx⟩ := mem_filter.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    have a := hv _ ha
    have b := hv _ hb
    refine ⟨union_subset a.ends_sub b.ends_sub,?_⟩
    unfold endpoints4
    rw [card_union_of_disjoint (Cross.disjoint hx a b),a.ends_size,b.ends_size]
  have w : weighted P q A ≤ 3 * weighted P q V + weighted P q X := by
    unfold weighted
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro T _
    exact (Nat.mul_le_mul_left ((q-1)^T.card) (bound T)).trans_eq (by ring)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hq P.card)
  calc
    _ = q^2 * (q^P.card * E.card) := by ring
    _ = q^4 * weighted P q A := by rw [← hA]; ring
    _ ≤ q^4 * (3 * weighted P q V + weighted P q X) := Nat.mul_le_mul_left _ w
    _ = 3*q^3 * (q^1 * weighted P q V) + q^4 * weighted P q X := by ring
    _ = _ := by rw [hV,hX]; ring
end PlaneST
end

noncomputable section
namespace PlaneST
open Finset
open scoped Classical
variable {P L : Finset Pt} {E : Finset Edge}

def incidences (P L : Finset Pt) := (P ×ˢ L).filter fun pl => onLine pl.1 pl.2
def segments (P L : Finset Pt) := (L ×ˢ (P ×ˢ P)).filter (Valid P)

lemma segment_mem {e : Edge} : e ∈ segments P L ↔ e.1 ∈ L ∧ Valid P e := by
  constructor
  · intro h
    obtain ⟨m,v⟩ := mem_filter.mp h
    exact ⟨(mem_product.mp m).1,v⟩
  · rintro ⟨m,v⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨m,mem_product.mpr ⟨v.left,v.right⟩⟩,v⟩

lemma count_segments (P L : Finset Pt) :
    (incidences P L).card ≤ (segments P L).card + L.card := by
  let nxt := fun pl : Pt × Pt => ∃ r ∈ P, onLine r pl.2 ∧ pl.1.1 < r.1
  have a : ((incidences P L).filter nxt).card ≤ (segments P L).card := by
    apply card_le_card_of_surjOn (fun e : Edge => (e.2.1,e.1))
    rintro ⟨p,l⟩ h
    obtain ⟨h,n⟩ := mem_filter.mp h
    obtain ⟨h,hl⟩ := mem_filter.mp h
    obtain ⟨hp,hm⟩ := mem_product.mp h
    let S := P.filter fun r => onLine r l ∧ p.1 < r.1
    have ns : S.Nonempty := by
      obtain ⟨r,hr,hr'⟩ := n
      exact ⟨r,mem_filter.mpr ⟨hr,hr'⟩⟩
    obtain ⟨r,hr,hrm⟩ := exists_min_image S Prod.fst ns
    obtain ⟨hr,hrl,hrx⟩ := mem_filter.mp hr
    refine ⟨(l,p,r),segment_mem.mpr ⟨hm,hp,hr,hl,hrl,hrx,?_⟩,rfl⟩
    intro t ht htl hi
    exact hi.2.not_ge (hrm _ (mem_filter.mpr ⟨ht,htl,hi.1⟩))
  have b : ((incidences P L).filter fun pl => ¬nxt pl).card ≤ L.card := by
    apply card_le_card_of_injOn Prod.snd
    · intro pl h
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).2
    · rintro ⟨p,l⟩ hp ⟨r,m⟩ hr h
      change l = m at h
      subst m
      obtain ⟨hp,np⟩ := mem_filter.mp hp
      obtain ⟨hr,nr⟩ := mem_filter.mp hr
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      obtain ⟨hr,hr'⟩ := mem_filter.mp hr
      exact Prod.ext (same_pt hp' hr' (le_antisymm
        (le_of_not_gt fun hlt => nr ⟨p,(mem_product.mp hp).1,hp',hlt⟩)
        (le_of_not_gt fun hlt => np ⟨r,(mem_product.mp hr).1,hr',hlt⟩))) rfl
  rw [← card_filter_add_card_filter_not (s := incidences P L) nxt]
  exact Nat.add_le_add a b

lemma count_crossings (P L : Finset Pt) :
    (crosses (segments P L)).card ≤ L.card^2 := by
  have mem : ∀ z ∈ crosses (segments P L),
      (z.1.1 ∈ L ∧ Valid P z.1) ∧ (z.2.1 ∈ L ∧ Valid P z.2) ∧ Cross z.1 z.2 := by
    intro z hz
    obtain ⟨hm,hc⟩ := mem_filter.mp hz
    obtain ⟨he,hf⟩ := mem_product.mp hm
    exact ⟨segment_mem.mp he,segment_mem.mp hf,hc⟩
  rw [sq,← card_product]
  apply card_le_card_of_injOn (fun z : Edge × Edge => (z.1.1,z.2.1))
  · intro z hz
    obtain ⟨a,b,_⟩ := mem z hz
    exact mem_product.mpr ⟨a.1,b.1⟩
  · intro z hz w hw heq
    obtain ⟨a,b,hne,x,hx,hx',h⟩ := mem z hz
    obtain ⟨c,d,_,y,hy,hy',k⟩ := mem w hw
    have el := congrArg Prod.fst heq
    change z.1.1 = w.1.1 at el
    have fl := congrArg Prod.snd heq
    change z.2.1 = w.2.1 at fl
    rw [← el,← fl] at k
    have eq : x = y := by
      by_contra hxy
      exact hne (affine_unique hxy h k)
    subst y
    exact Prod.ext (overlap a.2 c.2 el hx hy) (overlap b.2 d.2 fl hx' hy')

theorem szemeredi_trotter (P L : Finset Pt) {q : ℕ} (hq : 0 < q) :
    q^2 * (incidences P L).card ≤ q^2 * L.card + 3*q^3 * P.card + L.card^2 := by
  have h : ∀ e ∈ segments P L, Valid P e := fun _ he => (segment_mem.mp he).2
  have a := Nat.mul_le_mul_left (q^2) (count_segments P L)
  rw [mul_add] at a
  have b := crossing_bound h hq
  have c := count_crossings P L
  omega
end PlaneST
end

noncomputable section
namespace PlaneST
open Finset RulerCompass
open scoped Classical
def regular (c : Curve) := ∃ l : Pt, c = {p | onLine p l}
def coeff (c : Curve) : Pt := if h : regular c then Classical.choose h else (0,0)
def dual (p : Pt) : Pt := (-p.1,p.2)
def pairs (P : Finset Pt) (L : Finset Curve) := (L ×ˢ P).filter fun cp => cp.2 ∈ cp.1
def straight (c : Curve) := ∃ a b, a ≠ b ∧ c = line a b
lemma graph_eq {c : Curve} (h : regular c) : c = {p | onLine p (coeff c)} := by
  rw [coeff,dif_pos h]
  exact Classical.choose_spec h

lemma vertical {c : Curve} (h : straight c) (h' : ¬regular c) {p : Pt} (hp : p ∈ c) :
    c = {r | r.1 = p.1} := by
  obtain ⟨a,b,hn,rfl⟩ := h
  by_cases hx : b.1 - a.1 = 0
  · have hy : b.2 - a.2 ≠ 0 := fun e => hn (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp e).symm)
    have aux : ∀ r : Pt, r ∈ line a b ↔ r.1 = a.1 := by
      intro r
      simp only [line,Set.mem_ofPred_eq,hx,mul_zero,mul_eq_zero,hy,or_false,sub_eq_zero]
    ext r
    exact (aux r).trans (by simp [(aux p).mp hp])
  · apply False.elim
    apply h'
    refine ⟨((b.2-a.2)/(b.1-a.1), a.2 - (b.2-a.2)/(b.1-a.1)*a.1), ?_⟩
    ext r
    simp only [line,Set.mem_ofPred_eq,onLine,height]
    field_simp
    constructor <;> intro he <;> linarith

lemma to_dual {p l : Pt} (h : onLine p l) : onLine l (dual p) := by
  unfold onLine height at h ⊢
  simp only [dual]
  linarith

lemma general_pairs (P : Finset Pt) (L : Finset Curve)
    (hl : ∀ c ∈ L, straight c) :
    (pairs P L).card ≤ (incidences (L.image coeff) (P.image dual)).card + P.card := by
  let A := fun cp : Curve × Pt => regular cp.1
  have a : ((pairs P L).filter A).card ≤ (incidences (L.image coeff) (P.image dual)).card := by
    apply card_le_card_of_injOn (fun cp : Curve × Pt => (coeff cp.1,dual cp.2))
    · rintro ⟨c,p⟩ h
      obtain ⟨h,hr⟩ := mem_filter.mp h
      obtain ⟨h,hp⟩ := mem_filter.mp h
      obtain ⟨hc,hm⟩ := mem_product.mp h
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hc,mem_image_of_mem _ hm⟩,to_dual ?_⟩
      change p ∈ c at hp
      change regular c at hr
      rw [graph_eq hr] at hp
      exact hp
    · intro a ha b hb he
      have h1 := congrArg Prod.fst he
      change coeff a.1 = coeff b.1 at h1
      have h2 := congrArg Prod.snd he
      change dual a.2 = dual b.2 at h2
      apply Prod.ext
      · exact (graph_eq (mem_filter.mp ha).2).trans
          ((congrArg (fun l => {p | onLine p l}) h1).trans (graph_eq (mem_filter.mp hb).2).symm)
      · simpa [dual,Prod.ext_iff] using h2
  have b : ((pairs P L).filter fun cp => ¬ A cp).card ≤ P.card := by
    apply card_le_card_of_injOn Prod.snd
    · intro a ha
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
    · intro a ha b hb he
      obtain ⟨ha,na⟩ := mem_filter.mp ha
      obtain ⟨hb,nb⟩ := mem_filter.mp hb
      obtain ⟨ha,ma⟩ := mem_filter.mp ha
      obtain ⟨hb,mb⟩ := mem_filter.mp hb
      have ea := vertical (hl _ (mem_product.mp ha).1) na ma
      have eb := vertical (hl _ (mem_product.mp hb).1) nb mb
      exact Prod.ext (ea.trans (by rw [he]; exact eb.symm)) he
  rw [← card_filter_add_card_filter_not (s := pairs P L) A]
  exact Nat.add_le_add a b

theorem all_lines (P : Finset Pt) (L : Finset Curve)
    (hl : ∀ c ∈ L, straight c) {q : ℕ} (hq : 0 < q) :
    q^2 * (pairs P L).card ≤ 2*q^2 * P.card + 3*q^3 * L.card + P.card^2 := by
  have a := Nat.mul_le_mul_left (q^2) (general_pairs P L hl)
  rw [mul_add] at a
  have b := szemeredi_trotter (L.image coeff) (P.image dual) hq
  have e : (P.image dual).card ≤ P.card := card_image_le
  have f : (L.image coeff).card ≤ L.card := card_image_le
  have h1 := Nat.mul_le_mul_left (q^2) e
  have h2 := Nat.mul_le_mul_left (3*q^3) f
  have h3 : (P.image dual).card ^ 2 ≤ P.card ^ 2 := Nat.pow_le_pow_left e 2
  linarith

lemma card_pairs (P : Finset Pt) (L : Finset Curve) :
    (pairs P L).card = ∑ c ∈ L, (P.filter (· ∈ c)).card := by
  unfold pairs
  rw [card_eq_sum_ones,sum_filter,sum_product]
  simp

theorem rich_lines (P : Finset Pt) (L : Finset Curve) (hl : ∀ c ∈ L, straight c)
    {q : ℕ} (hq : 0 < q) (hr : ∀ c ∈ L, 6*q ≤ (P.filter (· ∈ c)).card) :
    3*q^3 * L.card ≤ 2*q^2 * P.card + P.card^2 := by
  have lower : 6*q * L.card ≤ (pairs P L).card := by
    rw [card_pairs]
    exact (show 6*q * L.card = ∑ _c ∈ L, 6*q by rw [sum_const,smul_eq_mul,mul_comm]).trans_le
      (sum_le_sum hr)
  have h := Nat.mul_le_mul_left (q^2) lower
  have h' := all_lines P L hl hq
  linarith
end PlaneST
end

namespace RandomConstruction
noncomputable section
open scoped Classical
open RulerCompass
lemma Reach.rich_bound {D : Diagram} (hD : Reach D) {q : ℕ} (hq : 0 < q) :
    3*q^3 * {a ∈ choices D | 6*q ≤ (marked D ∩ line a.1 a.2).ncard}.ncard ≤
      (2*q^2*(marked D).ncard + (marked D).ncard^2)*(2+2*D.ncard)^2 := by
  let A := {a ∈ choices D | 6*q ≤ (marked D ∩ line a.1 a.2).ncard}
  let L := (fun a : Point × Point => line a.1 a.2) '' A
  have hf : A.Finite := hD.finite_choices.sep _
  have hl : L.Finite := hf.image _
  have hs := hD.marked_bound.1
  have ht : ∀ c ∈ L, PlaneST.straight c := by
    rintro c ⟨a,ha,rfl⟩
    exact ⟨a.1,a.2,ha.1.2.2,rfl⟩
  have hr : ∀ c ∈ hl.toFinset, 6*q ≤ (hs.toFinset.filter (· ∈ c)).card := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := hl.mem_toFinset.mp hc
    have h := ha.2
    have hi : (marked D ∩ line a.1 a.2).Finite := hs.inter_of_left _
    rw [Set.ncard_eq_toFinset_card _ hi] at h
    exact h.trans (Finset.card_le_card (fun p hp =>
      Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr (hi.mem_toFinset.mp hp).1,
        (hi.mem_toFinset.mp hp).2⟩))
  have hst := PlaneST.rich_lines hs.toFinset hl.toFinset
    (fun c hc => ht c (hl.mem_toFinset.mp hc)) hq hr
  rw [← Set.ncard_eq_toFinset_card _ hl,← Set.ncard_eq_toFinset_card _ hs] at hst
  have hsz : SizeLE L L.ncard := ⟨hl,le_rfl⟩
  have hb := hsz.biUnion (fun c => (marked D ∩ c) ×ˢ (marked D ∩ c)) (fun c hc =>
    (hD.on_stroke (Or.inl (ht c hc))).prod (hD.on_stroke (Or.inl (ht c hc))))
  have hc : A.ncard ≤ L.ncard * (2+2*D.ncard)^2 := by
    rw [sq]
    refine (hb.sub ?_).2
    intro a ha
    exact Set.mem_biUnion (show line a.1 a.2 ∈ L from ⟨a,ha,rfl⟩)
      ⟨⟨ha.1.1,by simp [line]⟩,⟨ha.1.2.1,by simp [line,mul_comm]⟩⟩
  exact (Nat.mul_le_mul_left (3*q^3) hc).trans
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hst)
end
end RandomConstruction
namespace RandomConstruction
noncomputable section
open scoped Classical
open RulerCompass Finset

def bisector (p y : Point) : Point :=
  ((p.1-y.1)/(y.2-p.2), (y.1^2+y.2^2-p.1^2-p.2^2)/(2*(y.2-p.2)))

lemma bisector_iff {p y : Point} (hy : y.2 ≠ p.2) (x : Point) :
    PlaneST.onLine x (bisector p y) ↔ p ∈ circle x y := by
  have h : y.2-p.2 ≠ 0 := sub_ne_zero.mpr hy
  have hh : 2*(y.2-p.2) ≠ 0 := mul_ne_zero two_ne_zero h
  have he : 2*(y.2-p.2)*PlaneST.height (bisector p y) x.1 =
      2*(p.1-y.1)*x.1 + (y.1^2+y.2^2-p.1^2-p.2^2) := by
    simp only [PlaneST.height,bisector]
    field_simp
  simp only [PlaneST.onLine,circle,Set.mem_ofPred_eq,sqDist]
  constructor
  · intro hx
    linear_combination 2*(y.2-p.2)*hx + he
  · intro hx
    apply mul_left_cancel₀ hh
    linear_combination hx - he

def midpointXY (p y : Point) : Point := ((p.1+y.1)/2,(p.2+y.2)/2)

lemma bisector_inj {p y z : Point} (hy : y.2 ≠ p.2) (hz : z.2 ≠ p.2)
    (he : bisector p y = bisector p z) : y = z := by
  have h : ∀ w : Point, p ∈ circle (midpointXY p w) w := by
    intro w
    simp only [midpointXY,circle,Set.mem_ofPred_eq,sqDist]
    ring
  have hyz := (bisector_iff hz _).mp (he ▸ (bisector_iff hy _).mpr (h y))
  have hzy := (bisector_iff hy _).mp (he.symm ▸ (bisector_iff hz _).mpr (h z))
  simp only [midpointXY,circle,Set.mem_ofPred_eq,sqDist] at hyz hzy
  have hsum : (y.1-z.1)^2+(y.2-z.2)^2 = 0 := by
    linear_combination -hyz - hzy
  exact Prod.ext (by nlinarith [sq_nonneg (y.2-z.2)]) (by nlinarith [sq_nonneg (y.1-z.1)])

lemma vertical_choices {p x y : Point} (hy : y.2 = p.2) (hc : p ∈ circle x y) :
    y = p ∨ y = (2*x.1-p.1,p.2) := by
  simp only [circle,Set.mem_ofPred_eq,sqDist,hy] at hc
  have he : (y.1-p.1)*(y.1-(2*x.1-p.1)) = 0 := by linear_combination -hc
  exact (mul_eq_zero.mp he).imp (fun h => Prod.ext (sub_eq_zero.mp h) hy)
    (fun h => Prod.ext (sub_eq_zero.mp h) hy)

def circlePairs (S : Finset Point) (p : Point) :=
  (S ×ˢ S).filter fun a => p ∈ circle a.1 a.2

lemma circle_count (S : Finset Point) (p : Point) {q : ℕ} (hq : 0 < q) :
    q^2 * (circlePairs S p).card ≤ 3*q^2*S.card + 3*q^3*S.card + S.card^2 := by
  let L := S.image (bisector p)
  let v := fun a : Point × Point => a.2.2 = p.2
  have hV : ((circlePairs S p).filter v).card ≤ S.card*2 := by
    have h : ((circlePairs S p).filter v).card ≤ (S ×ˢ (univ : Finset Bool)).card := by
      apply card_le_card_of_injOn (fun a : Point × Point => (a.1,decide (a.2 = p)))
      · intro a ha
        exact mem_product.mpr ⟨(mem_product.mp (mem_filter.mp (mem_filter.mp ha).1).1).1,
          mem_univ _⟩
      · rintro ⟨x,y⟩ ha ⟨w,z⟩ hb he
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl,he⟩ := he
        obtain ⟨ha,hy⟩ := mem_filter.mp ha
        obtain ⟨hb,hz⟩ := mem_filter.mp hb
        have ey := vertical_choices (show y.2 = p.2 from hy)
          (show p ∈ circle x y from (mem_filter.mp ha).2)
        have ez := vertical_choices (show z.2 = p.2 from hz)
          (show p ∈ circle x z from (mem_filter.mp hb).2)
        by_cases h : y = p
        · have hz' : z = p := of_decide_eq_true (he.symm.trans (decide_eq_true h))
          rw [h,hz']
        · have hz' : z ≠ p := fun he' => h (of_decide_eq_true (he.trans (decide_eq_true he')))
          rw [ey.resolve_left h,ez.resolve_left hz']
    simpa using h
  have hA : ((circlePairs S p).filter (fun a => ¬v a)).card ≤
      (PlaneST.incidences S L).card := by
    apply card_le_card_of_injOn (fun a : Point × Point => (a.1,bisector p a.2))
    · intro a ha
      obtain ⟨ha,hy⟩ := mem_filter.mp ha
      obtain ⟨ha,hc⟩ := mem_filter.mp ha
      obtain ⟨hx,ha⟩ := mem_product.mp ha
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_image_of_mem _ ha⟩,
        (bisector_iff hy _).mpr hc⟩
    · rintro ⟨x,y⟩ ha ⟨w,z⟩ hb he
      simp only [Prod.mk.injEq] at he
      exact Prod.ext he.1 (bisector_inj (mem_filter.mp ha).2 (mem_filter.mp hb).2 he.2)
  have hs := (Nat.mul_le_mul_left (q^2) hA).trans (PlaneST.szemeredi_trotter S L hq)
  have hl : L.card ≤ S.card := card_image_le
  have h1 := Nat.mul_le_mul_left (q^2) hl
  have h2 : L.card^2 ≤ S.card^2 := Nat.pow_le_pow_left hl _
  rw [← card_filter_add_card_filter_not (s := circlePairs S p) v,mul_add]
  have hv := Nat.mul_le_mul_left (q^2) hV
  rw [show 3*q^2*S.card = q^2*(S.card*2)+q^2*S.card by ring]
  omega
end
end RandomConstruction

namespace RandomConstruction
noncomputable section
open scoped Classical
open RulerCompass Finset

def circleCap (D : Diagram) (q : ℕ) :=
  (3*q^2*(marked D).ncard + 3*q^3*(marked D).ncard + (marked D).ncard^2)/(q^2)

def richCap (D : Diagram) (q : ℕ) :=
  ((2*q^2*(marked D).ncard + (marked D).ncard^2)*(2+2*D.ncard)^2)/(3*q^3)

def circChoices (D : Diagram) (p : Point) :=
  {a ∈ choices D | p ∈ circle a.1 a.2 ∨ p ∈ circle a.2 a.1}

lemma Reach.circle_bound {D : Diagram} (hD : Reach D) (p : Point) {q : ℕ} (hq : 0 < q) :
    SizeLE (circChoices D p) (2*circleCap D q) := by
  let S := hD.marked_bound.1.toFinset
  let C : Set (Point × Point) := ↑(circlePairs S p)
  have hc : SizeLE C (circleCap D q) := by
    refine ⟨Finset.finite_toSet _,?_⟩
    unfold C circleCap
    rw [Set.ncard_coe_finset,Set.ncard_eq_toFinset_card _ hD.marked_bound.1]
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr
      (by rw [mul_comm]; exact circle_count S p hq)
  have ht : SizeLE (Prod.swap '' C) (circleCap D q) :=
    ⟨hc.1.image _,(Set.ncard_image_le hc.1).trans hc.2⟩
  rw [two_mul]
  apply (hc.union ht).sub
  rintro a ⟨ha,h | h⟩
  · exact Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨hD.marked_bound.1.mem_toFinset.mpr ha.1,
      hD.marked_bound.1.mem_toFinset.mpr ha.2.1⟩,h⟩)
  · exact Or.inr ⟨a.swap,mem_filter.mpr ⟨mem_product.mpr ⟨hD.marked_bound.1.mem_toFinset.mpr ha.2.1,
      hD.marked_bound.1.mem_toFinset.mpr ha.1⟩,h⟩,rfl⟩

lemma Reach.target_bound {D : Diagram} (hD : Reach D) {p : Point} (hp : p ∉ marked D)
    (hr : rail ∈ D) {q : ℕ} (hq : 0 < q) :
    {a ∈ choices D | p ∈ marked (nextD D a)}.ncard ≤ (radial p D).ncard + 2*circleCap D q := by
  have hf : SizeLE (radial p D) (radial p D).ncard := ⟨hD.finite_choices.sep _,le_rfl⟩
  refine ((hf.union (hD.circle_bound p hq)).sub ?_).2
  rintro a ⟨ha,hm⟩
  have aux : ∀ c ∈ nextD D a, p ∈ c → c ∈ D ∨ a ∈ radial p D ∪ circChoices D p := by
    rintro c (hc | hc) h
    · exact Or.inl hc
    simp only [draw,Set.mem_insert_iff,Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl
    · by_cases he : line a.1 a.2 = rail
      · exact Or.inl (he.symm ▸ hr)
      · exact Or.inr (Or.inl ⟨ha,h,he⟩)
    · exact Or.inr (Or.inr ⟨ha,Or.inl h⟩)
    · exact Or.inr (Or.inr ⟨ha,Or.inr h⟩)
  rcases hm with hm | ⟨c,hc,d,hd,hne,hm,hn⟩
  · exact (hp (Or.inl hm)).elim
  by_contra he
  exact hp (Or.inr ⟨c,(aux c hc hm).resolve_right he,d,(aux d hd hn).resolve_right he,hne,hm,hn⟩)

def richChoices (D : Diagram) (q : ℕ) :=
  {a ∈ choices D | 6*q ≤ (marked D ∩ line a.1 a.2).ncard}

lemma Reach.rich_cap {D : Diagram} (hD : Reach D) {q : ℕ} (hq : 0 < q) :
    SizeLE (richChoices D q) (richCap D q) :=
  ⟨hD.finite_choices.sep _, (Nat.le_div_iff_mul_le (by positivity)).mpr
    (by rw [mul_comm]; exact hD.rich_bound hq)⟩

def contacts (H T : Curve) (a : Point × Point) :=
  {p ∈ T | line a.1 a.2 ≠ H ∧ ∃ c ∈ draw a, p ∈ c}

lemma Reach.thin_cap {D : Diagram} (hD : Reach D) {p : Point} (hp : p ∉ marked D) (q : ℕ) :
    SizeLE {a ∈ choices D | p ∈ line a.1 a.2 ∧ a ∉ richChoices D q}
      ((marked D).ncard*(6*q)) := by
  let f := fun x : Point => {y ∈ marked D | p ∈ line x y ∧ (x,y) ∉ richChoices D q ∧ x ≠ y}
  have h : ∀ x ∈ marked D, SizeLE (f x) (6*q) := by
    intro x hx
    by_cases hf : (f x).Nonempty
    · obtain ⟨y,hy,hp',hr,hxy⟩ := hf
      have hxp : x ≠ p := fun h => hp (h ▸ hx)
      have hline : ∀ z ∈ f x, line x z = line x p :=
        fun z hz => line_unique hz.2.2.2 hxp (by simp [line]) hz.2.1
      have hb : (marked D ∩ line x y).ncard < 6*q :=
        lt_of_not_ge (fun he => hr ⟨⟨hx,hy,hxy⟩,he⟩)
      have hs : SizeLE (marked D ∩ line x y) (6*q) :=
        ⟨(hD.on_line hxy).1,hb.le⟩
      refine hs.sub ?_
      intro z hz
      refine ⟨hz.1,?_⟩
      rw [hline y ⟨hy,hp',hr,hxy⟩,← hline z hz]
      simp [line,mul_comm]
    · rw [Set.not_nonempty_iff_eq_empty.mp hf]; simp [SizeLE]
  have hs : SizeLE (marked D) (marked D).ncard := ⟨hD.marked_bound.1,le_rfl⟩
  have hk := hs.biUnion (fun x => (fun y => (x,y)) '' f x) (n := 6*q)
    (fun x hx => ⟨(h x hx).1.image _,(Set.ncard_image_le (h x hx).1).trans (h x hx).2⟩)
  apply hk.sub
  rintro ⟨x,y⟩ ⟨ha,hp',hr⟩
  exact Set.mem_biUnion ha.1 ⟨y,⟨ha.2.1,hp',hr,ha.2.2⟩,rfl⟩
end
end RandomConstruction

namespace RandomConstruction
noncomputable section
open scoped Classical
open RulerCompass Finset

private lemma contact_sum {α : Type} {A : Set α} (ha : A.Finite) (f : α → Prop) :
    (∑ a ∈ ha.toFinset, if f a then 1 else 0 : ℕ) = {a ∈ A | f a}.ncard := by
  rw [Finset.sum_boole, Nat.cast_id, Set.ncard_eq_toFinset_card _ (ha.sep f)]
  congr 1
  ext a
  simp

lemma Reach.contacts_bound {D : Diagram} (hD : Reach D) {H T : Curve}
    (hH : PlaneST.straight H) (hT : T.Finite) (hsub : T ⊆ H)
    (hdis : Disjoint T (marked D)) {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    (∑ a ∈ hD.finite_choices.toFinset, (contacts H T a).ncard) ≤
      richCap D q + T.ncard * ((marked D).ncard*(6*q)+2*circleCap D r) := by
  let f := fun (a : Point × Point) (p : Point) =>
    (p ∈ line a.1 a.2 ∧ a ∉ richChoices D q) ∨ a ∈ circChoices D p
  let g := fun a : Point × Point => 6*q ≤ (marked D ∩ line a.1 a.2).ncard
  have hl : ∀ a ∈ choices D, (contacts H T a).ncard ≤
      (if g a then 1 else 0) + {p ∈ T | f a p}.ncard := by
    intro a ha
    let B := {p ∈ T | line a.1 a.2 ≠ H ∧ p ∈ line a.1 a.2 ∧ g a}
    have hb : SizeLE B (if g a then 1 else 0) := by
      refine ⟨hT.sep _,?_⟩
      split
      · apply (Set.ncard_le_one (hT.sep _)).mpr
        rintro x ⟨hx,hn,hx',_⟩ y ⟨hy,_,hy',_⟩
        by_contra hxy
        obtain ⟨u,v,huv,rfl⟩ := hH
        exact hn ((line_unique ha.2.2 hxy hx' hy').trans
          (line_unique huv hxy (hsub hx) (hsub hy)).symm)
      · rename_i hn
        have he : B = ∅ := Set.eq_empty_of_forall_notMem (fun _ hx => hn hx.2.2.2)
        rw [he]; simp
    have hf : SizeLE {p ∈ T | f a p} {p ∈ T | f a p}.ncard := ⟨hT.sep _,le_rfl⟩
    refine ((hb.union hf).sub ?_).2
    rintro p ⟨hp,hn,c,hc,hpc⟩
    simp only [draw,Set.mem_insert_iff,Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl
    · by_cases hg : g a
      · exact Or.inl ⟨hp,hn,hpc,hg⟩
      · exact Or.inr ⟨hp,Or.inl ⟨hpc,fun h => hg h.2⟩⟩
    · exact Or.inr ⟨hp,Or.inr ⟨ha,Or.inl hpc⟩⟩
    · exact Or.inr ⟨hp,Or.inr ⟨ha,Or.inr hpc⟩⟩
  have hu : ∀ p ∈ T, {a ∈ choices D | f a p}.ncard ≤
      (marked D).ncard*(6*q)+2*circleCap D r := by
    intro p hp
    refine (((hD.thin_cap (Set.disjoint_left.mp hdis hp) q).union
      (hD.circle_bound p hr)).sub ?_).2
    rintro a ⟨ha,h | h⟩
    · exact Or.inl ⟨ha,h⟩
    · exact Or.inr h
  have h1 := Finset.sum_le_sum (s := hD.finite_choices.toFinset)
    (fun a ha => hl a (hD.finite_choices.mem_toFinset.mp ha))
  have h2 := Finset.sum_le_sum (s := hT.toFinset) (fun p hp => hu p (hT.mem_toFinset.mp hp))
  rw [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at h1
  have hg : (hD.finite_choices.toFinset.filter g).card ≤ richCap D q := by
    have he : hD.finite_choices.toFinset.filter g = (hD.rich_cap hq).1.toFinset := by
      ext a
      simp [g,richChoices]
    rw [he,← Set.ncard_eq_toFinset_card _ (hD.rich_cap hq).1]
    exact (hD.rich_cap hq).2
  rw [Finset.sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card _ hT] at h2
  refine h1.trans (Nat.add_le_add hg (le_trans ?_ h2))
  simp_rw [← contact_sum hT, ← contact_sum hD.finite_choices]
  exact (Finset.sum_comm).le
end
end RandomConstruction

namespace RandomConstruction
noncomputable section
open scoped Classical
open RulerCompass Finset

lemma target_est {s : ℕ} {D : Diagram} (h : Reach D) {p : Point} (_hp : p ∈ rail)
    (hr : rail ∈ D) (hn : p ∉ marked D) (hs : 0 < s)
    (hN : (marked D).ncard ≤ 10^9*s^20) :
    (∑ a ∈ h.finite_choices.toFinset, markedFlag p (nextD D a)) ≤
      pairs p D + 10^40*(s:ℝ)^29 := by
  have hb := h.target_bound hn hr (q := s^7) (by positivity)
  have hs' : 2*circleCap D (s^7) ≤ 10^40*s^29 := by
    have ha : circleCap D (s^7) ≤ 10^20*s^27 := circle_cap hs hN
    linarith [spow hs 27 29 (by decide)]
  have hh := hb.trans (Nat.add_le_add_left hs' _)
  rw [Set.ncard_eq_toFinset_card _ (h.finite_choices.sep _)] at hh
  unfold markedFlag
  rw [Finset.sum_boole,pairs,if_neg hn]
  have he : h.finite_choices.toFinset.filter (fun a => p ∈ marked (nextD D a)) =
      (h.finite_choices.sep (fun a => p ∈ marked (nextD D a))).toFinset := by
    ext a
    simp
  rw [he]
  exact_mod_cast hh
end
end RandomConstruction
namespace RandomConstruction
noncomputable section
open scoped Classical
open RulerCompass

-- Unordered intersections of the three strokes drawn in a single step.
def cut (c d : Curve) : Curve := if c = d then ∅ else c ∩ d

def internalCuts (a : Point × Point) : Curve :=
  cut (line a.1 a.2) (circle a.1 a.2) ∪
  cut (line a.1 a.2) (circle a.2 a.1) ∪
  cut (circle a.1 a.2) (circle a.2 a.1)

lemma internal_size {a : Point × Point} (ha : a.1 ≠ a.2) :
    SizeLE (internalCuts a) 6 := by
  have h : ∀ c ∈ draw a, ∀ d ∈ draw a, SizeLE (cut c d) 2 := by
    intro c hc d hd
    unfold cut
    split
    · simp [SizeLE]
    · exact stroke_inter (stroke_draw ha hc) (stroke_draw ha hd) (by assumption)
  have l : line a.1 a.2 ∈ draw a := by simp [draw]
  have x : circle a.1 a.2 ∈ draw a := by simp [draw]
  have y : circle a.2 a.1 ∈ draw a := by simp [draw]
  exact ((h _ l _ x).union (h _ l _ y)).union (h _ x _ y)

lemma internal_mem {a : Point × Point} {c d : Curve} {z : Point}
    (hc : c ∈ draw a) (hd : d ∈ draw a) (hne : c ≠ d) (hz : z ∈ c) (hz' : z ∈ d) :
    z ∈ internalCuts a := by
  have h : z ∈ cut c d := by rw [cut,if_neg hne]; exact ⟨hz,hz'⟩
  have h' : z ∈ cut d c := by rw [cut,if_neg hne.symm]; exact ⟨hz',hz⟩
  simp only [draw,Set.mem_insert_iff,Set.mem_singleton_iff] at hc hd
  unfold internalCuts
  simp only [Set.mem_union]
  rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> tauto

lemma new_source {D : Diagram} {a : Point × Point} {y : Point}
    (hy : y ∈ marked (nextD D a)) (hny : y ∉ marked D) :
    y ∈ internalCuts a ∨ (∃ d ∈ D, y ∈ d) ∧ (∃ c ∈ draw a, y ∈ c) := by
  rcases hy with h | ⟨c,hc,d,hd,hne,h,h'⟩
  · exact (hny (Or.inl h)).elim
  rcases hc with hc | hc <;> rcases hd with hd | hd
  · exact (hny (Or.inr ⟨c,hc,d,hd,hne,h,h'⟩)).elim
  · exact Or.inr ⟨⟨c,hc,h⟩,⟨d,hd,h'⟩⟩
  · exact Or.inr ⟨⟨d,hd,h'⟩,⟨c,hc,h⟩⟩
  · exact Or.inl (internal_mem hc hd hne h h')

def mixed (p : Point) (D : Diagram) (a : Point × Point) :=
  {b ∈ radial p (nextD D a) | b.1 ∈ marked D ∧ b.2 ∉ marked D}

lemma on_new_stroke {D : Diagram} {a : Point × Point} {y : Point}
    (hy : y ∈ marked (nextD D a)) (hny : y ∉ marked D) :
    ∃ c ∈ draw a, y ∈ c := by
  rcases hy with h | ⟨c,hc,d,hd,hne,h,h'⟩
  · exact (hny (Or.inl h)).elim
  rcases hc with hc | hc
  · rcases hd with hd | hd
    · exact (hny (Or.inr ⟨c,hc,d,hd,hne,h,h'⟩)).elim
    · exact ⟨d,hd,h'⟩
  · exact ⟨c,hc,h⟩

-- On a step missing p, a non-rail line through p cannot coincide with a new stroke.
-- Thus each new point has at most six new partners, even if the line is very rich.
lemma Reach.fresh_partners {D : Diagram} (hD : Reach D) {p : Point} {a : Point × Point}
    (ha : a ∈ choices D) (hp : p ∈ rail) (hr : rail ∈ D) (hn : p ∉ marked (nextD D a)) :
    SizeLE {b ∈ radial p (nextD D a) | b.1 ∉ marked D ∧ b.2 ∉ marked D}
      (6*(6*D.ncard+18)) := by
  let F := fun x : Point => ({x} : Set Point) ×ˢ crossingPts (line x p) (draw a)
  have h : ∀ x ∈ marked (nextD D a) \ marked D, SizeLE (F x) 6 := by
    intro x hx
    have hx' : x ≠ p := fun e => hn (e ▸ hx.1)
    have hl : IsStroke (line x p) := Or.inl ⟨x,p,hx',rfl⟩
    have hc : SizeLE (crossingPts (line x p) (draw a)) (3*2) := by
      apply SizeLE.biUnion (draw_size a)
      intro d hd
      split
      · simp [SizeLE]
      · exact stroke_inter hl (stroke_draw ha.2.2 hd) (by assumption)
    exact (SizeLE.single x).prod hc
  rw [mul_comm 6 (6*D.ncard+18)]
  refine ((hD.new_bound ha).biUnion F h).sub ?_
  rintro ⟨x,y⟩ ⟨⟨⟨hx,hy,hxy⟩,hl,hne⟩,hx',hy'⟩
  change p ∈ line x y at hl
  change line x y ≠ rail at hne
  have hxp : x ≠ p := fun h => hn (h ▸ (show x ∈ marked (nextD D a) from hx))
  have H : line x y = line x p := line_unique hxy hxp (by simp [line]) hl
  have hpy : y ∈ line x p := by rw [← H]; simp [line,mul_comm]
  obtain ⟨c,hc,hcy⟩ := on_new_stroke hy hy'
  have hnc : line x p ≠ c := by
    intro he
    have eq := H.trans he
    exact hn (Or.inr ⟨c,Or.inr hc,rail,Or.inl hr,fun e => hne (eq.trans e),eq ▸ hl,hp⟩)
  exact Set.mem_biUnion (show x ∈ marked (nextD D a) \ marked D from ⟨hx,hx'⟩)
    ⟨rfl,mem_crossingPts hc hnc hpy hcy⟩

lemma Reach.radial_split {D : Diagram} (hD : Reach D) (p : Point) {a : Point × Point}
    (ha : a ∈ choices D) (hpr : p ∈ rail) (hrd : rail ∈ D) (hnp : p ∉ marked (nextD D a)) :
    (radial p (nextD D a)).ncard ≤
      (radial p D).ncard + 6*(6*D.ncard+18) + 2*(mixed p D a).ncard := by
  have hf : (mixed p D a).Finite := ((hD.step ha).finite_choices.sep _).sep _
  have hm : SizeLE (mixed p D a) (mixed p D a).ncard := ⟨hf,le_rfl⟩
  have hs : SizeLE (Prod.swap '' mixed p D a) (mixed p D a).ncard :=
    ⟨hf.image _,Set.ncard_image_le hf⟩
  have hr : SizeLE (radial p D) (radial p D).ncard := ⟨hD.finite_choices.sep _,le_rfl⟩
  have hn := hD.fresh_partners ha hpr hrd hnp
  rw [two_mul]
  refine ((hr.union hn).union (hm.union hs) |>.sub ?_).2
  rintro ⟨x,y⟩ hb
  obtain ⟨⟨hx,hy,hxy⟩,hp,hl⟩ := hb
  by_cases h : x ∈ marked D
  · by_cases k : y ∈ marked D
    · exact Or.inl (Or.inl ⟨⟨h,k,hxy⟩,hp,hl⟩)
    · exact Or.inr (Or.inl ⟨⟨⟨hx,hy,hxy⟩,hp,hl⟩,h,k⟩)
  by_cases k : y ∈ marked D
  · have e : line y x = line x y := line_unique hxy.symm hxy
      (by simp [line,mul_comm]) (by simp [line])
    refine Or.inr (Or.inr ⟨(y,x),⟨⟨⟨hy,hx,hxy.symm⟩,?_,?_⟩,k,h⟩,rfl⟩)
    · change p ∈ line y x
      rw [e]; exact hp
    · change line y x ≠ rail
      rw [e]; exact hl
  · exact Or.inl (Or.inr ⟨⟨⟨hx,hy,hxy⟩,hp,hl⟩,h,k⟩)

-- A new point from two simultaneous strokes has at most O(|D|) old partners.
def internalPartners (p : Point) (D : Diagram) (a : Point × Point) :=
  ⋃ y ∈ internalCuts a \ {p}, (marked D ∩ line y p) ×ˢ ({y} : Set Point)

lemma Reach.internal_bound {D : Diagram} (hD : Reach D) (p : Point) {a : Point × Point}
    (ha : a ∈ choices D) :
    SizeLE (internalPartners p D a) (6*(2+2*(D.ncard+3))) := by
  have h : SizeLE (internalCuts a \ {p}) 6 := (internal_size ha.2.2).sub Set.sdiff_subset
  apply h.biUnion
  intro y hy
  exact ((hD.on_line (show y ≠ p from hy.2)).prod (SizeLE.single y)).weaken (by omega)
end
end RandomConstruction

namespace RandomConstruction
noncomputable section
open scoped Classical
open RulerCompass

-- Candidate intersections on the line through an old point and the omitted target.
def testPts (D : Diagram) (H : Curve) := crossingPts H D \ marked D

lemma test_sub (D : Diagram) (H : Curve) : testPts D H ⊆ H := by
  intro z hz
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hz.1
  obtain ⟨hc, hz'⟩ := Set.mem_iUnion.mp hc
  by_cases he : H = c
  · rw [if_pos he] at hz'
    exact hz'.elim
  · rw [if_neg he] at hz'
    exact hz'.1

lemma Reach.test_bound {D : Diagram} (hD : Reach D) {H : Curve} (hl : PlaneST.straight H) :
    SizeLE (testPts D H) (D.ncard * 2) :=
  (hD.crossings (Or.inl hl)).sub Set.sdiff_subset

def partners (D : Diagram) (p x : Point) (a : Point × Point) :=
  contacts (line x p) (testPts D (line x p)) a

lemma mixed_cover {D : Diagram} {a : Point × Point} {p : Point}
    (hp : p ∈ rail) (hr : rail ∈ D) (hn : p ∉ marked (nextD D a)) :
    mixed p D a ⊆ internalPartners p D a ∪
      ⋃ x ∈ marked D, ({x} : Set Point) ×ˢ partners D p x a := by
  rintro ⟨x,y⟩ ⟨⟨⟨hx,hy,hxy⟩,hl,hne⟩,hx',hy'⟩
  change x ≠ y at hxy
  change p ∈ line x y at hl
  change line x y ≠ rail at hne
  have hxp : x ≠ p := fun h => hn (h ▸ (show x ∈ marked (nextD D a) from hx))
  have hyp : y ≠ p := fun h => hn (h ▸ (show y ∈ marked (nextD D a) from hy))
  have H : line x y = line x p := line_unique hxy hxp (by simp [line]) hl
  have hpy : y ∈ line x p := by rw [← H]; simp [line,mul_comm]
  have mex : ∀ c ∈ nextD D a, c ≠ line x p := by
    intro c hc e
    have eq : c = line x y := e.trans H.symm
    exact hn (Or.inr ⟨c,hc,rail,Or.inl hr,fun he => hne (eq.symm.trans he),eq.symm ▸ hl,hp⟩)
  rcases new_source hy hy' with hint | ⟨⟨d,hd,hyd⟩,hc⟩
  · have H' := line_unique hxy hyp (by simp [line,mul_comm]) hl
    have hpx : x ∈ line y p := by rw [← H']; simp [line]
    exact Or.inl (Set.mem_biUnion (show y ∈ internalCuts a \ {p} from ⟨hint,hyp⟩)
      ⟨⟨hx',hpx⟩,rfl⟩)
  · have key := mem_crossingPts hd (mex d (Or.inl hd)).symm hpy hyd
    have hnew : line a.1 a.2 ∈ nextD D a := Or.inr (by simp [draw])
    exact Or.inr (Set.mem_biUnion (show x ∈ marked D from hx')
      ⟨rfl,⟨key,hy'⟩,mex _ hnew,hc⟩)

lemma Reach.mixed_bound {D : Diagram} (hD : Reach D) {a : Point × Point} (ha : a ∈ choices D)
    {p : Point} (hp : p ∈ rail) (hr : rail ∈ D) (hn : p ∉ marked (nextD D a)) :
    (mixed p D a).ncard ≤ 6*(2+2*(D.ncard+3)) +
      ∑ x ∈ hD.marked_bound.1.toFinset, (partners D p x a).ncard := by
  let F := fun x : Point => ({x} : Set Point) ×ˢ partners D p x a
  have hf : ∀ x ∈ marked D, (F x).Finite := by
    intro x hx
    have hx' : x ≠ p := fun e => hn (marked_mono Set.subset_union_left (e ▸ hx))
    have hm := hD.test_bound (H := line x p) ⟨x,p,hx',rfl⟩
    exact (Set.finite_singleton x).prod (hm.1.sep _)
  have hu : SizeLE (⋃ x ∈ marked D, F x)
      (∑ x ∈ hD.marked_bound.1.toFinset, (partners D p x a).ncard) := by
    refine ⟨hD.marked_bound.1.biUnion hf,(hD.marked_bound.1.ncard_biUnion_le F).trans ?_⟩
    rw [finsum_mem_eq_finite_toFinset_sum _ hD.marked_bound.1]
    simp [F,Set.ncard_prod]
  exact (((hD.internal_bound p ha).union hu).sub (mixed_cover hp hr hn)).2
end
end RandomConstruction

namespace RandomConstruction
noncomputable section
open scoped Classical
open RulerCompass

def contactCap (D : Diagram) (q r : ℕ) :=
  richCap D q + D.ncard*2*((marked D).ncard*(6*q)+2*circleCap D r)

lemma Reach.partners_bound {D : Diagram} (hD : Reach D) {p : Point} (hn : p ∉ marked D)
    {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    (∑ a ∈ hD.finite_choices.toFinset, ∑ x ∈ hD.marked_bound.1.toFinset, (partners D p x a).ncard) ≤
      (marked D).ncard * contactCap D q r := by
  rw [Finset.sum_comm]
  have h : ∀ x ∈ hD.marked_bound.1.toFinset,
      (∑ a ∈ hD.finite_choices.toFinset, (partners D p x a).ncard) ≤ contactCap D q r := by
    intro x hx
    have he : x ≠ p := fun e => hn (e ▸ (hD.marked_bound.1.mem_toFinset.mp hx))
    have hl : PlaneST.straight (line x p) := ⟨x,p,he,rfl⟩
    have ht := hD.test_bound hl
    have hd : Disjoint (testPts D (line x p)) (marked D) :=
      Set.disjoint_left.mpr fun _ hz => hz.2
    exact (hD.contacts_bound hl ht.1 (test_sub D _) hd hq hr).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht.2) _)
  have key := Finset.sum_le_sum h
  rw [Finset.sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card _ hD.marked_bound.1] at key
  exact key

lemma Reach.radial_bound {D : Diagram} (hD : Reach D) {p : Point} (hp : p ∈ rail)
    (hr : rail ∈ D) (hn : p ∉ marked D) {q r : ℕ} (hq : 0 < q) (hr' : 0 < r) :
    (∑ a ∈ hD.finite_choices.toFinset,
      if p ∈ marked (nextD D a) then 0 else (radial p (nextD D a)).ncard) ≤
      (choices D).ncard * ((radial p D).ncard + 6*(6*D.ncard+18) + 12*(2+2*(D.ncard+3))) +
      2*(marked D).ncard * contactCap D q r := by
  let B := (radial p D).ncard + 6*(6*D.ncard+18) + 12*(2+2*(D.ncard+3))
  have h : ∀ a ∈ hD.finite_choices.toFinset,
      (if p ∈ marked (nextD D a) then 0 else (radial p (nextD D a)).ncard) ≤
      B + 2 * ∑ x ∈ hD.marked_bound.1.toFinset, (partners D p x a).ncard := by
    intro a ha
    split
    · exact Nat.zero_le _
    · rename_i hm
      have ha' := hD.finite_choices.mem_toFinset.mp ha
      have hs := hD.radial_split p ha' hp hr hm
      have ht := hD.mixed_bound ha' hp hr hm
      unfold B
      omega
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ hD.finite_choices,← Finset.mul_sum] at hs
  rw [mul_assoc 2 (marked D).ncard]
  exact hs.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left 2 (hD.partners_bound hn hq hr')))
end
end RandomConstruction

namespace RandomConstruction
noncomputable section
open RulerCompass
open scoped Classical

lemma count_pred {α : Type} {A : Set α} (h : A.Finite) (r : α → Prop) :
    (∑ a ∈ h.toFinset, if r a then 1 else 0 : ℕ) = {a ∈ A | r a}.ncard := by
  rw [Finset.sum_boole, Nat.cast_id, Set.ncard_eq_toFinset_card _ (h.sep r)]
  congr 1
  ext a
  simp

lemma relation_bound {α β : Type} {A : Set α} {B : Set β}
    (ha : A.Finite) (hb : B.Finite) (r : α → β → Prop) {m k n : ℕ}
    (hl : ∀ a ∈ A, m ≤ k * {b ∈ B | r a b}.ncard)
    (hu : ∀ b ∈ B, {a ∈ A | r a b}.ncard ≤ n) :
    A.ncard*m ≤ k*(B.ncard*n) := by
  have l := Finset.sum_le_sum (s := ha.toFinset) (fun a h => hl a (ha.mem_toFinset.mp h))
  have u := Finset.sum_le_sum (s := hb.toFinset) (fun b h => hu b (hb.mem_toFinset.mp h))
  rw [Finset.sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card _ ha,
    ← Finset.mul_sum] at l
  rw [Finset.sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card _ hb] at u
  refine l.trans (Nat.mul_le_mul_left _ (le_trans ?_ u))
  simp_rw [← count_pred hb, ← count_pred ha]
  exact (Finset.sum_comm).le

def oldLines (D : Diagram) : Diagram :=
  {c ∈ D | ∃ p q : Point, p ≠ q ∧ c = line p q}

def atPoint (D : Diagram) (p : Point) : Diagram := {c ∈ oldLines D | p ∈ c}

lemma Reach.old_finite {D} (h : Reach D) : (oldLines D).Finite := h.finiteD.sep _

lemma Reach.at_finite {D} (h : Reach D) (p : Point) : (atPoint D p).Finite :=
  h.old_finite.sep _

def crowded (D : Diagram) (s : ℕ) : Set (Point × Curve) :=
  {x | x.1 ∈ marked D ∧ x.2 ∈ atPoint D x.1 ∧ s < (atPoint D x.1).ncard}

lemma Reach.crowded_finite {D} (h : Reach D) (s : ℕ) : (crowded D s).Finite :=
  (h.marked_bound.1.prod h.finiteD).subset fun _ hx => ⟨hx.1, hx.2.1.1.1⟩

lemma Reach.crowded_bound {D} (h : Reach D) (s : ℕ) :
    s*(crowded D s).ncard ≤ D.ncard^2 := by
  let r := fun (x : Point × Curve) (y : Curve × Curve) =>
    y.1 = x.2 ∧ y.2 ∈ atPoint D x.1 ∧ y.2 ≠ x.2
  rw [mul_comm, sq, ← Set.ncard_prod]
  have hle : (crowded D s).ncard*s ≤ 1*((D ×ˢ D).ncard*1) := by
    apply relation_bound (h.crowded_finite s) (h.finiteD.prod h.finiteD) r
    · intro x hx
      rw [one_mul]
      have lo : s ≤ (atPoint D x.1 \ {x.2}).ncard := by
        rw [Set.ncard_sdiff_singleton_of_mem hx.2.1]
        have := hx.2.2
        omega
      refine lo.trans (Set.ncard_le_ncard_of_injOn (fun c => (x.2,c)) ?_ ?_
        ((h.finiteD.prod h.finiteD).sep _))
      · intro c hc
        exact ⟨⟨hx.2.1.1.1,hc.1.1.1⟩,rfl,hc.1,hc.2⟩
      · intro c hc d hd he
        exact (Prod.mk.inj he).2
    · intro y hy
      apply (Set.ncard_le_one ((h.crowded_finite s).sep _)).mpr
      rintro x ⟨hx,hx'⟩ z ⟨hz,hz'⟩
      have he : x.2 = z.2 := hx'.1.symm.trans hz'.1
      refine Prod.ext ?_ he
      by_contra hn
      obtain ⟨p,q,hpq,hc⟩ := hx.2.1.1.2
      obtain ⟨u,v,huv,hd⟩ := hx'.2.1.1.2
      have h1 : x.2 = line x.1 z.1 :=
        hc.trans (line_unique hpq hn (hc ▸ hx.2.1.2)
          ((he.symm.trans hc) ▸ hz.2.1.2))
      have h2 : y.2 = line x.1 z.1 :=
        hd.trans (line_unique huv hn (hd ▸ hx'.2.1.2) (hd ▸ hz'.2.1.2))
      exact hx'.2.2 (h2.trans h1.symm)
  simpa using hle

-- None counts disjoint old lines. A point label counts an incidence
-- at which more than s old lines meet.
def lossIndex (D : Diagram) (s : ℕ) : Set (Option Point × Curve) :=
  ((fun c => (none,c)) '' oldLines D) ∪
    ((fun x => (some x.1,x.2)) '' crowded D s)

def loses (a : Point × Point) (i : Option Point × Curve) : Prop :=
  match i.1 with
  | none => ¬ (i.2 ∩ line a.1 a.2).Nonempty
  | some p => p ∈ line a.1 a.2

lemma Reach.loss_size {D} (h : Reach D) (s : ℕ) :
    SizeLE (lossIndex D s) (D.ncard + (crowded D s).ncard) := by
  have h1 : SizeLE ((fun c => ((none : Option Point),c)) '' oldLines D) D.ncard :=
    ⟨h.old_finite.image _,(Set.ncard_image_le h.old_finite).trans
      (Set.ncard_le_ncard (fun c hc => hc.1) h.finiteD)⟩
  exact h1.union ⟨(h.crowded_finite s).image _, Set.ncard_image_le (h.crowded_finite s)⟩

lemma Reach.loss_degree {D} (h : Reach D) {s : ℕ} {i} (hi : i ∈ lossIndex D s) :
    {a ∈ choices D | loses a i}.ncard ≤ (marked D).ncard * (3+2*D.ncard) := by
  rcases hi with ⟨c,hc,rfl⟩ | ⟨x,hx,rfl⟩
  · obtain ⟨p,q,hpq,rfl⟩ := hc.2
    refine (Set.ncard_le_ncard ?_ (h.finite_choices.sep _)).trans
      ((h.parallel_bound hpq).trans (Nat.mul_le_mul_left _ (by omega)))
    rintro a ⟨ha,hz⟩
    exact ⟨ha,Classical.byContradiction fun hn => hz (inter_of_not_parallel hn)⟩
  · exact h.through_bound x.1

def illuminated (D : Diagram) (a : Point × Point) : Diagram :=
  {c ∈ oldLines D | ∃ x ∈ marked (nextD D a) \ marked D, x ∈ c}

lemma Reach.illuminated_bound {D} (h : Reach D) {a} (ha : a ∈ choices D) :
    SizeLE (illuminated D a) ((marked (nextD D a) \ marked D).ncard) := by
  have ex : ∀ c ∈ illuminated D a, ∃ x ∈ marked (nextD D a) \ marked D, x ∈ c :=
    fun _ hc => hc.2
  choose! f hf hf' using ex
  refine ⟨h.old_finite.sep _,Set.ncard_le_ncard_of_injOn f hf ?_
    (Reach.step h ha).marked_bound.1.sdiff⟩
  intro c hc d hd he
  by_contra hne
  exact (hf c hc).2 (Or.inr ⟨c,hc.1.1,d,hd.1.1,hne,hf' c hc,he.symm ▸ hf' d hd⟩)

lemma Reach.grows_line {D} (h : Reach D) {a} (ha : a ∈ choices D)
    (hn : line a.1 a.2 ∉ D) : lineCount D < lineCount (nextD D a) := by
  apply Set.ncard_lt_ncard _ (Reach.step h ha).old_finite
  refine ⟨fun c hc => ⟨Or.inl hc.1,hc.2⟩,fun he => hn ?_⟩
  exact (he (show line a.1 a.2 ∈ oldLines (nextD D a) from
    ⟨Or.inr (by simp [draw]),a.1,a.2,ha.2.2,rfl⟩)).1

lemma Reach.loss_cover {D} (h : Reach D) {a} (ha : a ∈ choices D)
    (hn : line a.1 a.2 ∉ D) {s : ℕ} (hr : (marked D ∩ line a.1 a.2).ncard < 6*s^8) :
    lineCount D ≤ (marked (nextD D a) \ marked D).ncard + 6*s^9 +
      {i ∈ lossIndex D s | loses a i}.ncard := by
  let S := marked D ∩ line a.1 a.2
  let P := {p ∈ S | (atPoint D p).ncard ≤ s}
  let K := {i ∈ lossIndex D s | loses a i}
  have hs : SizeLE S (6*s^8) := ⟨(h.on_line ha.2.2).1,hr.le⟩
  have hp : SizeLE P (6*s^8) := hs.sub (fun _ hx => hx.1)
  have hl := hp.biUnion (atPoint D) (fun p ph => show SizeLE _ s from
    ⟨h.at_finite p,ph.2⟩)
  rw [show 6*s^8*s = 6*s^9 by ring] at hl
  have hk : K.Finite := (h.loss_size s).1.sep _
  have hi : SizeLE (Prod.snd '' K) K.ncard :=
    ⟨hk.image _,Set.ncard_image_le hk⟩
  change (oldLines D).ncard ≤ _
  refine ((((h.illuminated_bound ha).union hl).union hi).sub ?_).2
  intro c hc
  by_cases hx : (c ∩ line a.1 a.2).Nonempty
  · obtain ⟨p,hpc,hpl⟩ := hx
    by_cases hm : p ∈ marked D
    · by_cases ht : (atPoint D p).ncard ≤ s
      · exact Or.inl (Or.inr (Set.mem_biUnion (show p ∈ P from ⟨⟨hm,hpl⟩,ht⟩)
          ⟨hc,hpc⟩))
      · refine Or.inr ⟨(some p,c),⟨Or.inr ?_,hpl⟩,rfl⟩
        exact ⟨(p,c),⟨hm,⟨hc,hpc⟩,lt_of_not_ge ht⟩,rfl⟩
    · have hne : c ≠ line a.1 a.2 := fun e => hn (e ▸ hc.1)
      have hx' : p ∈ marked (nextD D a) := Or.inr ⟨c,Or.inl hc.1,
        line a.1 a.2,Or.inr (by simp [draw]),hne,hpc,hpl⟩
      exact Or.inl (Or.inl ⟨hc,p,⟨hx',hm⟩,hpc⟩)
  · exact Or.inr ⟨(none,c),⟨Or.inl ⟨c,hc,rfl⟩,hx⟩,rfl⟩

lemma Reach.slow_loss {D} (h : Reach D) {s t : ℕ} (ht : 48*s^9 ≤ t)
    {a} (ha : a ∈ choices D) (hb : slow D t a) (hn : line a.1 a.2 ∉ D)
    (hr : (marked D ∩ line a.1 a.2).ncard < 6*s^8) :
    t ≤ 8 * {i ∈ lossIndex D s | loses a i}.ncard := by
  have hx := hb.resolve_left (h.grows_line ha hn).not_ge
  have hu := h.loss_cover ha hn hr
  rw [Set.ncard_sdiff (marked_mono (show D ⊆ nextD D a from Set.subset_union_left)) h.marked_bound.1] at hu
  omega

lemma Reach.slow_bound {D : Diagram} (h : Reach D) {s t : ℕ} (hs : 0 < s)
    (ht : 48*s^9 ≤ t) :
    {a ∈ choices D | slow D t a}.ncard ≤
      D.ncard*(2+2*D.ncard)^2 +
      ((2*(s^8)^2*(marked D).ncard + (marked D).ncard^2)*(2+2*D.ncard)^2)/(3*(s^8)^3) +
      (8*((s*D.ncard+D.ncard^2)*((marked D).ncard*(3+2*D.ncard))))/(s*t) := by
  let A := {a ∈ choices D | slow D t a ∧ line a.1 a.2 ∉ D ∧
    (marked D ∩ line a.1 a.2).ncard < 6*s^8}
  have hA : A.Finite := h.finite_choices.sep _
  have hB := h.loss_size s
  have hC : s*(lossIndex D s).ncard ≤ s*D.ncard + D.ncard^2 := by
    have e := Nat.mul_le_mul_left s hB.2
    rw [mul_add] at e
    exact e.trans (Nat.add_le_add_left (h.crowded_bound s) _)
  have hX : A.ncard*t ≤ 8*((lossIndex D s).ncard*((marked D).ncard*(3+2*D.ncard))) := by
    apply relation_bound hA hB.1 loses
    · rintro a ⟨ha,hb,hn,hr⟩
      exact h.slow_loss ht ha hb hn hr
    · intro i hi
      refine (Set.ncard_le_ncard ?_ (h.finite_choices.sep _)).trans (h.loss_degree hi)
      exact fun _ ha => ⟨ha.1.1,ha.2⟩
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hx : A.ncard ≤
      (8*((s*D.ncard+D.ncard^2)*((marked D).ncard*(3+2*D.ncard))))/(s*t) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have e := Nat.mul_le_mul_left s hX
    have e' := Nat.mul_le_mul_left 8
      (Nat.mul_le_mul_right ((marked D).ncard*(3+2*D.ncard)) hC)
    linarith only [e,e']
  have hy := (Nat.le_div_iff_mul_le (by positivity : 0 < 3*(s^8)^3)).mpr
    ((mul_comm _ _).le.trans (h.rich_bound (q := s^8) (by positivity)))
  have hr := (show SizeLE {a ∈ choices D | line a.1 a.2 ∈ D} _ from
    ⟨h.finite_choices.sep _, h.repeat_bound⟩)
  have hu := (hr.union ⟨h.finite_choices.sep _,hy⟩).union ⟨hA,hx⟩
  refine (hu.sub ?_).2
  rintro a ⟨ha,hb⟩
  by_cases he : line a.1 a.2 ∈ D
  · exact Or.inl (Or.inl ⟨ha,he⟩)
  by_cases hz : 6*s^8 ≤ (marked D ∩ line a.1 a.2).ncard
  · exact Or.inl (Or.inr ⟨ha,hz⟩)
  exact Or.inr ⟨ha,hb,he,lt_of_not_ge hz⟩

end
end RandomConstruction
namespace RandomConstruction
noncomputable section
open scoped Classical
open RulerCompass Finset

lemma slow_est {s t x : ℕ} {D : Diagram} (h : Reach D)
    (hs : 100 ≤ s) (hN : (marked D).ncard ≤ 10^9*s^20)
    (hd : D.ncard ≤ 20000*s^10) (ht : s^10 ≤ t) :
    (∑ a ∈ h.finite_choices.toFinset, (up t D x a : ℝ)) ≤
      (choices D).ncard * (x:ℝ) + 10^40*(s:ℝ)^39 := by
  have hp : 0 < s := by omega
  have ht' : 48*s^9 ≤ t := by
    exact le_trans (Nat.mul_le_mul_right (s^9) (show 48 ≤ s by omega))
      (by rw [← pow_succ']; exact ht)
  have hb := h.slow_bound hp ht'
  have hc := rich_cap hp hd hN
  have hm : 3+2*D.ncard ≤ 50000*s^10 := by linarith [spow hp 0 10 (by decide)]
  have h1 : D.ncard*(2+2*D.ncard)^2 ≤ 10^20*s^30 := by
    calc
      _ ≤ (20000*s^10)*(50000*s^10)^2 := by gcongr; omega
      _ ≤ _ := by linarith [Nat.zero_le (s^30)]
  have h2 : (8*((s*D.ncard+D.ncard^2)*((marked D).ncard*(3+2*D.ncard))))/(s*t) ≤
      10^30*s^39 := by
    apply Nat.div_le_of_le_mul
    calc
      _ ≤ 8*((s*(20000*s^10)+(20000*s^10)^2)*((10^9*s^20)*(50000*s^10))) := by gcongr
      _ ≤ s*s^10*(10^30*s^39) := by linarith [Nat.zero_le (s^50),spow hp 41 50 (by decide)]
      _ ≤ _ := by gcongr
  have h3 : {a ∈ choices D | slow D t a}.ncard ≤ 10^40*s^39 := by
    linarith only [Nat.zero_le (s^39),hb,h1,h2,hc,spow hp 30 39 (by decide),spow hp 36 39 (by decide)]
  have h4 : (∑ a ∈ h.finite_choices.toFinset, up t D x a) ≤
      (choices D).ncard*x + 10^40*s^39 := by
    unfold up
    rw [Finset.sum_add_distrib, Finset.sum_const,smul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ h.finite_choices,count_pred h.finite_choices (slow D t)]
    exact Nat.add_le_add_left h3 _
  exact_mod_cast h4
end
end RandomConstruction
namespace RandomConstruction
noncomputable section
open scoped Classical
open RulerCompass Finset

lemma radial_est {s : ℕ} {D : Diagram} (h : Reach D)
    {p : Point} (hp : p ∈ rail) (hr : rail ∈ D) (hn : p ∉ marked D)
    (hs : 0 < s) (hN : (marked D).ncard ≤ 10^9*s^20)
    (hd : D.ncard ≤ 20000*s^10) :
    (∑ a ∈ h.finite_choices.toFinset, pairs p (nextD D a)) ≤
      (choices D).ncard * pairs p D + 10^50 * (s:ℝ)^59 := by
  have h1 : richCap D (s^8) ≤ 10^30*s^36 := rich_cap hs hd hN
  have h2 : circleCap D (s^7) ≤ 10^20*s^27 := circle_cap hs hN
  have hm : (choices D).ncard ≤ (10^9*s^20)^2 := by
    rw [h.choices_card, sq]
    exact Nat.mul_le_mul hN ((Nat.sub_le _ _).trans hN)
  have hc : contactCap D (s^8) (s^7) ≤ 10^32*s^38 := by
    unfold contactCap
    calc
      _ ≤ 10^30*s^36 + (20000*s^10)*2*((10^9*s^20)*(6*s^8) + 2*(10^20*s^27)) := by gcongr
      _ ≤ _ := by linarith only [Nat.zero_le (s^38),spow hs 36 38 (by decide),spow hs 37 38 (by decide)]
  have ha := h.radial_bound hp hr hn (pow_pos hs 8) (pow_pos hs 7)
  have hb : (choices D).ncard*(6*(6*D.ncard+18) + 12*(2+2*(D.ncard+3))) +
      2*(marked D).ncard * contactCap D (s^8) (s^7) ≤ 10^50*s^59 := by
    calc
      _ ≤ (10^9*s^20)^2*(6*(6*(20000*s^10)+18) + 12*(2+2*((20000*s^10)+3))) +
          2*(10^9*s^20)*(10^32*s^38) := by gcongr
      _ ≤ _ := by linarith only [Nat.zero_le (s^59),spow hs 40 59 (by decide),
                    spow hs 50 59 (by decide),spow hs 58 59 (by decide)]
  have hx : (∑ a ∈ h.finite_choices.toFinset,
      if p ∈ marked (nextD D a) then 0 else (radial p (nextD D a)).ncard) ≤
      (choices D).ncard * (radial p D).ncard + 10^50*s^59 := by
    linarith only [ha,hb]
  have conv : ∀ E : Diagram, pairs p E = ((if p ∈ marked E then 0 else (radial p E).ncard : ℕ) : ℝ) := by
    intro E
    unfold pairs
    split <;> simp
  simp_rw [conv]
  rw [if_neg hn]
  exact_mod_cast hx
end
end RandomConstruction

namespace RandomConstruction
noncomputable section
open scoped Classical

def process (m : ℕ) (hm : 100^10 ≤ m) (k : ℕ) : Barrier (axis k) err ℕ where
  valid := Valid m
  cost := potential (axis k)
  update := up
  nonneg := fun _ _ _ _ => potential_nn ..
  safe := by
    intro t D x h hc
    exact (active (lt_of_lt_of_le (by omega) h.stage) hc).1
  closed := by
    intro t D x h hc a ha
    exact h.step (by omega) (active (lt_of_lt_of_le (by omega) h.stage) hc).2 ha
  drift := by
    intro t D x h hc hf
    have ht := hm.trans h.stage
    obtain ⟨hn,hx⟩ := active (by omega : 0 < t) hc
    obtain ⟨s,hs,hl,hu⟩ := get_scale t ht
    obtain ⟨hd,hN⟩ := scale_sizes h hs hu
    have hp : axis k ∈ rail := rfl
    have hs0 : 0 < s := by omega
    have hb := target_est h.reach hp h.base hn hs0 hN
    have hv := radial_est h.reach hp h.base hn hs0 hN hd
    have hw := slow_est (x := x) h.reach hs hN hd hl
    have hM : (t:ℝ)^4 ≤ 2048*((choices D).ncard : ℝ) := by
      exact_mod_cast denom_bound h hx (by omega)
    have H := combine_drift (s := s) (by exact_mod_cast (show 1 ≤ s by omega))
      (by exact_mod_cast hl) (by exact_mod_cast (show 2 ≤ t by omega))
      hM (err_large hs hu hl) (by positivity : 0 ≤ (x:ℝ)) (pairs_nn _ _) hb hw hv
    rw [← Set.ncard_eq_toFinset_card _ hf]
    simp only [potential, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.mul_sum, Nat.cast_add, Nat.cast_one]
    rw [show markedFlag (axis k) D = 0 by simp [markedFlag,hn], zero_add]
    exact H

end
end RandomConstruction

open RandomConstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406391.main) := by
  apply barrier_refutes err_sum err_nn
  refine eventually_atTop.2 ⟨100^10, ?_⟩
  intro m hm
  obtain ⟨D,hD,_,hd,hr,_,hf,hn⟩ := seed_exists m (by omega)
  obtain ⟨k,hk,he⟩ := seed_avoid hf
  refine ⟨k,D,process m hm k,hD,?_,?_⟩
  · change Valid m m D 0
    exact ⟨le_rfl,hD,hr,hd,hn,by omega,by rw [mul_zero,add_zero]; omega⟩
  · change potential (axis k) m D 0 = 0
    simp [potential,markedFlag,pairs,hk,he]
