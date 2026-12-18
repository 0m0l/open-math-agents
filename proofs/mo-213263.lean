import OMAStatements.S_mo_213263
import Mathlib
-- Credit: @pankajarm
namespace OMA.X210w8F

open OMA.S_mo_213263

lemma mem_inner (d i : Nat) (g : CyclicFacet d) :
    g ∈ (List.range (d + 2)).filterMap (fun j =>
      if h : i + 1 < j ∧ j + 1 < d + 2 then some (⟨i, j, h.1, h.2⟩ : CyclicFacet d) else none)
      ↔ g.i = i := by
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨j, _, hj⟩
    split_ifs at hj with h
    · cases hj; rfl
  · intro hg
    obtain ⟨gi, gj, h1, h2⟩ := g
    simp only at hg
    subst hg
    exact ⟨gj, by omega, by rw [dif_pos ⟨h1, h2⟩]⟩

lemma mem_all (d : Nat) (f : CyclicFacet d) : f ∈ allFacets d := by
  unfold allFacets
  rw [List.mem_flatMap]
  exact ⟨f.i, List.mem_range.2 (by have := f.hij; have := f.hj; omega), (mem_inner d f.i f).2 rfl⟩

lemma nodup_all (d : Nat) : (allFacets d).Nodup := by
  unfold allFacets
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro i _
    apply List.Nodup.filterMap _ List.nodup_range
    intro a a' b ha ha'
    split_ifs at ha ha' <;> simp_all
    rw [← ha] at ha'
    cases ha'
    rfl
  · apply List.Pairwise.imp _ List.nodup_range
    intro a b hab
    show List.Disjoint _ _
    rw [List.disjoint_left]
    intro g h1 h2
    rw [mem_inner] at h1 h2
    exact hab (h1.symm.trans h2)

lemma count_inner (d i : Nat) : ∀ n : Nat,
    ((List.range n).filterMap (fun j =>
      if h : i + 1 < j ∧ j + 1 < d + 2 then some (⟨i, j, h.1, h.2⟩ : CyclicFacet d) else none)).length
      = min n (d + 1) - min n (i + 2) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, List.length_append, ih]
    simp only [List.filterMap_cons, List.filterMap_nil]
    split_ifs with h
    · simp; omega
    · simp; omega

lemma sum_formula (d : Nat) : ∀ n : Nat,
    2 * ((List.range n).map (fun i => min (d + 2) (d + 1) - min (d + 2) (i + 2))).sum
      + (d - 1 - n) * (d - n) = (d - 1) * d := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have e : min (d + 2) (d + 1) - min (d + 2) (n + 2) = d - 1 - n := by omega
    rw [e]
    rcases Nat.lt_or_ge n (d - 1) with h | h
    · obtain ⟨m, hm⟩ : ∃ m, d - 1 - n = m + 1 := ⟨d - 2 - n, by omega⟩
      have hm2 : d - n = m + 2 := by omega
      have hm3 : d - 1 - (n + 1) = m := by omega
      have hm4 : d - (n + 1) = m + 1 := by omega
      rw [hm] at ih ⊢
      rw [hm2] at ih
      rw [hm3, hm4]
      nlinarith [ih]
    · have h1 : d - 1 - n = 0 := by omega
      have h2 : d - 1 - (n + 1) = 0 := by omega
      rw [h1] at ih ⊢
      rw [h2]
      simpa using ih

lemma length_all (d : Nat) (_hd : 2 ≤ d) : (allFacets d).length = d * (d - 1) / 2 := by
  unfold allFacets
  rw [List.length_flatMap]
  simp only [count_inner]
  have := sum_formula d (d + 2)
  have h0 : (d - 1 - (d + 2)) * (d - (d + 2)) = 0 := by
    have : d - 1 - (d + 2) = 0 := by omega
    rw [this, zero_mul]
  rw [h0, add_zero] at this
  rw [mul_comm d (d - 1), ← this]
  omega

end OMA.X210w8F
namespace OMA.X210w8F

open OMA.S_mo_213263

lemma lsum_zero {α M : Type} [AddCommMonoid M] (l : List α) (g : α → M)
    (h : ∀ f ∈ l, g f = 0) : (l.map g).sum = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (by simp), ih (fun f hf => h f (by simp [hf])), add_zero]

lemma lsum_single {α M : Type} [AddCommMonoid M] (l : List α) (hl : l.Nodup) (F : α)
    (hF : F ∈ l) (g : α → M) (h : ∀ f ∈ l, f ≠ F → g f = 0) : (l.map g).sum = g F := by
  induction l with
  | nil => simp at hF
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [List.nodup_cons] at hl
    by_cases ha : a = F
    · subst ha
      rw [lsum_zero l g (fun f hf => h f (by simp [hf]) (fun e => hl.1 (e ▸ hf))), add_zero]
    · rw [h a (by simp) ha, zero_add]
      exact ih hl.2 (by simpa [Ne.symm ha] using hF) (fun f hf => h f (by simp [hf]))

lemma lsum_ite {α M : Type} [AddCommMonoid M] (l : List α) (hl : l.Nodup) (F : α)
    (hF : F ∈ l) (p : α → Prop) [DecidablePred p] (w : α → M) (hp : p F)
    (hu : ∀ f ∈ l, p f → f = F) : (l.map (fun f => if p f then w f else 0)).sum = w F := by
  rw [lsum_single l hl F hF _ (fun f hf hne => if_neg (fun h => hne (hu f hf h))), if_pos hp]

lemma cf_ext {d : Nat} (f g : CyclicFacet d) (h1 : f.i = g.i) (h2 : f.j = g.j) : f = g := by
  obtain ⟨_, _, _, _⟩ := f
  obtain ⟨_, _, _, _⟩ := g
  simp only at h1 h2
  subst h1 h2
  rfl

lemma face0_iff {d : Nat} (f : CyclicFacet d) (t : Tri2 d) :
    faceOf f ⟨0, by decide⟩ = t ↔ f.i + 1 = t.a ∧ f.j = t.b ∧ f.j + 1 = t.c := by
  obtain ⟨a, b, c, _, _, _⟩ := t
  simp [faceOf]

lemma face1_iff {d : Nat} (f : CyclicFacet d) (t : Tri2 d) :
    faceOf f ⟨1, by decide⟩ = t ↔ f.i = t.a ∧ f.j = t.b ∧ f.j + 1 = t.c := by
  obtain ⟨a, b, c, _, _, _⟩ := t
  simp [faceOf]

lemma face2_iff {d : Nat} (f : CyclicFacet d) (t : Tri2 d) :
    faceOf f ⟨2, by decide⟩ = t ↔ f.i = t.a ∧ f.i + 1 = t.b ∧ f.j + 1 = t.c := by
  obtain ⟨a, b, c, _, _, _⟩ := t
  simp [faceOf]

lemma face3_iff {d : Nat} (f : CyclicFacet d) (t : Tri2 d) :
    faceOf f ⟨3, by decide⟩ = t ↔ f.i = t.a ∧ f.i + 1 = t.b ∧ f.j = t.c := by
  obtain ⟨a, b, c, _, _, _⟩ := t
  simp [faceOf]

variable {M : Type} [AddCommMonoid M]

lemma tot0 (d : Nat) (t : Tri2 d) (w : CyclicFacet d → M) :
    ((allFacets d).map (fun f => if faceOf f ⟨0, by decide⟩ = t then w f else 0)).sum =
      if h : 1 ≤ t.a ∧ t.c = t.b + 1 then
        w ⟨t.a - 1, t.b, by have := t.hab; omega, by have := t.hc; omega⟩ else 0 := by
  split_ifs with h
  · refine lsum_ite _ (nodup_all d) _ (mem_all d _) _ w ((face0_iff _ _).2 ?_) ?_
    · refine ⟨?_, ?_, ?_⟩ <;> (try simp only) <;> omega
    · intro f _ he
      rw [face0_iff] at he
      exact cf_ext _ _ (by simp only; omega) (by simp only; omega)
  · apply lsum_zero
    intro f _
    rw [if_neg]
    intro he
    rw [face0_iff] at he
    exact h ⟨by omega, by omega⟩

lemma tot1 (d : Nat) (t : Tri2 d) (w : CyclicFacet d → M) :
    ((allFacets d).map (fun f => if faceOf f ⟨1, by decide⟩ = t then w f else 0)).sum =
      if h : t.a + 1 < t.b ∧ t.c = t.b + 1 then
        w ⟨t.a, t.b, h.1, by have := t.hc; omega⟩ else 0 := by
  split_ifs with h
  · refine lsum_ite _ (nodup_all d) _ (mem_all d _) _ w ((face1_iff _ _).2 ?_) ?_
    · refine ⟨?_, ?_, ?_⟩ <;> (try simp only) <;> omega
    · intro f _ he
      rw [face1_iff] at he
      exact cf_ext _ _ (by simp only; omega) (by simp only; omega)
  · apply lsum_zero
    intro f _
    rw [if_neg]
    intro he
    rw [face1_iff] at he
    have := f.hij
    exact h ⟨by omega, by omega⟩

lemma tot2 (d : Nat) (t : Tri2 d) (w : CyclicFacet d → M) :
    ((allFacets d).map (fun f => if faceOf f ⟨2, by decide⟩ = t then w f else 0)).sum =
      if h : t.b = t.a + 1 ∧ t.a + 2 < t.c then
        w ⟨t.a, t.c - 1, by omega, by have := t.hc; omega⟩ else 0 := by
  split_ifs with h
  · refine lsum_ite _ (nodup_all d) _ (mem_all d _) _ w ((face2_iff _ _).2 ?_) ?_
    · refine ⟨?_, ?_, ?_⟩ <;> (try simp only) <;> omega
    · intro f _ he
      rw [face2_iff] at he
      exact cf_ext _ _ (by simp only; omega) (by simp only; omega)
  · apply lsum_zero
    intro f _
    rw [if_neg]
    intro he
    rw [face2_iff] at he
    have := f.hij
    exact h ⟨by omega, by omega⟩

lemma tot3 (d : Nat) (t : Tri2 d) (w : CyclicFacet d → M) :
    ((allFacets d).map (fun f => if faceOf f ⟨3, by decide⟩ = t then w f else 0)).sum =
      if h : t.b = t.a + 1 ∧ t.c + 1 < d + 2 then
        w ⟨t.a, t.c, by have := t.hbc; omega, h.2⟩ else 0 := by
  split_ifs with h
  · refine lsum_ite _ (nodup_all d) _ (mem_all d _) _ w ((face3_iff _ _).2 ?_) ?_
    · refine ⟨?_, ?_, ?_⟩ <;> (try simp only) <;> omega
    · intro f _ he
      rw [face3_iff] at he
      exact cf_ext _ _ (by simp only; omega) (by simp only; omega)
  · apply lsum_zero
    intro f _
    rw [if_neg]
    intro he
    rw [face3_iff] at he
    have := f.hj
    exact h ⟨by omega, by omega⟩

end OMA.X210w8F
namespace OMA.X210w8F

open OMA.S_mo_213263

lemma lsum_add {α M : Type} [AddCommMonoid M] (l : List α) (g h : α → M) :
    (l.map (fun f => g f + h f)).sum = (l.map g).sum + (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; abel

lemma lsum_flatMap {α β : Type} (l : List α) (g : α → List β) (w : β → ℤ) :
    ((l.flatMap g).map w).sum = (l.map (fun a => ((g a).map w).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

lemma foldl_sum (l : List ℤ) : ∀ a : ℤ, l.foldl (· + ·) a = a + l.sum := by
  induction l with
  | nil => intro a; simp
  | cons b l ih => intro a; simp only [List.foldl_cons, ih, List.sum_cons]; ring

lemma inc_formula (d : Nat) (t : Tri2 d) :
    incidenceCount d t =
      ((allFacets d).map (fun f => if faceOf f ⟨0, by decide⟩ = t then 1 else 0)).sum +
      ((allFacets d).map (fun f => if faceOf f ⟨1, by decide⟩ = t then 1 else 0)).sum +
      ((allFacets d).map (fun f => if faceOf f ⟨2, by decide⟩ = t then 1 else 0)).sum +
      ((allFacets d).map (fun f => if faceOf f ⟨3, by decide⟩ = t then 1 else 0)).sum := by
  unfold incidenceCount
  rw [List.length_flatMap]
  rw [← lsum_add, ← lsum_add, ← lsum_add]
  congr 1
  apply List.map_congr_left
  intro f _
  simp only [signedFaces, List.filter_cons, List.filter_nil]
  split_ifs <;> simp_all

lemma bnd_formula (d : Nat) (c : CyclicFacet d → Int) (t : Tri2 d) :
    boundary3 d c t =
      ((allFacets d).map (fun f => if faceOf f ⟨0, by decide⟩ = t then c f else 0)).sum +
      ((allFacets d).map (fun f => if faceOf f ⟨1, by decide⟩ = t then -c f else 0)).sum +
      ((allFacets d).map (fun f => if faceOf f ⟨2, by decide⟩ = t then c f else 0)).sum +
      ((allFacets d).map (fun f => if faceOf f ⟨3, by decide⟩ = t then -c f else 0)).sum := by
  unfold boundary3
  rw [foldl_sum, zero_add]
  have : (allFacets d).flatMap (fun f => (signedFaces f).map fun p => if p.1 = t then p.2 * c f else 0)
      = ((allFacets d).flatMap (fun f => (signedFaces f).map fun p => if p.1 = t then p.2 * c f else 0)).map id := by
    simp
  rw [this, lsum_flatMap, ← lsum_add, ← lsum_add, ← lsum_add]
  congr 1
  apply List.map_congr_left
  intro f _
  simp only [signedFaces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [faceSign]
  split_ifs <;> simp

lemma inc_val (d : Nat) (t : Tri2 d) :
    incidenceCount d t =
      (if 1 ≤ t.a ∧ t.c = t.b + 1 then 1 else 0) + (if t.a + 1 < t.b ∧ t.c = t.b + 1 then 1 else 0) +
      (if t.b = t.a + 1 ∧ t.a + 2 < t.c then 1 else 0) +
      (if t.b = t.a + 1 ∧ t.c + 1 < d + 2 then 1 else 0) := by
  rw [inc_formula, tot0 d t (fun _ => 1), tot1 d t (fun _ => 1), tot2 d t (fun _ => 1),
    tot3 d t (fun _ => 1)]
  simp only [dite_eq_ite]

lemma inc_le (d : Nat) (t : Tri2 d) : incidenceCount d t ≤ 2 := by
  rw [inc_val]
  have := t.hab
  have := t.hbc
  split_ifs <;> omega

lemma bnd_const (d : Nat) (m : Int) (t : Tri2 d) (h : 2 ≤ incidenceCount d t) :
    boundary3 d (fun _ => m) t = 0 := by
  rw [inc_val] at h
  rw [bnd_formula, tot0 d t (fun _ => m), tot1 d t (fun _ => -m), tot2 d t (fun _ => m),
    tot3 d t (fun _ => -m)]
  simp only [dite_eq_ite]
  have := t.hab
  have := t.hbc
  split_ifs at h ⊢ <;> omega

end OMA.X210w8F
namespace OMA.X210w8F

open OMA.S_mo_213263

lemma stepj (d : Nat) (c : CyclicFacet d → Int) (hc : IsRel3Cycle d c) (i j : Nat)
    (h1 : i + 1 < j) (h2 : j + 2 < d + 2) :
    c ⟨i, j, h1, by omega⟩ = c ⟨i, j + 1, by omega, by omega⟩ := by
  have hb := hc ⟨i, i + 1, j + 1, by omega, by omega, by omega⟩ (by
    rw [inc_val]; dsimp only; split_ifs <;> omega)
  rw [bnd_formula, tot0 d _ c, tot1 d _ (fun f => -c f), tot2 d _ c, tot3 d _ (fun f => -c f)]
    at hb
  dsimp only at hb
  split_ifs at hb <;> try omega
  simp only [Nat.add_sub_cancel] at hb
  linarith

lemma stepi (d : Nat) (c : CyclicFacet d → Int) (hc : IsRel3Cycle d c) (i j : Nat)
    (h1 : i + 2 < j) (h2 : j + 1 < d + 2) :
    c ⟨i, j, by omega, h2⟩ = c ⟨i + 1, j, h1, h2⟩ := by
  have hb := hc ⟨i + 1, j, j + 1, by omega, by omega, by omega⟩ (by
    rw [inc_val]; dsimp only; split_ifs <;> omega)
  rw [bnd_formula, tot0 d _ c, tot1 d _ (fun f => -c f), tot2 d _ c, tot3 d _ (fun f => -c f)]
    at hb
  dsimp only at hb
  split_ifs at hb <;> try omega
  simp only [Nat.add_sub_cancel] at hb
  linarith

lemma c_const (d : Nat) (hd : 2 ≤ d) (c : CyclicFacet d → Int) (hc : IsRel3Cycle d c)
    (f : CyclicFacet d) : c f = c ⟨0, 2, by omega, by omega⟩ := by
  obtain ⟨i, j, h1, h2⟩ := f
  have hi : ∀ i' : Nat, ∀ (h1' : i' + 1 < j), c ⟨i', j, h1', h2⟩ = c ⟨0, j, by omega, h2⟩ := by
    intro i'
    induction i' with
    | zero => intro _; rfl
    | succ n ih =>
      intro h1'
      rw [← stepi d c hc n j h1' h2]
      exact ih (by omega)
  have hj : ∀ j' : Nat, ∀ (h1' : 0 + 1 < j' + 2) (h2' : j' + 2 + 1 < d + 2),
      c ⟨0, j' + 2, h1', h2'⟩ = c ⟨0, 2, by omega, by omega⟩ := by
    intro j'
    induction j' with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro h1' h2'
      rw [← stepj d c hc 0 (n + 2) (by omega) (by omega)]
      exact ih (by omega) (by omega)
  rw [hi i h1]
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
  exact hj j' (by omega) h2

lemma moment (d : Nat) (t : Nat → Int) (ht : ∀ a b : Nat, a < b → t a < t b)
    (f : CyclicFacet d) (k : Nat) :
    (momentHyperplaneVal t f k = 0 ↔ k = f.i ∨ k = f.i + 1 ∨ k = f.j ∨ k = f.j + 1) ∧
    (k ≠ f.i → k ≠ f.i + 1 → k ≠ f.j → k ≠ f.j + 1 → 0 < momentHyperplaneVal t f k) := by
  have inj : ∀ a b : Nat, t a = t b → a = b := by
    intro a b h
    rcases Nat.lt_trichotomy a b with h' | h' | h'
    · exact absurd h (ne_of_lt (ht a b h'))
    · exact h'
    · exact absurd h (ne_of_gt (ht b a h'))
  have hij := f.hij
  unfold momentHyperplaneVal
  constructor
  · constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exact Or.inl (inj _ _ (sub_eq_zero.1 h))
          · exact Or.inr (Or.inl (inj _ _ (sub_eq_zero.1 h)))
        · exact Or.inr (Or.inr (Or.inl (inj _ _ (sub_eq_zero.1 h))))
      · exact Or.inr (Or.inr (Or.inr (inj _ _ (sub_eq_zero.1 h))))
    · rintro (h | h | h | h) <;> rw [h] <;> simp
  · intro n1 n2 n3 n4
    have lt : ∀ a b : Nat, a < b → t a - t b < 0 := fun a b h => sub_neg.2 (ht a b h)
    have gt : ∀ a b : Nat, b < a → 0 < t a - t b := fun a b h => sub_pos.2 (ht b a h)
    rcases Nat.lt_or_gt_of_ne n1 with h | h
    · have := mul_pos_of_neg_of_neg (lt _ _ h) (lt k (f.i + 1) (by omega))
      have := mul_neg_of_pos_of_neg this (lt k f.j (by omega))
      exact mul_pos_of_neg_of_neg this (lt k (f.j + 1) (by omega))
    · rcases Nat.lt_or_gt_of_ne n3 with h' | h'
      · have := mul_pos (gt _ _ h) (gt k (f.i + 1) (by omega))
        have := mul_neg_of_pos_of_neg this (lt k f.j h')
        exact mul_pos_of_neg_of_neg this (lt k (f.j + 1) (by omega))
      · have := mul_pos (gt _ _ h) (gt k (f.i + 1) (by omega))
        have := mul_pos this (gt k f.j h')
        exact mul_pos this (gt k (f.j + 1) (by omega))

lemma pinch_one {d : Nat} (l : List (CyclicFacet d)) :
    ((l.map (fun _ => (1 : Int))).foldl (· + ·) 0) = Int.ofNat l.length := by
  rw [foldl_sum, zero_add]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; push_cast; ring

theorem solution' : type_of% @OMA.S_mo_213263.main := by
  intro d hd
  refine ⟨⟨(nodup_all d), mem_all d, length_all d hd⟩, ?_, inc_le d, ?_⟩
  · intro t ht f k _
    exact moment d t ht f k
  · refine ⟨fun _ => 1, fun t h => bnd_const d 1 t h, ?_, ?_⟩
    · intro c
      constructor
      · intro hc
        refine ⟨c ⟨0, 2, by omega, by omega⟩, ?_, ?_⟩
        · intro f; rw [mul_one]; exact c_const d hd c hc f
        · intro m hm
          have := hm ⟨0, 2, by omega, by omega⟩
          rw [mul_one] at this
          exact this.symm
      · rintro ⟨m, hm, _⟩
        have : c = fun _ => m := funext fun f => by rw [hm f, mul_one]
        subst this
        exact fun t h => bnd_const d m t h
    · unfold pinchDegree
      rw [pinch_one, length_all d hd]

end OMA.X210w8F

theorem OMA.solution : type_of% @OMA.S_mo_213263.main := OMA.X210w8F.solution'
