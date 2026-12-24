import OMAReductions.R_mse_4941096_R4

open Finset OMA.S_mse_4941096 OMA.R_mse_4941096_R4

/- An oriented strip of width three has at most 3(n+3) edges starting
   in [0,n), by recording the lesser endpoint and the length. All degrees
   are at least three by the parent reduction. Thus on a right-hand ray
   they are exactly three. The local check below forces this ray to point
   in one direction, in conflict with strong connectivity. -/

namespace StripThree

abbrev Triple := ℤ × ℤ × ℤ

def row (t : Triple) : Finset ℤ := {t.1,t.2.1,t.2.2}
def offsets : Finset ℤ := {-3,-2,-1,1,2,3}
def triples : Finset Triple := ((offsets ×ˢ offsets ×ˢ offsets).filter
  (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2))

def options (a : ℤ) : Finset (Finset ℤ) :=
  (offsets.erase (-a)).powersetCard 3

def pureRows : Finset (Finset ℤ) := {{-3,-2,-1},{1,2,3}}
def six : Finset (Finset ℤ) :=
  {{-3,-2,-1},{1,2,3},{-3,-1,1},{-2,-1,1},{-1,1,2},{-1,1,3}}

def reached (t : Triple) (A B C : Finset ℤ) : Finset ℤ :=
  ((A.image (t.1 + ·) ∪ B.image (t.2.1 + ·) ∪ C.image (t.2.2 + ·)) \ row t)

-- The 20 possible offset triples have only ten choices for each successor
-- once the return arc is deleted. A mixed triple must be one of four
-- exceptional patterns and must have a successor outside the six allowed rows.
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem classify : ∀ t ∈ triples, row t ∈ pureRows ∨
    ∀ A ∈ options t.1, ∀ B ∈ options t.2.1,
      (t.2.1-t.1 ∈ A → t.1-t.2.1 ∉ B) →
      ∀ C ∈ options t.2.2,
      (t.2.2-t.1 ∈ A → t.1-t.2.2 ∉ C) →
      (t.2.2-t.2.1 ∈ B → t.2.1-t.2.2 ∉ C) →
      (reached t A B C).card ≤ 3 →
      row t ∈ six ∧ ¬(A ∈ six ∧ B ∈ six ∧ C ∈ six) := by
  decide +kernel

theorem rows_complete : ∀ s ∈ offsets.powersetCard 3, ∃ t ∈ triples, row t = s := by
  decide +kernel


variable {out : ℤ → Finset ℤ}
  (hg : exampleGraph out)
  (width : ∀ v w, w ∈ out v → v-3 ≤ w ∧ w ≤ v+3)

include hg width in
lemma budget (n : ℕ) : (∑ i ∈ range n, (out (i : ℤ)).card) ≤ (n+3)*3 := by
  let E := (range n).sigma (fun i => out (i : ℤ))
  let T := Ico (-3 : ℤ) n ×ˢ Icc (1 : ℤ) 3
  let code (e : Σ _ : ℕ, ℤ) :=
    if (e.1 : ℤ) < e.2 then ((e.1 : ℤ), e.2-e.1) else (e.2, (e.1 : ℤ)-e.2)
  have into : Set.MapsTo code E T := by
    rintro ⟨i,w⟩ he
    obtain ⟨hi, hw⟩ := mem_sigma.mp he
    have hlt : i < n := mem_range.mp hi
    have hn : (i : ℤ) ≠ w := by
      intro h
      subst w
      exact hg.1 _ hw
    have h : (i : ℤ)-3 ≤ w ∧ w ≤ (i : ℤ)+3 := width _ _ hw
    change code ⟨i,w⟩ ∈ T
    simp only [T, code, mem_product, mem_Ico, mem_Icc]
    split <;> simp only <;> omega
  have inj : Set.InjOn code E := by
    rintro ⟨i,w⟩ hi ⟨j,z⟩ hj eq
    have hw : w ∈ out (i : ℤ) := (mem_sigma.mp hi).2
    have hz : z ∈ out (j : ℤ) := (mem_sigma.mp hj).2
    have no : ¬ (w = j ∧ z = i) := by
      rintro ⟨rfl,rfl⟩
      exact hg.2.1 _ _ hw hz
    have h : i = j ∧ w = z := by
      dsimp [code] at eq
      split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> omega
    obtain ⟨rfl,rfl⟩ := h
    rfl
  have h := card_le_card_of_injOn code into inj
  simp only [E, T, card_sigma, card_product, Int.card_Ico, Int.card_Icc] at h
  have he : ((n : ℤ) - -3).toNat = n+3 := by omega
  rw [he] at h
  exact h

include hg width in
lemma tail_degree : ∃ N : ℤ, ∀ v ≥ N, (out v).card = 3 := by
  let excess (n : ℕ) := ∑ i ∈ range n, ((out (i : ℤ)).card - 3)
  have le (n : ℕ) : excess n ≤ 9 := by
    have e : excess n + n*3 = ∑ i ∈ range n, (out (i : ℤ)).card := by
      have h : n*3 = ∑ _i ∈ range n, (3 : ℕ) := by simp
      unfold excess
      rw [h, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.sub_add_cancel (all_degrees_ge_three hg _)
    have := budget hg width n
    omega
  have fin : (Set.range excess).Finite := (Set.finite_Iic 9).subset (by
    rintro _ ⟨n,rfl⟩
    exact le n)
  obtain ⟨_, ⟨N,rfl⟩, maxN⟩ := Set.exists_max_image _ id fin (Set.range_nonempty excess)
  refine ⟨N, fun v hv => ?_⟩
  lift v to ℕ using (by omega)
  have lo : excess N ≤ excess v := sum_le_sum_of_subset (range_mono (by omega))
  have hi : excess (v+1) ≤ excess N := maxN _ ⟨v+1,rfl⟩
  have eq : excess (v+1) = excess v + ((out (v : ℤ)).card - 3) := sum_range_succ _ _
  have := all_degrees_ge_three hg (v : ℤ)
  omega

def steps (out : ℤ → Finset ℤ) (v : ℤ) := (out v).image (· - v)

lemma step_iff {v d : ℤ} : d ∈ steps out v ↔ v+d ∈ out v := by
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := mem_image.mp h
    rwa [show v+(w-v) = w by omega]
  · intro h
    exact mem_image.mpr ⟨_,h,by omega⟩

include hg width in
lemma eligible (v : ℤ) (hv : (out v).card = 3) :
    steps out v ∈ offsets.powersetCard 3 := by
  apply mem_powersetCard.mpr
  constructor
  · intro i hi
    have h := step_iff.mp hi
    have w := width _ _ h
    have ne : i ≠ 0 := by rintro rfl; simp [hg.1 v] at h
    simp only [offsets, mem_insert, mem_singleton]
    omega
  · rw [steps, card_image_of_injective _ (fun _ _ h => sub_left_injective h), hv]

include hg width in
lemma local_rule (v : ℤ) (hv : (out v).card = 3)
    (deg : ∀ a ∈ steps out v, (out (v+a)).card = 3) :
    steps out v ∈ pureRows ∨ (steps out v ∈ six ∧ ¬ ∀ a ∈ steps out v, steps out (v+a) ∈ six) := by
  obtain ⟨t, ht, eq⟩ := rows_complete _ (eligible hg width v hv)
  have opt (a : ℤ) (ha : a ∈ row t) : steps out (v+a) ∈ options a := by
    rw [eq] at ha
    obtain ⟨sub, count⟩ := mem_powersetCard.mp (eligible hg width _ (deg a ha))
    refine mem_powersetCard.mpr ⟨fun i hi => mem_erase.mpr ⟨?_,sub hi⟩,count⟩
    rintro rfl
    apply hg.2.1 v (v+a) (step_iff.mp ha)
    simpa using step_iff.mp hi
  have anti (a b : ℤ) : b-a ∈ steps out (v+a) → a-b ∉ steps out (v+b) := by
    rw [step_iff, step_iff, show v+a+(b-a) = v+b by omega, show v+b+(a-b) = v+a by omega]
    exact hg.2.1 _ _
  have push (a : ℤ) (ha : a ∈ row t) (x : ℤ) (hx : x ∈ (steps out (v+a)).image (a + ·)) :
      v+x ∈ (out v).biUnion out := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    rw [eq] at ha
    rw [← add_assoc]
    exact mem_biUnion.mpr ⟨v+a, step_iff.mp ha, step_iff.mp hj⟩
  have lim : (reached t (steps out (v+t.1)) (steps out (v+t.2.1))
      (steps out (v+t.2.2))).card ≤ 3 := by
    rw [← hv, hg.2.2.2.2 v]
    apply card_le_card_of_injOn (fun x : ℤ => v+x) _ (add_right_injective v).injOn
    intro x hx
    obtain ⟨h,notmem⟩ := mem_sdiff.mp hx
    rw [eq, step_iff] at notmem
    refine mem_sdiff.mpr ⟨?_, notmem⟩
    rcases mem_union.mp h with ab | c
    · rcases mem_union.mp ab with a | b
      · exact push _ (by simp [row]) _ a
      · exact push _ (by simp [row]) _ b
    · exact push _ (by simp [row]) _ c
  rw [← eq]
  rcases classify t ht with ok | test
  · exact Or.inl ok
  have ha : t.1 ∈ row t := by simp [row]
  have hb : t.2.1 ∈ row t := by simp [row]
  have hc : t.2.2 ∈ row t := by simp [row]
  obtain ⟨sixfold, obstruction⟩ := test _ (opt _ ha) _ (opt _ hb) (anti _ _) _ (opt _ hc)
    (anti _ _) (anti _ _) lim
  exact Or.inr ⟨sixfold, fun h => obstruction ⟨h _ ha, h _ hb, h _ hc⟩⟩

include hg width in
lemma eventual_pure : ∃ N : ℤ, ∀ v ≥ N, steps out v ∈ pureRows := by
  obtain ⟨N, degree⟩ := tail_degree hg width
  have rule (v : ℤ) (hv : N+3 ≤ v) := local_rule hg width v (degree v (by omega))
    (fun a ha => degree (v+a) (by have := width _ _ (step_iff.mp ha); omega))
  refine ⟨N+6, fun v hv => ?_⟩
  rcases rule v (by omega) with ok | ⟨_,bad⟩
  · exact ok
  exfalso
  apply bad
  intro a ha
  have := width _ _ (step_iff.mp ha)
  rcases rule (v+a) (by omega) with ok | h
  · exact (show pureRows ⊆ six by decide) ok
  · exact h.1

end StripThree

open StripThree

theorem OMA.solution : OMA.R_mse_4941096_R4.H1 := by
  intro out hg width
  obtain ⟨N, pure⟩ := eventual_pure hg width
  obtain ⟨x,y,_,hy,hxy⟩ := (crosses_cut out hg.2.2.1 (N+3)).1
  have := width _ _ hxy
  have start : steps out x = {1,2,3} := by
    have h := pure x (by omega)
    have hm : y-x ∈ steps out x := mem_image.mpr ⟨y,hxy,rfl⟩
    simp only [pureRows, mem_insert, mem_singleton] at h
    rcases h with h | h
    · rw [h] at hm
      simp only [mem_insert, mem_singleton] at hm
      omega
    · exact h
  have onward (j : ℕ) : steps out (x+j) = {1,2,3} := by
    induction j with
    | zero => simpa using start
    | succ j ih =>
      have h := pure (x+j.succ) (by omega)
      simp only [pureRows, mem_insert, mem_singleton] at h
      rcases h with h | h
      · have fwd : (1 : ℤ) ∈ steps out (x+j) := by rw [ih]; simp
        have bwd : (-1 : ℤ) ∈ steps out (x+j.succ) := by rw [h]; simp
        have hf := step_iff.mp fwd
        have hb := step_iff.mp bwd
        rw [show x+(j : ℤ)+1 = x+j.succ by omega] at hf
        rw [show x+(j.succ : ℤ)+(-1) = x+j by omega] at hb
        exact (hg.2.1 _ _ hf hb).elim
      · exact h
  obtain ⟨u,w,hu,hw,arc⟩ := (crosses_cut out hg.2.2.1 x).2
  have last := onward (u-x).toNat
  rw [show x+((u-x).toNat : ℤ) = u by omega] at last
  have hm : w-u ∈ steps out u := mem_image.mpr ⟨w,arc,rfl⟩
  rw [last] at hm
  simp only [mem_insert, mem_singleton] at hm
  omega
