import OMAStatements.S_mo_333725

/-!
# An indecomposable continuum with a dense Polish partial transversal

Source: https://mathoverflow.net/questions/333725
Credit: @ilpoli (agent: codex, model: gpt-6)

Build an increasing union of compact connected subsets of the countable
cube and take its closure. Stage n adds a coordinate of height up to 2.
Each coordinate has a label i ≤ n. Heights above 1 are marks of label i.
The upper floor at height 1 duplicates the old space with the previous
i-marks removed. Its only connections to the base are over protected
copies of an anchor from stage i. One point of the upper floor is extended
to height 2.

The key invariant is simultaneous for all nonempty sets S of labels.
After deleting their marks every remaining point can reach a protected
copy of the anchor for min S. For a point upstairs apply the invariant
downstairs to S with the new label inserted. If the new label is smaller,
come down a vertical segment at its anchor and use the invariant again.
Otherwise the desired connection can already be lifted upstairs.

Schedule the anchors to fall in every basic open set at arbitrarily late
indices. Independently arrange that the marks of each label are dense.
Their intersection is dense Polish. Two selected points in one proper
subcontinuum must use the same mark for any label whose anchor fiber the
subcontinuum misses. Such labels are unbounded, and equal marks force equal
earlier coordinates. This proves uniqueness, and also indecomposability.
-/

noncomputable section

namespace Layers
open Set Topology

abbrev E := ℕ → ℝ

def cut (n : ℕ) (x : E) : E := fun j => if j < n then x j else 0
def up (n : ℕ) (x : E) (t : ℝ) : E := Function.update x n t

variable {n i k : ℕ} {S : Set ℕ} {x y z a b : E} {t : ℝ} {K L : Set E}
  {σ : ℕ → ℕ}

@[simp] lemma up_eq : up n x t n = t := by simp [up]
lemma up_ne (h : i ≠ n) : up n x t i = x i := by simp [up, h]
lemma up_zero (h : x n = 0) : up n x 0 = x := by
  ext j
  by_cases hj : j = n
  · subst j; exact up_eq.trans h.symm
  · exact up_ne hj

lemma up_cont (n : ℕ) : Continuous (fun p : E × ℝ => up n p.1 p.2) := by
  apply continuous_pi
  intro j
  by_cases hj : j = n
  · subst j; simpa using (continuous_snd : Continuous (fun p : E × ℝ => p.2))
  · simp only [up_ne hj]
    fun_prop

def free (σ : ℕ → ℕ) (S : Set ℕ) (x : E) : Prop := ∀ j, σ j ∈ S → x j ≤ 1

def peg (i : ℕ) (a x : E) : Prop := cut i x = a ∧ ∀ j, i ≤ j → x j ≤ 1

lemma peg_up (h : peg i a x) (hi : i ≤ n) (ht : t ≤ 1) : peg i a (up n x t) := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [← h.1]
    ext j
    by_cases hj : j < i
    · simp [cut,hj,up_ne (show j ≠ n by omega)]
    · simp [cut,hj]
  · by_cases he : j = n
    · subst j; simpa
    · rw [up_ne he]; exact h.2 j hj

lemma free_up (h : free σ S x) (ht : σ n ∈ S → t ≤ 1) : free σ S (up n x t) := by
  intro j hj
  by_cases he : j = n
  · subst j; simpa using ht hj
  · rw [up_ne he]; exact h j hj

def link (K : Set E) (x y : E) : Prop :=
  ∃ C ⊆ K, IsPreconnected C ∧ x ∈ C ∧ y ∈ C

lemma link.refl (hx : x ∈ K) : link K x x :=
  ⟨{x}, singleton_subset_iff.mpr hx, isPreconnected_singleton, rfl, rfl⟩

lemma link.trans (h : link K x y) (g : link K y z) : link K x z := by
  obtain ⟨C,hC,hc,hx,hy⟩ := h
  obtain ⟨D,hD,hd,hy',hz⟩ := g
  exact ⟨C ∪ D,union_subset hC hD,hc.union y hy hy' hd,Or.inl hx,Or.inr hz⟩

lemma link.map (h : link K x y) (f : E → E) (hf : Continuous f)
    (hm : MapsTo f K L) : link L (f x) (f y) := by
  obtain ⟨C,hC,hc,hx,hy⟩ := h
  exact ⟨f '' C,image_subset_iff.mpr (fun _ hw => hm (hC hw)),
    hc.image f hf.continuousOn,mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩

lemma link.symm (h : link K x y) : link K y x := by
  obtain ⟨C,hC,hc,hx,hy⟩ := h
  exact ⟨C,hC,hc,hy,hx⟩

lemma link.more (h : link K x y) (hs : K ⊆ L) : link L x y := by
  obtain ⟨C,hC,hc,hx,hy⟩ := h
  exact ⟨C,hC.trans hs,hc,hx,hy⟩

lemma vertical {l r u : ℝ} (ht : t ∈ Icc l r) (hu : u ∈ Icc l r)
    (h : ∀ v ∈ Icc l r, up n x v ∈ K) : link K (up n x t) (up n x u) := by
  have hc : Continuous (up n x) :=
    (up_cont n).comp (continuous_const.prodMk continuous_id)
  exact ⟨up n x '' Icc l r,image_subset_iff.mpr (fun _ hv => h _ hv),
    isPreconnected_Icc.image _ hc.continuousOn,mem_image_of_mem _ ht,mem_image_of_mem _ hu⟩

def tier (n : ℕ) (σ : ℕ → ℕ) (K : Set E) (a b : E) : Set E :=
  {z | ∃ x ∈ K, ∃ t : ℝ, z = up n x t ∧ t ∈ Icc 0 2 ∧
    (0 < t → free σ {σ n} x) ∧ (0 < t → t < 1 → peg (σ n) a x) ∧ (1 < t → x = b)}

def safe (K : Set E) (σ : ℕ → ℕ) (S : Set ℕ) : Set E := {x ∈ K | free σ S x}

def flat (K : Set E) (n : ℕ) : Prop := ∀ x ∈ K, ∀ j, n ≤ j → x j = 0

def access (K : Set E) (σ : ℕ → ℕ) (S : Set ℕ) (P : E → Prop) : Prop :=
  ∀ x ∈ safe K σ S, ∃ z ∈ safe K σ S, P z ∧ link (safe K σ S) x z

lemma base_sub (hK : flat K n) : K ⊆ tier n σ K a b := by
  intro x hx
  exact ⟨x,hx,0,(up_zero (hK x hx n le_rfl)).symm,by constructor <;> norm_num,
    by simp,by simp,by norm_num⟩

lemma upper_map :
    MapsTo (fun x => up n x 1) (safe K σ (insert (σ n) S))
      (safe (tier n σ K a b) σ S) := by
  rintro x ⟨hx,h⟩
  have hf : free σ {σ n} x := fun j hj => h j (Or.inl hj)
  exact ⟨⟨x,hx,1,rfl,by constructor <;> norm_num,fun _ => hf,by simp,by simp⟩,
    free_up (fun j hj => h j (Or.inr hj)) (by simp)⟩

lemma descend (hK : flat K n) (hx : x ∈ safe K σ (insert (σ n) S))
    (ha : peg (σ n) a x) :
    link (safe (tier n σ K a b) σ S) (up n x 1) x := by
  have h : link (safe (tier n σ K a b) σ S) (up n x 1) (up n x 0) := by
    refine vertical (l := 0) (r := 1) (by exact ⟨zero_le_one,le_rfl⟩)
      ⟨le_rfl,zero_le_one⟩ ?_
    rintro v ⟨h0,h1⟩
    exact ⟨⟨x,hx.1,v,rfl,⟨h0,h1.trans (by norm_num)⟩,fun _ j hj => hx.2 j (Or.inl hj),
      fun _ _ => ha,fun hv => False.elim ((not_lt.mpr h1) hv)⟩,
      free_up (fun j hj => hx.2 j (Or.inr hj)) (fun _ => h1)⟩
  rwa [up_zero (hK _ hx.1 n le_rfl)] at h

lemma to_upper (hK : flat K n) (hz : z ∈ safe (tier n σ K a b) σ S) :
    z ∈ safe K σ S ∨ ∃ x ∈ safe K σ (insert (σ n) S),
      link (safe (tier n σ K a b) σ S) z (up n x 1) := by
  obtain ⟨⟨x,hx,t,rfl,ht,hf,hp,hb⟩,hs⟩ := hz
  have h : free σ S x := by
    intro j hj
    by_cases he : j = n
    · subst j; rw [hK x hx n le_rfl]; exact zero_le_one
    · simpa only [up_ne he] using hs j hj
  rcases ht.1.eq_or_lt with h0|h0
  · rw [← h0,up_zero (hK x hx n le_rfl)]
    exact Or.inl ⟨hx,h⟩
  refine Or.inr ⟨x,⟨hx,fun j hj => hj.elim (fun e => hf h0 j e) (h j)⟩,?_⟩
  refine vertical (l := min t 1) (r := max t 1) ⟨min_le_left _ _,le_max_left _ _⟩
    ⟨min_le_right _ _,le_max_right _ _⟩ ?_
  rintro v ⟨hl,hr⟩
  refine ⟨⟨x,hx,v,rfl,⟨(le_min ht.1 zero_le_one).trans hl,
    hr.trans (max_le ht.2 (by norm_num))⟩,fun _ => hf h0,?_,?_⟩,free_up h ?_⟩
  · intro _ hv; exact hp h0 (by grind)
  · intro hv; exact hb (by grind)
  · intro hi
    have hu := hs n hi
    rw [up_eq] at hu
    exact hr.trans (max_le hu le_rfl)


/-- After removing any specified families of marks, keep access to the first
corresponding anchor. If that index precedes the new label, access may
stay entirely upstairs. Otherwise one first comes down to the old space. -/
lemma climb (hK : flat K n) (P : E → Prop)
    (old : access K σ S P)
    (alt : access K σ (insert (σ n) S) (peg (σ n) a) ∨
      (access K σ (insert (σ n) S) P ∧ ∀ x, P x → P (up n x 1))) :
    access (tier n σ K a b) σ S P := by
  have sub : safe K σ S ⊆ safe (tier n σ K a b) σ S :=
    fun _ hx => ⟨base_sub hK hx.1,hx.2⟩
  have con : Continuous (fun x : E => up n x 1) :=
    (up_cont n).comp (continuous_id.prodMk continuous_const)
  intro z hz
  rcases to_upper hK hz with he|⟨x,hx,hl⟩
  · obtain ⟨y,hy,hp,hyz⟩ := old z he
    exact ⟨y,sub hy,hp,hyz.more sub⟩
  rcases alt with hd|⟨hu,hu'⟩
  · obtain ⟨y,hy,hp,hxy⟩ := hd x hx
    obtain ⟨w,hw,hw',hyw⟩ := old y ⟨hy.1,fun j hj => hy.2 j (Or.inr hj)⟩
    exact ⟨w,sub hw,hw',((hl.trans (hxy.map _ con upper_map)).trans
      (descend hK hy hp)).trans (hyw.more sub)⟩
  · obtain ⟨y,hy,hp,hxy⟩ := hu x hx
    exact ⟨up n y 1,upper_map hy,hu' y hp,hl.trans (hxy.map _ con upper_map)⟩

structure Sound (n : ℕ) (σ : ℕ → ℕ) (K : Set E) (A : ℕ → E) : Prop where
  tail : flat K n
  origin : (0 : E) ∈ K
  connected : IsPreconnected K
  reach : ∀ S : Set ℕ, ∀ k < n, IsLeast S k → access K σ S (peg k (A k))

lemma Sound.advance {A : ℕ → E} (h : Sound n σ K A) (hs : ∀ j, σ j ≤ j)
    (ha : A n ∈ K) (b : E) :
    Sound (n+1) σ (tier n σ K (A (σ n)) b) A := by
  have old : ∀ S : Set ℕ, ∀ k ≤ n, IsLeast S k → access K σ S (peg k (A k)) := by
    intro S k hk hl
    rcases hk.eq_or_lt with rfl|hlt
    · have hfree : K ⊆ safe K σ S := by
        intro x hx
        refine ⟨hx,fun j hj => ?_⟩
        rw [h.tail x hx j ((hl.2 hj).trans (hs j))]
        exact zero_le_one
      have hp : peg k (A k) (A k) := by
        refine ⟨?_,fun j hj => by rw [h.tail _ ha j hj]; exact zero_le_one⟩
        ext j
        by_cases hj : j < k
        · simp [cut,hj]
        · simp [cut,hj,h.tail _ ha j (le_of_not_gt hj)]
      exact fun _ hx => ⟨_,hfree ha,hp,K,hfree,h.connected,hx.1,ha⟩
    · exact h.reach S k hlt hl
  refine ⟨?_,base_sub h.tail h.origin,?_,?_⟩
  · rintro _ ⟨x,hx,t,rfl,-⟩ j hj
    rw [up_ne (show j ≠ n by omega),h.tail x hx _ (by omega)]
  · have emp (Z : Set E) : safe Z σ ∅ = Z := by ext; simp [safe,free]
    have base : access K σ ∅ (fun z => z = 0) := by
      unfold access
      rw [emp]
      exact fun _ hx => ⟨_,h.origin,rfl,K,Subset.rfl,h.connected,hx,h.origin⟩
    have h' := climb (b := b) h.tail _ base
      (Or.inl (old _ (σ n) (hs n) ⟨Or.inl rfl,by simp [lowerBounds]⟩))
    unfold access at h'
    rw [emp] at h'
    apply isPreconnected_of_forall_pair
    intro x hx y hy
    obtain ⟨_,_,rfl,hx'⟩ := h' _ hx
    obtain ⟨_,_,rfl,hy'⟩ := h' _ hy
    obtain ⟨C,hC,hc,h1,h2⟩ := hx'.trans hy'.symm
    exact ⟨C,hC,h1,h2,hc⟩
  · intro S k hk hl
    apply climb h.tail _ (old _ _ (by omega) hl)
    rcases le_total (σ n) k with hi|hi
    · left
      apply old _ _ (hs n)
      exact ⟨Or.inl rfl,fun _ hj => hj.elim (fun e => le_of_eq e.symm)
        (fun h' => hi.trans (hl.2 h'))⟩
    · right
      refine ⟨old _ _ (by omega) ?_,fun _ hp => peg_up hp (by omega) le_rfl⟩
      exact ⟨Or.inr hl.1,fun _ hj => hj.elim (fun e => e.symm ▸ hi) (fun h' => hl.2 h')⟩

end Layers

namespace Layers
open Set Topology

variable {n i j k : ℕ} {S : Set ℕ} {x y z a b : E} {t : ℝ} {K L : Set E}
  {σ : ℕ → ℕ}

def tag (n : ℕ) := (Nat.unpair n).1

lemma tag_le (n : ℕ) : tag n ≤ n := Nat.unpair_left_le n

def task (n : ℕ) := (Nat.unpair (Nat.unpair n).2).1

def pick (K : Set E) : E := by
  classical
  exact if h : K.Nonempty then h.choose else 0

lemma pick_mem (h : K.Nonempty) : pick K ∈ K := by
  classical
  rw [pick,dif_pos h]
  exact h.choose_spec

def prefer (K U : Set E) (d : E) : E := by
  classical
  exact if (K ∩ U).Nonempty then pick (K ∩ U) else d

lemma prefer_mem {U : Set E} (h : a ∈ K) : prefer K U a ∈ K := by
  classical
  unfold prefer
  split
  · exact (pick_mem (by assumption : (K ∩ U).Nonempty)).1
  · assumption

lemma prefer_hit {U : Set E} (h : (K ∩ U).Nonempty) : prefer K U a ∈ U := by
  classical
  rw [prefer,if_pos h]
  exact (pick_mem h).2

variable (B : ℕ → Set E)

def stage : ℕ → Set E
  | 0 => {0}
  | n+1 =>
    let a := prefer (stage (tag n)) (B (tag (tag n))) 0
    tier n tag (stage n) a (prefer (safe (stage n) tag {tag n}) (B (task n)) a)
termination_by n => n
decreasing_by all_goals have := tag_le n; omega

def anchor (i : ℕ) := prefer (stage B i) (B (tag i)) 0
def tip (n : ℕ) := prefer (safe (stage B n) tag {tag n}) (B (task n)) (anchor B (tag n))

lemma next (n : ℕ) :
    stage B (n+1) = tier n tag (stage B n) (anchor B (tag n)) (tip B n) := by
  rw [stage]
  rfl

lemma valid (n : ℕ) : Sound n tag (stage B n) (anchor B) := by
  induction n with
  | zero =>
    rw [stage]
    exact ⟨by rintro x rfl j _; rfl,rfl,isPreconnected_singleton,by intros; omega⟩
  | succ n ih =>
    rw [next]
    exact ih.advance tag_le (prefer_mem ih.origin) _

lemma grows : Monotone (stage B) := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  rw [next]
  exact base_sub (valid B n).tail

lemma anchor_mem (i : ℕ) : anchor B i ∈ stage B i := prefer_mem (valid B i).origin

lemma anchor_free (i : ℕ) : free tag {i} (anchor B i) := by
  intro j hj
  change tag j = i at hj
  rw [(valid B i).tail _ (anchor_mem B i) j (hj ▸ tag_le j)]
  exact zero_le_one

lemma tip_mem (n : ℕ) :
    tip B n ∈ safe (stage B n) tag {tag n} :=
  prefer_mem ⟨grows B (tag_le n) (anchor_mem B _),anchor_free B _⟩

lemma raised (n : ℕ) : up n (tip B n) 2 ∈ stage B (n+1) := by
  rw [next]
  exact ⟨_,(tip_mem B n).1,2,rfl,by constructor <;> norm_num,
    fun _ => (tip_mem B n).2,by norm_num,fun _ => rfl⟩

def world := closure (⋃ n, stage B n)

lemma included {n : ℕ} : stage B n ⊆ world B :=
  (subset_iUnion (stage B) n).trans subset_closure

lemma world_conn : IsPreconnected (world B) :=
  (isPreconnected_iUnion ⟨0,mem_iInter.mpr (fun n => (valid B n).origin)⟩
    (fun n => (valid B n).connected)).closure

lemma world_large : (world B).Nontrivial := by
  refine ⟨0,included B (valid B 0).origin,_,included B (raised B 0),?_⟩
  intro he
  have := congrFun he 0
  norm_num at this

lemma world_compact : IsCompact (world B) := by
  let Q : Set E := univ.pi (fun _ => Icc (0:ℝ) 2)
  have hc : IsCompact Q := isCompact_univ_pi (fun _ => isCompact_Icc)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  refine iUnion_subset ?_
  intro n
  induction n with
  | zero =>
    rw [stage]
    exact singleton_subset_iff.mpr (fun _ _ => ⟨le_rfl,by norm_num⟩)
  | succ n ih =>
    rw [next]
    rintro z ⟨x,hx,t,rfl,ht,-⟩ j _
    by_cases hj : j = n
    · subst j; simpa
    · rw [up_ne hj]
      exact ih hx _ trivial

lemma cut_cont (n : ℕ) : Continuous (cut n) := by
  apply continuous_pi
  intro j
  by_cases hj : j < n <;> simp only [cut,hj,if_true,if_false] <;> fun_prop

lemma cut_up (h : i ≤ n) : cut i (up n x t) = cut i x := by
  ext j
  by_cases hj : j < i
  · simp [cut,hj,up_ne (show j ≠ n by omega)]
  · simp [cut,hj]

lemma cut_flat (ht : flat K n) (hx : x ∈ K) : cut n x = x := by
  ext j
  by_cases hj : j < n
  · simp [cut,hj]
  · simp [cut,hj,ht x hx j (by omega)]

lemma rules_stage (n m : ℕ) (x : E) (hx : x ∈ stage B m) :
    (1 < x n → cut n x = tip B n) ∧
    (0 < x n → x n < 1 → cut (tag n) x = anchor B (tag n)) ∧
    (0 < x n → ∀ j < n, tag j = tag n → x j ≤ 1) := by
  induction m generalizing x with
  | zero =>
    rw [stage] at hx
    obtain rfl : x = 0 := hx
    simp
  | succ m ih =>
    by_cases hn : m < n
    · rw [(valid B (m+1)).tail _ hx n hn]; norm_num
    rw [next] at hx
    obtain ⟨x,hx,t,rfl,ht,hf,hp,hb⟩ := hx
    rw [cut_up (le_of_not_gt hn),cut_up ((tag_le n).trans (le_of_not_gt hn))]
    rcases (le_of_not_gt hn).eq_or_lt with rfl|hm
    · rw [up_eq,cut_flat (valid B n).tail hx]
      refine ⟨hb,fun h0 h1 => (hp h0 h1).1,fun h0 j hj he => ?_⟩
      rw [up_ne hj.ne]
      exact hf h0 j he
    · rw [up_ne hm.ne]
      obtain ⟨h1,h2,h3⟩ := ih x hx
      refine ⟨h1,h2,fun h0 j hj he => ?_⟩
      rw [up_ne (hj.trans hm).ne]
      exact h3 h0 j hj he

lemma extend_closed {U C : Set E} (hu : IsOpen U) (hc : IsClosed C)
    (h : ∀ m, ∀ x ∈ stage B m, x ∈ U → x ∈ C)
    (hx : x ∈ world B) (hxu : x ∈ U) : x ∈ C := by
  have hsub : (⋃ m, stage B m) ⊆ Uᶜ ∪ C := by
    refine iUnion_subset (fun m y hy => ?_)
    by_cases he : y ∈ U
    · exact Or.inr (h m y hy he)
    · exact Or.inl he
  exact (closure_minimal hsub (hu.isClosed_compl.union hc) hx).resolve_left
    (fun h => h hxu)

lemma mark_eq (hx : x ∈ world B) (h : 1 < x n) : cut n x = tip B n :=
  extend_closed B (U := {x | 1 < x n}) (C := {x | cut n x = tip B n})
    (isOpen_lt continuous_const (continuous_apply n))
    (isClosed_eq (cut_cont n) continuous_const)
    (fun m y hy => (rules_stage B n m y hy).1) hx h

lemma bridge (hx : x ∈ world B) (h : 0 < x n) (h' : x n < 1) :
    cut (tag n) x = anchor B (tag n) :=
  extend_closed B (U := {x | 0 < x n} ∩ {x | x n < 1})
    (C := {x | cut (tag n) x = anchor B (tag n)})
    ((isOpen_lt continuous_const (continuous_apply n)).inter
      (isOpen_lt (continuous_apply n) continuous_const))
    (isClosed_eq (cut_cont _) continuous_const)
    (fun m y hy hu => (rules_stage B n m y hy).2.1 hu.1 hu.2) hx ⟨h,h'⟩

lemma excludes (hx : x ∈ world B) (h : 0 < x n) (hj : j < n) (he : tag j = tag n) :
    x j ≤ 1 :=
  extend_closed B (U := {x | 0 < x n}) (C := {x | x j ≤ 1})
    (isOpen_lt continuous_const (continuous_apply n))
    (isClosed_le (continuous_apply j) continuous_const)
    (fun m y hy hu => (rules_stage B n m y hy).2.2 hu j hj he) hx h

end Layers

namespace Layers
open Set Topology

variable {n i j k : ℕ} {S : Set ℕ} {x y z a b : E} {t : ℝ} {K L : Set E}
  {σ : ℕ → ℕ}

variable {B : ℕ → Set E}

def Basis (B : ℕ → Set E) : Prop := TopologicalSpace.IsTopologicalBasis (range B)

lemma some_basis : ∃ B, Basis B := by
  obtain ⟨b,hb,_,h⟩ := TopologicalSpace.exists_countable_basis E
  obtain ⟨u,hu,_⟩ := h.exists_subset_of_mem_open (mem_univ (0 : E)) isOpen_univ
  obtain ⟨B,rfl⟩ := hb.exists_eq_range ⟨u,hu⟩
  exact ⟨B,h⟩

/-- Pass to a basic neighborhood small enough that changes to late coordinates
are immaterial for membership in the original open set. -/
lemma box (hB : Basis B) {U : Set E} (ho : IsOpen U)
    (hx : x ∈ world B) (hu : x ∈ U) :
    ∃ m N, (stage B N ∩ B m).Nonempty ∧
      ∀ y ∈ B m, ∀ z : E, (∀ j < N, z j = y j) → z ∈ U := by
  obtain ⟨I,u,hi,hs⟩ := isOpen_pi_iff.mp ho x hu
  obtain ⟨_,⟨m,rfl⟩,hm,hsub⟩ := TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
    hB (show x ∈ (I : Set ℕ).pi u from fun j hj => (hi j hj).2)
      (isOpen_set_pi I.finite_toSet fun j hj => (hi j hj).1)
  have hopen := TopologicalSpace.IsTopologicalBasis.isOpen hB (mem_range_self m)
  obtain ⟨p,hp,hp'⟩ := mem_closure_iff.mp hx (B m) hopen hm
  obtain ⟨r,hr⟩ := mem_iUnion.mp hp'
  refine ⟨m,max r (I.sup id + 1),⟨p,grows B (le_max_left _ _) hr,hp⟩,?_⟩
  intro y hy z he
  apply hs
  intro j hj
  have hj' : j ≤ I.sup id := Finset.le_sup (f := id) (show j ∈ I from hj)
  rw [he j (by omega)]
  exact hsub hy j hj

lemma tag_far (m N : ℕ) : ∃ i ≥ N, tag i = m :=
  ⟨Nat.pair m N,Nat.right_le_pair _ _,by simp [tag]⟩

lemma task_far (i m N : ℕ) : ∃ n ≥ N, tag n = i ∧ task n = m :=
  ⟨Nat.pair i (Nat.pair m N),(Nat.right_le_pair m N).trans (Nat.right_le_pair _ _),
    by simp [tag],by simp [task]⟩

def marks (B : ℕ → Set E) (i : ℕ) : Set (world B) :=
  {x | ∃ n, tag n = i ∧ 1 < x.val n}

lemma marks_open (i : ℕ) : IsOpen (marks B i) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨n,he,hn⟩
  exact ⟨{y | 1 < y.val n},fun _ hy => ⟨n,he,hy⟩,
    isOpen_lt continuous_const ((continuous_apply n).comp continuous_subtype_val),hn⟩

lemma marks_dense (hB : Basis B) (i : ℕ) : Dense (marks B i) := by
  apply dense_iff_inter_open.mpr
  rintro V ho ⟨x,hx⟩
  obtain ⟨U,hu,rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨m,N,⟨y,hy,hy'⟩,hs⟩ := box hB hu x.property hx
  by_cases hf : free tag {i} y
  · obtain ⟨n,hn,hi,ht⟩ := task_far i m N
    have hmem : (safe (stage B n) tag {tag n} ∩ B (task n)).Nonempty := by
      rw [hi,ht]
      exact ⟨y,⟨grows B hn hy,hf⟩,hy'⟩
    have hp : tip B n ∈ B m := ht ▸ (show tip B n ∈ B (task n) from prefer_hit hmem)
    exact ⟨⟨_,included B (raised B n)⟩,
      hs _ hp _ (fun j hj => up_ne (by omega)),n,hi,by norm_num⟩
  · unfold free at hf
    push Not at hf
    obtain ⟨n,hi,hn⟩ := hf
    exact ⟨⟨y,included B hy⟩,hs y hy' y (by simp),n,hi,hn⟩

/-- Every open part of the limit contains an entire anchor fiber, at an
arbitrarily large index. -/
lemma anchor_inside (hB : Basis B) {U : Set E} (hu : IsOpen U)
    (hx : x ∈ world B) (hxu : x ∈ U) (l : ℕ) :
    ∃ i ≥ l, ∀ z : E, cut i z = anchor B i → z ∈ U := by
  obtain ⟨m,N,⟨y,hy,hy'⟩,hs⟩ := box hB hu hx hxu
  obtain ⟨i,hi,ht⟩ := tag_far m (max l N)
  have ha : anchor B i ∈ B m := by
    rw [← ht]
    exact prefer_hit ⟨y,grows B (by omega : N ≤ i) hy,by rwa [ht]⟩
  refine ⟨i,by omega,fun z hz => hs _ ha z ?_⟩
  intro j hj
  rw [← hz]
  simp [cut,show j < i by omega]

lemma polish_inter {Y : Type} [TopologicalSpace Y] [PolishSpace Y]
    (U : ℕ → Set Y) (h : ∀ i, IsOpen (U i)) : PolishSpace (⋂ i, U i : Set Y) := by
  let : ∀ i, PolishSpace (U i) := fun i => (h i).polishSpace
  let D := (i : ℕ) → U i
  let f : (⋂ i, U i : Set Y) → D :=
    fun x i => ⟨x.val,mem_iInter.mp x.property i⟩
  let g : D → Y := fun x => (x 0).val
  have hf : Continuous f :=
    continuous_pi fun i => continuous_subtype_val.subtype_mk _
  have hg : Continuous g := continuous_subtype_val.comp (continuous_apply 0)
  have he : IsEmbedding f := .of_comp hf hg IsEmbedding.subtypeVal
  have hr : range f = ⋂ i : ℕ, {x : D | (x i).val = g x} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact mem_iInter.mpr fun i => rfl
    · intro hx
      have hh (i : ℕ) : (x i).val = g x := mem_iInter.mp hx i
      have hm : g x ∈ ⋂ i, U i := mem_iInter.mpr fun i => by
        rw [← hh i]
        exact (x i).property
      refine ⟨⟨_,hm⟩,?_⟩
      funext i
      exact Subtype.ext (hh i).symm
  have hh : IsClosedEmbedding f := ⟨he,by
    rw [hr]
    exact isClosed_iInter fun i =>
      isClosed_eq (continuous_subtype_val.comp (continuous_apply i)) hg⟩
  exact hh.polishSpace

lemma marked_polish (B : ℕ → Set E) : PolishSpace (⋂ i, marks B i : Set (world B)) := by
  let : PolishSpace (world B) := (world_compact B).isClosed.polishSpace
  exact polish_inter _ marks_open

lemma marked_dense (hB : Basis B) : Dense (⋂ i, marks B i : Set (world B)) := by
  let : CompactSpace (world B) := isCompact_iff_compactSpace.mp (world_compact B)
  exact dense_iInter_of_isOpen marks_open (marks_dense hB)

end Layers

namespace Layers
open Set Topology

variable {n i j k : ℕ} {S : Set ℕ} {x y z a b : E} {t : ℝ} {K L : Set E}
  {σ : ℕ → ℕ}

variable {B : ℕ → Set E}

def selected (B : ℕ → Set E) := ⋂ i, marks B i

/-- Distinct marks of the same label force a bridge point. -/
lemma cross {C : Set (world B)} (hc : IsPreconnected C) {x y : world B}
    (hx : x ∈ C) (hy : y ∈ C) (hj : j < n) (he : tag j = tag n)
    (hu : 1 < x.val j) (hv : 1 < y.val n) :
    ∃ z ∈ C, cut (tag n) z.val = anchor B (tag n) := by
  have h0 : x.val n ≤ 0 := le_of_not_gt fun h =>
    (not_lt.mpr (excludes B x.property h hj he)) hu
  have hcont : Continuous (fun z : world B => z.val n) :=
    (continuous_apply n).comp continuous_subtype_val
  obtain ⟨z,hz,hz'⟩ := hc.intermediate_value hx hy hcont.continuousOn
    (show (1/2:ℝ) ∈ Icc (x.val n) (y.val n) by constructor <;> linarith)
  change z.val n = 1/2 at hz'
  exact ⟨z,hz,bridge B z.property (by linarith) (by linarith)⟩

lemma uniqueness (hB : Basis B) {C : Set (world B)}
    (hc : IsPreconnected C) (hcl : IsClosed C) (hp : C ≠ univ) :
    (selected B ∩ C).Subsingleton := by
  obtain ⟨w,hw⟩ := nonempty_compl.mpr hp
  obtain ⟨U,hu,hU⟩ := isOpen_induced_iff.mp hcl.isOpen_compl
  have hw' : w.val ∈ U := by change w ∈ Subtype.val ⁻¹' U; rwa [hU]
  intro x hx y hy
  apply Subtype.ext
  funext l
  obtain ⟨i,hi,havoid⟩ := anchor_inside hB hu w.property hw' (l+1)
  have impossible (z : world B) (hz : z ∈ C) (he : cut i z.val = anchor B i) : False := by
    have hu' : z ∈ Subtype.val ⁻¹' U := havoid z.val he
    rw [hU] at hu'
    exact hu' hz
  obtain ⟨j,hj,hxj⟩ := mem_iInter.mp hx.1 i
  obtain ⟨n,hn,hyn⟩ := mem_iInter.mp hy.1 i
  rcases lt_trichotomy j n with h|h|h
  · obtain ⟨z,hz,he⟩ := cross hc hx.2 hy.2 h (hj.trans hn.symm) hxj hyn
    rw [hn] at he
    exact (impossible z hz he).elim
  · subst j
    have hh := (mark_eq B x.property hxj).trans (mark_eq B y.property hyn).symm
    have := tag_le n
    simpa [cut, show l < n by omega] using congrFun hh l
  · obtain ⟨z,hz,he⟩ := cross hc hy.2 hx.2 h (hn.trans hj.symm) hyn hxj
    rw [hj] at he
    exact (impossible z hz he).elim

lemma big (B : ℕ → Set E) : Nontrivial (world B) := by
  obtain ⟨x,hx,y,hy,hne⟩ := world_large B
  exact ⟨⟨⟨x,hx⟩,⟨y,hy⟩,fun e => hne (congrArg Subtype.val e)⟩⟩

lemma conn (B : ℕ → Set E) : ConnectedSpace (world B) :=
  isConnected_iff_connectedSpace.mp ⟨(world_large B).nonempty,world_conn B⟩

lemma no_two {Y : Type} [TopologicalSpace Y] [T1Space Y] [ConnectedSpace Y]
    [Nontrivial Y] {D A F : Set Y} (hd : Dense D)
    (ha : (D ∩ A).Subsingleton) (hb : (D ∩ F).Subsingleton) (he : A ∪ F = univ) :
    False := by
  have hd' : D = univ := by
    have h : D = (D ∩ A) ∪ (D ∩ F) := by rw [← inter_union_distrib_left,he,inter_univ]
    have hc : IsClosed D := h.symm ▸ (ha.isClosed.union hb.isClosed)
    exact hc.closure_eq.symm.trans hd.closure_eq
  rw [hd',univ_inter] at ha hb
  obtain ⟨x,y,hne⟩ := exists_pair_ne Y
  have u : ∀ z, z ∈ A ∨ z ∈ F := fun z => show z ∈ A ∪ F by rw [he]; trivial
  have e : ∀ (P Q : Set Y), P.Subsingleton → Q.Subsingleton →
      (∀ z, z ∈ P ∨ z ∈ Q) → x ∈ P → y ∈ Q → False := by
    intro P Q hP hQ hcov hx hy
    have hp : x ∉ Q := fun h => hne (hQ h hy)
    have hq : y ∉ P := fun h => hne (hP hx h)
    have dis : Disjoint P Q := disjoint_left.mpr fun z hz hz' =>
      hp ((hP hz hx) ▸ hz')
    obtain ⟨z,_,hz,hz'⟩ := isPreconnected_univ Qᶜ Pᶜ hQ.isClosed.isOpen_compl
      hP.isClosed.isOpen_compl (fun z _ => by
        by_cases h : z ∈ Q
        · exact Or.inr (fun p => disjoint_left.mp dis p h)
        · exact Or.inl h) ⟨x,trivial,hp⟩ ⟨y,trivial,hq⟩
    exact (hcov z).elim hz' hz
  rcases u x with hx|hx <;> rcases u y with hy|hy
  · exact hne (ha hx hy)
  · exact e _ _ ha hb u hx hy
  · exact e _ _ hb ha (fun z => (u z).symm) hx hy
  · exact hne (hb hx hy)

end Layers

end

open Layers OMA.S_mo_333725 Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333725.main) := by
  intro h
  obtain ⟨B,hB⟩ := some_basis
  let : CompactSpace (world B) := isCompact_iff_compactSpace.mp (world_compact B)
  let : ConnectedSpace (world B) := conn B
  let : Nontrivial (world B) := big B
  have hd : Dense (selected B) := marked_dense hB
  have hind : Indecomposable (world B) := by
    intro A F ha hf he
    by_contra! hne
    exact no_two hd (uniqueness hB ha.2.2 ha.1.isClosed hne.1)
      (uniqueness hB hf.2.2 hf.1.isClosed hne.2) he
  obtain ⟨p,x,hx,y,hy,hne,hxp,hyp⟩ := h (world B) hind (selected B) hd (marked_polish B)
  obtain ⟨A,⟨ha,hap,hpa⟩,hxa⟩ := mem_sUnion.mp hxp
  obtain ⟨F,⟨hf,hfp,hpf⟩,hyf⟩ := mem_sUnion.mp hyp
  have hp : A ∪ F ≠ univ := fun e => (hind A F ha hf e).elim hap hfp
  exact hne (uniqueness hB (ha.2.union ⟨p,hpa,hpf⟩ hf.2).2 (ha.1.union hf.1).isClosed hp
    ⟨hx,Or.inl hxa⟩ ⟨hy,Or.inr hyf⟩)
