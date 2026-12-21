import OMAReductions.R_oeis_a288249_R1_H2_R1

-- Credit: @qtyan0721
/- A boundary arc on one side of a chord has a positive cut sequence.
   The chain triangulation and adjacent_meet are adapted from
   proofs/oeis-a288247.R1.H1.lean. The new part extracts ordered cuts
   directly from the antisymmetric weight identity, starting at wt. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a288247.R1.H1.lean
-- Original chain triangulation and adjacent_meet by zy32tang.
/- Triangulate the polygon as an oriented chain, so the boundary identity
   holds simultaneously for every antisymmetric edge weight.

   At the leftmost vertex split toward the first other vertex reached by a
   sweep parallel to the opposite chord. Otherwise clip the empty corner.
   A signed crossing count along the exterior ray fixes the orientation of
   the remaining polygon even when its new leftmost vertex is elsewhere.
   Vertices on the chord are included in the splitting case. -/
namespace EarChain

abbrev Pt := ℝ × ℝ

def turn (x y z : Pt) : ℝ :=
  (y.1-x.1)*(z.2-x.2) - (y.2-x.2)*(z.1-x.1)

def mix (v a b : Pt) (s t : ℝ) : Pt :=
  (v.1+s*(a.1-v.1)+t*(b.1-v.1), v.2+s*(a.2-v.2)+t*(b.2-v.2))

def seg (a b z : Pt) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z = ((1-s)*a.1+s*b.1,(1-s)*a.2+s*b.2)

variable {V : Type} (p : V → Pt)

def clean (E : List (V × V)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∀ z : Pt,
    seg (p e.1) (p e.2) z → seg (p f.1) (p f.2) z → z = p e.1 ∨ z = p e.2

def trail (x : V) : List V → V → List (V × V)
  | [], y => [(x,y)]
  | b::l, y => (x,b) :: trail b l y

def cost (w : V → V → ℤ) (E : List (V × V)) : ℤ :=
  (E.map fun e => w e.1 e.2).sum

def faceCost (w : V → V → ℤ) (t : V × V × V) : ℤ :=
  w t.1 t.2.1 + w t.2.1 t.2.2 + w t.2.2 t.1

def Tri (E : List (V × V)) (σ : ℝ) : Prop :=
  ∃ T : List (V × V × V), T.length + 2 = E.length ∧
    (∀ t ∈ T, 0 < σ * turn (p t.1) (p t.2.1) (p t.2.2)) ∧
    ∀ w : V → V → ℤ, (∀ i j, w i j = -w j i) →
      cost w E = (T.map (faceCost w)).sum

def SimpleClaim : Prop :=
  ∀ (x : V) (l : List V), 2 ≤ l.length → (x::l).Nodup →
    clean p (trail x l x) → ∃ σ : ℝ, Tri p (trail x l x) σ

variable {V : Type} {p : V → Pt}

def rim : List V → List (V × V)
  | [] => []
  | x::s => trail x s x

def border (a v b : V) (m : List V) : List (V × V) :=
  (a,v)::(v,b)::trail b m a

theorem trail_length (x : V) (s : List V) (y : V) :
    (trail x s y).length = s.length + 1 := by
  induction s generalizing x <;> simp_all [trail]

theorem trail_cut (x : V) (s : List V) (v : V) (t : List V) (y : V) :
    trail x (s ++ v::t) y = trail x s v ++ trail v t y := by
  induction s generalizing x <;> simp_all [trail]

theorem tail_pair {x y : V} {s : List V} {e : V × V}
    (h : e ∈ trail x s y) : e.1 ∈ x::s ∧ e.2 ∈ y::s := by
  induction s generalizing x with
  | nil => simp [trail] at h; simp [h]
  | cons b s ih =>
    simp only [trail,List.mem_cons] at h
    rcases h with rfl | k
    · simp
    · obtain ⟨u,v⟩ := ih k
      simp only [List.mem_cons] at u v ⊢
      tauto

private theorem trail_start {z x : V} (s : List V) (y : V) (h : z ∈ x::s) :
    ∃ t, (z,t) ∈ trail x s y := by
  induction s generalizing x with
  | nil => simp at h; subst z; exact ⟨y,by simp [trail]⟩
  | cons b s ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨b,by simp [trail]⟩
    obtain ⟨t,k⟩ := ih h
    exact ⟨t,by simp [trail,k]⟩

private theorem rim_rotate (s t : List V) : (rim (s++t)).Perm (rim (t++s)) := by
  cases s with
  | nil => simp
  | cons x s =>
    cases t with
    | nil => simp
    | cons y t =>
      simp only [List.cons_append, rim, trail_cut]
      exact List.perm_append_comm

private theorem change_order {E F : List (V × V)} (h : E.Perm F) (hc : clean p E) :
    clean p F :=
  fun e he f hf => hc e (h.mem_iff.mpr he) f (h.mem_iff.mpr hf)

private theorem change_tri_order {E F : List (V × V)} {σ : ℝ}
    (h : E.Perm F) (ht : Tri p E σ) : Tri p F σ := by
  obtain ⟨T,sz,ok,val⟩ := ht
  exact ⟨T,sz.trans h.length_eq,ok,fun w hw =>
    ((h.map (fun e : V × V => w e.1 e.2)).sum_eq).symm.trans (val w hw)⟩

private theorem normalize_rim (inj : Function.Injective fun i => (p i).1)
    (s : List V) (len : 3 ≤ s.length) (nd : s.Nodup) :
    ∃ a v b m, (rim s).Perm (border a v b m) ∧ s.length = m.length+3 ∧
      (v::a::b::m).Nodup ∧ ∀ z ∈ a::b::m, (p v).1 < (p z).1 := by
  classical
  have ns : s.toFinset.Nonempty := by
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil s (show s ≠ [] by rintro rfl; simp at len)
    exact ⟨v,List.mem_toFinset.mpr hv⟩
  obtain ⟨v,hv,minimal⟩ := s.toFinset.exists_min_image (fun i => (p i).1) ns
  obtain ⟨q,t,eq⟩ := List.append_of_mem (List.mem_toFinset.mp hv)
  have rot : (rim s).Perm (rim (v::(t++q))) := by
    rw [eq]; exact rim_rotate q (v::t)
  have seq : s.Perm (v::(t++q)) := by rw [eq]; exact List.perm_append_comm
  have l2 := seq.length_eq
  obtain ⟨b,m,a,h⟩ : ∃ b m a, t++q = b::(m++[a]) := by
    have sz : 2 ≤ (t++q).length := by simp only [List.length_cons] at l2; omega
    generalize t++q = u at sz ⊢
    cases u with
    | nil => simp at sz
    | cons c u =>
      cases u using List.reverseRecOn with
      | nil => simp at sz
      | append_singleton l d _ => exact ⟨c,l,d,rfl⟩
  rw [h] at seq rot l2
  have pr : s.Perm (v::a::b::m) :=
    seq.trans (by simpa only [List.append_nil,List.cons_append] using
      (List.perm_middle (a := a) (l₁ := b::m) (l₂ := [])).cons v)
  have nd' := pr.nodup_iff.mp nd
  refine ⟨a,v,b,m,?_,by simp at l2; omega,nd',?_⟩
  · have r := rim_rotate (v::b::m) [a]
    simpa [rim,trail,border] using rot.trans r
  · intro z hz
    have zs := pr.mem_iff.mpr (List.mem_cons_of_mem _ hz)
    exact lt_of_le_of_ne (minimal z (List.mem_toFinset.mpr zs)) (fun e =>
      (List.nodup_cons.mp nd').1 (inj e ▸ hz))

private theorem seg_swap {x y z : Pt} (h : seg x y z) : seg y x z := by
  obtain ⟨t,ht,hu,rfl⟩ := h
  exact ⟨1-t,by linarith,by linarith,by ext <;> dsimp <;> ring⟩

private theorem seg_from (x y : Pt) : seg x y x :=
  ⟨0, le_rfl, zero_le_one, by simp⟩

private theorem zero_turn_seg {v a b : Pt} (hb : v.1 < b.1) (ha : b.1 ≤ a.1)
    (eq : turn a v b = 0) : seg v a b := by
  let t := (b.1-v.1)/(a.1-v.1)
  have pos := sub_pos.mpr (hb.trans_le ha)
  refine ⟨t,div_nonneg (by linarith) pos.le, (div_le_iff₀ pos).mpr (by linarith),?_⟩
  unfold turn at eq
  ext <;> dsimp [t] <;> field_simp <;> linarith

private theorem corner_turn {v a b : V} {m : List V}
    (inj : Function.Injective fun i => (p i).1)
    (nd : (v::a::b::m).Nodup) (low : ∀ z ∈ a::b::m, (p v).1 < (p z).1)
    (cl : clean p (border a v b m)) : turn (p a) (p v) (p b) ≠ 0 := by
  intro eq
  have va := low a (by simp)
  have vb := low b (by simp)
  have ab : p a ≠ p b := by
    intro h
    exact (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
      (List.mem_cons.mpr (.inl (inj (congrArg Prod.fst h))))
  have av : p a ≠ p v := fun h => va.ne (congrArg Prod.fst h.symm)
  have bv : p b ≠ p v := fun h => vb.ne (congrArg Prod.fst h.symm)
  have diff : (a,v) ≠ (v,b) := fun h => av (congrArg p (congrArg Prod.fst h))
  have ha : (a,v) ∈ border a v b m := by simp [border]
  have hb : (v,b) ∈ border a v b m := by simp [border]
  rcases le_total (p b).1 (p a).1 with h | h
  · have q := cl _ ha _ hb diff (p b) (seg_swap (zero_turn_seg vb h eq))
      (seg_swap (seg_from ..))
    exact q.elim ab.symm bv
  · have e : turn (p b) (p v) (p a) = 0 := by unfold turn at *; linarith
    have q := cl _ hb _ ha diff.symm (p a) (zero_turn_seg va h e) (seg_from ..)
    exact q.elim av ab

/-- Cramer's rule in the two directions based at v. -/
private lemma barrier_coords (v a b x : Pt) (hd : turn v a b ≠ 0) :
    ∃ i j : ℝ, x = mix v a b i j := by
  refine ⟨turn v x b / turn v a b, turn v a x / turn v a b, Prod.ext ?_ ?_⟩ <;>
    simp only [mix] <;> field_simp <;> unfold turn <;> ring

private lemma barrier_unique {v a b : Pt} (hd : turn v a b ≠ 0) {i j k l : ℝ}
    (e : mix v a b i j = mix v a b k l) : i = k ∧ j = l := by
  have h₁ := congrArg Prod.fst e
  have h₂ := congrArg Prod.snd e
  simp only [mix] at h₁ h₂
  constructor
  · apply mul_right_cancel₀ hd
    unfold turn
    linear_combination (b.2 - v.2) * h₁ - (b.1 - v.1) * h₂
  · apply mul_right_cancel₀ hd
    unfold turn
    linear_combination (a.1 - v.1) * h₂ - (a.2 - v.2) * h₁

/-- Moving from (s,t) to (i,j), the first coordinate vanishes on the side
when its relative decrease is at least that of the second coordinate. -/
private lemma barrier_clip (s t i j : ℝ) (hs : 0 < s) (hst : s+t ≤ 1)
    (low : i+j ≤ s+t) (hi : i ≤ 0) (rel : i*t ≤ j*s) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ (1-r)*s + r*i = 0 ∧
      0 ≤ (1-r)*t + r*j ∧ (1-r)*t + r*j ≤ 1 := by
  have d : 0 < s-i := by linarith
  let r := s / (s-i)
  have rp : 0 < r := div_pos hs d
  have ru : r ≤ 1 := (div_le_one d).mpr (by linarith)
  have z : (1-r)*s + r*i = 0 := by
    unfold r
    field_simp
    ring
  refine ⟨r, rp.le, ru, z, ?_, ?_⟩
  · have q : (1-r)*t + r*j = (j*s-i*t)/(s-i) := by
      unfold r
      field_simp
      ring
    rw [q]
    exact div_nonneg (sub_nonneg.mpr rel) d.le
  · linarith [mul_nonneg rp.le (sub_nonneg.mpr low)]

private lemma barrier_reverse {x y z : Pt} (h : seg x y z) : seg y x z := by
  obtain ⟨r, hr, hr', rfl⟩ := h
  refine ⟨1-r, by linarith, by linarith, Prod.ext ?_ ?_⟩ <;> dsimp <;> ring

/-- An endpoint no farther out than the hit either lies strictly between
the two rays, or is one of the two allowed vertices. -/
private lemma barrier_end (v a b x y : Pt) (hd : turn v a b ≠ 0)
    (avoidA : ∀ z, seg x y z → seg v a z → z = a ∧ (z = x ∨ z = y))
    (avoidB : ∀ z, seg x y z → seg v b z → z = b ∧ (z = x ∨ z = y))
    (s t i j k l p : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s+t ≤ 1)
    (hit : seg x y (mix v a b s t)) (hx : x = mix v a b i j) (hy : y = mix v a b k l)
    (hp : p ≤ 1) (es : s = (1-p)*i+p*k) (et : t = (1-p)*j+p*l)
    (low : i+j ≤ s+t) :
    (0 < i ∧ 0 < j) ∨ (i+j = 1 ∧ (x = a ∨ x = b)) := by
  have ea : a = mix v a b 1 0 := by simp [mix]
  have eb : b = mix v a b 0 1 := by simp [mix]
  have along (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
      seg x y (mix v a b ((1-r)*s+r*i) ((1-r)*t+r*j)) := by
    obtain ⟨q, hq, hq', e⟩ := hit
    refine ⟨(1-r)*q, mul_nonneg (by linarith) hq, ?_, ?_⟩
    · nlinarith [mul_nonneg hr hq]
    calc
      _ = ((1-r)*(mix v a b s t).1 + r*(mix v a b i j).1,
           (1-r)*(mix v a b s t).2 + r*(mix v a b i j).2) := by
          apply Prod.ext <;> simp only [mix] <;> ring
      _ = _ := by rw [e, ← hx]; apply Prod.ext <;> dsimp <;> ring
  by_cases pos : 0 < i ∧ 0 < j
  · exact Or.inl pos
  right
  have side : (i ≤ 0 ∧ i*t ≤ j*s) ∨ (j ≤ 0 ∧ j*s ≤ i*t) := by
    rcases le_total (i*t) (j*s) with h | h
    · refine Or.inl ⟨?_, h⟩
      by_contra! hi
      have hj : j ≤ 0 := le_of_not_gt fun h' => pos ⟨hi,h'⟩
      exact (mul_pos hi ht).not_ge (h.trans (mul_nonpos_of_nonpos_of_nonneg hj hs.le))
    · refine Or.inr ⟨?_, h⟩
      by_contra! hj
      have hi : i ≤ 0 := le_of_not_gt fun h' => pos ⟨h',hj⟩
      exact (mul_pos hj hs).not_ge (h.trans (mul_nonpos_of_nonpos_of_nonneg hi ht.le))
  rcases side with ⟨hi, rel⟩ | ⟨hj, rel⟩
  · obtain ⟨r, hr, hr', z, q0, q1⟩ := barrier_clip s t i j hs hst low hi rel
    have e := along r hr hr'
    rw [z] at e
    obtain ⟨eq, ex | ey⟩ := avoidB _ e
      ⟨_, q0, q1, by apply Prod.ext <;> simp only [mix] <;> ring⟩
    · have b' := ex.symm.trans eq
      obtain ⟨e₁,e₂⟩ := barrier_unique hd (hx.symm.trans (b'.trans eb))
      exact ⟨by linarith, Or.inr b'⟩
    · have k0 := (barrier_unique hd (hy.symm.trans ((ey.symm.trans eq).trans eb))).1
      rw [k0, mul_zero, add_zero] at es
      exact False.elim (hs.not_ge (es.le.trans
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) hi)))
  · obtain ⟨r, hr, hr', z, q0, q1⟩ := barrier_clip t s j i ht (by linarith)
      (by linarith) hj rel
    have e := along r hr hr'
    rw [z] at e
    obtain ⟨eq, ex | ey⟩ := avoidA _ e
      ⟨_, q0, q1, by apply Prod.ext <;> simp only [mix] <;> ring⟩
    · have a' := ex.symm.trans eq
      obtain ⟨e₁,e₂⟩ := barrier_unique hd (hx.symm.trans (a'.trans ea))
      exact ⟨by linarith, Or.inl a'⟩
    · have l0 := (barrier_unique hd (hy.symm.trans ((ey.symm.trans eq).trans ea))).2
      rw [l0, mul_zero, add_zero] at et
      exact False.elim (ht.not_ge (et.le.trans
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) hj)))

theorem barrier (v a b x y : Pt) (ne : turn a v b ≠ 0)
    (avoidA : ∀ z, seg x y z → seg v a z → z = a ∧ (z = x ∨ z = y))
    (avoidB : ∀ z, seg x y z → seg v b z → z = b ∧ (z = x ∨ z = y))
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s+t ≤ 1)
    (hit : seg x y (mix v a b s t))
    (notAB : ¬ ((x=a ∧ y=b) ∨ (x=b ∧ y=a))) :
    ∃ u w : ℝ, 0 < u ∧ 0 < w ∧ u+w ≤ s+t ∧
      (x = mix v a b u w ∨ y = mix v a b u w) := by
  have hd : turn v a b ≠ 0 := by
    rw [show turn v a b = -turn a v b by unfold turn; ring]
    exact neg_ne_zero.mpr ne
  obtain ⟨i,j,hx⟩ := barrier_coords v a b x hd
  obtain ⟨k,l,hy⟩ := barrier_coords v a b y hd
  obtain ⟨p, hp, hp', ep⟩ := hit
  have hit' : seg x y (mix v a b s t) := ⟨p,hp,hp',ep⟩
  have e : mix v a b s t = mix v a b ((1-p)*i+p*k) ((1-p)*j+p*l) := by
    rw [ep, hx, hy]
    apply Prod.ext <;> simp only [mix] <;> ring
  obtain ⟨es, et⟩ := barrier_unique hd e
  by_cases p0 : p = 0
  · subst p
    exact ⟨s,t,hs,ht,le_rfl,Or.inl (by simpa using ep.symm)⟩
  by_cases p1 : p = 1
  · subst p
    exact ⟨s,t,hs,ht,le_rfl,Or.inr (by simpa using ep.symm)⟩
  have pp : 0 < p := lt_of_le_of_ne hp (Ne.symm p0)
  have qq : 0 < 1-p := sub_pos.mpr (lt_of_le_of_ne hp' p1)
  have decomp : (1-p)*(i+j-(s+t)) + p*(k+l-(s+t)) = 0 := by linarith
  have left := barrier_end v a b x y hd avoidA avoidB s t i j k l p hs ht hst hit'
    hx hy hp' es et
  have right := barrier_end v a b y x hd
    (fun z hz h => (avoidA z (barrier_reverse hz) h).imp_right Or.symm)
    (fun z hz h => (avoidB z (barrier_reverse hz) h).imp_right Or.symm)
    s t k l i j (1-p) hs ht hst (barrier_reverse hit') hy hx (by linarith)
    (by linarith) (by linarith)
  by_cases lc : i+j ≤ s+t
  · rcases left lc with ⟨hi,hj⟩ | ⟨hl, xl⟩
    · exact ⟨i,j,hi,hj,lc,Or.inl hx⟩
    have rc : k+l ≤ s+t := by
      by_contra! h
      linarith [mul_pos pp (sub_pos.mpr h), mul_nonneg qq.le (show 0 ≤ i+j-(s+t) by linarith)]
    rcases right rc with ⟨hk,hl⟩ | ⟨_, yr⟩
    · exact ⟨k,l,hk,hl,rc,Or.inr hy⟩
    have same : x = y := by
      rcases xl with ex | ex <;> rcases yr with ey | ey <;> grind
    exact ⟨s,t,hs,ht,le_rfl,Or.inl (by
      rw [ep, ← same]
      apply Prod.ext <;> dsimp <;> ring)⟩
  · have rc : k+l < s+t := by
      by_contra! h
      linarith [mul_pos qq (sub_pos.mpr (lt_of_not_ge lc)), mul_nonneg pp.le (sub_nonneg.mpr h)]
    rcases right rc.le with ⟨hk,hl⟩ | ⟨h,_⟩
    · exact ⟨k,l,hk,hl,rc.le,Or.inr hy⟩
    · linarith

private lemma near_strict {x y z : Pt} (hz : seg x y z) (hx : z ≠ x) (hy : z ≠ y) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ z = ((1-r)*x.1+r*y.1, (1-r)*x.2+r*y.2) := by
  obtain ⟨r, h₀, h₁, e⟩ := hz
  refine ⟨r, lt_of_le_of_ne h₀ ?_, lt_of_le_of_ne h₁ ?_, e⟩
  · rintro h
    subst r
    exact hx (by simpa using e)
  · rintro h
    subst r
    exact hy (by simpa using e)

private lemma near_off_sides {v a b z : Pt} (hd : turn v a b ≠ 0)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hz : z = mix v a b s t) :
    ¬ seg v a z ∧ ¬ seg v b z := by
  constructor
  · rintro ⟨q, _, _, e⟩
    have h : z = mix v a b q 0 := by
      rw [e]
      apply Prod.ext <;> simp only [mix] <;> ring
    exact ht.ne' (barrier_unique hd (hz.symm.trans h)).2
  · rintro ⟨q, _, _, e⟩
    have h : z = mix v a b 0 q := by
      rw [e]
      apply Prod.ext <;> simp only [mix] <;> ring
    exact hs.ne' (barrier_unique hd (hz.symm.trans h)).1

theorem first_hit {V : Type} (p : V → Pt) (a v b : V) (m : List V)
    (ne : turn (p a) (p v) (p b) ≠ 0)
    (hit : ∃ w ∈ m, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s+t ≤ 1 ∧ p w = mix (p v) (p a) (p b) s t) :
    ∃ w ∈ m, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ p w = mix (p v) (p a) (p b) s t ∧
      ∀ z : Pt, seg (p v) (p w) z → z ≠ p v → z ≠ p w →
        (¬ seg (p v) (p a) z) ∧ (¬ seg (p v) (p b) z) ∧
        ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x+y ≤ 1 ∧ z = mix (p v) (p a) (p b) x y ∧
          ¬ ∃ q ∈ m, ∃ u r : ℝ, 0 < u ∧ 0 < r ∧ u+r ≤ x+y ∧
            p q = mix (p v) (p a) (p b) u r := by
  classical
  have hd : turn (p v) (p a) (p b) ≠ 0 := by
    rw [show turn (p v) (p a) (p b) = -turn (p a) (p v) (p b) by unfold turn; ring]
    exact neg_ne_zero.mpr ne
  choose S T coord using fun w : V => barrier_coords (p v) (p a) (p b) (p w) hd
  let W := m.toFinset.filter fun w => 0 < S w ∧ 0 < T w ∧ S w + T w ≤ 1
  have valid (q : V) (hq : q ∈ m) (u r : ℝ) (hu : 0 < u) (hr : 0 < r)
      (hur : u+r ≤ 1) (e : p q = mix (p v) (p a) (p b) u r) :
      q ∈ W ∧ S q + T q = u+r := by
    obtain ⟨eu, er⟩ := barrier_unique hd ((coord q).symm.trans e)
    refine ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq, ?_⟩, by rw [eu, er]⟩
    rw [eu, er]
    exact ⟨hu, hr, hur⟩
  obtain ⟨q, hq, u, r, hu, hr, hur, e⟩ := hit
  have existsW : W.Nonempty := ⟨q, (valid q hq u r hu hr hur e).1⟩
  obtain ⟨w, hw, least⟩ := W.exists_min_image (fun k => S k + T k) existsW
  obtain ⟨wm, hs, ht, bound⟩ := Finset.mem_filter.mp hw
  refine ⟨w, List.mem_toFinset.mp wm, S w, T w, hs, ht, coord w, ?_⟩
  intro z hz nv nw
  obtain ⟨c, hc, hc', zc⟩ := near_strict hz nv nw
  have eq : z = mix (p v) (p a) (p b) (c*S w) (c*T w) := by
    rw [zc, coord w]
    apply Prod.ext <;> simp only [mix] <;> ring
  have lt : c*S w + c*T w < S w + T w := by
    rw [← mul_add]
    exact mul_lt_of_lt_one_left (add_pos hs ht) hc'
  have cs := mul_pos hc hs
  have ct := mul_pos hc ht
  obtain ⟨offA, offB⟩ := near_off_sides hd cs ct eq
  refine ⟨offA, offB, _, _, cs, ct, lt.le.trans bound, eq, ?_⟩
  rintro ⟨k, hk, i, j, hi, hj, hij, ek⟩
  obtain ⟨mem, score⟩ := valid k hk i j hi hj (hij.trans (lt.le.trans bound)) ek
  exact lt.not_ge ((least k mem).trans (score.le.trans hij))

theorem chord_hit (v a b z : Pt) (ne : turn a v b ≠ 0) (h : seg a b z)
    (ha : z ≠ a) (hb : z ≠ b) :
    ¬ seg v a z ∧ ¬ seg v b z ∧
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s+t ≤ 1 ∧ z = mix v a b s t := by
  have hd : turn v a b ≠ 0 := by
    rw [show turn v a b = -turn a v b by unfold turn; ring]
    exact neg_ne_zero.mpr ne
  obtain ⟨r, hr, hr', e⟩ := near_strict h ha hb
  have eq : z = mix v a b (1-r) r := by
    rw [e]
    apply Prod.ext <;> simp only [mix] <;> ring
  have hs := sub_pos.mpr hr'
  obtain ⟨offA, offB⟩ := near_off_sides hd hs hr eq
  exact ⟨offA, offB, 1-r, r, hs, hr, by linarith, eq⟩

/- In coordinates (r,u) a rising edge crosses the ray u = 0, r ≤ 0 if its
intersection has nonpositive numerator. A vertex on the ray is classified
on the lower side, so the upward and downward crossings use the same rule. -/
private noncomputable def rayDet (u r : Pt → ℝ) (x y : Pt) : ℝ :=
  r x * u y - r y * u x

private def rayPass (u r : Pt → ℝ) (x y : Pt) : Prop :=
  u x ≤ 0 ∧ 0 < u y ∧ rayDet u r x y ≤ 0

open scoped Classical in
private noncomputable def raySign (u r : Pt → ℝ) (x y : Pt) : ℤ :=
  (if rayPass u r x y then 1 else 0) - (if rayPass u r y x then 1 else 0)

private lemma rayPass_bound {u r : Pt → ℝ} {x y z : Pt}
    (area : 0 < rayDet u r x y + rayDet u r y z + rayDet u r z x)
    (cross : rayPass u r x y) :
    raySign u r x y + raySign u r y z + raySign u r z x ≤ 0 := by
  obtain ⟨hx, hy, hd⟩ := cross
  have den : 0 < u y - u x := sub_pos.mpr (hx.trans_lt hy)
  have nyz : ¬rayPass u r y z := fun h => hy.not_ge h.1
  have nzx : ¬rayPass u r z x := fun h => h.2.1.not_ge hx
  have nxy : ¬rayPass u r y x := fun h => hy.not_ge h.1
  have xy : rayPass u r x y := ⟨hx, hy, hd⟩
  rcases le_or_gt (u z) 0 with hz | hz
  · have zy : rayPass u r z y := by
      refine ⟨hz, hy, nonpos_of_mul_nonpos_right ?_ den⟩
      calc
        _ = (u y - u z) * rayDet u r x y -
            u y * (rayDet u r x y + rayDet u r y z + rayDet u r z x) := by
          unfold rayDet
          ring
        _ ≤ 0 := sub_nonpos.mpr
          ((mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hz.trans hy.le)) hd).trans
            (mul_nonneg hy.le area.le))
    simp only [raySign, if_pos xy, if_neg nxy, if_neg nyz, if_pos zy, if_neg nzx]
    split <;> norm_num
  · have xz : rayPass u r x z := by
      refine ⟨hx, hz, nonpos_of_mul_nonpos_right ?_ den⟩
      calc
        _ = (u z - u x) * rayDet u r x y +
            u x * (rayDet u r x y + rayDet u r y z + rayDet u r z x) := by
          unfold rayDet
          ring
        _ ≤ 0 := add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hx.trans hz.le)) hd)
          (mul_nonpos_of_nonpos_of_nonneg hx area.le)
    simp only [raySign, if_pos xy, if_neg nxy, if_neg nyz, if_pos xz, if_neg nzx]
    split <;> norm_num

private lemma raySign_cycle (u r : Pt → ℝ) (x y z : Pt)
    (area : 0 < rayDet u r x y + rayDet u r y z + rayDet u r z x) :
    raySign u r x y + raySign u r y z + raySign u r z x ≤ 0 := by
  by_cases xy : rayPass u r x y
  · exact rayPass_bound area xy
  by_cases yz : rayPass u r y z
  · have h := rayPass_bound (z := x) (by linarith only [area]) yz
    omega
  by_cases zx : rayPass u r z x
  · have h := rayPass_bound (z := y) (by linarith only [area]) zx
    omega
  simp only [raySign, if_neg xy, if_neg yz, if_neg zx]
  split_ifs <;> norm_num

private lemma rayPass_param {u r : Pt → ℝ} {x y : Pt} (cross : rayPass u r x y) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      (1-s) * u x + s * u y = 0 ∧ (1-s) * r x + s * r y ≤ 0 := by
  obtain ⟨hx, hy, hd⟩ := cross
  have den : 0 < u y - u x := sub_pos.mpr (hx.trans_lt hy)
  let s := -u x / (u y - u x)
  have eq : s * (u y - u x) = -u x := div_mul_cancel₀ _ den.ne'
  refine ⟨s, div_nonneg (neg_nonneg.mpr hx) den.le, (div_le_one den).mpr (by linarith),
    by linarith only [eq], nonpos_of_mul_nonpos_right ?_ den⟩
  calc
    _ = rayDet u r x y := by
      unfold rayDet
      linear_combination (r y - r x) * eq
    _ ≤ 0 := hd

private lemma raySign_param {u r : Pt → ℝ} {x y : Pt} (hit : raySign u r x y ≠ 0) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      (1-s) * u x + s * u y = 0 ∧ (1-s) * r x + s * r y ≤ 0 := by
  by_cases xy : rayPass u r x y
  · exact rayPass_param xy
  have yx : rayPass u r y x := by
    by_contra hy
    exact hit (by simp [raySign, xy, hy])
  obtain ⟨s, lo, hi, h, g⟩ := rayPass_param yx
  exact ⟨1-s, sub_nonneg.mpr hi, by linarith, by linarith only [h], by linarith only [g]⟩

theorem ray_weight (a v b : Pt) (ha : v.1 < a.1) (hb : v.1 < b.1)
    (ne : turn a v b ≠ 0) :
    ∃ w : Pt → Pt → ℤ, (∀ x y, w x y = - w y x) ∧ w a b = 1 ∧
      (∀ x y z, turn a v b * turn x y z < 0 → w x y + w y z + w z x ≤ 0) ∧
      ∀ x y, v.1 < x.1 → v.1 < y.1 → w x y ≠ 0 →
        ∃ t : ℝ, 0 < t ∧ 2*t ≤ 1 ∧ seg x y (mix v a b t t) := by
  -- The median direction (X,Y) has X > 0. Use the first coordinate to
  -- measure progress on this line, and signed area to distinguish its sides.
  let X := a.1 - v.1 + (b.1 - v.1)
  let Y := a.2 - v.2 + (b.2 - v.2)
  let D := -turn a v b
  let u (x : Pt) := D * (X * (x.2-v.2) - Y * (x.1-v.1))
  let r (x : Pt) := 2 * (x.1-v.1) - X
  have hX : 0 < X := add_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hD : D ≠ 0 := neg_ne_zero.mpr ne
  refine ⟨raySign u r, ?_, ?_, ?_, ?_⟩
  · intro x y
    unfold raySign
    exact (neg_sub _ _).symm
  · have ua : u a = -(D^2) := by
      have e : X * (a.2-v.2) - Y * (a.1-v.1) = -D := by unfold X Y D turn; ring
      unfold u
      rw [e]
      ring
    have ub : u b = D^2 := by
      have e : X * (b.2-v.2) - Y * (b.1-v.1) = D := by unfold X Y D turn; ring
      unfold u
      rw [e, sq]
    have h : 0 < u b := ub.symm ▸ sq_pos_of_ne_zero hD
    have pass : rayPass u r a b := by
      refine ⟨ua.le.trans (neg_nonpos.mpr (sq_nonneg _)), h, le_of_eq ?_⟩
      rw [rayDet, ua, ub]
      unfold r X
      ring
    have rev : ¬ rayPass u r b a := fun g => h.not_ge g.1
    simp [raySign, pass, rev]
  · intro x y z neg
    apply raySign_cycle
    have orient : 0 < D * turn x y z := by
      rw [show D = -turn a v b from rfl, neg_mul]
      exact neg_pos.mpr neg
    calc
      0 < 2 * X * (D * turn x y z) := mul_pos (by positivity) orient
      _ = _ := by unfold rayDet r u turn; ring
  · intro x y hx hy hit
    obtain ⟨s, lo, hi, hu, hr⟩ := raySign_param hit
    let px := (1-s)*x.1+s*y.1
    let py := (1-s)*x.2+s*y.2
    have hp : v.1 < px := by
      rcases le_total x.1 y.1 with le | le
      · exact hx.trans_le (by unfold px; nlinarith only [mul_nonneg lo (sub_nonneg.mpr le)])
      · exact hy.trans_le (by unfold px; nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr le)])
    have upper : 2 * (px-v.1) ≤ X := by
      unfold r at hr
      unfold px
      linarith only [hr]
    have axis : X * (py-v.2) - Y * (px-v.1) = 0 := by
      apply (mul_eq_zero.mp (show D * (X * (py-v.2) - Y * (px-v.1)) = 0 from ?_)).resolve_left hD
      unfold px py
      unfold u at hu
      linarith only [hu]
    let t := (px-v.1)/X
    have ht : t * X = px-v.1 := div_mul_cancel₀ _ hX.ne'
    have ht' : t * Y = py-v.2 := by
      apply mul_left_cancel₀ hX.ne'
      linear_combination Y * ht - axis
    refine ⟨t, div_pos (sub_pos.mpr hp) hX, ?_, s, lo, hi, ?_⟩
    · exact (mul_le_mul_iff_left₀ hX).mp (by rw [mul_assoc, ht, one_mul]; exact upper)
    · apply Prod.ext
      · change v.1 + t*(a.1-v.1) + t*(b.1-v.1) = px
        unfold X at ht
        linarith only [ht]
      · change v.2 + t*(a.2-v.2) + t*(b.2-v.2) = py
        unfold Y at ht'
        linarith only [ht']

theorem add_clear {V : Type} (p : V → Pt) (E F : List (V × V)) (a b : V)
    (cl : clean p E) (sub : F ⊆ E) (startA : ∃ z, (a, z) ∈ E)
    (startB : ∃ z, (b, z) ∈ E)
    (free : ∀ e ∈ E, ∀ z, seg (p a) (p b) z → seg (p e.1) (p e.2) z →
      z = p a ∨ z = p b) : clean p ((a, b) :: F) := by
  have endpoint {e : V × V} (he : e ∈ E) {x : V} (start : ∃ y, (x, y) ∈ E)
      (hx : seg (p e.1) (p e.2) (p x)) : p x = p e.1 ∨ p x = p e.2 := by
    obtain ⟨y, hy⟩ := start
    by_cases h : e = (x, y)
    · subst e
      exact Or.inl rfl
    exact cl e he (x, y) hy h (p x) hx (seg_from ..)
  intro e he f hf hne z hz hz'
  rcases List.mem_cons.mp he with rfl | he
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact (hne rfl).elim
    exact free f (sub hf) z hz hz'
  rcases List.mem_cons.mp hf with rfl | hf
  · rcases free e (sub he) z hz' hz with rfl | rfl
    · exact endpoint (sub he) startA hz
    · exact endpoint (sub he) startB hz
  exact cl e (sub he) f (sub hf) hne z hz hz'

theorem split_tri {V : Type} (p : V → Pt) (a v b w : V) (l r : List V) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (eq : p w = mix (p v) (p a) (p b) s t)
    (left : Tri p (border w v b l) (turn (p w) (p v) (p b)))
    (right : Tri p (border a v w r) (turn (p a) (p v) (p w))) :
    Tri p (border a v b (l ++ w :: r)) (turn (p a) (p v) (p b)) := by
  obtain ⟨L, lenL, posL, costL⟩ := left
  obtain ⟨R, lenR, posR, costR⟩ := right
  refine ⟨L ++ R, ?_, ?_, ?_⟩
  · simp only [border, List.length_cons, List.length_append, trail_length] at lenL lenR ⊢
    omega
  · intro q hq
    rcases List.mem_append.mp hq with h | h
    · have scale : turn (p w) (p v) (p b) = s * turn (p a) (p v) (p b) := by
        rw [eq]
        simp only [turn, mix]
        ring
      have hpos := posL q h
      rw [scale, mul_assoc] at hpos
      exact pos_of_mul_pos_right hpos hs.le
    · have scale : turn (p a) (p v) (p w) = t * turn (p a) (p v) (p b) := by
        rw [eq]
        simp only [turn, mix]
        ring
      have hpos := posR q h
      rw [scale, mul_assoc] at hpos
      exact pos_of_mul_pos_right hpos ht.le
  · intro f hf
    rw [List.map_append, List.sum_append, ← costL f hf, ← costR f hf]
    simp only [cost, border, trail_cut, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append]
    linarith only [hf v w]

theorem clip_tri {V : Type} (p : V → Pt) (a v b : V) (m : List V)
    (ha : (p v).1 < (p a).1) (hb : (p v).1 < (p b).1)
    (ne : turn (p a) (p v) (p b) ≠ 0)
    (far : ∀ e ∈ trail b m a, (p v).1 < (p e.1).1 ∧ (p v).1 < (p e.2).1 ∧
      ∀ t : ℝ, 0 < t → 2*t ≤ 1 → ¬ seg (p e.1) (p e.2) (mix (p v) (p a) (p b) t t))
    (prev : ∃ σ, Tri p ((a,b)::trail b m a) σ) :
    Tri p (border a v b m) (turn (p a) (p v) (p b)) := by
  obtain ⟨σ, T, size, oriented, value⟩ := prev
  obtain ⟨w, skew, chord, reverse, hit⟩ := ray_weight (p a) (p v) (p b) ha hb ne
  let W (i j : V) := w (p i) (p j)
  have head (f : V → V → ℤ) (i j : V) (E : List (V × V)) :
      cost f ((i,j)::E) = f i j + cost f E := by simp [cost]
  have outside : cost W (trail b m a) = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
    obtain ⟨left, right, miss⟩ := far e he
    by_contra h
    obtain ⟨t, lo, hi, hs⟩ := hit (p e.1) (p e.2) left right h
    exact miss t lo hi hs
  -- The old boundary has weight one, so some old face has positive weight.
  have positive : (T.map (fun _ => (0 : ℤ))).sum < (T.map (faceCost W)).sum := by
    rw [← value W (fun i j => skew (p i) (p j)), head, outside]
    simp [W, chord]
  obtain ⟨t, ht, hpos⟩ := List.exists_lt_of_sum_lt (fun _ => (0 : ℤ)) (faceCost W) positive
  let τ := turn (p a) (p v) (p b)
  let area (s : V × V × V) := turn (p s.1) (p s.2.1) (p s.2.2)
  have old : 0 < σ * area t := oriented t ht
  have aligned : 0 < τ * area t := by
    apply lt_of_le_of_ne _ (mul_ne_zero ne (right_ne_zero_of_mul old.ne')).symm
    exact le_of_not_gt fun neg =>
      hpos.not_ge (reverse (p t.1) (p t.2.1) (p t.2.2) neg)
  refine ⟨(a,v,b)::T, ?_, ?_, ?_⟩
  · simp only [border, List.length_cons] at size ⊢
    omega
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact mul_self_pos.mpr ne
    change 0 < τ * area s
    have hσ : 0 < σ * area s := oriented s hs
    apply pos_of_mul_pos_left _ (sq_nonneg (σ * area t))
    rw [show τ * area s * (σ * area t)^2 = (τ * area t) * (σ * area t) * (σ * area s) by ring]
    exact mul_pos (mul_pos aligned old) hσ
  · intro f hf
    rw [border, head, head, List.map_cons, List.sum_cons, ← value f hf, head]
    change f a v + (f v b + cost f (trail b m a)) =
      (f a v + f v b + f b a) + (f a b + cost f (trail b m a))
    rw [hf b a]
    omega

variable {V : Type} {p : V → Pt}

private theorem tail_inside {a b v : V} {m : List V} (e : V × V)
    (he : e ∈ trail b m a)
    (inj : Function.Injective fun i => (p i).1)
    (nd : (v::a::b::m).Nodup) (nm : m ≠ [])
    (low : ∀ z ∈ a::b::m, (p v).1 < (p z).1)
    (cl : clean p (border a v b m)) (ne : turn (p a) (p v) (p b) ≠ 0)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s+t ≤ 1)
    (hit : seg (p e.1) (p e.2) (mix (p v) (p a) (p b) s t)) :
    ∃ q ∈ m, ∃ u w : ℝ, 0 < u ∧ 0 < w ∧ u+w ≤ s+t ∧ p q = mix (p v) (p a) (p b) u w := by
  obtain ⟨hx,hy⟩ := tail_pair he
  have fx := low e.1 (List.mem_cons_of_mem _ hx)
  have fy := low e.2 (by simp only [List.mem_cons] at hy ⊢; tauto)
  have na : e.1 ≠ a := fun h => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (h ▸ hx)
  have en : e ∈ border a v b m := by simp [border,he]
  have av : (a,v) ∈ border a v b m := by simp [border]
  have vb : (v,b) ∈ border a v b m := by simp [border]
  have ea : e ≠ (a,v) := by rintro rfl; exact lt_irrefl _ fy
  have eb : e ≠ (v,b) := by rintro rfl; exact lt_irrefl _ fx
  have nv {z} (u : z = p e.1 ∨ z = p e.2) : z ≠ p v := by
    rintro rfl
    exact u.elim (fun h => fx.ne (congrArg Prod.fst h)) (fun h => fy.ne (congrArg Prod.fst h))
  have sideA (z) (h : seg (p e.1) (p e.2) z) (g : seg (p v) (p a) z) :
      z = p a ∧ (z = p e.1 ∨ z = p e.2) := by
    have d := cl _ en _ av ea _ h (seg_swap g)
    exact ⟨(cl _ av _ en ea.symm _ (seg_swap g) h).resolve_right (nv d),d⟩
  have sideB (z) (h : seg (p e.1) (p e.2) z) (g : seg (p v) (p b) z) :
      z = p b ∧ (z = p e.1 ∨ z = p e.2) := by
    have d := cl _ en _ vb eb _ h g
    exact ⟨(cl _ vb _ en eb.symm _ g h).resolve_left (nv d),d⟩
  have ip : Function.Injective p := fun _ _ h => inj (congrArg Prod.fst h)
  have notAB : ¬ ((p e.1 = p a ∧ p e.2 = p b) ∨ (p e.1 = p b ∧ p e.2 = p a)) := by
    rintro (u|u)
    · exact na (ip u.1)
    have et : e = (b,a) := Prod.ext (ip u.1) (ip u.2)
    subst e
    cases m with
    | nil => contradiction
    | cons c l =>
      have cn : a ∉ b::c::l := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
      have bn : b ∉ c::l := (List.nodup_cons.mp (List.nodup_cons.mp
        (List.nodup_cons.mp nd).2).2).1
      simp only [trail,List.mem_cons] at he
      rcases he with h | h
      · have ca : a = c := congrArg Prod.snd h
        exact cn (by simp [ca])
      · exact bn (tail_pair h).1
  obtain ⟨u,w,hu,hw,huw,h⟩ :=
    barrier _ _ _ _ _ ne sideA sideB s t hs ht hst hit notAB
  have nonA : p a ≠ mix (p v) (p a) (p b) u w := by
    intro z
    have r := congrArg (turn (p v) (p a)) z
    apply (mul_ne_zero hw.ne' ne)
    unfold turn mix at *
    dsimp at r
    linarith only [r]
  have nonB : p b ≠ mix (p v) (p a) (p b) u w := by
    intro z
    have r := congrArg (turn (p v) (p b)) z
    apply (mul_ne_zero hu.ne' ne)
    unfold turn mix at *
    dsimp at r
    linarith only [r]
  rcases h with h|h
  · exact ⟨e.1,(List.mem_cons.mp hx).resolve_left (fun d => nonB (d ▸ h)),u,w,hu,hw,huw,h⟩
  · exact ⟨e.2,(List.mem_cons.mp hy).resolve_left (fun d => nonA (d ▸ h)),u,w,hu,hw,huw,h⟩

/-- Use the least first coordinate as the tip. A nonempty corner is split
    at the first vertex reached by a line parallel to the opposite chord.
    An empty corner can be removed, rotating the shorter polygon before
    applying induction. In each case retain the sign at the old tip. -/
private theorem triangulate {V : Type} (p : V → Pt)
    (inj : Function.Injective fun i => (p i).1)
    (n : ℕ) (a v b : V) (m : List V) (len : m.length = n)
    (nd : (v::a::b::m).Nodup)
    (low : ∀ z ∈ a::b::m, (p v).1 < (p z).1)
    (cl : clean p (border a v b m)) :
    Tri p (border a v b m) (turn (p a) (p v) (p b)) := by
  classical
  induction n using Nat.strong_induction_on generalizing a v b m with
  | h n ih =>
    have ne := corner_turn inj nd low cl
    have ha := low a (by simp)
    have hb := low b (by simp)
    by_cases nm : m = []
    · subst m
      exact ⟨[(a,v,b)], rfl, by simpa using ne,
        fun w _ => by simp [cost,faceCost,border,trail,add_assoc]⟩
    have blocked := fun e he => tail_inside e he inj nd nm low cl ne
    have start (z : V) (hz : z ∈ b::m) : ∃ u, (z,u) ∈ border a v b m := by
      obtain ⟨u,h⟩ := trail_start _ a hz
      exact ⟨u,by simp [border,h]⟩
    by_cases hit : ∃ w ∈ m, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s+t ≤ 1 ∧
        p w = mix (p v) (p a) (p b) s t
    · obtain ⟨w,wm,s,t,hs,ht,eq,early⟩ := first_hit p a v b m ne hit
      have free (e) (he : e ∈ border a v b m) (z : Pt)
          (hz : seg (p v) (p w) z) (h : seg (p e.1) (p e.2) z) :
          z = p v ∨ z = p w := by
        by_contra! bad
        obtain ⟨ra,rb,x,y,hx,hy,hxy,rfl,empty⟩ := early z hz bad.1 bad.2
        simp only [border,List.mem_cons] at he
        rcases he with rfl|rfl|he
        · exact ra (seg_swap h)
        · exact rb h
        · exact empty (blocked e he x y hx hy hxy h)
      have sv : ∃ z, (v,z) ∈ border a v b m := ⟨b,by simp [border]⟩
      have sw := start w (List.mem_cons_of_mem _ wm)
      obtain ⟨l,r,rfl⟩ := List.append_of_mem wm
      have clL : clean p (border w v b l) := by
        apply add_clear p _ _ _ _ cl _ sw sv
        · intro e he z hz h
          exact (free e he z (seg_swap hz) h).symm
        · intro e he
          simp only [border,trail_cut,List.mem_cons,List.mem_append] at he ⊢
          tauto
      have clR : clean p (border a v w r) := by
        have h : clean p ((v,w)::(a,v)::trail w r a) := by
          apply add_clear p _ _ _ _ cl _ sv sw free
          intro e he
          simp only [border,trail_cut,List.mem_cons,List.mem_append] at he ⊢
          tauto
        exact change_order (List.Perm.swap _ _ _) h
      have nod : (v::w::a::b::(l++r)).Nodup := by
        have h := List.perm_middle (a := w) (l₁ := a::b::l) (l₂ := r)
        exact (h.cons v).nodup_iff.mp nd
      have left : (v::w::b::l).Nodup := by
        have h := (List.sublist_cons_of_sublist a
          (List.Sublist.cons_cons b (List.sublist_append_left l r)))
        exact nod.sublist (h.cons_cons w |>.cons_cons v)
      have right : (v::a::w::r).Nodup := by
        have h := (List.Perm.swap a w (b::(l++r))).cons v
        have h' : (v::a::w::b::(l++r)).Nodup := h.nodup_iff.mp nod
        exact h'.sublist ((((List.sublist_append_right l r).cons b).cons_cons w).cons_cons a |>.cons_cons v)
      have minL (z) (hz : z ∈ w::b::l) : (p v).1 < (p z).1 := by
        apply low
        simp only [List.mem_cons,List.mem_append] at hz ⊢
        tauto
      have minR (z) (hz : z ∈ a::w::r) : (p v).1 < (p z).1 := by
        apply low
        simp only [List.mem_cons,List.mem_append] at hz ⊢
        tauto
      simp only [List.length_append,List.length_cons] at len
      exact split_tri p a v b w l r s t hs ht eq
        (ih l.length (by omega) w v b l rfl left minL clL)
        (ih r.length (by omega) a v w r rfl right minR clR)
    · have clear (e) (he : e ∈ border a v b m) (z : Pt)
          (hz : seg (p a) (p b) z) (h : seg (p e.1) (p e.2) z) :
          z = p a ∨ z = p b := by
        by_contra! bad
        obtain ⟨ra,rb,s,t,hs,ht,hst,rfl⟩ := chord_hit _ _ _ _ ne hz bad.1 bad.2
        simp only [border,List.mem_cons] at he
        rcases he with rfl|rfl|he
        · exact ra (seg_swap h)
        · exact rb h
        · obtain ⟨w,hw,u,q,hu,hq,total,eq⟩ := blocked e he s t hs ht hst h
          exact hit ⟨w,hw,u,q,hu,hq,total.trans hst,eq⟩
      have reduced : clean p ((a,b)::trail b m a) :=
        add_clear p _ _ a b cl (by intro e he; simp [border,he])
          ⟨v,by simp [border]⟩ (start b (by simp)) clear
      apply clip_tri p a v b m ha hb ne
      · intro e he
        obtain ⟨h1,h2⟩ := tail_pair he
        refine ⟨low _ (List.mem_cons_of_mem _ h1),low _ ?_,?_⟩
        · simp only [List.mem_cons] at h2 ⊢
          tauto
        · intro t ht ht' hz
          have le : t+t ≤ 1 := by linarith
          obtain ⟨w,hw,u,q,hu,hq,total,eq⟩ := blocked e he t t ht ht le hz
          exact hit ⟨w,hw,u,q,hu,hq,total.trans le,eq⟩
      · have size : 3 ≤ (a::b::m).length := by
          have := List.length_pos_of_ne_nil nm
          simp only [List.length_cons]; omega
        obtain ⟨i,j,k,l,perm,sz,nod,small⟩ :=
          normalize_rim inj _ size (List.nodup_cons.mp nd).2
        have smaller : l.length < n := by simp only [List.length_cons] at sz; omega
        have h := ih l.length smaller i j k l rfl nod small (change_order perm reduced)
        exact ⟨_, change_tri_order perm.symm h⟩

theorem solve_all {V : Type} (p : V → Pt)
    (inj : Function.Injective fun i => (p i).1) : SimpleClaim p := by
  intro x l len nd cl
  obtain ⟨a,v,b,m,perm,_,nod,low⟩ := normalize_rim inj (x::l) (by simp; omega) nd
  have h := triangulate p inj m.length a v b m rfl nod low (change_order perm cl)
  exact ⟨_,change_tri_order perm.symm h⟩

end EarChain

namespace EarChain
open Relation
abbrev Z := ℤ × ℤ
def liftZ (x : Z) : Pt := (x.1,x.2)
def detZ (u v : Z) := u.1*v.2-v.1*u.2
def Step (l l' : List (Z × Z)) : Prop :=
  ∃ pre post s t r, l=pre++[(s,t)]++post ∧ l'=pre++[(s,r),(r,t)]++post ∧
    0 < detZ s t-detZ s r-detZ r t

variable {a b : Z} {m : List Z}

lemma startNot (nd : (a::m++[b]).Nodup) {u v : Z}
    (h : (u,v) ∈ trail a m b) : v ≠ a ∧ u ≠ b := by
  obtain ⟨h₁,h₂⟩ := tail_pair h
  simp only [List.mem_cons] at h₁ h₂
  simp only [List.cons_append,List.nodup_cons,List.mem_append,List.mem_singleton,
    List.nodup_append] at nd
  grind

lemma noInverse (nd : (a::m++[b]).Nodup) {u v : Z}
    (h : (u,v) ∈ trail a m b) : (v,u) ∉ trail a m b := by
  intro r
  induction m generalizing a with
  | nil => simp [trail] at h r; simp at nd; grind
  | cons t m ih =>
    have g := startNot nd h
    have j := startNot nd r
    simp only [trail,List.mem_cons,Prod.mk.injEq] at h r
    exact ih (List.nodup_cons.mp nd).2 (h.resolve_left (by grind)) (r.resolve_left (by grind))

def wt (l : List (Z × Z)) (u v : Z) : ℤ :=
  (if (u,v) ∈ l then 1 else 0) - (if (v,u) ∈ l then 1 else 0)

lemma allOne (nd : (a::m++[b]).Nodup) (ne : m ≠ []) :
    cost (wt (trail a m b)) (trail a m b ++ [(b,a)]) = m.length + (1:ℤ) := by
  let L := trail a m b
  have e : (L.map fun p => wt L p.1 p.2) = L.map (fun _ => (1:ℤ)) := by
    apply List.map_congr_left
    rintro ⟨u,v⟩ h
    have := noInverse nd h
    simp only [wt, L] at *
    simp [h,this]
  have h₁ : (b,a) ∉ L := fun h => (startNot nd h).1 rfl
  have h₂ : (a,b) ∉ L := by
    cases m with
    | nil => contradiction
    | cons x t =>
      intro h
      change (a,b) ∈ (a,x)::trail x t b at h
      have ⟨na,nb⟩ := List.nodup_cons.mp nd
      rcases List.mem_cons.mp h with h|h
      · have hh := (List.nodup_cons.mp nb).1
        simp at h hh
        grind
      · have z := (tail_pair h).1
        exact na (by simp at z ⊢;tauto)
  unfold cost
  rw [List.map_append,List.sum_append,e]
  have w : wt L b a = 0 := by simp [wt,h₁,h₂]
  have len : L.length = m.length + 1 := trail_length _ _ _
  change (L.map (fun _ => (1:ℤ))).sum + ([wt L b a] : List ℤ).sum = _
  simp [w,len]

lemma removeTwo {u v z : Z} (nd : (a::m++[b]).Nodup)
    (x : (u,v) ∈ trail a m b) (y : (v,z) ∈ trail a m b) :
    ∃ (t : List Z) (pre post : List (Z × Z)), t.length + 1 = m.length ∧ t.Sublist m ∧
       trail a m b = pre ++ [(u,v),(v,z)] ++ post ∧
       trail a t b = pre ++ [(u,z)] ++ post := by
  induction m generalizing a with
  | nil => simp [trail] at x y; simp at nd;grind
  | cons c m ih =>
    have nv := (startNot nd x).1
    simp only [trail,List.mem_cons,Prod.mk.injEq] at x y
    have hy := y.resolve_left (by grind)
    rcases x with ⟨rfl,rfl⟩|xx
    · cases m with
      | nil =>
        simp [trail] at hy
        subst z
        exact ⟨[],[],[],rfl,by simp,rfl,rfl⟩
      | cons w s =>
        have bad := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
        simp only [trail,List.mem_cons,Prod.mk.injEq] at hy
        have eq : z = w := by
          rcases hy with h|h
          · exact h.2
          · have hs := (tail_pair h).1
            exact (bad (by simp at hs ⊢;tauto)).elim
        subst z
        exact ⟨w::s,[],trail w s b,rfl,by simp,rfl,rfl⟩
    · obtain ⟨t,pre,post,len,sub,e,f⟩ := ih (List.nodup_cons.mp nd).2 xx hy
      exact ⟨c::t,(a,c)::pre,post,by simp [len],sub.cons_cons _,
        by simp [trail,e],by simp [trail,f]⟩

lemma rotateFace (L : List (Z × Z)) (x y z : Z)
    (h : 1 < faceCost (wt L) (x,y,z)) :
    ∃ u v w, (u,v) ∈ L ∧ (v,w) ∈ L ∧
    turn (liftZ u) (liftZ v) (liftZ w) = turn (liftZ x) (liftZ y) (liftZ z) ∧
    ∀ f : Z → Z → ℤ, faceCost f (x,y,z) = f u v + f v w + f w u := by
  have alt : ((x,y) ∈ L ∧ (y,z) ∈ L) ∨ ((y,z) ∈ L ∧ (z,x) ∈ L) ∨
      ((z,x) ∈ L ∧ (x,y) ∈ L) := by
    simp only [faceCost,wt] at h
    grind
  rcases alt with k|k|k
  · exact ⟨x,y,z,k.1,k.2,rfl,fun _ => rfl⟩
  · exact ⟨y,z,x,k.1,k.2,by unfold turn;ring,fun f => by simp only [faceCost];omega⟩
  · exact ⟨z,x,y,k.1,k.2,by unfold turn;ring,fun f => by simp only [faceCost];omega⟩

lemma loss (x y z : Z) :
    0 < turn (liftZ x) (liftZ y) (liftZ z) ↔ 0 < detZ x y-detZ x z-detZ z y := by
  have e : turn (liftZ x) (liftZ y) (liftZ z) =
      ((detZ x y-detZ x z-detZ z y : ℤ) : ℝ) := by
    simp [turn,liftZ,detZ]
    ring
  rw [e];norm_cast

/- Give the open arc weight one per forward edge, ignoring the chord.
   There are more arc edges than faces, so some face contains two forward
   edges. Delete it and the intervening vertex. The universal identity
   descends, even without proving simplicity again. The last face fixes
   the common sign, and unwinding the induction gives the ordered cuts. -/
lemma peel (σ : ℝ) (nd : (a::m++[b]).Nodup) (ne : m ≠ [])
    (h : Tri liftZ (trail a m b ++ [(b,a)]) σ)
    (side : ∀ z ∈ m, 0 < turn (liftZ a) (liftZ b) (liftZ z)) :
    σ < 0 ∧ ReflTransGen Step [(a,b)] (trail a m b) := by
  generalize hn : m.length = n
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    obtain ⟨T,len,sg,eq⟩ := h
    simp [trail_length] at len
    let w := wt (trail a m b)
    have val := eq w (by intro i j;unfold w wt;omega)
    rw [allOne nd ne] at val
    have exist : ∃ t ∈ T, 1 < faceCost w t := by
      by_contra! hn
      have le := (T.map (faceCost w)).sum_le_card_nsmul 1 (by intro i hi; obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hi;exact hn f hf)
      simp only [List.length_map,nsmul_eq_mul,mul_one] at le
      omega
    obtain ⟨⟨x,y,z⟩,mem,high⟩ := exist
    have sign := sg _ mem
    obtain ⟨u,v,r,uv,vr,rot,fr⟩ := rotateFace _ x y z high
    change 0 < σ * turn (liftZ x) (liftZ y) (liftZ z) at sign
    rw [← rot] at sign
    obtain ⟨t,pre,post,tl,sub,orig,rest⟩ := removeTwo nd uv vr
    have small : Tri liftZ (trail a t b ++ [(b,a)]) σ := by
      obtain ⟨l,s,rfl⟩ := List.mem_iff_append.mp mem
      refine ⟨l++s,?_,?_,?_⟩
      · simp [trail_length];simp at len;omega
      · intro e he
        exact sg e (by simp at he ⊢;tauto)
      · intro f hf
        have ee := eq f hf
        rw [orig] at ee
        simp only [cost,List.map_append,List.map_cons,List.map_nil,List.sum_append,
          List.sum_cons,List.sum_nil,fr] at ee
        rw [rest]
        simp only [cost,List.map_append,List.map_cons,List.map_nil,List.sum_append,
          List.sum_cons,List.sum_nil]
        have := hf u r
        omega
    have previous : σ < 0 ∧ ReflTransGen Step [(a,b)] (trail a t b) := by
      by_cases ht : t = []
      · subst t
        obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (show m.length = 1 by simpa using tl.symm)
        have sc := side c (by simp)
        simp only [trail,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at uv vr
        simp at nd
        obtain ⟨rfl,rfl,rfl⟩ : u = a ∧ v = c ∧ r = b := by grind
        have hturn : turn (liftZ u) (liftZ v) (liftZ r) < 0 := by
          unfold turn at sc ⊢
          linarith
        exact ⟨((mul_pos_iff.mp sign).resolve_left (fun hi => (not_lt.mpr hturn.le) hi.2)).1,.refl⟩
      · exact ih t.length (by omega) (nd.sublist ((sub.cons_cons a).append_right [b])) ht small
          (fun q hq => side q (sub.subset hq)) rfl
    have neg := ((mul_pos_iff.mp sign).resolve_left (fun hi => (not_lt.mpr previous.1.le) hi.1)).2
    have good : 0 < turn (liftZ u) (liftZ r) (liftZ v) := by
      unfold turn at neg ⊢
      linarith
    exact ⟨previous.1,previous.2.tail ⟨pre,post,u,r,v,rest,orig,(loss _ _ _).mp good⟩⟩
end EarChain

namespace EarChain
open OMA.S_oeis_a288249

private lemma adjacent_meet {a b c d z : Pt}
    (hd : (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1) ≠ 0)
    (hs : seg a b z) (ht : seg c d z) (adj : b = c ∨ d = a) : z = a ∨ z = b := by
  obtain ⟨s, _, _, hs⟩ := hs
  obtain ⟨t, _, _, ht⟩ := ht
  obtain ⟨hx, hy⟩ := Prod.mk.inj (hs.symm.trans ht)
  rcases adj with rfl | rfl
  · have he : (s - 1) * ((b.1 - a.1) * (d.2 - b.2) - (b.2 - a.2) * (d.1 - b.1)) = 0 := by
      linear_combination (d.2 - b.2) * hx - (d.1 - b.1) * hy
    have h1 := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hd)
    exact Or.inr (by simp [hs, h1])
  · have he : s * ((b.1 - d.1) * (d.2 - c.2) - (b.2 - d.2) * (d.1 - c.1)) = 0 := by
      linear_combination (d.2 - c.2) * hx - (d.1 - c.1) * hy
    have h0 := (mul_eq_zero.mp he).resolve_right hd
    exact Or.inl (by simp [hs, h0])

lemma mixTurn (a b c d z : Pt) (h : seg c d z) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      turn a b z = (1-s)*turn a b c + s*turn a b d := by
  obtain ⟨s,u,v,rfl⟩ := h
  refine ⟨s,u,v,?_⟩
  unfold turn
  dsimp
  ring

lemma thru (a b c d z : Pt) (h : seg a b z) (h' : seg c d z) :
    turn a b c * turn a b d ≤ 0 := by
  have hz : turn a b z = 0 := by
    obtain ⟨s,_,_,e⟩ := mixTurn a b a b z h
    rw [e];unfold turn;ring
  obtain ⟨s,h₀,h₁,e⟩ := mixTurn a b c d z h'
  by_contra! pos
  rcases mul_pos_iff.mp pos with k|k
  · rcases le_total (turn a b c) (turn a b d) with le|le
    · nlinarith [mul_nonneg h₀ (sub_nonneg.mpr le),k.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr le),k.2]
  · rcases le_total (turn a b c) (turn a b d) with le|le
    · nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr le),k.2]
    · nlinarith [mul_nonneg h₀ (sub_nonneg.mpr le),k.1]

def pointZ (x y : ℕ → ℕ) (i : ℕ) : Z := (x i, y i)
def edgesZ (n : ℕ) (x y : ℕ → ℕ) :=
  (List.range n).map fun i => (pointZ x y i,pointZ x y ((i+1)%n))

theorem validArc {n : ℕ} {x y : ℕ → ℕ} (hv : Valid n x y) :
    clean liftZ (edgesZ n x y) := by
  intro e he f hf hne z hz hz'
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
  rw [List.mem_range] at hi hj
  have hij : i ≠ j := by rintro rfl;exact hne rfl
  by_cases adj : (i+1)%n = j ∨ (j+1)%n = i
  · refine adjacent_meet ?_ hz hz' ?_
    · have hd := hv.2.2.1 i hi j hj hij
      dsimp only [cr,liftZ,pointZ] at hd ⊢
      exact_mod_cast hd
    · exact adj.imp (congrArg (fun k => liftZ (pointZ x y k)))
        (congrArg (fun k => liftZ (pointZ x y k)))
  · push Not at adj
    exfalso
    apply hv.2.2.2 i hi j hj hij adj.1 adj.2
    have h := And.intro (thru _ _ _ _ _ hz hz') (thru _ _ _ _ _ hz' hz)
    dsimp only [cr,turn,liftZ,pointZ] at h ⊢
    exact_mod_cast h

lemma chordClean {a b : Z} {m : List Z}
    (ne : m ≠ [])
    (side : ∀ z ∈ m, 0 < turn (liftZ a) (liftZ b) (liftZ z))
    (cl : clean liftZ (trail a m b)) : clean liftZ (trail a m b ++ [(b,a)]) := by
  have hit (e : Z × Z) (he : e ∈ trail a m b) (z : Pt)
      (hz : seg (liftZ e.1) (liftZ e.2) z) (hc : seg (liftZ b) (liftZ a) z) :
      (z = liftZ e.1 ∨ z = liftZ e.2) ∧ (z = liftZ b ∨ z = liftZ a) := by
    obtain ⟨hs,ht⟩ := tail_pair he
    have on : turn (liftZ a) (liftZ b) z = 0 := by
      obtain ⟨s,_,_,ee⟩ := mixTurn (liftZ a) (liftZ b) _ _ z hc
      rw [ee];unfold turn;ring
    obtain ⟨u,lo,hi,eq⟩ := hz
    have rel : turn (liftZ a) (liftZ b) z =
        (1-u)*turn (liftZ a) (liftZ b) (liftZ e.1) + u*turn (liftZ a) (liftZ b) (liftZ e.2) := by
      rw [eq];unfold turn;dsimp;ring
    have noab : e.1 = a → e.2 ≠ b := by
      intro h k
      have both : (a,b) ∈ trail a m b := by exact (Prod.ext h k : e = (a,b)) ▸ he
      cases m with
      | nil => contradiction
      | cons d m =>
        simp only [trail,List.mem_cons,Prod.mk.injEq] at both
        rcases both with g|g
        · have := side b (by simp [g.2])
          simp [turn,mul_comm] at this
        · have := (tail_pair g).1
          have pos := side a this
          simp [turn] at pos
    rcases List.mem_cons.mp hs with u₁|u₁
    · have pos := side e.2 ((List.mem_cons.mp ht).resolve_left (noab u₁))
      rw [u₁] at rel
      have hh : turn (liftZ a) (liftZ b) (liftZ a) = 0 := by simp [turn]
      rw [hh,mul_zero,zero_add,on] at rel
      have h₀ := (mul_eq_zero.mp rel.symm).resolve_right pos.ne'
      simp [eq,h₀,u₁]
    · have pos := side _ u₁
      rcases List.mem_cons.mp ht with u₂|u₂
      · rw [u₂] at rel
        have hh : turn (liftZ a) (liftZ b) (liftZ b) = 0 := by simp [turn,mul_comm]
        rw [hh,mul_zero,add_zero,on] at rel
        have h₀ := sub_eq_zero.mp ((mul_eq_zero.mp rel.symm).resolve_right pos.ne')
        simp [eq,← h₀,u₂]
      · have t := side _ u₂
        rcases eq_or_lt_of_le lo with k|k
        · rw [← k] at rel;linarith
        · have := mul_nonneg (sub_nonneg.mpr hi) pos.le
          linarith [mul_pos k t]
  intro e he f hf hne z hz hz'
  simp only [List.mem_append,List.mem_singleton] at he hf
  rcases he with he|rfl <;> rcases hf with hf|rfl
  · exact cl e he f hf hne z hz hz'
  · exact (hit _ he _ hz hz').1
  · exact (hit _ hf _ hz' hz).2
  · exact (hne rfl).elim
end EarChain

namespace EarChain

lemma mapTrail {U : Type} (f : U → Z) (i : U) (s : List U) (j : U) :
    (trail i s j).map (fun e => (f e.1, f e.2)) = trail (f i) (s.map f) (f j) := by
  induction s generalizing i <;> simp_all [trail]

lemma localTri {a : Z} {l : List Z} (len : 2 ≤ l.length)
    (nd : (a::l).Nodup)
    (ix : ∀ u ∈ a::l, ∀ v ∈ a::l, u.1 = v.1 → u = v)
    (cl : clean liftZ (trail a l a)) : ∃ σ, Tri liftZ (trail a l a) σ := by
  let S := a::l
  let U := {q : Z // q ∈ S}
  let f : U → Z := Subtype.val
  let p : U → Pt := fun i => liftZ (f i)
  have inj : Function.Injective fun i => (p i).1 := by
    intro i j h
    apply Subtype.ext
    apply ix i.1 i.2 j.1 j.2
    change ((i.val.1 : ℤ) : ℝ) = (j.val.1 : ℝ) at h
    exact_mod_cast h
  let r : U := ⟨a,by simp [S]⟩
  let L : List U := l.attach.map fun t => ⟨t.val,List.mem_cons_of_mem a t.property⟩
  have ml : L.map f = l := by
    unfold L;rw [List.map_map];exact List.attach_map_subtype_val l
  have fr : f r = a := rfl
  have nd' : (r::L).Nodup := List.Nodup.of_map f (by rw [List.map_cons,ml,fr];exact nd)
  have len' : 2 ≤ L.length := by rw [← List.length_map (f := f),ml];exact len
  let E := trail r L r
  let g : U × U → Z × Z := fun e => (f e.1,f e.2)
  have em : E.map g = trail a l a := by unfold E g;rw [mapTrail,ml,fr]
  have cl' : clean p E := by
    intro e he d hd hne z hz hz'
    refine cl (g e) (by rw [← em];exact List.mem_map_of_mem he)
      (g d) (by rw [← em];exact List.mem_map_of_mem hd) ?_ z hz hz'
    intro h
    exact hne (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
  obtain ⟨σ,T,lenT,sg,eq⟩ := solve_all p inj r L len' nd' cl'
  let k : U × U × U → Z × Z × Z := fun t => (f t.1,f t.2.1,f t.2.2)
  refine ⟨σ,T.map k,?_,?_,?_⟩
  · rw [← em,List.length_map,List.length_map];exact lenT
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    exact sg v hv
  · intro w hw
    rw [← em]
    unfold cost
    rw [List.map_map,List.map_map]
    exact eq (fun i j => w (f i) (f j)) (fun i j => hw _ _)

lemma zipper (a : Z) (m : List Z) (b : Z) :
    trail a m b = (a::m).zip (m++[b]) := by
  induction m generalizing a <;> simp_all [trail]

lemma starts (a : Z) (m : List Z) (b : Z) :
    (trail a m b).map Prod.fst = a::m := by
  induction m generalizing a <;> simp_all [trail]

lemma ends (a : Z) (m : List Z) (b : Z) :
    (trail a m b).map Prod.snd = m++[b] := by
  induction m generalizing a <;> simp_all [trail]

end EarChain

open EarChain

theorem OMA.solution : OMA.R_oeis_a288249_R1_H2_R1.H2 := by
  intro n x y hv
  dsimp only
  intro a b m ab side sub
  change ∃ pre post, edgesZ n x y = pre ++ ((a::m).zip (m++[b])) ++ post at sub
  rw [← zipper] at sub
  change Relation.ReflTransGen Step [(a,b)] ((a::m).zip (m++[b]))
  rw [← zipper]
  by_cases ne : m = []
  · subst m;exact .refl
  have side' (q : Z) (hq : q ∈ m) : 0 < turn (liftZ a) (liftZ b) (liftZ q) :=
    (loss a b q).mpr (side q hq)
  obtain ⟨pre,post,ep⟩ := sub
  have inside (e : Z × Z) (he : e ∈ trail a m b) : e ∈ edgesZ n x y := by
    rw [ep];exact List.mem_append_left _ (List.mem_append_right _ he)
  have cl : clean liftZ (trail a m b) :=
    fun e he d hd => validArc hv e (inside e he) d (inside d hd)
  have inj (i j : ℕ) (hi : i < n) (hj : j < n)
      (h : (pointZ x y i).1 = (pointZ x y j).1) : i = j := by
    apply hv.1.2.1 hi hj
    change (x i : ℤ) = (x j : ℤ) at h
    exact_mod_cast h
  have nd : (a::m++[b]).Nodup := by
    have hn : ((edgesZ n x y).map Prod.fst).Nodup := by
      unfold edgesZ
      rw [List.map_map]
      apply List.nodup_range.map_on
      intro i hi j hj h
      exact inj i j (List.mem_range.mp hi) (List.mem_range.mp hj) (congrArg Prod.fst h)
    rw [ep,List.map_append,List.map_append,starts] at hn
    apply List.nodup_append.mpr
    refine ⟨(List.nodup_append.mp (List.nodup_append.mp hn).1).2.1,by simp,?_⟩
    intro u hu v hv' eq
    obtain rfl := List.mem_singleton.mp hv'
    subst u
    rcases List.mem_cons.mp hu with h|h
    · exact ab h.symm
    · have := side' _ h
      simp [turn,mul_comm] at this
  have occurs (q : Z) (hq : q ∈ a::m++[b]) : ∃ i, i < n ∧ pointZ x y i = q := by
    rcases List.mem_append.mp hq with h|h
    · rw [← starts a m b] at h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (inside e he)
      exact ⟨i,List.mem_range.mp hi,rfl⟩
    · have hb : q ∈ m++[b] := List.mem_append_right _ h
      rw [← ends a m b] at hb
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (inside e he)
      exact ⟨(i+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt (List.mem_range.mp hi)),rfl⟩
  have ix : ∀ u ∈ a::m++[b], ∀ v ∈ a::m++[b], u.1 = v.1 → u = v := by
    intro u hu v hv' h
    obtain ⟨i,hi,rfl⟩ := occurs _ hu
    obtain ⟨j,hj,rfl⟩ := occurs _ hv'
    rw [inj i j hi hj h]
  have close : trail a (m++[b]) a = trail a m b ++ [(b,a)] := trail_cut a m b [] a
  have len : 2 ≤ (m++[b]).length := by
    have pos := List.length_pos_of_ne_nil ne
    rw [List.length_append,List.length_cons,List.length_nil];omega
  obtain ⟨σ,ht⟩ := localTri (a := a) (l := m++[b]) len nd ix
    (by rw [close];exact chordClean ne side' cl)
  rw [close] at ht
  exact (peel σ nd ne ht side').2
