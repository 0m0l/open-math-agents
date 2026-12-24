import OMAStatements.S_execution_bounded_crn_polylog_time

open OMA.S_execution_bounded_crn_polylog_time
namespace OMA_Helpers
variable {s : ℕ}
abbrev V (s : ℕ) := Fin s → ℕ
abbrev M (s : ℕ) := AddSubmonoid (V s)
variable {N : CRN s 1} {a b c d u v w : V s} {A B : M s}

open Relation
abbrev E (i : Fin s) : V s := Pi.single i 1

lemma shift (h : N.Reach a b) (v : V s) : N.Reach (a+v) (b+v) := by
  induction h with
  | refl => exact .refl
  | tail h t ih =>
    obtain ⟨r, hr, hl, rfl⟩ := t
    refine ih.tail ⟨r, hr, hl.trans le_self_add, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    have hi := hl i
    change r.reac i ≤ _ at hi
    omega

lemma join (h : N.Reach (a+u) (a+v)) (g : N.Reach (a+w) (a+b)) :
    N.Reach (a+(u+w)) (a+(v+b)) := by
  rw [← add_assoc, ← add_assoc]
  apply (shift h w).trans
  simpa only [CRN.Reach, add_right_comm a v] using shift g v

-- Offsets from a fixed state a compose by addition. The two monoids
-- record which offsets can be reached and which can reach the target.
def post (N : CRN s 1) (a : V s) (A : M s) : M s where
  carrier := {v | ∃ u ∈ A, N.Reach (a+u) (a+v)}
  zero_mem' := ⟨0,A.zero_mem,.refl⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,p⟩ ⟨y,hy,q⟩
    exact ⟨_,A.add_mem hx hy,join p q⟩

def pre (N : CRN s 1) (a : V s) (B : M s) : M s where
  carrier := {u | ∃ v ∈ B, N.Reach (a+u) (a+v)}
  zero_mem' := ⟨0,B.zero_mem,.refl⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,p⟩ ⟨y,hy,q⟩
    exact ⟨_,B.add_mem hx hy,join p q⟩

-- We can add w to one attainable offset and remove it from another,
-- in both cases retaining the ability to reach the target.
def Good (A B : M s) (w : V s) :=
  (∃ x ∈ A, x ∈ B ∧ x+w ∈ B) ∧ (∃ y, y+w ∈ A ∧ y+w ∈ B ∧ y ∈ B)

lemma gzero : Good A B 0 := by
  simp [Good]
  exact ⟨0,A.zero_mem,B.zero_mem⟩

lemma gadd (h : Good A B u) (g : Good A B v) : Good A B (u+v) := by
  obtain ⟨⟨x,hx,px,qx⟩,y,hy,py,qy⟩ := h
  obtain ⟨⟨z,hz,pz,qz⟩,t,ht,pt,qt⟩ := g
  refine ⟨⟨_,A.add_mem hx hz,B.add_mem px pz,?_⟩,y+t,?_,?_,B.add_mem qy qt⟩
  · rw [add_add_add_comm]
    exact B.add_mem qx qz
  · rw [add_add_add_comm]
    exact A.add_mem hy ht
  · rw [add_add_add_comm]
    exact B.add_mem py pt

lemma gcancel (h : Good A B (u+v)) (g : Good A B v) : Good A B u := by
  obtain ⟨⟨x,hx,px,qx⟩,y,hy,py,qy⟩ := h
  obtain ⟨⟨z,hz,pz,qz⟩,t,ht,pt,qt⟩ := g
  refine ⟨⟨_,A.add_mem hx ht,B.add_mem px pt,?_⟩,y+(z+v),?_,?_,B.add_mem qy qz⟩
  · convert B.add_mem qx qt using 1
    ac_rfl
  · convert A.add_mem hy hz using 1
    ac_rfl
  · convert B.add_mem py pz using 1
    ac_rfl

lemma gvec (h : ∀ i, 0 < w i → Good A B (E i)) : Good A B w := by
  let S : M s := { carrier := Good A B, zero_mem' := gzero, add_mem' := fun hx hy => gadd hx hy }
  have eq : w = ∑ i, w i • E i := by
    ext j
    simp [Finset.sum_apply,E,Pi.single_apply]
  change w ∈ S
  rw [eq]
  apply S.sum_mem
  intro i _
  by_cases hi : w i = 0
  · simp [hi]
  exact S.nsmul_mem (h i (by omega)) _

lemma liftGood (h : Good (post N a A) (pre N a B) w) (ha : u ∈ A)
    (hb : u ∈ pre N a B) (hw : w ≤ u) : Good A (pre N a B) w := by
  obtain ⟨⟨x,⟨z,hz,p⟩,⟨t,ht,q⟩,⟨l,hl,r⟩⟩,y,⟨m,hm,f⟩,⟨n,hn,g⟩,⟨k,hk,j⟩⟩ := h
  obtain ⟨d,hd,hd'⟩ := hb
  obtain ⟨e,rfl⟩ := exists_add_of_le hw
  refine ⟨⟨z,hz,⟨_,ht,p.trans q⟩,l,hl,?_⟩,m+e,?_,?_,?_⟩
  · rw [← add_assoc]
    exact (shift p w).trans (by rwa [add_assoc])
  · rw [add_assoc,add_comm e]
    exact A.add_mem hm ha
  · rw [add_assoc,add_comm e]
    exact ⟨_, B.add_mem hn hd, join (f.trans g) hd'⟩
  · refine ⟨_, B.add_mem hk hd, ?_⟩
    rw [← add_assoc]
    apply (shift f e).trans
    rw [add_assoc,add_assoc y]
    exact join j hd'

lemma baseGood (h : Good (post N a A) B w) :
    Good (post N a A) (pre N a B) w := by
  have incl : B ≤ pre N a B := fun x hx => ⟨x,hx,.refl⟩
  obtain ⟨⟨x,hx,px,qx⟩,y,hy,py,qy⟩ := h
  exact ⟨⟨x,hx,incl px,incl qx⟩,y,hy,incl py,incl qy⟩

-- Insert a firing to handle extra reactants. For the other direction,
-- supply the products from a second execution and skip this firing.
lemma back {r : Reaction s} (hr : r ∈ N.reactions)
    (ha : u ∈ A) (hb : v ∈ B)
    (p : N.Reach (a+u) (c+r.reac)) (q : N.Reach (c+r.prod) (a+v))
    (h : Good (post N a A) (pre N a B) r.prod) :
    Good (post N a A) (pre N a B) r.reac := by
  have step (x : V s) : N.Reach (a+(x+r.reac)) (a+(x+r.prod)) := by
    rw [← add_assoc,← add_assoc]
    exact .single ⟨r, hr, le_add_self, by rw [add_tsub_cancel_right]⟩
  obtain ⟨⟨x,hx,px,⟨t,ht,qx⟩⟩,y,⟨m,hm,f⟩,⟨n,hn,g⟩,⟨k,hk,j⟩⟩ := h
  refine ⟨⟨x,hx,px,t,ht,(step x).trans qx⟩,v+y,?_,?_,?_⟩
  · refine ⟨_, A.add_mem ha hm, ?_⟩
    apply (join (.refl : N.Reach (a+u) (a+u)) f).trans
    rw [← add_assoc,← add_assoc a (v+y)]
    apply (shift p (y+r.prod)).trans
    rw [show c+r.reac+(y+r.prod) = c+r.prod+(y+r.reac) by ac_rfl,
        ← add_assoc a v y, add_assoc (a+v)]
    exact shift q _
  · refine ⟨_, B.add_mem hb hn, (step _).trans ?_⟩
    rw [add_assoc v]
    exact join .refl g
  · exact ⟨_, B.add_mem hb hk, join .refl j⟩

def Fast (K : ℕ) (c : V s) (r : Reaction s) :=
  ∀ D : Finset (Fin s), (∑ i ∈ D, c i) ≤ K → (∑ i ∈ D, r.reac i) ≤ 1

def Jump (N : CRN s 1) (K : ℕ) (c d : V s) :=
  ∃ r ∈ N.reactions, Fast K c r ∧ r.reac ≤ c ∧ d = c-r.reac+r.prod

lemma slowStep {K : ℕ} (h : Jump N K c d) : N.Step c d := by
  obtain ⟨r,hr,_,hl,e⟩ := h
  exact ⟨r,hr,hl,e⟩

lemma forget {K : ℕ} (h : ReflTransGen (Jump N K) a b) : N.Reach a b := by
  induction h with
  | refl => exact .refl
  | tail _ j ih => exact ih.tail (slowStep j)

lemma one_le {i : Fin s} (h : 0 < c i) : E i ≤ c := by
  intro j
  simp only [E,Pi.single_apply]
  split <;> grind

def Clean (A B : M s) (L : ℕ) (u : V s) :=
  ∀ i, L < u i → Good A B (E i)

def cap (a : V s) (L : ℕ) := (∑ i, a i) + s*L

-- D consists of species whose unit offsets fail Good. If their total
-- drops across the cap, a fast step consumes exactly one of them
-- and produces none. The preceding cancellation lemmas rule this out.
lemma gap {K L : ℕ} (hK : cap a L + 2 ≤ K) (wf : N.WellFormed)
    (ha : u ∈ A) (hb : v ∈ B) (path : ReflTransGen (Jump N K) (a+u) (a+v))
    (endg : Clean (post N a A) B L v) :
    Clean A (pre N a B) (cap a L) u := by
  classical
  let G := Good (post N a A) (pre N a B)
  let D := Finset.univ.filter fun i => ¬ G (E i)
  let W := fun x : V s => ∑ i ∈ D, x i
  have plus (x y : V s) : W (x+y) = W x + W y := by simp [W,Finset.sum_add_distrib]
  have low {x : V s} {i} (hi : i ∈ D) : x i ≤ W x :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) hi
  have all (x : V s) : W x ≤ ∑ i, x i :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ D)
  have last : W (a+v) ≤ cap a L := by
    rw [plus]
    refine Nat.add_le_add (all a) ?_
    calc
      W v ≤ ∑ _i ∈ D, L := by
        apply Finset.sum_le_sum
        intro i hi
        by_contra! h
        exact (Finset.mem_filter.mp hi).2 (baseGood (endg i h))
      _ ≤ ∑ _i : Fin s, L := Finset.sum_le_sum_of_subset (Finset.subset_univ D)
      _ = s*L := by simp
  have good {x : V s} (hz : W x = 0) : G x := by
    apply gvec
    intro i hi
    by_contra hn
    have := low (x:=x) (i:=i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    omega
  have main : ∀ {x}, ReflTransGen (Jump N K) (a+u) x →
      N.Reach x (a+v) → W x ≤ cap a L → W (a+u) ≤ cap a L := by
    intro x h
    induction h with
    | refl => exact fun _ h => h
    | @tail x y h j ih =>
      intro q hy
      apply ih (.head (slowStep j) q)
      obtain ⟨r,hr,hf,hl,rfl⟩ := j
      obtain ⟨z,hz⟩ := exists_add_of_le hl
      rw [add_comm] at hz
      subst x
      rw [add_tsub_cancel_right] at q hy
      rw [plus] at hy ⊢
      by_contra! hbig
      have h2 := (all r.reac).trans (wf.1 r hr).2
      have h1 : W r.reac ≤ 1 := hf D (by change W _ ≤ K; rw [plus]; omega)
      have hp : G r.prod := good (by omega)
      have hr' : G r.reac := back hr ha hb (forget h) q hp
      have hex : ∃ i ∈ D, 0 < r.reac i := by
        by_contra! hn
        have : W r.reac = 0 := Finset.sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (hn i hi)
        omega
      obtain ⟨i,hi,hi'⟩ := hex
      obtain ⟨t,ht⟩ := exists_add_of_le (one_le hi')
      rw [ht,plus] at h1
      have he : 1 ≤ W (E i) := by simpa [E] using low (x:=E i) hi
      rw [ht] at hr'
      exact (Finset.mem_filter.mp hi).2 (gcancel hr' (good (by omega)))
  have fst := main path .refl last
  rw [plus] at fst
  intro i hi
  apply liftGood _ ha (show u ∈ pre N a B from ⟨_,hb,forget path⟩)
    (one_le (by omega))
  by_contra hn
  have := low (x:=u) (i:=i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  omega

abbrev Label (N : CRN s 1) := V s × {r // r ∈ N.reactions}

def Trace (N : CRN s 1) (K : ℕ) (c : V s) : List (Label N) → V s → Prop
  | [], d => c = d
  | (x,r)::l, d => x = c ∧ r.val.reac ≤ x ∧ Fast K x r.val ∧
      Trace N K (x-r.val.reac+r.val.prod) l d

def Emb {N : CRN s 1} (x y : Label N) := x.1 ≤ y.1 ∧ x.2 = y.2

lemma traceOf {K : ℕ} (p : ReflTransGen (Jump N K) a b) :
    ∃ l, Trace N K a l b := by
  induction p using ReflTransGen.head_induction_on with
  | refl => exact ⟨[],rfl⟩
  | head j _ ih =>
    obtain ⟨r,hr,hf,hl,rfl⟩ := j
    obtain ⟨l,h⟩ := ih
    exact ⟨(_,⟨r,hr⟩)::l,rfl,hl,hf,h⟩

lemma ofTrace {K : ℕ} {l} (p : Trace N K a l b) :
    ReflTransGen (Jump N K) a b := by
  induction l generalizing a with
  | nil => simp [Trace] at p; subst b; exact .refl
  | cons x l ih =>
    rcases x with ⟨x,r⟩
    rw [Trace] at p
    obtain ⟨rfl,hl,hf,h⟩ := p
    exact .head ⟨_,r.property,hf,hl,rfl⟩ (ih h)

lemma splitTrace {K : ℕ} {r : {r // r ∈ N.reactions}} {l t}
    (hl : r.val.reac ≤ a) (e : List.SublistForall₂ Emb ((a,r)::l) t)
    (p : Trace N K c t d) :
    ∃ w t', ReflTransGen (Jump N K) c (a+w) ∧ List.SublistForall₂ Emb l t' ∧
      Trace N K (a-r.val.reac+r.val.prod+w) t' d := by
  induction t generalizing c with
  | nil => cases e
  | cons y t ih =>
    obtain ⟨y,z⟩ := y
    rw [Trace] at p
    obtain ⟨rfl,hz,hf,p⟩ := p
    cases e with
    | cons h ht =>
      change a ≤ y ∧ r = z at h
      obtain ⟨h,rfl⟩ := h
      obtain ⟨w,rfl⟩ := exists_add_of_le h
      refine ⟨w,t,.refl,ht,?_⟩
      convert p using 1
      ext i
      simp only [Pi.add_apply,Pi.sub_apply]
      have hi := hl i
      change r.val.reac i ≤ a i at hi
      omega
    | cons_right h =>
      obtain ⟨w,t',q,h',p'⟩ := ih h p
      exact ⟨w,t',.head ⟨_,z.property,hf,hz,rfl⟩ q,h',p'⟩

def budget (N : CRN s 1) (b : V s) : List (Label N) → ℕ
  | [] => cap b 0 + 2
  | x::l => budget N b l + cap x.1 (budget N b l) + 2

def accept (N : CRN s 1) (b : V s) (B : M s) : List (Label N) → M s
  | [] => pre N b B
  | x::l => pre N x.1 (accept N b B l)

lemma realize {J : ℕ} {l} (p : Trace N J a l b) (h : u ∈ accept N b B l) :
    ∃ v ∈ B, N.Reach (a+u) (b+v) := by
  induction l generalizing a u with
  | nil =>
    simp [Trace] at p
    subst a
    exact h
  | cons x l ih =>
    obtain ⟨x,r⟩ := x
    rw [Trace] at p
    obtain ⟨rfl,hl,_,p⟩ := p
    rw [accept] at h
    obtain ⟨w,hw,q⟩ := h
    obtain ⟨v,hv,f⟩ := ih p hw
    exact ⟨v,hv,q.trans ((shift (.single ⟨_,r.property,hl,rfl⟩ :
      N.Reach x (x-r.val.reac+r.val.prod)) w).trans f)⟩

-- Match the smaller trace inside the larger one. At matched firings
-- the offset is unchanged. Apply gap to each intervening segment.
lemma transfer {J K : ℕ} {l t} (wf : N.WellFormed)
    (p : Trace N J a l b) (q : Trace N K (a+u) t (b+v))
    (e : List.SublistForall₂ Emb l t) (hk : budget N b l ≤ K)
    (ha : u ∈ A) (hb : v ∈ B) (fin : ∀ w, w ≤ v → w ∈ B) :
    u ∈ accept N b B l ∧ Clean A (accept N b B l) (budget N b l) u := by
  induction l generalizing a u t A with
  | nil =>
    simp [Trace] at p
    subst a
    rw [accept,budget]
    rw [budget] at hk
    refine ⟨⟨_,hb,forget (ofTrace q)⟩,?_⟩
    have last : Clean (post N b A) B 0 v := by
      intro i hi
      have h := fin _ (one_le hi)
      refine ⟨⟨0,(post N b A).zero_mem,B.zero_mem,by simpa⟩,v-E i,?_,?_,?_⟩
      · rw [tsub_add_cancel_of_le (one_le hi)]
        exact ⟨_,ha,forget (ofTrace q)⟩
      · rwa [tsub_add_cancel_of_le (one_le hi)]
      · exact fin _ tsub_le_self
    intro i hi
    exact gap hk wf ha hb (ofTrace q) last i (by omega)
  | cons x l ih =>
    obtain ⟨x,r⟩ := x
    rw [Trace] at p
    obtain ⟨rfl,hl,_,p⟩ := p
    obtain ⟨w,t',path,e',q'⟩ := splitTrace hl e q
    rw [budget] at hk ⊢
    rw [accept]
    change budget N b l + cap x (budget N b l) + 2 ≤ K at hk
    have hw : w ∈ post N x A := ⟨_,ha,forget path⟩
    obtain ⟨hm,hc⟩ := ih p q' e' (by omega) hw
    refine ⟨⟨_,hm,forget path⟩,?_⟩
    intro i hi
    exact gap (by omega) wf ha hm path hc i (by dsimp at hi; omega)

lemma execInd {x : Fin 1 → ℕ} (he : N.ExecutionBounded)
    (P : V s → Prop) (step : ∀ c, N.Reach (N.start x) c →
      (∀ d, N.Step c d → P d) → P c) (h : N.Reach (N.start x) a) : P a := by
  by_contra hn
  let S := {c // N.Reach (N.start x) c ∧ ¬ P c}
  have next (c : S) : ∃ d : S, N.Step c.val d.val := by
    have H := mt (step c.val c.property.1) c.property.2
    push Not at H
    obtain ⟨d,hcd,hd⟩ := H
    exact ⟨⟨d,c.property.1.tail hcd,hd⟩,hcd⟩
  choose f hf using next
  have bad : ∀ {b}, N.Reach (N.start x) b →
      (∃ g : ℕ → V s, g 0 = b ∧ ∀ m, N.Step (g m) (g (m+1))) → False := by
    intro b hb
    induction hb with
    | refl => exact he x
    | @tail c d _ t ih =>
      rintro ⟨g,rfl,hg⟩
      refine ih ⟨fun n => Nat.casesOn n c g, rfl, ?_⟩
      rintro (_|n)
      · exact t
      · exact hg n
  let g : ℕ → S := Nat.rec ⟨a,h,hn⟩ (fun _ z => f z)
  exact bad h ⟨fun n => (g n).val,rfl,fun n => hf (g n)⟩

lemma ratePos {n : ℕ} {r : Reaction s} (hn : 0 < n) :
    0 < rate n r c ↔ r.reac ≤ c := by
  constructor
  · intro h i
    by_contra! hi
    have z : (∏ j, ((c j).choose (r.reac j) : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi])
    simp [rate,z] at h
  · intro h
    apply div_pos _ (by positivity)
    apply Finset.prod_pos
    intro i _
    exact_mod_cast Nat.choose_pos (h i)

lemma rateBound {n K : ℕ} {r : Reaction s} (wf : N.WellFormed)
    (hr : r ∈ N.reactions) (hf : ¬ Fast K c r) :
    rate n r c ≤ ((2:ℝ)^K)^s / n := by
  unfold Fast at hf
  push Not at hf
  obtain ⟨D,hD,hrD⟩ := hf
  have hi := (wf.1 r hr).2
  have lo : (∑ i ∈ D, r.reac i) ≤ ∑ i, r.reac i :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ D)
  have he : (∑ i, r.reac i) - 1 = 1 := by omega
  unfold rate
  rw [he,pow_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have each (i : Fin s) : (c i).choose (r.reac i) ≤ 2^K := by
    by_cases h : i ∈ D
    · exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide)
        ((Finset.single_le_sum (f:=c) (fun j _ => Nat.zero_le _) h).trans hD))
    have z : r.reac i + (∑ j ∈ D, r.reac j) ≤ 2 := by
      rw [← Finset.sum_insert h]
      exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans hi
    rw [show r.reac i = 0 by omega,Nat.choose_zero_right]
    exact Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ ∏ _i : Fin s, (2:ℝ)^K := by
      apply Finset.prod_le_prod (by intros; positivity)
      intro i _
      exact_mod_cast each i
    _ = _ := by simp

lemma sums {α : Type} (l : List α) (f g : α → ℝ) (R D : ℝ)
    (h : ∀ i ∈ l, f i * R ≤ D + g i) :
    (l.map f).sum * R ≤ l.length * D + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    linarith [h a (by simp), ih (fun i hi => h i (by simp [hi]))]

lemma sumpos {α : Type} (l : List α) (f : α → ℝ)
    (h : ∀ i ∈ l, 0 ≤ f i) (hp : ∃ i ∈ l, 0 < f i) : 0 < (l.map f).sum := by
  obtain ⟨i,hi,hp⟩ := hp
  exact lt_of_lt_of_le hp (List.single_le_sum (by
    simp only [List.mem_map]
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx) _ (List.mem_map_of_mem hi))

-- If every path to stability contains a slow firing, the first-step
-- equations give a linear lower bound for each fixed K.
lemma fastPath {x : Fin 1 → ℕ} {n K : ℕ} {T : V s → ℝ} {φ : (Fin 1 → ℕ) → Prop}
    (wf : N.WellFormed) (he : N.ExecutionBounded) (hs : N.StablyDecides φ)
    (hx : φ x) (hn : 0 < n) (ht : N.IsExpectedTime n (N.start x) true T)
    (small : T (N.start x) < (n:ℝ) / ((N.reactions.length+1 : ℝ) * ((2:ℝ)^K)^s)) :
    ∃ b, ReflTransGen (Jump N K) (N.start x) b ∧ N.OutputStable b true := by
  let R := (n:ℝ) / ((N.reactions.length+1 : ℝ) * ((2:ℝ)^K)^s)
  let D := 1 / (N.reactions.length+1 : ℝ)
  have hd : 0 ≤ D := by unfold D; positivity
  let P (c : V s) := 0 ≤ T c ∧
    (T c < R → ∃ b, ReflTransGen (Jump N K) c b ∧ N.OutputStable b true)
  suffices h : P (N.start x) from h.2 small
  refine execInd he P ?_ (.refl : N.Reach (N.start x) (N.start x))
  intro c hc ih
  by_cases st : N.OutputStable c true
  · exact ⟨le_of_eq ((ht c hc).1 st).symm,fun _ => ⟨c,.refl,st⟩⟩
  let f := fun r => rate n r c
  let g := fun r : Reaction s => f r * T (c-r.reac+r.prod)
  have nf (r) : 0 ≤ f r := by unfold f rate; positivity
  have pf : 0 < (N.reactions.map f).sum := by
    apply sumpos _ _ (fun i _ => nf i)
    obtain ⟨z,p,b,hb,hz⟩ := hs x c hc
    rw [hb.mpr hx] at hz
    rcases ReflTransGen.cases_head p with h|⟨d,⟨r,hr,hl,_⟩,_⟩
    · exact (st (h.symm ▸ hz)).elim
    · exact ⟨r,hr,(ratePos hn).mpr hl⟩
  have ng (r) (hr : r ∈ N.reactions) : 0 ≤ g r := by
    rcases (nf r).eq_or_lt with h|h
    · simp [g,← h]
    exact mul_nonneg h.le (ih _ ⟨r,hr,(ratePos hn).mp h,rfl⟩).1
  have eq : T c = (1 + (N.reactions.map g).sum) / (N.reactions.map f).sum := (ht c hc).2 st
  constructor
  · rw [eq]
    apply div_nonneg _ pf.le
    apply add_nonneg zero_le_one
    apply List.sum_nonneg
    intro y hy
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
    exact ng r hr
  intro low
  by_contra no
  have single : ∀ r ∈ N.reactions, f r * R ≤ D + g r := by
    intro r hr
    rcases (nf r).eq_or_lt with h|h
    · rw [← h,zero_mul]
      exact add_nonneg hd (ng r hr)
    by_cases fast : Fast K c r
    · have hl := (ratePos hn).mp h
      apply le_add_of_nonneg_of_le hd
      apply mul_le_mul_of_nonneg_left _ h.le
      by_contra! less
      obtain ⟨b,p,hb⟩ := (ih _ ⟨r,hr,hl,rfl⟩).2 less
      exact no ⟨_,.head ⟨_,hr,fast,hl,rfl⟩ p,hb⟩
    apply le_add_of_le_of_nonneg _ (ng r hr)
    apply (mul_le_mul_of_nonneg_right (rateBound (n:=n) wf hr fast)
      (show 0 ≤ R by unfold R; positivity)).trans
    unfold R D
    apply le_of_eq
    field_simp
  have cost : (N.reactions.length : ℝ) * D ≤ 1 := by
    unfold D
    rw [← mul_div_assoc,mul_one]
    exact (div_le_one (by positivity)).mpr (by linarith)
  rw [eq] at low
  linarith [(div_lt_iff₀ pf).mp low,sums N.reactions f g R D single]

open Filter Asymptotics

lemma large (C D : ℝ) (hd : 0 < D) (e K : ℕ) :
    ∃ m : ℕ, K < m ∧ C * Real.log (↑(2*m+1 : ℕ)) ^ e < (↑(2*m+1 : ℕ) : ℝ) / D := by
  have h : (fun x : ℝ => D * C * Real.log x ^ e) =o[atTop] (fun x => x) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (e:ℝ) (show (0:ℝ) < 1 by norm_num)).const_mul_left (D*C)
  obtain ⟨L,hL⟩ := eventually_atTop.1 (h.def (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨m,hm⟩ := exists_nat_gt L
  let t := K+m+1
  have ht : L ≤ (↑(2*t+1 : ℕ) : ℝ) := hm.le.trans (by exact_mod_cast (show m ≤ 2*t+1 by unfold t; omega))
  refine ⟨t,by unfold t; omega,?_⟩
  have hh := hL _ ht
  simp only [Real.norm_eq_abs,abs_of_pos (show (0:ℝ) < ↑(2*t+1 : ℕ) by positivity)] at hh
  rw [lt_div_iff₀ hd]
  linarith [le_abs_self (D*C*Real.log (↑(2*t+1 : ℕ)) ^ e),
    (show (0:ℝ) < ↑(2*t+1 : ℕ) by positivity)]

lemma subseq (l : ℕ → List (Label N)) (b : ℕ → V s) :
    ∃ g : ℕ ↪o ℕ, Monotone (b ∘ g) ∧
      ∀ i j, i ≤ j → List.SublistForall₂ Emb (l (g i)) (l (g j)) := by
  let R := {r // r ∈ N.reactions}
  have : Finite R := (List.finite_toSet N.reactions).to_subtype
  have : IsPreorder (Label N) Emb :=
    { refl := fun x => ⟨le_rfl,rfl⟩
      trans := fun _ _ _ h g => ⟨h.1.trans g.1,h.2.trans g.2⟩ }
  have hv := Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set (V s))
  have hr : (Set.univ : Set R).PartiallyWellOrderedOn Eq :=
    (Set.finite_univ).partiallyWellOrderedOn
  have he : (Set.univ : Set (Label N)).PartiallyWellOrderedOn Emb := by
    exact (Set.PartiallyWellOrderedOn.prod hv hr).mono (by intro x _; exact ⟨trivial,trivial⟩)
  have hl := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ Emb he
  have : IsPreorder (List (Label N)) (List.SublistForall₂ Emb) := {}
  obtain ⟨f,hf⟩ := hv.exists_monotone_subseq (f:=b) (fun _ => trivial)
  obtain ⟨g,hg⟩ := hl.exists_monotone_subseq (f:=l ∘ f) (fun _ _ _ => trivial)
  exact ⟨g.trans f,hf.comp g.monotone,hg⟩

lemma tailBox (f : ℕ → V s) (hf : Monotone f) :
    ∃ i, ∃ (B : M s), (∀ j, i ≤ j → ∀ w, w ≤ f j - f i → w ∈ B) ∧
      ∀ w ∈ B, ∃ j, f i + w ≤ f j := by
  let Fix (x : Fin s) := ∃ i, ∀ j, f j x ≤ f i x
  let B : M s := {
    carrier := {w | ∀ x, Fix x → w x = 0}
    zero_mem' := fun _ _ => rfl
    add_mem' := by
      intro a b ha hb x hx
      simp [ha x hx,hb x hx] }
  have ev : ∀ᶠ i in atTop, ∀ x, Fix x → ∀ j, f j x ≤ f i x := by
    rw [eventually_all]
    intro x
    by_cases h : Fix x
    · obtain ⟨k,hk⟩ := h
      exact (eventually_ge_atTop k).mono fun i hi _ j => (hk j).trans (hf hi x)
    exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨i,hi⟩ := ev.exists
  refine ⟨i,B,?_,?_⟩
  · intro j _ w hw x hx
    exact Nat.eq_zero_of_le_zero ((hw x).trans (Nat.sub_eq_zero_of_le (hi x hx j)).le)
  intro w hw
  suffices hh : ∀ᶠ j in atTop, ∀ x, (f i+w) x ≤ f j x from hh.exists
  rw [eventually_all]
  intro x
  by_cases h : Fix x
  · filter_upwards [eventually_ge_atTop i] with j hj
    simpa [hw x h] using hf hj x
  have unb : ∃ k, (f i+w) x ≤ f k x := by
    by_contra! h'
    have hh : BddAbove (Set.range (fun j => f j x)) := ⟨(f i+w) x,by
      rintro _ ⟨j,rfl⟩
      exact (h' j).le⟩
    obtain ⟨k,hk⟩ := Nat.sSup_mem (Set.range_nonempty (fun j => f j x)) hh
    exact h ⟨k,fun j => (le_csSup hh (Set.mem_range_self j)).trans hk.ge⟩
  obtain ⟨k,hk⟩ := unb
  exact (eventually_ge_atTop k).mono fun j hj => hk.trans (hf hj x)

def parity : SemilinearFormula 1 := .modular (fun _ => 1) 0 2

lemma even (m : ℕ) : parity.eval (fun _ => 2*m) := by
  simp [parity, SemilinearFormula.eval,Int.ModEq]

lemma odd (m : ℕ) : ¬ parity.eval (fun _ => 2*m+1) := by
  simp [parity, SemilinearFormula.eval,Int.ModEq]

def start (N : CRN s 1) (m : ℕ) := N.start (fun _ => m)

def extra (N : CRN s 1) (m : ℕ) : V s :=
  fun i => if N.inp 0 = i then m else 0

lemma addStart (N : CRN s 1) (n m : ℕ) :
    start N n + extra N m = start N (n+m) := by
  ext i
  simp [start, CRN.start,extra]
  split <;> omega

def inputs (N : CRN s 1) : M s where
  carrier := {u | ∃ n, u = extra N (2*n)}
  zero_mem' := ⟨0,by ext; simp [extra]⟩
  add_mem' := by
    rintro _ _ ⟨n,rfl⟩ ⟨m,rfl⟩
    refine ⟨n+m,?_⟩
    ext i
    simp [extra,mul_add]
    split <;> simp

lemma impossible (wf : N.WellFormed) (hs : N.StablyDecides parity.eval)
    {m : ℕ} (p : N.Reach (start N (2*m+1)) a)
    (hab : a ≤ b) (hb : N.OutputStable b true) : False := by
  obtain ⟨d,q,t,ht,hst⟩ := hs (fun _ => 2*m+1) a p
  have ht' : t = false := Bool.eq_false_iff.mpr (mt ht.mp (odd m))
  subst t
  obtain ⟨⟨i,hi,hv⟩,hno⟩ := (hst d .refl).1
  obtain ⟨v,rfl⟩ := exists_add_of_le hab
  have yes := (hb _ (shift q v)).2.2 i (by simp; omega) hv
  exact Finset.disjoint_left.mp wf.2.2.2 (by simpa using yes) (by simpa using hno i hi hv)

-- Higman gives nested traces on even inputs. The transfer lemma lets
-- us add one input to an even input and still reach a state dominated
-- by a stable yes state, contradicting stable decision on odd inputs.
lemma contradictionParity (wf : N.WellFormed) (hs : N.StablyDecides parity.eval)
    (many : ∀ K, ∃ m b l, K < m ∧ Trace N K (start N (2*m)) l b ∧
        N.OutputStable b true) : False := by
  choose m b l h using many
  obtain ⟨g,mono,sub⟩ := subseq l b
  obtain ⟨i,B,down,up⟩ := tailBox _ mono
  let I := g i
  let L := budget N (b I) (l I)
  let j := i + L + m I
  let J := g j
  have ij : i ≤ j := by unfold j; omega
  have hj : j ≤ J := g.strictMono.id_le j
  have hm : J < m J := (h J).1
  have bound : L ≤ J := by unfold j at *; omega
  let u := extra N (2*(m J - m I))
  let v := b J - b I
  have hv : ∀ w, w ≤ v → w ∈ B := down j ij
  have hu : u ∈ inputs N := ⟨_,rfl⟩
  have eq : start N (2*m I) + u = start N (2*m J) := by
    unfold u
    rw [addStart]
    congr 1
    unfold j at hj
    omega
  have eq' : b I + v = b J := add_tsub_cancel_of_le (mono ij)
  have path : Trace N J (start N (2*m I)+u) (l J) (b I+v) := by
    rw [eq,eq']
    exact (h J).2.1
  have hc := (transfer wf (h I).2.1 path (sub i j ij) bound hu (hv v le_rfl) hv).2
  have big : L < u (N.inp 0) := by
    simp [u,extra]
    unfold j at hj
    omega
  obtain ⟨x,⟨n,rfl⟩,_,hx⟩ := (hc (N.inp 0) big).1
  obtain ⟨w,hw,p⟩ := realize (h I).2.1 hx
  obtain ⟨k,hk⟩ := up w hw
  have he : E (N.inp 0) = extra N 1 := by
    ext z
    simp [E,Pi.single_apply,extra,eq_comm]
  rw [← add_assoc,he,addStart,addStart,← mul_add] at p
  exact impossible wf hs p hk (h (g k)).2.2

end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_execution_bounded_crn_polylog_time.main) := by
  intro H
  obtain ⟨s,N,C,e,wf,he,hs,ht⟩ := H 1 parity
  apply contradictionParity wf hs
  intro K
  obtain ⟨m,hm,hl⟩ := large C ((N.reactions.length+1 : ℝ) * ((2:ℝ)^K)^s)
    (by positivity) e K
  obtain ⟨b,T,hb,hT,low⟩ := ht (fun _ => 2*m) (by simp; omega)
  have hb' := hb.mpr (OMA_Helpers.even m)
  subst b
  simp only [Finset.univ_unique,Finset.sum_singleton] at hT low
  obtain ⟨d,p,hd⟩ := fastPath wf he hs (OMA_Helpers.even m) (by omega) hT (low.trans_lt hl)
  obtain ⟨l,h⟩ := traceOf p
  exact ⟨m,d,l,hm,h,hd⟩
