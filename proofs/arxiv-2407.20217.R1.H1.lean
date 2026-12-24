import OMAReductions.R_arxiv_2407_20217_R1

-- Credit: @longvvy

open OMA.S_arxiv_2407_20217
open OMA.R_arxiv_2407_20217_R1
open Finset
open scoped Classical
noncomputable section
namespace Astra

variable {V E W F : Type}

-- A deletion set is good if every two-coloring constant along the remaining
-- edges is constant on the whole graph. This criterion works with loops.

def Good (G : E → V × V) (D : Finset E) : Prop :=
  ∀ c : V → Bool, (∀ i, i ∉ D → c (G i).1 = c (G i).2) → ∀ a b, c a = c b

def Strong (G : E → V × V) (r : ℕ) : Prop :=
  ∀ D : Finset E, D.card ≤ r → Good G D

theorem good_iff (G : E → V × V) (D : Finset E) :
    Good G D ↔ ∀ a b, Relation.ReflTransGen
      (fun u v => ∃ i ∉ D, Endpoints (G i) u v) a b := by
  constructor
  · intro h a b
    let R := fun u v => ∃ i ∉ D, Endpoints (G i) u v
    let c := fun v => decide (Relation.ReflTransGen R a v)
    have H : ∀ i, i ∉ D → c (G i).1 = c (G i).2 := by
      intro i hi
      simp only [c, decide_eq_decide]
      exact ⟨fun p => p.tail ⟨i,hi,Or.inl rfl⟩, fun p => p.tail ⟨i,hi,Or.inr rfl⟩⟩
    have := h c H a b
    simpa [c, Relation.ReflTransGen.refl] using this
  · intro h c hc a b
    induction h a b with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨i,hi,he⟩ := step
      have := hc i hi
      rcases he with he|he <;> rw [he] at this
      · exact ih.trans this
      · exact ih.trans this.symm

theorem mono {G : E → V × V} {D T : Finset E} (h : Good G D) (s : T ⊆ D) :
    Good G T := fun c hc => h c (fun i hi => hc i (fun hx => hi (s hx)))

theorem conn {n m : ℕ} (G : MultiGraph n m) (S : Finset (Fin m)) :
    ConnectedWith G S ↔ Good G Sᶜ := by
  rw [good_iff]
  simp [ConnectedWith]

theorem full {n m : ℕ} (G : MultiGraph n m) :
    ConnectedWith G univ ↔ Good G ∅ := by simp [conn]

def diff (G : E → V × V) (c : V → Bool) (i : E) := xor (c (G i).1) (c (G i).2)

theorem dx (G : E → V × V) (c d : V → Bool) (i : E) :
    diff G (fun a => xor (c a) (d a)) i = xor (diff G c i) (diff G d i) := by
  simp only [diff]
  generalize c (G i).1 = a, c (G i).2 = b, d (G i).1 = x, d (G i).2 = y
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

theorem dz (G : E → V × V) (c : V → Bool) (i : E) :
    diff G c i = false ↔ c (G i).1 = c (G i).2 := by simp [diff]

-- Edge differences plus one vertex color determine the coloring. Counting
-- these bit strings gives the spanning lower bound without choosing a tree.
theorem bound [Fintype V] [Fintype E] [Nonempty V] {G : E → V × V}
    {D : Finset E} (h : Good G D) : Fintype.card V ≤ Dᶜ.card + 1 := by
  let v := Classical.arbitrary V
  let q := fun c : V → Bool => (fun i : ↥(Dᶜ) => diff G c i, c v)
  have inj : Function.Injective q := by
    intro c d eq
    have z := congrArg Prod.snd eq
    change c v = d v at z
    have hc : ∀ i, i ∉ D → xor (c (G i).1) (d (G i).1) = xor (c (G i).2) (d (G i).2) := by
      intro i hi
      have t : diff G c i = diff G d i :=
        congrFun (congrArg Prod.fst eq) ⟨i,mem_compl.mpr hi⟩
      rw [← dz G (fun a => xor (c a) (d a)), dx, t]
      simp
    funext a
    simpa [z] using h (fun x => xor (c x) (d x)) hc a v
  have H := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
    Fintype.card_coe, ← pow_succ] at H
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp H

-- If every edge is a bridge, every single-edge bit vector is a cut.
-- Their sums would realize all edge vectors using too few vertex colors.
theorem free [Fintype V] [Fintype E] {G : E → V × V} (h : Good G ∅)
    (size : Fintype.card V < Fintype.card E) : ∃ f, Good G {f} := by
  by_contra! no
  have one (i : E) : ∃ c : V → Bool, ∀ j, diff G c j = decide (j = i) := by
    have H := no i
    unfold Good at H
    push Not at H
    obtain ⟨c,hc,a,b,hab⟩ := H
    refine ⟨c,fun j => ?_⟩
    by_cases e : j = i
    · subst j
      have ne : diff G c i ≠ false := by
        intro eq
        apply hab
        refine h c (fun j _ => ?_) a b
        by_cases hj : j = i
        · exact hj.symm ▸ (dz G c i).mp eq
        · exact hc j (by simpa using hj)
      simpa using ne
    · simpa [e,dz] using hc j (by simpa using e)
  have all (S : Finset E) : ∃ c : V → Bool, ∀ j, diff G c j = decide (j ∈ S) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => false,by simp [diff]⟩
    | @insert i s hi ih =>
      obtain ⟨c,hc⟩ := ih
      obtain ⟨d,hd⟩ := one i
      refine ⟨fun a => xor (c a) (d a), fun j => ?_⟩
      by_cases e : j = i
      · subst j
        simp [dx,hc,hd,hi]
      · simp [dx,hc,hd,e]
  have sur : Function.Surjective (diff G) := by
    intro f
    obtain ⟨c,hc⟩ := all (univ.filter (fun j => f j = true))
    exact ⟨c,funext fun j => by simp [hc]⟩
  have H := Fintype.card_le_of_surjective _ sur
  simp only [Fintype.card_fun, Fintype.card_bool] at H
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) size).not_ge H

theorem improve {n m : ℕ} {G J : MultiGraph n m}
    (le : ∀ D, Good G D → Good J D)
    {D : Finset (Fin m)} (bad : ¬ Good G D) (ok : Good J D)
    (p : ℝ) (hp : 0 < p) (hq : p < 1) : reliability G p < reliability J p := by
  unfold reliability
  have sub (S) (H : ConnectedWith G S) : ConnectedWith J S :=
    (conn J S).mpr (le _ ((conn G S).mp H))
  have hq' : 0 < 1 - p := by linarith
  apply sum_lt_sum
  · intro S _
    by_cases H : ConnectedWith G S
    · rw [if_pos H,if_pos (sub S H)]
    · rw [if_neg H]
      split <;> positivity
  · have no : ¬ ConnectedWith G Dᶜ := by simpa [conn] using bad
    have yes : ConnectedWith J Dᶜ := by simpa [conn] using ok
    refine ⟨Dᶜ,by simp,?_⟩
    rw [if_neg no,if_pos yes]
    positivity

-- Contract the bridge, then use the freed vertex to subdivide a nonbridge.
-- Every previously good deletion stays good. Deleting the bridge alone
-- becomes good, yielding strict improvement at every interior probability.
theorem bridge {n m : ℕ} (G : MultiGraph n m) (hg : Good G ∅) (size : n < m)
    (weak : ¬ Strong G 1) :
    ∃ J : MultiGraph n m, ConnectedWith J univ ∧
      ∀ p : ℝ, 0 < p → p < 1 → reliability G p < reliability J p := by
  unfold Strong at weak
  push Not at weak
  obtain ⟨D,hd,hD⟩ := weak
  have one : D.card = 1 := by
    by_contra H
    exact hD (card_eq_zero.mp (show D.card = 0 by omega) ▸ hg)
  obtain ⟨e,rfl⟩ := card_eq_one.mp one
  obtain ⟨f,hf⟩ := free hg (by simpa using size)
  have ne : f ≠ e := by rintro rfl; contradiction
  let a := (G e).1
  let b := (G e).2
  have ab : a ≠ b := by
    intro eq
    apply hD
    intro c hc
    apply hg c
    intro i _
    by_cases hi : i = e
    · subst i; exact congrArg c eq
    exact hc i (by simpa using hi)
  let t := fun x => if x = a then b else x
  have ta : t a = b := if_pos rfl
  have tb : t b = b := if_neg ab.symm
  let J : MultiGraph n m := fun i =>
    if i = e then (a,t (G f).2) else if i = f then (t (G f).1,a)
    else (t (G i).1,t (G i).2)
  have le (S) (h : Good G S) : Good J S := by
    have he : e ∉ S := fun he => hD (mono h (singleton_subset_iff.mpr he))
    intro c hc x y
    have ce : c a = c (t (G f).2) := by simpa [J] using hc e he
    have H : ∀ i, i ∉ S → c (t (G i).1) = c (t (G i).2) := by
      intro i hi
      by_cases ei : i = e
      · subst i; exact congrArg c (ta.trans tb.symm)
      by_cases fi : i = f
      · subst i
        exact Eq.trans (by simpa [J,ne] using hc f hi : c (t (G f).1) = c a) ce
      simpa [J,ei,fi] using hc i hi
    have tok (z) : c z = c (t z) := by
      by_cases hz : z = a
      · rw [hz,ta,ce]
        exact (h (c ∘ t) H (G f).2 b).trans (congrArg c tb)
      · simp [t,hz]
    exact (tok x).trans ((h (c ∘ t) H x y).trans (tok y).symm)
  refine ⟨J,(full J).mpr (le ∅ hg),improve le hD ?_⟩
  intro c hc x y
  have H : ∀ i, i ∉ ({f} : Finset _) → c (t (G i).1) = c (t (G i).2) := by
    intro i hi
    have fi := mt mem_singleton.mpr hi
    by_cases ei : i = e
    · subst i; exact congrArg c (ta.trans tb.symm)
    simpa [J,ei,fi] using hc i (by simpa using ei)
  have cf : c (t (G f).1) = c a := by simpa [J,ne] using hc f (by simpa using ne)
  have all (z) : c z = c a := by
    by_cases hz : z = a
    · rw [hz]
    simpa [show t z = z from if_neg hz] using
      (show c (t z) = c a from (hf (c ∘ t) H z (G f).1).trans cf)
  exact (all x).trans (all y).symm

-- The map q assigns original edges to kernel edges. A deletion is allowed
-- precisely when no fiber is hit twice and the image is an allowed deletion.
-- Recording injectivity by cardinality makes this condition compositional.

def Tracks (G : E → V × V) (q : E → F) (H : F → W × W) :=
  ∀ D : Finset E, Good G D ↔ (D.image q).card = D.card ∧ Good H (D.image q)

theorem tracks_trans {U L : Type} {G : E → V × V} {q : E → F} {H : F → W × W}
    {r : F → L} {K : L → U × U} (h : Tracks G q H) (k : Tracks H r K) :
    Tracks G (r ∘ q) K := by
  intro D
  rw [h,k,← image_image]
  have := card_image_le (s := D) (f := q)
  have := card_image_le (s := D.image q) (f := r)
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨b.trans a,c⟩
  · rintro ⟨a,b⟩
    exact ⟨by omega,by omega,b⟩

def inc (G : E → V × V) (v : V) (i : E) := (G i).1 = v ∨ (G i).2 = v

def deg [Fintype E] (G : E → V × V) (v : V) :=
  (univ.filter (fun i => (G i).1 = v)).card + (univ.filter (fun i => (G i).2 = v)).card

theorem handshake [Fintype V] [Fintype E] (G : E → V × V) :
    ∑ v, deg G v = 2 * Fintype.card E := by
  have aux (f : E → V) : ∑ v, (univ.filter (fun i => f i = v)).card = Fintype.card E := by
    exact (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f)
      (fun _ _ => mem_univ _)).symm.trans card_univ
  unfold deg
  rw [sum_add_distrib,aux (fun i => (G i).1),aux (fun i => (G i).2),two_mul]

def touch [Fintype E] (G : E → V × V) (v : V) :=
  univ.filter (inc G v)

theorem touch_le [Fintype E] (G : E → V × V) (v : V) :
    (touch G v).card ≤ deg G v := by
  unfold deg
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  simpa [touch,inc] using hi

theorem touch_bad [Fintype E] [Nontrivial V] (G : E → V × V) (v : V) :
    ¬ Good G (touch G v) := by
  intro h
  obtain ⟨w,hw⟩ := exists_ne v
  have H := h (fun a => decide (a = v)) (by
    intro i hi
    simp [touch,inc] at hi
    simp [hi]) w v
  simp [hw] at H

theorem support_pair {G : E → V × V} (h : Strong G 1) {e f : E}
    (bad : ¬ Good G {e,f}) :
    ∃ c, ∀ i, diff G c i = true ↔ i = e ∨ i = f := by
  unfold Good at bad
  push Not at bad
  obtain ⟨c,hc,a,b,hab⟩ := bad
  have hit (x y : E) (p : ({x,y} : Finset E) = {e,f}) : diff G c x = true := by
    by_contra! no
    apply hab
    apply h {y} (by simp) c _ a b
    intro i hi
    by_cases eq : i = x
    · subst i
      exact (dz _ _ _).mp (by simpa using no)
    exact hc i (by rw [← p]; simpa [eq] using hi)
  refine ⟨c,fun i => ⟨fun hi => ?_,?_⟩⟩
  · by_contra ne
    have := (dz _ _ _).mpr (hc i (by simpa using ne))
    simp [hi] at this
  · rintro (rfl|rfl)
    · exact hit _ _ rfl
    · exact hit _ _ (pair_comm _ _)

abbrev Away {A : Type} (a : A) := {x // x ≠ a}

def foldAt {A : Type} (a b : A) (h : b ≠ a) (x : A) : Away a :=
  if hx : x = a then ⟨b,h⟩ else ⟨x,hx⟩

theorem fold_keep {A : Type} {a b : A} {h : b ≠ a} (x : Away a) :
    foldAt a b h x.val = x := by simp [foldAt,x.property]

theorem fold_val {A : Type} {a b : A} {h : b ≠ a} {x : A} (hx : x ≠ a) :
    (foldAt a b h x).val = x := by simp [foldAt,hx]

theorem fold_mem {a b : E} {h : b ≠ a} {D : Finset E} (x : Away a) :
    x ∈ D.image (foldAt a b h) ↔ x.val ∈ D ∨ (a ∈ D ∧ x.val = b) := by
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    by_cases eq : i = a
    · subst i; simp [foldAt,hi]
    · exact Or.inl (by rwa [fold_val eq])
  · rintro (hx|⟨ha,hx⟩)
    · exact mem_image.mpr ⟨x.val,hx,fold_keep x⟩
    · exact mem_image.mpr ⟨a,ha,Subtype.ext (by simp [foldAt,hx])⟩

theorem fold_card {a b : E} {h : b ≠ a} (D : Finset E) :
    (D.image (foldAt a b h)).card = D.card ↔ ¬ (a ∈ D ∧ b ∈ D) := by
  rw [card_image_iff]
  constructor
  · rintro H ⟨ha,hb⟩
    exact h (H hb ha (by simp [foldAt,h]))
  · intro H x hx y hy eq
    have p := congrArg Subtype.val eq
    change x ∈ D at hx
    change y ∈ D at hy
    by_cases ex : x = a <;> by_cases ey : y = a <;> simp [foldAt,ex,ey] at p <;> grind

-- For a two-edge cut, adding its cut coloring modulo two exchanges the
-- two boundary edges. Thus either can stand for both after contraction.

theorem swapGood {G : E → V × V} {e f : E} {c : V → Bool}
    (cut : ∀ i, diff G c i = true ↔ i = e ∨ i = f)
    {D S : Finset E} (he : e ∈ D) (hs : e ∉ S)
    (sub : ∀ i, i ∈ S → i ≠ f → i ∈ D) (hd : Good G D) : Good G S := by
  intro d hh
  have heq : diff G d f = false := by
    by_contra! H
    have all : ∀ i, i ∉ D → xor (d (G i).1) (c (G i).1) = xor (d (G i).2) (c (G i).2) := by
      intro i hi
      rw [← dz G (fun v => xor (d v) (c v)),dx]
      by_cases eq : i = f
      · subst i; simp [show diff G d f = true by simpa using H,(cut f).mpr (Or.inr rfl)]
      have ne : i ≠ e := by rintro rfl; contradiction
      have zz : diff G c i ≠ true := by simp [cut,ne,eq]
      have ni : i ∉ S := fun h => hi (sub i h eq)
      simp [(dz _ _ _).mpr (hh i ni),show diff G c i = false by simpa using zz]
    have eq := (dz G (fun v => xor (d v) (c v)) e).mpr
      (hd (fun v => xor (d v) (c v)) all (G e).1 (G e).2)
    simp [dx,(dz _ _ _).mpr (hh e hs),(cut e).mpr (Or.inl rfl)] at eq
  apply hd d
  intro i hi
  by_cases eq : i = f
  · subst i; exact (dz _ _ _).mp heq
  exact hh i (fun h => hi (sub i h eq))

def shrink (G : E → V × V) (e : E) (a b : V) (h : b ≠ a) :
    Away e → Away a × Away a := fun i =>
  (foldAt a b h (G i).1, foldAt a b h (G i).2)

theorem shrGood {G : E → V × V} {e : E} {a b : V} (h : b ≠ a)
    (he : Endpoints (G e) a b) (S : Finset (Away e)) :
    Good (shrink G e a b h) S ↔ Good G (S.image Subtype.val) := by
  constructor
  · intro H c hc x y
    have eq : c a = c b := by
      have z := hc e (by simp)
      rcases he with ha|ha <;> rw [ha] at z
      · exact z
      · exact z.symm
    have t (v : V) : c (foldAt a b h v).val = c v := by
      by_cases hv : v = a <;> simp [foldAt,hv,eq]
    have K (i : Away e) (hi : i ∉ S) : c (shrink G e a b h i).1.val =
        c (shrink G e a b h i).2.val := by
      simp only [shrink,t]
      apply hc
      intro hz
      obtain ⟨j,hj,eq'⟩ := mem_image.mp hz
      exact hi (Subtype.ext eq' ▸ hj)
    simpa only [t] using H (fun v => c v.val) K (foldAt a b h x) (foldAt a b h y)
  · intro H c hc x y
    have K (i) (hi : i ∉ S.image Subtype.val) :
        c (foldAt a b h (G i).1) = c (foldAt a b h (G i).2) := by
      by_cases eq : i = e
      · subst i; rcases he with ha|ha <;> simp [ha,foldAt,h]
      exact hc ⟨i,eq⟩ (fun hz => hi (mem_image.mpr ⟨_,hz,rfl⟩))
    simpa only [fold_keep] using H (fun v => c (foldAt a b h v)) K x.val y.val

theorem shrTracks {G : E → V × V} {e f : E} {a b : V} (h : b ≠ a)
    (he : Endpoints (G e) a b) (ne : f ≠ e) (hg : Strong G 1)
    (bad : ¬ Good G {e,f}) :
    Tracks G (foldAt e f ne) (shrink G e a b h) := by
  intro D
  rw [show (fun a b : Away e => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq (Away e)) from Subsingleton.elim _ _]
  rw [fold_card (h := ne) D,shrGood h he]
  let S := (D.image (foldAt e f ne)).image Subtype.val
  have mem (i : E) : i ∈ S ↔ i ≠ e ∧ (i ∈ D ∨ e ∈ D ∧ i = f) := by
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact ⟨x.property,(fold_mem x).mp hx⟩
    · rintro ⟨hi,hs⟩
      exact mem_image.mpr ⟨⟨i,hi⟩,(fold_mem _).mpr hs,rfl⟩
  change Good G D ↔ _ ∧ Good G S
  by_cases hx : e ∈ D
  · obtain ⟨c,hc⟩ := support_pair hg bad
    constructor
    · intro H
      refine ⟨fun p => bad (mono H (insert_subset_iff.mpr ⟨p.1,singleton_subset_iff.mpr p.2⟩)),swapGood hc hx (by simp [mem]) ?_ H⟩
      intro i hi ni
      simpa [ni] using ((mem i).mp hi).2
    · rintro ⟨p,H⟩
      apply swapGood (e := f) (f := e) (c := c) (fun i => (hc i).trans or_comm)
        (by simp [mem,ne,hx]) (fun hf => p ⟨hx,hf⟩) _ H
      exact fun i hi ni => (mem i).mpr ⟨ni,Or.inl hi⟩
  · have eq : S = D := by ext i; rw [mem]; grind
    simp [eq,hx]

theorem shrStrong {G : E → V × V} {e : E} {a b : V} (h : b ≠ a)
    (he : Endpoints (G e) a b) (hg : Strong G 1) :
    Strong (shrink G e a b h) 1 := by
  intro D hd
  exact (shrGood h he D).mpr (hg _ (card_image_le.trans hd))

theorem pairEnds {G : E → V × V} {e f : E} (hg : Strong G 1)
    (bad : ¬ Good G {e,f}) : (G e).2 ≠ (G e).1 := by
  obtain ⟨c,hc⟩ := support_pair hg bad
  intro eq
  have z := (hc e).mpr (Or.inl rfl)
  simp [diff,eq] at z

-- Two incident edges cannot be split off together if they lie in a common
-- three-edge cut. We rule out crossing cuts of this kind by considering
-- the two differences of their shores away from the common vertex.

def Triple (G : E → V × V) (a b f : E) :=
  ∃ c, ∀ i, diff G c i = true ↔ i = a ∨ i = b ∨ i = f

theorem small (G : E → V × V) (h : Strong G 2) (c : V → Bool) (a b : E)
    (hx : ∀ i, diff G c i = true → i = a ∨ i = b) : ∀ v w, c v = c w := by
  apply h {a,b} ((card_insert_le _ _).trans (by simp)) c
  intro i hi
  rw [← dz G c]
  exact Bool.not_eq_true _ |>.mp (fun eq => hi (by simpa using hx i eq))

def cell (c d : V → Bool) (v : V) (x : V) := decide (c x ≠ c v ∧ d x = d v)

theorem cellHit {G : E → V × V} {v : V} {i : E} (hi : inc G v i)
    {c d : V → Bool} :
    diff G (cell c d v) i = true ↔ diff G c i = true ∧ diff G d i ≠ true := by
  rcases hi with h|h <;> simp [cell,diff,h]
  grind

theorem cellDiff {G : E → V × V} {v : V} {i : E} {c d : V → Bool}
    (h : diff G (cell c d v) i = true) :
    diff G c i = true ∨ diff G d i = true := by
  by_contra! p
  have x := (dz G c i).mp (by simpa using p.1)
  have y := (dz G d i).mp (by simpa using p.2)
  simp [diff,cell,x,y] at h

theorem crossing {G : E → V × V} {a b f j g : E} {v : V} (h : Strong G 2)
    (ha : inc G v a) (hb : inc G v b) (hj : inc G v j)
    (ba : b ≠ a) (ja : j ≠ a) (jb : j ≠ b) (jf : j ≠ f)
    (x : Triple G a b f) (y : Triple G a j g) : False := by
  obtain ⟨c,hc⟩ := x
  obtain ⟨d,hd⟩ := y
  have bg : b ≠ g := by
    intro bg
    subst g
    have s := small G h (fun w => xor (c w) (d w)) f j (by
      intro i hi
      rw [dx] at hi
      specialize hc i
      specialize hd i
      cases p : diff G c i <;> cases q : diff G d i <;> simp [p,q] at hi hc hd <;> grind)
    have z := (dz G (fun w => xor (c w) (d w)) j).mpr (s _ _)
    have no : diff G c j ≠ true := by simp [hc,ja,jb,jf]
    simp [dx,show diff G c j = false by simpa using no,(hd j).mpr (by simp)] at z
  have first : diff G (cell c d v) f = true := by
    by_contra no
    have s := small G h (cell c d v) b g (by
      intro i hi
      have u := cellDiff hi
      rw [hc,hd] at u
      have xa : i ≠ a := by
        rintro rfl
        simp [cellHit ha,hc,hd] at hi
      have xj : i ≠ j := by
        rintro rfl
        simp [cellHit hj,hc,hd] at hi
      grind)
    have z := (dz G (cell c d v) b).mpr (s _ _)
    have t : diff G (cell c d v) b = true := by simp [cellHit hb,hc,hd,ba,jb.symm,bg]
    simp [t] at z
  have second : diff G (cell d c v) f = true := by
    by_contra no
    have s := small G h (cell d c v) j g (by
      intro i hi
      have u := cellDiff hi
      rw [hd,hc] at u
      have xa : i ≠ a := by
        rintro rfl
        simp [cellHit ha,hc,hd] at hi
      have xb : i ≠ b := by
        rintro rfl
        simp [cellHit hb,hc,hd] at hi
      grind)
    have z := (dz G (cell d c v) j).mpr (s _ _)
    have t : diff G (cell d c v) j = true := by simp [cellHit hj,hc,hd,ja,jb,jf]
    simp [t] at z
  have fa : f ≠ a := by rintro rfl; simp [cellHit ha,hc,hd] at first
  have fg : f ≠ g := by
    intro eq
    subst g
    have s := small G h (fun w => xor (c w) (d w)) b j (by
      intro i hi
      rw [dx] at hi
      specialize hc i
      specialize hd i
      cases p : diff G c i <;> cases q : diff G d i <;> simp [p,q] at hi hc hd <;> grind)
    have z := (dz G (fun w => xor (c w) (d w)) j).mpr (s _ _)
    have no : diff G c j ≠ true := by simp [hc,ja,jb,jf]
    simp [dx,show diff G c j = false by simpa using no,(hd j).mpr (by simp)] at z
  have no : diff G d f ≠ true := by simp [hd,fa,jf.symm,fg]
  have eq := (dz G d f).mp (by simpa using no)
  by_cases Z : d (G f).2 = d v
  · simp [cell,diff,eq,Z] at second
  · simp [cell,diff,eq,Z] at first

-- Pick an incident pair. If a three-edge cut contains it, replace the
-- second edge by one outside that cut. A loop can be used immediately.

theorem findPair [Fintype E] [Fintype V] (G : E → V × V) (h : Strong G 2)
    (size : Fintype.card E = Fintype.card V + 5) (lt : Fintype.card V < 10) :
    ∃ v a b, inc G v a ∧ inc G v b ∧ b ≠ a ∧ ∀ f, ¬ Triple G a b f := by
  have big : ∃ v, 4 ≤ deg G v := by
    by_contra! H
    have z : (∑ v, deg G v) ≤ ∑ _v : V, 3 :=
      sum_le_sum fun v _ => Nat.le_of_lt_succ (H v)
    rw [handshake] at z
    simp at z
    omega
  obtain ⟨v,hv⟩ := big
  let A := univ.filter (fun i => (G i).1 = v)
  let B := univ.filter (fun i => (G i).2 = v)
  change 4 ≤ A.card + B.card at hv
  have mem (i) : i ∈ A ∪ B ↔ inc G v i := by simp [A,B,inc]
  have n : 2 ≤ (A ∪ B).card := by
    have : A.card ≤ (A ∪ B).card := card_le_card subset_union_left
    have : B.card ≤ (A ∪ B).card := card_le_card subset_union_right
    omega
  by_cases loop : (A ∩ B).Nonempty
  · obtain ⟨a,ha⟩ := loop
    obtain ⟨b,hb⟩ := exists_mem_ne (s := A ∪ B) (by omega) a
    refine ⟨v,a,b,(mem a).mp (mem_union_left _ (mem_inter.mp ha).1),(mem b).mp hb.1,hb.2,?_⟩
    rintro f ⟨c,hc⟩
    simp [A,B] at ha
    have z := (hc a).mpr (by simp)
    simp [diff,ha] at z
  have m : 4 ≤ (A ∪ B).card := by
    have t := card_union_add_card_inter A B
    rw [not_nonempty_iff_eq_empty.mp loop,card_empty] at t
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (A ∪ B).card by omega)
  obtain ⟨b,hb,ba⟩ := exists_mem_ne (s := A ∪ B) (by omega) a
  refine ⟨v,a,?_⟩
  by_cases z : ∀ f, ¬ Triple G a b f
  · exact ⟨b,(mem a).mp ha,(mem b).mp hb,ba,z⟩
  push Not at z
  obtain ⟨f,hf⟩ := z
  have low : ({a,b,f} : Finset _).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card (show
    ({a,b,f} : Finset _).card < (A ∪ B).card by omega)
  simp at hj'
  exact ⟨j,(mem a).mp ha,(mem j).mp hj,hj'.1,fun g hg =>
    crossing h ((mem a).mp ha) ((mem b).mp hb) ((mem j).mp hj) ba hj'.1 hj'.2.1 hj'.2.2 hf hg⟩

-- Move one end of each chosen edge to a fresh vertex, attached to the
-- old one by a new edge. The latter has empty fiber and is always retained.

def other (v : V) (p : V × V) := if p.1 = v then p.2 else p.1

theorem endsOther {G : E → V × V} {i : E} {v : V} (h : inc G v i) :
    Endpoints (G i) v (other v (G i)) := by
  by_cases eq : (G i).1 = v
  · left; rw [other,if_pos eq,← eq]
  right
  have p := h.resolve_left eq
  rw [other,if_neg eq,← p]

def expand (G : E → V × V) (v : V) (a b : E) :
    Option E → Option V × Option V
  | none => (none,some v)
  | some i => if i = a ∨ i = b then (none,some (other v (G i)))
    else (some (G i).1,some (G i).2)

theorem agree {G : E → V × V} {a b : E} {v : V} (ha : inc G v a) (hb : inc G v b)
    {c : Option V → Bool} (hv : c none = c (some v)) (i : E) :
    c (expand G v a b (some i)).1 = c (expand G v a b (some i)).2 ↔
      c (some (G i).1) = c (some (G i).2) := by
  simp only [expand]
  split
  · rename_i hi
    have h : inc G v i := by rcases hi with rfl|rfl <;> assumption
    rw [show c (none, some (other v (G i))).1 = c (some v) from hv]
    change c (some v) = c (some (other v (G i))) ↔ _
    generalize hx : other v (G i) = w
    have he := endsOther h
    rw [hx] at he
    rcases he with t|t <;> rw [t]
    exact eq_comm
  · rfl

theorem expanded {G : E → V × V} {a b : E} {v : V} (ha : inc G v a) (hb : inc G v b) :
    Tracks G some (expand G v a b) := by
  intro D
  refine iff_of_eq ?_
  have card : (D.image some).card = D.card := card_image_of_injective D (Option.some_injective _)
  rw [show (fun a b : Option E => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq (Option E)) from Subsingleton.elim _ _]
  rw [and_iff_right card]
  apply propext
  constructor
  · intro h c hc x y
    have hv : c none = c (some v) := hc none (by simp)
    have s := h (c ∘ some) (fun i hi => (agree ha hb hv i).mp (hc _ (by simpa using hi)))
    cases x <;> cases y <;> first | rfl | exact s _ _ | rw [hv]; exact s _ _
  · intro h c hc x y
    let d : Option V → Bool := fun w => c (w.getD v)
    apply h d _ (some x) (some y)
    rintro (_|i) hi
    · rfl
    exact (agree ha hb (c := d) rfl i).mpr (hc i (by simpa using hi))

theorem expandedStrong {G : E → V × V} {a b : E} {v : V} (hg : Strong G 2)
    (ha : inc G v a) (hb : inc G v b) (ne : b ≠ a) (safe : ∀ f, ¬ Triple G a b f) :
    Strong (expand G v a b) 2 := by
  intro D hd c hc x y
  by_cases hv : c none = c (some v)
  · let S := D.preimage some (Option.some_injective E).injOn
    have hs : S.card ≤ 2 := by
      rw [← card_image_of_injective S (Option.some_injective E)]
      exact le_trans (card_le_card (by
        intro i hi
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        simpa [S] using hj)) hd
    have s := hg S hs (c ∘ some) (fun i hi =>
      (agree ha hb hv i).mp (hc _ (by simpa [S] using hi)))
    cases x <;> cases y <;> first | rfl | exact s _ _ | rw [hv]; exact s _ _
  have hD : none ∈ D := Classical.byContradiction fun H => hv (hc none H)
  have one : (D.erase none).card ≤ 1 := by rw [card_erase_of_mem hD]; omega
  have uniq {i j : E} (hi : some i ∈ D) (hj : some j ∈ D) : i = j :=
    Option.some.inj (card_le_one.mp one _ (mem_erase.mpr ⟨by simp,hi⟩) _
      (mem_erase.mpr ⟨by simp,hj⟩))
  obtain ⟨f,hf⟩ : ∃ f, ∀ i : E, some i ∈ D → i = f := by
    by_cases H : ∃ i : E, some i ∈ D
    · obtain ⟨i,hi⟩ := H
      exact ⟨i,fun j hj => uniq hj hi⟩
    exact ⟨a,fun i hi => False.elim (H ⟨i,hi⟩)⟩
  let d := c ∘ some
  have nc (s : ∀ u w, d u = d w) : False := by
    have hit (i) (hi : i = a ∨ i = b) : some i ∈ D := by
      by_contra no
      have z := hc (some i) no
      simp only [expand,if_pos hi] at z
      exact hv (z.trans (s _ v))
    exact ne (uniq (hit b (by simp)) (hit a (by simp)))
  have sub (i) (hi : diff G d i = true) : i = a ∨ i = b ∨ i = f := by
    by_contra! p
    have z := hc (some i) (fun H => p.2.2 (hf _ H))
    simp [expand,p.1,p.2.1] at z
    have H := (dz G d i).mpr z
    simp [hi] at H
  exfalso
  apply safe f
  refine ⟨d,fun i => ⟨sub i,?_⟩⟩
  rintro (rfl|rfl|rfl) <;> by_contra no
  · exact nc (small G hg d b f (by intro j hj; specialize sub j hj; grind))
  · exact nc (small G hg d a f (by intro j hj; specialize sub j hj; grind))
  · exact nc (small G hg d a b (by intro j hj; specialize sub j hj; grind))

-- For the positive case, keep walks in the original graph in both
-- orientations. Their lengths and coverage are specified by the fibers.

section

variable {U L : Type}

def fiber [Fintype L] (q : L → E) (i : E) := univ.filter (fun j => q j = i)

def Walk (G : L → U × U) (A : Finset L) (a b : U) :=
  ∃ (t : ℕ → U) (j : ℕ → L), t 0 = a ∧ t A.card = b ∧
    (∀ k, k < A.card → Endpoints (G (j k)) (t k) (t (k+1))) ∧
    ∀ l ∈ A, ∃ k, k < A.card ∧ j k = l

def Shows [Fintype L] (G : L → U × U) (q : L → E) (H : E → V × V) :=
  ∃ w : V → U, ∀ i a b, Endpoints (H i) a b → Walk G (fiber q i) (w a) (w b)

theorem cat {G : L → U × U} {A B : Finset L} {a b c : U}
    (x : Walk G A a b) (y : Walk G B b c) (dis : Disjoint A B) :
    Walk G (A ∪ B) a c := by
  obtain ⟨s,i,h0,hs,hi,hA⟩ := x
  obtain ⟨t,j,ht,h1,hj,hB⟩ := y
  unfold Walk
  rw [card_union_of_disjoint dis]
  let v := fun k => if k ≤ A.card then s k else t (k - A.card)
  let e := fun k => if k < A.card then i k else j (k - A.card)
  have tailV (k : ℕ) (hk : A.card ≤ k) : v k = t (k - A.card) := by
    unfold v
    split
    · have he : k = A.card := by omega
      simp [he,hs,ht]
    · rfl
  refine ⟨v,e,by simp [v,h0],by rw [tailV _ (by omega)]; simpa using h1,?_,?_⟩
  · intro k hk
    by_cases h : k < A.card
    · simpa [v,e,h,h.le,show k+1 ≤ A.card by omega] using hi k h
    rw [tailV k (by omega),tailV (k+1) (by omega),show k+1-A.card = k-A.card+1 by omega]
    simpa [e,h] using hj (k-A.card) (by omega)
  · intro l hl
    rcases mem_union.mp hl with h|h
    · obtain ⟨k,hk,rfl⟩ := hA l h
      exact ⟨k,by omega,by simp [e,hk]⟩
    · obtain ⟨k,hk,rfl⟩ := hB l h
      exact ⟨A.card+k,by omega,by simp [e]⟩

theorem start [Fintype L] (G : L → U × U) : Shows G id G := by
  refine ⟨id,fun i a b he => ?_⟩
  have eq : fiber id i = {i} := by ext; simp [fiber]
  rw [eq]
  refine ⟨fun k => if k = 0 then a else b, fun _ => i, rfl, by simp,?_,?_⟩
  · intro k hk
    simp at hk
    subst k
    exact he
  · intro l hl
    exact ⟨0,by simp,(mem_singleton.mp hl).symm⟩

theorem flipEnd {x : V × V} {a b : V} (h : Endpoints x a b) : Endpoints x b a := Or.symm h

theorem bothWays {x : V × V} {a b c d : V} (h : Endpoints x a b) (k : Endpoints x c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold Endpoints at *
  grind

theorem showShrink [Fintype L] {G : L → U × U} {q : L → E} {H : E → V × V}
    (s : Shows G q H) {a b c : V} {e f : E} (ne : f ≠ e) (hb : b ≠ a) (hc : c ≠ a)
    (he : Endpoints (H e) a b) (hf : Endpoints (H f) a c)
    (only : ∀ i, inc H a i → i = e ∨ i = f) :
    Shows G (foldAt e f ne ∘ q) (shrink H e a b hb) := by
  obtain ⟨w,hw⟩ := s
  refine ⟨fun v => w v.val, fun i x y hxy => ?_⟩
  have p (j : L) : j ∈ fiber (foldAt e f ne ∘ q) i ↔
      q j = i.val ∨ q j = e ∧ i.val = f := by
    have t := fold_mem (h := ne) (D := {q j}) i
    simpa [fiber,eq_comm] using t
  by_cases eq : i.val = f
  · have z : fiber (foldAt e f ne ∘ q) i = fiber q e ∪ fiber q f := by
      ext j
      rw [p,mem_union]
      simp [fiber,eq,or_comm]
    have dis : Disjoint (fiber q e) (fiber q f) := by
      simp only [disjoint_left,fiber,mem_filter,mem_univ,true_and]
      grind
    have ends : Endpoints (shrink H e a b hb i) ⟨b,hb⟩ ⟨c,hc⟩ := by
      unfold shrink
      rw [eq]
      rcases hf with k|k <;> simp [k,foldAt,hc,Endpoints]
    rw [z]
    rcases bothWays hxy ends with ⟨rfl',rfl''⟩|⟨rfl',rfl''⟩ <;> rw [rfl',rfl'']
    · exact cat (hw _ _ _ (flipEnd he)) (hw _ _ _ hf) dis
    · rw [union_comm]
      exact cat (hw _ _ _ (flipEnd hf)) (hw _ _ _ he) dis.symm
  have z : fiber (foldAt e f ne ∘ q) i = fiber q i.val := by
    ext j
    rw [p]
    simp [fiber,eq]
  rw [z]
  apply hw
  have ni : ¬ inc H a i.val := fun hi => (only _ hi).elim i.property eq
  unfold inc at ni
  push Not at ni
  rcases hxy with k|k <;> unfold shrink at k <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj k <;>
    rw [fold_val ni.1,fold_val ni.2]
  · left; rfl
  · right; rfl

end

-- Reduce the vertex count by contraction until the graph is three-edge-
-- connected, then split vertices to reach ten. Above ten vertices, always
-- suppress a degree-two vertex so that its two walks concatenate. Below
-- ten, a later split forces a zero weight and no lift is required.

section

variable {U L : Type}

abbrev Kernel := PetersenEdge → PetersenVertex × PetersenVertex

def Result [Fintype L] (G : L → U × U) :=
  ∃ (K : Kernel) (r : L → PetersenEdge), Tracks G r K ∧ Strong K 2 ∧
    (∀ v, deg K v = 3) ∧ (Function.Surjective r → Shows G r K)

theorem cubicDegree [Fintype V] [Fintype E] {H : E → V × V}
    (hv : Fintype.card V = 10) (he : Fintype.card E = 15) (h : Strong H 2) :
    ∀ v, deg H v = 3 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have low (v : V) : 3 ≤ deg H v := by
    by_contra! z
    exact touch_bad H v (h _ ((touch_le H v).trans (by omega)))
  intro v
  by_contra no
  have z : (∑ _i : V, 3) < ∑ i, deg H i :=
    sum_lt_sum (fun i _ => low i) ⟨v,mem_univ _,(low v).lt_of_ne (Ne.symm no)⟩
  simp [handshake,hv,he] at z

theorem ten [Fintype L] [Fintype V] [Fintype E] {G : L → U × U}
    {q : L → E} {H : E → V × V}
    (hv : Fintype.card V = 10) (he : Fintype.card E = 15) (h : Strong H 2)
    (tr : Tracks G q H) (sh : Function.Surjective q → Shows G q H) : Result G := by
  let v : PetersenVertex ≃ V := Fintype.equivOfCardEq (by simp [PetersenVertex,ZMod.card,hv])
  let e : PetersenEdge ≃ E := Fintype.equivOfCardEq (by simp [PetersenEdge,ZMod.card,he])
  let K : Kernel := fun i => (v.symm (H (e i)).1,v.symm (H (e i)).2)
  have gc (D : Finset PetersenEdge) : Good K D ↔ Good H (D.image e) := by
    constructor
    · intro p c hc x y
      have t := p (c ∘ v) (by
        intro i hi
        simpa [K] using hc (e i) (by simpa using hi)) (v.symm x) (v.symm y)
      simpa using t
    · intro p c hc x y
      have t := p (c ∘ v.symm) (by
        intro i hi
        have z := hc (e.symm i) (fun hi' => hi (mem_image.mpr ⟨_,hi',e.apply_symm_apply _⟩))
        simpa [K] using z) (v x) (v y)
      simpa using t
  have t : Tracks H e.symm K := by
    intro D
    rw [show (fun a b : PetersenEdge => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq PetersenEdge) from Subsingleton.elim _ _]
    rw [gc,card_image_of_injective _ e.symm.injective,image_image]
    simp
  have st : Strong K 2 := fun D hd => (gc D).mpr (h _ (card_image_le.trans hd))
  refine ⟨K,e.symm ∘ q,tracks_trans tr t,st,cubicDegree
    (by simp [PetersenVertex,ZMod.card]) (by simp [PetersenEdge,ZMod.card]) st,?_⟩
  intro sur
  obtain ⟨w,hw⟩ := sh (by
    intro i
    obtain ⟨j,hj⟩ := sur (e.symm i)
    exact ⟨j,e.symm.injective hj⟩)
  refine ⟨w ∘ v,fun i x y hxy => ?_⟩
  have eq : fiber (e.symm ∘ q) i = fiber q (e i) := by
    ext; simp [fiber,Equiv.symm_apply_eq]
  rw [eq]
  apply hw
  rcases hxy with hx|hx
  · left; simpa [K] using congrArg (Prod.map v v) hx
  · right; simpa [K] using congrArg (Prod.map v v) hx

theorem inflate [Fintype L] {G : L → U × U} (k : ℕ)
    {V E : Type} [Fintype V] [Fintype E] {q : L → E} {H : E → V × V}
    (size : Fintype.card E = Fintype.card V + 5)
    (rem : Fintype.card V + k = 10) (h : Strong H 2)
    (tr : Tracks G q H) (sh : k = 0 → Function.Surjective q → Shows G q H) : Result G := by
  induction k generalizing V E with
  | zero => exact ten (by omega) (by omega) h tr (sh rfl)
  | succ k ih =>
    obtain ⟨v,a,b,ha,hb,ne,ok⟩ := findPair H h size (by omega)
    have r := expandedStrong h ha hb ne ok
    apply ih _ _ r (tracks_trans tr (expanded ha hb))
    · intro _ sur
      obtain ⟨j,hj⟩ := sur none
      simp at hj
    · simp [size]
    · simp; omega

theorem minSize [Fintype V] [Fintype E] {H : E → V × V}
    (size : Fintype.card E = Fintype.card V + 5)
    (big : 10 < Fintype.card V) : ∃ a, (touch H a).card ≤ 2 := by
  by_contra! no
  have t : (∑ _ : V, 3) ≤ ∑ v, deg H v :=
    sum_le_sum fun v _ => Nat.succ_le_of_lt ((no v).trans_le (touch_le H v))
  rw [handshake] at t
  simp at t
  omega

theorem awayCard [Fintype E] (e : E) : Fintype.card (Away e) = Fintype.card E - 1 := by
  exact (Fintype.card_subtype_compl (fun x => x = e)).trans (by rw [Fintype.card_subtype_eq])

theorem reduceStep [Fintype L] [Fintype V] [Fintype E] {G : L → U × U}
    {q : L → E} {H : E → V × V}
    (size : Fintype.card E = Fintype.card V + 5)
    (h : Strong H 1) (no : ¬ Strong H 2)
    (sh : 10 ≤ Fintype.card V → Shows G q H) :
    ∃ (a b : V) (e f : E) (hb : b ≠ a) (ne : f ≠ e), Endpoints (H e) a b ∧
      ¬ Good H {e,f} ∧
      (10 < Fintype.card V → Shows G (foldAt e f ne ∘ q) (shrink H e a b hb)) := by
  by_cases big : 10 < Fintype.card V
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a,ha⟩ := minSize (H := H) size big
    have bad := touch_bad H a
    have two : (touch H a).card = 2 := by
      by_contra hi
      exact bad (h _ (by omega))
    obtain ⟨e,f,ef,eq⟩ := card_eq_two.mp two
    rw [eq] at bad
    have mem (i) : inc H a i ↔ i = e ∨ i = f := by
      simpa [touch] using (show i ∈ touch H a ↔ i ∈ ({e,f} : Finset E) by rw [eq])
    have pick (i) (hi : inc H a i) (ni : (H i).2 ≠ (H i).1) :
        ∃ b, b ≠ a ∧ Endpoints (H i) a b := by
      rcases hi with x|x
      · exact ⟨(H i).2,x ▸ ni,Or.inl (by rw [← x])⟩
      · exact ⟨(H i).1,x ▸ ni.symm,Or.inr (by rw [← x])⟩
    obtain ⟨b,hb,he⟩ := pick e ((mem e).mpr (by simp)) (pairEnds h bad)
    obtain ⟨c,hc,hf⟩ := pick f ((mem f).mpr (by simp))
      (pairEnds (f := e) h (by rw [pair_comm]; exact bad))
    exact ⟨a,b,e,f,hb,ef.symm,he,bad,fun _ => showShrink (sh big.le) ef.symm hb hc he hf
      (fun i => (mem i).mp)⟩
  · unfold Strong at no
    push Not at no
    obtain ⟨D,hd,bad⟩ := no
    have two : D.card = 2 := by
      by_contra hi
      exact bad (h _ (by omega))
    obtain ⟨e,f,ef,rfl⟩ := card_eq_two.mp two
    exact ⟨_,_,e,f,pairEnds h bad,ef.symm,Or.inl rfl,bad,fun p => (big p).elim⟩

theorem distill [Fintype L] {G : L → U × U} (k : ℕ)
    {V E : Type} [Fintype V] [Fintype E] {q : L → E} {H : E → V × V}
    (size : Fintype.card E = Fintype.card V + 5) (num : Fintype.card V = k)
    (h : Strong H 1) (tr : Tracks G q H)
    (sh : 10 ≤ Fintype.card V → Shows G q H) : Result G := by
  induction k using Nat.strong_induction_on generalizing V E with
  | h k ih =>
    by_cases ok : Strong H 2
    · have le : Fintype.card V ≤ 10 := by
        by_contra! big
        have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨a,ha⟩ := minSize (H := H) size big
        exact touch_bad H a (ok _ ha)
      apply inflate (10-k) size (by omega) ok tr
      exact fun zero _ => sh (by omega)
    obtain ⟨a,b,e,f,hb,ne,he,bad,hs⟩ := reduceStep size h ok sh
    have pos := Fintype.card_pos_iff.mpr (Nonempty.intro a)
    refine ih (Fintype.card (Away a)) (by rw [awayCard]; omega) ?_ rfl (shrStrong hb he h)
      (tracks_trans tr (shrTracks hb he ne h bad)) ?_
    · rw [awayCard,awayCard]; omega
    · rw [awayCard]
      exact fun h' => hs (by omega)

end

-- For each good kernel deletion, choose one original edge independently
-- from every selected fiber. The resulting product counts all its lifts.

theorem totalWeight [Fintype E] [Fintype F] (q : E → F) :
    ∑ i, (fiber q i).card = Fintype.card E :=
  (card_eq_sum_card_fiberwise (f := q) (s := univ) (t := univ) (fun _ _ => mem_univ _)).symm.trans
    card_univ

theorem selections [Fintype E] {G : E → V × V} {K : F → W × W}
    {q : E → F} (tr : Tracks G q K) (k : ℕ) (S : Finset F) (hs : S.card = k)
    (ok : Good K S) :
    (((univ.powersetCard k).filter (Good G)).filter
        (fun D => D.image q = S)).card = ∏ i ∈ S, (fiber q i).card := by
  let A := Fintype.piFinset (fun i : S => fiber q i.val)
  have m (u : S → E) : u ∈ A ↔ ∀ i, q (u i) = i.val := by
    simp [A,Fintype.mem_piFinset,fiber]
  have im (u : S → E) (hu : u ∈ A) : (univ.image u).image q = S := by
    rw [image_image]
    ext i
    simp only [mem_image,mem_univ,true_and,Function.comp_apply,(m u).mp hu]
    exact ⟨fun ⟨x,hx⟩ => hx ▸ x.property,fun hi => ⟨⟨i,hi⟩,rfl⟩⟩
  have cnt : A.card = ∏ i ∈ S, (fiber q i).card := by
    unfold A
    rw [Fintype.card_piFinset]
    exact prod_attach S (fun i => (fiber q i).card)
  rw [← cnt]
  symm
  refine card_bij (fun u _ => univ.image u) ?_ ?_ ?_
  · intro u hu
    have inj : Function.Injective u := by
      intro x y he
      apply Subtype.ext
      rw [← (m u).mp hu x,← (m u).mp hu y,he]
    have eq := im u hu
    have card : (univ.image u).card = S.card := by rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _,card.trans hs⟩,(tr _).mpr ?_⟩,eq⟩
    rw [eq,card]
    exact ⟨rfl,ok⟩
  · intro u hu v hv eq
    funext i
    have t : u i ∈ univ.image v := eq ▸ mem_image_of_mem u (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp t
    have ji : j = i := Subtype.ext (by rw [← (m u).mp hu i,← (m v).mp hv j,hj])
    exact hj.symm.trans (congrArg v ji)
  · intro D hD
    obtain ⟨h,eq⟩ := mem_filter.mp hD
    have inj := card_image_iff.mp (((tr D).mp (mem_filter.mp h).2).1)
    have pre (i : S) : ∃ x ∈ D, q x = i.val :=
      mem_image.mp (by rw [eq]; exact i.property)
    choose u hu hq using pre
    refine ⟨u,(m u).mpr hq,?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hu i
    · intro hx
      let i : S := ⟨q x,by rw [← eq]; exact mem_image_of_mem q hx⟩
      exact mem_image.mpr ⟨i,mem_univ _,inj (hu i) hx (hq i)⟩

theorem coeff [Fintype E] [Fintype F] {G : E → V × V} {K : F → W × W}
    {q : E → F} (tr : Tracks G q K) (k : ℕ) :
    ((univ.powersetCard k).filter (Good G)).card =
      ∑ S ∈ (univ.powersetCard k).filter (Good K), ∏ i ∈ S, (fiber q i).card := by
  let A := (univ.powersetCard k).filter (Good G)
  let B := (univ.powersetCard k).filter (Good K)
  have maps (D) (hd : D ∈ A) : D.image q ∈ B := by
    obtain ⟨p,h⟩ := mem_filter.mp hd
    obtain ⟨t,g⟩ := (tr D).mp h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, t.trans
      (mem_powersetCard.mp p).2⟩,g⟩
  rw [card_eq_sum_card_fiberwise (s := A) (t := B) (f := fun D : Finset E => D.image q)
    (fun _ hx => maps _ hx)]
  apply sum_congr rfl
  intro S hs
  obtain ⟨p,h⟩ := mem_filter.mp hs
  exact selections tr k S (mem_powersetCard.mp p).2 h

theorem deleted {n : ℕ} (hn : 10 ≤ n) (G : MultiGraph n (n+5)) (p : ℝ) :
    reliability G p = ∑ k ∈ range 7,
      (((univ.powersetCard k).filter (Good G)).card : ℝ) * p^(n+5-k) * (1-p)^k := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let A := univ.powerset.filter (Good G)
  let w := fun k => p^(n+5-k) * (1-p)^k
  have eq : reliability G p = ∑ D ∈ A, w D.card := by
    unfold reliability
    rw [← sum_filter]
    refine sum_bij (fun S _ => Sᶜ) ?_ ?_ ?_ ?_
    · intro S hs
      exact mem_filter.mpr ⟨by simp,(conn G S).mp (mem_filter.mp hs).2⟩
    · intro S _ T _ eq
      simpa using congrArg (fun D : Finset (Fin (n+5)) => Dᶜ) eq
    · intro D hd
      refine ⟨Dᶜ,mem_filter.mpr ⟨by simp,(conn G _).mpr ?_⟩,compl_compl _⟩
      rw [compl_compl]
      exact (mem_filter.mp hd).2
    · intro S _
      have le : S.card ≤ n+5 := by simpa using card_le_univ S
      simp only [w,card_compl,Fintype.card_fin,Nat.sub_sub_self le]
  have maps (D) (hd : D ∈ A) : D.card ∈ range 7 := by
    have l := bound (mem_filter.mp hd).2
    rw [show (fun a b : Fin (n+5) => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin (n+5))) from Subsingleton.elim _ _,
      card_compl,Fintype.card_fin,Fintype.card_fin] at l
    exact mem_range.mpr (by omega)
  rw [eq,← sum_fiberwise_of_maps_to (s := A) (t := range 7)
    (g := Finset.card) maps (fun D => w D.card)]
  refine sum_congr rfl ?_
  intro k _
  have seteq : A.filter (fun D => D.card = k) = (univ.powersetCard k).filter (Good G) := by
    ext; simp [A,mem_powersetCard,and_comm]
  rw [← seteq,mul_assoc]
  rw [show ((A.filter (fun D => D.card = k)).card : ℝ) * (p^(n+5-k) * (1-p)^k) =
      ∑ _D ∈ A.filter (fun D => D.card = k), w k by simp [w]]
  exact sum_congr rfl fun D hd => congrArg w (mem_filter.mp hd).2

-- Surjectivity on edges gives surjectivity on vertices by connectivity.
-- The two cardinality identities then give the required bijections.

section

variable {n m : ℕ}

theorem labelsCover {G : MultiGraph n m} (h : Good G ∅)
    {y : PetersenEdge → ℕ} (w : RawVertex y → Fin n) (j : NewEdge y → Fin m)
    (hj : Function.Surjective j)
    (lab : ∀ i, Endpoints (G (j i)) (w (chainVertex y i.1 i.2.val))
      (w (chainVertex y i.1 (i.2.val+1)))) :
    Function.Surjective w := by
  let c := fun u => decide (∃ x, w x = u)
  have hit (x) : c (w x) = true := decide_eq_true ⟨x,rfl⟩
  have all : ∀ i, i ∉ (∅ : Finset (Fin m)) → c (G i).1 = c (G i).2 := by
    intro i _
    obtain ⟨l,rfl⟩ := hj i
    rcases lab l with he|he <;> simp [he,hit]
  intro u
  exact of_decide_eq_true ((h c all u (w (.inl (false,0)))).trans (hit _))

theorem vertices {y : PetersenEdge → ℕ} (p : ∀ i, 0 < y i) (sum : ∑ i, y i = n+5) :
    Fintype.card (RawVertex y) = n := by
  have aux : (∑ i, (y i - 1)) + ∑ _ : PetersenEdge, 1 = n+5 := by
    rw [← sum_add_distrib,← sum]
    exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (p i))
  rw [show (∑ _ : PetersenEdge, 1) = 15 by simp [PetersenEdge,ZMod.card]] at aux
  simp only [RawVertex,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
  have pv : Fintype.card PetersenVertex = 10 := by simp [PetersenVertex,ZMod.card]
  rw [pv]
  change 10 + ∑ i, (y i - 1) = n
  omega

theorem realize {G : MultiGraph n (n+5)} (h : Good G ∅)
    {y : PetersenEdge → ℕ} (p : ∀ i, 0 < y i) (sum : ∑ i, y i = n+5)
    (A : PetersenEdge → Finset (Fin (n+5))) (sz : ∀ i, (A i).card = y i)
    (cover : ∀ l, ∃ i, l ∈ A i)
    (w : PetersenVertex → Fin n)
    (walk : ∀ i, Walk G (A i) (w (petersenEdge i).1) (w (petersenEdge i).2)) :
    ∃ (v : RawVertex y ≃ Fin n) (e : NewEdge y ≃ Fin (n+5)), ∀ i,
      Endpoints (G (e i)) (v (chainVertex y i.1 i.2.val))
        (v (chainVertex y i.1 (i.2.val+1))) := by
  unfold Walk at walk
  simp only [sz] at walk
  choose t j h0 h1 edge sur using walk
  let v : RawVertex y → Fin n := Sum.elim w (fun i => t i.1 (i.2.val+1))
  let e : NewEdge y → Fin (n+5) := fun i => j i.1 i.2.val
  have H (i k) (hk : k ≤ y i) : v (chainVertex y i k) = t i k := by
    unfold chainVertex
    split
    · subst k; exact (h0 i).symm
    split
    · change t i (k-1+1) = _
      congr 1
      omega
    · have eq : k = y i := by omega
      rw [eq]; exact (h1 i).symm
  have he : Function.Surjective e := by
    intro l
    obtain ⟨i,hi⟩ := cover l
    obtain ⟨k,hk,hl⟩ := sur i l hi
    exact ⟨⟨i,k,hk⟩,hl⟩
  have lab (i : NewEdge y) : Endpoints (G (e i)) (v (chainVertex y i.1 i.2.val))
      (v (chainVertex y i.1 (i.2.val+1))) := by
    rw [H _ _ i.2.isLt.le,H _ _ i.2.isLt]
    exact edge _ _ i.2.isLt
  have vb := (Fintype.bijective_iff_surjective_and_card v).mpr
    ⟨labelsCover h v e he lab,by rw [vertices p sum,Fintype.card_fin]⟩
  have eb := (Fintype.bijective_iff_surjective_and_card e).mpr
    ⟨he,by simp [NewEdge,Fintype.card_sigma,sum]⟩
  exact ⟨Equiv.ofBijective v vb,Equiv.ofBijective e eb,lab⟩

end

-- Orient each walk using the supplied Petersen isomorphism.

theorem lift {n : ℕ} {G : MultiGraph n (n+5)} (h : Good G ∅)
    {K : Kernel} {q : Fin (n+5) → PetersenEdge}
    (sh : Function.Surjective q → Shows G q K)
    (v : Equiv.Perm PetersenVertex) (e : Equiv.Perm PetersenEdge)
    (he : ∀ i, Endpoints (petersenEdge (e i)) (v (K i).1) (v (K i).2))
    (pos : ∀ i, 0 < (fiber q i).card) :
    let y := (fun i => (fiber q i).card) ∘ e.symm
    ∃ (w : RawVertex y ≃ Fin n) (j : NewEdge y ≃ Fin (n+5)),
      ∀ i, Endpoints (G (j i)) (w (chainVertex y i.1 i.2.val))
        (w (chainVertex y i.1 (i.2.val+1))) := by
  obtain ⟨u,hu⟩ := sh (by
    intro i
    obtain ⟨j,hj⟩ := card_pos.mp (pos i)
    exact ⟨j,by simpa [fiber] using hj⟩)
  let y := (fun i => (fiber q i).card) ∘ e.symm
  have sum : ∑ i, y i = n+5 := by
    simp only [y,Function.comp_apply]
    rw [Equiv.sum_comp e.symm (fun i => (fiber q i).card),totalWeight,Fintype.card_fin]
  apply realize h (y := y) (fun i => pos (e.symm i)) sum (fun i => fiber q (e.symm i))
    (fun _ => rfl) _ (u ∘ v.symm)
  · intro i
    apply hu
    have p := he (e.symm i)
    rw [e.apply_symm_apply] at p
    rcases p with t|t
    · left; simp [t]
    · right; simp [t]
  · exact fun l => ⟨e (q l), by simp [fiber]⟩

end Astra

open Astra

theorem OMA.solution : OMA.R_arxiv_2407_20217_R1.H1 := by
  intro n hn G connected
  have hg := (full G).mp connected
  by_cases h : Strong G 1
  · right
    have t : Tracks G id G := by intro D; simp
    obtain ⟨K,q,tr,st,dk,sh⟩ := distill n (by simp) (by simp) h t (fun _ => start G)
    refine ⟨K,fun i => (fiber q i).card,⟨?_,fun D hd => (good_iff _ _).mp (st D hd)⟩,
      (totalWeight q).trans (Fintype.card_fin _),?_,Astra.lift hg sh⟩
    · intro v
      specialize dk v
      unfold deg at dk
      convert dk using 3
      all_goals congr! 2
    · intro p
      rw [deleted hn G p]
      refine sum_congr rfl ?_
      intro k _
      rw [coeff tr]
      have eq : Good K = (fun D => ∀ a b, Relation.ReflTransGen
          (fun u v => ∃ i ∉ D, Endpoints (K i) u v) a b) :=
        funext fun D => propext (good_iff K D)
      simp only [eq]
  · exact Or.inl (bridge G hg (by omega) h)

end
